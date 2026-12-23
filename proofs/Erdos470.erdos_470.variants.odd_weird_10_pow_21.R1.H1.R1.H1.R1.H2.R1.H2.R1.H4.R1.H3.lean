import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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

-- Source: https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H3.lean
-- Replay engine copied verbatim from the merged step above; certificate blocks below are new.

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

theorem tailFits_of_sorted {xs : Coordinates} {p : ℕ}
    (hp : 2 < p)
    (hlo : ∀ x ∈ xs, p ≤ x.1)
    (hlocal : ∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2)
    (horder : xs.Pairwise (fun x y => x.1 < y.1)) : TailFits p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    have hq := hlo (q, e) (by simp)
    obtain ⟨hprime, hodd, he⟩ := hlocal (q, e) (by simp)
    change p ≤ q at hq
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp horder
    refine ⟨hq, by omega, hprime, hodd, he, ih (by omega) ?_ ?_ htail⟩
    · intro z hz
      have hlt := horder z hz
      have hzodd := (hlocal z (List.mem_cons_of_mem _ hz)).2.1
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := hzodd
      change q < z.1 at hlt
      omega
    · intro z hz
      exact hlocal z (List.mem_cons_of_mem _ hz)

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

open scoped BigOperators

def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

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

private def exponentCapSlot (R : ℕ) (s : Slot) : ℕ × ℕ :=
  (s.prime, if s.fixed then s.exponent else s.exponent + Nat.log s.prime R)

def exponentCapCoordinates (B : ℕ) (b : Box) : Coordinates :=
  ((b.slots ++ (tailPrimeFloor b.next b.remaining).map floorSlot).map
    (exponentCapSlot (exponentBudget B b)))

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

private def NumericalFit (s : Slot) (x : ℕ × ℕ) : Prop :=
  1 < s.prime ∧ s.prime ≤ x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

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
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1.1
    have hhead : index x.1 x.2 ≤ index (exponentCapSlot R s).1 (exponentCapSlot R s).2 :=
      (index_antitone_base hp hx.1.2.1 _).trans (index_mono_exponent hp hx.2)
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul hhead ih (coordinate_prod_nonneg xs) (index_nonneg _ _)

private theorem match_capped_numericalFit {b : Box} {B : ℕ} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys)
    (hsize : number (xs ++ ys) < B) :
    List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot (exponentBudget B b) s).2)
      (b.slots ++ (tailPrimeFloor b.next b.remaining).map floorSlot) (xs ++ ys) := by
  obtain ⟨hslots, ht, hl⟩ := hmatch
  let ps := tailPrimeFloor b.next b.remaining
  let ss := b.slots ++ ps.map floorSlot
  let A := number b.minimum * ps.prod
  let R := exponentBudget B b
  have hfit : List.Forall₂ NumericalFit ss (xs ++ ys) :=
    List.rel_append (numericalFit_of_slotFits hslots)
      (numericalFit_of_rankFloor (tailPrimeFloor_correct hodd ht b.remaining)
        ((tailPrimeFloor_length b.next b.remaining).trans hl.symm)
        (tailPrimeFloor_gt_one hnext _) ht)
  have hAeq : number (ss.map Slot.minimum) = A := by
    simp only [ss, A, Box.minimum, List.map_append, number_append]
    congr 1
    induction ps with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons, number_cons, List.prod_cons, Slot.minimum, floorSlot,
        pow_one, ih]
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
  have hx : (b.slots ++ (tailPrimeFloor b.next b.remaining).map floorSlot).take xs.length = b.slots := by
    rw [← hmatch.1.length_eq]
    simp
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

def divisorsFromCoordinates : Coordinates → List ℕ
  | [] => [1]
  | (p, e) :: fs =>
    let ds := divisorsFromCoordinates fs
    (List.range (e + 1)).flatMap (fun i => ds.map (fun d => d * p ^ i))

def mergeDivisors : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeDivisors fuel xs (y :: ys)
    else y :: mergeDivisors fuel (x :: xs) ys

def sortDivisors : ℕ → List ℕ → List ℕ
  | 0, ds => ds
  | fuel + 1, ds =>
    if ds.length < 2 then ds
    else
      let mid := ds.length / 2
      mergeDivisors ds.length (sortDivisors fuel (ds.take mid)) (sortDivisors fuel (ds.drop mid))

def sortedDivisors (fs : Coordinates) : List ℕ :=
  sortDivisors 30 (divisorsFromCoordinates fs)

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

def bytesFromNat : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, v => v % 256 :: bytesFromNat n (v / 256)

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

def lowDensityOk (ds : List ℕ) (C G : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range (C + 1 - G)).all (fun j =>
    (List.range G).any (fun i => bits.testBit (j + i)))

theorem lowDensityOk_sound {ds : List ℕ} {C G : ℕ} (hn : ds.Nodup)
    (h : lowDensityOk ds C G = true) : DenseLowSums ds.toFinset C G := by
  intro j hj
  simp only [lowDensityOk, List.all_eq_true, List.any_eq_true, List.mem_range] at h
  obtain ⟨i, hi, hbit⟩ := h j (by omega)
  exact ⟨j + i, by omega, by omega, testBit_subsetBits hn hbit⟩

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

namespace OddWeirdCopiedLayers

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

end OddWeirdCopiedLayers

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
open OddWeirdCopiedLayers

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

def checkLastPrimeBlock (B : ℕ) : ℕ → Box → List Box → ℕ → ℕ → Bool :=
  checkBoundedBlockWithPruning fangOddSplit true B (lastPrimePruning B)

theorem checkLastPrimeBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (hc : checkLastPrimeBlock B fuel b cuts count value = true) : b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes hcuts fuel count value hlo hodd hc

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private theorem oddPrimesBelowThirtyThree {p : ℕ} (hp : p.Prime) (hlt : p < 33)
    (h2 : p ≠ 2) :
    p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by
  have checked : ∀ i : Fin 33, i.val.Prime → i.val ≠ 2 →
      i.val ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide
  exact checked ⟨p, hlt⟩ hp h2

theorem fangSupportPrefix_of_divisibility {n next : ℕ} {ps : List ℕ}
    (ho : Odd n) (hnext : next ≤ 33)
    (hvalid : ps.all (fun p => decide (p.Prime ∧ 3 ≤ p ∧ p < next)) = true)
    (hdiv : ∀ p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ),
      p < next → (p ∣ n ↔ p ∈ ps)) :
    n.primeFactors.filter (· < next) = ps.toFinset := by
  ext p
  rw [Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨hmem, hlt⟩
    have hp := Nat.prime_of_mem_primeFactors hmem
    have hd := Nat.dvd_of_mem_primeFactors hmem
    have h2' : p ≠ 2 := fun e => ho.not_two_dvd_nat (e ▸ hd)
    exact (hdiv p (oddPrimesBelowThirtyThree hp (hlt.trans_le hnext) h2') hlt).mp hd
  · intro hmem
    obtain ⟨hp, h3, hlt⟩ := of_decide_eq_true (List.all_eq_true.mp hvalid p hmem)
    have hp' := oddPrimesBelowThirtyThree hp (hlt.trans_le hnext) (by omega)
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp, (hdiv p hp' hlt).mpr hmem, ho.pos.ne'⟩, hlt⟩

theorem pseudoperfect_of_fangSupportPrefix {n next remaining : ℕ} {ps : List ℕ} {head : Slot}
    (root : Box.ClosedBelow
      ⟨head :: ps.map (fun p => ⟨p, 1, false⟩), next, remaining⟩ (10 ^ 21))
    (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (hproper : ∀ d ∈ n.properDivisors, d.Deficient)
    (hfirst : Slot.Fits head (head.prime, n.factorization head.prime)) (hnext : 2 < next)
    (hcard : n.primeFactors.card = ps.length + 1 + remaining)
    (hsorted : (head.prime :: ps).Pairwise (· < ·))
    (hprefix : n.primeFactors.filter (· < next) = (head.prime :: ps).toFinset) :
    n.Pseudoperfect := by
  let tailPrimes := n.primeFactors.filter (next ≤ ·)
  have memSmall (p : ℕ) : p ∈ head.prime :: ps ↔ p ∈ n.primeFactors ∧ p < next := by
    rw [← List.mem_toFinset, ← hprefix, Finset.mem_filter]
  have memLarge (p : ℕ) : p ∈ tailPrimes.sort ↔ p ∈ n.primeFactors ∧ next ≤ p := by
    simp only [tailPrimes, Finset.mem_sort, Finset.mem_filter]
  have hsort : n.primeFactors.sort = (head.prime :: ps) ++ tailPrimes.sort := by
    apply n.primeFactors.sortedLT_sort.pairwise.eq_of_mem_iff
    · refine List.pairwise_append.mpr ⟨hsorted, tailPrimes.sortedLT_sort.pairwise, ?_⟩
      intro p hp q hq
      exact ((memSmall p).mp hp).2.trans_le ((memLarge q).mp hq).2
    · intro p
      rw [Finset.mem_sort, List.mem_append, memSmall, memLarge]
      constructor
      · intro hp
        by_cases hlt : p < next
        · exact Or.inl ⟨hp, hlt⟩
        · exact Or.inr ⟨hp, Nat.le_of_not_gt hlt⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  let xs : Coordinates := (head.prime :: ps).map (fun p => (p, n.factorization p))
  let ys : Coordinates := tailPrimes.sort.map (fun p => (p, n.factorization p))
  have hcoords : primeCoordinates n = xs ++ ys := by
    rw [primeCoordinates, hsort, List.map_append]
  have hvalid : PrimeCoordinates (xs ++ ys) := by
    rw [← hcoords]
    exact ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  have hslots : List.Forall₂ Slot.Fits
      (head :: ps.map (fun p => ⟨p, 1, false⟩)) xs := by
    apply List.Forall₂.cons hfirst
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro p hp
    have hmem := ((memSmall p).mp (List.mem_cons_of_mem head.prime hp)).1
    have hp' := Nat.prime_of_mem_primeFactors hmem
    have he : 1 ≤ n.factorization p :=
      hp'.factorization_pos_of_dvd ho.pos.ne' (Nat.dvd_of_mem_primeFactors hmem)
    exact ⟨hp', rfl, he, by simp⟩
  have htail : TailFits next ys := by
    apply tailFits_of_sorted hnext _ _ (List.pairwise_append.mp hvalid.2).2.1
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact ((memLarge p).mp hp).2
    · intro x hx
      have hmem : x ∈ primeCoordinates n := hcoords.symm ▸ List.mem_append_right xs hx
      exact ⟨(primeCoordinates_prime_pos hmem).1, primeCoordinates_odd ho hmem,
        (primeCoordinates_prime_pos hmem).2⟩
  have hlength : ys.length = remaining := by
    have hlen := primeCoordinates_length n
    rw [hcoords, List.length_append, hcard] at hlen
    have hxs : xs.length = ps.length + 1 := by simp [xs]
    omega
  have hnumber : number (xs ++ ys) = n := by
    rw [← hcoords]
    exact primeCoordinates_prod ho.pos.ne'
  by_contra hno
  exact root xs ys ⟨hslots, htail, hlength⟩ hvalid (hnumber.symm ▸ hn)
    (hnumber.symm ▸ ⟨ha, hno⟩) (hnumber.symm ▸ hproper)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

/-- `pseudoperfect_of_fangSupportPrefix` (merged sibling) with an arbitrary list of prefix slots. -/
theorem pseudoperfect_of_slotPrefix {n next remaining : ℕ} {ss : List Slot}
    (root : Box.ClosedBelow ⟨ss, next, remaining⟩ (10 ^ 21))
    (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (hproper : ∀ d ∈ n.properDivisors, d.Deficient)
    (hfits : List.Forall₂ Slot.Fits ss ((ss.map Slot.prime).map (fun p => (p, n.factorization p))))
    (hnext : 2 < next)
    (hcard : n.primeFactors.card = ss.length + remaining)
    (hsorted : (ss.map Slot.prime).Pairwise (· < ·))
    (hprefix : n.primeFactors.filter (· < next) = (ss.map Slot.prime).toFinset) :
    n.Pseudoperfect := by
  let tailPrimes := n.primeFactors.filter (next ≤ ·)
  have memSmall (p : ℕ) : p ∈ ss.map Slot.prime ↔ p ∈ n.primeFactors ∧ p < next := by
    rw [← List.mem_toFinset, ← hprefix, Finset.mem_filter]
  have memLarge (p : ℕ) : p ∈ tailPrimes.sort ↔ p ∈ n.primeFactors ∧ next ≤ p := by
    simp only [tailPrimes, Finset.mem_sort, Finset.mem_filter]
  have hsort : n.primeFactors.sort = (ss.map Slot.prime) ++ tailPrimes.sort := by
    apply n.primeFactors.sortedLT_sort.pairwise.eq_of_mem_iff
    · refine List.pairwise_append.mpr ⟨hsorted, tailPrimes.sortedLT_sort.pairwise, ?_⟩
      intro p hp q hq
      exact ((memSmall p).mp hp).2.trans_le ((memLarge q).mp hq).2
    · intro p
      rw [Finset.mem_sort, List.mem_append, memSmall, memLarge]
      constructor
      · intro hp
        by_cases hlt : p < next
        · exact Or.inl ⟨hp, hlt⟩
        · exact Or.inr ⟨hp, Nat.le_of_not_gt hlt⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  let xs : Coordinates := (ss.map Slot.prime).map (fun p => (p, n.factorization p))
  let ys : Coordinates := tailPrimes.sort.map (fun p => (p, n.factorization p))
  have hcoords : primeCoordinates n = xs ++ ys := by
    rw [primeCoordinates, hsort, List.map_append]
  have hvalid : PrimeCoordinates (xs ++ ys) := by
    rw [← hcoords]
    exact ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  have htail : TailFits next ys := by
    apply tailFits_of_sorted hnext _ _ (List.pairwise_append.mp hvalid.2).2.1
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact ((memLarge p).mp hp).2
    · intro x hx
      have hmem : x ∈ primeCoordinates n := hcoords.symm ▸ List.mem_append_right xs hx
      exact ⟨(primeCoordinates_prime_pos hmem).1, primeCoordinates_odd ho hmem,
        (primeCoordinates_prime_pos hmem).2⟩
  have hlength : ys.length = remaining := by
    have hlen := primeCoordinates_length n
    rw [hcoords, List.length_append, hcard] at hlen
    have hxs : xs.length = ss.length := by simp [xs]
    omega
  have hnumber : number (xs ++ ys) = n := by
    rw [← hcoords]
    exact primeCoordinates_prod ho.pos.ne'
  by_contra hno
  exact root xs ys ⟨hfits, htail, hlength⟩ hvalid (hnumber.symm ▸ hn)
    (hnumber.symm ▸ ⟨ha, hno⟩) (hnumber.symm ▸ hproper)

end OddWeirdSubproblems


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.lean

namespace OddWeirdSubproblems

theorem target_ge13_closed {r : ℕ} (hr : 13 ≤ r) :
    (⟨[⟨3, 1, true⟩, ⟨11, 1, false⟩], 17, r⟩ : Box).ClosedBelow (10 ^ 21) := by
  intro xs ys ⟨hf, ht, hy⟩ hcoord hlt _ _
  dsimp only at hf ht hy
  have hx : number [(3, 1), (11, 1)] ≤ number xs :=
    Nat.le_of_dvd (number_pos (primeCoordinates_left hcoord).1) (minimum_dvd hf)
  have hy' := tailPrimeFloor_product_le (p := 17) ⟨8, rfl⟩ ht (hy.symm ▸ hr)
  rw [number_append] at hlt
  have hbound : 10 ^ 21 ≤ number [(3, 1), (11, 1)] * (tailPrimeFloor 17 13).prod := by
    decide
  exact hlt.not_ge (hbound.trans (Nat.mul_le_mul hx hy'))

theorem target_le8_closed {r : ℕ} (hr : r ≤ 8) :
    (⟨[⟨3, 1, true⟩, ⟨11, 1, false⟩], 17, r⟩ : Box).ClosedBelow (10 ^ 21) := by
  interval_cases r <;>
    exact checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil) 2 2 0x0000 (by decide) ⟨8, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r9Block0 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    20 412 0x05080508008005080508050800000000050800000000000000000000000000000000000000000000000000000000000005083904010000050800000000000005080000000000000000000000000000000000000000000000000000000000003702000005083604020000050805080508000000000508050800000508000005080000000000000000000000000000000000000000000000000000000000000000000000000508050805080508000000000000000000000000000000000000000000000000000000000000000035020000050834040200000508000000000508000005080000050800000000000000000000000000000000000000000000000000000508000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039900
    (by decide) ⟨21, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r9Block1 : (⟨[⟨3,1,true⟩,⟨11,2,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],49,1⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    18 542 0x050805080080050805080508000000000508000000000000000000000000000000000000000000000000000000000000000000003d02000005083c0402000005080080050805080508000000000508000000000000000000000000000000000000000000000000000000003b02000005083a040200000ac981b3a3e99ef927b1f4f1f290d9178ceddfc1ad1be0f187d103e6c3f542f9019f25080000098c8eb992e1e1bb0e9bcfd992fef10aabafbdf6f71494b39971837b110b08000001a2c0e4afe5d2cd02f5f9f88a8d8346fddebef901b9f9bb10890106000005080000000000000508000000000508000000000000000000000508000000000508000000000000000000000000000000000000000000000000000000000000350200000508340402000005080000000005080000000000000000000000000000000000003902000005083804020000619f82aba5e3e7028ca1ff9ebd8936b2abb08d0c919307ff33030108000005080508000048aeecd9a4a1e4a529fc9387fba28f18fcc2b5dba330a2fffb0f95b503b513030800000508000005080000000000000508000000000508000000000000000000000000000000000000000000000000000000000000000000000000330201000005080508000000000508000005080000050800000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049b00
    (by decide) ⟨24, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r9Block2 : (⟨[⟨3,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],49,1⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    16 430 0x050800000000050800000000000000000000000000000000000000000000000000003f02000005083e04020000050805080508000000000508000000000000000000000000000000000000000000003d02000005083c040200000508050800000508050800000508000000000508050800000508000005080000000005080000000000000000000000000000000000000000000000000000390200000508380402000005080508050800000000050800000508000005080000000000000508000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000370200000508360402000009b7b0d5d39dc1df1692c3c1e6d4931a8adecae9b716e0fccf9d08ce97a709c5210308000029baf8f9e6c0ff4780faaadbf10da0d2a7e95e8caf05f70b030108000005080000000005080508000005080000050841949df690e4ea950a9cd1958087b301dee4b98dc31a9f8db301a5cf01d10b010800000508000000000508000005080000000000000508000000000000000000000000000000000508000000000000000000000000000000000000000003ab00
    (by decide) ⟨24, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r9Block3 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],45,1⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r9Block2 (.nil))
    20 583 0x050805080080050800800508050800000508050800000508000000000000000000000000000000000000000000000000450200000508440402000005080080050800800508050800000508000005080000000000000000000000000000000000000000000000000508410401000005080000000005080000000000000000000000000000000000000000000000003f02000005083e040200000aa1e4acd3d8a1bd59d6fa9c809302ebf4aef95f91fb0cad0106000001cbe1a0fde5c5a9059daabf8394e90690969fa29b4bcbf7ff218ec30fd117030800000508000000005d82a087fe84d301fa9f8ed3c685029be795f7e101a9b5f3f968cff101ec95018125080000050805080000050800000000050800000000000000000508000000000000000000000000000000000000000000000000000000003b02000005083a0402000000000000050831040100000ce5c5fa9986fe8336e2e9cccfaf17dd81f7ab01f1fab504851306000001a0d190f1beb3876be497beafe502f5a4e4dd2fc9a9018d0b0301080000050805080000050801b3a0e596de9c83fb01e0cea5cfc388df4af48e9587d7119a9a8da701b2dda30285d91303080000050800000000050800000000000000000508050800000000050800000000000000000000000005080000000000000000000005080000000005080000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c400
    (by decide) ⟨22, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r9Block4 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩],17,9⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r9Block0 (.cons r9Block1 (.cons r9Block3 (.nil))))
    31 349 0x0000000000000000000000000000050805080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050805080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002da00
    (by decide) ⟨8, rfl⟩ (by decide +kernel)

theorem target_r9_closed : (⟨[⟨3,1,true⟩,⟨11,1,false⟩],17,9⟩ : Box).ClosedBelow (10 ^ 21) := r9Block4

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block0 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],53,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    23 581 0x05080080050800800508008005080080050800000000000000005902000005085804020000050800800508008005080080050800000000000000000508530401000005084f02000005084e04020000050805080508000005080000000000000000000000000000490200000508480402000005080000000000000000000045020000050844040200000508050805080000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080080050800800508008005080000000000000000000005084b04010000050800800508008005080080050800000000000049020000050848040200000508450200000508440402000005080ee1c1c2a1d2d8a9119fc3fa82d28172fbe9b4d534f09ebd088385018d1701080000050800000508000005080000050800000508000000000000000000000000000000000000000000000000000005080000000000000000000000000000000005080508050805080000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050805080000000000000000000000000000000000000000000005080080050800000000000005080000000000000000000005080000000000000000000000000000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c200
    (by decide) ⟨26, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block1 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],47,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r10Block0 (.nil))
    22 406 0x00000508008005080080050800800508050800000508000000000000000000000000000000004102000005084004020000050800800508050800000000050800000000000000000000000005080508000005080000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000508050800000000000000000000000000000000000000000000050805080000000000000000000000000000000000000000000000000000050800000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000508050800000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039300
    (by decide) ⟨23, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block2 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],41,5⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r10Block1 (.nil))
    23 483 0x00000508008005080080050805080000000000000000000005080508000000000000000000000000000000000000000000000000000000000508050800000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800800508050800000000000000000508000000000000000000000000000000000000000000000000000005080000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e000
    (by decide) ⟨20, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block3 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩],43,5⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    24 425 0x050800800508008005080508050800000000050800000508000000000000000000000000000000000508008005080508000000000508000000000508000000000000000000000000000000000000000000000000000000000000000000000508008005080000000000000000000000000000050800000000000000000000000005080000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a600
    (by decide) ⟨21, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block4 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    20 529 0x0508008005080080050800800508050800000508000000000000000000000000000000000000050841040100000508008005080000000005080000000000000000000000003f020efcf4c996d98b852ce4a5ae83fac907fa97fca0c71db79cc304850106030200000508050805080000000005080000000000000508000005080000000000000000000000000000000000000000000000000000000000000000000005080080050800800508008005080000000000000000000000000000000005080080050800000000000000000000000000000000000000000000000000000000000000000000000005080508000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508000005080000000000000000000000000508000000000000000000000000000000000000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048e00
    (by decide) ⟨26, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block5 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],59,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    20 476 0x050800800508008005080080050800000508000000000000000000000000000000004b02000005084a0402000005080080050800800508050800000508050800000000000000000000050847040100000508000005084304010000050807e0fc9ac7d6f68f03d5b783d69b9f2dcb9fabb30b80dbc303a3f7019f0b010800000508000005080000050800000000000000000000000000000000000000000000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800800508008005080080050805080000050805080000050800000000000000000000000000000000050847040100000508008005080080050805080000050800000000000000000000450200000508440402000005080508000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080508000000000000000000000000000000000000000000000508050800000000000000000000050800000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d900
    (by decide) ⟨29, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block6 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    20 459 0x05080080050800800508008005080080050800000000000000005702000005085604020000050800800508008005080080050800000000000000000508510401000005084d02000005084c04020000050815b8c7eaf7edb6fb459bddfbd190df4498effba2ed02ab8a8fbd4b939b02c3060000050800000508050800000508000005080508000005080000050800000508000000000000000000000000000000000000000000000000000000000000000005084304010000050800000000000000000000000000000000000000000000000000000000000000000000000000000508050805080508000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080080050800800508008005080080050800000000000000000508050800000000000000000000000000000000000000000000000000000000000000000000000005080508000000000000000000000000000000000000050800000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c800
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block7 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],53,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r10Block6 (.nil))
    22 442 0x05086d02000005086c04020000050800000508650401000005080508050800800508000000000508550401000005080000000000000000000051020000050850040200000508000005084704010000050805080508050800000000050800000000000000000000000000000000000000000000000000003d02000005083c040200000508050805080508000000000508050800000000000000000000000000000000000000000000000000000000000039020100000508000000000508000000000000050800000000000000000000000000000000000000000000000000000000000005085b02000005085a04020000050800000508550401000005085102000005085004020000050805080508000005080000050800000000000000000000000000000000000049020ba4c5c38a95b18f15a3caf4d1f3af09aa86b3fdaf02c9b6f2ef29888314f7451703010a03020000050800000000000000000000470200000508460402000005080508000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b700
    (by decide) ⟨26, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block8 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩],43,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r10Block4 (.cons r10Block5 (.cons r10Block7 (.nil))))
    24 409 0x00000000050800800508008005080080050805080000050800000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000005080000000000000000000000000000000000000000000000000000050800000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨21, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block9 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],59,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    22 423 0x05080508050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080508050800000000000000000000000000000000000000000000050805080000000000000000000005080508000000000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508050800000000000000000000000000000000050805080000000005080000000000000000000000000000000000000000000000000508000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000050800000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a400
    (by decide) ⟨29, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block10 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],59,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    27 652 0x05080080050800800508008005080080050805080000000000000000000000000000000005085704010000050800000508530401000005080508050806fdb899d3b1c9acef0bf4a4d080efa19f02f3fc888bcae701abf48187fb5ef5e4ad09ddf506b11703010a0000050800000508000001d6ff8cfb9188ea852db388e79c8fad12dcb19692b90985b5f18d14f08701b1110108000005080000050800000000000000000000000000000000000000000000000000004502000005084404020000050805080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050805080508050805080aa6d4b1a585918d03b7c2adbfcdad04b2d2a0b2f317d189910df0f701bb1d01080000050800000000050805080000050800000000050805080000050800000000000000000000000000000000000000000000000000000000000000004302000005084204020000050800000000000000000000000000000000000000000000000000000000000005080508050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508008005080080050800800508050805080000000005080000000000000000050805080000000000000000000000000000000000000000000000000000000000000000000000000508050800000000000000000000000000000000000005080000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058900
    (by decide) ⟨29, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block11 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],43,5⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r10Block9 (.cons r10Block10 (.nil)))
    24 511 0x0000000000000000050805080508000000000000000000000000000000000000000000000508050800000508000000000000000000000000000000000000000000000000050800000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000050800000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050805080000000000000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fc00
    (by decide) ⟨21, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block12 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    22 439 0x0508050805080000000000000000000000000000000000000000000000000000000000000000000005080508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508050800000000000000000000000005080000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b400
    (by decide) ⟨26, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block13 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],59,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    25 625 0x0508050805080508050805080000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000050800000000000000000000000005080508050800000000000000000000000000000000000000000000000000000000000000000508008005080080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508050805080000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000005080508000000000000000000000000000000000508050800000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080508000000000000000000000000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ee00
    (by decide) ⟨29, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block14 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],67,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    18 448 0x0508050805080508050800000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000005080080050800800508008005086486b0c8fa81a3ef4f9ad8fca8dd9330808994f3f301c7de858f44c8f12da53913080000050800000000000000000000000000000000000000004d02000005084c040200000508008005080080050803d990f5e5bda1e4ff04e4f5d485cfb5b303a6e194afe0e15695cb9aad09beded30283cf01db2108000005080000000000000000000000000000000000000000000005080508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508008005080080050800800508000000000000000000000000000000000000000005080080000000000000000000000000000000000000000000000000000000000000000000000000000005080080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bd00
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block15 : (⟨[⟨3,1,true⟩,⟨11,2,false⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    14 415 0x050800800508008005080080000000000000000000000000000005085b0401000005080080050851eccab8c5fabda30288bf80bfc690f1639addb782eb04ea9488c702e4a68b0191a95d1708000000000000000000000000000005085504010000029ed1fab48aa1e6d506e09ecbeb978ae104a1e487a3c2ef27e9cedeb703d5d1af108929010800000000000000005102000005085004020000079984befbadb8889116eafa93fdf9fe8b04bd82ead4fdd30180b8f882c30a8df68d02c8d3019f01080000000066f0d4a8b7f5b7b903a8e5e8c3ef92a70191f9b7eca8b323a891e3b976b88911fb17030800000000000000000000000005084f0401000003c1bceb9ba989cdd908f6d5cae2f49091048595c0d9c0b16ce7d4cea134dcb3af14bdad0c8f1708000001e5ede483b8d3dffd04b0a89bec9f9bbf0185a389afd59b0e9f99f89f4ecda701d1210308000027e4e6b4c6949dfb0adae3e3988bdf02a2e5f7b4bb43a880832dd1bb168d7b0b080000000000000000000005080000000000000508000000000000000000000000000000000000000000000000039c00
    (by decide) ⟨37, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block16 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],59,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r10Block14 (.cons r10Block15 (.nil)))
    20 485 0x05080080050800800508008005080080049ef4f8c5cde3bf8d1cf7b1adebd5c6e335d0d5b59394f737e894ea8ac7069ad396ab0dce9b0bc73303010a00000508000005080cf9bdf2def8b38713f485faa3e4d301ecfaedaacf229c93f902dfd301fd290308000000000000000000000000000000000000000000000508610401000000004b02000005084a040200000508008005080000000000000000000000000000000043020000050842040200003f021580aea0ded087c341c8f7b7b0e48b08da93a5fce301e1f7a9af46a98d4e9d2903080302000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508050805080508050815f2ced4e88be6f31f8baadeabfbe733d0ea868cfb01ceecacc715868709f717010800000508000006a3dfc6f6e1fcef0ab0e5dfe080af049599cab8cb27babcbb0584e501fd1d0b080000050800000000000005080000000000000000000000000000000000000000000000000000000000000508470401000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e200
    (by decide) ⟨29, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block17 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    22 465 0x05080508050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080508050800000000000000000000000000000000000000000000000000000000000000000000050805080000000000000000000000000000000000000000000000000508050800000000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050805080000000000000000000000000000000000000000000005080508000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ce00
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block18 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    20 410 0x0508050805080508050817dec2e5afef97ef7eb699c2d19aab65c294baf89f08e4e9e99731b7a913e903010800000508000008d38683c0c893eb09938bd594d98306e7fc9dc8ab01a9d3bce70fe683330301080000050800000000000005080000000000000000000000000000000000000000000000000000000000000508470401000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080508050805080508000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005084d02000005084c0402000005080508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508050800000000000000000000000000000000000000000000050805080000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039700
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block19 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],67,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    24 453 0x050805080508050805081afafae5e0f7d2f157b8c7cfbfbff91e8ffff4c78715a29ff8b30899e4d353a3060000050800000508050805080000000005080000000000000508000000000000000000000000000000000000000000000000000000000000050849040100000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080000050859040100000508550200000508540402000005080508050805080581eaf4b48e8ae7bd18eaaafae3b2e8cd3c8bb5f5dbf71498c1d0e904c1e58517970600000508000000000508000000000000000000000000000000000000000000000000000000000000000000000000000005080000000000000000000000000000000005085702000005085604020000050805080000000000000000000000000000000000000000000000000000000005080508000000000000000000000000000000000000000000000508050800000000000000000000000000000000000005080000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c200
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block20 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],59,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r10Block19 (.nil))
    21 414 0x05080000050877040100000508000005086f04010000050805080508000000000508000000000000000000000000000000000000000005085b04010000050800000000000000000000000057020000050856040200000508050805080508000000000000000000000000000000000000000000000000000000003f0201b59aa688ecd98b529ba186f3a91bf6c3bcff1ca2c6b715cad10bc71f010803020000050805080508050805080508000000000000000000000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050805080508050805080508050805080000000000000508000000000000000000000000000005085704010000050800000000000000000000000053020000050852040200000508050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039b00
    (by decide) ⟨29, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block21 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],71,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    20 527 0x05080000050871040100000508000005086904010000050805080508050804a9bdf582bc90cbd10fc0aac48ebad58910d9f4b78fdfb134c7e6b7a71ae9b2eb0ff48f570b03010a0000050800000000000005080000000000000000000000000000050857040100000508000000000000000000000000000005085304010000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005086d02000005086c04020000050800000508650401000005080508050807c9e8b9c1cb839308b9ad90b0a98d01abc59a8da942fa82af13f5c118c31101080000050800000000000005080000000000000000000000000000000000000000000000000000000051020000050850040200000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800000508610401000005080508050805080000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000508050805080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050805080000000000000000000000000000050800000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000048c00
    (by decide) ⟨35, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block22 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r10Block21 (.nil))
    19 418 0x0508050805080508050805080080050805080000000000000000000005086d040100000508000000000000000000000000670200000508660402000005080508050805080508050805080000000005080508050800000000000000000000000000000000000000000000000000000000000000000508470401000005080508050805080000000000000000000000000000000000000000000000000000000000000000000045020000050844040200000508008005080508000000000000000000000000000000000000000000000000000000000000000041020100000000000000000000000000000000000000000000000000000000000000000000000000000000050805080508050805080508008005080508000005080000000000005f02000005085e04020000050800000000000000000000000000000508590401000005080508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039f00
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block23 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    18 458 0x050801a7020000050801a6040200000508050805080508050800000000750200000508740402000005080000000000000000000000006d02000005086c0402000005080508050805080508000000000000000000000000000000000000000000004b02000005084a04020000050805080508050840f1daecade9c7c901ab8ef7dcf1a0cf0794ce80b7cd01d2c2becd5a95e758cb01bb130800000508000000000000050805080000000000000000000000000000000000000000000000000000000000000000000047020000050846040200000508008005080508050805080000000000000000000000000000000000000000000000000000000000000000000000000000000000000508430401000003e5a896f2db85cd04a7e5b2c0fad506ffd1a9f965e8c758cb210600000385d187b5e29cb702eaeedf9be1c902fbe4d0b497019abcc8d710d0cb1de57b01080000050805080000050805087fe1abb5e6d2b2af0ceef4fbb9af890390ef97dba501889f88814af3fb12f30b0308000000000000000005080000000000000000050805080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c700
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block24 : (⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],67,1⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    15 420 0x05080080050800800508050800000000000000000000000000000000000000000000000000004d02000005084c0402000005080080050864f4cafb8ba5d7a725ff82b5edc6bb13aadfbbc2cf1293cdc103eca902bf130108000005080000000000000000000000000000000000000000000049020000050848040200000690858db380c4e505a7feb8b9b4b902eff795e4d901c9dedaf901dddca10197ed02d51311030a00000483b19285d1d2d10bfe95a0f084f302b1dbfde49f0282d8d7d53381cf2aaf06000003e3d0a592a2dbc1039be3eee7c5810ebaab93e4a507c69ac7c102b890a164e701811108000005080000000000002184b4ed8384c112fe93d996bb04faebd6b701858f8b1a89019f0b0108000039c3d3a184aabae76d99e089aef59d0198c9b7f7b1eb2bc1f7b1fb06c6b29d119111010800000508000000000000050800000000000005083b91f3bf96a0a6cf01e4d5ef96a1ee9103c8c0ff93a51cbec199058ed107ff0b0108000005080000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000003a100
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block25 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨53,1,false⟩],59,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    24 583 0x0508050805080508050805080508000005080000000005080000000000000508000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000005080508050800000000000000000000000000000000000000000000000000000000000000000000050800800508008005080000000005080000000000000000000005080000000000000000000000000000000000000000000000000000000005080508000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050805080508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508050800000000000000000000000000000000050805080000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080508000000000000000000000000000000000000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c400
    (by decide) ⟨29, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block26 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    26 523 0x05080508050805080508050800000508000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000050805080508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050805080000000000000000000000000000000000000000000005080508000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050805080000000000000000000000000000000000000000000000000000000000000508050800000000000000000000000000000000000005080000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508050800000000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048800
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block27 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    23 510 0x0508050805080508050805080508000005080000050800000508000000000000000000000000000000000000000000000000000000004b02000005084a04020000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050805080508050805080508050800000508000000000508050805080000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800800508008005080080050800800508050800000000000000000000000000000000000000005102000005085004020000050800800508008005080508050800000000050800000000000000004d02000005084c040200000508050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050805080508000000000000000000000000000000000000000000000000000000000000000000000000000005080508000000000000000000000000000000000000050800000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fb00
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block28 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],71,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    18 445 0x0508008005080080050800800508008005080508000005080000000000000000000000005f02000005085e04020000050800800508008005080080050805080000000000000000000000000508590401000005080000050853040100000508050813ddadd9b78ff4cd2fae8a8f86aba714bebc80f5e94691ffd742ffcf0edf1f010800000508000001e2f6b7e2efde9cf505a2e5a19cfafd8b04b0afdbe097db01c69db695e1559fbce308f4ff0ad92f080000050800000508000000000000000000000000000000000000000000000000000005080000000000000000000000000000000000000000000005080508050805080508050805080000000000000000000000000000000000000000000000000000000000000000000000000000000000000508008005080080050800800508008005080508000005080000000000000000000000000000000053020100000508050800000000000000000000000000000000000000000000000000000000000000000000000000000508050800000000000000000508000000000000000000000000050800000000000005080000000000000000000000000000000000000000000000000000000003ba00
    (by decide) ⟨35, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block29 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],59,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r10Block28 (.nil))
    22 618 0x050800000508018104010000050800000508770401000005080508050805080080050800000000050861040100000508000000000000000000000000000005085b040100000508000005084f040100000508050805080508050800000000050800000000000000000000000000000000000000000000000000000000000000000508410401000005080508050805080000000000000000000000000000000000000000000000003f0201c7e292b4cceab95fe4a98d8a8f1ac7b196830ce9c7df0de58904b11101080302000005080508050805080000000000000508000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050805080508050805080508050800000508000000000508000000000000000000000000000000005d02000005085c040200000508000000000000000000000000570200000508560402000005080508050805080508000000000000000000000000000000000000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050805080508050805080b9e85e7e4a3d5c511aba981f9a0e312f2f1bfa8c109a59880b558a1b71bb5110b080000050800000508050800000508000000000508000000000000000000000000000000000000000000000000000005084d04010000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e700
    (by decide) ⟨29, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block30 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],67,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    22 437 0x050805080508050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050805080508000000000000000000000000000000000000000000000000000000000000000000000000050805080000000000000000000000000000000000000508000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050805080000000000000000000000000000000000000000000005080508000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000508000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b200
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block31 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],67,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    19 465 0x050805080508050805080de0e389a7e698e11da0fcc29ed1fd29bc9de995b70cf891f0ab01f5d3f74997018113080000050800000508050800000508000005080508000000000000000000000000000000000000000000000000000005084d04010000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508000005085f0401000005085b02000005085a0402000005080508050816c3dfdfc098dbab2691f29e92c0f10dd3e4c9999905d1f490cf13bfd76f0b0108000005080000050805080000050800000000050800000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000050805080508050805080508050800000000050800000000000000000000000000000000000000000000000000000000000000000000000000000508050805080000000000000000000000000000000000000000000000000000000000000000000000000000050805080000000000000000000000000000050800000000000000000000000005080000000000000508000000000000000000000000000000000000000000000000000000000000000003ce00
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block32 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],59,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r10Block30 (.cons r10Block31 (.nil)))
    27 538 0x0508050805080508050805080508000005080000000000000000000000000000000000005d02000005085c04020000050800000000000000000000000000000508570401000005080508050805080508000000000000000000000000000000000000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050805080508050805080508050800000508000005080000050800000000000000000000000000000000000000000000000000004b02000005084a040200000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050805080508050805080508050800000508000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000508050805080508000000000000000000000000000000000000000000000000000000000000000000000508050800000000000000000000000000000000000000000000000000000000000000000000050805080000000000000000000000000000000000000508000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049700
    (by decide) ⟨29, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block33 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],67,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    24 527 0x050805080508050805080508008005080000610200000508600402000005080000000000000000000000005b02000005085a040200000508050805080000000000000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050875020000050874040200000508050805080508050805080000000005080000000000000000000000000000000005085904010000050800000000000000000000000055020000050854040200000508000000000000000000000000000000000000000000000000000000000000000000000000000000000508050805080508050805085702000005085604020000050800000000000000000000000000000508510401000005080000000000000000000000000000000000000000000000000000000000000000000000000508000005086304010000050805080508050805080508000005080000000000000000000000000000000000000000000000000000000000000000000000000508050800000000000000000000000000000000000000000508050800000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000048c00
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block34 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    18 404 0x050801ad020000050801ac040200000508050805080508050800800508000000000508770401000005080000000000000000000000006f02000005086e0402000005080508050805080508050800000508000000000000000000000000000000000000000005084b04010000050805080508050805080000050805080000050800000000000000000000000000000000000000000000000005084704010000050800800508050805080000000005080508000000000508000000000000000000000000000000000000000000000000000000000508430401000005a7c798c2ecdcbf03c5d7a48cabd9018b9ccf86f50bf5f6d5038725030108000004c1868da8edbc8d13f2fc85e9a5b104c5909af18101ffddf2f703878cb30fdd3d0308000002ee8ce98d8c95cf0cbcf3beb59ae103d6bde6868b72a2f6c516b0f30ee30b01080000050800000000000005080508050800000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039100
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block35 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    25 459 0x0508050805080508050805080508000000000000000000000000000005086504010000050805080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508050805080508050805080080050800000000050861040100000508000000000000000000000000000005085b040100000508000000000000000000000000000000000000000000000000000000000000050800000508790401000005080508050805080508050800000508000000000508000000000000000000000000000000005d02000005085c04020000050800000000000000000000000057020100000508000000000000000000000000000000000000000000000000000000000000000000000000000005080508050800000000000000000000000000000000000000000000000000000000000005080508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050805080000000000000000000000000000000000000000000000000000000000000000000003c800
    (by decide) ⟨36, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block36 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],67,1⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    18 421 0x050805080508050805080508050800000000000000000000000000000508018904470213d2b3bbf5ecc78923a5e7e98192ff7ad9d5aca0b7029e9db6e49146c1eeeb1aefb90f97330b010a0303000005080508050805080508050800000000000000000000000005085704010000050805080508050805080000050800000000000000000000000000000000000000005302000005085204020000050800800508008005080508000005080000000000000000000000000000000000000000000005084d04010000050800800508050800000508000000000000000000000000000000000000050849040100000796a7a9bbcdc6a320f5fea1ef93f36c98a685dbcf1ed7a7c0a713dbbfef72c75d03080000069adfd396c7e6ad0594dac8c3bab705d7d2dfa5c706d28ed8ef14a5e719ab1f0b08000005080000000001a9c8de9cf2c0b504e5a1b8c7adb308e6e0fbc1c906f2ecb5b537f7e509df450b08000005080508000005080000000005080508000005080508000005080000000005080000000000000000000000000000000000000000000000000000000000000000000003a200
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block37 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r10Block35 (.cons r10Block36 (.nil)))
    20 411 0x000005084304010000050805080508050805080508050800000000000000000000000000000508730401000005080508050805080508050800000508000000000000000000000000000000000000000000000000000005084d04010000050805080508050805080000050800000000000000000000000000000000000000000000050849040100000508008005080508050800000000050805080000000000000000000000000000000000000000000000000000050800000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508050805080508050805080080050800000000050871040100000508000000000000000000000000000005086904010000050805080508050805080508000005080000000000000000000000000000000000000000000005080508050805080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block38 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],71,1⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    18 414 0x0508050805080508050805080080050800000000050801a5040100000508000000000000000000000000000005080195044f02010005084a040300000508050805080508050800000000000000000000000005085b0401000005080508050805080508000005080000000000000000000000000000000000000000000000000000570200000508560402000005080080050800800508050800000508000000000000000000000000000051020000050850040200000508008005080508000005080000000000000000000000000000000000004d02000005084c0402000005b49987b899f9fb08d0f39ea5edd10aca94a5f6fb0580f492c50397d18f04e6b701fd1311030a000003e198b0e3c5a8d10acec1f286ca8d09b4aa8ba599059aefcfcf14f087570b0308000005080000000002d2a4a290f7c6bd01aaf4ab85999f01e488cded1bfce104000032cbff8cd5b98b3ed3f3e5f6ef01d8c2b6fd73f2b333956f060000050800000000050805080000000000000000050800000000000000000000000000000000000000000000000000000000000000000000039b00
    (by decide) ⟨35, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block39 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],47,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r10Block32 (.cons r10Block33 (.cons r10Block34 (.cons r10Block37 (.cons r10Block38 (.nil))))))
    23 652 0x05080508050805080508050801f1020000050801f00402000005080000000000000000000000000000050801cf040feb98d3b58fc4a90192b3aab5b1cbc7789380c9fa951293efdbdb0cdaa36f06030100050867040300000508050805080508050800800508000000000000000000006f02000005086e040200000508050805080080050800800508000000000000000067020000050866040200000508008005080080050800800508000000000000000005085f0401000005080080050800800508000000000000050859040100000508050800000508000000000000000000000000000000000000000000000000590200000508580402000002dedcfbb7d9f3d70d9c84d3bfdfa701d9e8f4d6f376e8fe8b1bafdd0a9f0b03080000050800000aaeca82fac7bd930e88f6b3b5b1ed4faefacdb30597f5e311e7450301080000050800000508000000000000000000000000000000000000000000000000000000000000000005085104010000470200000508460402000000000000000000000508050805080508050805080080050800007102000005087004020000050800000000000000000000000069020000050868040200000508050805080508050805080000050800000000000000000000000000000000000000000000490200000508480402000005080508050805080508000000000508050800000000000000000000000000000000000000000000000000000000000005084504010000050800800508050805080000000005080000000000000000000000000000000000000000000000000000410201000005080000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058900
    (by decide) ⟨23, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block40 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩],67,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    24 539 0x0508050805080508050805080508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080508050800000000000000000000000000000000000000000000000000000000050805080000000000000000000000000000000000000000000005080000000000000000000000000000000000000508000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508050800000000000000000000000000000000000000000000000000000000000000000000000000000508050800000000000000000000000000000000000005080000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000508050800000000000000000000000000000000000005080000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049800
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block41 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩],67,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    22 466 0x050805080508050805080508050800000508000000000000050855040100000508000000000000000000000000000005085104010000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508050805080508050801b8a0c2e5b1f98f02cc96c9c59af917fac698850aa7f7db03d4b901fd3301080000050800000508050800000508000000000000000000000000000000000000000000000000000000004d02000005084c040200000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080508050805080508050805080000050805080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080508050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050805080000000000000000000000000000000000000000000005080000000000000000000000000000000000000000000005080000000000000508000000000000000000000000000000000000000000000000000000000000000003cf00
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block42 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨59,1,false⟩],67,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    21 495 0x050805080508050805080508050800000508000000000508590401000005080000000000000000000000005502000005085404020000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005086b02000005086a040200000508000005086304010000050805080508000005080000050800000000000000000000050853040100000508000000000000000000000000000005084f0401000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508050805080508050805080508000005080508000005080000000000000000000000000000000000000000000000004d020100000000000000000000000000000000000000000000000000000000000000000000000005085d02000005085c040200000508050800000000000000000000000000000000000000000000000000000000000005080508000000000000000000000000000000000000000000000000000000000000000000000000000005080508000000000000000005080000000000000508000000000000000000000000000000000000000000000000000000000000000003ec00
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block43 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨53,1,false⟩],71,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    22 529 0x05080000050801850401000005087b02000005087a0402000005080508050805080080050800000000050863040100000508000000000000000000000000000005085d04010000050805080508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508050805080508050805080508000000000000000000000000000005085904010000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508710200000508700402000005086902000005086804020000050805080508059df7bdedbfa1d9d32a8e9bf6e391f9bd1698a687d7ba970ae888b599d908d6b9d503bca506e51708000005080000000005080000000000000000000000000000050857040100000508000000000000000000000000530201000005080000000000000000000000000000000000000000000000000000000000000000000005080000050869040100000508050805080508050800000508000000000000000000000000000000000000000000000000000000000000000000000508050800000000000000000000000000000000000000000508050800000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000048e00
    (by decide) ⟨35, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block44 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨53,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r10Block43 (.nil))
    21 503 0x0508050805080508050805080508000000000000000000000000000005087504010000050805080508050805080508000005080508000000000000000000000000000000000000000000004f02000005084e04020000050805080508050800000508000000000000000000000000000000004b02000005084a04020000050800800508050805080000000005080508050800000000000000000000000000000000000000000000000000000000000047020000050846040200000508050805080000000005080508000000000508000000000000000000000000000000000000000000000000000005084304010000050805080000050800000000050800000000050800000000000000000000000000000000000000000000000000000000000000000508050805080508050805086d02000005086c0402000005080000000000000000000000006502000005086404020000050805080508050805080508000000000508050805080000000000000000000000000000000000000000000000000000000000000000000047020100000508050805080508000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f400
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block45 : (⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],65,1⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    16 440 0x050805080508050851c5d8d9bad8adaf38c9fc94f296ad04b498f8d5c701a4ffe2eb02988d3b13010800000508000005080000000000000000000000000000000000000000000053020000050852040200000508050805084ed697b4dbabddcb01f8f3b9fff48fa5018edf97a9faed1ece99baf707b3ba93029c8b4f1103010a000005080000050800000000000000000000000000000000000000004f02000005084e0402000005080080050800800508050800000508000000000000000000000000000000000000000005084904010000050859bed9fed5f582bf60b1a4ebd086e151dadfabf8c901cadf9fbb01cfde87368701fd1f0b010a00000508000000000508050800000000000000000000000000000000000000000000470200000508460402000002a0c8ae8590bedf03a5bfdbbfacc10285ccbfd1b774f6abdf1ccfa518b70b0108000005080508050805080508000000000000000005080000000035baffe9ce89c2f524d9eef3aafd9b09c9c1a6a8bb50edbc8d0fecbf0783030108000005080000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000003b500
    (by decide) ⟨32, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block46 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    26 549 0x0508050805080508050805080508000000000000000000000000000005087104010000050805080508050805080508000005080000000000000000000000000000000000000000000000004d0201000005080508050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050801990200000508019804020000050800000508018b040100000508050805080508008005080000000005086d040100000508000000000000000000000000670200000508660402000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800000508018b04010000050801810200000508018004020000050805080508050800800508000067020000050866040200000508000000000000000000000000610200000508600402000005080000000000000000000000000000000000000000000000000508000005087d0401000005080508050805080508008005080000000005085f040100000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000050805080508050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508050800000000000000000000000000000000000000000000000000000000000000000000000004a200
    (by decide) ⟨36, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block47 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],67,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r10Block46 (.nil))
    20 582 0x050805080508050805080508050800000000000000000000000000000508018304010000050805080508050805080000000000000000000000000000000000000000000000000000000000005502000005085404020000050805080508050805080000050800000000000000000000000000000000510200000508500402000005080080050800800508000005080000000000000000000000000000000005084b040100000508008005080508000005080508000005080000000000000000000000000000000000004702010000050805080000050800000000050800000000050805080000000000000000000000000000000000000000000000000000000000000000000000000000000005080000050801c10401000005080508050805080508008005080000000005080181040100000508000000000000000000000000770200000508760402000005080508050805086ea482b8fab2c5cd0195a999f6ea97f3638fa6a19dff04c1f68d8d01ac95974da147030800000508000005080000050800000000000000000000000000000000000000000000000005084f04010000050805080508050800000508000000000000000000000000000000000000000000004b0201aaf1b1ca95c0bb02f9e6c784dbe105f2b8acb6e102fdc5cda7018bd6dd1de55d1f0b010a0302000005080080050805080508000000000000000000000000000000000000000000000000000000000508000000000508000000000000000000000000000000000000000000000000000000000000000000000000000004c300
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block48 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],77,1⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    17 465 0x0508050805080508050805080080050800000000050801cb04010000050800000000000000000000000001b3020000050801b20411ab8eb785e0f5d14ffaf59ebae4f9039f968882c105fe8387f904ebe99f02b9cb290b03010a0301000508590404000005080508050805080508008005080000000000000000000000000508650401000005080508050800800508008005080000000000000000000005085f04010000050800800508008005080080050800000000000059020000050858040200000508008001c19f9ba7de85c1cb03b0c99094c8f9b501f59ed285a7ad019092909adf0be8d4c503c5ad01b1170800000508000005080000000000000000000000000000000000000508530401000001a3eac2c3f7a6cecb0283bac9d1f794b304b2e1a69e9fbb01e7b0dcc09104f199e30390ab05c921080000050800000508000000000000000000000000000053020000050852040200000197adf4d1a3a4e301b0b6bba0ffdf4fb3edf1a90cfedea901f5ff04b1110108000005080000298fa0c1988d81f3018ea081e1c28ab703f0baf490febf018bf9c886e93f8fc39904defb450308000000000000050800000000000000000000000000000000000000000000000000000000000003ce00
    (by decide) ⟨38, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block49 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],53,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r10Block47 (.cons r10Block48 (.nil)))
    22 658 0x0508050805080508050805080508000000000000000000000000028d0200000508028c0401890201000508018604040000050805080508050805080080050800000000000000000000000005087d040100000508050800800508008005080000000000000000750200000508740402000005080080050800800508008005080000000000006b02000005086a040200000508008005080080050800000000000005086304010000050800800508000000000508610401000073aef1a5a0f58fa37da9cb8185bbdb01f7f38888fead0195e0c5dacf0699e88904c4c305bf0108000005081490b4969bfdd68d11fe8afe80a2f9049faaa18a976a949b8b01cc9101d103010800000000000000000000000000000000000000000000000000000000000000000000000005085f04010000050800000000000000000000000000000000050859040100004d02000005084c04020000050805080508050805080508050800000000000000000000000001a3020000050801a20453020100050851040400000508050805080508050805080000000000000000000061020000050860040200000508050805080080050800000000000000005b02000005085a0402000005080080050800800508000000000000000000000000000000000000000000005502000005085404020000050800800508050800000508000000000000000000000000510200000508500402000005080508000005080000000000000000000000000000000005084f0401000005b3e0d696a2a9c713e89385f2faab02c2d896ff8f639ac1b904cfb505c93d01080000050800000508050800000000000005080000000000000000000000000000000000000000000000000000000000000508490401000000000000000000000000058f00
    (by decide) ⟨26, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block50 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],79,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    20 513 0x050805080508050805080508008005080000018b0200000508018a0402000005080000000000000000000000007f02000005087e0402000005080508050805080508050800000508000000000000000000000000000000000000000000005302010000050805080508008005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080508050805080508050800800508000001810200000508018004020000050800000000000000000000000000000508750401000005080508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050805080508050805080508000075020000050874040200000508000000000000000000000000000005086b0401000005080000000000000000000000000000000000000000000000000000000000000000000000000000000005080508050805080508050800800508000000000508690401000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508050805080508050805080508000005080000000000000000000000000000000000000000000000000000000000000000000000000000000003fe00
    (by decide) ⟨39, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block51 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],71,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r10Block50 (.nil))
    20 584 0x05080508050805080508050800800508000001ad020000050801ac040200000508000000000000000000000000019b0200000508019a044f02010005084d04040000050805080508050805080080050800000000000000000000000005085d04010000050805080508008005080080050800000000000000005902000005085804020000050800800508008005080508000005080000000000000000000000000000000000005302000005085204020000050800800508050800000508000000000000000000000000000000004f02000005084e0402000004c89d82d4a4c4cb06f4e6d3a6cde501e5efdaad8f1e9beef1039a9701db110b08000002cc9ac5a3b0b18501af88d6a6b8bb01dcea9a898d01aa90f4b701b7f4b132cf450108000005080000000005080508000000000000050800000000050800000000000000000000000000000000000000000000000000000000000000000000000005080508050805080508050805080000000000000000000000000000050801910401000005080508050805080508000000000000000000005b02000005085a04020000050805080508008005080508000000000000000000000000000000000000000000000000000000000000050855040100000508008005080080050805080000050805080000050800000000000000000000000000000000000005084f040100000508008005080508000005080000000000000000000000000000000000000508000000000000000005080000000000000000000000000000000000000000000000000000000004c500
    (by decide) ⟨35, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block52 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r10Block51 (.nil))
    23 604 0x050805080508050805080508050800000000000000000000000001ed020000050801ec047f02010005087604040000050805080508050805080080050800000000000000000000000005087504010000050805080080050800800508008005080000000000000000000005086d040100000508008005080080050800800508000000000000650200000508640402000005080080050800800508000000005f02000005085e040200000508008005080000000005085d040100000189c992e292aef5049bd9898fb7c553f8f09eff078dccf101cb9b5d0b010800000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005085504010000050805080508050805080508050800000000000000000000000001b1020000050801b00459020100050858040400000508050805080508050800800508000000000000000000006502000005086404020000050805080508008005080080050800000000000000005f02000005085e040200000508008005080080050805080000050800000000000000000000000000000000000000000000000000000000590200000508580402000005080080050805080000050800000000000000000000000000000000000005085304010000050805080000050800000000000000000000000000005302000005085204020000569693a1d18f8d73b5b0f5c7bd71868cfedd05a9aab9059b030600000508000005080000000005080000000000000000000000000000000000000000000000000000000000004d02000005084c04020000000000000000000004d900
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block53 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],53,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r10Block52 (.nil))
    24 550 0x05080508050805080080050800800508050800000000000000000000000004ad020000050804ac04029902010005080296040400000508050805080080050800800508008005080000000000000000000001a5020000050801a4040200000508050800800508008005080080050800000000000000000000050801950401000005080080050800800508008005080000000000000000050801850401000005080080050800800508000000007b02000005087a04020000050800800508000079020000050878040200000000000000000000750200000508740402000005080000000000000000000000000000000005086b04010000050805080508050805080508050800000000000000000000000002910200000508029004018902010005080188040400000508050805080508050800800508000000000000000000007f02000005087e040200000508050800800508008005080000000000000000750200000508740402000005080080050800800508008005080000000000006b02000005086a0402000005080080050800800508000000000000050863040100000508008005080000630200000508620402000005087b9d9bc8f986dbd348f4d88d97a6f116c9a5a5e6b30ad8a18ebb01d8d2d11c855d0108000005080000000000000000000000000000000000000000000000000000000000000000000005085f040100000508000000000000000000000000000000000508590401000000000000000004a300
    (by decide) ⟨26, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block54 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r10Block40 (.cons r10Block41 (.cons r10Block42 (.cons r10Block44 (.cons r10Block45 (.cons r10Block49 (.cons r10Block53 (.nil))))))))
    25 569 0x000005080508008005080080050800800508008005080000000000000000000000000508028d04010000050800800508008005080080050800800508000000000000000001e7020000050801e60402000005080080050800800508008005080000000000000000050801c10401000005080080050800800508000000000000050801ab0401000005080080050800000000050801a704010000050800800508008005080000000000000508019f040100000508000000000000000000000000000000000508018f047db0f2c5c2efdf1bf2fdd4c5c6af0491f7ecd0e901ed8ef7e108878b06fd0b0308030100050847040300000000000000000000050801d5020000050801d40402000005080508050805080508008005080000000005080189040100000508000000000000000000000000000005087d04010000000041020000050840040200000000000005080508050805080508050800800508000000000508670401000005080000000000000000000000006102000005086004020000050805080508050805080508000000000508050800000000000000000000000000000000000000000000000000000000000045020000050844040200000508050805080508050800000000050800000000000000000000000000000000000000000000000000000000410201000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b600
    (by decide) ⟨21, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block55 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],37,5⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r10Block11 (.cons r10Block12 (.cons r10Block13 (.cons r10Block16 (.cons r10Block17 (.cons r10Block18 (.cons r10Block20 (.cons r10Block22 (.cons r10Block23 (.cons r10Block24 (.cons r10Block25 (.cons r10Block26 (.cons r10Block27 (.cons r10Block29 (.cons r10Block39 (.cons r10Block54 (.nil)))))))))))))))))
    29 607 0x000000000000000000000000000005080508000000000000000000000000000000000508050800000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508050805080508050805080080050800800508000000000000050801950401000005080000000000000000000000000000050801870412aed3d2a699ecb33b85d896d699cd4ba4d8bcfcf121a8f692f501edf58905f7110b0803020000050805080508050805080080018992f9abb1fbb12be195bfc2e30bfae495cb02ffe391028fef028b110b080000050800000000000000000000000000000000000000000000000005085504010000050805080508050827a5e9c1a5baa18b018992f9abb1fbb1028494dafbd0f717e0fef2bd0eae808b01b3d92f03080000050800000000000000000000000000000000000000000000000000000000000005085104010000000000000000000005084304010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004dc00
    (by decide) ⟨18, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r10Block56 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩],17,10⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r10Block2 (.cons r10Block3 (.cons r10Block8 (.cons r10Block55 (.nil)))))
    31 401 0x0000000000000000000005080000000000000000050800000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080508000000000000000000000000000000000000050800000000000000000000000000000000000005080000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038e00
    (by decide) ⟨8, rfl⟩ (by decide +kernel)

theorem target_r10_closed : (⟨[⟨3,1,true⟩,⟨11,1,false⟩],17,10⟩ : Box).ClosedBelow (10 ^ 21) := r10Block56

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block0 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],59,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    20 405 0x050805080080050800800508000000000000000000000000000000000000000000000000000000000000000000000000050800000000000000000000000000000000000005080080000000000000000000000000000000000000000000000000000005080080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508008000000000000000000000000000000000050800800000000000000000000000000000000000000000050800800000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000000000508008000000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨29, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block1 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],47,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block0 (.nil))
    24 667 0x05080508008005080080050800800508008005080508000005080508000005080000050800000000000000000000000000000000000000000000000000000000000000000508470401000005080508008005080080050800800508008005080508000005080000050800000000000000000000000000000000000000000000000000000000000005084504010000050805080080050800800508000000000000000000000000000000000000000000000000000000000508050800800000000000000000000000000000000000000000000000000508008000000000000000000000000005080080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080000000000000000000000000000000000000508008000000000000000000000000000000508008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800800000000000000000000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000508050800000000000005080000000000000000000000000000050800000000000000000000000000000508050800000000000005080508000005080000000000000000050800000000000000000000000000000000059800
    (by decide) ⟨23, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block2 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],41,6⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block1 (.nil))
    26 567 0x00000508008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000005080508000000000000050800000000000000000000000000000508000000000000000000000000000000000000000000000000000005080000050800000000000000000000000000000000050800000000050800000000000000000000000000000000000000000000000005080000000005080000000000000000000000000000000000000508000000000000000000000508000000000000050800000000000000000000000000000000000000000508008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080000000000000000000000000000000005080508000000000000050800000000000000000508000000000000000000000000000000000000000005080508000000000000000000000000050800000000050800000000000000000000000005080508000000000000000000000000000000000000050800000000000000000508000000000000000000000000000000000000050805080000000000000000000000000000000000000000000004b400
    (by decide) ⟨20, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block3 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    22 633 0x05080508008005080080050800800508050800000000000000000000000000000000000000000000000000000000000000000000000000000000050800800508008000000000000000000000000000000000000000000000000000000000000005080080000000000000000000000508008000000000000005080080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080080000000000000000000000000000000000000000000000508008000000000000000000000050800800000000000000000000000000000000000000000000000000508000000000000000000000000000000000000050800800000000000000000000000000000000000000000050800000000000005080000000000000000000000000000000000000000000000000000000005080000000000000000000000000000000000000000000000000508000000000000000000000000000000000508000000000000000005080000000000000000000000000000000000000000050800800000000000000000000000000000000000000000000000000000050800800000000000000000000000000000000000000000000000000000050800000000000000000000000000000000000000000508000000000000050800000000000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000508000000000000000005080000050800000000000000000508000005080000000000000000000000000000000000000000000004f600
    (by decide) ⟨26, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block4 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],59,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    21 582 0x0508008005080080050800800508008005080080050805080000050800000000000000000000000000000000000000000000000000004d02000005084c040200000508008005080080050800800508008005080080050805080000050800000000000000000000000000000000000000000000000005080080050800800508008005080000000000000000000000000000000000000000000000000000050800800000000000000000000000000000050800800000000000000000000000000508008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080080050800800508008005080080050800000000050800000000000000000000000000000000000000000000000000000000000000000508008005080080050800800000000000000000000000000000000000000000050800800000000000000000000000000000000000000000000000000508008000000000000005080080000000000000000000000000000005080000000000000000000000000000000000000000000005080080000000000000000000000000000000000508008000000000000000000000000005080080000000000000000000000000000005080000000000000000000000000000050800800000000000000000000000000000000000000000000000000000000000000000000000000000000005080000000000000000000005080000000000000000000005080000000005080000000000000000000000000000000000000000000004c300
    (by decide) ⟨29, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block5 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],47,5⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block4 (.nil))
    22 561 0x00000508008005080080000000000000000000000000000000000000000000000000000000000000000005080080000000000000000000000000000000000508008000000000000005080080000000000000000000000000000005080000000000000000000000000000000000000508008000000000000000000000000000000000000000000508008000000000000000000000000000000000000000000508000000000000000000000508000000000000000000000000000000000000050800000000000000000000000000000508000000000508000000000000000005080000000000000000000000000000000005080080000000000000000000000000000000000000000000000000050800000000000005080000000000000000050800000000000005080000000000000000050805080508000005080000000000000000000000000000000000000508008000000000000000000000000000000000000000000000000000000508008000000000000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000050805080000000000000508000000000000050800000000000000000000000000000508000005080000000000000000000000000000000000000000000000000508000000000508050800000508000000000000000005080508000000000000000000000000000000000508050800000000050800000000000005080000000000000000000000000000000004ae00
    (by decide) ⟨23, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block6 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],59,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    20 439 0x0508008005080080050800800000000000000000000000000000000000000000000000000000000005080080050800800000000000000000000000000000000000000000000000000508008000000000000000000000000000000000000005080080000000000000000000000000000000000000000000000000000005080000000000000000000000000000000000000508008000000000000000000000050800800000000000000000000005080000000000000000000005080080000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080000000000000000000000000000000000000000000000000000050800000000000000000508000000000000000000000000000000000000000005080080000000000000000000000508008000000000000000000000000000000000000000000508000000000000000000000508008000000000000000000000000000000508000000000000050805080000000000000000000005080508000005080000000005080000000000000000000000000000000000000508000000000000000000000000000003b400
    (by decide) ⟨29, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block7 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    20 458 0x050800800508008005080080050800800508008005080508000005080508000005080000000000000000000000000000000000000000000000000000470201000005080080050800800508008005080080050800000000000000000000000000000000000000000000000000000000050800800508008000000000000000000000000000000000000000000508008000000000000000000000000000000000000005080080000000000000050800800000000000000000000005080000000000000000000000000000000000000000000005080080050800800000000000000000000000000000000000000000000000000000000000000508008000000000000000000000000000000000000005080080000000000000050800800000000000000000000005080000000000000000000000000000050800800000000000000000000000000508008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000003c700
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block8 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩],47,5⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block6 (.cons r11Block7 (.nil)))
    28 625 0x0508008005080080050800800508008005080080050800800508000000000000000000000000000005085304010000050800800508008005080080050800800508008005080000050800000000000000000000000000000000000000000000000000004b02000005084a04020000050800800508008005080080050800800508008005080000050800000000000000000000000000000000000000000000000005080080050800800508008000000000000000000000000000000000000000000000000000000000050800800000000000000000000000000000000000000508008000000000000005080080000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080080000000000000000000000000000000000508008000000000000000000000000000000000000000000508008000000000000000000000000000000000000000000000000000000000050800000000000000000000000000000000000005080080000000000000000005080508000000000000050800000000000000000000000000000000000000000000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080508000000000000050805080000050800000000000000000508050800000000000000000000000005080000000000000000000000000000000005080508000000000508000000000508000000000508050800000000000000000000000005080508000000000000000000000000000000000000000004ee00
    (by decide) ⟨23, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block9 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    20 436 0x0508008005080080050800800508008005080080050805080000050805080000050800000000000000000000000000000000000000000000000000004702010000050800800508008005080080050800800508000000000000000000000000000000000000000000000000000000000508008005080080000000000000000000000000000000000000000000000508008000000000000000000000000000000000000005080080000000000000050800800000000000000000000005080000000000000000000000000000000000000000000005080080050800800000000000000000000000000000000000000000000000000000000000000508008000000000000000000000000000000000000005080080000000000000050800800000000000000000000005080000000000000000000000000000050800800000000000000000000000000508008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080000000000000000050800000000000000000000000000000508000000000508000000000000000000000000000000000000000003b100
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block10 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    23 583 0x050800800508008005080080050800800508008005080080050800000000000000000000000053020000050852040200000508008005080080050800800508008005080080050800800508000000000000000000000000000005084d040100000508008005080080050800800508008005080080050800000508000000000000000000000000000000000000000000000000000005080080050800800508008000000000000000000000000000000000000000000000050800800000000000000000050800800000000000000508008005080000050800000000000000000000050800000000000000000000000000000000000000000000000000000508008005080080050800800508008005080080050800000508000000000000000000000000000000000000000000000000050800800508008005080080000000000000000000000000000000000000000000000508008000000000000000000000000000000000000005080080000000000000050800000000000000000000000000000508008005080080000000000000000000000000000000000000000005080080000000000000000000000000050800800000000000000000000000000000000000000000000000000000000000000000000000000000050800800000000000000000000000000508000000000508008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800000000050800000000000000000000000000000000000000000000000004c400
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block11 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block9 (.cons r11Block10 (.nil)))
    25 529 0x05080080050800800508008005080080050800800508008005080000000000000000000000006302000005086204020000050800800508008005080080050800800508008005080080050800000000000000000000000057020000050856040200000508008005080080050800800508008005080080050800800508000000000000000000000000510200000508500402000005080080050800800508008005080080050800800508008005080000000000000000000000004f02000005084e04020000050800800508008005080080050800000000000000000000000000000000000000000000000000000000000005080080000000000000000000000000000005080080000000000000000000000000050800800000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000508008000000000000000000000000000000000000000000000000005080080000000000000000000000000000000000000050800800000000000000000000000000000000005080000000000000000000005080080000000000000050800800000000000000000000000000000050800000000000000000000050805080000000000000000000005080080000000000000000000000508000005080000000005080000050800000000050800000000000005080508000000000000000000000000000000000000048e00
    (by decide) ⟨26, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block12 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],67,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    23 557 0x050800800508008005080080050800800508008005080080050800000000000000000000000000000508530401000005080080050800800508008005080080050800800508008005080000000000000000000000005102000005085004020000050800800508008005080080050800800508000000000000000000000000000000000000000000000508008005080080000000000000000000000000000005080080000005080000000000000000000000000000000000000508000000000000000000000000000000000000050800800508008005080080050800800508008005080000050800000000000000000000000000000000000000000000000000000508008005080080050800800000000000000000000000000000000000000000000005080080000000000000000005080080000000000000050800800508000000000508000000000000000000000000000000000508000000000000000000000000000000000000000000000000000005080080050800800000000000000000000000000000000000000000000005080080000000000000000000000000000000000000050800000000000000000508008000000000000005080080000005080000000000000000000000000000000000000000000000000000000000000000000000000000050800800000000000000000000000000000000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000004aa00
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block13 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],59,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block12 (.nil))
    27 684 0x050800800508008005080080050800800508008005080080050800000000000000000000000001810200000508018004430203000005080080050800800508008005080080050800800508008005080000000000000000000000006d02000005086c0402000005080080050800800508008005080080050800800508008005080000000000000000000000000000050863040100000508008005080080050800800508008005080080050800800508000000000000000000000000000005085f040100000508008005080080050800800508008005080080050800800508000000000000000000000000000005085704010000050800800508008005080080050800800508008005080000000000000000000000000508008005080080000005080000000000000000000000000000000000000000050800800000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000508008005080080050800800508008005080080050800800508000000000000000000000000670200000508660402000005080080050800800508008005080080050800800508008005080000000000000000000000005f02000005085e0402000005080080050800800508008005080080050800800508000000000000000000000000000005085b04010000050800800508008005080080050800800508008005080080050800000000000000000000000053020100000508008005080080050800800508008005080000000000000000000000000000000000000000000005080080050800800000000000000000000000000000050800800508000000000508000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000005a900
    (by decide) ⟨29, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block14 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    26 408 0x0508050800800508008005080080050800800508008005080000000000000000000000000000050801a90459020100050854040300000508050800800508008005080080050800800508008005080000000000000000000000000189020000050801880402000005080080050800800508008005080080050800800508008005080000000000000000000000007b02000005087a0402000005080080050800800508008005080080050800800508000000000000000000000000750200000508740402000005080080050800800508008005080080050800800508008005080000000000000000000000006902000005086804020000050800800508008005080080050800800508008005080080050800000000000000000000000063020000050862040200000508008005080080050800800508008005080080050800000000000000000000000005080080050800800508008005080000000000000000000000000000000000000508050800000000000000000000000000000000000000000000000000000000000000000000000000000000039500
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block15 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],37,7⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block3 (.cons r11Block5 (.cons r11Block8 (.cons r11Block11 (.cons r11Block13 (.cons r11Block14 (.nil)))))))
    26 526 0x05080508008005080080050800800508008005080080050800000000000000000000000001bb020000050801ba046102010005085d0404000000000000000000000000000000000000000000000000050800800000000000000000000000000000000000000508050800000000000000000000050800000000050800000000050800000000000000000000000000000508000000000000000000000000000000000000000000000000000005080000000005080000000005080000000005080000000000000000000005080508000000000000050800000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800000000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050805080000000005080000000000000000000005080508000000000000050800000000000000000000000000000000000000000000000000000000000000000000050800000000000000000000050800000000000000000000000000000000000000000000000005080000000000000508000000000000000000000000000000000000000005080000000000000000050800000000000000000000000000000508000000000000050800000000000000000000000000000000000000000000048b00
    (by decide) ⟨18, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block16 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],59,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    21 675 0x050805080080050800800508008005080080050804dc9be3d3a2e3d5e10e91c79cbcb49dcd14c8d6b9e0ade503ebffd7b3c903b4d0f514bf1303080000050800000000050800000000000000000000000000000000000000000000000000000000000000000000000005084904010000050800800508008005080080050800800508050800000000000000000000000000000000000000000000000000000000000000000000000000000000050800800508008005080080000000000000000000000000000000000000000005080080000000000000000000000000000000000000000000000000050800800000000000000508008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800800508008005080080050800800000000000000000000000000000000000000000000000000000000000000000000000000508008005080080000000000000000000000000000000000000000000000000000000000000050800800000000000000000000000000000000000000508008000000000000005080080000000000000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000508008000000000000000000000000000000000050800800000000000000508008000000000000000000000050800000000000000000000050800800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000005080000000000000000000005080000000005080000000000000000000000000000000000000000000005a000
    (by decide) ⟨29, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block17 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],47,5⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block16 (.nil))
    24 643 0x00000508008000000000000000000000000000000000000000000000000005080080000000000000000000000508008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080080000000000000000000000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000508000000000000000000000000000005080000000005080000000000000000000000000000000005080080000000000000000000000000000000000000050800000000000000000000000000000000050800000000000000000000000000000000000000000508000000000000000000000000000005080000000005080000000000000000000000000000050800000000050800000000000000000508000005080000000000000000000000000000000000000508008000000000000000000000000000000000000000000508008000000000000000000000000000000000000000000000000005080000000000000000000000000000000000000000000000000000050800000000000000000000050800000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000005080000000005080000000000000000000005080000000000000000000000000000000000000000000005080000000000000000000005080000000000000000000000000000000000000000000005080000000005080000000000000000050800000000000000000000000000000508000000000000050800000000000000000000000000000000058000
    (by decide) ⟨23, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block18 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],41,7⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block17 (.nil))
    24 411 0x000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800000000000000000000050800000000000000000000000000000000000000000000050800000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000050800000000000000000000050800000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000039800
    (by decide) ⟨20, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block19 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],53,5⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    22 405 0x050800800000000000000000000000000000000000000000000000000000000000000508008000000000000000000000050800800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508008000000000000000000000000000000000000000000508008000000000000000000000050800000000000005080000000000000000000000000508000000000000000000000000000005080000050800000000050800000000000000000000000000000000050800800000000000000000000000000000050805080000000000000508000000000000000000000000050800000000000000000000000000000508000005080000000005080000000000000000000000000000050805080508000005080000000000000000000000000000000000000508000000000508000000000508000000000000000000000508050800000000000000000000050805080000000000000000000000000508050800000000000000000508000000000000000000000000039200
    (by decide) ⟨26, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block20 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],59,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    25 585 0x05080080050800800508008005080080050800800508000005080000000000000000000000000000000000000000000000000508008005080080050800800000000000000000000000000000000000000000050800800000000000000000000000000000000000000000000000000000050800800000000000000000000000000508008000000000000000000000000000000000000000000508000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508008000000000000000000000000000000000000000000000000005080080000000000000000000000000050800800000000000000000000000000000000005080000000000000000000005080080000000000000050800800000000000000000000000000000000000000000000000000000000000000000000000000000000005080000000000000000000005080000000000000000000005080000000005080000000000000000000000000000000000000000050800800000000000000000000000000000000005080080000000000000050800800000000000000000000005080000000000000000000005080080000005080000000000000000000000000000000000000000050800000000000000000000000000000000000005080000000005080000000000000000000005080000000005080000000000000000000000000000000000000508050800000508000000000508000005080000000005080000000000000508000000000000000000000000000004c600
    (by decide) ⟨29, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block21 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    22 516 0x0508008005080080050800800508008005080080050805080000050800000508000000000000000000000000000000000000000000000000000005084d0401000005080080050800800508008005080080050800800508050800000508000005080000000000000000000000000000000000000000000005080080050800800508008005080080050800000000000000000000000000000000000000000000050800800000000000000000000000000000050800800000000000000000000000000508008000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080080050800800508008005080080050800000000000000000000000000000000000000000000000000000508008005080080000000000000000000000000000005080080000000000000000000000000050800800000000000000508000000000000000000000000000005080080000000000000000000000000000000000000050800800000000000000508008000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000005080080000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000508000000000000000005080000000000000000000000000000000000000000048100
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block22 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block19 (.cons r11Block20 (.cons r11Block21 (.nil))))
    30 737 0x050800800508008005080080050800800508008005080000000000000000000000005b02000005085a0402000005080080050800800508008005080080050800800508008005080000000000000000000000005102000005085004020000050800800508008005080080050800800508008005080000050800000000000000000000000000000000000000000000000000004b0207ee9cafb2f8d7c312a591f6b2bee90bffd092a3c301b2f58ed116cde719ab0b010803020000050800800508008005080080050800800508008005080000050800000000000000000000000000000000000000000000000000000508008005080080000000000000000000000000000000000000000005080080000000000000000000000000000000000000050800800000000000000508008005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800800000000000000000000000000508008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800000000050800000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000005080000000005080000000000000000000000000000000000000000050800000000000000000000000000000000000000000508050800000000000000000000000000000000050805080000000000000000000000000000050800000000000000000000000000000000000000000000000005080508000000000000000000000000050800000000000000000000000000000508050800000000000000000000000005080000000000000000000005080000000000000508000000000000000000000000000000000000000005de00
    (by decide) ⟨21, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block23 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨53,1,false⟩],59,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    20 453 0x05080080050800800508008000000000000000000000000000000000000000000000000000000508008000000000000000000000000000000000000000000000000005080080000000000000000000000000050800800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800800000000000000000000005080080000000000508000000000000000000000000000000000508000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000005080000000000000508000000000000000000000000000005080000000005080000000000000000000000000000000000000000050800800000000000000000000005080080000005080000000000000000050800000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000508000000000000050800000000000000000000000000000508000000000000000000000000000000000000000000000508050800000508000000000000000000000508000000000000000000000000000003c200
    (by decide) ⟨29, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block24 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    20 488 0x050800800508008005080080050800800508008005080508000005080000050800000000000000000000000000000000000000000000490200000508480402000005080080050800800508008005080080050805080000000000000000000000000000000000000000000000000000000000000000000005080080050800800508008000000000000000000000000000000000000000000000050800800000000000000000000000000000000000000508008000000000000005080080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508008005080080050800800000000000000000000000000000000000000000050800800000000000000000000000000000000000000000000000000508008000000000000005080080000000000000000000000508000000000000000000000000000005080080000000000000000000000000000000000000050800800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800000000050800000000000000000000000000000000000000000000000003e500
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block25 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    22 685 0x050800800508008005080080050800800508008005080000000000000000000000005502000005085404020000050800800508008005080080050800800508008004d7faadecc0bcdfb90ce1f68abda4d99708a4c0f08e809d03c4d0a8ed8735fb839b06e9a10ad30b03010a000005080000050800000508000000000000000000000000000000000000000000000000000000004f02000005084e040200000508008005080080050800800508008005080080050805080000050800000000000000000000000000000000000000000000000000004d02010000050800800508008005080080000000000000000000000000000000000000000000000508008000000000000000000508008000000000000005080080000000000000050800000000000000000000000000000000000000000000000000000000000000000000050800800508008005080080050800800508008005080508000005080000000000000000000000000000000000000000000000000508008005080080050800800000000000000000000000000000000000000000000000000000000005080080000000000000000000000000000000000000000005080080000000000000000000000000050800000000000000000000000000000508008005080080000000000000000000000000000000000000000005080080000000000000000000000000050800800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800800000000000000000000000000508000000000508008000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000005aa00
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block26 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block24 (.cons r11Block25 (.nil)))
    25 627 0x0508008005080080050800800508008005080080050800800508000000000000000000000000650200000508640402000005080080050800800508008005080080050800800508008005080000000000000000000000005902000005085804020000050800800508008005080080050800800508008005080080050800000000000000000000000053020000050852040200000508008005080080050800800508008005080080050800800508000000000000000000000000000005084f040100000508008005080080050800800508008005080000000000000000000000000000000000000000000005080080050800800000000000000000000000000000050800800000050800000000000000000000000000000508008000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000005080080050800800000000000000000000000000000000000000000000000000508008000000000000000000000000000000000000005080080000000000000050800000000000000000000050800800000000000000000000000000508008000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800000000050800000000000000000000000000000000000000000000050805080000050800000000050800000000050800000000000000000000050800000000000000000000000000000508050800000000000000000000000000000000000004f000
    (by decide) ⟨26, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block27 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],61,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    20 409 0x05080080050800800508008005080080050805080000000000000000000000000000000000000000000000000000000000000000000005080080050800800508008000000000000000000000000000000000000000000000050800800000000000000000000000000000000000000508008000000000000005080000000000000000000000000000050800800000000000000000000000000000050800800000000000000000000000000508008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080080000000000000050800000000000000000000000000000000000000000000000000000000000000000508000000000000000000000000050800000000000000000508000000000000000000000000000000000000050800800000000000000000000000000508008000000508000000000000000005080000000000000508050800000000000005080000000000000000000005080000000000000000050800000000000005080508000000000000000000000000039600
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block28 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    22 618 0x0508008005080080050800800508008005080080050800000000000000000000000055020000050854040200000508008005080080050800800508008005080080050800800508000000000000000000000000000005084f0401000005080080050800800508008005080080050800800508050800000508000005080000000000000000000000000000000000000000000000004d0201000005080080050800800508008000000000000000000000000000000000000000000000050800800000000000000000050800800000000000000000000000000508008000000000000005080000000000000000000000000000000000000000000000000000000000000000000005080080050800800508008005080080050800800508050800000508000000000000000000000000000000000000000000000000050800800508008005080080000000000000000000000000000000000000000000000000000000000000050800800000000000000000000000000000000000000000050800800000000000000000000000000508000000000000000000000000000005080080050800800000000000000000000000000000000000000000050800800000000000000000000000000000000000000508008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508008000000000000000000000000005080000000005080080000000000000000000000000000005080000000000000000000000000000000000000000000000000000000000000000050800000000000000000508000000000000000000000000000000000000000004e700
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block29 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],67,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    23 559 0x05080080050800800508008005080080050800800508008005080000000000000000000000000000050851040100000508008005080080050800800508008005080080050800800508000000000000000000000000000005084f0401000005080080050800800508008005080080050800000000000000000000000000000000000000000000050800800508008000000000000000000000000000000508008000000508000000000000000000000000000005080000000000000000000000000000000000000508008005080080050800800508008005080080050800000508000000000000000000000000000000000000000000000000000005080080050800800508008000000000000000000000000000000000000000000000050800800000000000000000000000000000000000000508008000000000000005080080050800000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000005080080050800800000000000000000000000000000050800800000000000000000000000000508000000000000000005080080000000000000050800800000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080000000005080000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000004ac00
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block30 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],59,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block29 (.nil))
    27 680 0x0508008005080080050800800508008005080080050800800508000000000000000000000000000005087d0401000005080080050800800508008005080080050800800508008005080000000000000000000000006b02000005086a04020000050800800508008005080080050800800508008005080080050800000000000000000000000000000508610401000005080080050800800508008005080080050800800508008005080000000000000000000000005f02000005085e04020000050800800508008005080080050800800508008005080080050800000000000000000000000000000508550401000005080080050800800508008005080080050800800508000000000000000000000000000000000000000000000508008005080080000005080000000000000000000000000000000000000000050800800000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000508008005080080050800800508008005080080050800800508000000000000000000000000650200000508640402000005080080050800800508008005080080050800800508008005080000000000000000000000005d02000005085c04020000050800800508008005080080050800800508008005080080050800000000000000000000000000000508590401000005080080050800800508008005080080050800800508008005080000000000000000000000005302010000050800800508008005080080050800800508000000000000000000000000000000000508008000000000000000000000000000000508008005080000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000005a500
    (by decide) ⟨29, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block31 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],71,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    22 443 0x050800800508008005080080050800800508008005080000000000000000000000005b02000005085a04020000050800800508008005080080050800800508008005080080050800000000000000000000000053020100000508008005080080050800800508008005080000000000000000000000000000000005080080000000000000000000000000000005080080050800000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000005080080050800800508008005080080050800800508008005080000000000000000000000000508008005080080050800800000000000000000000000000000000005080000000000000000050800800508008000000000000000000000000000000508008000000508000000000000000000000000000005080080000000000000050800000000000000000000000000000000000000000508008000000000000005080080000000000000050800000000000000000000000000000000050800800508000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000003b800
    (by decide) ⟨35, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block32 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block31 (.nil))
    24 588 0x05080080050800800508008005080080050800800508008005080000000000000000000000000000050801830401000005080080050800800508008005080080050800800508008005080000000000000000000000007702000005087604020000050800800508008005080080050800800508008005080080050800000000000000000000000000000508710401000005080080050800800508008005080080050800800508008005080000000000000000000000000000050865040100000508008005080080050800800508008005080080050800800508000000000000000000000000000005085f04010000050800800508008005080080050800800508008005080000000000000000000000000508008005080080050800800508000000000000000000000000000005080508000000000000000000000000000000000000000000000000000000000000000000000000000005080080050800800508008005080080050800800508008005080000000000000000000000000000050865040100000508008005080080050800800508008005080080050800800508000000000000000000000000000005086104010000050800800508008005080080050800800508008005080080050800000000000000000000000059020000050858040200000508008005080080050800800508008005080080050800000000000000000000000005080080050800800508008000000000000000000000050800800000000000000000050800000000000000000000000000000000000000000000000000000000000004c900
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block33 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    28 430 0x0508050800800508008005080080050800800508008005080000000000000000000000000000050801b104590201000508580403000005080508008005080080050800800508008005080080050800000000000000000000000000000508018d04470202000005080080050800800508008005080080050800800508008005080000000000000000000000007f02000005087e04020000050800800508008005080080050800800508008005080080050800000000000000000000000079020000050878040200000508008005080080050800800508008005080080050800800508000000000000000000000000000005086b04010000050800800508008005080080050800800508008005080080050800000000000000000000000000000508650401000005080080050800800508008005080080050800800508008005080000000000000000000000005d0201000005080080050800800508008005080000000005080000000000000000000000000000000000000000000005080508050800000000000000000000000000000000000000000000000000000000000000000000000000000000000003ab00
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block34 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],67,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    22 405 0x0508050800800508008005080080050800800508008005080000000000000000000000000000050801bf046102010005085f040300000508050800800508008005080080050800800508008005080000000000000000000000000000050801a504530201000508520403000005080508008005080080050800800508008005080080050800000000000000000000000000000508019b044f020200000508050800800508008005080080050800800508008005080000000000000000000000000187020000050801860402000005080080050800800508008005080080050800800508008005080000000000000000000000007d02000005087c0402000005080080050800800508008005080080050800800508008005080000000000000000000000000000050871040100000508008005080080050800800508008005080080050800800508000000000000000000000000670200000508660402000005080508050805080508050805080000000000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block35 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    20 492 0x05080080050800800508008005080080050800800508050805080508050805080000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000470201000005080080050800800508008005080080000000000000000000000000000000000000000000000000000000000000050800800508008000000000000000000000000000000000000000000508008000000000000000000000000000000000000005080080000000000000050800000000000000000000000000000000000005080080050800800000000000000000000000000508008000000000000000000000000000000000000005080080000000000000050800000000000000000000050800800000000000000000000000000508008000000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000050800800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e900
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block36 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩],53,5⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block35 (.nil))
    22 477 0x05080080000000000000000000000000000000000000000000000000050800800000000000000000000000000000000000000508008000000508000000000000000005080000000000000000000005080080000000000000050800800000000000000000000005080000000000000000000000000000000005080000000005080000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080080000000000000000000000508008000000508000000000000000005080000000000000508008000000000000000000000050800000508000000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508050800000000050800000000000000000000000003da00
    (by decide) ⟨26, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block37 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    24 641 0x050800800508008005080080050800800508008005080080050805080000050800000000000000000000000000000000000000005302000005085204020000050800800508008005080080050800800508008005080508050800000000050800000000000000000000000000000000000000000000000000000000000005084d04010000050800800508008005080080050800800508008005080508000000000000000000000000000000000000000000000000000000000000000005080080050800800508008000000000000000000000000000000000000000000000050800800000000000000000050800800000000000000508000000000000000000000000000000000000000000000508008005080080050800800508008005080080050805080000000000000000000000000000000000000000000000000000000005080080050800800508008000000000000000000000000000000000000000000000000000000000050800800000000000000000000000000000000000000508008000000000000000000000000005080000000000000000000000000000050800800508008000000000000000000000000000000508008000000000000000000000000005080080000000000000000000000000000000000000000000000000000000000000000000000000000005080080000000000000050800800000000000000000000000000000000000000000050800000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800000000000000000000000000000508000000000000000000000508000000000508000000000000000000000000000000000000000004fe00
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block38 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩],53,5⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block37 (.nil))
    22 515 0x0508008005080080050800800508008000000000000000000000000000000000000000000000000000000000000005080080050800800000000000000000000000000000000000000000050800800000000000000000000000000000000000000508000000000000000000000508008000000000000000000000000000000000000000000000000000000508008000000000000005080080000000000000000000000508000000000000000000000508008000000000000005080000000005080000000000000000000005080080000000000000000000000000050800000508000000000000000000000000000000000000000000000000050800000000000000000000000000000508000000000508000000000000000005080000000005080000000005080000000000000000000000000000000005080080000000000000000000000000000000000000000000000000050800800000000000000000000000000508000000000000050800800000000000000508008000000000000000000000050800000000000000000000000000000000050800000000050800000000000000000000050800000000000000000000050800000000000000000000050800000000050800000000000005080000000000000000000005080508050800000000000000000508050800000000050800000000000000000000000000000000048000
    (by decide) ⟨26, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block39 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],61,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    22 603 0x05080080050800800508008005080080050800800508008005080508000005080000000000000000000000000000000000000000000000000000000005084f040100000508008005080080050800800508008005080080050800800508050800000508000000000000000000000000000000000000000000004d0201000005080080050800800508008000000000000000000000000000000000000000000000050800800000000000000000000000000000050800000000000000000000000000000508008005080080050800800508008000000000000000000000000000000000000000000000000005080080050800800000000000000000000000000000050800800000000000000000000000000508000000000000000000000508008000000000000000000000000000000508008000000000000000000000000005080000000000000000050800800000000000000508000000000508000000000000000000000000000005080080050800800000000000000000000000000000000000000000050800800000000000000000000000000508000000000000050800800000000000000000000000000508000000000508000000000000050800800000000000000508008000000000000000000000000000000508000000000000000000000508000000000000000000000000000000000000000000000508000000000000000000000000000005080000000000000000000000000000000005080000000005080000000000000000000000000000000000000000000005080000000000000000050800000000050800000000000000000000000004d800
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block40 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],67,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    23 601 0x0508008005080080050800800508008005080080050800800508050800000508000000000000000000000000000000000000000053020000050852040200000508008005080080050800800508008005080080050800800508000000000000000000000000000000000000000000000000510200000508500402000005080080050800800508008005080080000000000000000000000000000000000000000000000000050800800508008000000000000000000000000000000508000000000000000000000000000005080080050800800508008005080080050800800508050800000000000000000000000000000000000000000000000000000000000000000508008005080080050800800000000000000000000000000000000000000000000005080080000000000000000005080080000000000000050800800508000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000508008005080080000000000000000000000000000000000000000005080080000000000000000000000000000000000000050800800000000000000508008005080000000000000000000000000000000000000000000000000000000000000000000005080080000000000000000000000000050800800000050800000000000000000000000000000000000000000000000000000000000000000000000000000508008000000000000000000000000000000000000000000000000000000000050805080000000000000508000000000508000000000000000000000000000000000000000004d600
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block41 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],71,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    21 554 0x0508008005080080050800800508008005080080050800800388f4dce7dad3d1df48e4f3bbb2e9f11cb1c0cfcecd02b6c8c5b113bfd7210301080000050800000000050800000000000000000000000000000000000000000000000000000508570401000005080080050800800508008005080080050800800508008014ef958dc78883c51391b3abfce7b709d19bdbf49701d0e6e0cf57f9cd0ad31f0108000005080000000000000000000000000000000000000000000000000508008005080080050800800000000000000000000000000000000005080080000000000000000005080080050800000000000000000000000000000508000000000000000000000000000000000000000000000000000005080080050800800508008005080080050800800508050800000000000000000000000000000000000000000000000005080080050800800508008000000000000000000000000000000000000000000000050800800000000000000000050800800000000000000508000000000000000000000000000000000000000000000000050800800000000000000000000000000000050800800000000000000000000000000508008000000000000005080000000000000000000000000000000000000000050800800000000000000508008005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080000000000000000000000000000000004a700
    (by decide) ⟨35, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block42 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨61,1,false⟩],67,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    27 422 0x0508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000005087d040100000508008005080080050800800508008005080080050800800508000000000000000000000000000073020000050872040200000508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000005086d0401000005080080050800800508008005080080050800800508008005080508000005080000050805080000000000000000000000000000000000000000000000000000000063020000050862040200000508008005080080050800800508008005080080050800800508000005080000000000000000000000000000000000000000000000000000000000005d02000005085c0402000005080080050800800508008005080080000000000000000000000000000000000000050800800508008005080000000005080508000000000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000003a300
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block43 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    27 494 0x0508050800800508008005080080050800800508008005080080050800000000000000000000000000000000050801a704018ffe89a2b5b9a3ed06b7c48885f88dd102b5a2c3d7f69901ab8ff9b29f1d8dafd701988317030803010005085304030000050805080080050800800508008005080080050800800508008005080000000000000000000000000000000005080187040100000508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000005087904010000050800800508008005080080050800800508008005080080050800000000000000000000000000007502000005087404020000050800800508008005080080050800800508008005080080050800800508000000000000000000000000000000000508670401000005080080050800800508008005080080050800800508008005080080050800000000000000000000000000000000050861040100000508008005080080050800800508008005080080050800800508000005080000000000000000000000000000000000000000000000000508008005080080050800800508000000000000000000000000000000000000050805080000000000000000000000000000000000000000000000000000000000000000000000000000000003eb00
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block44 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block39 (.cons r11Block40 (.cons r11Block41 (.cons r11Block42 (.cons r11Block43 (.nil))))))
    28 708 0x0000050800800508008005080080050800800508008005080080050805080000050800000508050800000000000000000000000000000000000000000000000000000000630200000508620402000005080080050800800508008005080080050800800508008005080508000005080508000000000508000000000000000000000000000000000000000000000000000000005f02000005085e04020000050800800508008005080080050800800508008005080080050805080000000000000000000000000000000000000000000000005702000005085604020000050800800508008005080080050800800508008005080000000000000000000000000000000000000508008005080080000005080000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000005080080050800800508008005080080050800800508008005080080050800000000000000000000000000000000050865040100000508008005080080050800800508008005080080050800800508050800000508050800000000050800000000000000000000000000000000000000000000000000000000000005085d040100000508008005080080050800800508008005080080050800800508000005080000000000000000000000000000000000000000000000005b02000005085a04020000050800800508008005080080050800800508008005080080050805080000050800000000000000000000000000000000000000005302010000050800800508008005080080050800800000000000000000000000000000000000000000000000000508008005080080000005080000000000000000000000000000000005080080050800000508000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000005c100
    (by decide) ⟨26, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block45 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩],59,5⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    20 423 0x05080080050800800508008000000000000000000000000000000000000000000508008000000000000000000000000000000508008000000000000000000000000005080000000000000000000005080080000000000000000000000000000000000000050800800000000000000000000000000000000005080000000000000508008000000508000000000000000005080000000005080000000000000000000005080080000000000000050800000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000508050805080000000000000000050805080000000000000000000000000000000000000000000000000000000000000000000003a400
    (by decide) ⟨29, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block46 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨53,1,false⟩],61,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    20 551 0x050800800508008005080080050800800508008005080508050805080000000000000000000000000000000000000000000000000000000000000000000005080080050800800508008005080080000000000000000000000000000000000000000000000000050800800000000000000000000000000000050800800000000000000000000000000508000000000000000000000000000005080080050800800508008000000000000000000000000000000000000000000000050800800000000000000000000000000000000000000508008000000000000005080000000000000000000005080080000000000000000000000000050800800000000000000508000000000000000005080000000000000000000005080080000000000000000000000000000000000000050800000508000000000508008000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a400
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block47 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],67,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    21 523 0x050800800508008005080080050800800508008005080000000000000000000000000000000000000000000000000000000000000000000000004b02079e91c0d2c9a5b5129ab599c7e3d306c2e6c1b1a90182c8fde702a18101db110108030200000508008005080080050800800508008000000000000000000000000000000000000000000000000000000000000005080080050800800000000000000000000000000000050800800000050800000000000000000000050800000000000000000000000000000508008005080080050800800000000000000000000000000000000000000000000000000000000005080080000000000000000000000000000000000000050800800000000000000000000000000508008000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080080000000000000000000000000000000000000050800800000000000000508008000000000000000000000000000000000000000000000000000000000000000000000000005080080000000000000000000000000000000000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000048800
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block48 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],67,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    20 473 0x050800800508008005080080050800800000000000000000000000000000000000000000000000000508008000000000000000000000000000000508008000000000000000000000000005080000000000000000000005080080000000000000000000000000000000000000050800000000050800000000000005080080000000000000000000000000050800800000000000000000000000000000000000000000000000000000000000000000000000000508008000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000005080080000000000000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d600
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block49 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],67,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    20 522 0x05080080050800800508008005080080050800800508008005080508050800000000000000000000000000000000000000000000000000000000570200000508560402000005080080050800800508008005080080050800800508008000000000000000000000000000000000000000005502000005085404020000050800800508008005080080050800800508008000000000000000000000000000000000000000000000000000000508008005080080050800800000000000000000000000000000000000000000000005080000000000000000000000000000050800800508008005080080050800800508008005080080050805087adb80b7878d9ce702a59eec8eb3dde1209bf2e8898d15a4bfb5bb01c9d29509d90600000508000000000000000000000000000000000000000000000000000000000000000000004f02000005084e040200000508008005080080050800800000000000000000000000000000000005080080050800800000000000000000000000000000050800800000000000000000000000000508000000000000000000000000000005080080050800800508008000000000000000000000000000000000000000000000050800800000000000000000050800800000000000000508000000000000000000000000050800800000000000000000000000000508000000000508000000000000000000000000048700
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block50 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],71,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    20 580 0x05080080050800800508008005080080050800800508008003e0e0e5dda4efe18f0d9299ce8295f9c70aad9881beaf9d068a9ea9cce74dbd8dcb0996a304b12908000002be8fbc8ab0f8e0dd66b9d484a8d48911a0f6f6cb0480db04f30b03010800002584dfb8fabdedeb11aaaaeffe8cd901fff5f9b8bd09b69cdb01c2bd02bf0b03080000000000000000000000000000000000000000000000000000000000000000000053020000050852040200000508008005080080050800800508008000000000000000000000000000000000000000000000000005080080050800800000000000000000000000000000050800800000050800000000000000000000000000000000000005080080000000000000050800000000000000000000000000000000000000000000000000000508008005080080050800800508008000000000000000000000000000000000000000000000000005080080050800800000000000000000000000000000050800800000050800000000000000000000000000000508008000000000000005080000000000000000000000000000000000000000000000000508008000000000000000000000000000000000000005080080000000000000050800800508000000000000000000000000000000000000000000000000000000000000050800800000000000000000000000000000000000000000000000000000000000000000000000000000000000000508000000000508000000000000000000000000000000000000000000000000000000000000000004c100
    (by decide) ⟨35, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block51 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],67,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    23 440 0x0508008005080080050800800508008005080080050800800000050800000000000000000000000000000000000000000000730200000508720402000005080080050800800508008005080080050800800508008005080080050800000000000005080508000000000000000000000000000000000000000000000000690200000508680402000005080080050800800508008005080080050800800508008005080080050805080000000000000000000005080508000000000000000000000000000000000000000000000000000000006502000005086404020000050800800508008005080080050800800508008005080080000000000508000000000000000000000000000000000000000000000000000005085b0401000005080080050800800508008005080080050800800508008005080508000000000000000000000000000000000000000000000000000000005702010000050800800508008005080080000005080000000000000000000000000000000000000508008005080000000000000000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000003b500
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block52 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    23 432 0x05080080050800800508008005080080050800800508008000000000000000000000000000000000000000000000000000000000000005085504010000050800800508008005080080050800800000000000000000000000000000000000000000000000000508008005080080000005080000000000000000000000000000000000000000050800800508000000000508050800000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000508008005080080050800800000000000000000000000000000000000000000000005080080000000000000000005080080050800000000000000000000050800000000000000000000000000000000000000000508008000000508000000000000000000000000000000000000050800800000000000000508000000000000000000000000000000000508008005080000000005080000000000000000000000000000000005080000000000000000000000000000000000000508000000000000050805080000000000000000000000000000000000000000000000000000000000000000000003ad00
    (by decide) ⟨36, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block53 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    19 557 0x0508008005080080050800800508008005080080050800800508008004fee898a5dbbacc8b08b5ec80f2b9d2a50798f992ab8f990284ea82b1eb15cfaddf04c7b7059b010800000485b8fc81c6bcf6bd0cb8ce99e2b9b2cb088ec1e6b0cfe306cfecea8ec501b7d2d4fd10d0d904b10b080000028797eea3ebbfe0bb07d1afc481d1fba315958cc5ecebaf0ca2d5f582c101eae5d9df16f3fd20c15d0b030a000001f28eeaee829a8da705d499e7abd792e303e8c285e096af318dc7ce9902d5fc877f8d610308000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000508610401000005080080050800800508008005080080050800800508008004dcede6b09b9eefbd45a8b9e28acd87188dd48d9d02b1dbc502d52f0b0108000003afdcc8c5b3b6f3cf04b3cc9296bca3d501f2f6b5bc8bc17eebfc9bf51ec1d1a101a5cd01fd1103010a000002a493f9ace8adfded018edee188cfc7c30191e7abbdf2f508a881a28701f0e0f90bc71101080000000000000000000000000000050800000000000000000000000000000000000000000000590200000508580402000005080080050800800508008005080080050800800508008000000000000000000000000000000000000000000508008005080080050800800000000000000000000000000000000005080080000000000000000005080000000000000000000000000000000000000000000000000000000004aa00
    (by decide) ⟨36, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block54 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨61,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    25 471 0x0508008005080080050800800508008005080080050800800508008005080080050843949f96d4a3b1c96ff7eb98afd78d1685deae9495029effaeb101b8f0d52aaf39010800000000000005080000000000000000000000000000000000000000000000007d02000005087c040200000508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000000006f02000005086e04020000050800800508008005080080050800800508008005080080050800800508050804a0a1c5ccb2c0ed9902a0a1c2f4fe9945e6a5fde94082ebfd0df4f10ad32f030800000508000000000000050800000000050805080000000000000000000000000000000000000000000000000000000005086704010000050800800508008005080080050800800508008005080080050805080508050800000000000000000508000000000000050800000000000000000000000000000000000000000000000000000000000005085f0401000005080080050800800508008005080080050800000000050805080000000000000000000000000000000000000000000000000000050805080508000000000000000000000000000000000000000000000000000000000000000003d400
    (by decide) ⟨36, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block55 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block52 (.cons r11Block53 (.cons r11Block54 (.nil))))
    26 556 0x050805080080050800800508008005080080050800800508008005080080050800800508050800000508000000000000000000000000000000000000000000000000000005080191044902010005084804030000050800800508008005080080050800800508008005080080050800800508008005080508000000000000000000000000000000000000000000000000000001830200000508018204020000000000000000000005080080050800800508008005080080050800800508008005080080050805080000000000000000000000000000000000000000000005086d0401000005080080050800800508008005080080050800800508008005080080050805080000000000000508050800000000000000000000000000000000000000000000000000000508690401000005080080050800800508008005080080050800800508008005080508050800000000000000000508000000000000050800000000000000000000000000000000000000000000000000000000000005085f040100000508008005080080050800800508008005080080050800800000000005080000000000000000000000000000000000000000000000005b02000005085a040200000508008005080080050800800508008000000508000000000000000000000000000000000000000000000508008005080080050805080000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000004a900
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block56 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],79,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    22 404 0x050800800508008005080080050800800508008005080080000005080000000000000000000000000000000000000000000000000508750401000005080080050800800508008005080080050800800508008005080080050805080000000000000000000000000000000000000000000005086d04010000050800800508008005080080050800800508008005080080050800800508028ac89ebbc7b193c30ac8a2bacaebb2bf1ce982c88ed8a711929dabfeb169eb87c108c3fb028b0108000060b1e996e1c3fff701a4d0aacbf8d2e132b3eec8d1bb149fb8d48904b6a8b56697019f0b03010a00000000000000000508000000000000000000000000000000000000000000000000650200000508640402000005080080050800800508008005080080050800800508000000000000000000000000000000000000000000000000000005080508008005080080050800800508008000000000000000000000050800800508008000000000050800800000000000000000000000000000000000000000000000000000000000000000039100
    (by decide) ⟨39, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block57 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block48 (.cons r11Block49 (.cons r11Block50 (.cons r11Block51 (.cons r11Block55 (.cons r11Block56 (.nil)))))))
    26 585 0x05080000050801cd04670201000508660403000005080508008005080080050800800508008005080080050800800508008005080080050800000000000000000000000000000000000000000000000000000000019f0200000508019e04018fc393c7b9ceb6b50d868db5859eb3bf068292eda68ec50cd487faa88b23a4d8990ad33b0b03010a03010005084f04040000050805080080050800800508008005080080050800800508008000000000050800000000000000000000000000000000000000000000018d0200000508018c0402000005080508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000000000000000000000000000005080185040100000000000000000000000000000000000000000000050800800508008005080080050800800508008005080080000000000508000000000000000000000000000000000000000000000000000005085b0401000005080080050800800508008005080080050800800508008005080508050805080000000000000000000005080000000000000000000000000000000000000000000059020000050858040200000508008005080080050800800508008005080080050800800508000000000000000000000000000000000000000000000000000000000000050800800508008005080080000000000000000000000000000000000508008000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000004c600
    (by decide) ⟨26, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block58 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],67,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    23 526 0x05080080050800800508008005080080050800800508008005080508050800000000000000000000000000000000000000000000000000000000000005085104010000050800800508008005080080050800800000000000000000000000000000000000000000000000000508008005080080000000000000000000000000000005080000000000000000000005080080050800800508008005080080000000000000000000000000000000000508008005080080000000000000000000000000000005080000000000000000050800000000000005080080050800800508008000000000000000000000000000000508008000000000000000000000000000000000000005080080000000000000050800800508000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800800000000000000000000000000508008000000000000000000000000000000000000000000000000000000000050800800000000000000000000000000000050800000000000000000508000000000000000000000508008000000000000005080080000005080000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000508000000000000000005080000000000000000000000000508000000000508000000000508000000000000000000000000048b00
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block59 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],71,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    20 404 0x0508008005080080050800800508008005080080050800800508000000000508000000000508000000000000000000000000000000000000000000000000000000005d02000005085c04020000050800800508008005080080050800800508008005080080000000000000000000000000000000000000000055020000050854040200000508008005080080050800800508008000000000000000000000000000000000000000000000000005080080050800800000050800000000000000000000000000000000050800000000000000000000000000000508008005080080050800800508008005080080050800800508050805080000000000000000000000000000000000000000000000000000530201000005080080050800800508008005080080000000000000000000000000000000000508008000000000000000000000000000000508000000000000000000000000050800800508008000000000000000000000000000000508008000000508000000000000000000000508000000000000000005080000000000000000039100
    (by decide) ⟨35, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block60 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],71,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    22 730 0x0508008005080080050800800508008005080080050800800508008006b98a8dbbe396ba81128aa7ba8f99bea90f9cd2d8af87c10482abf3f5af1981e0cd1d9d170b03010a0000050800000508050800000000050800000000000000000000000000000000000000000000000000000000000005086104010000050800800508008005080080050800800508008005080080050805849693fbeb98b58951b8b291c1c4f507849a8a9d8501c585edab40d7e902d52901080000050800000000000000000508000000000000000000000000000000000000000000005902000005085804020000050800800508008005080080050800800508008005080080000000000000000000000000000000000000000005080080050800800508008000000000000000000000000000000000050800800000000000000000050800000000000000000000000000000000000000000000000000000000050800800508008005080080050800800508008005080080050805080000000000000000000000000000000000000000000000000000000005085504010000050800800508008005080080050800800508008000000000000000000000000000000000000000000000000005080080050800800000050800000000000000000000000000000000000000000508008005080000000005080000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000005080080050800800508008000000000000005080000000000000000000000000000000000000000050800800000000000000000050800800000000000000508000000000000000000000000000000000000000005080080000005080000000000000000000000000000050800800000000000000508000000000000000000000000000000000508008000000000000005080000000000000000000000000000000000000508000000000000000000000000000000000000000005d700
    (by decide) ⟨35, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block61 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],71,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    27 433 0x0508008005080080050800800508008005080080050800800508008005080080050800000000000000000000000000000000000005080183040100000508008005080080050800800508008005080080050800800508008005080080050800000000000000000000000000000000000005087d040100000508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000000006f02000005086e0402000005080080050800800508008005080080050800800508008005080080050805080000050805080000000000000000000000000000000000000000000000006902000005086804020000050800800508008005080080050800800508008005080080050805080508000000000508000000000000050805080000000000000000000000000000000000000000000000000000000000006102000005086004020000050800800508008005080080050800800508000000000508050800000000000000000000000000000000000000000000000000000508050805080000000000000000000000000000000000000000000000000000000000000000000003ae00
    (by decide) ⟨35, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block62 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block60 (.cons r11Block61 (.nil)))
    28 457 0x05080508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000000000508019304018bd3b8a9ab9ecef719d7efc8e98d9ad906cbd89dd99ddd07c29ed8edf95bca81bd08dfd103d91108030100050849040300000000000000000508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000000006f02000005086e040200000508008005080080050800800508008005080080050800800508008005080508000005080508000000000000000000000000000000000000000000006b02000005086a040200000508008005080080050800800508008005080080050800800508008005080508000005080000000000000000000000000000000000000000000000000000000005085f040100000508008005080080050800800508008005080080050800800000000005080000000000000000000000000000000000000000000000005b02000005085a040200000508008005080080050800800508008000000508000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000003c600
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block63 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    22 698 0x0508008005080080050800800508008005080080050800800508008005a1d4d1cf97fdbca102c6e7d9dae6df9d4ed3a18e9d62899358cb019f11010800000508000004b3b0c7f1909de301b2ebc9e19da307abf59ef9378ab307ff450b010800000508000005080508000000000000000000000000000000000000000000000000000067020000050866040200000508008005080080050800800508008005080080050800800508058bc1a4f9c582bd9b02dfc7a2e1adfacb01a7d4ead0c88928b8b993eb03cb8ba501cc911d0108000005080000000005080000000000000508000000000000000000000000000000000000000000000000000061020000050860040200000508008005080080050800800508008005080080050800800000000005080000000000000000000000000000000000000000050800800508008005080080050800000000000000000000000000000508050800000000000000000000000000000000000000000000000000000000050800800508008005080080050800800508008005080080050803b780fbeae2a2b6e508bb84b58cc6a28504f083f08c99e55c99dbb49506c4eadf66973503080000050800000000000000000000000000000000000000000000000000005702010000050800800508008005080080000005080000000000000000000000000000000000000508008005080000000000000000000000000000000005080000000000000000000000000000000000000000000005080080050800800508008000000508000000000000000000000000000000000000000000000000000005080080000000000000000005080000000000000000000000000000000000000508008005080000000000000000000000000000050800000000000000000000000005080000000000000000050805080000000000000000000000000000000000000000000005b700
    (by decide) ⟨36, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block64 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    25 406 0x050800800508008005080080050800800508008005080080050800800508000000000000000000000000000000000000050877040100000508008005080080050800800508008005080080050800800508008005d08de2929ab8ebaf02f5eab28bd4f89f1fc0abd884b70195c88ffb2ad9af01d517030800000508000005080508000000000000000000000000000000000000000000006b02000005086a040200000508008005080080050800800508008005080080050800800508008005080287d6f98be795e4fd03a3b594e88898a309b89a83ecff029feba0a30fecbf5d060000050800000000050800000000000000000000000000000000000000000000000000000000050863040100000508008005080080050800800508008005080080050800800000000005080000000000000000000000000000000000000000000000000000000000005d020100000508008005080080050800800508000000000000000000000000000000000000050805080508000000000000000000000000000000000000000000000000000000000000039300
    (by decide) ⟨36, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block65 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨67,1,false⟩],71,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    25 419 0x05080508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000000000508018b0401000005080080050800800508008005080080050800800508008005080080050800800508000000000000000000000000000000000185020000050801840402000005080080050800800508008005080080050800800508008000000508000000000000000000000000000000000000000000007502000005087404020000050800800508008005080080050800800508008005080080050800800508050800000000000000000000000000000000000000006d02000005086c0402000005080080050800800508008005080080050800800508008005080508050805080000000000000000050805080000000000000000000000000000000000000000000000000000650200000508640402000005080080050800800508008005080080050800800508000000000000000000000000000000000000000000000000000005080508050805080000000000000000000000000000000000000000000000000000000000000000000003a000
    (by decide) ⟨35, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block66 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨61,1,false⟩],71,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    26 439 0x0508050800800508008005080080050800800508008005080080050800800508000000000000000000000000000000000000050801ad0459020100050856040300000508050800800508008005080080050800800508008005080080050800800508000000000000000000000000000000000000050801a304530201000508510403000005080508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000000000508018b0401000005080080050800800508008005080080050800800508008005080080050800800508000000000000000000000000000000000000050801810401000005080080050800800508008005080080050800800508008000000508000000000000000000000000000000000000000000000000050875040100000508008005080080050800800508008005080080050800800508008005080508000005080508000000000000000000000000000000000000000000000000000005086904010000050805080508050805080508050805080508000000000000000000000000000000000000000000000000000000000000000000000000000003b400
    (by decide) ⟨35, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block67 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    24 417 0x0508050800800508008005080080050800800508008005080080050800800508000000000000000000000000000000000000050801b3040196e3eee5aec1b48705e989d998dff7d310fb89f6f6a68716edd8f7a1d70ca5bfa9832c87e909c303080301000508590403000005080508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000000000508019704010000050805080080050800800508008005080080050800800508008005080080050800000000000000000000000000000000018b0200000508018a0402000005080080050800800508008005080080050800800508008005080080050800800508000000000000000000000000000000007d02000005087c0402000005080080050800800508008005080080050800800508008005080080050800000000000000000000000000000000000000000000710200000508700402000005080508050805080508050805080508008005080080000000000508000000000000000000000000000000000000000000000000000000000000000000000000039e00
    (by decide) ⟨36, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block68 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block58 (.cons r11Block59 (.cons r11Block62 (.cons r11Block63 (.cons r11Block64 (.cons r11Block65 (.cons r11Block66 (.cons r11Block67 (.nil)))))))))
    28 551 0x050802d5020000050802d40401ad020100050801aa04040000050801e5020000050801e4047f0201000508720404000005080508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000001c1020000050801c00461020100050860040400000000000000000000000005080000050801cb047ae29e90b9b3a2f919f3ad9bebcef0c510e6cf8a91bdbd0cd991b0ecb92ee4a9c911f2eb11a32b03010a0301000508650403000000000000000000000000000000000000000000000000050800800508008005080080050800800508008005080080050800800508050800000508050800000000000000000000000000000000000000000000000069020000050868040200000508008005080080050800800508008005080080050800800508008005080508050800000000050800000000000000000000000000000000000000000000000065020000050864040200000508008005080080050800800508008005080080050800800000000005080000000000000000000000000000000000000000000000005b02000005085a04020000050800800508008005080080050800800508008005080080050805080508000000000000000000000000000000000000000000000000000057020100000508008005080080050800800000000000000000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000004a400
    (by decide) ⟨26, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block69 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],79,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    23 552 0x0508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000000006f02000005086e040200000508008005080080050800800508008005080080050800800508050804c0f6d783b0a3e1870ac080ed89b3dd9102c9ccebda99a519e69a92c50289ea957d9f67210800000508000000000000000005080508000000000000000000000000000000000000000000000000000000000508650401000005080080050800800508008005080080050800800508008005080000000000000000000000000000000000000000000000000000050805080508050800000000000000000000000000000000000000000000000000000508008005080080050800800508008005080080050800800508049eaaeaaf8be4c79916ecf5d9dbf58ab706d8dd879eddbb47e0c8c6970ee3a0f701ceed0181030800000508000000000508000000000000050800000000000000000000000000000000000000000000000000000000000005085f040100000508008005080080050800800508008005080000000005080000000000000000000000000000000000000000000005080508050800000000000000000000000000000000000000000000050800800508008005080080050800000000000000000000000000000508050800000000000000000000000000000000050800000000000000000000050805080000000000000508000000000000000000000000000000000000000004a500
    (by decide) ⟨39, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block70 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],79,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    22 482 0x0508050800800508008005080080050800800508008005080080050803fdf2a4fac1bef2fd03dbe6c0b4dfd9fd03b39386abcfc701acefbfeef306d4f4c701a0bb2f0108000005080000000005080000000000000000000000000000000000000000000000000000018702000005080186040200000508008005080080050800800508008005080080050800800508008004ffa6e5effd899ddb08c5eff696c195a70386b8f5daaebf15de97bff12a95d10f87490308000005080000050805080000000000000000000000000000000000000000000000000000000000007d02000005087c04020000050800800508008005080080050800800508008005080080050800800508000000000000000000000000000000000000050871040100000508008005080080050800800508008005080080050800800508008006a0bae0b39ffd89b90f869399c8f984d714cc8a99bca8b326919fcd9906bc81a12faf01bb1703010a0000050800005798fedc84fff5db04d183da95eba3259fe3c1d9069fb2ef03fda5391303080000000005080000000000000000000000000000000000000000000067020000050866040200000508050805080508050805080508000000000000000000000000000000000000000000000000000000000000000003df00
    (by decide) ⟨39, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block71 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    24 457 0x0508050800800508008005080080050800800508008005080080050800800508000000000000000000000000000000000000050801a504530201000508520403000005080508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000000000508018d04010000050800800508008005080080050800800508008005080080050800800508050811b0c3ddadcee78d0bcd9683dfec9102d0c6a2c3ef1dd0ddb90e879b0f87290108000000000000000000000000000000000000000000000000000001830200000508018204020000050800800508008005080080050800800508008005080080000005080000000000000000000000000000000000000000000077020000050876040200000508008005080080050800800508008005080080050800800508008006e0c586fba4ccd0c902f6cde0a7d5f2e91fa1f295f9d30289e9b6d50d99b706b121030800000508000005080508000000000000000000000000000000000000000000006b02000005086a040200000508050805080508050805080508050800800000050800000000000000000000000000000000000000000000000000000000000000000000000003c600
    (by decide) ⟨36, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block72 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block69 (.cons r11Block70 (.cons r11Block71 (.nil))))
    26 565 0x05080385020000050803840401c5020100050801c204040000050802a7020000050802a6040195020100050801930404000005080289020000050802880401890201000508018404040000050801d1020000050801d0046b0201000508680404000005080000050801b9046102010005085c040300000508050800800508008005080080050800800508008005080080050800800508000000000000000000000000000000000000050801a104010000050805080080050800800508008005080080050800800508008005080080050800000000000000000000000000000000018d0200000508018c040200000508050805080508050805080508050805080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050801cf020000050801ce0401819cf5bfbaf1adbb17eaa38ceda7919b2287b987c08d813d8fde9ebdd507dae3d89d01b7e3b70bb11d080301000508670404000005080000050801bf046102010005085f04030000050801a1020000050801a0040200000508019302000005080192040200000508008005080080050800800508008005080080050800800508008005080080050800000000000000000000000000000000018302000005080182040200000508000005087504010000050805080508050805080508050805080508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b200
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block73 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],67,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    31 421 0x05080000050803ed0401fb020100050801f604030000050802df020000050802de0401b3020100050801af0404000005080000050802b504019d0201000508019a0403000005080508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000001eb020000050801ea047f020100050875040400000508050800800508008005080080050800800508008005080080050800800508000000000000000000000000000000000000050801cd04670201000508660403000005080508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000001b1020000050801b00402000005080508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000001990200000508019804020000050805080508050805080508050805080080050800800508008005080080050800800000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000003a200
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block74 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],67,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    37 446 0x368b0200000508368a0470a3a5f5c3e6b58f02ee8a89f0e6b3d305858db7b0d5cf04b3f3df86c102f2cbd8df01a0ba8f11e7170803010005081b85040400000508000005080883040489020100050804810403000005080000050805e30402f5020100050802f104030000050803a5020000050803a40401d3020100050801d20404000005080000050802cf047fb8ccdb9febd5c10f8eabd69cd8e98302c881eedeb0db01c7c0fffbf70f8886e30997c30a9f2f08030100050801a7040300000508050800800508008005080080050800800508008005080080050800800000000000000000000000000000000002890200000508028804018902010005080184040400000508050800800508008005080080050800800508008005080080050800800508000000000000000000000000000000000000050801d5046b02010005086a04030000050805080508050805080508050805080080050800800508008005080080050800800508008005080080050800800000000000000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000003bb00
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block75 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],41,6⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block36 (.cons r11Block38 (.cons r11Block44 (.cons r11Block45 (.cons r11Block46 (.cons r11Block47 (.cons r11Block57 (.cons r11Block68 (.cons r11Block72 (.cons r11Block73 (.cons r11Block74 (.nil))))))))))))
    32 487 0x00000db102000005080db00406d9020100050806d80404000000000000000000000000000000000000000000000508008005080080050800800508008005080080050800800000000005080000000000000000000000000000000000000000000000005b02000005085a04020000050800800508008005080080050800800508008005080080000000000000000000000000000000000000000000005502000005085404020000050800800508008005080080050800800508008005080080050800000000000000000000000000000000000000000000000000000000000000000000050851040100000508008005080080050800800508008000000000000000000000000000000000000000000000000005080080050800800000000000000000000000000000050800800000050800000000000000000000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508000000000508000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508050800000000000000000000050800000000000000000000000000000000000003e400
    (by decide) ⟨20, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block76 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],59,5⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    22 471 0x050800800508008005080080050800800508008005080080050805080000000000000000000000000000000000000000000000004b020c9ee7aab9bea5e73adca5aba28d8713b28b90acf704efc5bf8302fbd3953a8d01d1030803020000050800800508008005080080050800800508008005080000000000000000000000000000000000000000000000000000000000000000050800800508008000000000000000000000000000000000000000000508008000000508000000000000000000000508000000000000000000000000000005080080050800800508008000000000000000000000000000000000000000000000050800800000000000000000000000000000050800800000000000000000000000000508000000000000000000000508050800000000000000000000050800800000000000000000000000000000050800000508000000000508000000000000000000000000000005080000000000000000000000000000050800000000050800000000000000000000050805080000000000000000000000000508008000000508000000000000000000000508000005080000000005080508000000000000000005080508000000000508050800000508000000000000000000000000000003d400
    (by decide) ⟨29, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block77 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨53,1,false⟩,⟨61,1,false⟩],67,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    21 486 0x05080080050800800508008005080080050800800508008005080508000000000508000000000000000000000000000000000000000000000000000059020000050858040200000508008005080080050800800508008005080080050800800508050800000000000000000000000000000000000000000000000000000508550401000005080080050800800508008005080080050800800508050800000000000000000000000000000000000000000000000000000000000000000508008005080080050800800000000000000508000000000000000000000000000000000000000005080000000000000000000000000000050800800508008005080080050800800508008005080080050805080000050805080000000000000000000000000000000000000000000000000000000005084f04010000050800800508008005080080050800800000000000000000000000000000000000000000000000000508008005080080000000000000000000000000000005080080000000000000000000000000050800000000000000000000000000000508008005080080050800800000000000000000000000000000000000000000000005080000000005080080000000000000000000000000050800000000050800000000000000000000000003e300
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block78 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],67,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    21 667 0x0508008005080080050800800508008005080080050800800508050800000508000000000508000000000000000000000000000000000000000000000000000000005d02000005085c040200000508008005080080050800800508008005080080050800800508050800000508000005080000000000000000000000000000000000000000000000000000000005085904010000050800800508008005080080050800800508008005080080050805080000000000000000000000000000000000000000000053020100000508008005080080050800800508008000000000000000000000000000000000050800800000000000000000000000000000050800000000000000000000000000000000000005080080050800800508008005080080050800800508008005080508000005080000000000000000000000000000000000000000000005085304010000050800800508008005080080050800800508008005080000000000000000000000000000000000000000000000000508008005080080050800800000000000000000000000000000000000000000000005080080000000000000000005080080000000000000050800000000000000000000000000000000000000000000000000000508008005080080050800800508008000000000000000000000000000000000000000000000000005080000000005080080000000000508000000000000000000000000000000000000050800800000000000000508008005080000000000000000000000000508000000000000000000000000000000000000050800800000000000000508008000000000000000000000000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000059800
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block79 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    25 404 0x05080080050800800508008005080080050800800508008005080080050800000000000000000000000000000000050875040100000508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000005086b04010000050800800508008005080080050800800508008005080080050800800508000000000000000000000000000067020000050866040200000508008005080080050800800508008005080080050800800508050800000508000000000000000000000000000000000000000000000000000000000000000005085d0401000005080080050800800508008005080080050800800508008005080508000000000508000000000000000000000000000000000000000000005902000005085804020000050800800508008005080080000005080000000000000000000000000000000000000000000005080080050800800508000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000039100
    (by decide) ⟨31, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block80 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],67,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    20 432 0x05080080050800800508008005080080050800800508008005080508000000000000000000000000000000000000000000000000570200000508560402000005080080050800800508008005080080050800800508008005080000000000000000000000000000000000000000000000000508008005080080050800800000000000000000000000000000000005080000000000000000000005080080050800800508008005080080050800800000000000000000000000000000000000000000000000000508000000000508000000000000050800800508008005080080000000000508000000000000000000000000050800000000050800800000000000000000000000000508008000000000000005080080050800000000000000000000000000000000000000000000000000000508008000000000000000000000000000000000000000000000000000000000000000000000000000000508000000000000000000000000000005080000000000000000000000000000000000000000000005080000000000000000000005080000000005080000000000000000050800000000000000000000000003ad00
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block81 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],71,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    21 422 0x050800800508008005080080050800800508008005080080050800800508000000000000000000000000000063020000050862040200000508008005080080050800800508008005080080050800800508050800000000050800000000000000000000000000000000000000000000000000000000050859040100000508008005080080050800800508008005080080050800800508050800000000000000000000000000000000000000000000000005080080050800800508008000000000000000000000000000000000050800800000000000000000050800000000000000000000000000000000000005080080050800800508008005080080050800800508008005080508000000000000000000000000000000000000000000000000570200000508560402000005080080050800800508008005080080050800800000000000000000000000000000000000000508000000000000000005080080050800800508008000000000000005080000000000000000000000000000000000000000050800800000000000000000050800000000000000000508000000000000000003a300
    (by decide) ⟨35, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block82 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],71,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    22 637 0x05080080050800800508008005080080050800800508008005080080050800000000000000000000000000000000050867040100000508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000005085d0401000005080080050800800508008005080080050800800508008006e8f2d89ff2838ae323e2aa80d1c7f0f70181f58796dc8edf01b4a6c481c710c8ed01d113010800000508000000000508000000000000000000000000000000000000000000005902000005085804020000050800800508008005080080000005080000000000000000000000000000000000000000000005080080050800800508000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000508008005080080050800800508008005080080050800800508000005080000000000000000000000000000000000000000000000005b02000005085a04020000050800800508008005080080050800800508008005080080050805080000000000000000000000000000000000000000000000005702010000050800000000000000000508008005080080050800800508008000000000000000000000000000000000050800800508008000000000000000000000000000000508008005080000000000000000000000000000050800000000000000000000000000000000000000000508008000000000000000000508008000000000000005080000000000000000000000000000000005080080000000000000050800000000000000000000000005080000000000000508050800000000000000000000000000000000000000000000000004fa00
    (by decide) ⟨35, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block83 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block82 (.nil))
    29 703 0x050801a3020000050801a204530201000508510404000005080508008005080080050800800508008005080080050800800508000000000000000000000000000000000508018f0401000005080000050801870401000005080080050800800508008005080080050800800508008005080080050800000000000000000000000000000000050877040100000508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000005086f04010000050800800508008005080080050800800508008005080080050800800508000000000000000000000000000067020000050866040200000508008005080080050800800508008005080080050800800508000000000508000000000000000000000000000000000000000000000000050805080508050800000000000000000000000000000000000000000000000000000000000000000000000000000000000005080080050800800508008005080080050800800508008005080080050800000000000000000000000000007702000005087604020000050800800508008005080080050800800508008005080080050800800508000000000000000000000000000000000508710401000005080080050800800508008005080080050800800508008005080080050800000000000000000000000000000000050865040100000508008005080080050800800508008005080080050800800508050800000508050800000000050800000000000000000000000000000000000000000000000000000000000005085f0401000005080080050800800508008005080080050800800000050800000000000000000000000000000000000000000000000005080080050800800508008005080000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000005bc00
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block84 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    23 557 0x0508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000005086d04010000050800800508008005080080050800800508008005080080050800800508000000000000000000000000000067020000050866040200000508008005080080050800800508008005080080050800800508050800000508050800000508000000000000000000000000000000000000000000005f02000005085e04020000050800000000000000000000000005080080050800800508008005080080050800800508008001eeffd4ce83cf81b905d9b2bec582fb8103f0baf490febf01a0b9b380b521b9dbf30289e139130800000508000005080000000000000000000000000000000000000000000000005d02000005085c04020000050800800508008005080080050800800000000000000000000000000000000000000508008005080080050800000000050800000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000050800800508008005080080000005080000000000000000000000000000000000000508008005080000000000000000000000000000000005080000000000000000000000000000000000000508008000000000000000000508000000000000000000000000000005080000000000000000050805080000000000000000000005080000000000000000000000000000000000000000000000000000000004aa00
    (by decide) ⟨36, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block85 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],67,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block84 (.nil))
    29 655 0x0508019902000005080198044f02010005084c040400000508019102000005080190040200000508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000005087d0401000005080080050800800508008005080080050800800508008005080000000000000000000000000000750200000508740402000005080080050800800508008005080080050800800508008005080080050800000000000000000000000000006b02000005086a040200000508008005080080050800800508008005080080050800800508050805080000050800000508050800000000000000000000000000000000000000000000000000000000050805080508050805080000000000000000000000000000000000000000000000000000000000000000000000000000050801810200000508018004020000050800800508008005080080050800800508008005080080050800800508000000000000000000000000000000000508710401000005080080050800800508008005080080050800800508008005080080050800000000000000000000000000006b02000005086a0402000005080080050800800508008005080080050800800508008005080287f0c5bfc896849903effcfbcea2bf950390eacd9ff98537dadcefcb03f4d4ef028fef6f0b0800000508000005080000050805080000000000000000000000000000000000000000000000000000000063020000050862040200000508008005080080050800800508008005080000000000000508050800000000000000000000000000000000000000000000000000000508050805080000000000000000000000000000000000000000000000000000000000000000000000000000058c00
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block86 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],71,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    26 454 0x05080508008005080080050800800508008005080080050800800508000000000000000000000000000001db020000050801da040194b78fbac69dceaf01e0e790e9869a8d0e9f89b9c9a35fdd9aaf17aab513cb2f010803010005086d0404000005080000050801c90465020100050864040300000508050800800508008005080080050800800508008005080080050800000000000000000000000000000000050801a70401a0b9fcbc95b392b106fcfaa480f78bf710cc85ebc590930790eca1fbd506aacd9f0187ef01fd17080353020300000508050800800508008005080080050800800508008005080080050800000000000000000000000000000199020000050801980402000005080508008005080080050800800508008005080080050800800508000000000000000000000000000000000508018704010000050800800508008005080080050800800508008005080080050800800508000000000000000000000000000079020000050878040200000508050805080508050805080508008005080080050800800508008000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000003c300
    (by decide) ⟨35, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block87 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],59,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block85 (.cons r11Block86 (.nil)))
    26 443 0x05080000050803b10401df020100050801d8040300000508028b0200000508028a04018902010005080185040400000000000000000000050801e9020000050801e8047f0201000508740404000005080000050801c3040188c8cdfcc8c58acd12fcbc96a2dfe4bd1dfee2b28d90f910d596beb4f90ba1d1ad8d02d3e0cb028bad39080301000508610403000005080000050801b5046102010005085a0403000005080508008005080080050800800508008005080080050800800508000000000000000000000000000000000508019904010000050805080080050800800508008005080080050800800508008005080000000000000000000000000000018d0200000508018c0402000005080080050800800508008005080080050800800508008005080080050800000000000000000000000000007f02000005087e0402000005080080050800800508008005080080050800800508008005080080050800000000000000000000000000000000050871040100000508050805080508050805080508050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b800
    (by decide) ⟨29, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block88 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],47,5⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block76 (.cons r11Block77 (.cons r11Block78 (.cons r11Block79 (.cons r11Block80 (.cons r11Block81 (.cons r11Block83 (.cons r11Block87 (.nil)))))))))
    33 567 0x00000508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000005086f040100000508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000005086b0401000005080080050800800508008005080080050800800508008005080080050800000000000000000000000000006102000005086004020000050800800508008005080080050800800508008005080080050800000508000000000000000000000000000000000000000000000000000005085b04010000050800800508008005080080050800800000000005080000000000000000000000000000000000000000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000508008005080080050800800508008000000000000000000000000000000000000000000000000005080080050800800000000000000000000000000000050800000000000005080508000000000000050805080080000000000000000000000000000005080000000005080000000000000000000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000050800000000050800000000000000000000000000000508000000000000000005080000000005080000000005080000000000000000000000000000000000000000000000000000000004b400
    (by decide) ⟨23, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block89 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    23 405 0x05080080050800800508008005080080050800800508008005080080050800000000000000000000000000000000050867040100000508008005080080050800800508008005080080050800800508050800000508000000000000000000000000000000000000000000000000000000000000000005085d0401000005080080050800800508008005080080050800800508008005080508000000000508000000000000000000000000000000000000000000005902000005085804020000050800800508008005080080000000000000000000000000000000000508000000000000000000000000000005080080050800800508008005080080050800800508008005080000050800000000000000000000000000000000000000005b02000005085a0402000005080080050800800508008005080080050800800508008005080508000000000000000000000000000000000000050800000000000000000508008005080080050800800508008000000000000000000000000000000000050800000000050800000000000000000000039200
    (by decide) ⟨34, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block90 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],71,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    26 600 0x05080000050879040100000508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000005086b04010000050800800508008005080080050800800508008005080080050800800508000000000000000000000000000000000508650401000005080080050800800508008005080080050800800508008005080508000005080000000000000000000000000000000000000000000000000000000000005d02010000050800800508008005080080050800800508000000000508000000000000000000000000000000000000000000000508050805080000000000000000000000000000000000000000000000000000000000000000050800800508008005080080050800800508008005080080050800800508000000000000000000000000000000000508670401000005080080050800800508008005080080050800800508008005080080050800000000000000000000000000000000050861040100000508008005080080050800800508008005080080050800800508000005080000000000000000000000000000000005080000000000000000000000000508008005080080050800800508008005080080050800800508050800000000050800000000000000000000000000000000000000000000590200000508580402000005080080050800800508008000000508000000000000000000000000000000000000000000000508000000000000000005080080050800800508008000000000000000000000000000000000050800000000050800000000000000000000000004d500
    (by decide) ⟨35, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block91 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],61,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block89 (.cons r11Block90 (.nil)))
    29 652 0x050800000508018d040100000508018702000005080186040200000508008005080080050800800508008005080080050800800508008005080000000000000000000000000000770200000508760402000005080080050800800508008005080080050800800508008005080080050800000000000000000000000000006f02000005086e040200000508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000005086504010000050800800508008005080080050800800508008005080080050800000000000000000000000000000000000000000000000000000508050805080508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080080050800800508008005080080050800800508008005080000000000000000000000000000000000005502000005085404020000050800800508008005080080050800800000000000000000000000000000000000000508000000000000000005080080050800800508008000000000000000000000000000000000000000000508008000000000000000000508008000000000000005080000000000000000000000000000000000000000050800800000050800000000000000000000000000000508008000000000000005080000000000000000000000000000000005080080050800000000000000000000000000000000000005080000000000000000000000000508000000000000000000000000000005080508008000000000000005080080050800000000000000000000000005080000000000000000050805080000000000000000050805080000000000000000000000000000000000000000058900
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block92 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    23 523 0x0508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000005086d040100000508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000005086704010000050800800508008005080080050800800508008005080080050805080000050805080000000000000000000000000000000000000000000005085f0401000005080000000000000000000000000508008005080080050800800508008005080080050800800508050800000508000000000000000000000000000000000000000000000000000000000000000005085d040100000508008005080080050800800508008000000000000000000000000000000000000005080080050800800508000000000508000000000000000000000000000000000000000005080508000000000000000000000000000000000000000000000000050800800508008005080080000005080000000000000000000000000000000000000000000005080080050800800508000000000000000000000000050800000000000000000000000000000000000005080080050800000000050805080000000000000000000000000000000000000000000005080000000000000000000000000000050800000000000000000508050800000000000000000000000000000000000000000000048800
    (by decide) ⟨36, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block93 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],67,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block92 (.nil))
    28 579 0x0508000005080199044f02010005084c0403000005080000050801910401000005080080050800800508008005080080050800800508008005080080050800000000000000000000000000007f02000005087e0402000005080080050800800508008005080080050800800508008005080080050800000000000000000000000000000000050875040100000508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000005086b040100000508008005080080050800800508008005080080050800800508050805080000050800000508050800000000000000000000000000000000000000000000000005080508050805080508050805080000000000000000000000000000000000000000000000000000000000000000000000000000050800000508018104010000050800800508008005080080050800800508008005080080000000000000000000000000000073020000050872040200000508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000005086b0401000005080080050800800508008005080080050800800508008005080080050800000000000000000000000000006302000005086204020000050800800508008005080080050800800508000000000000050805080000000000000000000000000000000000000000000000000000050805080508000000000000000000000000000000000000000000000000000000000000000000000000000004c000
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block94 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],79,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    24 464 0x050800800508008005080080050800800508008005080080050800800508000000000000000000000000000000000508710401000005080080050800800508008005080080050800800508008005080080050800000000000000000000000000000000050867040100000508008005080080050800800508008005080080050800800508000000000508000000000000000000000000000000000000000000000000050805080508050800000000000000000000000000000000000000000000000000000000050800800508008005080080050800800508008005080080050805080000050805080508000000000508050800000000000000000000000000000000000000000000000000000000000000000508610401000005080080050800800508008005080080050800000000000005080508000000000000000000000000000000000000000000000000000005080508050800000000000000000000000000000000000000000000050800800508008005080080050800000000000000000000000000000000000005080508000000000000000000000000000000000508000000000000000000000000050805080000000000000508000000000000000000000000000000000000000003cd00
    (by decide) ⟨39, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block95 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],67,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block94 (.nil))
    23 553 0x05080000050801d7040197b0f2bda0a488f505c7fb86fa88d9a709fdf092e6db8b04cb91a0ed97038383d90192e703ed1f0803010005086b0403000005080000050801c704650201000508630403000005080000050801a5045302020000050801970200000508019604020000050801870200000508018604020000050800000508770401000005080508050805080508050805080508000000000000000000000000000000000000000000000000000000000000000000000000000005080000050801ab045902010005085504030000050805080080050800800508008005080080050800800508008005080000000000000000000000000000000005080191040100000508050800800508008005080080050800800508008005080080050800000000000000000000000000000187020000050801860402000005080080050800800508008005080080050800800508008005080080050800000000000000000000000000000000050879040100000508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000005086d0401000005080508050805080508050805080508000000000000000000000000000000000000000000000000000000000000000000000508018b0200000508018a040200000508000005087f040100000508000005087304010000050869020000050868040200000508000000000000000000000000000000000000000000000000000004a600
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block96 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    25 421 0x0000050814ed040ad102010005080ab60403000005080000050804a50402950201000508029204030000050802fb020000050802fa0401bf020100050801bd04040000050802cb020000050802ca0401a7020100050801a5040400000508050800800508008005080080050800800508008005080080050800000000000000000000000000000000050801f7047f02010005087b040300000508050800800508008005080080050800800508008005080080050800000000000000000000000000000000050801d704019beb94e5a8d4a3810592b0e0fce393c504d5b0efd6ced502ac95d7849932f2e7a713b09d0397130803010005086b040300000508050800800508008005080080050800800508008005080080050800000000000000000000000000000000050801b704610202000005080508008005080080050800800508008005080080050800800508000000000000000000000000000000000508019d0401000005080508050805080508050805080508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a200
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block97 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block91 (.cons r11Block93 (.cons r11Block95 (.cons r11Block96 (.nil)))))
    28 631 0x05080000050803a70470c390a2b5fbb08515dbc6c183d6d7ef2ffae49c80e9b516ffb4d2def30df9c9e5e102b3c695018fb55708030100050801d30403000005080000050802b904019d0201000508019c0403000005080299020000050802980401950201000508018c0404000005080000050801d9046d02010005086c04030000050801c1020000050801c0046102010005086004040000050801a7020000050801a6040200000508050800800508008005080080050800800508008005080080050800000000000000000000000000000191020000050801900402000005080508050805080508050805080508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080000050801eb047f0201000508750403000005080000050801c504650201000508620403000005080000050801b7046102010005085b04030000050805080080050800800508008005080080050800800508008005080000000000000000000000000000019b0200000508019a0402000005080508008005080080050800800508008005080080050800800508000000000000000000000000000000000508018d040100000508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000005087f04010000050800800508008005080080050800800508008005080080050800000000000000000000000000007302000005087204020000050805080508050805080508050805080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f400
    (by decide) ⟨26, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block98 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],79,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    19 522 0x05080508008005080080050800800508008005080080050800800508000000000000000000000000000000000508019904010000050805080080050800800508008005080080050800800508008005080000000000000000000000000000018902000005080188040200000508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000005087904010000050805080508050805080508050805080000000000000000000000000000000000000000000000000000000005080080050800800508008005080080050800800508008005080080050800000000000000000000000000007f02000005087e040200000508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000005087104010000050805080508050805080508050805080000000000000000000000000000000000000000000000000508008005080080050800800508008005080080050800800508008005080000000000000000000000000000690200000508680402000005080508050805080508050805080508000000000000000000000000000000000000000005080508050805080000000000000000000000000000000005080508050800000000000000000000050800000000000000000508000000000000000000000000000000000000000000000000048700
    (by decide) ⟨39, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block99 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],71,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block98 (.nil))
    21 469 0x050800000508029f0401950201000508018f040300000508050800800508008005080080050800800508008005080080050800000000000000000000000000000000050801dd047102010005086e040300000508050800800508008005080080050800800508008005080080050800000000000000000000000000000000050801c3040196e1aba3cda2a0dd15b6d2ae999ee1df1bd1d0869e9eed05d6f9eaeba90197c2bebd3ec28f11991f03010a030100050861040300000508050800800508008005080080050800800508008005080080050800000000000000000000000000000000050801a904010000050805080080050800800508008005080080050800800508008005080000000000000000000000000000019302000005080192040200000508050805080508050805080508050800000000000000000000000000000000000000000000000000000000000000000000050801cd020000050801cc046702010005086604040000050801b7020000050801b6046102010005085b04040000050800000508019f04010000050800000508018b0401000005080508050805080508050805080508000000000000000000000000000000000000000000000000000000000000000000000000000003d200
    (by decide) ⟨35, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block100 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block99 (.nil))
    25 557 0x0100050873ff0401000005080000050809af047990c8dcf8f4b6b905c4dae3dae9daef05c3c994a6eacd21c0b1869f12eae7a311e2d101b70b08030100050804d70403000005080000050806b70403a30201000508039b04030000050803bf020000050803be040184dfa1cf8ced8af707eefdfae688c9f502eeb6829f978502aa8fffe9fd2eecb2d904b2dd07dd2503010a030100050801df04040000050802e1020000050802e00401b3020100050801b004040000050802930200000508029204019ab6d5dce0bc9cc703d98ea4b8c5b48906d58589bcfabb058bf094b5930188b5edd720808b1d9d210b010a030100050801890404000005080000050801db0401aa8cf9dfc7c5a3b102e4f7c0c29cb5850381aaf9f5a0f92d8c938c830681c9f97f8d02c7030803010005086d040300000508050805080508050805080508050800000000000000000000000000000000000000000000000000000000000000000000000000000000000005080000050803b70401df020100050801db04030000050802f9020000050802f80401bf020100050801bc04040000050800000508028f040189020100050801870403000005080000050801e9047f02010005087404030000050801c5020000050801c4046502010005086204040000050801a7020000050801a604020000050805080508050805080508050805080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004aa00
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block101 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩],71,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    22 491 0x0508008005080080050800800508008005080080050800800508050800000508000000000000000000000000000000005d02000005085c0402000005080080050800800508008005080080050800800508008005080508000005080000000000000000000000000000000057020100000508000000000000000005080080050800800508008005080080000000000000000000000000000000000000000000000000050800800508008000000508000000000000000000000000000000000508008005080000000005080000000000000000000000000000000000000508000000000000000000000000000000000000000000000508008000000000000000000508008005080000000000000000000000000000050800000000000000000000000000000000050800800000000000000508000000000000000000000000050800000000000000000508050800000000000000000000000000000000000000000000050805080080000000000000000000000000050800800000000000000508000000000000000000000000000000000508008005080000000000000000000000000000000000000000000000000000000005080000000000000000000000000508000000000000000000000000000000000000050800000000050800000000000000000000000003e800
    (by decide) ⟨35, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block102 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩],71,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    24 415 0x0508750200000508740402000005080080050800800508008005080080050800800508008005080080050800000000000000000000000000006902000005086804020000050800800508008005080080050800800508008005080080050805080508000000000508050800000000000000000000000000000000000000000000000000000000630200000508620402000005080080050800800508008005080080050800800508008005080000050800000000000000000000000000000000000000000000000005080000000000000000000000000000050800800508008005080080050800800508008005080080050800800508000000000000000000000000000065020000050864040200000508008005080080050800800508008005080080050800800508050800000508000000000000000000000000000000005f02000005085e040200000508000000000000000005080080050800800508008005080080050800800508008005080508000000000000000000000000000000000000000000000000570201000005080000000005080000000000000000039c00
    (by decide) ⟨35, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block103 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩],71,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    25 636 0x050800000508018b0401000005080080050800800508008005080080050800800508008005080080050800000000000000000000000000007b02000005087a040200000508008005080080050800800508008005080080050800800000000000000000000000000000730200000508720402000005080080050800800508008005080080050800800508008005080080050800000000000000000000000000006902000005086804020000050800800508008005080080050800800508008005080080050800000000050800000000000000000000000000000000000000000000000005080508050805080000000000000000000000000000000000000000000000000000000000000000000005080000050875040100000508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000005086d0401000005080080050800800508008005080080050800800508008005080080050800000000000000000000000000006502000005086404020000050800000000000000000000000005080080050800800508008005080080050800800508008005080508050800000000050805080000000000000000000000000000000000000000000000000000000063020000050862040200000508008005080080050800800508008005080080050800800508000005080000000000000000000000000000000000000000000000000508008005080080050800800508000000000000000000000000000000000000050800000000000000000000000005080080050800800508008005080080000000000000000000000000000000000000050800000000050800000000000000000000000004f900
    (by decide) ⟨35, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block104 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨59,1,false⟩],79,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    22 462 0x050800800508008005080080050800800508008005080080050800800508000000000000000000000000000000000508670401000005080080050800800508008005080080050800800508008006f1ca94b0ded2dda903b3889ea9d8b0d105ce87f4f3c0db03f8a188d8c12d92f2c103a3f701d11703010a00000508000005080508000000000508000000000000000000000000000000000000000000000000000061020000050860040200000508008005080080050800800508008005080000000005080000000000000000000000000000000000000000000005080508050800000000000000000000000000000000000000000000000000000508008005080080050800800508008005080080050800800508000005080000000000000000000000000000000000000000000000000508008005080080050800800508000000000000000000000000000000000000050805080000000000000000000000000000000000000000050800800508008005080000000000000000000000000000000005080000000000000000000000000000050800000000000000000000050805080000000000000508000000000000050800000000000000000000000000000000000000000000000003cb00
    (by decide) ⟨39, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block105 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨59,1,false⟩],67,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block104 (.nil))
    23 524 0x05080000050801b9046102010005085c04030000050801ad020000050801ac04590201000508560404000005080000050801930401000005080000050801870401000005080000050879040100000508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000005086d040100000508050805080508050805080508050800000000000000000000000000000000000000000000000000000000000000000000000000000508000005080197044f02020000050800800508008005080080050800800508008005080080050800800508000000000000000000000000000000000508018304010000050800800508008005080080050800800508008005080080050800800508000000000000000000000000000000000508790401000005080080050800800508008005080080050800800508008005080080050800000000000000000000000000006f02000005086e040200000508008005080080050800800508008005080080050800800508008005080000000000000000000000000000650201000005080508050805080508050805080000000000000000000000000000000000000000000000000000000000000000000005087d02000005087c040200000508750200000508740402000005086b02000005086a04020000050800000000000000000000000000000000000000000000048900
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block106 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩],59,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block101 (.cons r11Block102 (.cons r11Block103 (.cons r11Block105 (.nil)))))
    26 617 0x050802bf020000050802be0401a30201000508019f04040000050801fd020000050801fc047f02010005087e04040000050801e7020000050801e6047f02010005087304040000050801bb020000050801ba046102010005085d0404000005080000050801a704010000050805080080050800800508008005080080050800800508008005080000000000000000000000000000000005080193040100000508008005080080050800800508008005080080050800800508008005080000000000000000000000000000018302000005080182040200000508050805080508050805080508050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050801a9020000050801a80459020100050854040400000508019f0200000508019e0401a0f393fecb8c95b50dd7bfa1a4e5a0fd3da5c0d8a5dff349fed7d8a5a927aef2cf9d06d2a3bb06c3874903010a03010005084f04040000050805080080050800800508008005080080050800800508008005080000000000000000000000000000018902000005080188040200000508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000005087d0401000005087302000005087204020000050800800508008005080080050800800508008005080080050800800508000000000000000000000000000000000508670401000005080508050805080508050805080508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e600
    (by decide) ⟨29, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block107 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨53,1,false⟩],79,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    22 484 0x0508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000005080181040100000508008005080080050800800508008005080080050800800508000000000000000000000000000000000508750401000005080080050800800508008005080080050800800508008005080080050800000000000000000000000000000000050869040100000508050805080508050805080508008000000508000000000000000000000000000000000000000000000000000000000508008005080080050800800508008005080080050800800508008005080000000000000000000000000000000005086d04010000050800800508008005080080050800800508008005080080050800800508000000000000000000000000000005080508050805080508050805080000000000000000000000000000000000000000000000000508008005080080050800800508008005080080050800000000000000000000000000000000000000000000000000000508050805080508000000000000000000000000000000000000050805080508000000000000000000000000000005080508000000000000000005080000000000000000050800000000000000000000000000000000000000000000000003e100
    (by decide) ⟨39, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block108 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨53,1,false⟩],71,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block107 (.nil))
    26 427 0x05080000050801d3046b020100050869040300000508050800800508008005080080050800800508008005080080050800000000000000000000000000000000050801ad04590201000508560403000005080508008005080080050800800508008005080080050800800508000000000000000000000000000000000508019d0401000005080508008005080080050800800508008005080080050800800508000000000000000000000000000000000508018b0401000005080080050800800508008005080080050800800508008005080080050800000000000000000000000000007d02000005087c04020000050805080508050805080508050800800508008005080080050800800000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000005080000050801a30453020200000508019502000005080194040200000508018502000005080184040200000508770200000508760402000005080508050805080508050805080508000000000000000000000000000000000000000000000000000000000000000000000000000003a800
    (by decide) ⟨35, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block109 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨53,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block108 (.nil))
    25 512 0x050800000508069b047dbe9ff1e3f5e4b302fedcefd6d5e2bd01cab4828ab1ad64c4bbc7a503e9e3f11ff72903080301000508038d0403000005080000050803df040180e4a9d7dfeabbd70796b5ba9c92a7971ee9a0c585b0a77c83c4ffed10b9aaa30fc6b3068d2508030100050801ef0403000005080000050803950401d3020100050801ca040300000508029f0200000508029e0401950201000508018f04040000050801f5020000050801f4047f02010005087a04040000050801cd020000050801cc046702010005086604040000050801ad020000050801ac0402000005080508050805080508050805080508000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800000508029b0401950201000508018d0403000005080281020000050802800401830201000508018004040000050801cb020000050801ca040197ccd3e1899fd8d10de6fa8ab583dcf528899dd2fcf499179688d2a88901818ca8e705a3c5059b130803010005086504040000050801b5020000050801b4046102010005085a040400000508019f0200000508019e040200000508018b0200000508018a04020000050805080508050805080508050805080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fd00
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block110 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],79,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    23 617 0x0508050800800508008005080080050800800508008005080080050800000000000000000000000000000000050801b9046102010005085c040300000508050800800508008005080080050800800508008005080080050800000000000000000000000000000000050801a104010000050805080080050800800508008005080080050800800508008005080000000000000000000000000000018d0200000508018c0402000005080508050805080508050805080080050800800508008005080080000000000000000000000508000000000000000000000000000000000000000000000000000000000508050800800508008005080080050800800508008005080080050800000000000000000000000000000000050801930401000005080080050800800508008005080080050800800508008005080080050800000000000000000000000000000000050801810401000005080508050805080508050805080080050800800508008005080080000000000000000000000508000000000000000000000000000000000000000000000000050800800508008005080080050800800508008005080080050800800508000000000000000000000000000000000508750401000005080508050805080508050805080080050800800508008000000000000000000508000000000000000000000000000000000000000005080508050805080508050805080080000005080000000000000000000000000000000005080508050805080000000000000000000000000508050800000000000000000000000005080508000000000000000000000000000000000000000000000000000004e600
    (by decide) ⟨39, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block111 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],71,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block110 (.nil))
    30 490 0x050803a5020000050803a40401d3020100050801d204040000050805080080050800800508008005080080050800800508008000000000000000000000000000000000050802a504019502010005080192040300000508050800800508008005080080050800800508008005080080050800000000000000000000000000000000050801f9047f02010005087c0403000005080508008005080080050800800508008005080080050800800508000000000000000000000000000001d1020000050801d0046b020100050868040400000508050800800508008005080080050800800508008005080080050800000000000000000000000000000000050801af0401000005080508050805080508050805080080050800800508008005080080050800800508008000000000000000000000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000005080289020000050802880401890201000508018404040000050801e5020000050801e4047f0201000508720404000005080000050801c1046102010005086004030000050801a5020000050801a40402000005080508050805080508050805080508000000000000000000000000000000000000000000000000000000000000000000000000000003e700
    (by decide) ⟨35, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block112 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block111 (.nil))
    25 455 0x0000050849950424d3020100050824ca04030000050806f3020000050806f20403bb020100050803b904040000050804c1020000050804c00402a5020100050802a0040400000508038b0200000508038a04018eebebb4ffaa87e507fcf6b3d8a9fdeb0af8eeaf8bdb9f01fdd4f9bcff2cf8c2f36697018d1108030100050801c50404000005080000050802a1040195020100050801900403000005080508050805080508050805080508000000000000000000000000000000000000000000000000000000000000000000000000050806d7020000050806d60403af020100050803ab0404000005080585020000050805840402cb020100050802c20404000005080385020000050803840401c5020100050801c204040000050802bb020000050802ba040182a9d0fcb0c7918317e9aaaa80cf88cf3ea88cebc193b51a8fd6d6eccb01dcd4e2ff10f7ab2cdf43080301000508019d0404000005080000050801fb047f02010005087d04030000050801cd020000050801cc046702010005086604040000050805080508050805080508050805080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c400
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block113 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block112 (.nil))
    43 471 0x0000050848d50424ab020100050824aa04030000050807d1020000050807d00403eb020100050803e804040000050805080508050805080508050800800508008005080080050800800508008005080080050800800508008005080080050800800508008005080080050800800508008005080080050800800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000005080da70406d5020100050806d30403000005080000050806c90403a5020100050803a404030000050803f7020000050803f6040191b5a3b2c8ac878157ada5c7b184c91f868899e69b11a8f2c9f50182b8c52ffd01bb2f08030100050801fb04040000050802d9020000050802d80401ad020100050801ac04040000050805080508050805080508050800800508008005080080050800800508008005080080050800800508008005080080050800800508008005080080000000000000000000000000000000000000000000000000000000000000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000003d400
    (by decide) ⟨26, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block114 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],79,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    22 509 0x050800000508029f0401950201000508018f0403000005080000050801e9047f0201000508740403000005080508008005080080050800800508008005080080050800800508000000000000000000000000000001c1020000050801c00402000005080508050805080508050805080508000000000000000000000000000000000000000000000000000000000508050800800508008005080080050800800508008005080080050800000000000000000000000000000000050801cd04670201000508660403000005080508008005080080050800800508008005080080050800800508000000000000000000000000000001ad020000050801ac040200000508050805080508050805080508050800000000000000000000000000000000000000000000000005080508008005080080050800800508008005080080050800800508000000000000000000000000000000000508019704010000050805080508050805080508050805080000000000000000000000000000000000000000050805080508050805080508050805080000000000000000000000000000000005080508050805080508050805080508050800000000000000000000000000000508050805080508050805080508000000000000000000000000000005080508000000000000000000000000000000000000000000000000000003fa00
    (by decide) ⟨39, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block115 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],67,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block114 (.nil))
    23 567 0x000005080c93040693020100050806890403000005080000050806a304018bf69cf7b185f9df01fcf3e0e9ae8bdf2bd4f0b5f0db1cb0f695df33cf8d0ac91f01080301000508039104030000050803e9020000050803e80401fb020100050801f40404000005080000050802d10401ad020100050801a80403000005080508050805080508050805080508000000000000000000000000000000000000000000000000000000000000000000000000050811c7040181cc88b9fb95dec702e1fce6eec1fd8b19e19dbac7e301a19bc1f105c79706d3330308030100050808e30403000005080000050805a70402db020100050802d304030000050803e3020000050803e2040191d4c8e890b7bcdd049de3cec0d6f7dd13e2e183b4cbb30aebd0f6a9a301c2ba9ac921feb51bf11708030100050801f104040000050802dd020000050802dc0401b3020100050801ae040400000508028902000005080288040189020100050801840404000005080508050805080508050805080508000000000000000000000000000000000000000000000000000000000000000000000508049d0200000508049c04028f0201000508028e0404000005080000050803970401d3020100050801cb0403000005080000050802b304019d0201000508019904030000050801f1020000050801f0047f020100050878040400000508050805080508050805080508050800000000000000000000000000000000000000000000000000000000000000000000000000000000000004b400
    (by decide) ⟨33, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block116 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩],43,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block106 (.cons r11Block109 (.cons r11Block113 (.cons r11Block115 (.nil)))))
    43 736 0x050805080508050805080508050805080000000000000000000000000000000005080508050805080508050805080508000000000000000000000000000000000000050867bf0401849c99fb99c1d4b501ecfbaecfefecab03c483e1ad83f504a3a0a2fc8722ef90ef0bcfa314953b13010a0301000508459d0403000005080885020000050808840404890201000508048204040000050805080508050805080508050805080000000000000000000000000000000000000000000000000cfb02000005080cfa04018787f795c4c399fb03baa5d2ecb2d9af03edfaa38ccad147d18eca9b3196c8e30d9391028b2908030100050806bd0404000005080593020000050805920402cb020100050802c9040400000508050805080508050805080508050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000afd02000005080afc0405c5020100050805be0404000005080000050805890402cb020100050802c4040300000508048902000005080488040287020100050802840404000005080000050802d30401ad020100050801a90403000005080508008005080080050800800508008005080080050800800000000000000000000000000000029b0200000508029a0401950201000508018d0404000005080508008005080080050800800508008005080080050800800508000000000000000000000000000001e7020000050801e6047f0201000508730404000005080508008005080080050800800508008005080080050800800508000000000000000000000000000001bf020000050801be040200000508050805080508050805080508008005080080050800800508008005080080050800800508008000000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005dd00
    (by decide) ⟨21, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block117 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],31,7⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block18 (.cons r11Block22 (.cons r11Block23 (.cons r11Block26 (.cons r11Block27 (.cons r11Block28 (.cons r11Block30 (.cons r11Block32 (.cons r11Block33 (.cons r11Block34 (.cons r11Block75 (.cons r11Block88 (.cons r11Block97 (.cons r11Block100 (.cons r11Block116 (.nil))))))))))))))))
    34 620 0x0000050812f70409bd020100050809bb0403000005080000050806b70403a30201000508039b0403000005080000050803d50401ef020100050801ea0403000005080508050805080508050805080508000000000000000000000000000000000000000000000000000000000000000005081b95040dcd02010005080dca04030000000005080bd90405ef020100050805ec04030000050804cf020000050804ce0402b3020100050802a70404000005080000050803b30401df020100050801d90403000005080000050802c30401a3020100050801a10403000005080000050801f9047f02010005087c0403000005080508050805080508050805080508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050805080508008005080080050800800508008005080000000000000000000000000000050802b504019d0201000508019a04030000050805080080050800800508008005080080050800800508000000000000000000000000000005080289040189020100050801840403000000000000000000000000000000000000000000000000000000000000000000000000050800800000000000000000050800000000050800000000000000000508000000000000000000000000000000000000050800000000000000000000000005080000000000000000000000000000050805080000000000000000000000000000000000000000000005080508000000000000000000000508000000000000000000000000000000000000000000000000000000000000000004e900
    (by decide) ⟨15, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block118 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],23,9⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block2 (.cons r11Block15 (.cons r11Block117 (.nil))))
    34 629 0x000005080080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000005080000000005080000000000000000000000000000050800000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000000000508050800000000000000000000000000000000000000000000050805080000000000000000000000000000000000000000000000000508000000000000000000000508000000000000050800000000000000000000000000000000000005080508000000000000000000000000000000000000000000000000000000000000000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800000000000000000000000005080000000000000000000000000000000000000000000000000000000000000508000000000000000005080000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f200
    (by decide) ⟨11, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r11Block119 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩],17,11⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r11Block118 (.nil))
    32 365 0x000005080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ea00
    (by decide) ⟨8, rfl⟩ (by decide +kernel)

theorem target_r11_closed : (⟨[⟨3,1,true⟩,⟨11,1,false⟩],17,11⟩ : Box).ClosedBelow (10 ^ 21) := r11Block119

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r12Block0 : (⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,false⟩],33,7⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.nil)
    25 405 0x050805080508050805080000000000000000000000000000000000000508050805080508050805080000000000000000000000000000000000000508050805080508050800000000000000000000000000000508050805080508000000000000000000000508050800000000000000000000000000000000000005080508000000000000000000000000000000000000000000000000000000000508050800000000000000000000000000000000000000000000000000000000000000000508050805080080000000000000000000000000000000000508050800000000000000000000000000000508050805080080000000000000000000000000000000000508000000000000050800000000000000000000000000000000050805080508050800000000000000000000000000000508050805080000000000000000000005080000000000000000000005080508000000000000050800000000000005080000000000000000000000000000050805080000000000000508000000000000000000000000000000000000000000000000039200
    (by decide) ⟨16, rfl⟩ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem r12Block1 : (⟨[⟨3,1,true⟩,⟨11,1,false⟩],17,12⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkLastPrimeBlock_closes (B := 10 ^ 21) (.cons r12Block0 (.nil))
    24 407 0x0508050805080000000000000000000005080508000000000000000000000000000005080508050800000000000000000000050805080000000000000508000000000000000000000000000005080000000000000000000000000000050800000000000000000000000000000000000000000508000000000000000000000000000000000000000000000000000005080508050800000000000000000000050805080000000000000000000000000000050805080508000000000000000000000508000000000000000000000508000000000000000000000000000005080000000000000000000000000000000000000000000000000508000000000000000000000000000000000508050805080000000000000000000005080000000000000508050800000000000000000000000000000000000000000000000000000000000000000000060806080608000000000000000000000608000000000000000000000000000000000000000000000000000000000000000000000608000000000000000000000000000000000000000000000000039400
    (by decide) ⟨8, rfl⟩ (by decide +kernel)

theorem target_r12_closed : (⟨[⟨3,1,true⟩,⟨11,1,false⟩],17,12⟩ : Box).ClosedBelow (10 ^ 21) := r12Block1


theorem target_all_closed (r : ℕ) :
    (⟨[⟨3, 1, true⟩, ⟨11, 1, false⟩], 17, r⟩ : Box).ClosedBelow (10 ^ 21) := by
  by_cases h8 : r ≤ 8
  · exact target_le8_closed h8
  · by_cases h13 : 13 ≤ r
    · exact target_ge13_closed h13
    · have hr : r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 := by omega
      rcases hr with rfl | rfl | rfl | rfl
      · exact target_r9_closed
      · exact target_r10_closed
      · exact target_r11_closed
      · exact target_r12_closed

theorem pseudoperfect_v1_11 {b q : ℕ}
    (h3 : b.factorization 3 ≤ 1) (h5 : ¬ 5 ∣ b) (h7 : ¬ 7 ∣ b) (h11 : 11 ∣ b) (h13 : ¬ 13 ∣ b)
    (hb : 1 < b) (hq : q.Prime) (hlt : ∀ p ∈ b.primeFactors, p < q)
    (hn : b * q < 10 ^ 21) (ho : Odd (b * q)) (ha : (b * q).Abundant)
    (hd : ∀ d ∈ (b * q).properDivisors, d.Deficient) (h3n : 3 ∣ b * q)
    (hcard5 : 5 ≤ (b * q).primeFactors.card) :
    (b * q).Pseudoperfect := by
  have hb0 : b ≠ 0 := by omega
  have hq0 : q ≠ 0 := hq.ne_zero
  have hn0 : b * q ≠ 0 := mul_ne_zero hb0 hq0
  have hp11 : Nat.Prime 11 := by norm_num
  have hp13 : Nat.Prime 13 := by norm_num
  have h11mem : 11 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hp11, h11, hb0⟩
  have h11q : 11 < q := hlt 11 h11mem
  have h13n : ¬ 13 ∣ b * q := by
    intro h13mul
    have hq13 : q = 13 := by
      rcases (Nat.Prime.dvd_mul hp13).mp h13mul with h | h
      · exact absurd h h13
      · exact ((Nat.prime_dvd_prime_iff_eq hp13 hq).mp h).symm
    have hsub : (b * q).primeFactors ⊆ {3, 11, 13} := by
      intro p hp
      obtain ⟨pp, pd, _⟩ := Nat.mem_primeFactors.mp hp
      rcases (Nat.Prime.dvd_mul pp).mp pd with h | h
      · have hp' := hlt p (Nat.mem_primeFactors.mpr ⟨pp, h, hb0⟩)
        have h2 : p ≠ 2 := fun e => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (e ▸ pd))
        rw [hq13] at hp'
        interval_cases p <;> simp_all <;> exact absurd pp (by decide)
      · have := (Nat.prime_dvd_prime_iff_eq pp hq).mp h
        simp [this, hq13]
    have hle : (b * q).primeFactors.card ≤ 3 := (Finset.card_le_card hsub).trans (by decide)
    omega
  have hq3 : q.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h; omega
  have hv3 : (b * q).factorization 3 = 1 := by
    have hge := (Nat.prime_three.dvd_iff_one_le_factorization hn0).mp h3n
    rw [Nat.factorization_mul hb0 hq0, Finsupp.add_apply, hq3] at hge ⊢
    omega
  have h11n : 11 ∣ b * q := dvd_mul_of_dvd_left h11 q
  have hv11 : 1 ≤ (b * q).factorization 11 := (hp11.dvd_iff_one_le_factorization hn0).mp h11n
  have h5n : ¬ 5 ∣ b * q := fun h => by
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)).mp h with h | h
    · exact h5 h
    · have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 5) hq).mp h; omega
  have h7n : ¬ 7 ∣ b * q := fun h => by
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 7)).mp h with h | h
    · exact h7 h
    · have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 7) hq).mp h; omega
  apply pseudoperfect_of_slotPrefix (ss := [⟨3, 1, true⟩, ⟨11, 1, false⟩]) (next := 17)
    (remaining := (b * q).primeFactors.card - 2) (target_all_closed _) hn ho ha hd
  · simp only [List.map_cons, List.map_nil]
    exact List.Forall₂.cons ⟨Nat.prime_three, rfl, hv3.ge, fun _ => hv3.symm⟩
      (List.Forall₂.cons ⟨hp11, rfl, hv11, fun h => absurd h (by decide)⟩ List.Forall₂.nil)
  · omega
  · simp only [List.length_cons, List.length_nil]
    omega
  · decide
  · simp only [List.map_cons, List.map_nil]
    apply fangSupportPrefix_of_divisibility ho (by decide) (by decide)
    intro p hm hlt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num at hlt <;> simp [h3n, h5n, h7n, h11n, h13n]

end OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro b q h3 h5 h7 h11 h13 hb hq _ _ hlt
  dsimp only
  intro hn ho ha hd h3n hnot _ _ _ _
  have hcard5 : 5 ≤ (b * q).primeFactors.card := by
    by_contra hc
    exact hnot (Or.inl (by omega))
  exact OddWeirdMerged.excess_of_pseudoperfect
    (OddWeirdSubproblems.pseudoperfect_v1_11 h3 h5 h7 h11 h13 hb hq hlt hn ho ha hd h3n hcard5)
