import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Source: OddWeirdSubproblems engine adapted from merged Erdos470 proofs on lefttosolve.com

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
private abbrev MK {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts (10 ^ 21) cuts) (fuel count value : ℕ)
    (hc : checkTwoTailBandBlock (10 ^ 21) fuel b cuts count value = true)
    (hlo : 1 < b.next := by decide) (hodd : Odd b.next := by decide) : CB b :=
  checkTwoTailBandBlock_closes hcuts fuel count value hlo hodd hc


set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block0 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],101,3⟩ : Box) :=
  MK (.nil) 22 545 0x30603b701a8060006350105038f01cd019e030004180111039501df018d0300050801d8010007038d01917b020011039501c00186030005019a01b90185008201b70700062701b6040200051f010b05c301ab040103000a02830101a70200060d01a60100050d019f0202000605a10104020000018b0204c6e9a28ff888990686fcb7dde1ff02c58bc3ebfd5e9fe8df1cd68d26d901d11f0803022b000a5e011b280187018303000601e0010183008204001402a9010702a501840182008205000a01011008010904800186750200050189018301000502a3010a019301786f02000454010c048a01756e00827505000a0b016f0201000005001203ec010e2801076f01055b01029a019c0400040801028f019a040013019301c7018c0300050801c101000702fc018679020011019201ae01850300055201a8018303001c01920104010005018001040603066e6d06000422010a7801117c01f501970300051e01ed019603000c24010701e501b40188008205000501a9018701000406017a7402000a58010760019f01820300053c019a01800300185f0114018b01055301db01950300052401d401940300125b01076f019301800300052f018f7f008204000a40010c2e010c6a0101af01930400050801ab01920300053801a601900300042401081401104201050c019e018f0300040c01041e010190018a04000508018d018800820306018b018700820d000608010a0c01030603060400290101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block1 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 22 495 0x30604d301ad008208000601ab01676702000412010b03bd018d01000703bd01ea01a50300042a011503bb019f01a3008205000803890102b201a1008206000a0185010a7d01075301f5019200820500051701f8019000820500054101800100056701e90100060801e8040200060701df0100060d01de01000501b501cf0100065701ce01000657010a02920105029801a0018e008205001c03c501051b01d9018a03000501f201d1018900820500073e01cd0100062301cc01000823010d5301c50100055301b90100061b01b8010008028f010b01f401b30100061301b2040203000901bf01a90100062501a801000501bf01930202000570010b5e01910100045e01018d020006019a018c0402030006010118028c0123d5daa995da8cdf01fcb08ba3f7bcc304c2e3addf94c705c9dfbbc97d92856ecd018f13080000270009019201c704010300062a01062601018f018700820306018e018600820e001401ad01043f01062401072201bd0100060d01bc0100040d0101b70200061501b60100061501073801ab0100061501aa0100081501052301a7020200051201a604020300040a0103060200084d01019d04010400062f01018b020ee1a9e7b4ab9f129eded1bbe37296c3b30ee39f0f9b01d109010803018902032300061a0112010106080103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block2 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨89,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 18 522 0x801e90105db040104000d03ed01e70401fb02010600045c01f304030300040401051101cf01000801a50102910200061b01900100041b01070401800100062201029902000608019804020006070183020200050494018201000d1501fb0100061501fa010006019e0107018901d7010006018901d60422b8dcdd8e8dc302f2e9f2a6a2d13ec793e3ff25a9bc8515bccb16c913030803010003066b040400002b000c02c601095901ab0100060e01074b01990401030008028a010c0a011c028e01019302030005100192040203000c01d90101850200046001018cb2b0a7fb96ff02d9bcaea883e914bcefb3d5079bfec96caf3b1b000925014bff8af19d8cb938f18bf1f9ab01c7ae90b1c13592a4af61baad15c70d1d000635011401a8016d0401000002b5c4a59ce2dd5cc3abded103a8e8d501bb973b13091b000801f101019ad1bc8cece101deb381cac9169f96ed118aab19c30117000701ab012ad0f9f7dcd2fd019cffa8928fe93cbdba97d351d4ec8f03f5fb06a1270b03010a21000612010c01a801066c01046801220101167801750100057e01740100047e0115d7cb8296d8c75e8bbbcad79763b98fc39955b8bec9019cbfa109b927091e00052e01030602000a280102bf98e7c7d4c4a903c3d48cb7b9a704cde2b98101988ccf09b90d0b01081e000406010a0801041a010c01010811016902000003066804020900070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block3 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],89,3⟩ : Box) :=
  MK (.cons z7Block0 (.cons z7Block1 (.cons z7Block2 (.nil)))) 24 501 0x30606fe01bc06000b01c301d601b00300041a011201c90102a0019a0400053e01bf018b0300107501028e0194040004080102830192008206000c019501086f0101a1018e04000531019f018e03000a0388011459010901ff01a87e0200050701a47d02000501f801827302000413010d02990192780082040007028e018f7702000801a801061e010e01ed010c1c010e52010806010844016b020103000602f90118decc80b5e0ed0197908b909ffd02dda8c7c3df01e0bffab75bcedb01f4e103ad01082300080280010a77010c3401080e01736c02000a74010602ef01080c010801ef0112390105190191780200040701018e7703000434016e6a0082018d0207000522018c04020300082e011201bb01040d0101817203000a0289017f040103000801d6010e53017e71008204000a45017d0100045f017b0100040501750100046201730201bcdac2f2c59d83038caa9f8696a31590a3d3f50ac4d4f70885c510973b0d0b010a03022600103e017b0100050b017a0100040b017902020004090178040200075701730401000005000852017102010300124b01063701690210a5b28bcccb8eff1afb9dcfc7c49570d8f4d38fcb1ee18eccdd0ecfbdeb17e6c905890d0803022900040a01040201122e010612016d6902000406016b680200080c0103066867008203060800150101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block4 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 28 549 0x30607ac01cc0600080a01786f0200040c01051801f801be008205000c02d3010802c30102b501a4040005029d01db019503000c02da01051a01d9019d030004080102ca019b04000502be018003060300071a01bb01000e53010b3901a90401030008790112019301028d0203000514018c040203001014010281040300074e010b01fa01ed0401000001c302099e82b9a9f0d9f720f6b0dfa483b12593c3daa7830fc2f9a58f03a1c69501ecbb04cd1f08032e000702c50105028301ad020103000662011418011401010502dd016c01000412010a680101be01990400053601bc01980082000007001e01b801094401c201850300050801bd0184030004070101967c008205000a019101052101a67e00820400040201060195010e0101050c01a27d0082019f06000613019e0100063e010558019b0100060d019a0100050d01930100060d01920100040d01018f02000611018e04020300062b0101890200062d01880100126f01061d010c230101810200050801018002000801be01030602001201cd017d01000514017c04020300062b01790100044401750100050b01740100040b01091f01102e01067001730100055d017201000e74016f040103000c01010a59017102010300042a0104ddbcc89582d506baddadb18905a78fe5cb07c8d0ad02d99b079f1b0308036d020322000626016f01000507016e040200051001030602000819016d020200040f016c040200000500080a0103060200070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block5 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],107,1⟩ : Box) :=
  MK (.nil) 18 496 0x306030604000412010de90406f702010700041001f4040303000c02fe0106a10403910201070004120190040303000620010902b601c90100060e01074a01dd0100044a010804010501b20193fbd2c4c289e510d0a5debd8f1f9ffc9e85079cecc504faa515b301f70908000021000c02c3010b5101e9010006510110df8e9bade0fec908fee2fefdc1eb05c2c99ccef701b581dc9d129cff0bf1270b03010a2400040101072901d90100062901d8040203000c019901051501b901000c01a9010201000601e8010282040183020107000418018104040300051801800100045a010b7201c70100060e01076401af01000664010501a501af01000601a501ae0402000001dec5d4cfc89dad04f6a8a1c89e910181e7faae8f039ac894b710c6b90f9b01b109082800060801061c01145101091001a504010300082f01054401950401000005000502010603bcc689d991bb1c9287dd9f01c7eeff4b83270b0316000c019801100192010183020005080101820402040006300179020200042801780402000003e6a7aac9dda719cc96b9e39d56a4f581fb72dea5cd0aea850cb9018f21230007200102fce1a0acb0d535fd8590fd19cd8dd72caf8979e301b10d03190007230173a3a8a9cfa90382929aefcd0bb7e4a9f3029395c904ada301ab0d01080000030621000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block6 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨83,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 19 619 0xe01e10117c5040be705000566010be2040304000866010481020300051e018001000466010b04018001000c1601049b040104000a019e0109019001b701000c02920102d30200051d0102d20401ad02010700041301a90404030008280101d10200061501d00100061501076c01c90100063301c8040203000c0199011101ab01c301000601ab01053901ad0100063901ac01000639010a0c010a019f011701a3019501000601a3019401000674010751018701000502b601cb8798abdaad4bf4cdec878124afb483f944f9d7db01e3cd3b13010800001e000a49011e048b0105440181040103000c54017701000507017601000a2f010c02c001112f01930100062f019204020300060a0108028f01166e010187020300042f0101860402000001bbcff197e5ff851281b9d0b1d1df09b68d9ec5cf01b5eb8bdd4bc6ed44eb02a90d0b010a2b0006240106e1848bf9889b0f96c3c9fdf30ebaf8f6e310d9b1a70b95f302e90d010800002000080195011a02a7017f0401000036f3c090b8d28901b4c6fce7b5a305cdccddcfd90b8c9bacf504fab39709eec102d50b03010a00005e80e9bae8b4f103dbd0c8baabbb38b4befc8148b9cd0180cd630d03084a00082b010dae81a6ddcde327faabb8d1ef1799d58ac70391c5e10180cd270b1b000e018801067c01140192016904010000019da0f4fb8daf038edbb9baef02e4f28aa10a87dabf13c7cf04f31b0308000001889e8cdfdddf11b2f0dda308e3849b5cdd02d539000a2d0114ede4e0d798976bf3f19bdcb7779fdfbdab74a1d2bf3ebbf147f701b101081f0004060103060200040c010c1a01120101060b0103065f04010500050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block7 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],127,3⟩ : Box) :=
  MK (.nil) 25 572 0x703f301ca0100080e01050c018f01bc03000804d10102ac01b704001203e9010505e301a301000d068701ca019f03000d04e701b8019c03000501cb01bf019c03000804e701063e01060181010a03b1010f018301b7019903000b03c701b5040103000d1d01ab0100041d010901ed010801ca0108340104010200180586010b02de01a7040103000b24019b01000424010f018801b101000604bc010902ac01b4019803000502ac01ae019600820500073a01ad0100063a01ac0100043a010bb68a84e499959d2082ffbcb5cbd115bbf0a5f1a706acd2e6810296afe302f0af039b0308250008660101a30200060d01a20100040d0101a10200062301a001000c3a010902a401a90194008201a90700061701a80402030007019d019f04010000019d020800050190019c040203000401011603f8011803a6010510019601b803000c02c601028001b304000e018801091401b5019c03000614010b01d601a60196030015019c01a4019503000570019e0100047c010b0186019101000801b601100182011101e601e601ae0300100196010b01c801a801980300062401072c01a10196008205000578019500820300076c019b01930300043a010e01da0105640192008203000c70010a01860107019401d901b10300060e01050c01d701b00082050006160101cb01ac04000c5001093801a0019b030006380107280199019700820500060101122e01064e01052a01b601a50300162a010c2201041e0101ab01a4008203060800141801040c01120a0103060200430101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block8 : CB (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],173,3⟩ : Box) :=
  MK (.nil) 54 220 0x30602000b2201b3029303000454011a01960133018001ee02800300041e0116420101f201db04000603d8010b4e01e301fe0300050801bc01f30300054601b601f10300044e011a01ac011d3801af01f903000508019101ee0300043001028d01ed0400243801028501f10400050801ee01e70082030601eb01e50b0004280118260109028601f001e9008205000606012224010e42010e01e2010610010e01a40114080112019c010e0190010a0186015e01010c200101cc01c0008206000606011012010a1001082201030602001e1a0103060200190101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block9 : CB (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],149,3⟩ : Box) :=
  MK (.cons z7Block8 (.nil)) 21 514 0x805e70107048f01b4010006048f010703a501c102ad03001e05ef01029801ce008206001201d101072801be0100071201c501ab00820500051601c201aa0300056901c101aa008205000903b101b50207cceac895e0e2bf0dd19fa187e3e307d988c6ab9301e2ede9a718a7c519c3270b03010a03022800064e0101ad0200062c010b1201bd01a803000f7c01ba01a703000502c601ab020103000b6601b201a403001c70010816011401c8010c01ba010666010701b201b101a703000a1c01074e01a60100074e01a801a3008205000a038c011403a401028701f3008206000f01ca01d701be0082050007019401af01aa0300040a010501c601b901000416010ba802a604000a1e01048f02a604000501d201ef029c03000501b601ec029903001f01d201f601c903000508018801ca0300042201028401c904000e01a001096201b901ae0300051801b701ad008205000b3c01a701a6030005019001aa01a700820500080101105e01051201fe01ef008205000c500101cf01bb040006019a01054601c301b5030004140107a7029c0400041c01052e01ef02a0030004080104ca02930400042a0105d7029004000432011b6801e80100070801f001c50300043e0101ed01c4008200000800103c010c5001061a01082201052001d3029b0300082201101c01040201030601da01c3008208000c0601030602001f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block10 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨139,1,false⟩],141,2⟩ : Box) :=
  MK (.nil) 23 501 0x3060200053e01af01a20300051401d101e20300083e0102b101d60400050801a201dc03000503f1019701db008205000e04c901073e01f901bb0300051801f501ba03000418010902ee01cf01b00300051201de01b303000701cd01da01b1030005029a01d901b10082050006510101c90205b6ec8aa2dec6f10b94d883f5d3db0fd0dfa99db901e0a9b0ad2193ed1f99390908032600046601c1020199bfe191898bbf40a7ede6e79b17bffd849503f5b4bd48cb3b030108030221000602dc0119019d01d601b0008205000502e301d50202000635010402020006028f01065b01c60100045b0101bd0203000602a601010100175701d401af00820500050a01d10100090a01cd0100090a01c30100040a010b7101b701000601de01b601000a01f90117018b01a901a00082030601d001ae0082000001c70202f5b5c8ebbde5c305f3a9a6ff95f30c83ad98eb9704c1e996bb019ff3ff03d7c50ce70b08033800057e01054901bb0100056d01b3020200046701af0201d2a9edb8829be775f7fbdad9834191a4effb3188dbbd1ee2d935f10d01080301ad020326000e0101091201c701ab008205000d1201c504010300040a01045201071701c1010004170101b90200061b01b80100041b01051101b10401030006110101ad02030004220101ac040204001801010a06010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block11 : CB (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],131,3⟩ : Box) :=
  MK (.cons z7Block9 (.cons z7Block10 (.nil))) 28 425 0x602010c08010c0e0112019c010778018e01b603000e16010501c601fa010010029b0112038c01081001020201ab01b60600040e010703be01b902ba03000426011a03ce01041a0102cb01d704001002d401064a0107029201b20100041f01028001b50400041f0101f90200060801f8040200061d01df01b3030005018e01de01b3008205000801f10101f30200061101f20402030007018501cb020200054e01ca0402000001c102088aa9aab9d9ad9f11b19e828cedc10188dae4f9d907b8f8c1028a93018f0d0903010a03022d00041c01062201177701f101b103000412010b6501b801a1030004650101ed01b00082060008510104010000040005019701bf0201000001b70201b2da9ee58e8cc179c48fcda7d77b95ccd0c971db9cad19b5e110c70d03080301b502032c00041601100101073801e101ac0300082401100601092201ef028203000414010c5e0101d501ca00820600064801020201b201b40600040a01030601dd01c4060004180113d702ce04000c200104b102b8040004080105c002c1008203062ca902be0082000010000a0801080601060401030602000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block12 : CB (⟨[⟨3,6,false⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box) :=
  MK (.nil) 27 605 0x306028201b8060005049601d801be030007049601ab0100063701aa0100043701080183010525018001bd0082030601fe01bc0b000c5901061101090287010805c60101e902000504a701dd020100000500060201030602001f038a01fa01bb0082050010019501050a01a104010300070187019901000901d301f704010300050701e50100061701e401000901d101d901000501ba01d3010006019501d2010005018801c9020aa9cec381a5aee5648c83dfcbbb2d8bfbfedf0c9f9dff02f98b210b01080321000904910127038501c001ba00820500063e0102bb0200060d01ba0100040d01029d02000611019c0100081e01029502000601c701940100040d0101f50200062501f401000601d101070a01ef01000903a701e10100054801d70100064801d604020300073101cf01000431013c8bf6b2d1dac9992cbb91a7d7ea9d03a5b6cbe3f16f8fc4a91ac88d17fd5d030821000b4101c70100056401c10100066401c0040203002601010c02940101a70082030602b801b900820c000507018b010006019a018a040203000701830183040200044801e70100060801e6040200064001d5020381868b98ceea990482ee80cfcbef7dfdfb88fb5fabf1832193ed57f5630b03010a0302000001cb022b0007640101c50201000001bf080006018801be0100043b011e01bc010b1f01a301b50082029f0208000512019e040203000e1201028502000412010d3d01ff01000a5b010b2701e3010004270106150101df020300051401de040203000a3201070a01d30100090a01c90100090a01c30100040a0104080101bb04010000030603060a002f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block13 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],109,3⟩ : Box) :=
  MK (.cons z7Block7 (.cons z7Block11 (.cons z7Block12 (.nil)))) 22 503 0xe03b001121201104e010b01ef01930100040c0105068201b601d403001104960189010006028301049401ce04000a05f6012a039a0109aa01cf040015039a01ba01b6008205000b02e60197010008038a010903b601877c0200040c01052801d401aa03000c52010b02e301b401a603000a6c01028c01a404001f039101bc018e0300053401b7018c030015039101a50186030011039101a2018503000502dd01a0018503000b02a5019d018403001202a5010d02c5018078008204001204a8010c01b8011803ae010e039e010901d4019c018d00820500075801d401cd03000f6a01c501c7008205000c02dc0110039e01064401093a01d601c9008205000c68010710018d01b103000810010502a4018b01ad03000c1401051a01ec01a603000c52010b01a801dc01a20300040e01075601d601a003000c42010c01e00107780198018a030005340194018903000834010801aa010514018801000614010c01820101860183040004080101850182008206000810010c5a010a4e01060e01020201c701d40600065e01064c0101db01cd040004160112eb02f80082060008200104a602030005520105b602e304000430013ca702e40400044c011008010c3c01052401fb01e000820500103001040a01039201c700820306030602e301c600821000040101060a010e060103060200110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block14 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box) :=
  MK (.nil) 20 354 0x858010e6a010e01e2010e66010901a201bc019b03000a02c00104fa01e10400065e010a4a01057c0199018c030004460105e901da0082000008001e03eb010a32010e01b2010cdb01db04000624010e01e4010c380105b801ba04000a1e010558019f018303000901dc01df01b2008205000c5e01085601081c0102bd01ac0400127e010b01b201f001970300061a0101f2019504000d7501e90193008205000878010d4c01c6018b03000414010d01d801c2010006080101c0018a0400040e01073101bb018903000421010c01d101082201073201937c008204000b019101847802000423010e0a010a7201056e018577008204000c018c01018302010400041301064b017f01000e3a0101810218b988f8f0b9832bb5a7c8929d37a4f387a916b9c0fd02b2cb04cd13010803022300080b017d01000c2301081b01018075008205000414017b010004050179020103000e0a010a060103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block15 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨101,1,false⟩],103,2⟩ : Box) :=
  MK (.nil) 18 491 0x80201124c01071a01a07e0200040f010a01c0017a008203060500050a019d0100090a019501000901b40191040103000c04cb01101c0110039f01062101041d010d01a201910100067401900402000b01dd010702fd010555010702ab011e849fe385dff547e8f7a3cce727cfa6b3af17e9fd81018df1751b0108037f020321000601010d02d2018f7800820400050a018d0401030007029f018704010300044f010602a201840402000a02f201055f017e0100080291010d02ac018d022195bf9f9ba3a706ebe68b868560d7e7dd67f3018f0b0603018b02031e0005028b0101c197ed88ba91a701dca1d3a798d734ddfed6ab24d298e50294fb0481210308030222000c5801080b01090280010e74010731018b020ccfe1bbc3baaf16b484fbe7af0df5a3f79105ffd8a9088c850fa501b1130803018902032600067101054c01830201000001810227c2fecabe818d01d0dceff4faf101ac8fb0e1f5029e969fdb01dcb0f105d3a702df0908032d000d28010920018976008204000538018902020005100188040203000c6001018104010400040a0103060200084e017f0401000005000a3d0101850209e4f1a587ddeb31ead8aad0e957d79c91cf218abcc725edb929b5750908030223000818017f01000405017d020100000500080a0103060200070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block16 : CB (⟨[⟨3,6,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨101,1,false⟩],103,2⟩ : Box) :=
  MK (.nil) 45 412 0x503c3018901f900820500086d010901b801ce01cf0082030607ec01eb00820d000701ca01c3019e00820a8907000508010a880200086101055301b104010300097101bf01e900820500091e018601e8008205001401c9010502cd01ca01e60082050004080108f302000802b2010585020005080105840200091e01a70100060d01a60100050d01810100060801800100060294010a02b001077e0199040103000507018f01000601fe018e0100040d0101fb020300050a01fa0402030007029e01eb040103000a42014602940105018f019201bb0300041801088f01e30400061801065f0101a0018f0082030606e701de00820e00060101080188011c930408e08ccf9fa2bcf9119be780ccf8f108efd8facee708cee9b9c912f9c99b1595ad08e13909010a03010003060e890403330006590106cd04010400061101049b0200050801049a0200081e0102f70200060d01f60100040d0102d9020300051401d8040200000500080201060c01028304010400040401050a01f90401030006400101e9040104002a01011212010c01010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block17 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],101,3⟩ : Box) :=
  MK (.cons z7Block13 (.cons z7Block14 (.cons z7Block15 (.cons z7Block16 (.nil))))) 27 572 0x3060d8907eb008208000d5801a502ee03000a2a011622010701b801ff01fb03000a3c01220495010c18010cfb01e004000624010c01d8010e03ed0108db01be04000d01dc01a701000601a20106d701b900820600054e01ac01860300090383018601b603000e038301726d0082040010038d0105018401b1020200055301b0040203000702bc01fd0100060801fc04020300055a01e101b4008205001401010d01d501c901b100820500061a010903a801d601af03001d03a801fe0199008205000502a90197019703000621010702ee018b01000601b9010b33018a7800820400071401e8018f030008300109039701df018d030011039701d901000408010502cb018c01000b039701d1018a0300120293010c6c010e70010e03ca010c36010e420107018201cb019503000801810104e101d804001001eb0112039d010a0c010c5f010cd801d3008206000c7101074701cb01b9030004100109019901fc01b403000a1d01055d01917e02000901e7019901ad03000e6a0108620102ec01a804000a01840102a001a604000420011201fa01073a01de019300820500042a0101d70191008206000b3401d0018f0300053401ca018e03000834010d4c01b3018803000a2a01071601b00187030004080101ae01860400060e01052201aa018503000421010c7601060801082901018879008205000b400173008203000610010a2c01030602000413017c7402000626010d0b01790100081901081b01787200820400040b0175020103000a0a010a0601030602000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block18 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,true⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 16 563 0x504a701990402000902cb0109048e01010000018d020189dbe3e5abb3ad03d5f4a6d1dfcb03b4add1a4a3058fb1d7c519c1b5118b0d010803022a000b01d501059ce1fe82fbe501f99084e8f7038ef4f89101d995c71e956d060301891d000502ba01850218ecd1e2d2fe937be3a193b8e71385949fad14a2c3af08f09709ed1f1e0004580183020303001001d0015ac7edd0fbf8b902dfa2ad8fb29902a1dac9aebb32eab5c508b0ab22d1751f0820000b01b0015c85d092d3b13288d5998f15e2d7c308de9705e50b03010818000501ba010801010801b2016ea18bc2dba9e902ff98db868fd704889ebbf999649d8125ab750600001d000901970101b38eda86adbf02a6958dd2d7039a8cb085029cd8f72cdb6309010803021e000a120106019501085a01041c0108018d011202a701073a01970219a1bfb697ad89489b92aea18b02f189bdb7d1018bdbd2e53cfb9b11fd270d03010a03019502030000019302012f00047a0103060200052d018b022d9fb0dfcdbef502fe8fccdcf99904c493a88def01a699cfe373fea752e101f3030803022600070a018902010300073601830201030010019a0114f385cde1c3970be7efc4cde110f1f1b6c70ae9cddd01d7e504811b0007420101950200060d019401000550019101000643019001000443012793adbfbab9e907bf92e5eb8d03cda99bd102a4af8702aacf04cd1f01081e00040e010a0101050d01890401000001870700060d01860100040d0101810200000306018004020b00130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block19 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.cons z7Block18 (.nil)) 18 616 0x80201030602000e01cd014cf3a9d191ee99d15cfee9acfcafc317ded8d6c2cb0eb1d4c4ff08a1f9b902f4dd02af23000605830127dedaf4ebb7bb27ccdafa85b549acc0ad8f59ce89f778f2952c8b3b0d081e00040a010c7e010502e50199022fd1f39f8fa9d101abcba3d0ccb701bbdc99ecfb1befcfed1295dd16b5670108030197020327000b02d80160b1c2c39af09955e085df86c901af87be8c8d59ea8f937d928502c58d09b91f09010a030225000902a2018702010300150191019d7b008204000701ff019b01000613019a0402000a02cb0197020200066c01040202000f02ce0114d5a4affbd3b1e71e83a3d5acf0c924b9d4a097c51ec1f294f30dd9f9d116d6db0589391325000f02f8018b040103000872010e02f8010d2d01967900825ac7edd0fbf8b913d78ebdbf9d0791f7b0c904afdfd506c50d0b1e000601f2010902a5019301000902a5018f04010300040d010701930189010006170188040203000701fc018504020004230181010006018c0180040203000601010d6f01910100045f01018d0204d5c4f0abf39d02c8859ae0a90690ecbe950bae90cd06d1c103ad271f00052c01018b0203000001850214bf9292cf8e855dee8ba2f2855f8bbfc8ef01c1bbc2b11dad8d5abf02df0d0b010a032c00051b0105100183020200070184010731018f01000631018e01000431010293dfc9a5af9704a6bcc391cb02ebcdf7f504f798d503c7c709e30301081e00063701018b0203000532018a0402000012bfbbc88dc9ed39cc90bbc9f130ffa3f5e563dedc873798e558d5270b03010a250004080100000200070a01830100060a010306018104010600110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block20 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,2,false⟩,⟨31,1,true⟩,⟨59,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 23 410 0x30601927a008207000e02010b03c1012002b901050190018e0193008205000b1e01cd0192008205000e5601060201051101ab010006019001aa01000803cd010199020298a984d9a0ece91397b7da83d4cb21ce8af884b512a8ebf0ed04fb8fe703a9ef06e9010803019702032d001e01ab010602d9010281019204000b01b901fb01000802bd010a0293010801a7010501a501dd0100060d01dc0100053401d50100062701d401000427011502b201a7010005028901a10100060d01a00100050d01990100060d01980100040d01019702000657019601000457011e018a010b01d301f9010006080101f7019000820600093501f101000a270101e70200063101e604020300070a01d501000901a001cd0100060e01073701c1040103000507019d01000667019c01000667011201010f1801ef018e008205000618010d1a01e904010300062701087301091f01df0100053d01cf020200051201ce04020300040a01045001070a01c70100090a01bb0100090a019f04010300062a01019904010000019102010a0018010106080103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block21 : CB (⟨[⟨3,6,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 35 488 0x8f1020005080108f002000801b201044b0102db02000601f201da0100065101050a01a10401030007019d0199040103000501e801f701ba008205001e03970108150106dd02030005039201dc0402030008120107038a01e301000c250104c9020006038401c804020300061001000002000502ed0193010007550180010004130103c702000608010901ce010d2a01bb0100081201091801a501000841010f01fc018b0100042901081701028502000602ab018401000879010b1601e701000e02ec010702a501e301000502a501d70100060d01d60100055f01cd0100063501cc01000435010498919895d3bead04e8f2dbb28dc92380cbd7b732c0c9a901b3bb01d10d03082000091d01c70100061d01c604020300060287010c02b50101bf0200060d01be01000501c601b901000601b901b8040203003c0101054401fa01b500820500040a0106810200082301059f040104000507019d0100052101049c04020400070a01ef0100040a01056a01ab010004310102af0200060d01ae0100050d019b0100060d019a0100040d010283020005170102820200093101fb010004310101e10200060d01e00100050d01dd0100060d01dc0100040d0101d1020300050a01d00402030006400101c704010400043801030602003001010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block22 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,3,false⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,true⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 35 518 0x30601be018b00820800060c010aab040104000802ae0108a1020007039601ff0100060801fe040200060701a702020005029001a6040200060701ad010006029001ac01000635017db38d91d0aecf21fba0f5fecd03f6a1adb70188c6f50af5611900051f010902ec01eb01000602a401ea040200074a010e02a001073601ed0201000001e102039fc984ecf7f5ef0da2a5b183ab8d07eed6dbdd9b06cbbcc98703b2f9b502a6b703ad0b0803020000310005038701d101be008205000602fb012022011c0101074301bc01bd00820306098f0900050801098e040300060701bb010005080107ba0200066401057001c704010300050701fb020200050a01fa04020300063201048f020004320109b0eed4a586fdd937a8e4d3b4c1f115f1e2e3f2bf0291fff98726adef1ee13b1b0800002400091d01dd0100041d0102c30200064801c201000a4801053801a3010006019b0105f2d1aa95c7fedd04f1a1e3d49db903d080dacd9b28a68ce514f18332cf3901082100084f01029b0200050801029a0200065701093a01f904010300073001f3010004300108b8bedd88aaf8bd12faaec5e1a8a507fa8eb4fb9501a2bca6b53c9ff9108d062000060101050d01e5010004190101db0200062b01da0100062b01051f01d3040100000500040201030601c204000a1b0101cb0200060801ca04020000030601c301bb00820d00370101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block23 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.cons z7Block19 (.cons z7Block20 (.cons z7Block21 (.cons z7Block22 (.nil))))) 41 678 0x602010b04aa01ef01d803000a06fe010bbc01eb008206000c33010c0a010f5401cf010006018e01ce01000601860114028c0109a101c504000703bd010903ba01b301b3030007029d01ad01c0008205000601e3010a03ba010c9ca79dbdc09283048ac5fdf995bd02f7d0c1e7870189dbeaaf608bfd3db1630b03010a24000c01970102d90200061501d8040203000a01da01029902000601e601980100080690010fc4de96c0c3cce5299df5ecf6969b12d4dbbbd2b903c393a8f3028bf5a5038ce304930b0825000703bc01e5021dd1fad8c39be6ed3f8e80ccfbf1eb02ae8bf3ace701b981e3b701b398db01bf8503ad27080302000001db2d00060390010c02d0011901fd01f601ba008205002063017e7100820400040a0107ed0401040006510106cb0200081001075501cd01000801b5010291020300054401900402000601b101f001b8008205000801011a04c7010e04bd010714018e019e03000408010297019d0400040c01051001cf019c008205000a03d40102be019a008206000c67010601a701092a018901001b01b901b70100064301062701018702000601b10186040203001401010862011076010401020011029c01ab04020007100108029801060e010702af019d01000816010801e401070299010101000601d401030602000701e201830202001a6001b10181008201af0700060d01ae040203000b60010901d8019f01000f10019b040103000d1c019301001601b8010627017f008203060500074d01ad0100044d0101a90200060d01a80100050d019f0100060d019e0100040d01019b02000639019a01000639010e0101082701092501a50100064201052501a10100062501a0040200051d01041001071d0197040103000833010195020300050a019404020300061e01018d040104001401010a06010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block24 : CB (⟨[⟨3,6,true⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,true⟩,⟨97,1,true⟩],127,2⟩ : Box) :=
  MK (.nil) 39 395 0x30602000a02ce010a8502000508010a8402000a6a010701fe01e5010004170105b1020006028401b00100081901048504010400050701b90100062901b8040203000701f7018f0100093601f901000502ed01df0100061101de010008110102a7020006029c01a601000801b901050a019501000902b70181040103000702e401f104010300050701eb01000602e601ea040203004201010c230109a502000a2301079f0200050801079e04020400081001051301c501000729018000000504000601b601059402000e2b01073a01f50100043a01091701e10100060801e001000f01b301ad01000601a401ac010008610105019601850100063c01055301f10100060d01f00100055301d70100063301d604020300071201c104010300082901070a01bb0100040a01050d01a10100043701029d02000613019c0100041301063d0102950200060d01940100040d0102910200051b01029004020400072301fd010008230101ef020300051201ee04020300040a0103060200060c01030601e904010600430101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block25 : CB (⟨[⟨3,7,false⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,true⟩,⟨97,1,false⟩],119,2⟩ : Box) :=
  MK (.nil) 46 667 0x30601d401a5008200090008650108a50200040a01055b01bb040103000717010605de01e401f4008205000c1601058f01f304000e02e401051f018001000602c60111ff04010400050701cf01000508010bce0200065201053701e301000502ec01c784d7e5fba4c7089386aec8ad9b70dd9ee7d126f8a39932fdbf2b99270b03010a2100040101050f01a30100060f01a201000602ab010787020006029c01860100081e01049102000602a201900100050d01d70100060801d60100041b010a020104670102b702000602e301b601000504b8019d0202ef809faa9dca8d04f68cdacffc890bcefc83b9d103fc978a8904c78f8504a28d05ff090803029b020300000289020693d0f190caa8af02b5dbe696b08d019fb59ee6d3129398e105d587790901080352000901da0102810203002f028d01191e01f601f203001603cc01053001fc01f20082050004080110bf04010400050701bf010006028001be010004170105028301e7010004510104e7020006028301e60100073601fd0100060d01fc0100050d01c70100060d01c60100050d01ab0100060d01aa0100050d0189010006080188040203000b0e01c30100083101050a01af0100090283019701000501d5018501000601d50184010006028d0104080101fd0401040005019d010601001201013a01f3010ecb02000517010eca0200083e010a8b0200043e0107890200050d0107880200040d0106010006310106ba0200050d01d10100060d01d00100040d0104b3020005170104b20200091701ed010004170103bb020300050a01ba0100082401039f0200053801ff0100060d01fe0100040d0102e50200062b01e404020300070a01dd0100090a01bd0100040a01050d01b70401000002af0700060801ae04020000030602a901ef00820d00390101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block26 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨89,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 23 421 0x30602a601aa00820800057801e401a8008205000b1201c101a6008205000660010801ff016a680200081001051401be019c03000a2a01071601c30100040801050e019a01000a01c50102b3019904000440010c5a010a08010b3601b801000418010e4601064b0101890200047701096701c7040103000b3b018f0202000502af011602be010901c201bd0100064b01bc0100064b010601a701018902001801ad01051f01b80183030006029101081901077701b30100061501b201000d1501ad0100061b01ac01000d1b01a3010005028f019f01000677019e01000601f60107018501970240fbb0dee2d9a779d1e081b19341ef9592f910b6e2e315f5a15abf060301950203000025000402010420010553018302010300166001070a01af04010300071d01a90100057f01a10100062301a001000f62019b040103000a6f01063f019401000c3f01126b01092701ae0180008203060700093001a70100061d01a601000a3601050d01a10402000419019901000619019804020300082701019502010000018f020900041601018e040204000801010e0a010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block27 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨89,1,false⟩,⟨97,1,false⟩],107,1⟩ : Box) :=
  MK (.nil) 20 443 0x645010841010903a001db04010300086501074201f10100064201082c0102e50200061701e40402030007440180010004110102d1020300051401d001000625010c370102c104010400061f0101f90200065501f801000655010e2401116f01e7040103000a06010601f90115028b01e301000601b601e201000602f80107a5eacffbc9c9f536c29fd5a8ba8902ddd68edfbb3d9d8a8f15f5a167f302df3b0822001201c001057601d30401000010b886b9cbb3930f90c3eaa5ef23e1ccff9737e0d8d90df4d91e9503ad270d010a26000a7b0154d8d496e2d2b9850498bcaf98dea8cf13d78b87cdc3a1119dc4cea5c514d8e582fd0bcbdead0bc3bb0cb9210d0a2e000413010d5501c30100065501c201000455011a979fb8ecf4ef23fde8c3c69703ddb0eab701bff2f37b89091900050401061001060801040601041d01176d01b90100066d01b80100046d0110a284b691c3f94d8093e0ecd751cea991e9278ffcdb25edb904990d0b081e0004450106240107c3b8bd95d39f19fa8bf3cbfb7192afafc93982a9832888e712b11301081e00160101051301af0100061301ae040200050b0100000000019702000003060196040200001100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block28 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],89,3⟩ : Box) :=
  MK (.cons z7Block17 (.cons z7Block23 (.cons z7Block24 (.cons z7Block25 (.cons z7Block26 (.cons z7Block27 (.nil))))))) 26 601 0xa01df01049b0203000505e5019a0408b0cde8f1b9c123bc8f8db59b2ce8e3f1e540b5e5b7379bc70184a1630b03010a2300057d01028d040404000c04d0010e02c3011ded040ef90500051d010ef602000a540106d3020005550106d20403af02010700045201a9040403000406010701b601ff04098fd2dca1e1b5018a8df4f28cf30497d8f088930883cadecb39a2a532cf01b11f0803010003067f04032c000a27016b01000507016a040203000622010ade06c50400043c011a0184011072010b03d101e601b30300060e010501b201bc029103000412010b04a501a001c7030004140118e3028b008206000704a701bf01a203000444011196028600820600060a0120029d011028010cd8028704000a28011055010a140109ac01d90400112001d601980300085b01059b01cf04000813010901fd01937c008204000c03a801080201075c01d501c903000a6c010f01c001c101c600820500081401125a010e01ea010aa2088000820600083a010501ba018302f6030005019801f0039603000434012d9304f004000c5201164a01074601d101c20300041601128102dc008206000901a401f80280030004080105a102ce040004280139f402ca008206001401ba0106380101a7019804000416010eb5028f04000a7401048e0287008206000418010412010fb10407df020100030607d8040300001000040201030605f102850600062a01125401071801dc01d30300041801089601f7008206000a3601029d01bf04000416010dff01ee0082060008200101ad0195008203060acf01e900820e000a01010a08010a0601030602000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block29 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 21 422 0x3060200051301d701000b03b101cf0100061b01ce01000a03d701091301c10100061301c001000b1301bb0100061301ba01000b1301b1010006019b01b0040203000902dd01970223abf587e884c773ffdc8cc1e109afb3fab1089ebe9b01dd8f63210308030195020300000191022900050191011601010d01da01d9018a00821b81d1e5b68bc6fd01bfede2e1a8ebf7029fadb2e5dfed03cad9b3c8ad01969ffcbf028fbf048101082e00040b01054c01d30100060d01d201000502b701cb0100063f01ca040203000f6301bd0100096301b70100117301ad04010300070189019501000601af019401000901f8018f040103001a01010f019101d104010300071001c901000410010b2601bb0100081201091401b504010300040c010d5101ab04010300096201930202000445018f020103001c01870101cd0200062501cc010006250103060200081f01073b01c50100053b01b90100061701b8040200050f0108370101b30200060d01b20100040d0101a90200061701a80100041701050d019104010000018d020800041e01018c0402040012010106080103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block30 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box) :=
  MK (.cons z7Block29 (.nil)) 23 459 0x6019a01069701b404000c340105be01b1008206000d01c501ab018400820500076801f701a90300040601756e008204000a22017a70020004100108440102ee01a70400082a01097101b4010006080102e101a50400040e01075b019b01a30082030607000e04b2010819010613010b03ce010801ce01019b0193008206001a01010606010f02a001d8019100820500050d01f70100051701ed0100061701ec0100092601d901000501ff01d30100060801d2040200060701c50100064501c401000901f001a501000847011a0101091b01ef04010300050701e50100065a01e40100065a01054e01d301000601a901044c010e01b3010a6e0106abceb7a3a4d7ef23f5b4dfb8a10ef49ef4d903fee88b5abf3b0301081d00071b01c70100061b01c60100083201040d01071701bf0100061701be04020300086a01056601b30100061f01b2040203000f2901ad0100057801a50100064701a401000961018d04010300066e010970018901000870011a6a0101c10200060d01c00100050d01bb0100060d01ba0100040d0101af0200061701ae04020300072101a9010004210101a1020300051401a004020300040c010c2401018b040104000c01010e0a010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block31 : CB (⟨[⟨3,6,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨83,1,false⟩],131,2⟩ : Box) :=
  MK (.nil) 57 343 0x6018c010702ab01bd01e40082030607dd02ba0b0008300101ea01c0040004100108029d01049602b1008206000e01e7010de802b4008206000a01db01052e01bf02b300821fc107000521011fc004020400062d01109f02000e02cc0105bd020005080105bc0402040009028301f7040103000701ed0197040103000701a501d7010007029501bf0100060801be0402030015028601d7010007029001ce02af008205005602a5010701a6019801ce00820306188d02ab008200000f00082c010e9102000508010e9002000619010a01f00109f9020005080109f8040204000c4c010601cf01050c01c10401030008260104910200052601cd0100060d01cc0100050d019d020200050c019c0402000535010508018901000418010c020103060200050a01b70100040a01050801af04010300050701a902020004640102a8040204005401010c0c010601010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block32 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],117,1⟩ : Box) :=
  MK (.nil) 23 388 0xa210107b3020005390107b20403df02010700044101d9040403000401010c03b50114f1040ad10500051b010ab8040304000701a001c101000601a001c00401a3020100030601a004040d000411010a01a901068102000508010680040300060701c5020200051001c401000e01d801048d040104001102b601f30100081001072901ed04010300064f01057301cd0100062d01cc040203000614010b01fd01b1040100000500051501b70100061501b60100061501063901029d02000619019c04020300055d01800100082a0102950200060d01940100040d010293020005080102920200062f010c019701154901ff0100064901fe040203000e0188011301ab01eb01000601ab01177001e70100067001e6010004700101bd90c8e2869a976a86c4ebb0f309b0d7f4b513e3d48d01c0cb04cd0d01081f00040401080c010a0e010c69010a0601083901101b0101d9020300051601d804020300131a01d70100061a010a0101091001cb01000a100104080101ab0401000003060800050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block33 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨83,1,false⟩],89,2⟩ : Box) :=
  MK (.cons z7Block30 (.cons z7Block31 (.cons z7Block32 (.nil)))) 34 644 0xe04e50137c7041be50500051a011be3040304000d04d101c50401e30400066b01e20100066b01066901071401f501000614010c6e01079702000614010856010505e5019d040103000c01ea0105cf02030005059e01ce040203000b03e601b10401df020100030601d804030d00040d010705c5018101000605ba01800100082f010d01a201f1010008058b01097701cd0100062301cc01000a23010a2101075401ad0100062d01ac040203000666010616010c03e301062101052701a10100062701a00100062701072b0195040103000e01b4010299020300051201980402000005000d0397018d01000701af01800100046501099faea1c7bcdcdb0cb5bbd9d9b1bd0def96fcb6cf02e2fef3f34ac9c741d11f010822000c01010b02d1018b0100046901189280b398bef15ce0b5b99b875fb7cddf9d08c4e3d10dfeab38a9018f0d03010a210006200101b2c7a49ce99302bba78bf9bb16a2e3a716bac342a1751f01081a000802d401120101091001f901000810010701ec01cb040103000a3a0101830203000501d701820100040b0175010005029a01740402000002020d820efd0082020206e506e31300042401183201056001be01000432011a08010e300104120103e4029404000e2e010bfb02a6008206000e01ef0108120102ef01d804000412010a480108cd01ed04000a3401057101a301c1030004140106eb01e600820600060e0101cf01a304000a01950105bb01e204000414010c6b01019a0184008206000c08010a7b0106d704010400061101049f0200050801049e04020400063401050801f70401030004260102d901de00820600180101090a01060100081a0103df01d7008206000406010a1601080601060401030602000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block34 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 19 498 0x30601db018b0600050801a50100077e01d50100042f01050c01cf04010300093f01c70401000001bb0700064301ba010004430107470193018903000626011802b001051101b8018300820500057f01b5020200063401087f010603b4010185020006240101840200041c010c01010b018a01b40182008205000404010b02bf01af04010300091301ab0100061301aa010004130107028701a10100061101a001000611010b69010a5401073b01950100063b0194040203001201010614010b019201ab040103000b1501a70100061501a601000801a20105018d019d0100060d019c0100040d01019902000601800198040203000751019101000a0188011402dc013b91fada9ba3aead0db28ac797b38305ec8fcaf4f703fca8f3db0482889b04ada301d10b09010a000029000937018b010004370104010005680112028f010187020300051201860100080199010810010183040104000c20017d040103000d32011201c0017d020103000414010454010a32017b01000514017a010008630177010004630173010005070172010004270117290179020103000a2801052101065f01710202000524010e440177020200040901760402030006370173040103000a24016f025db3caff99c753f7acb6a545df91f31a89f306e5630603021a0008010106080103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block35 : CB (⟨[⟨3,3,true⟩,⟨11,3,false⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 30 732 0x30603b401a50600040801039e01a3008206000644017fd184a0d5fcbf029aacbbed9ce973b294a8d179f382855fb98766ad5d030800002100116e01850100062c018401000702990180010004220102eb0200060f01ea04020300052301c10100062301c001000823011303e601b101000603e601b001001204a0010f04a601950401030007019901dd01000602a9010501a401c50100045c010af1eff583e6e9c116a6e6868088e30982fca18bd502cd8cced101a2e3d12c8b018f0d0b010a000028000704b60105d7f3eccfc8a1ff039bca818e9b9b02c9dbb4f8d5179b8ef503bb97750901080301bf0203000001b1022a001103b4010d03aa01db0100061701da04020300074e01cf0100044e0101c30200061101c20100081e0101bf0200060d01be010005038201af0100061301ae0402000a03fe01ad0100066f01ac04020300080101055f01a5040103001801011851017f720082030606000901f301f101000801f30106370101d701a0008201d50800060801d40402000601eb01ca019f0082000007001603ac010a71013aa796c2f6b7ac933197c081ecd2fd4c97b986d59b46f6daeed30bfce58f058699078d6509010a27000a01010d1d01cf0100061d01ce0402000b01d901091d01bb0100061d01ba04020300122301029b0203000528019a04020007019f010622010414011401fc01028d040104000415010801f2010701cc01f9010005620101f80402000001cb020100005ff284c3ce90e9ff01b9ad90a397d8df01a8d0e7a2859741de81fcfd1888fbeb0689d501ab0d083300095a01c10255d2d59dd39ef138e4ecfc9dbb038b9688ef06b3cdeb05fdbf04cd1f011f00072f01072d01b5026f89b7c2f4d3d708cbc19ce3f5f502aee9fca9970bea8ac702f0af0499210b0803022400044e01053001b3010004300101a502289caad5bdc2d111d7a695c2a506ba8aa3fd4792994ee904931b03080301a302032400060a0101a30201040014160103060200170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block36 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 21 606 0x30602000838010c8d02000525010c8c04069305000501fb010686040404000a290106130104f9020005080104f8040204000b04f001b901000456010c04010601c60108c2a6cefcbde6c90e82baf0cbfdf102a48cbeb5810199a0c1c56888d101ac9905e5130824000801a401133f01cd0100083f010dd7d7bcf7dafadf22cd9ee78cf4b1048389dfe6f703cddeeceb01b1eabd159d750922000b04bf0109019801b10401030006018601114501830100066d018201000665010a2e0102b104019d020107000424019804030300050c018003060300081e0111029e01e1040103000b7f01c301000458010b01db01c30100063101c201000c01db010e01b8010f2901b90100062901b801000629010901b801a304010300060101090181018f0100060181018e01000662010701910181040100001782dca7eedc9733bfb6bbdfbb0180caffe6cd7c94f2fb2ff28103ad3b1b2300050190012602fb01730100050701720100081f010e19010195020300051e01940402000005001802a301018b040100000d95da9c98eacf1ae79bb0cce5129bb091910c8cbbcb0ebff108832703230005280108efcfd08984dfeb17aef49fe9d4e707f1b8f6b38f079588ffdb0280ef9101afcf7f0b0824000a06010e01ad012401bf017b0202000473017a040200005bcaede2d1f9028ddbd9c0ed02bce5a1c70187ffdb4e8f270b010820000a61014388badabfff8d50c2b7e3ffc90292ffbacd991cecbfa92eb9af6d9f01f70d0b010a00000194a4d0a985f5b70196b4cac5e7d901dacb8799a145b6d2fb599bb1738913010845000a220106020114140103060200230101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block37 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 23 856 0x62501072901e501000429010804bd01069f0200050801069e02000656010604a401061401058502000614010c02b00104d504010000060009049d01a90100063201a80401df02010600042001d4040403000507019d01000630019c040203000702e301ef0100061701ee01000802840107039101ed01000601ed01ec01000601ed0102e5dba0adc58cd305d497c7c483b510ed89b293af099884d4ed0d92ad9f01a7a904810d0800000b8b86c3c3f7e3f917afbafca3a28b059d84eae8c724c58a9314b08f01b10d46001201c9010299b7b2cea8f9b3c501c79ee094f7fae10293df8386cbef72bb97aff72aa2b2c707a78b0ab35d270007019101209ea5d495fce5c92091a4dcc39fe52496d5fce29701d3a788cb029ce0fd01f487090108240006010123039801dd040103000904b601c10100065f01c001000801bb011199ef8bcb80909511c1c3b3b8b99b06a7e78985d7018fa0c1f72abe8544eb5d0321000503a0010801b4011702b701a3040103000409010b01ae0106450110decdbce2e5e3cd089a9aaafbed853596e894d312e099b909cccf10d53b0d03010a22001569018d01000617018c010006170109520181010006190180040203000703cc018001000702e201a10100063901a0040200053101060c012203bd01043a01020100057801920402000001ea929eb2fbcfad04c79ce5e0ab8b09dd8eacdf850b9ff4afa3128ba3cf01f4e102df0b29000929010193f8a18da5c8cb03d0d4d4f5c7b907e6f386b5ff53a896a910f3972dd1750d03010a2300041e011e02ce0101890401000054cce6facbbae71a87e9b6ef9307e996c48901bce2e7019abd752000055f0101dd889fc49b8e8304e8a9abe1e8c70ecf96b4acef01d3b9cdbf3c9ff910d51f010822001201c50171020200044701700402000002b89ca0c688cd20b9a8bcb1ab24d5a3b4eb109cbeed17e6c90de70d210004200107bce3db89908116a2b4e280a90fcbd4f7b513ced7812797bb06e5211c000a3e0101a2dce6e2cddb07829ac1f0e901fbf3faf301d587d524b53906000001aab6e487ebf3028eaae3aeb127e8ebdd19a8ed02970d0301083600082c012d8e99f196acbd71f6b4abf3ed4ffba1c98738a0ccab49e3cb2aef4f010800002000061a0112160104020103060200200101060b0103066504010500050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block38 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],143,1⟩ : Box) :=
  MK (.nil) 20 492 0x80197010ea50200051f010ea404079705000554010792040404000a540111ab020005080111aa02000423010804010437010a170108fd020005080108fc02000631010a4a0105830402cb02010700041501c104030300051501800100051101f10100061101f00402030006170102a7020300051a01a6040203000a5e010d4401a301000644010442010534018f88e9d6ce8f9502bed3c5a5f78d58fbc7b4ed16e1a2f30f81a718a9061d0017360197040103000a06010c04011c7301028d0200067301096301e301000463011588cbfcdeddd0e70cdbeea5c2dbdb08effca7d38f01e18be3815b88d308c10b0108220006170101c70200063f01c604020300060a010a01f5011b01fd01bb01000801fd0101a70203000501ec01a6040200007acae9c98480f503b28299cda49b06df9bd5dd9504ecaffced03e3ecf50382fd019d0d0800005cdf8ff789cca101b383b5ccbae7138cf2e89902aba6d769c503ad0b470004230156fb8cc49c80d302c693f1ebedc708aebadbb0e105eca6f5af68f4bf17a70d1f0004200104fa96facde1d50ee9ba9fcdb715f78da78504978eed01a7a9049313011d000d290116a59191cbd2a507fac8d4f7e70db1f5adc50184a7b93d8d02972103081d00040e010e2401030602001e0101040801019d0401000003060800070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block39 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],83,2⟩ : Box) :=
  MK (.cons z7Block34 (.cons z7Block35 (.cons z7Block36 (.cons z7Block37 (.cons z7Block38 (.nil)))))) 26 698 0x18f02000608018e01000705ed01c701000601b401c601000705c3018003060300093a01b70100040e0109069801ad040103000a5901140793010b05c801a504010000018ec4b9bee4a2f50291e1b3aca1ef07b9c8e3efa506eef8c2bb029994e902979b03931303010a2c00060e010a018301227d01019b02000604b2019a040200002baf8ac690e0e301d5f9849ef0f303e6eaf59a9b05fef487ff049e92db0888fb24fb0d03010a000025fdf0c4d6f0df079eb1becd9d31dcc0830ba1bd0a873b440009048e010a04bd012405bd017d0100050187017c040200006efa94f898f10fadf5c2abf304feeae6bd068f9fa509eec111c12703210004230197a386b891d3b502c681f1f5948b68e8cedca963f088f96ee1b53d8d01d10d1f0004260181f2f180f8dcd302878488bbafad058b898283dd01f9b7d1e502d1968702ebc3630b0823000806010e79016f0100050286016e0402000004dbe5c5a1a1d507dfbce5fbe90dc8c2909b14cd9e830888fb04f320000b46011a02860107a601d9040008019a01777202000c360101ad01950400041e011601ce01049101c900820600047a0101c702000601f701092c01bf01c6008205000e0194011202c1010801c50102ff01af00820600080101053b01c401ad030005018701f2019d00820500070c01f70401030009029301cb040103000507018b020200056f018a0100061b01050801f104010300050701cb010005080102ca04020400053001fe01aa008205000e59010e4d0108018d0107240191770200040601766e0200040701018e76008205000a6f010801810101817203000466010664010e44017d01000405017b01000405017502010000730201b9e7a79df4e5fb01cbab938dfd8901dca4f280df049ae58d0ffbab11950d0108037102032c000801010e22017b6f008203060600081e010a0601080e01040601030603060400230101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block40 : CB (⟨[⟨3,6,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 20 496 0x80201030601bb018d008208000c01aa010b01d501e10100061701e00100095b01d70100054401c90100064401c8010004440109fbaa9fabcedd831dd1e6bda9f0b709a8b7b9f3b108acebaab103af828903d7c501c123000f02d701c10100054b01b70100064b01b601000903e0019b010004340106adb486f29ae0b504fab4e8c2a0c504b6efedc5029cf4f502d08301f70600000321000e02c301950100046101018f0200062f018e040203001e01010702e601db0100061301da04020300093701d30100063701d2040203000f1201c301000612010e01d001040b0105029c01b30100060d01b20100050d01990100060d01980100050d01930100060282019204020000018d0201b5eab9a9e78b53ef8dbbeb01c1d9dae51fb0f11e955d0b0108030224001c01eb0117c0c8e5c6ccdb31f6f0b3d89d6ca8faaf8701b288c2cd18a48f04930d0b081f000d6d01d30100093701cb0100042d0105a4908ecfa4c304c58ae9f0f50596befab5018ff8f3348d01b11a00053a01093601bd04010300072c01b70100042c011184eb858385cf12f1d4e7bbdf0d98b2b7a50498a1e724bf51061a0004080100000200073301ad01000433013afbcdaad3fd7deda58be303efbdcf05add105d901061600061b010195020300050a019404020300040a010306018f040106001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block41 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,true⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 21 556 0x4130101f10200062501f001000632010602ec010b01bd01e501000501bd01d50100060d01d401000503b901cd0100061b01cc0100062e010d7801c10100061301c001000b019501a30100061301a201000b13019d01000639019c040203000902c5019501001a0392010b1901eb0100061901ea040203000601c201093001e10100061d01e0040203000d7701cf0100053401c90100061301c801000b01e901bd0100062101bc0100090399019f040103000743019901000502f8019301000601b5019204020300100101101201043a010f3c01e70100043c0177cf9883b7ccaf0283c1befccd9d0297b9e99cf978b7f9d11b9ae511fd63031f00054a01040e010f01f901dd040103000d01e901cd0401000075f7d2a2c9c8d547f9e8b6f0930ac0c7ca8303b7f3ef03cddf01f70d01082300040b01051301c70100061301c6040203000901d101bb0100060d01ba0100050d019f01000601a3019e0402000001990239b6e8f8bcf76ba0c4f8d51182a6bd09e4af1cab27060301970203000001910228001d01db013387f7a2a4b1ab018baef4eaddc903f0e6d494bd66d88fdf3481a905a90d031f000522011182d2b68c90b956d4d3dffd8141c786acd948c6b89f0aadd908e1510108000020000d4c01e1010004170101d90200062101d80100092101c90100082101073301c30100063301c20100093301b701000c1401071f019b04010300040d01061b010197020300050a019604020300040a010306018f040106001f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block42 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,2,false⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 25 457 0x60201052801a9023dc888c9e3c6dca124d0c9cae8d2bb01f684b584e9059889d94eb10b060320000701a60101990215ced1d991c2f2b3069ddbe9b9b1c703baf0ebd903ccc49903b6e90acf1b0308030197020328001201010f018101fa0190008205000f03c501f70100062b010d01c901ed0100062501ec040203000d4201d90100064c010702d001d30100061b01d2040203000637010b01c701c501000601c701c401000601c7010b01a001a501000901bf019f01000801bf01090192019702509e82a1f49af702adaa8592b69b02b5d4d3b1d313ada68f09d08b01950901080323000570017c80c886a3efb30ee5e1a9e3c709c787a6ef36a4f50ed9271800050801084201073e01950202001701e8010a0c010d01b801f10100062901075b01e70100065b01e604020300070a01d504010300071201cd04010300040a0103060200097d01c10100047d0107c6c592e3a38ec508f4d9868288990197fbc5cadb22d38ecf2eafbf51cb02970d0800002400051301a30100061301a204020300083601019d0203000535019c0402000004f49efeabc9d89504ebd0a1b3b1bf05a396968ad523a6f5bf02ecfd01d12103082600040a01080e0103060195040106001f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block43 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,2,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 27 406 0x3060200096401c70100066401c60100064f010c6201054501a0019c008205000701e401a1019b03001454010d019f01bf010006018201be010006150106430101c302000603bf01c20100066d01050801af0401030005019001ac019a008205001a01010801ce011801ec01051501ad0100064c01071d019d0100061d019c01000a1d010b01f2018301000601cf018201000801cf01113001f701000e30010d1401e501000414010f01c001bb0100082a010624010b1001b3040103000d019601a90100060196010a59010701d901010100090198019b020103000820011c0101061501052301a50100062301a401000623010604010e4301029502000508010294040204000c1801091201fb040103000a4b01051901f1040100000500043b01092001e10100060d01e00100053501b90100061301b8040200055801051501b10100061501b0040200050d0103060200043f0101a70200060d01a60100050d01a5020000030601a40402000001990202d794fefaa1cb04b09788d5bb0484bf93c902a5b5db3d8d3b0b010803022d00270101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block44 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,2,false⟩,⟨31,1,true⟩,⟨59,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 34 605 0x306018273050004080101b4018804000c7301071301f501000602ef01f401000b04a701c30202001106df010f069001da01b1008205002304a0019d01b20082030607000c3b01028901b00082060016010106110104ff020006018e01fe01000a01dc010c04a7010504b901990100060198019801000801b90108019e010902e301bf0202001501af0120019b01080401050d010504c701049b0203000501b2019a0402030007019601c3040103000902f401a30401030007039b01f10100041701029102000601b60190010009048301ff01000901b801eb01000501b801e701000601b801e601000801b80107019101b901000802dd0132049001071c018601ae0082030604cf01ad00820d000501a301a3040103000701ad01ef01000501ad01a50100060d01a40100051a01890100063801880100040d0102dd02000601eb01dc0100062301050a01f501000902f101e3010004700101df0200061301de01000a01990101b5020006029701b4040203000a01dc012e02d10104a701ab0082030608000610010000020005150108019e01800100051101cf0100062101ce01000621010415010f0183018d01000608018c040203000601ab010e6401051301f301000a4c0102cd020005080102cc040300055a011af9e880f1ded3830b989f97a5e59b038796e7cac90291ccafc102bda18760ab270d082300040a010b1601fb04010300060197010d2d01ed01000a1d0101dd020300050a01dc04020300071001d7040103000d1601c304010300040e01085201070a01bf0100090a01b70401030006320101af04010400240101080a0103060200070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block45 : CB (⟨[⟨3,6,true⟩,⟨11,1,true⟩,⟨13,3,false⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,false⟩,⟨79,1,false⟩],115,2⟩ : Box) :=
  MK (.nil) 42 434 0xde502000508010de4020006018501050a01ef0100080a0106a504010400062e0104c502000b02c401b401ee008205001c02e4010404010412010801b3010999040104000e68010797040104000a560105c10200064101c001000a41010486fb89c9afbebb0894a4ab91d4f103ede7e3abb104e4cec6f902f7b3ad059db321000d50010501000602c601059002000702a6018003060300073901f301000639010674010b1f01df0100060801de04020300066d010c018b01051701ab040103000d41018502020005440184040200003cabef9bc28493851cffa7d5b1b09b26ceb881f8a90290a5ef814baaad0a87270d0b010a2900040401040a010b4e01ef0100044e010602010306029f02010600053801930100050601ff010004060101ef02030005019d01200101050d01d5010004710102c10200061301c00100065a01052d01bb0100060d01ba0100050d01a10100060d01a001000520019d01000613019c010004130106390102950200060d01940100040d0102910200050d0102900200040d0101fd020300050a01fc04020300071201ed04010300040a0103060200060c01030601e904010600490101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block46 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,false⟩,⟨79,1,false⟩],115,2⟩ : Box) :=
  MK (.nil) 49 511 0x30602b201c60600045d01079701f70400060392010c048e0111d30200061401080181010501ef019b0100060e010703ec01ff01000b03ec01d50100060801d401000902bd01d401f30082050009029e01c50100061901c401000601c201050d01b50100041701029d0200060285019c040203000702a10189040200090c0102810203000702f7013e01011603b6010a02a3010ead02000a0c0109fd04010400081f0107810200041f010601fb0106b50203000501f801b40100061b01050801cd04010300050701b102020005039001b00100062c01051301eb0402000902c0010e01d1019f01000608019e01000415010901c601bb01000601c6010502ee010501b501ab01ef0300123801070a01fd0100090a01e30100040a01050801db0401030005018401bc01ee0082050032010105018d0197018b008205000408010dbb02000614010501e4018001000601b301069d02000b01e001b90100060801b801000617010801cb0102b70200060801b6040200060701a901000501990102a80402000002910219d495ced3ec8e9122a7af81dd83b70a989aa185a302bce79a8509b1db632103080302000001ff300006080101f90203000571011c010120610104c001ed0400143b010bbb02000508010bba04020400060e0104080105e104010000060007020106039f01eb008207001a01010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block47 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.cons z7Block40 (.cons z7Block41 (.cons z7Block42 (.cons z7Block43 (.cons z7Block44 (.cons z7Block45 (.cons z7Block46 (.nil)))))))) 47 690 0x702a301cd029b030004100109058401cb01f000820500081a010bbe02c2008206000e350108120102e501de0400042d010a05a7010f9102000508010f90040204000c02c5010502df01e102800082030607000f04f401c601e70082050005019001bafd0429f18ab2c8e9dbad0296b9ecdfc1bf9327fffca5a3db1cf6c9fccb09ed8fc505ff9509db270b010a030100030601c6f10403350007029501f5010004330106b10200050d0106b00200040d0105830200050d0105820200040d0104db020005080104da040204000901c001d30100090a01c1040103000703e7010502890102f1020006230105029a010802010701e80191040103000507018701000601cd01860100050d01f50100060d01f401000502e101e701000601ce01e601001e04fc012c04e0011204d4010602930101f7019f0082060008028901088601be008206000c03b50107e301bb040004080105e701b9008206000c01ef01094301ef0198008202a3070006019401a20100061b0105018101930100073401fb0100060801fa040200060701f10100062501f001000b018401df04010300071f01b7040103000602dd01065f01a601000445010b02c601a30100065b01220101050701990100060d01980100040d01028b020006018a018a0100040d0101f302000601ac01f20100047d01070e01e90100080e01057d01b301000801aa01140101084901048fd1fb8cf7fde707b9b5d3c3dafd07f4d3c3c2e903dcacc2a10290a38341f501d10b0824000406010e1d01028d0200050801028c02000c68010d2d01ff0100042d01096f01eb0100063901ea0100063901060193010b1401e104010300082101091f01d10100051f01af0100061f01ae01000c1f01050d01a704010000019f07000617019e040200050f0103060200061101019d020300043001019c040204002601010a06010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block48 : CB (⟨[⟨3,6,true⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,true⟩,⟨79,1,true⟩],157,2⟩ : Box) :=
  MK (.nil) 54 649 0x2acf0200050d012ace0200040d0117dd0200050d0117dc0200040d010ecb02000508010eca02000615010603f7010701000602a40107a0040204000a049c0106f502000603b401f4010006260105039b0189010004260104fd0200060d01fc01000503cf01a501000601e901a401000629010501dd018301000b039901d704010300061101039f02000608019e0100093f01ff0100061701fe0100091701f30100051701ed0100061701ec010009049701e901000504af01db0100061101da040203000602c10102c302000704c101040202005c01010901da01f3a102000601d901f3a00402b9d7060005180102b9d003000417011feb02000517011fea040ff705000553010ff50200043c0113fb0200053c0113fa040a98da9f9fd1eff309a9d2fd9dd8fb1ab2ac8cc98934f8d8b2fb0ef1f4f101a7a904931303010a03012c00042101fd01000417010d8902000521010d880406c702010700042101c4040400000500050d01f101000417010997020005170109960200041701050d01ed010004240106c70200060d01c60100040d0106830200052701068202000801cd0105e502000a38010a360104e50200060d010501d5010493020005080104920200064b01071601fd0100062001040a010b5b01f304010300071001e10100067501094101c90100054101c30100064101c20100067d0108fdeee28ea8bf870186bea1b2e3bd069e86ead502e1dca101e5db01fb0901082000080101050d01a30100052401950100060d01940100053c01870100052f01038604020400070e01f9040103000b2501f504010300071b01eb0100051b01e50100061b01e40100061b0100000200050d01e10401000002d30700060801d204020000030602c202ba00820d00590101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block49 : CB (⟨[⟨3,7,false⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,true⟩,⟨79,1,true⟩],165,2⟩ : Box) :=
  MK (.nil) 57 633 0x71e01049902b8008206000a79010d9602d30082000008000801b1010812010503b501af040103000704970180000008cd0206000505d701cc01000803d60106c702000603b801c6040200000fdfb388bad9af8923e6b1efc4a1810ca7f7a39e9d0de7d2a18507caeffd0485b706fb75092a0008380105038e01b30100083c0101f8df8da8b0d7dd01a49dc0de83bf01a59ceed8b901abb7f3f528d79b14af3b0b03010a24000f01bb01ff0401000005000a0201054201c10100046f0103b30200060801b201000701ea01a50201aebbb9c2ffefcf2eabe6eceffb22dff1caf917faa1891881ff37e3270d080303a3020326000702a1010602f1020184ff9eaddfabb322a1cdceefa10a8386c6c70288ce8301b0c701f31303080302ef0203280004380102db020104003001010501a3018202d203003001f0010601ae0128e802d004000b01b60121eb020005080121ea02000862010a8f0200050d010a8e02000502a001bb01000602a001ba040200060701fb01000602b201fa0100040d0106970200050d0106960200040d01059302000602a001920100061b01050801e304010300050701a7010005080104a6020008110103db0200060801da040200061301060100050d01b10100051701a3020200050a01a20402000005000508019904010300045901039502ce008206002e01011e0199015a9d02000517015a9c042d9305000517012d8e02000417011ad502000521011ad4040dad02010003060daa04040e00062401108b02000424010ea50200050d010ea40200040d0109af020005210109ae04020400060a0108e50200040a01050d01ef0401000007bf070005080107be04020000030605f102ca00820e001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block50 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],231,1⟩ : Box) :=
  MK (.nil) 17 481 0x420010b7a01fb04010300096e01ed0100066e01080181010d018901d70100060801d6040200065801b5f2b8cff7e08301eaef85f096b902e291f5908369d7c0bd0add910cb9210b0820000406010c01c40113028101cb010006018001072901c90100062901c801000629011b01f201ad010006018301ac0100060183012c82c5f4b5f7f6d301b7feb1a4e3e3cd069cef9fbeb08f01f6ffc6d1c50192faff8708f1bd0f9b018f0b010a2c000f0181019701000601810122db9b9ced8ac902f2d5c7e6b103aaece3dd02e3acd546bd7519000b01de010f6f01930100066f01920402030006480111a0ab83e3bae4c3019486be8fddadb941b3f9e7acff01b7b581cd16edf5159d01f3010824000e0101052f018b040103000601a401066701187501028302000575010282020004750101a7dea0f08ce503eee8b5cbb7018acc8eb14fafc33db1750600002dd99cfee2a9ff78e0d9fae68f168bda93b508f3e3e514a98973d905c701390005019701080401060a011c018f0101f9020300052201f804020300041a01126a0108480101f70401000018a7f3b0f6e7d310efd1b58def22b29596d937dccfd701d3b7750600000eedc2b0cda7f503ea9889acbd02ccf4ecb90188c8bb71ed06fb270d084000080a0108080103060200130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block51 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],231,1⟩ : Box) :=
  MK (.nil) 19 475 0x402010801f70114ab020012018c01108b0200050801108a040204000a5d010e01fc0109f104058102010700041101f804030300067d0104cb02000501970104ca042497dba1bfa9e33485abc2ef9b22a5e2e5c50b8ce0f30ea9c509b913030803012300047101a5040403000a2c01071801f301000801a7010f1a01db0100041a010602010f1401b5040103000c018e010508019f0100066101095f01ef0100065f01ee040203000c02ad0107c3c6d4deedab9d01e183d68087e902ceff848ec301ead3f1bf029994e901b7a7752123000501eb011301ac01e101000801ac01056601df0100062301de040203000a01d4010f028c01d30100063201d2010006320149d2f3e2bcd1ed1bbaac8bdafd07dcede9e30998909901bf8563061b000901da01db0100061101da01000801da0102cd02000601c901cc040200001bc28c96f7b29f4dd6a59bd4c301d9c2f58701cca501f70d1d00145f01c104010300053d01806380c0ddd2dab701c4e9cde1f7cf338fcfc7db4390e7b10ec2c918d727090820000f2801bf040103000406010a04010412010e0101053901b3040100002288dbf698f3a30ccbb688afd110bff2fdb722f4ceeb0ec2c90f9b5d030823000a010104130102a5020005080102a4040200000306000000000c00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block52 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],89,2⟩ : Box) :=
  MK (.cons z7Block47 (.cons z7Block48 (.cons z7Block49 (.cons z7Block50 (.cons z7Block51 (.nil)))))) 27 470 0x606010702b101ef0407d0c9b5d7abe95be8a2caf997018bfff6c3e96a84bec152dc993d8d01ed0908032300043a0102b7040304001202b00107029e018d040103001002d801119704080400063d0108cb040304000802bc01038d02000601b2018c0401c7040005200101c6040404000801a0010a0293010b950405cf02010700046d01ca04030300086d0107d70200051f0107d60200041f0107300107730104200106f70200060f01f60402030004130106dd020300050e01dc0100063f01070a01810100086a01069702000e3901051301c9010004250106150105010006560105be0402040006018f01008000000400051901fd040103000e02a90104cb020005080104ca040204000b01ae01fd040103000701d401e70401030008130101bf0203000501c101be04020300040a010a53017d04010300041601020203b506f806000408010f890b030005018a01163201043001029c029b040004080103f202f404000428012c920498008206000a78010e1e01030603bb02a40600041c01268d02f600820600082201071c01af01ea0300041c0107af02da008206000e3801028a01d3040004140116f202c900820600061c0101cb01b70082030611c202c200820e00060101160801030602000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block53 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],79,3⟩ : Box) :=
  MK (.cons z7Block3 (.cons z7Block4 (.cons z7Block5 (.cons z7Block6 (.cons z7Block28 (.cons z7Block33 (.cons z7Block39 (.cons z7Block52 (.nil))))))))) 28 426 0xc1a0109dd0404f702010700057701041a010a028d0108d30404ad02010700045d01a904030300065d0108150106c1020005080106c002000425010e2901050d01ff0100046e0105f3020005080105f2040204000a01e9010a01980104ef020300054201ee0100066b010654010196f8f1f5d1b78502edebaa91c0eb02c3c8e19ce701bd85e4a90afedf05890d0903010a240010028c01048702000814010b7401ed0100085e01052301e90100062d01e80100042d010d6301d101000629010d01a301e50100066501e4040203000b0e01c5040103000b02dc01cd01000c2c01091601b10100081601061201071001ad01000744018001000701fe019701000534019501000671019401000e018c0102ff020300051001fe0100065201081201029b02000629010b01a4019f0401030014018c016b04010300085701072301890100062301880100042301164001018102030005510180040203001223017301000507017204020300042e01044001240101061401018673030004070101837200820500080801081a01786e0200080a01766d00820400080c01040601040401030602001f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block54 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 22 742 0x30601f00195060005019301c2018d030005080190019403000440010201000605b9010286040300060701fb0100065501fa04020300090c01e504010300093001dd040100000500054301ae0193008205001c039601050d01e30100041d0101dd0200064501dc010006029a010803cf01019a018c040004240101990200041c010801010f03e501de018b0082050004230101d702000601d501d6040203000d01b801cd01000801ec011101e601bf0100090a01b901000903b201af010005018a01970212e084a8ef9af6df33bb9d898fc69503ffff8790e501a0af9fcb35c18909b93b09080325000566010f03b30195040103001c01a1017af4cde5f6ecc701bacec5c7a3a71bcc92abaf1dd4e0b156cd9512e95d01081f000d028c01cf01000502a801c90100061501c8040203000b03e301bb010006018c01ba040203000f01ea01b501000801d8010b01c401ab040103000601d801020102000e1a011a01ea011cc286a9a38091d72297c097f3cecf1493b3a9dac70582b3caa7138bdd12e901b10b03010a250008330106018701a204020000040600071601100196010501a2010a01bd01a3bedbeba996b101b7adbbe8d28d25a5fcb6c10d92ad9f03a6cd03d70b1d000c0384010912019b0100065c010b02ec0197040103000a40010b50011901d0011202da010702a2018f0100047c01040201030602000b01d4018d01000619018c010006190104060200097a0189010006130188040200050b010554018301000654018201000454010f99bcfc9997a0cd2ed1e2e895b9e523fcd786e5ff01aef5a1b913e19508f7210b21000d01a5017f040103001001c4010713018b01000613018a04020300134101092e01810100062e0180040203000d61010650011068010187020300053101860100044d012cb1e1e4b4808d3aadbcd7dda566cace94bd018bbfaaa531a0a511d70d01081f000408010812010183040104000e20017d040100007b0207000415017a040203000a010106080103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block55 : CB (⟨[⟨3,3,true⟩,⟨11,3,false⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 35 654 0x306069601b4060004080105a501b20082060008390105870200050801058602000646010503dd01bf01000b0c01dd0100060c01051501b904010300060493010504a2018301000604a201820100040d01029f02000604c8019e040200060701f70100061101f60100041101056501f10100064601f001000902a101d7040200064201c90205dae4aca5b6c8d3088ae7b1d0ec950497ffbbcfc101daf5a2d301e3ebfd5dcb1b0b080301c7280005058301c1010006019501c001000501a801bb0201030005018701b401b10082050004680101b302000e04fe011e02bf016ba3fdcec4f7e702bbc7d7f584a901bc9af1b1851cd297f906aebd01ab03010820000401010b14019901000414010a028b010501cf01870100055d01f30100061301f201000b3301ed0100060d01ec0100040d0101d50200061301d4040203000903c701d10100061301d001000413010702fa01c70100061701c604020300074901bd01000502ce01b901000602ce01b8040203003001010901e701957b00820400065e01056101d10100061a01083c01029301ae0082060005018b018f010008680101ea01ad008206001801010634010430010b02a9018000000497050005080104960200041101054601fd0100060801fc040203000d1001cf01000a10010508018d0402000901b90102f50200062301f40100085e011201cc0102cd020005080102cc040204000d1e01ff0100060e01071001f10401030008019101050d01df040200041b01db010005080101da040204000b4801c50100042e0101c30216deebc0b0b1d51ed2eea6e5e1428a90b1d54cfaa9df04e5c106c52703080301c10203000001b92a00061a01050e01b102010300042c01062a0101ad02010400080101181a0103060200170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block56 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box) :=
  MK (.cons z7Block54 (.cons z7Block55 (.nil))) 20 499 0x30606e301f40082080009028001bc019b03000801e80105018d018001e003000508019e01d903000601e70106ba01dd0400082a01120385010602010701bf018801c000820500106b0102df01bd0400040801029b01aa00820600060c01089102000a270106e504010400050701970100050801059604020400080c0104d30200060c01050801f301000c76011403f4010803cc01095601ab7f00820400044f0177010004070101a77e03000417010a03b101073101957902000a01a8010e0185010512018f04010300040a010b77018b04010000018502019feef7f0ddfd9b01fb8cebc38df90191f485a0ab019385858901be8ea301cebd06c5210b010a03018302030000018102039c998be5a5bdf305f5ab8590bb89068aa3e3f6f103a093a8c50396bfa90191cf01b11308030260000e7201081901018d760082050004020106270116790177010005070176040203000601bd010b2c01050f01720100040f010b27010a32010c019701736c00820400062201710100050b01700100040b016f020200040d016e040200053801080601065d010826014ba2e0a2f5d08701b084b6abedcf60eba0959b0ed5aa9908938d130603021e00063501690226e28ad4c3e0bd35adc4ace2e13fd9c2f08f71aef0af24dc974ba101b10908030223000a12010c0e01030603060400130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block57 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 21 818 0x404010412010e8504078b0500057d01078204030400066101051901a70401030006190104150104350106eb0200061301ea01000803f40100000603000605a501068c0200067b01044101059b0200055501059a040204001003800104ff02000530010c01b201bd0401df02010600042501de0403030006039e010a03d80102a502000802f70101f50200061301f40402030009019901f30100061701f2010008170107018201ed010006018201ec040203000e03890102cdc2c8d39181e10cad90f4edd5b31bf7bf9b9ecf1ae7ad870ec79b1aa301f720000602d9010a8dd3d3fcd1c150e4f6a7ff0ce2b69504c7b705e5010617000a01bc010c0601174901e30100061301e2040203000901ba01c50100060d01c4040203000d01ad010a01f3011502a301a70100065d01a60100065d010763019501000463011dc7ffbde1eec09508fbf3d9ace18b05e08cfb9ca501a3eed5d5169ac722d1790b21000902e5010c27010d01c6018f01000627018e040203000c01ca0105130181040100000500071701af0100061701ae040203000501a301800306030005018801a3010006018801a20402000015b78ca4f6e8c89904eee1cfe0acef05f1b6ffb1bf21819fcb10e1af04810d03082600080c010a02da010a02d6012cf2efe0caeec9a72096bb8ca5a9b711a287f5a4e301b5d7cec90fc1a1218f490321000b02a0011325019501000625019401000825011402ac01018d0200051401018c040204000a01d4017301000502ab0172040200000290b2c8ddeadb04c5b6838a9701a1aad0931c83a51ac7490b010800000589c7adb8afd9058fe195cbe302bb8bdafd0193b09d58d501db213d0004290106018f015fd68bf1acdf9b01afd0b8c3f2d70498f8e2a0876d9bdd812982ef46bd01b11f00041f0140a9f7e0d78fc120e2f58ec0f10be4b1aa9f0187ffdb6caf04f30d0308000018eafadfff95d135dcf29986af09b7edf0e106e4e5fb0282b503933a00051d010c95d6cdf3a6c90bd2969897f301bddbda870b91b908e1130901081b00080101102d01138590d8e7ec8f07b9fdf691f901daded1bd01c0a1a701fcf50b0901081d00042e0103060200200101060f016702000003066604020900050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block58 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 18 715 0x8680118990200054b011898040c8d020107000422018c0100064b010804010451010e0494010c890406850500051f010684040304000a500105f10200053b0105f00402fb02010700041001f804040300040801091201bb01000412010803dd01050801b704010300050701ab0100061b01aa04020300105f01029f0200050801029e02000473010b03a501ef01001303a501cedcc7b7d7b8cb11f0bef3d8f2b311abffbf93e34890e2932b91c917fd01b10b03010a2300041601175c01c301000602a9010b02f301060392010e9ae085a7f8a7cf6e8fa5d6a4f0e301dfe8d983de9101cee38e92bb0191bb96e141899301b9e1630829001b01cd01ab04010000619597b1dec58902bef3bcad8bcf03f7f590e9dd04a4b2c98d1398ab0cb9490b03010a00004f878cade0f4a1459ebce48d9b0eefa8b4ff0ab5cac302b7d901f70d0347000903840110d7ddb9edee9f03f4a9abf8f102a4b6c7a30198f8bd57f50591270908000001ee9a8995f4ab9b2ae5fef8cdef0bb5cde1cd02e890a30395c5793a000602bf01d0dfcfd3f5e3c307a7d899e4dfa70198cbacf69f3ad4cdfb5581590b01081e001201010d1401a301000a02fc010916019304010300072201800100061601053101bf04010300060c01060801065901065b010f1f01ad0100061f01ac040203000a01010b3801a90100061501a80100061501072301a10100062301a0040200051b010608010e63010187020300042e0101860402000002afd58abbcbd097028fe7f3f1a7f9079299c389b772daa58d01a0c39b01ed8d04cd0d290007240114d1e5a58088a91b9180ca8be12081e5d4b50afacab108d6b31bd109011d000561011663017f010004630102c9e8cf9cf0cf0c9bca85e7dd2091e9d9fb19be859724c7e50aeb4903080000079387ebbbf1971ff4a0c294f51eb7fddbad0198fecd8701f8d19303b5b705911b084200181f01040701710401000003060700210101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block59 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 18 599 0x50196018001000b3a01e10100043a010287cbc2c8b682b6e904d28ee89fa8fc8d3deea7fdf1bf04c9a4ffc70280ef915581018f0d0301270005039c01094401d30100064401049baadaaec9eebf129dbd8f88d78b0698c3e795f50584c1a5cd07e1f8df01a9b1630323000701ec0113019901c7040103000840010802c601114801c30100061501c20100061501073301b90100063301b80100083301082f011a049501019702030005260196040203000a01ef010c01d7010c01d101018d0401000001baf3ddfdc9ab04d0d1a1e8cf05cab385f701b287c5148d7f06000001e7929484c9a30382fcaf9bb3019bf9e93ca702970d0339000a02e0016df2f29e8692cd02a8b8c8f6dca507e5d8f0c7a1018cb2afc105bd8b15b349030800004dafdeebacee8f03aa8dcbf0b49105a1c99fd2d702f1e9e28b01ecf8f3019abd4944000601cb013df3c5aaa497f701c7f1e6c8e0c702f5a4b1a5a304eea9ecb105d083890c9a8b0bf1270d030a2600080e0112028d01042e012801ff017d01000501ff017c0402000006d997b69daefd38b5e8d5e3c30787ce84bd06d2f7ff018cef0b1f001101b301028da8a4d8ceb9cb0b9093bdc58ba504a787fea98102e3d49d9f01d1fddd02bdff07ff0b03010a000001bab0a4eedfa0bb04a384bd85b5bd08b0c8efe6e502f99fce9301bdeee532cf018f0b0800001cf4b58ec9c0e1018ce28983a1d7169c9ca9d54a8cdb1cab01ab0b01086c000c3301228587d1e8f4f503f488c5e28515daf1d10ab0f10fb301db1301081b000a060103060200042c01200101060f015d02000003065c04020900050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block60 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],167,1⟩ : Box) :=
  MK (.nil) 17 512 0x608010c04a6010ee7041ab0a3b3c0aca106e390b680c302bdc5d7eb01fa95e501c2bd01db090108030100030607b304032a00050701d1010005080104d0040204000701dd01a70100064601a601000701ad018003062693abbffbd7e4a74ad6e2a0a0b7b55adacbcbb5c12deed1da9d238f85c92193ed19c33b27000502a0010b43019f0100060182019e01000667010b88bbf3dbbb92830ddad5e3ecefbd1581b99bdcb108cdce92ab019da69b458101d1090824000e02f00105080187040103000e02c801051301f30401030008130102a9020005080102a80200061301052d01f90100062d01f80100042d010602010306020006028c010415010f7f01e90100061101e801000802940101c90200066e01c80100046e012ea292a0cebad1d146d989f4bd8edd07c199cb97b501858ef6bd01a6edd102b7d901b11b082500053f01bdaab2e0d9a6e702fcedb691dacd04ac8087cdfb01c9e6fff301b9a7ef309902a90b03010a250013019501c7010006019501c60402000033bc8a9d8682953abafcf8d7dd1bf7a6a5fb0f85ebf1049edf059121030800001ce0cae1ddfdd75d9ce391dfc901bc969cf901a584f308b73d00082a01129b8de5809aef1ee4a7f6d7a511bcdccfd113d8e5a913e09911fd5d0d081e00040c01040a010c08010419010a010108170101bd020005080101bc0402000003060800070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block61 : CB (⟨[⟨3,6,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 23 678 0x2b5020006019101b4040200000500080201030601be0199008208000e029a010c99f1f896b4b09311dd91deaa890993ccc1e50686eee502d5c70b0901081e000d049601a30100045b010c9ba5889085bcf315b58e91e0c1db08c38df9c2c304cfdefddb51b0dd08ed1b0108000024000601f0010d048c0195010006048c0194040203000818010d01df01fb010011029501f1040103000b2f01e10100060d01e00100050d01b90100060d01b80100052201b10100061501b001000603b30107048001a70100060d01a6040203000f01d1010199020188e7e5ae9aa702a0ada6b1f70194cccdf13ee3c312e90306031d002304d1010612010918019b0100084a01040a010c01ec010f2201f501000622010e0297010d028701db01000814010b01f301b504010300040a01030602000901e101ad01000502eb01a501000602a201a401000902d401a104010300040101220392011f9099c99eb3a10cfaf1eeb58311daa58ff51ef5c1c70df9d3018f1301081e000621011688c5a7b49be32795d5dfe4e303e8e2868304f4e701f70b0619000610010c01010539018d0100044d0117dffffffdcfc72ad0f58bda850cae96a9c703b4aa9108938d12e96301081e000a01010542018101000508010280040300045a01074b0107018a01eb040100000ef3dbe1d6e3cb09c2b195de910cbce493c501bff3f102a181490d200006019c0102c7e0fbadadef028dc59681b11abadeaf11e49d0591090600001a00073201e30100063201e201000432011087b2b8ebb3ab3ea4b883a0cb7e83e7cedf01a3fb96850df3d702df27031e00084c01d30100061701d20100091701af0100051701a90100063501a80100043501052b019f0401000001b0fef2ea90d30490d5c58504aee28b268301f70d0b01081d00061101019d0200000306019c04020b00210101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block62 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,true⟩,⟨73,1,true⟩],101,2⟩ : Box) :=
  MK (.nil) 25 587 0x3060303000702850101929cc8ecf8cbc101cda8ed8a81c3028aa4e7a5ff758de4b949e1ad018cef03931f22000d04ba010b038001af0100061501ae01000615010702eb019f01000602eb019e040203000e1a010901fd0183040103000a1d01095401f90100061701f80100061701091501e70100061501e60100061501072801bd0100061501bc010006280103060200051301b50100061301b40402000903fa0101ab0200060801aa04020006028d0183f2f9b989fb6ecf80b6af24b9aee726a0bf558151061600061f010a03900105029e010e0289011e03a90165db80a58aeacb01f899cbead9af029290ae8db9428cfbc55ee6a924893b0d0820000801b901055401a50100047c0132d8a7b6c498fb13eee5d8e3890deb8fbaaf08cbdeb30682c712e951031d000501cd011881a693d8cfc506bab4b298b10597bf858501e3a3ef0189cd271a000b2d0102970200053501029602000435010ce382de91d1eb408395e48906b8ccd95abf01b10d0616000d4301fd01000501b501f301000601b501f204020000188ef8d5e9aae937d995ada5950c94e992c109bddaeb06aebd0de7062100060e010f4001e104010300073601b90100043601069dedfeed9cf29d13dbe2c7edafdb04c7c6c49f9d01fbbfcad566b0f51ac95101082200060101093201b1010004320127b887cdd6fed550b3aab2e18710eab1e9e304fddb8f03fc9301db0d0903010a2000040801040101050d01a70401000001a5020000030601a4040200000199021de6b393f1a150a0fda2c104b4ffdb01bbf901b1270603022d00230101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block63 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,2,false⟩,⟨73,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 25 458 0x4020106130101cf02000601f101ce01000a02ba0107028f01b504010300053801a80100040801030601a7019e00820800100101114501d4019c0082050005019f01a4e09bacaeeceb04b69daafcd087159ea8f487cb0afef5b7d701d4c98551cb75090822000a0280010f1e01cb040103000801ad01067a010d3301b70100087601040f01090290019901000601e00198040203000e59010501ca018b04010300094901f70100064901f601000649014097958e9fc9a708d486cff0eb2bafdd9d0bf6fd0a873b0d0319000502d9010b4601c704010300061901091d01bf0100061d01be0100041d01040201082f010501a901b301000601a901b201000801a9010801c0010501a901a3020103000c01fb011801010d1b01c10100061b01c001000c1b01071501af0100061501ae01000d150191010006150190040203000a01900102850200050801028404020400093a01f10100061d01f00100061d01096801c3010004170101bb0200061d01ba0100091d01af0401030008410101ad020300050a01ac040203000734019f0100043401098f94c99bd4ca8f10e0b9b2ceff9d0cf7db9ed3c90388eba9a55b92e5089d0901082200040801060c010306019d04010600270101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block64 : CB (⟨[⟨3,6,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,2,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 28 367 0x306029801a5008208000501ad019d01000b01d001ff04010300050701d10100060d01d00100040d0102bf020006019c01be0402030007018501a10100083b0101e30200060801e2040200060701c90100060d01c8010005038001c5010006019801c401000665010779010702a901056d01a90402002b03b1010701a3018d040103000701b701f1010004190102c70200067e01c604020300090c01b50100061601056601990401030007028b01dd01000801880101c102000601db01c00100084b011e0101182d01056901f30100066901f20100086901102601132801d9040103000c3d010c35010d2f01b304010300040d0106190102a5020300051a01a4010006340103060200062e010a2c01028b0200052c01d50100060d01d40100053f01cb0100061f01ca040200051701060101050d01bd0401000001bb0700061301ba01000b2001ab0100060d01aa0100040d0101a9020000030601a804020b00080c0101a1020104002b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block65 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,2,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 30 391 0x3060200096801f90100066801f801000653010c6601074701b60100040e010902ae01c101a90300216101d90100060801d8010006150106520101f30200061901f20100061901050d01d501000501ec01d10100060801d00402000601a001bd01a7008205001c010106120109028b01b301000b028b0193010006080192040203000d1001df0100081001071e01cb0100061e011701fb01ab01000601ba01111d01e90100061d01e801001001ef010502c501dd01000602c501dc01000f02c501cd01000e01fe0101b90200090a01b50100090a01ad0202000701fe0101a7020104001220011a010107018401800100041001050801a1010008680104170111210183010006370182040203000e4d010b2701d301000a01a00102c1020300051401c0040203000614010a1e0102a302000a3201060c010d2e01e30100090a01d70100094701c90100041a010402010416010d2301c504010300040b01040f0101b5020300051001b404020300060101070a01b10100060a01030601a9040106002d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block66 : CB (⟨[⟨3,6,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,2,false⟩,⟨31,1,true⟩,⟨59,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 37 449 0x30603c901bf008203060be101be008209df1200052b0109de020008470107ef0200090a01e30100040a010501e001910100043301049f02000601e8019e040200060701c90100060d01c80100040d0102a902000601eb01a80402030007029d019f01000502ed01fd0100060801fc040200060701e90100060d01e80100040d0101dd02000602b401dc0402030006029b01080297013a0395010aa101bc008203060800050701a1010005080108a00200103a0106ef040104000613010000050300067d01059c02000c150104d9020005080104d80200076801800100044101057801f70100054901d30100064901d20100044901608f96a28be7c5e55eacc9eba4b3913fa1d5a1a5c9058df8e9b501ba9abb01bf855109230005019f01061f01091d01b90100041d01029d0203000510019c040203000c7c01029304010400072901f3010010720101ef0200061d01ee040203000d5f01e1010004170101d7020300050a01d604020300073201cf010004320114f6c3c0ecc0abd50ccaef93a6dbf77be0dec7c32fb89f8d07f0ff05ff0d0b082000040801091601c704010300040e01030602000c3e0101bf0401040032010106080103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block67 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,2,false⟩,⟨31,1,true⟩,⟨59,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 40 468 0x30601987d050004080101c3018d008206000c0201090e01c50100080285010564018301000504d201f501000a02f4010502de01c70211ee9be3a89280d53adad9b5fee0b517b8d5f5f2870aa6bab6a103b4aa9105ff0d0308030227002001010703b0019901c30300204b010502fe01c901c400820f0600060388010fda02000a0194010a01db0102ba01c1008206001e0101072801d901c20082030607000a01e5010ebb040104000801d9010ad9040300090183010fabf7cefe96e903c498bfb1af04e3e29295039cc19f01bbf909061b00090184018901000608018801000a02b2010d87a6d09193b38101b383f8aecdbf4c9bfcafef25bfcfbb08b0e121d549010820000801010b01c4010801f50101f9020004060101ed0203000501c8010801e3012201fb012001db01050701970100050d010c960200040d0109b3020005080109b20200067b01040d0106c7020004240105df0200050d0105de0200040d0104d3020005170104d20200092401f9010004240102db0200060d01da0100040d0102b7020300050a01b604020300070a01ad0401030006100102870200041001062101050d01f10401000001e5070005080101e404020000060006020103060200300101080a0103060200070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block68 : CB (⟨[⟨3,6,true⟩,⟨11,1,true⟩,⟨13,3,false⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,true⟩,⟨73,1,true⟩],149,2⟩ : Box) :=
  MK (.nil) 40 382 0x3060803000602cf01088002000a350106450107ab0401040018230105f9020300052201f8040203000622010e7e010a02a90105850200075001800100044c0104cf020006019201ce040203000b47019701000601a00196040200060701ff0100060d01fe010005028301d901000601cf01d8010009029001bd0100060c010501ac01b10100045b01080201030602003402c801048f0200050801048e02000f2301dd0100062301051501d10100062101d001000a2e01051101990100084f0103910200060d01900100050d0181010006250180040203000d019b01f90100055801d50100062701d4040200051f01041201097a01b904010300086a0102b30200060d01b20100050d01af0100060d01ae0100040d0102a90200061701a8040203000743019f01000543019d01000643019c010004430119ebaa87d28cacbd1caa96ba86f9e7189ea2a8a0af24c1a992bf188fe0eb0bad877509082400040801040101050d018f0401000002890200000306028804021000490101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block69 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,3,false⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,true⟩,⟨73,1,true⟩],137,2⟩ : Box) :=
  MK (.nil) 53 532 0x4360156a30462a986dc88c4c1e37dc8c3aae6caeb01bfd9cbdc8cf9058eb8a6dd01b9fec702f4dd07b50d0803010003062b91040332000649010603b70108f7020005320108f6020004320108808ddbbe82ed9b0fdaddeff196f74bca9ac1eb44bd8b0cb9210b01081d000801ae0107870203000503820186040203000601a90102f001fd0082060008019f0106b7bce8fa9ce2a107b3e6cdeb85b121d8f5ad930bacb88b0db7ad04812103082000076901e70100060801e601000702fd01c50100061101c401000902c1019101000602dd01900100040d0102ed020300053701ec0402000602f101d7e4b39481a8c90cc0def0b4aeff0d978fe3ec9b01d2a6f5d52193ed30a701b10d03010a24000b32010501d9010e0201066a01029b02010400144e0102b40295008206004201010659010601a70158f1020005170158f0042cb905000517012cb802000417012801000601c20128d40414b1020100030614aa04040e00083e010bd1040104000507010623010aa40402040006100106730107dd0401040005130180000006a5050005080106a40200042d0106120105010005120106020103060200050801cf04010300050701b10100060801b00100075a018102910300165a0104f30200061701f20100041701050d01af04010000049d0700050d01049c0200050d01d50100060d01d40100050d01c90100060801c804020000030603b3029000820d00290101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block70 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,false⟩,⟨73,1,false⟩],125,2⟩ : Box) :=
  MK (.cons z7Block68 (.cons z7Block69 (.nil))) 47 537 0x306029a01ce0600041c0106d0029b0082060006080109039c01a40197008205000641011ee5020008670107db0203000502be01054a0106a302000601c9010704f4010904a701c901000601a901c80100062601052e01a901000504b501fd0100060d01fc0100040d0102db020006049101da0100067b010503f601cd01000c03e00102a70290008206003c01010701860185028e03000a3c01050701d7010005080117d602000803bc0106e702030005720105038501050801d304010300056d018e028b008205002203d901010100040a010902980115a904129d0500056a011299040304000616010b0100070284010501cd01c701000901cd019501000501cd01c501000601cd01c404020300057901e9028f008205001801010608018d0100051a0101808c0440910600051901408604040400050701f302000300044c01f20409fd040005420109f9040404000502b0018000000fdd05000525010fdc040204000e0101075601830284008227a70700053f0127a60413d9020100030613d304040e00060a010edd0200080a010ca70200080a010781020008210106bf020004170105b1020005390105b004020400070a01d10401030006160104a10200061601084901071901fb04010300050701e70100061701e60100041701050d01c50401000002ad0700060801ac040200060701a3010005080102a2040200000600060201030602004c010106080103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block71 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box) :=
  MK (.cons z7Block61 (.cons z7Block62 (.cons z7Block63 (.cons z7Block64 (.cons z7Block65 (.cons z7Block66 (.cons z7Block67 (.cons z7Block70 (.nil))))))))) 31 380 0x3060200043a01039902a7008206000c03c20101f900820400081a010ac003820400041c010e3201073801d101e703000a1401073201ab02a6008205000e52010a029901065f01029101ac008206000802ab01089c01d304000414010c220107f801cf040004080106d501cd00820600100287010f01f901c10100061d01c001000a38010b01dc01af0100061b01ae01000834010b19019101000619019001000874010901a8018501000601a801840402030006650101f10200062301f001000623010f01e901c30100041d0101bb0200062701ba040203000d01cc01af01000a01f3010d01d201104d012001ee010604010e2b0102b7020300051201b60100085001091601a5010004160110400102890200064a01071301ff0100061301fe0100064801053501eb0100063501ea040203000c3f01093901bf04010300071d01b70401030008590101ad020300050a01ac04020300071201a904010300040a0103060200083201019d040104002801010a06010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block72 : CB (⟨[⟨3,6,true⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,true⟩,⟨73,1,true⟩],187,2⟩ : Box) :=
  MK (.nil) 60 530 0x41401749b044cfb050005038a014cf702000803b5014acb04010400050701850100050d011e840200040d010ead0200050d010eac0200040d0109e502000603ba01e4010008190108440108c50203000503ab01c401000821010703a5018f01000801940105d102000603c801d00100083f01051001f50100084c01070a01d70100090a01c501000903e201bd01000503aa019901000603aa0198040203000644011503db01063a01071901bb0100071901a30100061b01a201000903b2019f040103000509010603890300060397018801000603ae0120010150039401459d0200051701459c0422d9050005170122ce02000417012eeb0200053f012eea0417040006140117b5040404000614011ce3040eb705000514010eb104030400063801189f040c9102010700040d018f040300000cf107000517010cf00406bb02010700043b01b804040000098b0700052101098a020008480108010005018a01050d01ff0100043e0107b70200050d0107b60200050d01df0100060d01de0100040d0106c70200050d0106c60200040d0105e1020300050a01e004020300070a0109380105890200051701e90100061701e80100091701dd010004170104c3020300050a01c204020300070a01b10100090a01a90401030006170104870200051701e10100061701e00100041701050d01d70401000003d30700060801d204020000030603ca02f700820d004f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block73 : CB (⟨[⟨3,6,false⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,false⟩,⟨73,1,false⟩],187,2⟩ : Box) :=
  MK (.cons z7Block72 (.nil)) 57 451 0x306028701f3060004160106c403a50400041601073c01f202c5008203060bd8039b00820d000801cd012a0100057d0112cd020005080112cc040300060701c70202000503ed01c60100042501080201062c01050d01c10100042c01068f020006028f018e01000702b001e301000602a101e20100061f01041d01050801cf04010300050701990100050801049802000801bf01050801ef040103000601b10103dc039a04000846013a01ec0108c10399008206002001c60127850396008206000a01b60120cd02000457010feb02000508010fea040300060701e701000508010ce6040300060701ef010005080109ee0200081101079b0200050801079a0402040005720106068b0300052101068a04020400070a01dd0100040a01050d01c30401000005b70700060801b6040200055a0105810393008206002801011268010398fb0401e1a502010900045c01e1980403000019f302090004360119f20421deedee90fcffdf0294a59992e0e3c508afd68c9a9aa53bec97ada313d5c7d50c9caf1b030803010003060cf9040432000418010e88038e008206000c010106140101e401dc0082030614e5038c0c00060c01030610fd038400820800050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block74 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],303,1⟩ : Box) :=
  MK (.nil) 17 510 0x413010000038b0400050801038a040204000601b9010196fcd6979395ad02ebb79a929caf02cd868bdaab03aa95d4a72fbcf306fb270b03010a24000667010903b101ff010006018f01fe040200003c9790e69be6f9c503abe5b697df910591fff0c503d8a79761c3210b0108230005018b01c2cccab8dcefdd03d684f085f7f102a2e58585cb4ca787df019ecec701bf8502a91f09010a000027001201c4011501be01ef01000801f401030602000702a201f101000602a201f0040203000801850111018901e301000601bf010181a7c1fa89ad6dcb83ede307c9b2a904d8c501db0b09170008018c0101e296d586c2f8e501eaa6bdb3c8df02efa6abd39d02f4a9ad817acdc511af06000001aca4e4e4c6df01f2f197cdad02ffe8cb9d01a8a9af01869102dd3d00050c0108180106018001133601d9010004360148e6b4a8aeddd35cccf7bfd1f512c6f3acd907e2bc8506eddb11fd3b01081e000e0101054701cd04010300052e018010a4a680c4a19ad51888c1c4b4abc122d2fda999c71ea08c89f704fef0a702a1815101240005500104110100000200091301cb0100061301ca04020300040101052f01c1020000030602c00402000010d1deefd5adc516f6a993c3971094d3cd9912a39ac508b0e10a870d0b082a00041c0102aa8296fde9ab01dee0d8f7d537dccfd716f9bf049309061800110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block75 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],89,2⟩ : Box) :=
  MK (.cons z7Block71 (.cons z7Block73 (.cons z7Block74 (.nil)))) 30 738 0xc03ff010dbf0407beadebb0c9e91ef58bdcb3f70e9591f9b3068bb6bd01f4d501db0d0903010a23000505a80106df040304000803c7010bc10203000504d101c001000904d101e001000603dd010a5001051b01ff040103001003e701079f0200050801079e02000a21010e03c60105d30203000502e801d20100062b010d2901cb01000829010704a301ab0100062701aa01000801a6010903d001ab01000801aa010503fc018f01000603fc018e01000472010292ef9cc887b6d102f3a99190ecab02afdf99a98f63f2e88b2eb2d561c301b103082200053301ce9ae984c9b7cb02d8b882d187d105e39c92f38b06c0cea58905a594fb5581210d08000024001603c7010504e101f90100060d01f80100050d01ff0100062f01fe0100082f010d03c801df04010300061901091501db0100063101da01000801ab01070a01c50401030007039501b9040103000d01c901a30202000501a401a201000613010f03ac010f03bc01a5040103000e03c601059d0402d10206000501c701ce0403030004410153dd020005190153dc042a85050005740129ee04040400050701b9010005080139b802000802d6011cc102000508011cc002000a01e0010c320114e50401040006120113cf02000a018d010616010eb30200067b010e0185010bbd0405e3020600043a0105de0200063a01074d01f30421f48abdc688f502f4d8ead8d0f308abe2a48fc50e9cbf82990db49cfb08b0e107ab0108030100030602b904032f00040d01073d01ed0100063d01ec04020300092001c701000c67010e2d01051101990401030006190104910200050801049002000465010c3801133201f501000612010b2001ef01000951018001000e01b701074d01b30401030004130102af020005080102ae04020400040801091201ed04010300061801081601018f04010400061401122801042601038a0383040004260122b905e30400122601061801030602ff02af0082030621e603ce008210001e0801030602000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block76 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box) :=
  MK (.nil) 20 861 0x62801091401a504010300060192010412010728018501000814010b01b901f101000802d8010a370102da9ffbdbf3bea305d0f0d599d9b104d2f6afa4af05fe99c8e902a9d99f02d5c70de72103010a27000a06f301066e011902a101e30100066401e204020300054f0180030608c1bfcbaffcdfd70d89fddbaca49104a6abe8ab910fc2a3cd09d6d90a872709080000260021019f01db010006019f010701bd01cf0100060d01ce0100040d0101af02000601b001ae04020300064b01175d01a50100045d0101d6809ac7e8b6ad059c80f3dbf8ef13fde8f7eba50e869db9df1097dfb91bd09711fd212400050188010632012405c1010533019b040103000803ac01120589010f0191018f0100060191018e010005019101ed9eb0bac5a51ba5dd9198f3169b83888710cceca901f4e1750b010800001e000502dc01be94ebd4b6a18d02b9c7c09edae95d83d6e2f508b3aec501c897632103080000038aeaf4f98b90a70af5d4e1aa9ead06a3f999d4ed09958bd49903e0e6ff30e101b11303010a46000408011603f2010187020000030601860402000002dbe5afaf94f9d903f2c280e48add0ac388e6e2b107ce93b1810acf84930ab3d316c30d0800000287df9ad7bdf7f70de9f0d3b9a4d105cefad3e9eb01c493e3f501d38bd90484cb04f3570004490101f889e5fa8ff2e7059bc0c290ede904bcbed785f768caebc77bc69901b7a701b12708000032d0da8a958bb901e8daafdb8dd101ebf6d8ef9f01eea5cec501cf8e8b0aef1b0b0847000c57017ddbdfd8a4a99b068abfde8f83eb0590dbb588bb0b92e9a7b7078df693558101b10b09010a000002c692ceb5d7c50481d0febadb0381e296dd02d9a6d30495f701b10d010845000601aa012601e7016b0401000007f8c08eb1a1e526a9b2d5d0f508c58a92dd4cd9c135851f091e00043b0105bfbb8ec6c8f50bcae3aee0cd16b38aa9ef20f4c78b4cd7911cab271c0004790104d5c89ea0b5d710abd8b1b3099fdef51b9ae505ff2703010800006faee8879dcd5882b28f8b0292edc8f54ff5a303ad39063200064d010a0e01040a010835010633011bb98cd6c499bddf1fa4cbbed1f7a912d19af89bbf04a5b09ed701988ccf71ed65030823000b2201093c011834010306610401000003d2b0aec79708ff96a1e106b68be50285a95d0b061c00170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block77 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box) :=
  MK (.cons z7Block76 (.nil)) 31 865 0x40101080483010801fb01060c011dd1040104000816011aa102000816010c01c50113c902000a01c5010c75010f01000604e5010f01000504e5010605b901097101f70401030005018a01d4bacca3938f02a2e2a7b49f04f2b6f4e1110004240102968309b9270b08080007038a01a6f893fe9e8502bd83a9959101c6bbb9ed01ee8ec903b5b702970d1b001603e6010ecf020300050c01ce040203000821010ea70200060196010dbd02000564010dbc040204000a0101055201bb01000802a401044e0101959a85eceaddfb019ba68290c38501a8b0d3f0c76285bdc5019eedab4ee901b11309010a2500063c011202e7010b8d02000508010b8c040204000601b20108710109e1020300050a01e00402030006640109b7040104000c02ab0107f702030005018a01f601000601ab010501d6018f0100060198018e0401bf8799dc8ee50ad5b5d8bfb726958d9ecb35bcc8af37ecf1019f8f02a91b082200053c01028704040400040a010b048501d7043de4c59a8c99059b8fdb95872fcdb98781018dc3dee301d2e6e969c502df0b09010a03010003066b040300002e00062001080e01079902000802e701051301b501000802e701000004a90400063e01a8040203000801d6010bdeed8b82c7a1ef20d3a1f2ecce9b31d989cecfcb5dc0feb512cefb0cb9750320000b01ff010481020005080104800200084a015785d6dee5bfaf75f6d3ece2d701a895d6a0953bf7cb9b16e6991da72103081f000669011501c301df020200055601de01000a02e50102e9020300053b01e80402000049dc9afed7bfb4e57297b8b0bd969501b1f4c78bece101e49cae99ab22f3aeaf32ada53fd70d03010a2e000d7001a30100047001060201087c017bda9ec9e18ef90180c9a7e6f8ab0195de9594a146bdef956cf9ed24b5270b1f000501810116eefee0e1d1e924df8ea2cca10bcfcbc7a502ffa8c70395c50aeb3b09081e001601010569018d0100060e01075301e30401030005390180030603000633011acf98b9a9d6c4c151ceaed4f6d5d906ccec9ab78f04e0cabfeb04b6b9ab04d19d06e52103010a27000e3d010d5a01e104010300042301028cc2a1dbb0dd24bebbb7c307b9baf121d3390114000b0e010e23010a190101d5020300051401d404020300040c01040101061401030601b9046102010003065c04030e00050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block78 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 20 466 0x30606e00280008208000b028f01d401ea03000501cb018501df0300041c01107301054701e901c00300054701ac01af0300061c010a770106dd01ba040004080105cb01b904000b75019d7f02000650010c720102ab01b3040004320102a601b204000e720110080109018a01f7019a0300051801cd0191008205000c03f7016b690200052801f90190008205000903a701f4010004120108020105038401a2018f03000502e501a0018e008205000401011226010c3e010c20010f5b01ab0100056501072d011801ed01019902000651019801000451010406030604000e12010a01e5010d7a0193040103000723018f01000802ab01093a018901000617018804020300074d01850100054d018101000623018001000a300110580101930200060d01920100040d01018f0200061d018e0100041d010b46018704010000018502080005390184040203000a46017f0202000415017e040203000801010a10010a019801073001b00182030004070101937a008205000808010a7701019b7b03000411010a380101957903000a1c01085101081b01786e008204000a500171020103000a2c010611010818016d040103000f1701060601060f010611016b020100000500060401030602000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block79 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 20 803 0x86c01098d0200051901098c0404cb02010700044501c6040403000507010601e9010a9e040300060701f5010005080107f402000644010a540106cd040104000a3a0104990200051d01049804028d020107000413018c04040300081301028f0200063f018e01000865011403d801051d018b04010300124b0102850200050801028402000b1301f90100061301f80402030009058a01d50100063101d40100080284010803d9010f02f701b1040103000702a4019f01000601bc019e0402000062c29ca6a0f7d301a08de7f2fbcf778bd9acad028895f547f702eb20000504a60148d4e893c581b30790d783868308cca5c6df79c8e56ddb2118000902fb012ac7fe82fcd991d130c295e5e0aea769cacd83caeb43dcf999ff22fce2d901afb302eb0d0825000601f601aeecb0a39add02c9efe88af4bb03c2c1d0d1a71be6bae106cb8705895d01081f001c02a901091701970100061701960402030008018e01050386018902020005160188040203000701dd018003060300097d01ad01000601f10113d9878f9a86b89301ac81f097a78cf303d59299c6c5b14bbafbb3b905c6ead94fa902a91b250007730101b6a7f6b48ed5edbd0cffd8d38d85e6ef2dc6e1c5a19c8d17f6d0e2f5fb0c8792facb08dbf9bb059283068d270d0a2f000614011574019d010004740101a7f4e682e4c2e101bcf5ffb5fad14f9596bddf4ac9c72dd103bf1b031d000701c00158a080c9d3e8a901dde6a4a3a2cf02b8f8d2ee8701dfbfefe70187ffdb4ba11f00050401052a010501c5011c2e0101930200042d01040201030602001e0101044601770401000002939ca1e9a7e11982c8f2a6c30a97af88c90ea680cd07cfa7751b200004410105ddffacea94ef14ba80ec8fe709b689cb9504cda9b502ab9304930d0b081e000835010188cba48a93937aa1afc1bd64a194ad0be38b1cab61090108000004c292fadac1349ce7f91fb195079b27012c000945012d97eb9ea1cbd101ef9afadaaaf701d387fae28f0192c493f307ddd114bb470b09010a00000791fbe69b919b0289defcd7cd1f97b69111c4e90ac513063d00041e01120101060f016b02000003066a04020900050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block80 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 19 483 0x6120106028e010c1c011da7040ed50500051c010ed3040304000e058101089d04049d0201000306048e04030e0008019c0102e7020300051401e601000801bd010b1001c101000410010a14010287040104000801b201092d01d301000601ef010f01ba011701c201b7040100000c8fe3efb9d4dd0882c49a88ab069ae9f7c901f1e99d02aaa502a9210122000b01ea010d5d01af0100061701ae01000617010946019d01000619019c01000946018003060300052d01cf0100062d01ce0100062d01142b010b018f01b90100063901b80402000531010a6a01132b01b304010300040d01075601ab0100065601aa040203000e01010540018d040100005281bc81828ce536d5b19a91cf0a92d4c98f5b92e5198b630d031f000501e3010677010e610101870200057a010186020004790117b8e28c9ae1c52ded898caea133b9a59cd1078df69303d7c511af06000022fc96cedaf380ad3ba7e9a8b3d38d55a6c9e6d8d517e3f294fd0ef6a3d723ffe50f9b018f13010a46000a78010a720114700177020200044e01760402000001f88f95f1b6d4c1098e89c6cc97c916909ffce2af01afd9ba893de9eb40f3610908000001a6d0c0e4f9fdeb07a29ed0e295d701a2f09994cd2593eae50ffbab01b12101084a000c0a0103060200210101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block81 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 19 523 0x3060200062b01056901f70100066901f604020300083801092401d701000712018003060300071201d101000612010b02a701c504010300040a01065a010858011502e901a10100065201a00100055201faeec887d7e9b502dc898581f1d706d3bbdbd7ab03ebc7f7a901a9e5d502f0af03ad0d23000567010a02df01130297019701000602970196040200000189f296d3f48ba920fb94ddf3ff129aa1dcf30b88f5c52aef270d0308000072ee8dc0d9a19505ce90bea6d102c1d19afd37e1f514ab47133d000a46015198a2a3b1f5b306ffdc85d4bfb162e7d08b8b01b9ecf1c764d8ff24fb750d08000035e1fcb7c0b78b2386dbfee7a52fc9ccbe9d02f3fde908e11f0301083e001a02b901057301890401000006d380a5a791f7288fc9edeaf74bcff4b69747aadb0ca9011d00077f010191d784e1debda105f9a7b2938e9110d1989784c10cf58bf2850d989dbf04d6c108b71f03010a27000a5201165a0101830203000429010182040200003db7eec684cfe30193edb5d7d38357cc9aa5ad1c97b8ff02dbe5058939010825000a0c0106200103060200086d0116710169010004710103feeca0ebdd9e950da88fd8d0def539eea7a981fb2491a9dee71e8097c1119ad527b17513030a270006230127b198e6c2d0c544a9a6bcdcdb08a6fccfd509c5e5932e8504930d01081d00040401041a01120101060b0103065f04010500050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block82 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,false⟩,⟨71,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 25 370 0x508019901000802ca0104110101e102000602ab01e0040203000f048401c701000901fc01c301000701bd01b30100040801030601b201a300820800210295018801a100820000070007400180010004130102ef0200062501ee01000825010c01c2010902b401d70100063301d6040203001001cd010d2701b1040103000901ee01a301000601db01a2040203001101a0018904010300052d0185d2effb94ecc9029bdea8cdee9f2fa2a3cbbf119eafa10dd999751b0108000020000d01f601d301000901d801c904010300082b0101bd02000601f801bc040203000801bb011001cf011c0101171a01e101000a57010a5301050d01cb0100043d0102a90200061301a8040200050b010513019b01000613019a01000a700102830200055d01028204020400071601cf01000a20010b1e01c504010300071401b901000a1401091201b504010300040a01064101050d01a70401000001a5020800042c0101a4040204002201010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block83 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],101,2⟩ : Box) :=
  MK (.cons z7Block82 (.nil)) 31 407 0x30602ca01c20600040801029201b1008206000a04c101088201d8040004080106e401d6008206000d03d0019e01800300040c010501d401a3018200820500073a01f401ca0300041401082801052601e301c60300080c010bdd01c40400045a0110048d010c02010759018504010300077e01e301ab03000c01f2011701e801a801ab00820500051101d70100064501d60100063d01053901af01000b0c01f501000b0c01df01000601b301057b01bb0401000001f30700061101f20100091101d10100061101d00100041101056301b30100060d01b201000501e101ab01000601d401aa040203000801012c02900102df020300052c01de04020000050006020104380101ce019d008206001001dd01071201bf0100112c01ad01000e2c010b12018f040103000e180102830200085d0106018b01095701ef0100042a01072801c30100060d01c20100040d0101bb0200061b01ba0100091b01af0100082d0101ad020300050a01ac040203000712019f04010300040a0103060200082a01019d040104001c01010e0a010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block84 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],97,2⟩ : Box) :=
  MK (.cons z7Block83 (.nil)) 25 457 0xc03960107810403c10500064501c00100064501067c010478010a62011a01000602b4011a84040d8305000518010d82040404000a660106b70403a3020107000408019b040303000614010b04bf01eb040103000a02c30104c5020300051201c4010008250109049801890100082101000003d30400062f01d2040203000b028301ab01000854010402010d02dd01af0100062301ae040203000e4c010b02ba019d0202000501bf019c01000a4801051501fd0401030005150180010004110102fb0200062301fa01000623010c03a401091701ef0100061701ee01000a1701051301d70100061301d601000a130102850200061d0184040203000a790101990203000501f8019804020300041201020221c728df0082080010180109a80687008206000410010e7c010a74010598038504000c4601138a03ac040004080110e003a40400042e011401da0113018a018e02ab03000e2e0109f003a1008206000e01980108120102c601ea008206000c4801089102b804000630010a340101ee01be0400041c0105d402a7008206000e1601019f019b040010340106020103060ac7029a008208001222010481028c008206000406010c1801080c0106040103060200090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block85 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],83,2⟩ : Box) :=
  MK (.cons z7Block78 (.cons z7Block79 (.cons z7Block80 (.cons z7Block81 (.cons z7Block84 (.nil)))))) 24 636 0xa0192010c02b90126f10200051f0126f00413c70206000501e401b8040403000a3c010c01000602ea010c01000702ea01083a010b850203000501e6018401000a02c001051501d3040103000a02860108b9020005080108b802000a0286010501ce01db01001202c30106bb020006019d010902b301d70401ef02010600041201eb0100066f010b03ea01cd046703000554016601000455010839012701000604a70127b20406fcf5fef1b1a744d7ec9cb58341bea1ef9b02c2e8ab02aaa505ff131f000704a70113d90404000006000a02f8011a95040d9d050005028c010d8a0403040008029f010801a6010b9704010400063001042c0108018a0107e5020005080107e40200061301051501bf0100061501be01000c3d0105c70200061501c601000c3d0105970200050801059602000a5f0104cb0200061501ca010008150104210104c3020300051001c2010007370180010006140104a702000614010d3801f104010300097c01d70100067c01d601000652010701ee01b10100067e01b001000a019901062201040a010a018b013591041acf02010003061ac804030000100006150103f70200060801f60100082a01073d01b10100061b01b001000a2a0102cf020300054c01ce010004170104020103060200057001ff0100061b01fe0100067001071f01d90100041f0101e10200065501e0040203000a0101054301d70401030004260102ae83d985a8c6bd03d19eceffa6b701e2f4c1adf728b3d6f70ccf932e850493210822000606010d1701cb0100061701ca040200050f0108380101b3020000030601b20401f29fa1bed2b908a5ac9aa7f90ad19cbcdd03a480ef02dbe5058927030803010003065904043000110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block86 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box) :=
  MK (.nil) 19 624 0x30602000a4301051f01a1040103000a56010b05c50185010005080102840200063701094d01f701000712018003060300073b01ef0100063b01074501e10100064501e001000645010801a3011701fe01b104010300067f010f019101ad0100061301ac040200050b01057e01a50100067e01a40100047e016999dc93ded1af03f2ddbeae95fd02ceaab0b9e501f081e7831b9ae514af1e000722014ccdfeeed5d9d56ba8a385a9ad2d8c9c82f936e5d6b907aadf0bdd0d0903010a20000a0382010a03fe01180382010197020300054e01960402000001d099889ca0dc830194e0f3fac1d33ed1d5e59b46c6def50b8c9301ab0d23000603ad010803a90108029f011402af01018d0401000001cee8ddc0bcf4dd058482f78a95c303defceafbdf1096f0db06aeeb75210b0800006e87ecf5acb39b04af97d4e6c79909bd92e5c4bb05c48f9e8f09a3f98508f0cb0bdd13084c000a01bb017102020004460170040200000790dce9f2dffb26b6a9f283bd6de0dbd35ca6a52ec727030108000004cfffcae9e7bb228094bbddc31899e8fd810eb396db06f4c51cab018f0d03010a420008630106ecc5ae95d30b98f3e38f22bfa924d501ab0b06000002908d80f286c9d10193b58a81b4d301cdc7c498a901b8a88d99028bafd502a6c5079f130800002f94c09689abe13498c4d9af8f74dfbd86d307c3a59f01c89f08bb210d5a0005018401060a010a1a0116010104280165040100002be4fd96e7c102dcaabef1bb0192ecd88f01c5a0e302ebc30589270d03010a24000432010c340102d2caeefec2a5f108d7baced393e540ee83ad9947d2abcf52dc99019d97018f0108220006040103060200130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block87 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],87,1⟩ : Box) :=
  MK (.nil) 18 655 0x30602000b2e019d01000608019c040203000c3b0102cd020300051201cc01000a3b01071201bd01000612010a02990102a3020008029901072501d90100062501d80402030005120180030603000701f001d101000601f001057401c70100067401c6010004740112929ab388d3b38131bbc893ba87df3c85a3ecfae35fc1f6e48f23b5a9bb05bd8b05e523000a0196013facec8ff7a2cf01b4839190c2cf01f0feafa0950285fddde13f93bb4ba101db1f032200186c0101bb020300056901ba0402000051cf96a6b5aeb101a8e7a792969502cecdb184bf039cfaa0e73ba0cb27b1270b03260008260129abbec9c3d69d3096bcbca7bb1a95c398a728d7adf30ba6cb1cab750b09010a20000c2a010f2201b1040103000c0181010616010d1401ad040103000a730106530101a50401000002a9ebf1f5a0bda30591fb92dee19b4af5de969f36c1cabd05e7a301f721240004230101d9c0b7e6c4dca5019ba9eb81d7f5589d82b8cf6bae95f11cf39b38c701b11f00087a010606010408010406011e02a1017f01000554017e01000454010784c381a1acbb06e7f5d7bcc70fa5ffa4ff12f6a0d70dd6a511fd3b1c00041f0104a2deb292e6eb09a2929aad9107d9969d8b039295d7019ae10b0301081d000c01c10171020200044701700402000045dbabffdff301b393aeba8b7dcf8c930288e3fb01cec109b9490b0800000bd8eec096e1c97392aca991ad04bc90b5b19f78c7ed9163c5dd0fb301d50308430006660101b28ce9c1ccd70492bf9b84b501ef8a92ff0cbff507ff1b18000b5101108b9dec9ffd16929ba8a12df191ef4980cb03ad1f090108000003e8eeadf6dfe5a506caa091bd8fa1299fe19dd11bdabe931295dd1cab018f0b09010a3d00080601030602001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block88 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],73,2⟩ : Box) :=
  MK (.cons z7Block85 (.cons z7Block86 (.cons z7Block87 (.nil)))) 26 677 0x601010c6d010fe70407f50500051f0107f30200063b0107028201b5010006028201b404019d04000602eb019a01000804b90108019c0115cf040af705000532010ae7040304000a0192010a10010bb3040104000d03ce01db0402ef04000603ce01ed040303000602f90109dded90e3c2cbef0ecdd2cde5e9f70997c9ddb189028998e0e1538dcd43c90d0b0822000d02d901db0100061301da01000b1301b301000601bf01b20100065801075a01cf01000802910104460102f9dd839794dbe70bb3bec2b4c7953bfda7c6c5c7198ea4f18f05ca9ee708d6b312e95d0825000c0101052301cb0100062301ca01000423010602d801051301c101000b039101af010006039101ae01000602b3010903ab01fb01000601ff01fa01000701ff017d040403000a0f015704010300080101060801dd01000601f701a4dc0401d2af06000602a201d2ae0200042401041a0104d9d904010500041d014a8f0200051d014a8e04258f0500051d01258702000a720119fb020005550119fa040cff02010700044b01fd040403000612010801fb01189302000a01fb0106740110029a011385040104000c02ad010cf302000539010cf20406bb0500051a0106b904040400061a01074e01910402cb02010600047d01c801000671010701ac01eb01000601ac01ea047f03000553017504040300041d010601a40105d1020300051201d00100062501046a01062301059302000a390104c9020005080104c802000a3901056201a10401d302010600042d01d004030300040401051301bf01000a620102ad020005080102ac0200063101074101f901000741018001000e2301053101f70100063101f60100043101040201082d010d2701f10401030008130101e7020300051401e604020300040c010a1801030601c7046502010003066304030e000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block89 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 17 451 0x30601bb018a0600050801a5010006200101d10189008206000a5501093b01b5018203001a01810108210101ad0200063701ac01000601f101071201a701000678010b35019d04010300072b01990100045c0101930200066e01920402030012019001094901ab7f020006018801062e011401b4010a0181010518018901000601ed010454010d1701850100064c0184040203000d28018101000809017b0100094401104d010514018673008204000815010183020005080101820200104b017f010004090107260106130177040103001002af01062001040b01790401030009018e010602810103060200084201710402000531011001f0017901000530017804020300091c010415010601b9010101000e01800175010004440173010005300172040203000439010df8acbf80a704dda8ede569e6b31cab3b0d06030215000e018e0177010005730176040203000b3c016f0201e78d908fc68ee70295b3bb86a3cd01fd8de7c1e70280dff2e3378ce7699b03ad210b010a030229000e47017304010000198382e6a9cbd52ec49adc97b935c9c2d1bf04a183ff079cf5750b0108220006130171010005070170040203000c1201080a0103060200070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block90 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 23 548 0x1cb020006018c01ca040200000406070008280101910188008203060190018700820e001447010a019b01088be7dcefa8deeb74b4e0d5ece97da38387bf129fb98f0dae890cb97509081f000e35011104b501bf01000b2b01b90100062b01b801000701f6011001cb01ad0100042301117a010d01a8019f040103000601bb01030602000b1e010a01940187020200050188010b02dd018b01000631018a010008028f011803f50109019701a90100065101a8010004510118a8cb80c5bbdbab55c9e88a86ecc36adaf4aab4e17d9ed7c2c16df4e7d70192fae305893b08000004062a000f02bf01a304010300090180019b01000615019a01000646010701f7019701000631019604020300073b018f01001202da01061701073a01a70100062101a601000621010d029f01a101000501d2019901000619019801000801a501095b01950100060d01940100040d01018f0200064e018e040203001001ec0102c386af90e1d1eb0cdea6c7e2e8cf17ecefcbeee704bce2e7ed01ecc6c36ecd270d0b010a25000a5201053101a10100063101a001000431010bbba2b5e6dac502eb8fb2cce5018085b6ef019ddeb935f7630901081c00081b01019d0200062d019c040203001253010b4d01930100044d01019102030005400190040200003ccdb69bd3ebeb2f95ebc0f389478bcdb08101b0859fa10189d2b51da7430908250004040104080103060200060a010a1a010189040104001001010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block91 : CB (⟨[⟨3,3,true⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨19,2,false⟩,⟨31,1,true⟩,⟨59,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 23 467 0x306796f040004220102ba0200044001053601ad0100080384010603d90101be0198040004260101bb019804000a01b5011102ce01b3019900820306030609000a03f70102a1020300050c01a001000602e8010502a7019101000b0c01f90100060c01050801ef0100071901df0100066201de0100096201b90100076201a7010005038d01a50207d69095d28cf8ab13fcd6f5b2c29501c5b4fd97e7018986f6af7ad6e176b703ad0b03010a0301a302032c00051901980197008205000801010501d301b70100061901b6040203000701e301af04010300050701a301000601ba01a2040203000801011802b20112b1888682c6a29d33aa9aa58bb0c11dc3a5d799e50ccb8dd2f501d38db549b16301082300040401083e0102fed5baf1d2a1a304d1a9d192adfb03e8fca8ebd9018082dcf714f18305e10b0108000024000f2001950100062001060401040e010e2f0102870200042f01093b01f1020200051a01f0040203000412010c7a01070a01e70401030006600101d7040100000600040201073601ad01000436016498ce95c18a978102bc8ff5f2e1d18d21f4a6e8df9308e7f4cdbb038cf6ab02f7d702a91f03010a2800081e0101a3020004060101a1020104000e100103060200170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block92 : CB (⟨[⟨3,3,true⟩,⟨11,3,false⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 40 707 0x306079001ca060004080106a301c9008206000804ff01178b0200052501178a040bc902010003060bc504040e000404010504bc01e304010300050701e701000604ef01e601000a01e10107b10200063f010504ec01d50100053301b701000601bc01b6040200060701df0100060d01de010005058a01d301000601f501d201000901f501a301000635010501a00189010009028001f901000505de01f10100060801f0010007028c01db01c400820500051101e501000901e101cd0100060d01cc010005058d01cb01000601dc01ca040203003201e6010703cf01ab010006028201aa010006019901057c018304010300073201d701000432010aad88b786e4a1e703e8f7bd93ec9b03b5d2e3bfb50184dcb0df02b8f306c5270108000024000903b201cb01000517019f01000617019e01000903b20197010005039b018501000602f1018401000903de01f5010009039b01ed04010300067a0101da01c5008206000c03a40106038b01d801c4008205003601010702b801b1018600820500040d0110b3040100000bdd08000508010bdc02000d52019d01c30082039307000608019201000a370102bc01c2008206001e02e0010ebf02000508010ebe0200042d010802010e02d7010a15010aa702000508010aa602000c1501089f0200050801089e02000d1501fd0100061501fc01000c150105a5020005080105a40200073201800306030006300104ab0401040008200102f30200060d01f20100040d0102d50200061d01d40100084201071701b1010004170102a9020300050a01a8010008430102830200094301fd04010300071101ef0100061101ee04020300067f0101e30200060d01e20100040d0101db020300050a01da04020300070a01d10401030006550101c90401000001c7023bc6b7f5a190c774abadecd1a15da5c3a70198e7bb0ded270301080301c502032900120101181a0103060200170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block93 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],153,1⟩ : Box) :=
  MK (.nil) 17 492 0x281d90206000602e501d8040180ed05000540010180ec0300043f010a5c010854010658011adb040104000c028f0116850200051f011684040b8f0500051f010b82040404000a02890107c5020005720107c40403e702010700041801e2040403000626010422010301000a01b901c70100060e010701d401db01000701fd018019ccc9f4eca6d0c148cf92e0e190a53ac4bc8c849f0dd2b1e19102a8c9a10181cb04931f09010a28000b018201d70100063c01d60100063c01059a99a587adbd8514bec5a5afc38930a1908afbb31fcaabc8d502efbfd903e4f9039313082500094601c70100064601c6040200065b01909dd5defee6e105e49cfecea3019a9dc1f302d99ce70ba0a514bb1b00050a01163e0102b9020300051001b80100041d010a01d7010281020004290101dd0200064f01dc04020300062a011301c201cf0100060e010701b401b50401030006018e010401001301940101b502030005018f01b40402000052d7ebaac280c520cdf0d6deb304b496e6c105f6faa1019285049327090800001bd08683bcffb937b9a8fea7d910e8acdbcb0583e2a141f53d000433010388c983cfcad7ed01f0b6c391c0dd0291dea9cb9702bbe39cfb02a5f78f0cb943030823000c1e010306020008140110010104080101ab0401000003060800070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block94 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],97,2⟩ : Box) :=
  MK (.cons z7Block89 (.cons z7Block90 (.cons z7Block91 (.cons z7Block92 (.cons z7Block93 (.nil)))))) 22 590 0x51e01990100061e0106630111018e01dd01000705f101800100074701cb0100064701ca010004470101cec0aeb2d18ae5d112e2f8cab5f5ac930efe9cede7c1a904e3e28b969108afa699eb0285a68b24d501a903010a2e00082101055901bf0100065901be040203000e3001180284010702bf01b501000803fb010c63010d2c01b10100061501b00100062c01071701a90100061701a801000417010b31018d01000631018c01000631010602a6010c03b20110750101850203000501b9018401000603c20118eccd8a83a7f38521c0f8fee9a7c91ec2adbe90a328a2e3ce830de7fc9f23afad2dd101d125000526010b8abdacce94e0bd04bdc8d885fa9d60b9ecf38544a0afeb4980cb018df102a92703010a24000e47011a23017501000502be0174040203000a01011a02ea0106a5029f04000a0e0101bd02000601fa01073801e101fc03000501e401a801ec00820202018701860b00043c010c8601ff04000424010c02ae010c01a401047c0105ea01da040004180109019001e901c50082030602be01b900820d0004140119f9040cff020600043a010cfc04030400065e0110cb0452d8f2b6c8d5c8bb0292b29ce1e7bcb30293a5f68d9ae301c8acabc1bd1afac8a117c0f719c32108030100030608a50403340008260109ed0200087401207e010527018501a3030004080101e6019904000508019601a203000440010381020300052f0180040200060701e7020200050c01e604020300090c01bd0401030008300102ad04010400042401030601dc01a1008203060a00160101060401030602000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block95 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩,⟨89,1,false⟩],131,1⟩ : Box) :=
  MK (.nil) 17 488 0x306020006019001057901f90100067901f801000901af018499aaa5b585aaaf0fd8a6f6aaaeb8cf01e3a4d7d79da3339af2b5f92aa2b2c73e9e9901acbd75130329000901c7010703a601a7e7a7aade9be111f3dce1b6b96780ba9116c59712e30d0301081a001501b601d90100062101d801000721018001000432010d3801d30100061501d20100061501072301c70100062301c604020300084d01115d01a10100065d01a00100045d01029bececd8a3c68b06d58bb581aff105b5bbbbea870180f6d1e945ff9f26f7270d2100090295010402010406010801920117018e0197010006018e01960402000060beeaadcc978505e698c4cec4eb05a9bfcafdb369cbaac10189bf8767f302df2709010a00004ef8b488c1fea30197c7b5c0e89d01b6c8eac4f72ee7838f01bce7751b0108000021cbb8c6a3aec96e9efec2c68f019cefa5b9a301ce92f7874fbe8775c10d03086c0006470114019901018b020300042a01018a0402000007f8e5afdcf39906f18b99b0f70cd083b1e90ed081f318c4f711fd270b032400082e0101fcbba480d9ae8d13c3a490dd878545d2af80b7df3882f0c6952ffbfdab50c6a963c5039b0b010a28000406010426010306000005afebc1cdc5ab11f6c78294cb11e69abc9b09c7fcc10bc8892ecb4309082200130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block96 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.cons z7Block95 (.nil)) 20 486 0x801cb010a019c0140c304189dba84a383a701e3e595a4c7eb40d6e784a71285e6ff04d19d04f3090108030100030620a104032b00061f01076501fd04010300050701f30100060801f2010008690101a0ee81ccf7faa1a102fa8898a786b8db6d89b184e9ab0aca89b4c706cccaf103cf210308000027000b02b301cf0100062f01ce01000a690109029a01b501000601a601053101d10100063101d004020300060a010801ed0118028101028102000508010280020008110101db0200061701da040203000c370101d90200065b01d80100045b0112e6efca82fe950bc9f8ffaf9d1df8e6a9f70aedf7d9068bb903931f011d000b0297010d1401cb040103000c7a01050d01b30401000001830208000501bf01820402000061fee9a5bfbadb3b8ce596bce915f193c9df1700041d010ca4b3090600000ef9a7f6c4a0e90caaf8e797bb05dfc5e8b506d8c7870789a908e10b01082500060e010a160106020103060200081c011c019301690401000061e1dc808c8b0b87b1b7dd019db7dd17fd7513030108000050c1db929fdef710e3a0e7e88731bfcac4a9199085cd0181cb630d0b390005290104250101978d9285c683930290e0f6fdbcb102aab3abdecd2f94f0f930dbdb12e33909082100042c01220101080d0103065f04010500070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block97 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 19 688 0x3060200067b01056401b70100064f01b60100044f0102ddd8a38adfd196bf03e6cb86f9a7dbb502c3b999fbc59b1e86b789eb0ab1f1cd0bd48704db010800002a000c05ae010508019b0401030005070191010006150190040203000a2d010287020005080102860200042d010704018001000b7a01fd040103000b03eb01ed0100062901ec040203000801d2011702c101b901000602c101b804020300080a010a04a0011701b501b3040103000408010901a501ab0401000061dfe386b1c58901abaa86acf3b561a59fd2ad78abe7ad27e9dd04810600004792ec84b28db303ae978388fd9703b3add6d5cd05c9f0d8d902c9ae9760ab530108000022ab88fabcc2ed01959dbbc4d38332dad6bbc718d187e719858135f704810b03010a6a000a30011008011c02f3010560019b0100047101048cc89fd1da8301e7a287988f0be8e6ad21cd8b531500081c0158ee96cca7852ff0f4b5bb0bc5b3b901b9e1018f0115000504011602ff0107018101930202000412010192040204000e028301730401000008ee83def89eb707c3fbb5a19d03e7f5c1d70180f0f36db3211e000502a901079fe295ced48109cb8aaec28f27f1c1b4ab27ddf0ff68f4bf02979b670b0800000184efa68e96b101d5e89dd89f0fc9a5ad119c8526a1750d01083b000a750101e9b5d9b5caf8c305ad8df1fab3f503fec49ba19901c0b4b3a924ed993d9f01d113220005019d0104e2fadfd9b2c906a782f9c5a704f9899ee902f7b68f7c9f630d0308000026ebecfcffe0b90bdc99d1a68f15cdc3a8a901988ccf3d9f1b0600003a000a0e01040801082401046d011c0101044b016704010000069db396dcd1b726e9c887b1c1019ba5cf81f3018993e4eb30c4d76db3430b03010a000003b3fefceb87a9099fd3b1eaab0c88c7e6ef088db8ef02a18101ab0301080000030603064d00110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block98 : CB (⟨[⟨3,6,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,true⟩,⟨67,1,true⟩],103,2⟩ : Box) :=
  MK (.nil) 24 602 0x20f6aaf9bdf08f4c84eadfd5830198c59bd8fd128792bb03d9fb02df0d1d000602aa010f9d84feafc0ad06d2adaeb2831380e792bd028983bb02dab715dd670b1d0006570187a2baad95db07acde9cebff078bc6ebcf01eeba9504e99905ff1a00053d01113901f3010004390114ddb3cec6cff904ad8eefb5c5018aa3bc9f01b2e4950188f3431303081d000510010d7501057801c7040100001bf68e89dfb1c35e9986bf928957f5ddfc9f06cdb6f908de971fcb0d03220005770114abe4b5a8bec30cd3cda591db08e18c86b513ef8f9128a6875581018f0b03010a21000501f601fa8d8d98d69f05b4eefc998302d299e69963d103ad3916000701d401073001b70100063001b6010004300117d1ccb7b7f5f51792d19ebcdf0dd899ad85018ce5ad0188f30b091b00082e01029b0200052e01029a0200042e010991f9f8efd1b103bee2b9d8c90993e5d4a97ba2e1218d511301081b00073301df0100063301de01000433010ddb9cabcfee8d13baa5d29d8506978be5cd03a68eab03b7870da7270b03010a20000701ca01d3010006019301d2040200000ceab5dba599e954b7ea94b0d5798bcde0cd0199f3b4cb01fe87cd079cf502df1b0827000604010301000e4a01c50100044a010cf8b2b98ab0dd1bb9fe9ba9df28f9faebdd39b3fc9f31c6fb11af0d0b0800000492df89c9f0b902b7efc5839304b2809d03e5af06fb1b063800080101050d01c10401000001b10700060d01b00100050d01af0100062a01ae0100042a0101dddac5c4b2f176cf9bf7854eb19bb53ad69f1aa30906170006110101a7020000030601a604020b00250101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block99 : CB (⟨[⟨3,6,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box) :=
  MK (.cons z7Block98 (.nil)) 29 501 0x3f50200060801f40100042b01080201030602001102e10180000003c3050006019101c201000801ac010cabc7dfcb85cbfb09f2d39eecaf0399e39cbb408db304f31b1900051c01110598019f01000a02fa010d02e20109039a0161a6d2cad7bb990291f6fca6d0d71fa3cfcfb74684cf8d0cb9018f0901081e000b2301d50100062301d401000623011401c30102b302030005028601b201000601cb01071301ed0100061301ec01000b1301e10100061301e001000413010702f001d10100060d01d00100050d01cd0100060d01cc0100040d0101bb0200062101ba010009028801b7040103000701d501af01000501e701a901000601e701a8040203002001011002fa010c25010f2101b70100062101b601000421010623010f02bd01950100060801940100080188010614010b1201e10100111201cd010010260102ad0200135c01e901000412010d4a01dd0100051701cf0100061701ce04020300071f01c90100041f0101b9020300051201b804020300061201091401b504010300050196010601000a018a0101ad020008018a0101a7020104001e01010e4e0125f198eaf5ba950de8aefde48b06e791c99b03d48bf103b68f06fb21031d000522011087dbf89ee9eb23e6bc8ccf891de8d4f1d902f7b8a301a4f50493270b081e00060101080e010306038f04010600070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block100 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,true⟩,⟨67,1,true⟩],101,2⟩ : Box) :=
  MK (.nil) 31 665 0x30602000b6a01f50100063901057201091001dd01000810010702cb01b501000a01900102fb02000603bb01fa040203000a7d011503d501e30100065b010b03c301bf01000505ae01f50100061701f40100062401094001e70100060d01e60100040d0101d7020006049a01d6040203000818010e04db010601bb010601e201076001bf010004060101bd0203000501a101054e01b50233b5b3fade8913edd4e8c728d5acd903dcef07ff0b06031900066a0184f085f2b6d8c702e2e6a7cea9a902ecd0f0a8db34c4fcd129dedd01a1e503ad1f03010a0000260009038701ad0202000f049c011066011301d001dd020200050c01dc04020300094501c7040103000429010427016fbdfec6f7a1dd028ac0a6a2b1fb11d4afdaf70c8ef5f902a18101d11b011e00074101041001107a0103a30200047a0150a2878c93fca501f29bc1d6c9830288feafe49704fd91888d138bb707ff2709082100054d010b01900102ed020300053c01ec040203000601ad0123cad4978fa9f92b90a1fee7d502a7a9ecf101d995c704a48501f7131c000801c0010f5101d701000451013cb6b0ddffa4c7029087a3cacc8501c69d88b8d315ddb3d70bb08d03ad39091f000501860123eac0e0d9dfc303c3b0d6d9f10189ccdae721e0ef0c83210600001b000c670102b5020004670124b682a9fa99e55d97c4eab4a76885f8e3b90cedfed903d2b101f3061c00053f01095c0101ef0200067001ee01000470010985add3cef0d90cb4a5fde2b310bff8a3d50480c4e302a18108e10301081e000d2901e1010004290103dbff9f8dd3cd3a95f6e99f0993f5af10c9c5049327061700060101070a01d10100092101cd010004170101bb020300050a01ba04020300070a01b70100090a01af0100060a01030601a9040106002d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block101 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,2,false⟩,⟨67,1,true⟩],101,2⟩ : Box) :=
  MK (.nil) 31 468 0x41c010e04b4010502d201122401f30100111201a70401030006029b01030602000702ac018b01000802ca010902e601df0100061701de040203000602b1010702cf018701000602cf0186040203000902e101f70100060801f604020006340189edfcf3ef80c112bacc86a5d509d28ea7d330ebd925ab02a919000701ce010d3a01e50100063a01e4010006019d013583d6c2b4b1eb1185b8c6ae9702e3c9cced23c8ab14d1130301081b00084b011502a30101cb020104000501ca01bd02020007650101b5020004060101b1020104001620011c0101081301048b0200050801048a0200076301800100071e01db040103001624010508019501000647010804010e019401051301fb0401030008170102d3020005080102d2040300051d010b6d01ff0100065501053801f10100063801f0010004380113f6d98aafdd81c912e281df83dd830caefeefe8f915a3b1ecc10ee1ebc53aed3b03082300097401df0100062f01de0100092f01d904010300041001030100095101071701c5010004170101c30200064501c204020300070a01b90100040a01053101b1040100005ed784cee797d9149da4e3ebf11083edccdf14cce1d905dea3089d06210008130101ad020000030601ac04020b00310101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block102 : CB (⟨[⟨3,6,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,2,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 33 444 0x30602cc01b8008206b9020b000501f101b80100040d0105c902000601f101c804020300090c01b70100060c010501e6018501000b01f201bb010008300102b70200060801b60402000607018901000601df018801000623010903a90181040103000802fa0101e50200060801e40100072d01d50100060d01d40100040d0101cb0200061101ca0100087b0101c50200060801c40402000603d001be01b5008205001201af013001a101068f020004260105ab02000601a101aa0100040d0104a50203000501a601a404020300090c0107029b01051501af0100041b0102b10203000501da01b0040203000b0e01fd0100060e01070c010765010501da01c701000659012e02ca010a1501059d0200050801059c040204000e120104d10200111201e904010300051801800100041001050801c301000635010a01c9010d2d018b0100060187018a040203000d18019d0100041801127101028b040104000d1e01f504010300084701060c010d4301ef04010300071201d704010300061f01092701d30100052701c90100062701c801000427010402010c2701050d01bf0401000001bb070005080101ba0402040006040103060200350101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block103 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,2,false⟩,⟨59,1,true⟩,⟨67,1,true⟩],101,2⟩ : Box) :=
  MK (.nil) 32 383 0x8150107970200050801079602000c2701050299018d040103000b02ae01e301000602ae01e201001102ae01a901000c02ae01050199010503e001153b01c301000e3b010902b901ad010006028001ac010008038701131a0191040103000656011302ab01060801ed020103000502c101e90100050601db0100050601d1010004060101cb02030005018b011218012402df010a150106c9020005080106c802000c150105d5020005080105d402000c150104bf020300051201be04020300081201064701048b04010400053f01800100043b0103c10200064901c004020006390194e9f7a3ecaec9029a88ecf2e1af038dfdacb2e702dbc096d51ba2e713cf2701082100082301093b01b90100063b01b8040203000678010b1401a3040103000c010105130189040103000813010283020005130102820402040008170101e7020300051601e604020300064a010d2a01e10100090a01d504010300071601cb01000c160108120101c504010400040a0108080103060200330101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block104 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box) :=
  MK (.cons z7Block99 (.cons z7Block100 (.cons z7Block101 (.cons z7Block102 (.cons z7Block103 (.nil)))))) 32 466 0x3066e6a0082030608000d019f01e3010008018d01029f02000601a7019e01000901b401eb020a80e2a891c5b9e101b5f4a9d9b6d347ffa6d3851dfcf9af1bf2fb1483270d03010a0301e90203000001df02012f00051601d701000816010d02ce01fc01bc0082050022700108cd02000801c2010434010c01cc01050d019f010004680102970203000501b3019601000503fc01f701000601c701f6040203000701ee01e301ba00820500080101200286010866010e3c010495040104000b1501e50100061501e401000815010525019d010006038c019c040203000f01ce018101000c028e010f01f201d701000848010b01de018101000502a801f30100061701f2040203000c3b0101e1020006029101e0040203000601010801f4010801aa0101bb0200080a0101b302010400185a011c0101061001071201f901000712018003060300072001cd01001a20010528018b01000420010e22010d1a01f301000a1a010e600102cb02000614010d1201fb04010300040a010b3a01ed04010300073001db0100053001d70100060d01d60100040d0101c30200062301c2040200051b0103060200060101071701bf010004170101b7020300050a01b604020300040a01030601af04010600350101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block105 : CB (⟨[⟨3,6,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,2,false⟩,⟨31,1,true⟩,⟨59,1,false⟩,⟨67,1,false⟩],103,2⟩ : Box) :=
  MK (.nil) 42 454 0x30603f701d9008203060e8f01d70082100004140136d5041bab02010003061baa04030e0006340118fd02000419010ca90203000501c701a801000619010501fe019f01000501fe01cd0100064401cc0100063c010702a301b704010300071701eb0100051701e10100061701e00402030007029801c301000502b801ad01000602b801ac0100041701080201030601eb0400060801ea01000670010d0396014603b1010cb701d5008206000443010507019b01000508011b9a0403000607018d0100050801118c0403000607018501000508010a8402000701c60180010006400104bd0200064001051701f90100060801f8040203000d01cd01b10100060801b0040203000e16010508019d01000c01a001091001d901000f1001cf040103000d5001b5010004500102a10200063301a001000433012fc0dee3c5f588810bd2dbfce7aaff1fccb4c297179d88c710f39713bd0d0308200006150102950203000510019401000451010a2c010285040104000d4101f904010300071201f5010006120103060200092501e5040103000a740101e30200061d01e201000a1d01050d01dd0401000001db020800044a0101da040204003e010106080103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block106 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,2,false⟩,⟨31,1,true⟩,⟨59,1,false⟩,⟨67,1,false⟩],107,2⟩ : Box) :=
  MK (.nil) 42 467 0x30601a10188060004080101be019304000c01a9010b018f0197040103000b02bf01f901000502bf01db01000602bf01da01000a02bf0109029e018501000704bd01fb020103000604bc0101de02000e30011f6001aa01dd0300163c0107038801ba01de008205000a01cb01050801fb040103000524019801db008205001601010b1201f601dd00820500060c0108018101050f01ff0100060f01fe01000602860105eb020006028e01ea01000840010cb2c4e0f38ce1e501d9ee80f8c4f90184c7c592cb0d898ae517ae8d1aa35d030821000601a30109019901f10100060801f00100061b010701f401e501000501fe01cb01000601fe01ca01000601fe010c01fc0101fb020104000601f6010201d2c2effbd8f79902ae9bf3e3d88d01f8add8b38f17b7a9159d02a9210d080301f10203000001e302012b003001ee011c01d40133ab020005170133aa020008170110bd020004170105b70200054b0105b604020400060a0104d30200090a01f10100090a01d90100040a01052b01810100063701050a01f50100040a01050d01d5010004210102bd020005080102bc020004230108020103060200050801f304010300050701eb02020004460101ea04020400380101080a0103060200070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block107 : CB (⟨[⟨3,6,true⟩,⟨11,1,true⟩,⟨13,3,false⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,true⟩,⟨67,1,true⟩],163,2⟩ : Box) :=
  MK (.nil) 48 423 0x3060080000016ff080005380116fe040bbea5b1e986dc9731859e978bffc706bca584a38b0d89dfa704bd8f0a870b010803010003060bbf04042d000507018b0100050801108a02000c4d01069d02000601eb019c040203000866010701fd01c5010004170104cf020300050a01ce040203000701f00181040103000601fc01060801e40402000005000c0201071601ed01000902c901e30100060c0105029c01d9040103000501b5010601005002d8010ba50200050d010ba40200040d0108eb020300050a01ea010008310108a1020004310106ab0200060d01aa0100040d0106890200050d0106880200040d0105cf020300050a01ce0100085c0105b50200080a0104c30200090a01f90100094801e5010005018d01dd0100060d01dc0100050d01cd0100060d01cc0100050d01b70100060d01b6040200040501b1020200050a01b004020300070a01930100082e0103850200052e01f90100060d01f80100040d0102ed0200062101ec0100092101e904010300071701df010004170102d9020300050a01d8040200000500050801d504010000030602c802b600820d00510101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block108 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,false⟩,⟨67,1,false⟩],153,2⟩ : Box) :=
  MK (.nil) 59 501 0x306028901d70600041801069c02d5008206000b049701910288008205000b048b018000000904000602c3010901000702c30118c5daaab0b79b9d2399d7fd91dfe12ce8c1a7e1d13ba39aeebf1ad4c2eb01e0c701ab0308250004010107038001e50100040a010503880109100107028b018901000b03d901db01000a03d90109038d01af0100050601a10100070801950100040c010703b901e30202000501d10102de02cd00820007002a02b501ea02cc03002e0389011203bf0101df99030005340101df98046fd506000514016fcc040404000638012b930415cf05000502f60115c9040304000a01c201089d0200066a019c040200060701890202000565018801000437010501c401cf040103000501c601e002c703001a650114950200050d0114940200040d010dbd02000517010dbc02000817010c010005210108b5020005660108b404020400070a01f90100040a01054301970100074301ee0100290183010a460106320107f704010400050701ed0100050d0106ec0200040d0105bf020300040a0105be040200000600050c01d30100060c0104080104ad04010400066e01046a01028802820082030603cb02c500820e002c01010e36011ccd02c3008206000828012d9b0416d1020100030616cd04030e0004160103060ef002be008208000801010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block109 : CB (⟨[⟨3,6,false⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,false⟩,⟨67,1,false⟩],243,2⟩ : Box) :=
  MK (.nil) 57 563 0x30605a703b706000503c601da039c0300040801039d02d30082030609d904a30c00063a010a0e01040c010677010701e1010601da01089b02000602a0019a040203000502a201ec04a0008205003a03aa0124ad049f00820600060e016df0049a00820600080d010d30011cbf0200086801169f04010400056a01b70494008205001802d30102b3e3048b05000a01e4010503960192048803000408010fb90480008203062bbb0a000508012bba02000c3c0114c70200080a0110ff02000803c7010fa502000428010ecb0203000502e401ca0100040d010bf502000508010bf40200083e010a03950108c702030005038801c601000423010503a401bb0100062701050d01cb0100041b0106c1020005080106c0040204000b0e01e90100080e01051301af04010300061301000005870400050801058604030005018f01030604eb03ed0082030604e903ec00821000620101062b0134ad041a9f05000517011a960200042b0120a70200053f0120a6041095050005140110930200083f0117d3040bf305000514010be90200083f0112eb0409bd050005170109b50200042b0111d70200053f0111d60408ff02010700045601eb040403000614010efd0407c702010700046801be0100041401051701d10406ed0400061701e8040300000d8907000517010d880406c7020100030606c4040400000af1021300040a010af004020400070a01f90100090a01c50100090a01ad0100040a010408010881040100000306078603e500820e00350101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block110 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box) :=
  MK (.cons z7Block104 (.cons z7Block105 (.cons z7Block106 (.cons z7Block107 (.cons z7Block108 (.cons z7Block109 (.nil))))))) 61 419 0xa2201020205e9069e06000604e2010e56011408010e03dc010702c501d402b3008205000e03d40108cc03f8008206001203b40105029501ae01f103000412010a490107c802e6008206001002a601040a01ab04139b0400053b01139804030400041c0101b701b30082030612d402c400820e000c2901056d0180000049890500052b0149880424c70500052b0124c4040404000c0101054001fe029c00821ff70700052b011ff604108502010003060ffb04040e00060a0110ad040104000601f1010cc30200041d0109b5020005080109b40402040006450106350105bd04010400050701f90100060d01f80100040d0104990200050d0104980200050d01d9020200050c01d80100063401050801bf0401000005000c0201030602d90400060d01d80100040d0102cf0200060801ce040200060701c702020005018001c6040203000460014c01011270010e3e010c5c0102b701c704000508019201bb030004080102c201cb0400040e01071401c601f203000414010c260107a501ed040004080106b601eb0082030603060a000e0101060a0108060103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block111 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],173,1⟩ : Box) :=
  MK (.nil) 26 470 0x200083501149b040a9102010003060a8d04030e000802ad010fbf02000508010fbe02000674010a4201071001ff040103000c019f010bb302000c1c010e01c20109f702000801830108038d0107b10200061701b0040203000c430107010006038d01079402000643010601900101cec2f59fd39bf503a483ecc2aef31fd9faa99f09e589a506b2f30a87630d0b010a22000c520105d7020300051001d60402000005000b5301c50100083f0102c6f6a2a1a3e79b059de5c59e889504d38ffdfc9908e2b4aff3088bd6b50ca5fd018f090825000801010914019501000a01cf0108120105a702000801bb0109018601fb04010300057e01b4b893d6f7cd058cf4c7e0eb0787eddf8704fa9ce309e4af17fd1f011c00053c0101c6f7c1eec0cd02d3ffe5b2d54780b6eb10d09335f701ab18000527014dd7ebdd8797019ea9cfb9eb42ddc4c701f6e98f60ab02a9270b081b000777010601001001010d2301cf010004230104d10200062f01d00100082f01080101051901ad0401030006190104150104220104a70200061301a601000734018000000495050005210104940200042101051701f50401030008010104130103dd020005080103dc040300050b010000000002cd020000030602cc040200001100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block112 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],83,2⟩ : Box) :=
  MK (.cons z7Block110 (.cons z7Block111 (.nil))) 30 519 0xc03a8010c01ac0168c1020005210168c00434a1050005210134a00200062101083b0150ad0200054d0150ac04289b0500051c01289602000801d5010802b90130e10418b1050005310118b0040304000601b901065001218902000e02f30114cb0200051d0114ca040aa70500051d010aa50200061d010502d6018501000602d601840403850201060004280182040403000f03bd01f7047f03000502cb017b04030300060101066a01064b010a0393012cd302000549012cd2040196f2858eaf97d701a79fbe9ff9dd0282f0feb1f70185b4cdf115bcc909850b23000702b70116a904040400060195010e1b010d9102000508010d9002000649010474010a01bc010bef04010400063301050f01f30100060f01f20100070f01d50100060f01d40100062a010c8102000508010c800200087901050d01890100041f010ab10200053d010ab004020400060101091601f30100081601041201040101051501d704010300053601800100043201088f0200052101088e0402040006270107b102000e019a01060100062f0106ce04030005270108510103dd0401ef02010700041501ee01000c570101cf020300055401ce043dbfd0cd9fd907e1c0ed95b315978995972c8cf1e7018298a301b2bf390108032200041b016704040300082201061c011ba5040dd302010003060dd204030e00040a01080e01030601ad040106000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block113 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 18 719 0x703b101c501000a7001095c01fd0100085c01074c01d50100064c010804880105b7cae39d8c9fd704baa9f5eeddb51490a6cd9f0ab1f1cd02979b04db030108200012038b010b3901b701000439010704018001000a02e3010904d601ab020200051201aa0100061f010a25010293020004250101dd0200063b01dc0100083b010f01b701cf040103000d01a701c904010300040b01052301bf0100062301be040203000601b8011301f801b501000601f801b404020000579afaada7e6b301dfcd99c7e69f01eb89e5f39901a7a4d2dd03c0c3931aa301d10b03010a000039c8aecc81f99b01d1c8ec88aeb301a79f95c6bf25f0b98102f98b04932703084c000a08011601cf0105018701ab0401000005a4d0f0f5de9919b595bbebbb1ba1e4949f24e3f8a903befd02df2121000603fb010601850101adcac9d283dd93029ff7b2f6b3ab0484a5c3eba105feb0d0cd01da99cb0391bd159d01ed0826000a01850122590101a102000502c30101a0040200001aecd890fbade124cdbee6e7810bc181d0e105eadf9b05f98116c3270d0b010a260006028101030602000628012001010801cf017b04010000048dd7f3ab86e79312869893c7a9e10fb7ecebe6fb03a3b5bae104f6b8e53be95d26000501e001b1abb4fd92d4e109ecc8eee7938b0b96b4e5c5ef02f786a0eb018ae6d1028cc302a91b0800005897f59c8af3bb02e4aec2fc9bc503affbb2d2ad018f90c0cd5b92e502a91b0346000d01ca010289eaabaaf3bfff069da997deecb7148986a6bacf1291ace3a701e0aead71ed018f0d0b010a00002e8893cec992d901d5a5cbd18da701b4be8da5df019be6e1a75887a771ed1b01084900040101041801126f016f0202000425016e0402000031a4e7db86d55eb0b28efd0185e1a9df019faedd03c9ab0bdd0d0b2000053401103201578adfbd88c2c903f38de9f3818902b0fcb3fefb0e9f82ef03db9306e50901080000030624001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block114 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],79,2⟩ : Box) :=
  MK (.cons z7Block94 (.cons z7Block96 (.cons z7Block97 (.cons z7Block112 (.cons z7Block113 (.nil)))))) 25 605 0x401010a01e9010ba50200051f010ba40405d70500051f0105d20200063e010702d701a3010006028d01a2040195040006049c0191040403000a01ce010dfd02000551010dfc04078b050005640106fe02000464010c04010a0398010abd0200080398010a01a30109c1040104000c01870108ed020005080108ec0402040008470104ff0200054b0104fe0402cb05000502a20102bf04040000489abbe3fef5f19d018efef8f3f5f8c9019fc18fafa7f72496ce8c811fc3fd890382fd5d0d082c00062301093301c3010006080107038a010c03c701120399010902a0018f040103000702dc01bb0100064a01ba0100084a0108460101addcb2c4f28ea905b8eefe92f29d2bc996d38d09fefde5019d977909011e000703a6010d028101b70100061b01b601000a019d010901e601b10100060d01b00100040d0102ab02000601ba01aa040203000d0288019d01000f02e501ef01000602e501ee047f030005770177040403000a5001550100041201062001071001dd04010300062701062f0106bf0200062f0108150105e7020300051801e601000a75010c018b0105a102000a01e801052501cd0401e904000501ee0101e604030400040b01051f01e30100061f01e204020300065e010e380102c30200061101c204020300061d010289020300052e018804020300050c018001000e2c011728018501000428010402010406010a53011035010281020004350104a1c1a8c8a1e118b6c0ee9ca15edf879c810189ffc9c11184d908e14309081f000c0101051701f304010300040f01081b0101d1020000030601d0046b02010003066804041300110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block115 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],93,1⟩ : Box) :=
  MK (.nil) 17 522 0x30602000c04df0117220193040103001001e4010e01ca01018d0401000001ccbad8eae6cd0485eb949dd907ef85d2b108eca5850ad6d508f72703080000049e81dfd8cfada71798c28189e0a302e6aee1dda974cfcfeb7ba2e12c8b3b0d08000067b2adfcd3ca9d5498adcbb6dd19b88ab8eb39c9bd01cfaf490b010865000825014d89fef0c4abc901f78cf38588f904aa8188fcb944f9ceff0197ed0b061d000c3c0137e0ddbc86f2a35e82dce28ab330f98295df08c9f3a309a0c50de71b000501d9011202f7011c02e9017d0202000460017c040200003cc2a1aefebb02c1e180bb896cf098a31094c302df0906000004e9c596c6daa30ca7b2d585d71fc3dbddb51fa1fd9b6cff9914bb39000501a6010188ebb88ce49d019bfdf1e2fb29a8ecf52797bb05ff1f030119000701a7010c01e90110beb0bdafb964e6f3acef3983e48759d28f05910b15000501b5010cdbaaf9c683c948ee888afdcd0282808ae5870e96d3950f92bf07ff0d0903010a00000b899efc9ff6c10181aa8fc4cd75a096c10182b1ef47f73b093c00046d0109cbb4a5e0b09b0be395c99da905d08ea5cf02f0c1fd05a1d50ed9270908000004d29a81b0d29501c6e8efe1e94e9efad54fbe8701b9e1670d03083b000c4a0102f18a8fdc90a8b908b1e1d2efca8703a8ddc6eee501c3b1fed9619de301aedb02a9010824000c14010a0c010306030604001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block116 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],93,1⟩ : Box) :=
  MK (.cons z7Block115 (.nil)) 22 661 0x2000a01c3010e01000602d9010ebc0407a105000502d901079e04040400064e010c03a001072401c301000a02dd011804800105a50200060e0107019701cf01000d02d601dbeeccd7a0fbed0ae1a1e0f68d8902f0b0bfbecb02eed3f717fd018f1c000501a501082a0101b8b4d6df898dd501c9ecbe9ecfb3038f99e3dcad019ee1ced333d7eb21d3210b0822000637011302fe01c70100067101c6010004710108019401111801b90100041801060196010d01a701b30100057c0188aea8faa9f106f18bf994f908e1caafdf05ebfab504d19d0ca50d0903010a1f000f028d019301000658019201000e580102bd02000601b501bc0401a30201000306019e04040d00040e01044901041e01070a01f104010300062b01048d0401040008018b01051901e90100063301e801000e3301051f01c9010008019c010601980100800200071701af0100064901ae01000641010b6b01ff042382e69596b78901e9afb1dea18d71f4c6ecd328ef82a11caddf10b5270d0b010a03020000029d022a00053c019c0100046b01060201083a010804010c01c8011401a401028704010400062f010306030604000f018801fd01000601880105019401ed010006019401ec01000701cc01802dbcd6fadbda9bbd029fc6fbe0c6e3ff02fed5809fa38717bbed819b09a0f4a103aea9059d270d0903010c2c0004010106400103bc9aa4c089d9a90ca1f1a1cbd8bf0cd992b3aaa5038c8abdf577b0b159c16320000a58010d018401dd040103000857010d3801db0100063801da01000438014a91eac6d7f49d01d48cffa2f4c9198cd584b519d1c1b9129cff169f0d0b08000021000b1901d10100061901d0010010190101cb020300051401ca04020300040c01040101060e01030601bf046102020800050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block117 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩],97,1⟩ : Box) :=
  MK (.nil) 17 918 0x30602000601ce011303d7019d01000603d7019c0402000002c6c988c9bbf2f11de9aeb09ddca1729e83a2ab8952ce8fb0d90be69b851997a508e1270d030a000002cce98b9885a7f502cdd28a94fcd902cba1e7ecc902b0ca9bc701fcd8b102c9fd03bf270b010a55000451010501d801ceb8c2bca0cab302eeabc8ecd2a303e9bfb79d930bea95cdcf0285a68b04931b20000501d801acf086e085d8af0587e8c3f2e0d512c9dbf6f18701dcafcecd139af70181a5068d0922000b01d5011c06a90105028601950401000006f8eda7f7acd95ef481bcade32ced87e6ad149cb8bf22c09f21e3630908000005cccaa3f5d2ef0ad8fed08ae503a5c3dda70b8e9701830d3d000502e40104d6a2e8efa0e70fddc2f5e4fb15de81dd16b88d01d50d17000502a60107019a01c382e2acd4fad507e59082bc86f7208afbf0a0af08c2ed94910db7b0ef4aed5d2000045b01018a8fa0feadc89901c18ba580eba90288cdc1cead0ae0c6b70ea6b105e1131f000603ef010608010c04c80124e4a7af81d0998f31c0e6ed849f9314c9b593faa50ae4b6dbc9028fbf05e51f0009029e0116049e010183020300047f010182040200005eeaf0a2a69d08fbbaafe8ef07d8dece9d0ae3b19d03f78312a7018f0b03010a000028d7d7d983a902dc8d92858f4797ecd101b9bdc10282b502df274200045b0121a4bebdf89f649dfbbff3029def9ba70799b5bb01c5df049327090800001cedfbbcbd810193c6edaa9b17dda49b2f93c701d50b34000d01af013cc2e197fcdd4886d587a76abfb79118ba8d1e950b03011700043f0192d6af9e84eb0d8faf83b48d04cdc3fdc701bdbab16fbf01ab06000008ea9ad8f685c4dd12ae9ecaf5c0811f9cade8910dc89d9b02d5c702df39000501b60102a389b092bacf08e981badeef09d1bba7fb01ab81d1470b0901081b000801010e01fe01259df19dc4c702b9ca89ced502f4e0c7c704d3c2e932cf4718000d01d7010ecb94da96a5d305f5e1dbacff048ecca69d0889a6db01b3bb01d5211c000440010cabf3fdc48c951ae3cbf1fbef26adc9f7e508b19ab912a701f70d010800000b91bbece0ecc943f8f79180b751a3e784e5788cf4c102fce8ad0cb92703083e000c6d0104fa82d2bace970faef4fcf5a108c885bbc10dcc83cf12b5fd36f501ab1d0004200101cb89bc88b6c304d2c0928fc906fcc284eb03af828902dbe50b89270d08000007b8a2d6e6b1138de38903c7c704db1b30000a1201040601040401030602001f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block118 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩],97,1⟩ : Box) :=
  MK (.cons z7Block117 (.nil)) 19 626 0x2000603cc0108650130ff0418c105000502d90118bf040304000a32010c0284010791020005080107900200041101051901b30100061901b2040203000e01f00104b90200065401b801000454010b01c701a501000a01c7010701b50193010004440101d097bae7d883028192fb90d301c3c6cc8f01fdebab22d101d51b1b000604a20105019e018d010006019e018c010011019e010f049b010501af01e70401b5fc96aefc9f14d9c4b28e91019cd2f2b8e94f8aa0931fa7fb59c101d50b09010a032500056a01b30100046a010c1b0106b5020005080106b404020400065101041601082d01051b01a904010300065201044e01061301048302000508010482040204000a7501051201c10401e302010600046f01e004030300041301061d01072101a50100062101a401000a34010a01f4010513019901000613019804020300081d0102850200050801028404020400050a01800100081c010f2001f101000801a60104120113018601ed040100007b8da2df94d8e12b87f2fbedf91589ebe308b7fd02df0d0301081f000601ac015bd397ce96dea302a79e92e48beb028d9fd2878b01fedac0fb1ba2e71aa3018f0d0b010a2400042601229ba4cf8da59b688894c8a8fb01cbf3e299ab5796c3e901b2e49501e1e305bb210800002400155e01e10100065e010b5c01e70100065c01e60402000002d0b2d5bcbafcb705b8e99ff2808d03f9efd0f9930297a4f4d901859bbb02999d02d501082a00061401100101051701db04010300040f010000020006380101cf020000030601ce0401d4cbd4fb9c891af9aee9e1a712b59493ab1be1d8f903e59d07ff470b03010a03010003066704043200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block119 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 25 352 0x666011004a1010bbf0282008206000e7701069d0200060801068301ec04000420011802b501029f01ab0400040801029601a804000a02b5010602ec017a01000902b401c601ac008205000802010e01dc01180298010a530135debd8beea6dd21bfe888d0bb349ae5d2e32ee79aaf48aef941f53d2103010a20000c01010d028801dd010005028801d50100064901d404020300171a01c50100061a01067f010d5901bf0401030006750105019501b5010006019501b40100050195019b020103000536018f020103001014011801b2010b6e01cd0191030004080101c7018e008206000c2601686700820400081c010c7601080c01067a010a01820101930200060d01920100040d01018f0200061d018e04020300080101050d01870100041e0101850200050801018404020400040a010a23017f040103000c0101080601081c01040a01716b0200080a016f6a0082040004040103060200170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block120 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 18 616 0x86c0105010006170105b802000859010704f401b9010005080104b8020008310107038a01990401d302010600042801cc040303000c01850102a9020300056e01a80100041101051301f70100061301f60100080187010f61010702e501f30100061301f201000b4e01e50100063b01e40100063b010d5a01c50100061001085801029d04010400062a01071301f50100061301f4010006130105028401df010006028401de0402000501fc010406010601c1010f01cf01af01000601cf010701c101a30401000001859cfc9bb9c2e501fd92f8fdb38b2390f582813ad0b5d12cb3e93fd701f7212500054f017e9ab6e1b5d99b03c489fbf8e5a503c1acbcf48b03f5ddb4bd03bdd09f018dc502a3032300094a0158c7b5dc919ca739998bf099bd70ec93eea33df49fc92ea29b72b701b70d1e000502a00150e8baa2eef8f90186e6e0ccc4ad2cb3cad3eb2efddcdb05a5a90ee3210d1e0005018601061e011a029b0105150195040103000a5a01018d020300044d01018c04020000019785d497bb928d04a8919fddf9b30bdf80df8b950dd7f5faf919d9db22d1632600044f010185c8c195ada9d954f194f1a9870792a7a4e50294ffe303c9fd0a871b0b081f000c019d010443016f0401000005efc2eb8cf4d354e7f8ed8521add1e310f3970ee30b090108000004e291a38fcfcd4598b295c8af4beae0f489199085cd2ff28124d504930b083f00084e0104a8c5a894bafdd901989fe8bcdfc36ba28afbcf12f5c39502c9fd07ff0d0903010a22000620013bd8d7d4e9d3b737edb89f9f9913b8d18df701f2aa832cdb21190007040103060200160101080b016502010300070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block121 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 19 551 0xc01dd010f850407c7050005320107c204030400065a010456010a1001090100050399010a01bf01058f0402cb02010700042801c701000601910109018f01970100062e010501b101051501bf0100061501be0100073a0180010004130102bb0200062501ba010008018b011001aa01051301b90100061301b804020300095301a10100065301a001000653010d018001f1047f02010003067804030b000408010902b30183040103000c2701051301bb040103000801b8010297020005080102960200062501042301092d01d10401030006500101c1020006018001c0040203000e61010b7601b501000476010184f0a3a1c3b8e92c8cf6acfdbf77c3fefccf2daeb5cf419ee701a7a302970b200007019a0113b988f2a4d3e54f9bb2959ca547f88db6a70e8fccf12aef3d1900077e011001820101ad020300051201ac0402030008590106550101a10401000054c1f0efadebef01db88cec2b7d302adc1c493ef02d0aacdb5029adae90180cd7f1303010a00003da4f3e1b085934891e2e1c69b189e94b4f70cfae1970399c50a8713034a00076801040601030602000c5c01140194017d0100054a017c0100044a01609bcdaed2f1059bf3c6f8f7019ffedacb67f5ab67f30106000004c3a7cf96ad019688cce564c19d0381e706c51f03010831000e40016f0202000430016e0402000002e1a9f792a18087238dd0abb6e1a764ada7b3b48529e583dccd11c5f9d30ebeb702df1f09010a000003063000130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block122 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩,⟨83,1,false⟩],93,1⟩ : Box) :=
  MK (.nil) 17 456 0x6150104b1020005080104b00200082a01073d01a70100061b01a601000a2a0102e7020005080102e60200061701043601053c01fb0100062101fa0100062101074001e304010300052e0180000001d50500061b01d4040203000601d0010b018d01c9010006018d01c8040203000a6401057b01b9040100000292cdb0c08da58504d3e0a3e698bf0cc5bd8f92ab0ccc98fbd50e8cfef70a8ee9390108000001fbace0b68998e309b682defe94f915f9afc0d7d7048bb1a9d301b586c12dd101b7034e000901f4011c02c001018b020300042c01018a0402000002aecbdaabfd88f70fe691c8dcb0a309f1f382ac8d0290b7b6ff2899b9079139092700054f01060e011c01df010801c701790401000025d9b8a3e79b05cfef83d199059fc984af02db87dd22d101b10d0b0821001001a2010ceaf7f19a89eb0181cdf7c792e701e1e388a2fd01dcafcecd019db7dd0791210b0800000d94fe96cb87a30cfbf3a181cd01d1c791d301b3cbe101fd8704f31b0141000c480184e9e6d5b8b5029997dca9c50290e2a8f301bea3bd0381e703930d0108000002889f9c8e95d56e9389d8ab01c0fac49b02c0fcf705a1c3318b01b10d0800003f00080a01030603060400250101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block123 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨59,1,true⟩,⟨61,2,false⟩],101,2⟩ : Box) :=
  MK (.nil) 38 473 0x30614970400050801149604020400080c010dc302000a0c0108ab0200060c010502d9018704010300050701bd0202000502ee01bc01000802a5010e3101050801a101000803d701092d01fd0100062d01fc0100062d011103a601d101000602fd011102d60106360102830201abe590aab6bfdb08f8a7bf9198c10bf9d4ed99ed04ef99c7cb04cb959f018fc106c5092700053c0101f5020100000600080201030601c702019fedbbafeace9d01add398c2ede702b1edc5939b02d7f6fca501d9eb990299d304cf1329000903b2012020011c01010a15010fff02000508010ffe040204000a25010bc102000508010bc00402040006100106120107c3020010120106bb0200071201800100080e01058d02000835010d440191020200057001900100082d010f5001077401072501c70100062501c601000625010b2901bb01000a3d0102930203000516019201000459010418010c2401028b02000824010b1001fb0100064a01091201ed04010300040a01030600000400072801e5010004280101db0200061101da04020300071d01d3020200050a01d2040200053901030601cf04010600082f0101c30220bfaea4d9afb347f4888edc8563dec1e88d02b18eea9301caadd301d7e502d50108030227003f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block124 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],101,2⟩ : Box) :=
  MK (.cons z7Block123 (.nil)) 37 419 0x202777504000426010801d5010e03ed0109039101fb01ca008205000a01ad01179f02000426010fb902000601b101050d0109b9020006028b01b80100061b010502c901ad0100071d01ed0100060801ec01000d01a0019504010300071e01b10100060d01b001000502cc019d0100060191019c0100087401028401d00082030608003603b3010630010847010fa502000517010fa402000801ef010b910200041b0107af0200066501ae040203000601ec010501e6018d04010300050701c501000601ae01c401000633011c02c20108280109ed020005080109ec02000c280107f9020005080107f80402040008250105e9020300051201e804020300061201030602000610010595020007100180010006120104a10200111201e5040103000a01cf01050d01c9010004240102a90200060d01a80100040d0102a1020005450102a00200094501fd0100095701f70100083b010b1001e90100063901092901dd010004170101d7020300050a01d604020300071201cd04010300040a01045201070a01c50401030006400101c304010400320101080a0103060200070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block125 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],89,2⟩ : Box) :=
  MK (.cons z7Block124 (.nil)) 22 429 0x83f010b02a501fd01000901af01fe01000801af010501f301a70202000503b601a60401950400051e010193040404000601010a02c00175ad043add05000519013ad604030400050701a70100052f015ca6042ea305000559012e93040404000c590116b104010400061501042701158502000508011584040200000600040401030600800400081401148704010400081e01097601f90406810400051a0105fc040304000c7e0104fd0402cb0500051b0102be0200041a010d02a201e7047f02010003067304030b000406010c08010a7801020203b903cc0082020203aa03c50e000c7a010be80603000501d0010bb7069000820600120188011201d80108a5068100820600041e011a9306c704000426011001e401040a010a1801059a03850400040801058402ff0082060010300110e603a7040004080110a003a504000a30010c40010e018801029f01d10400040801029901cd04000c3a0106e9029e040004080106cd029d04000412010a500101a101950400041001071a010603f30286008207000a080108280103f9028204000a0e010cd201fe008206000e1801100601030602000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block126 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],97,1⟩ : Box) :=
  MK (.nil) 17 505 0x406011a04c8010558019d0401000002b1f990eb96e7a11381df87b192db2cd3f9c8f58d1891f389a506d6e3ad098f8d02e90d03010a2c0008019a010603f7011701dc019701000601dc01960402000009b0fcfdb98aaf05eea0b6a39f03c8898fdd0295edbd02f1bb05c7270908000008c7f8d6e4a0cb2fab92b08081019baeb5df9718e7da9706e7d10f9b0d42000676010503870199c4e1ccaa81c70685f1dd838dd304e3c5898bbf02e3efafef28d79b059f13012000094c0105d39291d6eb9715badacfc3a311b590fd995287f524d51f0901081b000b390181b691f98dc0eb69dfb0a2f58b1295eea2f70b8f9ba10dfcc50bf9131c000602890112018801054f018301000501830101820402000006f2c29dabb1a33c8f97a4a8fb1fc7d3dead26a7dbd316afe74f9901f70908000006c09682b285bb02bb8889b08b01f1b6aac32a87dd3d8d1f3f000901ac0101fca3ac8f8fcd8b3ae8e1f9ddef79c3feded521ceedcf2a87dd01a2c101d10d03010a0000250010018d016d0202000442016c0402000032bedfb4b1ff01d3e5d0ed9501b4b985a90594c4b10382fd01b10d2000041c0130b1fc96c59101bfc8bae19301c4f4d29b48aef91391130901081a00082b010a8ab1b2a288af6c8287e3dfa50185dc8bacab21add1e30880d514af2103081f000604010a0c01030603060400130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block127 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],79,2⟩ : Box) :=
  MK (.cons z7Block119 (.cons z7Block120 (.cons z7Block121 (.cons z7Block122 (.cons z7Block125 (.cons z7Block126 (.nil))))))) 23 508 0x401010b01ef01f5010006019201f40401fb04000601a901fa01000602e3010a048a0140a7020005250140a604209f0500050186012093040404001003aa0107b1020005080107b00200084a0104bf020006039901be01000a01c001071401b10100080395010b5b01ab040103000902f301e50100063c01e4040203000d03b101ed0100067001ec0401bf0400064101b604040000050006150106cf020005080106ce040204000c2e0105029801b50100062e010901aa01c90401e504000601aa01e40403000005000402010b02bb01a70100082301028702000602c10186040203000801be01072501f301000d2501f30100062501f201000a01b201051501e301000c01f30101d1020300054d01d0046b030005300168040403000c31016104010300060101083b01076c01810401c10205000501e101c0040303000a01800106700101bfbf045fe70600051a015fdf040304000c76010ae50405b3020100030605b204030e000629010a250104db020005080104da0200044101091201ab01000c1201052101a301000731018003060300081901071501a1010005080103a004020400081001051701f704010300040f0108450102ab020005330102aa0401bdbff7c4d0911ae6dedccdb327e4c6dcf709d1c6cd2f9702971301080301000306019504042900040d015d02000003065c04020900130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block128 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],109,1⟩ : Box) :=
  MK (.nil) 18 623 0x602fc0132bb040889e6c4a5a5b0e306aef2b0feb4f701c5c5b7ec896cd7c8b90c8dc50ea5130108032500043801199d040304001038010a01000658010ac402000a6b0106dd020005450106dc0403af02010700041801ae0100087d010a790105028301a70100060e01073801e7040103000a570102c50200061301c404020300064201000002c30400062501c201000a6601051501a901000c31010289020005410102880401890201070004120184040403000512018003060300073501bb040103001a029e0101bb020300051001ba04020300040801097501b1010004750105e3faf6dab5d8d501d2dbc1e1dcd152b7e58bd544e795d30df3d72aef750d0b010a22000627013fd7bc98fd90f146a5c8ccf1d54fddea95e35dc0feb50181b1830298d902970d20000903810106018e01190194019d040100000ac0e1d6d4c8810deea79cc4ad12e4da92e10ebb988f07b3a501f70d2100084a0104abb4f2b3b3be950adf8dd5c6abe103c992bc9de301d8adb9f913a58932cf4903080000648a9aa3d9b2cb0393bfd5ff83e757d7f8ce835af1cbcf55c38f3be901ab0b4300074d011001e701106c0101970200046b0103e8f6abcbdff7f902a2f3fcff928306e686a0878f3bd1ccb12ac4911cab490d20000701a001018bf8b4c0ffbcc90480aaf695c7fd12f080cde9c502ca91d0d101cbf8d502bfe30cb90d082500060101107301043b0179040100002094df8bb58521c8f78ed115c390dd1ee0ef08e127031b00043e011be4d0beafff01c695e098b901b8fd8ba5308a9f02df27170009280109badbf5c2ed991adae2bcd6e309ce9bcbbf07e8f0ef1baf490b01081c0006040103060200130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block129 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],113,1⟩ : Box) :=
  MK (.nil) 17 522 0x401010a03800117ad040bdb02010700043701d6010010029c0114e102001001c90113e702000a01c9010bef02000545010bee0405f902010700041401f701000645010c03ff0105e90402f502010700047c01f40100044101103f011501000601840115ce040af70500051a010ae7040404000c03a80109ff0405810500057c0104ff0200087c010a2501051101f9040103000701d601a1010006019301a0040203000f1201f104010300084101072501ef01000a7b0102cf020300051201ce01000441010c560102a5040195020107000412019204030300052501800100094801c904010300097e01c90100061301c80100061301056b01bf0100066b01be040200056301061201070e01af04010300062601054901a70401000005fadcb0f7f1b101ef8a92ff5a928747f7270d1800070194010a01900118019a0101a1020300044b0101a0040200000df8edb0dd82fb0181e5cbb2c0d90197afe49cb76dbbeee701a0c39b03ad3d030800000ea38c9bbd8edb06e3f1e884b70a8883fe8304a8f5dd08eddf0ea51f0108470008260129dfa8c3e6b954d090dcbf21ceedcf139af70ac50b03010818000406010301000566010608010816011201010442017f0401000029bffd8ffd8f04a7c29392cb10e4ccaced2bdb8bf701ff91f1558101d50b09010a00002af485daa4892fdaf8d5a369b8c9bb34e7d92f971f060000030642000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block130 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],125,1⟩ : Box) :=
  MK (.nil) 17 549 0x629010425010a460106e30200043601051501fd0100061501fc040203000a6d0104950203000510019404020300065801061001048f040104000d039501cf01000801860109038301830401c79be48fccd107d7cae0a09b449efdefd374a0e6d142bccb29b53d01080301220006028b01030100081201073c01f10100073c01800100071301f10100061301f001000613010501a001e30100062301e2040200051b010b01bd01cd01000801bd0101c302000601c101c20402000006ac8d8fd38eea9507fcf3f3e9df910184e99c90a71ac4ef8f5a99a924d502970d08000001928d95a1cdc3931ed6b798d0b120b5fc929f04809c9b0286a5630d0b4600054e01065a0123f391b4db9bef1eb8f48b95e50ebcf4989106af8be903e2a302970d01081e00074401f5e5809e9793d9619ad79de8857ffca1d3fd24a2f8b30bd9cb2dd101c701081f00127201051501c104010300040d01076201b90100066201b8010004620105dc93cbab8ea3df19cba5f7cceef324aba0f4a1cf11f1a0c8f30bbfbac701928501d1210b010a000029000e0e01030602000a080103010011018b01018f020300043701018e040200000fb7ecebe6fb10f1ceccaf1c8187db138bb72ca9390600000bb9e185e0f316daf8efc706e3abc375db059f1b3200042201053d010ab5b4fdf5a58b22a387aea3c31fc7d3dead0becacf9348d0d190004040106000003d7d28687959d05b692ded9970195b8f99b2ab19f03ad43061c001f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z7Block131 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box) :=
  MK (.cons z7Block53 (.cons z7Block56 (.cons z7Block57 (.cons z7Block58 (.cons z7Block59 (.cons z7Block60 (.cons z7Block75 (.cons z7Block77 (.cons z7Block88 (.cons z7Block114 (.cons z7Block116 (.cons z7Block118 (.cons z7Block127 (.cons z7Block128 (.cons z7Block129 (.cons z7Block130 (.nil))))))))))))))))) 36 627 0x1402ba010f9d0200051a010f9c0407d1050005310107ce02000863017d0100052f017c0100122f010503a4019d0406d5020106000504970106028401710100051a0170040203001001d50108870203000503ac01860404890400051b01048302000a02820105058a01f4f1047abf0500051b017ab802000804ea010af70200063501f60405bd0400055f0105bb0200045f010801ed01051901a901000802da010802a6010a8b02000508010a8a02000413010702de01c301000602c501c2040203000c420104c50203000503c601c40402a50400053d0102a20200086d016d01000553016c01000601e3011265010b5b01eb0401fb0400063001f504030300080d016101000830010b0282019f01000601c9019e0401d302050005038301cf040403000815015d040103000e010108019e01080198010c01cc011c9f040e930500052d010e8f040304000a01c201066e010801a0010db90200051f010db80406df02010700047301dc04040300064701050f01930100060f01920100060f010983020005230109820402040008530108d702000a7b01051901e70100061901e60100061901044c01062601078f0200050801078e020006130104110106cf020300051001ce040200054301091201ed040103000e4a01068b0200081601041201040101051301fd010007340180000005c90500060d01c80100040d0105b50200055d0105b402000a760108100104f504010400083401042c01038f0401cae0b2edf89709ebaddae3bd1dfaa4fe8938bb92e914c9910f9b0603012100041501c704030300040d01071901bf0100061901be046102010003065f04040b0006110101a7020000030601a604020b00250101000100 (by decide +kernel)

theorem target_z7_closed : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box) := z7Block131


end OddWeirdSubproblems
open OddWeirdSubproblems
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  change rawFangClosedBelow [(3, 3, false), (11, 1, false), (13, 1, false), (19, 1, false), (31, 1, false), (59, 1, false)] 61 3 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp target_z7_closed
