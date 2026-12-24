import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R3_H2_R1_H2_R1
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
lemma y1Block0 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩],103,4⟩ : Box) :=
  MK (.nil) 28 480 0x42a0104b301b704000d5001c5019303001101b4010654019501b203000d04ee01152e0103b901b404000d2e01b701900300050596010504011103d4019901af030005029e010a05b2018b01000522018201ab008205000605c6010f038401cf01000414010701f001d201a203000502f801d101a103002201810101ab0201000001a50211bda9fdeaf1ad25b98fcfd1a103d7aaac9702ae98d5049f951d190903010a0301a302032d001901010a6301b901000463010702eb01c4019d0082050018080102020080020206070005100101a30203000502ba01a2040200160187010e2601bb019e03000d2601b0019b0300132601ac019a0300051001086201a4019703000516010e02b4019d019903000c38010501000c02d401195a010501e6018b0100051c010c028c01ff01aa0300054c018c0186008205000e02a2010806011d029401087401043001f501a80300050801bd019b0300050801ab01980300052c019f01940300113401040c018701840300040c01050100044a01b301970300050801a201000458010874010f0101082e01070401040100062601b2019703000d2601a901940300113a010201a1019505000510010814019a010012140101970191008202020409001b1e0102020503000904010202020300160101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block1 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨97,1,false⟩],107,3⟩ : Box) :=
  MK (.nil) 28 360 0x42a0106cf01c204000950010602e5019c01001101b401065401cc01bc03000d02b501152e0104d501bf04000d2e01ce01990300041e010401000c34010a01db01d101b903000d02e501ab01940300052201b101b400820006000404010803af010802c301ec01a9008205000702b701f1010006080101ef01aa04002101b1010801c201bf0201000001b70227f1cafc8a950cb094b5dd0cf09f1ae51b01060301b50203000001af02208cf2aae298bb07f2cff9ceed7e87ccb952fc8f4ab504870f030803410005018a011e01860106010105018401b701a6008205000c0101053101de01a5008205001808010202008002020600000900041301b50100061301b4040200050b010700000001ad02000800043a01ac0402001a01a3010e2601d201a603000d2601c501a20300132601c001a203000d2601b5019e008205000f32010201ad01a005000c100101a4019c008206000e0c0105010009040102020203001c0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block2 : CB (⟨[⟨3,6,true⟩,⟨5,4,false⟩,⟨29,2,true⟩,⟨97,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box) :=
  MK (.nil) 39 321 0x202019c018206000408010ae301c7008206000602940107ee020006080107b401c9008206001b3a010502a201073a010e03fa01c701002303fa010c1001a30100061a0109018e018f0401000400062201ff040103001f048201dd0100130188010e03f2014003ec01045701f401a2008205001d018701a101000b0187010d7f0100000200047d010401020007029001810100045f0101f30200060801f204020006028e01ea0100046d012601011901a101067f019f01000c7f0106010102930200060801920402030005018e018001c3008205001d0101150c010c2e01073a010436010d01c001038f02000b7401184a010412010a018e018b01000642010700000001fb0600060d01fa0100040d0101ed020300052201ec0402000400100801081201054c0101cf04010400044401008002020605003c010100020202000500 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block3 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩],97,4⟩ : Box) :=
  MK (.cons y1Block0 (.cons y1Block1 (.cons y1Block2 (.nil)))) 24 352 0x2020202088001cd08000503b901080397018701a5008213d3070005080113d204020000060017028d01053a0103c30403000a49010c028801da01c70300110288011931017d7100827b020107000e44010d62010704010501000774017570008204001118010f16010c01b1010a6d010e44010601000a01010c03b70105018f0107a001c104000d018f01e1019c008205000f08010a1501e502000300041001e4040200000500073601042401a801bc008205000d01011520016f6d0200042401008002020605000601010504010d01c601fb01bb03000f018a019601001a2e0103e401b804000d2e01be01930300172e01042d01aa01b303000d2e019d018e0300041e0105000200152a01db01a403000d4a01cd01a00300061a01112001c301a103000c2001112601b4019d03000d2601aa019903000916010822010201a3019c05000c1001019b0198008202020409000504010202020300220101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block4 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨89,2,false⟩],91,3⟩ : Box) :=
  MK (.nil) 27 319 0x2026a6800820600065f0108ad01ee04000901d4019301bc008209810700050801098002000b64011b01e20103da01e604001801e2010802e1017b01000c01e601070000000195020008000448019401001b0186010a01011201b9019d01b40300050f01080184018d7802000c01aa0108ec01de04000902c6019c01b1030004430114250105ad020005080105ac04020005001108010b01b101fe01d7008205001a01fe01077b01837602000a7c010774010801010a0194018801aa03000c0e017b7402000512010a1601f501a703000516010e4801cb01a10300114801b701b900820500074e019b018f030004280100800202060500040e018401b4008205000501010d1601018c018b040004260105010005040112060106140101af01a6040004080101a601a20082060004040102020203002a010100020204000500 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block5 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨83,1,false⟩],103,3⟩ : Box) :=
  MK (.nil) 28 330 0x2020202098601f508000d01ba019901bd00820c9907000508010c980402000500090801175b01062801930401030004200103d401ec04000d02d1011b3d017c740200056701937c0200190280010c0101124701db01ea03000d47018401b60300141d0175720200040701018879030016410108c601e604000d01f3019a01b303000a17010b2901807802000a2a010c01c40106cc01de04000d2e01e901ad03001a01840103a201c804000d5601b3019a0082050012080100800202060500041c019501c2008205000b0101162e01d201c303000d018e01a101950300041e010500020011018a01041101a601bd03001d2001fb01bb03001d2001dc01b303000c2001112a01cd01b203000d2a01c001ad0300061a010f3e010201ba01ae0500051001081801b001aa03000618010e140101ae01ab0082020204090009040102020203002a0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block6 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨79,2,true⟩],81,3⟩ : Box) :=
  MK (.nil) 36 373 0x202089f02050005280108e502cb040005080185029f0300061801028f0200050801a102890300050801ce01fd0300050801b8010006019801098d01ee040004080104b401d5040004080103ab01d00400050801e801c9030004080102a901c70400050801fe01be0300050801ea01bc0300050801d201b80300050801c301b403000501d401b601b203000601ec013f01e801bd01f70300090c01c301e60300090c01aa01d30300090c01ab01cb0300090c01ac01c70300090c019f01c00300090c019501bc03000930018101b50300090c01c501a20300090c01b1019d03000901dc01a0019600820500070194019001c10300050801ec01b90300050801da01b70300050801c601b30082020201b801af00820d001f01011c01aa010530010b2c01e801980300082c0116260106010104200101d0018f008206000e4d010a0a01040401070c01b201830300090c01a201810300090b01957e0200060b010202018b7d00820202050a0018010100020202000500 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block7 : CB (⟨[⟨3,6,true⟩,⟨5,3,false⟩,⟨29,2,true⟩,⟨73,1,false⟩],157,3⟩ : Box) :=
  MK (.nil) 24 381 0x202028201c8008208000702af018e01cc03000502b3018401c9008202020700076a01810100042c011c03d9010b018301df04010004000a01aa01cf020103000f01b1011e01ab01063f01f904010004000602ba01060f01d904010300050701cb0100063701ca0402000902b2011502aa01f101c30300046e0107010007400101ef0200062501ee0100042501196b01d10100066b01d001000c6b011d01990108029a01eb010004140107028e01f501c7030004080101ec01c404001a01a80101d50200066701d4040200040009018b013dcba5cfc5febaeb31aeeeca91b7fd07c1ddb1be9501b3eb838f1eab87499f0503080000240006710101c50203000775011a6f01057101cf020200051c01ce0402000005000f01b901082a01dc01be0082050012080100800202060500052c01070100040101043401c7040103001301010e2601da01c103000d2601cc01bc008205000f32010201c901bd05000c100101bd01b8008206000e0c010501000904010202020300120101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block8 : CB (⟨[⟨3,6,true⟩,⟨5,4,false⟩,⟨29,2,true⟩,⟨73,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box) :=
  MK (.nil) 37 378 0x20201890187060004080108e001eb008206000601f501099901f0040004080105a401ed04002201ed01048d0200052101048c040204000703bb01cf01000639010803a70103a302000601cc01a201001303cb010e1201cd01000b1201066701ab040103001303970189010006019d01880402000603d301f801eb008205003e03d701020201e701af06002201d30103ed0200060d01ec0100050d01b70100060d01b60100040d01038f0203000501be018e0100061301051d01c10100060c01c001000501d201061101a10100051b01041a018101000601b5018004020004000601ff01f1040103000501a3010201ea01e8008207004202800106e501e4008206000f08011449010a1201c301000612010701000901bc01039504010400040d010701ac01f30100062501f20100133a010a1501af0100061501ae01000d150193020200056d0192040200040009080102020080020206000800050d01f50401000001e702080004460101e6040204003f010100020202000500 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block9 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨73,1,false⟩],113,3⟩ : Box) :=
  MK (.cons y1Block7 (.cons y1Block8 (.nil))) 38 434 0x202020206b1028c08000d01cb019701c4008205001202dc010cfa0281008206000401010c4d010b63018601830082029e8bf3c59abbc51696ed91c1848f189aa6d98ebf07a187a8f702bfdae308b0cf019105082a0004120107000000018302010800060101053401123001e001e603000d5001d001a90300055001c40100041801000100114a01049a01de04000c2001102a01039901db04000c2a0101aa01a00400041a01040002000b16010601e801cb01d003000d1001ad01c9030004140105010004040108039501a701cd0082050007038901b701d10082020202aa01ce008202a70f0006018c01a601000637010b710193040103001b01f001ed0100067201ec01000d01f001db020103000901bd010a01ef012a01ed019d0100060d019c0100050d018b01000608018a0100041f01050101060f01e504010300050701d50100064a01d40100064a0123018e019101c8008202020700050180018f020200057b018e0100040d0101ff0200062501fe04020004001008010a1501dd0100061501dc01000c150101cd020005080101cc04020400042c010080020206050024010105040102020203001a0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block10 : CB (⟨[⟨3,6,true⟩,⟨5,4,true⟩,⟨29,2,true⟩,⟨73,1,false⟩,⟨103,1,false⟩],143,2⟩ : Box) :=
  MK (.nil) 51 386 0x20202b501d7008208000c01cd0124e7020004170110ed0200051a0110ec02000804c2010b9b04010400073d010602fe01ff04010300050701e1010006038a01e00100081e0103e10200060d01e00100040d0103ad02000603a101ac010005150108019201f70100060801f60100097e01d502a6008205002c0101235601054c0119d9040100000e890800050d010e880200040d0109f502000400044c01f40402000005000701010205cd02a2008207001a01010959010b1a0113d50409eb0500051a0109ea0200081a0106019f010c850406850500051d01068204030400061d01000008ef0400052e0108ee0404b902010700045601b7040403001d018b010404010446010b01d30105a1020005080105a002000b1b0107350104a3020005080104a20200163501070100050101051301b90100057701056901038d0200050801038c0200252d01df0100062d01de0402000400180801091f0102af020300050a01ae04020000050004080102a704010000020200800202060d005e0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block11 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨73,1,false⟩],103,3⟩ : Box) :=
  MK (.cons y1Block9 (.cons y1Block10 (.nil))) 41 384 0x2020193019606000408011cdd02ab0082060006028c0109bb02b3040004080106da02af008206000602960156db0200050d0156da0200040d0116f10200050d0116f00200040d010dcd02000508010dcc040204001a5b010501cb01cf01000b12010603c70191010014270103ff020300050a01fe040200047901042801c30402000a01f7011b01cb01038802ab008206002b01011a01fa010601f401050e01018b020006038601052501c3040100040007018f010501a101b10201000400061d01044f0197010006019301960100150193011a3e011301db0107000000019502010800061a01154f01180c010d1901019302000508010192040204000c74010601001601010a018001c6029f03000d0180019f01cf008205000a34010db602930082060014440104200101900187008206000501010b0801008002020605000622011001010504010b12010206a7029800820700071801041401a801cc0300121801020201a2018600820202040b00070401050002020205000a0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block12 : CB (⟨[⟨3,6,true⟩,⟨5,4,true⟩,⟨29,2,true⟩,⟨73,1,false⟩,⟨97,1,false⟩],157,2⟩ : Box) :=
  MK (.nil) 54 411 0x20202b701e500824cc10a000520014cc00426a705000501ea0126a002000c02ab010812010b830200101c01059f040104000702e3010504ca0107010106039f01e101000a5801039d02c2008206002801011e43012af50401040008130109f5020005080109f40402000006000501010206aa02be008207001201010c01b6010190890448850600057301488404030005000759011b9b02000501b3011b9a045ff79fea93dbef04bab7fcc191b30edfa19bbed30987c49089039681dd06f6ff1aaf610f090a032a000432010dcd040404001e320106420108df0404b302010700043801af040303002153010f1801051b01d504010300067b01020202000801e80104870200050801048602001b33010f5a0103bb020005080103ba04020005001808010a2701f10100062d01f004020300075c01085a01e501000b5a01044201044401dd020200053f01dc040203000a3f0102addf95f3deadb106f1e7af87ffef059e83c8b9bb01c391999b02bde5c503bec7068f1908250004080107000000040004080102bd04010000020200800202060d00640101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block13 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨73,1,false⟩,⟨97,1,false⟩],99,2⟩ : Box) :=
  MK (.cons y1Block12 (.nil)) 35 336 0x202018d019a06000408011bcb02c9008206000601da01098f02d20400040801078e02ce008206001c2a010da9020028340105db0401040006720104e902000b03d9011902cc01050801ff01000601890103d802c8008206001701012403d5010603cf01051501056b01f10100064701f00100087c0108500101c70191008202020409000401010c02a601fb04010300062a010d018401eb0100060d01ea0100040d0101dd0200061701dc04020004000701d401051101c70100061101c6040200040005210101a50200064f01a40100084f0113028601227201057c01052b01e70100062b01e60100102b010e01810104200101a3020300055a01a204020300062a01085e011c0190010d3001070a010606010404010202070300060101062e01e101000f2e01182201054001019f0401000500090c0106080100800200040401020206030020010100020202000500 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block14 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨73,1,false⟩],89,3⟩ : Box) :=
  MK (.cons y1Block11 (.cons y1Block13 (.nil))) 28 396 0x2020202078b038c08000d03a101c001f90300041f0137ed02f5008206000f02ef01044c01927800820400062001070002000b04c80108019f01e301000d019f01b70100062701b601001303a401040701c7010006038501c6040203000b02d801a1019b008205001a01010a41010502e701eecf92f3d3dca501c4e68dbe889108e5e3f7e51b91cbcf1996e320ed018709050321000951010501f501a501001d5501d18ebdcd97daa107a9acfbaccfab0bdbd4faf7ab09a0ffe99904d7ced503faf10db75103010a2600040c0107010006010106019801bf040103001101c5011e01f9012601eb0105440106fc02b800820600072801042401b101dc0300040e01065901478a02aa008206001201b101052d01db04010000050007010102019c018c008207000c720106018a0101d3020005080101d204020400094401113c010199020283c7a1d39f9f09d5a3eddeb118aaccabc5178bb8a55286a701f18d04fb0f05010a0301970203002b000908010202008002020607001a0101070401050002020205000a0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block15 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩],73,4⟩ : Box) :=
  MK (.cons y1Block3 (.cons y1Block4 (.cons y1Block5 (.cons y1Block6 (.cons y1Block14 (.nil)))))) 37 595 0x2026b01ab0500040801158304940082060006100106bb03df04000d4801a3029900820500131e01810198030004200107048f010832010904fc0106e403c804000504930108048301b1028b0082020276a103b800820d000b02f1010803fb01d3018a00820899070005080108980402000500050401083301041201040101051501f501000c01cc0103a1020006018701a004020004001e01bf01ed010004120107010106039301b704010300057b01af01a6008205002001010c2901060100053b010c01b801038302000508010382040204001c300104040102020703000a018401e3040103002102fe01060a01b104010300075001a9040103002a01011101d1010d04850105018c01e2018f0300050801c2018a0300050801aa01840300050801a10181030005080197018003000507018f7e02000502b101877c0200047b011d01ff01067901e702ac03000d7901c001db03001502dd019f7d008201e90600061501e801000415010901d401cd0100060801cc040200064601be018903000a0186010574010470011101e40108f4028804000d01e401b301c9008201a8d7080007018601d60454af020100020254ab04040d00097b011973010689020005080106880200064e01058901fe00820600150101100184018c78020005018401b101810082050008150101a902000400046801a804020004001108010202008002020607000601011160010b120102099d01fa00820700071801041401a401c10300121e010202018475050004070101a07e0082020205080004040105140102020203000d10010202040300100101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block16 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨71,2,true⟩],97,3⟩ : Box) :=
  MK (.nil) 36 298 0x202099b02ea06000b01fc010812010601a8018901000b01b6010c01ae01d8019503000801ae010c01d601061d01070100066a01830202000565018201001c250101b1020300054e01b004020300094e011801aa012401a201066401ef01000b6401045401d40190008205000501010504010b01b601b302c7008205000e02b60101cc018e008200000800092201121a01043c019f0401000400090801020200800202060700180101101801be018b0300151801ad018903000c18010901ae018e0186030004100105010007160109dc01fc0400064001260c01115201e201da0300090c01bf01d303000d1801ae01d403000508019401cd03000d18018f01cf030004080101fa01c90400062201120601060c0101c601c30082060004040102020203003e0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block17 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨71,2,true⟩],73,3⟩ : Box) :=
  MK (.cons y1Block16 (.nil)) 42 390 0x20204e7049506000409010187bb06a7008207000c04b40116e3020005080116e202001c01ef010501cd01cf01000b019201082a01a70100060d01a601000501b2019301000601ec0192040203000701cd018104010004000903870101de01c800820600340101121c01066d010ee50401000500150c01103b010a04a10103ab02000602da01aa01000b76011849010412010a01aa01970100041f01094e0185020200050195018404020300073f01f501001c02fc0101d7020300051a01d601000b01cf01056e01070100074c0101c704010400450101074a0106c5048004000408014fee04bb008206000436010a0101053401b701b500820500247e0107b403f40400077e0109150105c1020300055701c001000c150103f10200066101f004020300197301042a018501ab0300087301206d010202089303b2008202020a00045f0103bf020005080103be040204000a1201000100044401e10401000400130801008002020600020201d701a000820e0013010107040105000202020500100101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block18 : CB (⟨[⟨3,6,true⟩,⟨5,3,false⟩,⟨29,2,true⟩,⟨61,1,false⟩],181,3⟩ : Box) :=
  MK (.nil) 24 332 0x20202d301f506000902c801f201fc03000502bc019101e503000f019a01cb010013019a0106028a01f4008203001701c401c70100060801c60100071b01060d019d01000551018b01000608018a01000802a4010702a001226c01b401ec008205000d1a01ad0100132401064001890401030007028801f90401000005000f78010b01012101ec01f301d903000d10019701e403001101ec01a101eb00820500073601b801f2030004080101e901d704001164010412018701ea008205000f018001041d01850100061501840100040d0101f5020300053a01f404020300063a011746018b01e300820500080801020200800202060700061201f30401000400052c01070100040101045e01e5040103001301010e2601dd01d203000d10018001e00300101601051401df008202020506000b120101ec01e600820007000904010202020300120101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block19 : CB (⟨[⟨3,6,true⟩,⟨5,3,false⟩,⟨29,2,true⟩,⟨61,1,false⟩],163,3⟩ : Box) :=
  MK (.cons y1Block18 (.nil)) 36 358 0x20204f104000470010601920105e602910400040801038101fe04001a028e01051501e301000c038601039f0200065b019e010015029701df0100060801de040200065001c202880082050021010109039601070c01d90100050c0106019b01970100040e01091c01d9040103000701f201bd0100041201070101060186019f04010004000502d0013c028a01049401ff0082060018019a010602e10103a5020005080103a402000d1501f10100062301f004020300115a01043a01043c01bd020200053701bc040200000187bbb381dd808303b19899dba2a907b687c485bb10b487ac9d0aeacdad24a1d703e92d082a00040801070100087001a504010004001908010202008002020607000646018b04010300043e010601003a01010e2601e201f803000c100103bf01fa0400132601bf01f003000d1001fb01f403000e260104010102a701e804000d1001da01ee0082020205080005040102020203000e0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block20 : CB (⟨[⟨3,6,true⟩,⟨5,4,false⟩,⟨29,2,true⟩,⟨61,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box) :=
  MK (.nil) 41 318 0x20206b40291008208000601a0010889029a0082020203a9028800820e0005019b01ab040103001a02e20104a1020006018601a001000c02bd01057c01cb040103001302ab01ff0100060801fe0100074701dc0290008205002a03c901020201ae01a9008206910a0005080106900200061f01081d01049304010400050701c301000601d301c20100072d01061f01f70401030007038101d704010000020600081401b50100060801b40100047b010701010201004601010523019b028700820202070800053701020202000c01bf01058b0200050801058a02001e6a010700000003d30600061501d201000c15010393020005080103920200152a01d70100060d01d60100050d01bb0100062d01ba04020004001808010a15019d020200055a019c040200040009080102020080020206070042010100020202000500 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block21 : CB (⟨[⟨3,6,true⟩,⟨5,4,false⟩,⟨29,2,true⟩,⟨61,1,false⟩,⟨151,1,false⟩],153,2⟩ : Box) :=
  MK (.nil) 45 346 0x2020acf029a008208000601bf01099f02a50082020203de02920c000601b7010ab902000901b701fb040103001b039301f70100061501f604020004000a02fe0187010006018d018601001402d90103a70200067c01a6010009039801fd0100075601f2029a0082050032048301020201c301b000820800040a0109f1040104000701b601d101000934010601f101e50100040c01070e01fb01000818010501f1019f0401030007028e01f70100111201cd01000412010701010601e001a1040103000501d8019b0298008205004c0101051301dd02900082050006130107b502000400044801b40100081301000006890400050801068802001c01990104910200050801049002000e74010701000901d00103bf0200152701f70100063d01f6040203000701a901d5040103000933011b2b01057b01b3020200057601b204020004001908010202008002020607004e010100020202000500 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block22 : CB (⟨[⟨3,6,true⟩,⟨5,4,true⟩,⟨29,2,true⟩,⟨61,1,false⟩,⟨127,1,false⟩],163,2⟩ : Box) :=
  MK (.nil) 55 379 0x20201fb01d1008208000701fb0104070193010005080114920200044b01060e010adb0200040e01081c0106d7040104000702b701bf01000c12010502e001b904010300053101052e0103c50200060d01c40100040d0103b50200060801b4040200060701a70202000502e101a604020000050004010102fa02d3008206004701010d0190013bff02c8008201ab83090005580101ab820455c5060005320155c1040404001e01b201064f010bfd04068102010700044501fe040303000e1b01000007ef020500055501ee040203001165010a3d010b3b0105b90200043b010de6cfe3c2d6bf03bab3a584e501ffdb809507c5eacd10ee8123df01f30903010a00220004040106340109320104d102000b32011b2a01070000000400073401ef0401000400180801081c01060a01930100040a010408010387040104000b1501fd0100061501fc01000d1501d90100061b01d801000c1b010202020004180102d1020005080102d004020000020200800202060d00660101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block23 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨61,1,false⟩],127,3⟩ : Box) :=
  MK (.cons y1Block19 (.cons y1Block20 (.cons y1Block21 (.cons y1Block22 (.nil))))) 32 322 0x2027c0193050004080118ab02d6008206000601c10109d202e604000502bb01e502c6030011039b010501950116d3040104000a15010bb102000508010bb00200142a0106f90200050d0106f80200040d0105d502030005018a01d4040203000902e6011302de0104d302d6008206002d01010601d0010e3201d502bc03000d3201f401cb030004220122c002bb0400173201c402ae03000d3201ee01c20300042201639a02ab0400045c01000100112a0104b402aa04000d2a01e701bf0300041a010401001030010203fe029600820700071a01043e01d101b20300043e010bd30293008206000501c2010d040102020203000a010112018001a80194008205001424010f52010d0801081e010d2e01190c010822010202060300080101091601019901910082020200800202060d000601010504010202050300080101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block24 : CB (⟨[⟨3,6,true⟩,⟨5,4,true⟩,⟨29,2,true⟩,⟨61,1,true⟩,⟨103,1,true⟩],271,2⟩ : Box) :=
  MK (.nil) 60 368 0x43f01060280010beb04018fb5f9bdfbd8b704ec9ff291c6bf07e4c39a93e310eb8cf2f307ab8ba90ab2d5079f1d05030a032b00051d01f504030300061d0100000ac904000520010ac80405a502060004560105a404040005000c0290010413010d03a60109cb0200054a0109ca040197f8c8e5e7c68d02d8fdb1b4f09f079cd2c091c1039dd5a3a722fd93249b01b70903010a030100020204e504040032001101e6010795020300050298019401000b018d01052f0106e302000b2f0109150105f3020300051201f20100044b010c780105d502000b78011c7001056c01051301e90100061301e80100041301062d0104d9020300052c01d8040203001c2c010202000300092a0104a302001b6701063f01083d01fb01000d3d018ce3bc8ff8d2e963c9d6c7dcab01cb93daf1a31fe3b0ff39dfcd5be101b71b03010a2200040801070000000400052501eb0401000400110801020200800202060003d1020000020203d004021300710101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block25 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨61,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box) :=
  MK (.cons y1Block24 (.nil)) 35 466 0x2026901a4050004080114d703f100820600062e0107f4048a04000502d701f3039203000c01c10133a103f000820600100291010287028200820600070101021302000602ff011301000502ff011001000603a70110b802000a1b010e9504010400050701bb010005080109ba04020400080c0108e504010005000804f001ad01000703fd018003ea008205000901012f02f30168f703d700820600142a0106520126cd0413a9020100020213a604030e002102e3012404d101050801170187018301ab008202020408000b01ad0103a1020005080103a00200043f010a02d5010702cb010603fe01d9040103000834010701000a4601fd0100054601f30100061101f2010008110101e10200063501e0010004350116019801020202000b029f01c101000502e301b90100060d01b80100040d0101b1020006018f01b0040200050187010601002c01011e2a01f304010004001508010861010901c301bb04010300066b01000001b304000601c701b204020300076c01ab040103002601012946010704010700020300096301074401ed0401000400210c01060801008002000404010202060300060a01b70100040a01050d01af0401000001a902080004320101a8040204002b010100020202000500 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block26 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨61,1,false⟩],101,3⟩ : Box) :=
  MK (.cons y1Block23 (.cons y1Block25 (.nil))) 31 439 0x505d001ef039a03000902fa010501dd01028700820202629603ed0a001102fa01052201049f02001c019101050801910100046f010905b401cd0100060d01cc04020004000e01a40101bb0200060801ba04020006018f01b501ae03001002bd011e02af01062a0103db02001e2a010701000a04c501ff01002504c501c301000601a601c204020300070a01b90401030007048401b101000b0484010d01013302900181038303000d0290018601f800820202378803b10b001102d7010940010b01010602c601b70401030006560101a6008204001801011402d0011f02be0106029401af0401000004a0b5b5a4e4b8bf19bce1f1e1d7972bb3e1da829901b0fed1ebcb1399fbb5088cc30bf51d09050a2d00042c010700000001a702010800210101114601058502fc04000d46018801f300820500131c01a401a3008205000604010401000c330105400104fb02ef00820600072101041d018401eb008202020184ef038700820e001001810101d5020300052c01d40402000005000901010201a8019f0082070016440101c90401000500190801020200800202060001a102010c0017010107040105000202020500100101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block27 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨61,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 31 449 0x8150105bd0200067d01bc040203001b039801b50100060801b4010006370104680101ff01b4008202020409001b01e80106a30200060801a2040203000e01ff0108019501058d0203000501de018c01000437010501ef01a90100071c010b44010801f50103b10200091b01ab0100061b01aa04020004000601da019b010009019d01830100063401820402030008018c01083c0105049301db0100060d01da04020004000a0486011101dd01c501001701dd013501d90105c70200043d010c028701000004cf04000601d901ce040203001a22010548019d04010004001508010d01ba010501930101d30200060d01d20100040d0101c902000602a901c80100060186010462010702bc01bf01000802bc010878013402b8010632010b2e01046d01040f01cb0100060f01ca01000601cd0104ad020005080104ac020028660108aba498cf8fb136afb1aebefb68d7c1a4d939c2ccb73fead550af0191050800002100105c0105670195010005080102940402000500240c010d3e0101cf0200061b01ce0402030005250105040102020700000001c5020900050a01c404020000050004080101bb04010000020200800a000404010202060300320101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block28 : CB (⟨[⟨3,6,true⟩,⟨5,4,true⟩,⟨29,2,true⟩,⟨61,1,true⟩,⟨97,1,true⟩],311,2⟩ : Box) :=
  MK (.nil) 69 254 0xc019f0100000dff04000531010dfe04078b0500057a0106ff04040400097a01134e010ad7020005019a010ad60401a0e09eaaf1dad109ceaabac1f5a90d8c87bec6a50590b5dca302f5b78309b2af15fd7d05030a032b0004240105ab040404000412010801ab010a01a70109f9040581020100020204fc04030e002201dd01084101051501cd0100043f0108590107a7020005080107a6040204001e2a01070100072c0106ab040104001c41010201000701ab01051501d7040103000a150105b70200062b01b601001e2b01070000000581060005080105800402000500490801020200800202060004a1020000020204a00402130001830101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block29 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨61,1,false⟩],89,3⟩ : Box) :=
  MK (.cons y1Block26 (.cons y1Block27 (.cons y1Block28 (.nil)))) 42 602 0x2020efe069c06000504a3018303d103000c1001719005e3008206000703e801047101af01830082020207000412010801b501308702000c120105069b01ed040103001a01ee010501cc01b10100041201070101061f0199040103000703b601870100041d0101f90200061001f80402000005000501010601d301d7040103000501cb01cb01c500820500360101121c010601ff010aa9040104000a3701183b010a04f50103850200050801038402000b5301184b0107200102870203000501d301860100040d0101f70200061301f601000613010700000001e90600062501e8040200040010080109038a0101cd02030005029b01cc01000601ef010601004401010704010501000736016001a9030004080112e804c7008206000623010790049a040004080104d003ab0082020201e4cc04c500820f000902d90107400121d3044ad4beaabccd99ad5dffe3859b99b702d8c6dcafec870487be949ef501c4fe85bb02eee5b501a5957d05030a03013100041801e904030300080c011ac50200040c01020100050d0110db040100000eff08000508010efe040300053a010cf104be008206001e01cc0101809f04a50082070008590177c9020005170177c8043bf50500055f013be40200043a0135f3020005480135f2040187eee9e0c7db8106e7fde79bd6c10aa6f294f8e365d1fec767f8f102dbb502f70f05010a0329000425011af9020012250123a9020005250123a80411db050005250111d40404000500050801020206000202008000000fdf020d000432010fde0407f1020100020207ef04040e001f01010906010202020300080101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block30 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨61,1,true⟩,⟨73,1,false⟩],123,2⟩ : Box) :=
  MK (.nil) 44 476 0x404010433010419015de902000541015de8042ef70500050388012ef40404000006000502f401cb0401000400070386011801db01000005f304000603c201f20402001004a3010a1d01fb0100061d01fa0402000f04c6010503b901a90202000503df01a801001b70010a0495019f0100060495019e01000b4301062401eb04010300113101040c010548010704a701b901000502fc01a30100062d01a204020004001508010d0195018901000603be018801005204aa0125e30200050f0125e20200060388011d8f0200056a011d8e040ecb02010002020ec704040e003202f9010886ffd0f7a6f12291e581b49334faafab8f31deedcf68affb03cae503c5571f0004470111018201059702000508010596040204000a5d010bfe8482eaddf7129bcc81acaf2ca7bb80cd1d80afe71badeb3b9109031d00051f010495e6dcdbbc8907f1bdda90d518b3ccb728a5d919d501b70301081b000501010d220104b70401000500080801083e01090101054101f501002b0189010504010202070300050195010381020005080103800200111901d50100062501d4040203001b2f01a9020200050a01a8010004470104080102930401000500210c01060801008002000404010202060001fd020000020201fc04020f00510101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block31 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨61,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box) :=
  MK (.cons y1Block30 (.nil)) 49 371 0x20210f025ea06000408010a90189c04000408010db6169204000477010e9898278f008207000a04d401020202001702ab01af01000601b301ae0100040d0105fb02000601e201fa0402000005000501d801870100081c01070c01d10100050c010602820191040103000502b801046401d50285008202020408003703b4010fa08d0407d09702010900042801d086040304000601dd012aa504010400081d0106170104110107830200062301820100041701085501000006a3040005080106a20200052501062101041d010d01fd01059d0200050801059c0402000500092d0104c3020005080104c202001e01960107010009400103ad020005080103ac02000b6501042e010214dfb0f092dce906fdbf8a8c8f08c28782c715fd989f16cf8f02b12d03081f000f01c001f5040103001127010601a601c10401000002a90700063101a80402000400180801081901066d018f0202000568018e040203000460010080020206050058010100020202000500 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block32 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨61,1,false⟩],73,3⟩ : Box) :=
  MK (.cons y1Block29 (.cons y1Block31 (.nil))) 46 317 0x20207bb07a3060004090101bacb0dfb050008430143990ca904000d4301f301a60300041e010604010401000504010a25010afc078d040005090192b4098a0082060006100159d708a5008206000703e501046a01d201970082020207001301ee010603b9010c02a001082701ef0100062701ee01000901fb01cf040103000701f101b704010300050b01041f0187010006170186040200060701f1010006028c01f00402000601a8010201e701d6008207003d0101150c01102301000004bb040005080104ba0200130191011344010701bd01cf0100061501ce04020004000449010601a801b5020200050a01b40402030006019901029f02000b2201113501051b01f5040103000c1b010700000001e3060005080101e20402000500090801020200800202060700440101070401050002020205000c0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block33 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩],61,4⟩ : Box) :=
  MK (.cons y1Block15 (.cons y1Block17 (.cons y1Block32 (.nil)))) 53 386 0x4470158da01bfe405000504b501b301ce008205001001bd010bd502000517010bd402000417010501c101bd0100043d0106e30203000501c401e201000a3d0104b9020005080104b8040300060701dd0100060e01dc0100071b010601db0189010005019401e70100060801e6040203000603b2010503ae01c30293008205003c010119550107130108af020005080108ae0200085701061a0106cb0401000500040401042e010e028501c101000b7101193a0103ef0200061501ee01000c150103a7020005080103a604020400142f010701000601a301e5020200050a01e4040203000701a801c70100132a01101a01067e01a70401000400090801020200800202060700520101070401050100040c01095b0104010102dc01bc0400050801ed01b20300050801db01a90300050801a9019e0300040801028601940400050801ea018f0300050801cf018e0300050801bb018a0300050801ab018800820202018c018500820d001701010b1601020202030005040102020403000a0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block34 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨59,2,true⟩],127,3⟩ : Box) :=
  MK (.nil) 38 357 0x20209a2038e060009018001f301d80300041e0146b702f704000501ac010e1601f101d20300131601e601c80300131601e001c503000616010c01c40101d701b804000503ca010c5e01c202bf0300095e01d101b6008222c7070005170122c60411a502010700040d01a30404000011830700050801118204020005000802d601041e01d002b0008205000801010d3401041e019302b3030005340106029401af008203000408010aff04010400040e01098f02a5008206000601b7010a1c0108cd02a80400080c010796029b04000c2a0112420103d402900400040801039902850400131e01fb02840300050801d401fa03000c24010d36019101f60300051801fc01ed0300091801046401fa01ee030004080101e801e6008206000404010606010404010202020300320101143801ba019a00820500180801020200800202060700100101040c01a801970300060c010202019c019300820202050b000c0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block35 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨59,2,true⟩],97,3⟩ : Box) :=
  MK (.cons y1Block34 (.nil)) 36 479 0x20206a704ad06000506e401ae8105ad040005039d010d2201098502001b01c3010601a101f5010004460106010102aa01be04000e0387011e03d401041001065b010887040104000d03b4011903a80122a2fcd6d0df9917b2a7c0ba831bf2fbe0e90f838ce133d0bb25ab01f303081f000503d3010e01b801e701000b52011b01ca01070100051d0101f90200060d01f80100040d0101eb02000602f101ea0402000704e1010702eb01dd01001b0180010602c901c3040103000d01013402e001041601f104a103000408016cf904da0400055601053401068f04010400090187011402ce01c301b703000859011502c801a2049c0300040801498404b9040005028a011a6801b10100060801b0040200063b019b01b4008205000d0101150c010d1d01a902020005019201a80100134a01113a0101d90200061d01d80100041d01051301cd040100040004570100000001c5050005080101c40402000500105801300101083e01e50492030004080163b604840400053e010b0801008002020605000416019201ae008205000661010e280107fe048d040004080173f203ef0400040c01020100041001dd01ab0300061c010a180108a103ed040004080101fb01f304000a1001020201f101a70082020205000202020f00140101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block36 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨59,2,true⟩],73,3⟩ : Box) :=
  MK (.cons y1Block35 (.nil)) 51 388 0x7019901060193010d02ae010fdd0200080a010a01000504c3010502a201fb0401000005000603ef0104f70200060801f60402000607018701000601c401860402030006470103a70203000501cd01a60402000601f401fd029a008205003002fa01134c010b10010bbb020004100105140106039a01af0100081401041001064d01060100144d010d23010a04830104b502000603bf01b401000b4901082c01061a01d901001302b9010501d1010387020006029f010701000601c101e50100062d01e40100252d01bf0100062d01be040203001101dd011201cd019702020005620196040203005b01010734012be51889008206000901010205ac01f5008207001b01ba01044c01c104da0300040801548d0d830400055101052e0108b90401000500104701042201f101e400820500196a01043201b804c503000409010183f107e700820202020a0010080109150104bd020005080104bc04020400042401008002020600020203b001d100820e0013010107040105000202020500100101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block37 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨59,2,true⟩,⟨61,1,true⟩],225,2⟩ : Box) :=
  MK (.nil) 67 272 0x708011d2b01000010870400050801108602001b02ce010e610105029e010e7f0108a30200043b010bb08fc3e4eafd0d95a7a688bb1a95f7a49d10f9c7a918a5c929bb04a52d05010a0022000820010c2201d101000b2201040401040e010901010501fd018d01000b2201053e010b0101061201d7010010120105b704010005000e3e01ed010006140102020200040101073401d901000b3401182c01060a018d040103000677010481040104001a250103db020300055201da040200040010080109420104b7fae3959aceb908b1e8c7af999f0c8faba3e4a101f48eff8f03bf9e9101d38f15b902b13d030a280004080107000000040004080103bb04010000020200800202060d007e0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block38 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨53,2,true⟩],127,3⟩ : Box) :=
  MK (.nil) 50 422 0x20206f4049d06000408013ccd04d004000d19019c04950300054901c88304a904000d1801d304890300040801738e03fa04000618010701c101e10486030004080162a403ed04000d19019303d9030005490180af03b904000d1801a003cf030004080134b003b104000d1801a50302000501a201359e039a04000d1901b803a10300051901af95038804000619010725019e0394030004090101e3c602fd050018460108b202f20400080c010fee02de0400121e0107d102dc040004080107ef02ca04001e2a0103e902b6040004080103a902a804000630011206010d1e01e502a70300050801c2029a008205000404010406010607010501010201005a0101053c01a401b5008205000708011848010514010b6201df0100061c010b01b401d304010300074601c90401000400110801020200800202060700220101086401fa01b10300090c01e101ac0300090c01c701ab0300090c01b301a400820202050800043401a801a3008201f6edf8fef3dbb1059490d2f4aab704d1dbcddef37fbfa2cd01bbc9fb5bff5701082700040801070100050b01020201a7040106001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block39 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨53,2,true⟩],101,3⟩ : Box) :=
  MK (.cons y1Block38 (.nil)) 39 371 0x202038704df060004080162850bb204000e03ca0106eb02000400047c01ea04020300051201d301df03000650010e03c10107048501c404d903000408016df70a800400080383010b4001064a01eb0100044a0107010102039101da008207001201010a28010c24010818010702c701bb01000b7e011876010a1501f70100061501f6040203000b3901d70100065901d601000459012ecafaf490fd911bc88b8bdca32597e8dcb743bba7c776d1df02e78d16a5671b010a220004080107010008019201bd0401030009250112019b018b020200056d018a01000c150101f5020005080101f40402000500106901400101083f01b104ce0300053f01829908910400053f010b080100800202060500041a01cb01d10300043101122f0104dd04c80400052f018b8207bc0400052f0104160102049501ce00820000000a0005040104250106150105ae04be04000409010199a606bd00820700041001020203c601c70082020205000202020f00100101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block40 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨53,2,true⟩,⟨73,1,false⟩],189,2⟩ : Box) :=
  MK (.nil) 61 298 0x613010bd302000508010bd20200047b010901010207e30385008207001c01010e220106019c0130850418870201000202188204030e001e2b010000099104000508010990020023330107380106c9020005080106c802000b01d4011b01cc0102020003000a2401df04010300071a01c301000b1a0106560107540104ab02000b1201064201e101000d420188ee89c2879d8308fff89a8fc49534cdcb99ac8f459f9ccbc502dd8cc5a51792cf03dd511b25000a018101051b01d3040103000c2801046a0103b10200060d01b00100040d0103a7020005080103a604020005001a08010200800202060002f0a3fdc6fed39905a2e9a8f7ec8d01bd9ea0a9ad03a9d6a1bf03ee99eb05b4f7019f1b03010a2e00040801070100050b01020202ff040106006f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block41 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨53,2,true⟩],67,3⟩ : Box) :=
  MK (.cons y1Block39 (.cons y1Block40 (.nil))) 52 273 0x20202000e3b010701b301aacc03a504000d34010802ff0108048a011320015e8d02c30400047e010501000c0c010822010b3001249702a500820600143c010492199f0400041e0116019a01089e028604000b54010704010501000502fa01020201fb04eb060004080148b7109300820202020900053e010ad702000c460105010106018d01fb04010300056001c101e900820500140101061001063a0109ab0200260189010616010d1801e10401000400053d010a01d501050d01ad010004370103870200050801038604020005001c3a010a019101bb0401000400200801091b0102020700000001ef080005080101ee04020400044e01008002020605002c01011b1e0102020203001a0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block42 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨53,2,true⟩,⟨61,1,true⟩],433,2⟩ : Box) :=
  MK (.nil) 86 212 0x40801159702002001d8010ff904010005003808011d01ea010a01000620010a010005200109b70200061301b601000a3801099b0200050801099a040204001a350108b9020300051001b80402030006320106300108a302001b6c01060e01047001056201050d01cb0100043c0107bd0200061d01bc010014620107950200050801079404020005000e4d01fb01000b4d01144501062701db010004270106c9020300051a01c804020300121a01000100042001ad04010004001308010080020206000202068105eb00820e0001a30101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block43 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩],53,4⟩ : Box) :=
  MK (.cons y1Block33 (.cons y1Block36 (.cons y1Block37 (.cons y1Block41 (.cons y1Block42 (.nil)))))) 40 613 0x20202a402f70600053001e502f103000503aa01eb02e00300050801a702d603000503aa01d102d103000508019a0202000601c6019c02a000820500050e019f01e703000a0e0105e001d8008206000a04a20103b701c60400050382019f01b40300050801f701b10300050801df01ac0300050801c5010007039001b101a3030007039801a201000a03a0013c0398010b04af01060585010b04a1015fa608bb04000422010501000a06010f02e60174b106bd008206000f0801091f0130eb020005290130ea0418c1050005290118b502000c290102020200081f0119e302000502a00119e2040cf905000502a0010cf102000603e901008002020605002a01ce010c03d3010703cf01038b02aa0400050801e1029c0300053601fc029403000508019a029003000508019801f1030004080104be01e10400050a010204a501bc0082070006018601048501b50400050801e801b20300040801039801ad040004080102d401aa0400050801ec01a60300050801b801990300050801a7019700820202019b019300820d003201010d01910107018b010a1c01238f0411cb050005650111c704030400061f01086d010bbf040100000aa508000508010aa4040200050005520109ac03ca008206001f01010d019a0132f90419c702060004640119bc04030400090101050e01050f01096401040101020100055001060049fb02050004390149fa0447b9ae9bed92f5b157ad8f8feba2eb26a2cfa7d48b30c2ecefcb2c96e89b4c90d701bad7049309030a030100020224fd04043500040e0115f002aa00820600050101070401050002020205000a01010504010202040300060101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block44 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨47,1,false⟩],127,3⟩ : Box) :=
  MK (.nil) 40 497 0x20206a301e80600040801088501e904000905fd011901900164abe4dbb1f28b01d99aa6f2caa70fd8fbe4b08721fec38bed41d7b1b53ad5ef01a6ab02850f050a2800051801103601eb04010300052201061e010c1c01b50100041c010702e401045e010b01c801038d040104001b02e901c10100061501c001000d1501a10100062301a001001602af0107010004700181010006028c01800402000701f10101f102000602ba01f001000b01fb012802b20126029201081801f301e203000508018701e30300101c0103ed01d90400051c01f701da0300111c01ff01d70300040801038501d80400111c01ba01cc0300051c01be01cd03000d039201041c019c01000708019f01cb00820500043901060101050d019b01000537018b020003000420018a01000b3f0113018b010202070300086901e504010004000a7901d50100067901d401001201e201277b01fa01c60300057b01fc01c60300047301070100040101063701f90100043701196901d90100066901d801000c6901055701c904010300070101205901e401c10300055901e501c2008205000f080109150101cf02000400042c01ce04020300041c01008002020605001401010c1c01d301be0300051c01d401bf0300091c0107180101c3020006080101c401bb008202020509000504010202040300220101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block45 : CB (⟨[⟨3,6,true⟩,⟨5,3,false⟩,⟨29,2,true⟩,⟨47,1,false⟩],229,3⟩ : Box) :=
  MK (.nil) 41 240 0x345a01068d03bb04000c70010bfe03b004000660013010011070010f3001ef01000701ba01f503a203000c300105a3038904000d3001081801c002fa0300050801df039c03000d4001ec03830300063001103c010f4201ff0100072e01b9039503000c100104a102fe0400134201da02f503001142019b02e30300054201ee038003000d4201b202eb0300134201a602e803001142018802df030004080103d702fb0400051001082a019c02e603000516010d5201038002e40400102401039302ef04000d1001e602dc0300111401fe02ec008202020408000504010e0a010606010404010202020300480101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block46 : CB (⟨[⟨3,6,true⟩,⟨5,3,false⟩,⟨29,2,true⟩,⟨47,1,false⟩],151,3⟩ : Box) :=
  MK (.cons y1Block45 (.nil)) 30 276 0x2020abc06800600050801c204b003000d2d0184cb079a0400112d01910502000601d301f404a503000d2d018ca706bb008206000f3101cd05d00300053101a0049b03000d310195b305f204001431010bfd05ac0400053101c1049403000d310199f905cb04001431010c8f040300055e0105dc048b04000d2b019ea705990400172b01f8048203000d2b01a4de04f10400162b0105f003ff04000d4b01a68d04e60400174b019b03f203001d4b019d03ef03000d019501a0c604ab0400176a018d03ea03001d2001aa03e803000c2001112a01c003da03000c2a0178d503ef0400162b0106cc03cd008206000a150101b1d103d2008207000404010c1001050101020402000504010202020300300101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block47 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨47,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box) :=
  MK (.nil) 55 353 0x20202000b0a01080e010f04bb01020206e702a6008208000601d2013eb304010400061a0114df02000602bb010ce802a9008206000801010e6d010602910123df0474c9a6d3f2fbd302f0a2cee1c0b123c9bbebf2d52fbdebb9952a88fb9918cead46810c890f050a030100020211ef0403330008130110d1020005080110d0020008130100000b8f04000508010b8e02000b3501145001044c010902910105fd020005080105fc02000b23010504010a690104df0203000502c201de01001330010701a50103df0200060d01de0100040d0103ab020005080103aa04020400213401040c01020000000400086101f50401000400180801084901063701bf010004370101cfe8c1fdf690bb02a4df81c9b6970285c3f49ca106cbc4c7d90bb8c1cb1da9ef02b71d082500040801070000000400051501b704010300040d0100800202060002b102000a00047001b0040203006101010704010400020202000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block48 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨47,1,false⟩],97,3⟩ : Box) :=
  MK (.cons y1Block44 (.cons y1Block46 (.cons y1Block47 (.nil)))) 60 505 0x20202000c0a010904800110048401cd02c2008205000433010196bb04010006000703d3010e9f02c7008206000b01010b3201488704248d0201000202248304030e001e2801064d010af702000b59011b510105018c01092001059d0203000502d2019c04020004000502bc01060c010d029c01bb04010300222d0103e1020300052a01e004020004001808010d250103890200062501070100041701ff0100062d01fe01000c2d01051b01f3040103000a1b0102020200051901d10100061901d004020005110100800202060500067101cb02000300047401ca040203006501012642010801fb01ec02ae03000408012ae502b20400164201040101081201156c01820297030004080113b0029a04000e2e010b019101bd9801b0ab050004080106ff0291040004080150dc02930400183e010ebd22d2008200070013240107870203000501cb0118b402870400041c010501000410010504010a250105de06c5040005290190a30edc040008290142ed10f0040010290106dd06b80400052901ac9f0c82040008290152820db604001129019b06a6030004090101cecf09c900820700061001648d0ab90400102c0108c006a0040004080103b704c804000c1001699d09e20400091c010718010a9806850400050801ad04b403000c10017f9907c2008202020409000504010202020300260101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block49 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨47,2,true⟩,⟨73,1,true⟩],451,2⟩ : Box) :=
  MK (.nil) 75 266 0x20202000e3b010bab02000508010baa0402000500253e010c01fa0109bd0200135601184601072001088d0200050d01088c0200040d0107cd020300050e01cc01000740010001000501fc01b9040103001b3201f90100060d01f80100040d0106eb0200062501ea01000b5601123101b90100063101b804020300070a01ad0100040a01051d01a301001439010687020005080106860402000500182c01f501000b6001135801020100046501083401dd0100043401039df3eed8d9949f02bba3ded493c502a6dd96aea101bea2c7a90689ab06c91d0308002300072001052301cf04010004000b080100800202060002020700000005bd020000020205bc04021700018b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block50 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨47,1,false⟩],71,3⟩ : Box) :=
  MK (.cons y1Block48 (.cons y1Block49 (.nil))) 44 281 0x20202001e03f60106200103cc03b2040004080168a206e604001103a801044201080e010e10011302ad01048c03ac0400040801748a05e70082060018430132cd020005750132cc0419b3050005140119a6040404000601e00127b70413e30500052c0113db02001b2c010501b40115db040af702010002020aed04030e00092b01153c0100000fc504000508010fc402000f1901000ddf03000508010dde04020005001108010202008002020607004601010f3001145b011d490192039c030005490189b804960400394901043901d20392030005490192a103cb008206000828010c0c010a1c010937011125010202069202f906000409010196f703820082070006040105010007040104000202020500120101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block51 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨43,1,false⟩],173,3⟩ : Box) :=
  MK (.nil) 21 356 0x20202c301e706000b01f3019101000601f30190040203000b02a701f901000b01a0010a029101e10204d69ed3a3ccaf03b0ff89f9c1038b9eb7950786a9e308e3db02851901080301df020325000901011c7001ab01e20082028302038aadfb97eca90792aad29deb27a493ebd535e7c79553cf850789571b03010a0302810203002e0011630101ed02001902a30112029d010415018e01e003000b029d01890100050801028802000801a8010e01ac010701000a01b601ed04010300070101154d0101eb02018899feaa818101ace0899f9b01bd9b85d903cab4c3378703831b0903010a0301e9020327001c790111270105040102020700000001e9020900053001e8040203000d0184011478010c7001f701d9008201db020100000b00182a01095201044001ee01d8008205000708010c10010c0c01071401008002000404010202060300070101040a0101e501d500820007000504010202050300120101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block52 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box) :=
  MK (.nil) 30 417 0x4110101f100820202040003ad0a0005080103ac0402000006001301970106029e01081a01e101000e1a010701000a4601bb01001301d5010501e20102abab9de4d28906b99099c78b1496cca4db06fdf5ff06b9e902851d09081e00090101067d01950100057d018301000601a70182040203000e4e010f01ea013101011134010e1201ad010008120109019a0191010008019a010c700101f50203000502a601f401000601b9010702bf01e5020e9b9a81a583d30383e1cba0a10291aaa08505d3ed9f128aab03b3090308030222002201010d2e01195e01053c01a9040103000f3c01eabaf1e5a0dd0cbfe9b8bac102fff0c3fd03f0cfe3378701870501081c000772018f0100050801028e0402000500090c01060801008002000404010202060009d0bda88fb2ab3dec80b397950181fceca3b36b8194f5218ded1d9d090308000008a3c6c2a6bfe91481eea189e95fd5f4bec101a9f9e9c33eaef73b9103e9572b010a4700080101041f0101f10401000009d5e7dc82afdf25acb3ebe915b7f4b739a7570506001c0005040102020700000001e302010a00270101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block53 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box) :=
  MK (.nil) 33 412 0x202048001f800820202040b000404010834010a01ec01f5040103000701e201db04010004000c0487010c01fb010603d6018101000603d6018001000d1501d50100061d01d404020300132d01a901000601ac01a80100053d010a01b6010c7701196f0101fd02000603f901fc040203003801010a02980105029d019301000b3f01123701c501000602a901c401000b01f8010901d90105028f01a3040103000664010d01e201830204fbb6b280f3e51cf2e3f0d9f767f085c7cb47fcfec94e9ea101f4f30a991d03010a030281270004280101f30206b1aa84e081f51095d7d1eced0e9396ac9b0ae2a6cf01c0c906c95701080301f102032600067a01087e01300294010ec4e0a4afa89d44f5ac81e0a71be2d0c0b759c0f4a13d919f24f706c90f080000002200087d010701bd01038d0200050801038c02000f31011a3e01c10100061901c00100111901a10100063301a001000f4801103c010504010202070000000281080005080102800200061501062a0101f1020005080101f00402000500090c01060801008002000404010202060300300101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block54 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨43,1,true⟩,⟨151,1,false⟩],153,2⟩ : Box) :=
  MK (.nil) 33 334 0x40401111801f504010004000830010c029d01c104010300190192010601ef01081a01e101000b1a010e02d601bb04010300114e010501b3010b02f7019501000501b501830205ab8e8ea5a8a909dc84e7a3ef118bedd3ff70dce102b3f32dad01970f05030a03028102030028000d08011102c901370390015ca0bbeab0bd0287b6fde6d303e7a6b4d70596938512b32b03011a000977010a7f01051901eb0100077d0109670103b9020005080103b802002801e60107ed86d58df19712e6dcc7efe91598aedba128efef8d06f6ff09df0f1c000e4901073f010a4501db01001045016b87a8b6ceaf03edbbe7fae50485cdd38701a7fbe728db510503081b00054201073e01070101062201b7040103001a3d01051b019104010300051b010504010202070000000281080005080102800402000500150c01060801008002000404010202060300360101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block55 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨43,1,false⟩],149,3⟩ : Box) :=
  MK (.cons y1Block51 (.cons y1Block52 (.cons y1Block53 (.cons y1Block54 (.nil))))) 40 463 0x503c601f9010004170105d702000602eb01d604020300075e01ed0100041001050101066501c304010004000504ab0103870283008206001a01010804010602c30102020703000d0101070a01dd0100040a010502b2010503e90103d502000602e501d401001342011202d501ed0100061501ec01000d1501c50100061d01c4040203001327019d01000602a3019c040203000702bd018901001b02bd012702db012103ed010803e901aa028000820202040800056b01000005970205000503ce019604020300052001e5a9fb9ca2b518e3f3808356e3dacd01daafd732fd1916000601dd010d400104bf0200060d01be0100040d01049d0200050801049c04020400060e01052501e50100045c010c46010c7c0103ab020005080103aa02000e1d01075f01f50202000601ac0104020200112401060a01bf04010300073601a70402001201b9011001a901040e01020702000c52018d0402000a018301410101051d01f401ed008205000708010a1501a1010005080102a0040204000c1401070100045901870201000400090801020200800202060001eb020ba388aac081d131e1b2829ac50194908680cf01abaca2a34998fb57d703010803022d001d01010504010202050300120101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block56 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨43,1,false⟩],131,3⟩ : Box) :=
  MK (.cons y1Block55 (.nil)) 51 527 0x20227dd040005170127dc0402040006780111b70200041d010bbd02000508010bbc02000a03f90105019e018904010300050701e701000603ed01e60100067f010703eb01e3040103000501c501ae02a6008205002c0101194b010b23010ae30401040008130108810200050801088002000e03d30106bb020024049f010502b401a701000b220105029901070100082e010804bf01cf0100132c010604a5018104010300090495010604ad01df04010300212d011d048d011c04aa0154049e010739010ed3020004390109fb0200050d0109fa0200040d0107d70200067801d604020300081f0104e9020005080104e802000565010601e201fd01000469010501010203a0029800820700280101117f0107130107af020300053e01ae010008018901074c01f90100044c0101a789f3b3ed9dd507dfd4fa8dc5df04b8f5a1b3d30188ddd49d01afe9bb3b9101911d08002500080401053601020202001302a40187040103001901930109440103d1020300053f01d001000c66010385c794c1c298cb07e3d190d5fdc308fab9b6a7b93dc4b3e53fa599029ac309891d03010a25000408010701000701b801039104010400122701050d01d50401000002bb0700062d01ba04020004001808010a15019d0100050801029c04020005000908010202008002020607004c01010404010714010e9702940082060006040104010005040102020503000a0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block57 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨43,1,true⟩,⟨127,1,false⟩],141,2⟩ : Box) :=
  MK (.nil) 51 413 0xc3e01065e011097040104000813010ad3020006039501d201000813010000080300065301088a02001b01ac01040801041c011403dc01fb01000847010a029101048b0203000503c1018a01001459010503ca01a904010004000703b301076401ff04010300232d01d50100062d01d404020004001508010d01f901a7010006039001a604020004000603c0019f01000b02b101590101106c01060c010fcd040104000823010ead04079702010700042d019601000423010aad0200052f010aac040204000801860109e90404f702010700047c01f404030300075e01f10401030004540107cd020300054f01cc01002801b8011296ec96e8d2997388a38de9e901b8f4bad6d96b91af910198f7049f090308000000220005040102020703000a010105018f0104e302000f018f01044101020702000501ba0103fb0200062501fa01001c3201039f0200050d01039e0200050d01f7010006018901f604020300373a01cd0401000400240c01041601800100040401020206000400051501a104010000020600071101029b0200000202029a04020b00590101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block58 : CB (⟨[⟨3,6,true⟩,⟨5,3,false⟩,⟨29,2,true⟩,⟨43,1,false⟩],367,3⟩ : Box) :=
  MK (.nil) 36 389 0x202058203d806000501ce019c03890300051601fd03d703000b01ce01e503f103000501b8019703b803000601b801049504010400192b0107028f0103eb0200062501ea010004250119019901cb010006019901ca01000b0199010601d501bd040103002d01010c029901e003d30300051e018f0386030004160104dc03d200820007000803a701b903eb03000501fb01ff03b403001a028f0103e1020300054e01e00402000005001801ea0106918eb4b89ca08b18b5debd97ae930dbae0ada3a903d682a6b503f3b9f1029e932d1d08240004080107010007360103c104010005000801a4011601011e019601ed03b00300131601dd03ad03000516010e6a01c903a903000a6a010714018103c20300051401fe03c103000801860104be03d90400057201ba03a5008205001008010202008002020607001001010d160103ac03a2008206001c0e010f3201b903b4030004080103b703b300820600071e01e603c903001a1e0103ce03c200820007000b0c0105010025040102020203003e0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block59 : CB (⟨[⟨3,6,true⟩,⟨5,3,false⟩,⟨29,2,true⟩,⟨43,1,false⟩],331,3⟩ : Box) :=
  MK (.cons y1Block58 (.nil)) 51 374 0x20206e603fc06000502f101fa039d030004160107f303fa04000a02f1010a96049804000502db018903d70082020207000802b3010601000c03f3011c039e010501af01058b0200050d01058a0200040d0104f90200064701f8010021038f01bd01001302c2010a15019301000615019201000c1501048102000601f6018001001d02f001e301000602cb01e204020004001601ae015d02e20106be03f5040004080103e2039a040004160106f603f3008206000802c00108cf049004000502c601bd03d1008205001708010c01ba01043d01f50100063d01f40100043d010702d601064d01e304010300112b010f3d0104ad020300052201ac01001b3d010501a2010483040104000c1b010700000003f30600062501f2040200040010080109150103d7020005080103d604020400045a01008002020605005201010d1601058e03c80400131601fa03c60300131601db03c303000916010812010204b603be00820202050a000504010202020300160101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block60 : CB (⟨[⟨3,6,true⟩,⟨5,3,false⟩,⟨29,2,true⟩,⟨43,1,false⟩],307,3⟩ : Box) :=
  MK (.cons y1Block59 (.nil)) 66 513 0x20207f9049c06000504b801c403ad03000416010fb6049a0082060009048001d702c703000412011bb004bc00820600051a01dd03f20082050014490109af0402d982a697a1f3ef0eb395bbde948129ab89e0d3fb3ca1c3c0e332a8fbf92c81f710ff2d0f090a030100020204d7040333000c2d010b03eb01e101000a430107af0203000503d801ae01002803e501070e01ff0100070e01062201e701001c22010503b6019701001b03e5010802cc010603bb01dd04010004000a2501c70100062501c601001d03e301a101000603be01a001000b02a1011d02d70103fb02000b02d7010901017a03ff01098303ed04000d03ff01044601d20493030004080104b903a904000416010cb50491008206000803c701139104b2040004080108b703eb008206000c45010a03c2010502a301a70100046d0106fb020005080106fa02000b3e011a01ba01040d01dd0100060d01dc0100040d0105c7020005080105c6040204001f2201fd040103001a3d01051b01c704010300091b010701840104b30200062501b201001c2501048f0200050801048e0402000500190801020200800202060007f392fe98b2e7f70caccac8a7c6bd02beec94a59701e2ded4d701b2e4b301d4df0c9d01912d0f05030c32000478010700000003eb020108006d010104040108120102078d03e600820202050a0005040102020203000e0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block61 : CB (⟨[⟨3,6,true⟩,⟨5,4,true⟩,⟨29,2,true⟩,⟨43,1,true⟩,⟨283,1,true⟩],307,2⟩ : Box) :=
  MK (.nil) 71 253 0xa22010fdd0407f1050005220107ee0200100199010677010dfd04078b050005770106fe02000b7701134b010ad702000501f5010ad60402cacdb6f6a8d0ed13d995fa80e3e919e480ed85cf34ffe1f9fb05e1c4e926e503951b0803280004240105ab0404000006000401010640010a4c0109f9040581020100020204fc04030e002401fa01091201cd0401000400052a01084e0107a502001e260106280106ab02001d0192010501ab01051501d701000c6a0105b70200062b01b601001e2b010700000005810600050801058004020400222a01053501cd0401000400210801020200800202060004a1020000020204a00402130001870101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block62 : CB (⟨[⟨3,6,true⟩,⟨5,4,true⟩,⟨29,2,true⟩,⟨43,1,true⟩,⟨277,1,true⟩],311,2⟩ : Box) :=
  MK (.nil) 72 258 0xe2501109902000501b101109804088f020107000472018c040403000e4201072001f50406810400062001fa04030004000701de010a01dc010b810405c5020100020205c004030e002101d2010b1001089b0401000500074d010501e301ed01001c01920106e1020300052601e001001e4101064701068102000c4701062d0105dd020300052c01dc040203001c2c0102020003000901930105a10200255901c593b589ede19904d0fbd7cdac8707a6ddfbc989069bd0e88f0295b6a301b1b309bf0905030a002700043801083a01e904010004002308010080020206000202070900050101050d01b70401000004a5020000020204a40402100001870101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block63 : CB (⟨[⟨3,6,true⟩,⟨5,4,true⟩,⟨29,2,true⟩,⟨43,1,true⟩,⟨271,1,true⟩],293,2⟩ : Box) :=
  MK (.nil) 77 255 0x81f0116f70200055b0116f6040bbf0500051c010bbb04040005000d02ab0113b10409e1050005220109d80403000f019901065d010dc70406ed0500061d01e304020007770100000cb504000561010cb404069d0500054001069a040404002101e2010420010902b001052101fb0404c1020100020204bd040c00051a0108590108c50200052c0108c40404a3020307001e290107a1020005080107a0040204001b5f010501b701051501b301000c3701068b0200050801068a04020005001e2a01c70100242a01040801058904010005002008010a1501d30100061501d2040200050d0100800202060004b7020000020204b60402110001930101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block64 : CB (⟨[⟨3,6,true⟩,⟨5,4,true⟩,⟨29,2,true⟩,⟨43,1,true⟩,⟨241,1,true⟩],367,2⟩ : Box) :=
  MK (.nil) 80 264 0x12ef020005170112ee0409bd02010700050192010417011101000602a00111880408c50500052f0108c402001c2f010ccf02000501af010cce0406a9050005320106a7040404001c78010824010a9f0405930500052401058f02000e2401050101052c0109b70404df020100020204db0403000f001d01d801089d04010400222d01079b0200050801079a02000b4f0121790106b10200060d01b00100040d0106890200050d0106880200053201fd0100062501fc01001c320105d30200060d01d20100040d0105c90200063701c80100133701112701050d019f040100000599020009000418019804020004000b08010080020206000202058404fe00820e0001970101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block65 : CB (⟨[⟨3,6,true⟩,⟨5,3,false⟩,⟨29,2,true⟩,⟨43,1,false⟩],241,3⟩ : Box) :=
  MK (.cons y1Block60 (.cons y1Block61 (.cons y1Block62 (.cons y1Block63 (.cons y1Block64 (.nil)))))) 27 444 0x20208e204fb06000501fa019503e503000501fa01a8af05c304000c01fa0175cf05ff0082020218d40581008241e9100005028e0141e8042004000602ff0120f4040404000650012dab041604000601fa0116d504030005001908011003e1012202e00118c104e10400131601b104d00300131601b204c103000516010d029e01179304b3040011029e018f04d70300057201b703c9030006029e01fb04e103000d7101ed02dd03000414017af6058d040008590116fc04af04000a710177a3020005710177a2043bd705000571013bd1040404001a01960108f504d104000501ac01c103c40300041801458204d204000d01ad01e602d903000414013da404fc04000801950115fe04a304000a01ad0135eb0200051f0135ea041af90500051f011af50200041f0108018e0112cb02030004260112ca0409a902010700043a01a5040403000b0101176d01159b049b0400056d010b5701099304c7040004080104be03bf040004190101e3c104c5008207000b3201f202d503000414017da404ed00820600061a01149a04970400042401008002020605000a0101040401081201020cf4048600820202050a000504010202020300240101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block66 : CB (⟨[⟨3,6,true⟩,⟨5,4,true⟩,⟨29,2,true⟩,⟨43,1,true⟩,⟨223,1,true⟩],397,2⟩ : Box) :=
  MK (.nil) 75 320 0x43b011ba70402b583dabfebf6c1168ea19bf8b4af41e8fad9908d01e3bc92aaf302c2b1f6bd01eab7cf01fef1511b2c0007019c010dd3040304001e4b0112990409930500051f01098c02000c70010fe50200050188010fe40407f505000501880107f2040404001e01db010cd70402f096e886e1f0d70d9596c0a9889134d4c6c2dbbf3ff4dbe5bf35d9f9d50ad49109890903010a032b0004370106ab040304002237010ab50200053f010ab40405a10500053f01059a04040400095301217a0108e3020300051401e20404b3020100020204b104040d00070a019701000863010881040104001a2f01050d01b7010004370107a7020005080107a604020400113401162401e10401000400061a01d501000b1a010e1201b501000612010080020206000600050801a1040100000202069b05ca00820d00018d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block67 : CB (⟨[⟨3,6,true⟩,⟨5,4,true⟩,⟨29,2,true⟩,⟨43,1,true⟩,⟨211,1,true⟩],401,2⟩ : Box) :=
  MK (.nil) 79 250 0x7080125600120b30410a10500052c011099040304001e01cd0115c9040a04000601e1010a01002901e1010fdd0407f102010700050290010b01ad012101a5010ca102000517010ca00406930500051701069002000417010b9302000517010b920405cf0500061701c901000417010aeb02000501ad010aea0405bd0500052c0105b504040400194001061401e50404f70400061401f204030300063e0109c90404e5020100020204e404030e00113401162401d50401000400061a01c104010300122f01040801088d040104000a150107ef02000400042001ee0402000400130801008002020600020207c5069100820e0001950101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block68 : CB (⟨[⟨3,6,true⟩,⟨5,4,true⟩,⟨29,2,true⟩,⟨43,1,true⟩,⟨193,1,true⟩],479,2⟩ : Box) :=
  MK (.nil) 61 364 0x821010189bb03000554010189ba04440500063c0144dd02001301cb011d780127bd0413e30500054c0113de0200044c011d01000601ea011df2040382dcd0ccf1b0b9049fd7d8a6e3d967ced58ef722f5cdfb0187c7c101f4f304f1090826000501eb010ef9020008018e011bdf040df10500052c010def02002001f30115e7040af70500061701f3010004620114e1020005370114e0040ad105000537010ab002000b0194011901a80110f5020300051401f40408bf0400061401ba040400040005650110ab0408990500056501089502001465010ef3020300053e01f20403c2c99fd28db1e105abdd8586a7c304c0dee6d99506c9faf316e5cf20ed02852d1b010a032700051c01b904040004000d2c010e8d04078b0500052c01078604030005001008010933010417010d8d0406c70500061701c6040300000cc502000900041a01c40406a9020100020206a204040000020200800202060002020c8e07b500821f00710101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block69 : CB (⟨[⟨3,6,true⟩,⟨5,3,false⟩,⟨29,2,true⟩,⟨43,1,false⟩],181,3⟩ : Box) :=
  MK (.cons y1Block65 (.cons y1Block66 (.cons y1Block67 (.cons y1Block68 (.nil))))) 49 628 0x202068805dd06000503bd0197d20adb04000803bd014ba70c03000505dd01198a098004000a05d50103d5970300051b0103d5960401eacd02010900040f01eacb020004190101e0a70204000504d401e0a60470a10500053701709302000b01d1011901830140f702000501830140f60420bd050005140120bb0404040006029b0139a1041cd705000524011cd002000b24010d1c012adb04150400061c0115ad0200041c010c04aa0124e304120400062f0112b102001c04be011ed702000517011ed6040f04000603fb010fab02000417011bdf02000527011bde040df105000527010def040404001203f80118b302030004120118b2040c9f05000502dc010c9904040400045c0116f508ec008206005301010c2901f105ca0300052901ac8c08f90400095e018507db0300105e0106fd05c60400053501b0b608d70400083501599009f20400050195019107c1008205000701010c29018f05bf0300055c0184eb089a00820600072b01dd07920300102b0107a802000602a8017501f803000c10011ad506fd0400050291010c5a018005a70300055a01c704860300055a01c89806fd04000c5a0168dd07de0400055a01e9069800820500041f0101f2b90479a70600056101799c040304001801a10108a80594040004080103f103f8040004190101d48c06a2008207000a7c016fcf06f004000408011ac705cf0082060007300105140160e50430b5050005140130b204030400064a013ee5041fb302010002021fb20403000f001108010202008002020607002001010e16018805bb03001216011a8705b20400131601f505a00300091601081201021989058900820202050a000504010202020300240101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block70 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨43,1,false⟩],127,3⟩ : Box) :=
  MK (.cons y1Block56 (.cons y1Block57 (.cons y1Block69 (.nil)))) 56 623 0x1000c06010c0194010605a3010602f8010504010e47010bc301a4b80500051a010505a1010b2a01eead01919b008207000a1c0123c51fc504000408010bc80cf604001001cd012e981f03000572010add17f204000408010d910ce00400041f0110c89f179105000b3b01083701f5069303000408014ace199c0400083b011bee17b7040004080111840ca20400041f0108ab8d10ee0500123b0103f30684040004080162c312aa0400083b012aae16ff040004080113d60be80400041f011aaad90dbc008207000501010b280104ba05fb040004080170c70fd3040008290115cd0bc404001129019d05ee030005290182d50cfc040008290117b30ac8040009290107250105ea05e104000409010193ae0b970082070006100118da09ab0400043a010501000504010201001c03df010f01b10125f902b10082020204090006029e01e9f50401f4fd060005240101f4fa040305000e23011d9d02000523011d9c040ecf05000523010ece04040400067301044f010419010fcf02000525010fce0407f102010700042c01e7040403000646010ce50401040006110109c5020005080109c4020008110107db0200061401da01000470010a74010001000b49010935018701000e7b015b9eeab3dccbfd29d4c5f296bf0181fb95d99333d2ac8d3b910f0501081d00050101040401046a010b01cb0105b3020005080105b202001464010493020005080104920200064701063001053501d3040103000935011b2d010701000559010395020005080103940402000500180801091f01050d01d5040200041b01cd010005080102cc04020400050e01800202060002c5020109000a080102020200650101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block71 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨113,2,true⟩],165,2⟩ : Box) :=
  MK (.nil) 53 319 0x6460177a5043f9102010002023f8e04030e00050701af010005080113ae04020400061b0109a30200051c0109a202000479010501a3018f010004120107010102010005019f01bb040103000501af01f302e7008205002801011143010f1b010d01000601b4010d9e020010018701062a0108b102001642010701a8010b180105d9040104000501920108018e0107018a0104e704010400232d01ff0100062d01fe0402000400180801094501039f0203000530019e0402000057a59fafe4f0df6892eeffba8758ab81aaa919a69ddb11dfa502951d090823000d3b019101000c3b0101e0edda8eddbcb1048ae4abad8706ee87d6e10ce9c08303f2e513f3570f03010a21000408010700000300051201038502000c1201051501df040103000a150102d9020005080102d804020000020200800202060d00620101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block72 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨43,1,false⟩],107,3⟩ : Box) :=
  MK (.cons y1Block70 (.cons y1Block71 (.nil))) 62 300 0xb0583011304af0116e70200050d0116e60200040d010d8d02000508010d8c0402040009120106018601b301000648010703fd01df038a008205002c02f8010801d401579504010005000f2301128f0200050801128e0200186201000008fd0400053f0108fc04020400067a0106f9040104002235010803ae0105af020006038001ae01000b6c011901a2010602f901048b0200050801048a04020005000e5301f5040103000f2701e301000c270103ab020300051201aa04020300091201061a019f01000e2c0107010009019e01038304010005000501a20107010007018c0102fb04010005001108010202008002020607006a01010754010c0c010a1201121c0179bd02fd008206000604010401000d1a010202000300180e01070401050002020205000a0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block73 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨43,1,true⟩,⟨103,1,true⟩],199,2⟩ : Box) :=
  MK (.nil) 57 338 0x10710100000d8904000517010d880406c702010700045801c4010004480109b30200060f01b201000603c70109970200050192010996040390fb88a8b3b524d9c1dbbdef0294e9b395d709aef0c9ff1598dad70997fd079f018108030100020204cb0404300032660104f5d88fbdeee50d8899e8a98949d98ef3dd0cbbe8b90bdbb5249b02850f05010a2100085d0106cd02000400041001cc0402000400240c010d430159a0ca88eabd4a80cd8af5028ec3978d05aa83df03951b061800080101050d01e10100047e0104c50200061f01c401000f1f010701a00104ad020005080104ac0200111901e30100061901e201000c1901055b01d50100065b01d4040203000d2a01045a01055c01070a01b10100040a01053101a70401000400090c01140801020200800202060003810a000508010380040300050b010700000002fb020000020202fa04020f00670101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block74 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨103,1,false⟩],189,2⟩ : Box) :=
  MK (.cons y1Block73 (.nil)) 69 459 0x20221f703a900820202040b00070199017081020005230170800438890500052301388004040005000d4301189302000543011892040c8d0500050390010c89040404002639010835010bf302000508010bf202000b038e011d0386010801010508018101000703c3010a0101061201c5010010048d01069b040104000507018d02020005038a018c04020300090c01f3010005160106038d01b50100040a0105038301a5010006240106120103e5020004060103db020300051001040e010803c201060188014c04a7013a03ed010801f401789d043c9305000503fc013c8e04030400163701060182010fbd02000801ca010635010aa702000508010aa6020026390102020200080283010795020300053a0194040203001901b00115620105850401000500040401084c01041b01e70100061b01e604020300102d0104cb020005080104ca040204000f2c01f901000e3601070000000400071c01e901000b1c01060a01c304010300073701b90401000400180801091f01038f020300050a018e0402030006018401038704010400097c017301010d2901051d01000031ad02050004120131ac0418db020100020218d60404000002020080140004040102020603000e0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block75 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨101,2,true⟩],199,2⟩ : Box) :=
  MK (.nil) 62 309 0x412017999046c8502010002026c8004030e000e120115910200041201070101055d010901000501eb0105019601cf040100040005029b0107f903bb008206002d01010f43011993020005080119920200084301067e010deb02000b7e011d2b01000008db040005080108da02001b01bb010d480108630105e30200062701e2040203000a01c901051501b901000c4e0105970200050801059602000b1d0109019a0104b1020300051c01b001000e3e01020202000a7d01049d02000c01870103ef0200060d01ee0100040d0103e3020300055b01e204020300096501195d010887e2f4cdc9cc9b218ccd85bdaf8712c78a9ebdf5029dd4f2b962b4d365e501810903010a2500040c01070100050101070a01af0100040a0104080103a70401000500110801020200800202060700740101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block76 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨43,1,true⟩,⟨97,1,false⟩],211,2⟩ : Box) :=
  MK (.nil) 71 432 0xa300133a902002330010b048001108b02001b01cb010f38010a06bb010801000605aa010801000705aa01051f01d30100061f01d201000b1f010b068701078f02000604a5018e01000d3801061d01d90100061d01d804020004001105bb0105b902000604c001b804020004000e3c01ed01000805a60107000200073401d901000b3401152c010904a6018d01000904a60181040103001b2501db0100062501da040203001a04cf0103bd02030005049601bc0402000400018504dc010a039601061d01118db50408c6db0700051b0108c6da0300081a01060285011ead040f9d0500054d010f96040304000d4d0129410100000d9d04000547010d9c0406d502010700041001ce040403001901ce011901b60107bb0200060801ba0402000400041f01042101f70100062101f6010018400106bf02000400041001be0100161f0105a5020300051e01a4040203000a1e01105a01058902000f2001060a01c704010300063a0104b50401000500170c010601001336010701000a1401f1010006140102020200050101062201e701001c220104080103c3040100050011080102020080020206070001800101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block77 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨43,1,true⟩,⟨89,2,true⟩],271,2⟩ : Box) :=
  MK (.nil) 82 222 0x8f8a303000601ba01f8a20404bc95060005150104bc91040405000658015aad042d9702010002022d9604030e000e12013081020010120111eb02001001da010fcf0200102a010612010bcd040104000e4b010adf040104002301ff010b15010889020005080108880402000500052a0108530107db04010400202b0106d5020005080106d402001f01890100000200061201f704010004000e2201d301001c2201040801059904010400222d0104e30200063b01e2040200040023080100800202060002020700000004b3020000020204b20402170001990101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block78 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨43,1,false⟩],85,3⟩ : Box) :=
  MK (.cons y1Block72 (.cons y1Block74 (.cons y1Block75 (.cons y1Block76 (.cons y1Block77 (.nil)))))) 73 298 0xc0481011a03f70159019c03000434016de404f90082000008001b03ec010903aa01408703e8008202020409000925010641017cfd0200057e017cfc043ec905000540013ebe0404000500180801083e011120010f830407c702010700044001c1040303000616010412010801fd010d8302000712018002020604000550010be302000a0c0108a902000a0c0107e70200053801060d01d30100042c0106af020005080106ae0200064201061d0105a902000601d701a804020004000601d701950100081001071f01d50100061f01051d01a70100060c01a6040200040007019e0104930401040005018e0102048403dd008207003201012a2a01270101071a01000100090e010e14010202497900820007000704010501000608011506010202020300100101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block79 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨43,1,false⟩],79,3⟩ : Box) :=
  MK (.cons y1Block78 (.nil)) 87 243 0x20202000c0a01080e011015015601c603000439010e24010b0a01080e010f04ab0102025b01b305000408015cec06d7008202020800132701040701ef010005080128ee02001c250116930200050801169202001c3a010fe102000508010fe002000c15010df502000508010df404020005001d5f010bb904010400222d0109c9020005080109c802000b4901207301050a0108930200040a01050d01d30401000007c1070005080107c002001c320106ff0200060d01fe0100040d0106f102000400042801f004020004001b0801008002020600020206b205b900820e000199010107040105000202020500060101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block80 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨43,1,true⟩,⟨73,1,true⟩],1095,2⟩ : Box) :=
  MK (.nil) 87 185 0xf0801161a01ef04010004001534010f9304010005000e2201e301001b2c01050a010e9904010400072c01ff01001b4001101401077601020202000a62010dcd040104002101d101124201ed0100060d01ec0100040d010ce30200063501e204020004000d019f01072701d901001427010cbf020300050a010552010408010cb5040104001a48010bef0200062301ee01001623010430010bbf02000508010bbe040200050019080102020080020206070001a60101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block81 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨43,1,true⟩,⟨73,1,true⟩],883,2⟩ : Box) :=
  MK (.cons y1Block80 (.nil)) 59 343 0x40401041a010624011f95040fcd05000524010fca02000f240109028a011beb040df705000501ee010df504030005001c029a010901d20118df020005530118de0408f286eae1a18d01a4d287ddefeb08bf88a3b2e10a8ae4a7e701c798d302878509df2b0327000758010caf02001c580116b3020005600116b20408a799c5f3ad850293abecff9ff30deba6f8b28360c7beb5df01c3b3849307d5ccff04e58b12ad0191010a032f000437010b990200130198011101e30114f3020300051c01f2040ad10400061c01b9040400040004440104010105690114c7040aa705000545010aa304030005002008010b25010700000012eb020700052401ea0409bd0400062401b5040403000924010d1c01128d04098b0500051c01098602000c1c0104120111d50408ff020100020208ea04030e00101b0110f1020005080110f004020005000408018002020600020207006f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block82 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨43,1,false⟩],71,3⟩ : Box) :=
  MK (.cons y1Block79 (.cons y1Block81 (.nil))) 54 383 0x202000300080e010a2e010746010640012f01f503000408010f9414d604000439010a8bd213b0050005410107040105010016060107049301020222c1148e060004080149ce12c804000417011998ed12a5008207000803f00124a80d8a0082020209ddbc0d8600820f00044e0107d202000602dd0107d2940403e98b02010900040f01e901000502da010396a1030005019e010396a00401cb9302010900042101cb9004040005001b01e0010196c9044bab06000570014ba404030005000b01c5017d93040785c09dd3dda70199cff7c3aeab04e38cb7b8af07f896bdcd41feff018887028509080327000435013ec902002201a40145a90200053d0145a80422d90500053d0122d402000b3d011f35012eb902000567012eb80417b70500053201179c040404001e32010601ad0125850412c3050005350112c20403000500100801082501051d0100002095020500041201209404108f0201000202108a04040e0004660100800202060500580101070a010202020300060101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block83 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨41,1,false⟩],173,3⟩ : Box) :=
  MK (.nil) 31 333 0x2020481028a06000408010486028b0400111c01c602830300051c01c9028403001001d401038802810400040801038a028204000901d4010702b6010701e101fd040103001303b101050198010501c701af0100062d01ae01000b2d011a01b201930100060183019204020004001102e5012d01ce01d901f80300051c01db01f803001101ce01c701f603000501b201c901f700820500112701a7020200050a01a6040203000653010291040104001101d0011101c0012588fbd296d1b747dcdfa9c7d125d688bacb2fccd79f2af7fd488903b32d0f030a2100040801070000000400057d01fb040103002101010c1c01b801f30300051c01b901f40300101c01029a0200060801029b01f20400041401050100094101080801020201f501ea008201f50a0005080101f404020005000908010202008002020607000c01010d040102020403001c0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block84 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨41,1,false⟩],151,3⟩ : Box) :=
  MK (.cons y1Block83 (.nil)) 54 441 0x20207cd02ab060004080119c202ad008206000a5d0116ab04768882c3f2c6ff13f5e1f088a28d719daae886cf01f1bdaef0bf069bcbad05f2ab12b31d0803010002020b95040331000930011d01a201064b0106c902000c4b0101e0b293ce8b8ab707c99ce591c5f12886f489d755d6e9eb34f3dd488902850903010a0024000404010602d4010b04b8010502d7018d01000b590110018801063701fb04010004000a02e7012402f4010502bd0187040103002302ca01cd01000602ca01cc01000902fb01c301001202fb010702e101bb040103000401015d02f8010430018602a0030004080109ec02a10082060017080119250105b7020005080105b6040204000e01b40102020703000e028901b104010300122a0103c30200060d01c20100040d0103950200050801039402000b2d011a2501e50100063101e4040200040018080108230106018601b30100062501b20100042501051b01ab040103000413010080020206000202070900046101a5020200045c0102a4040204005501010b1c0106c20297040004080106d202980400091c010718010585029104000508018e0292008202020508000504010202040300100101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block85 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨41,1,false⟩],127,3⟩ : Box) :=
  MK (.cons y1Block84 (.nil)) 61 371 0x20207b702f006000408012d9502f3008206000e4a011b8b0200055a011b8a04018fa1c5d396e3bb24dfdca986ef14dcae97c932c7c09347b2ef07c51d030803010002020dc504042b001633010601da010add02000801da01000007fb02050005028601fa01001b3b010c63010b01910105f9020005080105f8040204002201d30104b50200061301b40100061301051d019d0100061d019c0100143201048702030005028a0186040203000b2f01c70100062f01c604020300091a01064901084701b901000c4701039b0203000532019a040200000290bcc1acb9838722f3cec6d8fb399480f79f29a9e5c719df876bf908810908250004080107010007019401039104010005001908010202008002020607006c01010c1c01d802e0030004080162da02e30400111c01f102cd030004080160de02cf0400111c01fb02c7030004080147a602c90400091c0107180107da02af0400040801248702b1008202020509000504010202040300100101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block86 : CB (⟨[⟨3,6,true⟩,⟨5,3,false⟩,⟨29,2,true⟩,⟨41,1,false⟩],379,3⟩ : Box) :=
  MK (.nil) 57 200 0x4160116d305a5040012160112f8059f04001216010fbf059604001216010db9058b04001216010bf7058604001216010aa104fc040012160109b304f00400131601da04ee0300121601088e04e40400131601e304e20300131601b204dc0300121601078704d80400131601d204d30300131601aa04cc03001316019804c90300121601068704c70400131601de04c40300131601b104bb03001316019a04b60300121601058504b3008202020409000504011806011804010a06010401010201006a0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block87 : CB (⟨[⟨3,6,true⟩,⟨5,3,false⟩,⟨29,2,true⟩,⟨41,1,false⟩],271,3⟩ : Box) :=
  MK (.cons y1Block86 (.nil)) 37 326 0x20206ab04e60600052c01eb03df03000c100152dd089a0400114201b204df030004080102f603da04000c1001568307f0040012420157f407d70400114201c204d80300054201800302000d02c401588007cb040012420159e507950400114201d404c00300054201950302000d52015bd506d804001301f201d106c90300114201da04bb03000542019e03be03000c10015cbd06c20400126e015ba806b40400112c01e704ab0300052c01a703b203000c10015e99068a0400102c0106e604a6040005018401a903ae03000c10015dfc05fa0400132c01da05e203001216015ed805de04001216015dcf05d50400091601081201025c8705c90500112c01e7048f0300052c01aa039c03000c100129aa05ba0400091c0107180105d0048b040004080103ab039904000c10011cb305af0082020204090005040102020203003e0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block88 : CB (⟨[⟨3,6,true⟩,⟨5,3,false⟩,⟨29,2,true⟩,⟨41,1,false⟩],173,3⟩ : Box) :=
  MK (.cons y1Block87 (.nil)) 36 341 0x2020b941dfd008200000202050d00050401081c0107019c01921dbc0300050380018e17820300101c0126c51da70400040801059b16f10400112801cd05db030004080142ba18bb0400082801179516a404001101c801e605d70300040801479c16c704000828011aa7169504001128019405d00300040801509913cc0400082801209715f8040010280103aa05cc040004080154d112b60400082801238115ea04001128019405b703000408016ae10de60400082801318b1297040010280104ef05a404000408017ad80ba20400080181013bfb0e8504001216013fd70d8e040012160140c10cda040012160143d80bfd0400123f0147c90b88040010290105cf050300050901018ccd098b0082070006100148ea0ae604001216014cca09d9040012160150b20996040012160151f408dc04000916010812010253ab08aa00820202040a0005040102020203003c0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block89 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨41,2,true⟩,⟨103,1,true⟩],283,2⟩ : Box) :=
  MK (.nil) 77 236 0x46e5020005690146e40423c3050005220123b20404040014220114a1040a9105000522010a9002001022010601860111b90408dd02010700047c01dc040303000e440100000c03000629010c0100042901050296010701011102da010bcb02000508010bca0200260280010a6f01070a01c304010300066301089102001c2201052501fb01001c410106970200050801069602000e7701020202000b2801ef01001b280106010105650105b104010400233301054e0104f70200063f01f6040200040021080102020080020206000800050d01c30401000004af020000020204ae0402100001930101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block90 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨41,1,false⟩],101,3⟩ : Box) :=
  MK (.cons y1Block85 (.cons y1Block88 (.cons y1Block89 (.nil)))) 29 219 0x2101af018c03df03000408014fc404d504000d01af01160391010a038301106701a903da030004670164ff04b4008201e58909000502d70101e5880472cd020100020272c404040f00041401008002020605000c01012e3e01db03d10300040801678603ff0400323e0106ee03cd040004080148ce03ea0400323e01079403bf040004080168ce03c5008206000b1e01452201086c010c2201050100311e01050a01063d01050401071e01071a01019e88019ab206000619010501010204000300060d0104cccd4efb0082070004040102020203002e0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block91 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨41,2,true⟩,⟨97,1,true⟩],419,2⟩ : Box) :=
  MK (.nil) 73 267 0x101e010801b7010bd3040104000c2101020202000803ac010acf02000508010ace0402000500216e01098f0200050801098e040200050025390107f102000601ec01f001001b5801144001086d01f30100046d0106c502000613010701b20104510106b7020300054d01b601001c5a0103b9f3fe9ddcb58f05b1879eb38a8b23f1baf1e7378aebd90798df2b9f02851d05030a2300074f01056c0106850200046c0105fb0200062501fa01000b4501113d0105d50200060d01d40100040d0105cd0200061301cc0100061301070100043301c50100063301c40100143301051901ad04010004000d210105a1020005080105a00402000500090801020200800202060700018a0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block92 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨41,1,false⟩],79,3⟩ : Box) :=
  MK (.cons y1Block90 (.cons y1Block91 (.nil))) 43 315 0x34520101cd049d04000408011bab13be04001652010a019c01147e01132001e90490030004080133cc0d9f0400144a010c0a010c34010f20010414019d03fe03000408014c8d07e704000440010501000c1a01046701160e010f02c801020205cf03e8008202025cef05a9008202a6bd130005680102a6bc040193ab070005150101939e0404050006028f0161bb0430e7050005340130dd04030400097c011874010501db0118a1040c910500057d010c90040300050007600115af020005600115ae0401c791eeac84b6f50ca5b9b0c5e6f932dc89c0b7890390dfb3b19d0387e094ef05eab59b08b3a527b302f1030a0331000435010ad702001335010d250100000ee90205000412010ee80407b9020100020207b40404000f000908010202008002020607003c010107040104000202020500100101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block93 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨37,1,false⟩],239,3⟩ : Box) :=
  MK (.nil) 26 387 0x20203ba02b8008208000704f201d1020103002301f301a3010005049e019d0210b1c0dcc888890be080818db52cb1fbe3bb6ad19bab01eae4b102df9b12ad1d08030225000d010117038c01070101061901eb040103000702c201e10402000603b801d9020003000502e901040202000501f501bb021af3b7fdbee4f12febbf87a4df09d3f2de8f04a699571d0501080302b91f000c0187011e01e101039602b704000702f1011108011101cb01a1020103000741019b0205998fc1de818101b6dc9ad0cb09dd84dabb1ff1dae50495bb199302990f03010a03029902032800170101250c010b0182010636019f040103000501ce01050401020207030004200199020103001001010f019001ef02af00820500100801042601072a01162601d802ab0300045a010080020004040102020603000901010d1201c502a7008200060005040106060104040104240102b102010400051201a902010300080101071601af02a20300061601060601040f01020202a4029e00820202050b001e0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block94 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨37,1,false⟩,⟨223,1,false⟩],225,2⟩ : Box) :=
  MK (.nil) 37 322 0x20204c902c8008208000d1201fd0100041201070101060d019d010004280103910200060801900402000607018501000508010384020005018701067b01df04010300057301d701000501d1010f03f5012f01cd010503b701232d01f70100065401f604020004001508010d018c01bf021381ea9b99c19538e8a89aadd901cdff85e7bb02c5fba3fb02a1f7a502c2a708b10905030a03280005028f010b028d01b70202000c019501b1020103002c0101325b0112a8cb86f2c1179bdebdcf01a6e4908f01fe9704ab570901080000001c000a7a01f30401000400240c010d56010bbfb1cdadfbfd2ed5e4a8b8af1fb49b90ed20ac82bb0192b98d758903950f05030a2200051401081601bd0100051601052301070100050101051901b5040103000411010080020005040102060002af020000020202ae04020e00310101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block95 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨37,1,false⟩,⟨211,1,false⟩],213,2⟩ : Box) :=
  MK (.nil) 42 347 0x20205d802d6008208000601de010701000d7c0105cd020005080105cc040204000e120104c90200041201060101072501cd0401030007038301bd04010300050701af0100060c01ae0100051b010674018104010300050701f90100060c01f801000565010601b901e1040103000d01013701fb010a01c40103e10200062d01e00100202d01050284019f0100060284019e04020004001508010801bb0107029401044601dd0100064601dc0100054601d30207fb88f896ec9715d8f3cfd0ab1fc588b2d926e5eae101869b8d04949902d11d05010a0302d102032a00091901064901cb01000601de01ca010008018b013701f801097f01053d01db04010300323d01039b0200050801039a0402000500240c01092f01062b01070100040101062701d90100042701000100041b01d1020200051601d0040203000e160104080102c704010000020200800a000404010202060300380101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block96 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨37,1,false⟩],197,3⟩ : Box) :=
  MK (.cons y1Block93 (.cons y1Block94 (.cons y1Block95 (.nil)))) 44 369 0x2020fdc02eb06000b02d6010d1701059f020300050297019e01000469010c019e0104bd0200242a01052d01e101002403eb01038b0200050801038a040204000502b201041d01ff0100064d01fe040203000a18010b1c01f30100041c010b02f9010427010802f701d101000b02f701065301cb0202000502de01ca040203001c01013601da0109b102e804000501da010c01c601a402c300820500191e01eb0202002301d60118d5a5d8f3a99ab34ad08afbc5fcf508d0e4c188871deeefae8944f3e58921e5b5378701911b010a2800041601070100084401b70100050601b10202000c7601a9020103002b01010b1401048402c1040004140104010004040107019e0103d702be00820600071a01040a01020702000701800102dd040100050018080109360102ad0201000002a70202c3c4fef4fde30999ec82ba8502d5a8ff9103f58adb0d93e506bf0501080302a502032c00042a01008002020605002201010504010202050300180101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block97 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨37,1,true⟩,⟨193,1,false⟩],195,2⟩ : Box) :=
  MK (.nil) 43 333 0x1847010502c701d101000645010702ee01e301000602ee01e201000b67011b28010903c501fb04010004001508010b01c30106039b019b010005039b018f01000615018e01000c1501038302000602b7018201000e01f2010b03a701dd01000d03a701d701000603b101d6040203005503c3011c0187010b01c80105c50200053c0105c40200043c01158dfdeca4fd8701d2e9f3f3a2f32f83a6c2af0194f2e497118bf53b9103b36f05010a23000c02a00104d9020005080104d802003c450103f50200064f01f40402000400240c010c2b01094a01050d01970100044801038b0200050801038a040204000e3b0130ffb1caa0a701f7deedc7ed029a8ea4a503afb2950284a903b3050308001e00061c01063101ff01000c3101041b010202070300041701db020200051201da040203000a120104080102d304010000020200800202060d004e0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block98 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨37,1,false⟩],191,3⟩ : Box) :=
  MK (.cons y1Block96 (.cons y1Block97 (.nil))) 57 330 0x2022b8b02f60082080006038c010503b401e10100163e010803ce010f02b201ef0100061001093401f701002c34010702f0018904010004001108010f01e6010502a2010b2a01a504010004000447010a180197040103001048010502aa018b040103000b1501e50100061b01e404020004000b018b01070100046501dd01000601bc01dc040200040008700150010104040104370100020216f902f2008209000e08010601000d23010b9102000523010b900405cf020100020205c8040400001000040401020200800400043301089702000508010896040204000e1201069304010400085f01071601c30100040a01050c01a901000a0c0104930200050c01060f01cf04010300050701c30100060801c2040200060701a30100060d01a20100040d010399020005080103980402000006000701010201003601011c1e01020202001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block99 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨37,1,true⟩,⟨181,1,true⟩],191,2⟩ : Box) :=
  MK (.nil) 50 334 0x102a01041a010638010caf04069d020107000410019704030300197001060c01b90100040c01073101a50401000018f7dcd48b80e75b99a2e3f79502b182a1b0cb06c3c1f0e301db88c10293a301912509010a00002c000502ca0109650105f3020005080105f20402040032610106de86f2e795a117a69ee3d3cd28f8cfb2890d86858f2d81e154dd03b34b1e000d6d0104db0401000500240c010e4901d90100064901d80100044901048ef8e6c4db8309c1beb1a6931d87ccdb990c97bfa512928513bd1d03081e00080101051901c7040103000f1901b90100061901b80100101901038902000508010388040204000a4101043d0108f896c0a4d19f2bfc8390d9b745bdd5c58750fb8cf101eedbad01a5950a99511b010a23000d2a01ff0100061a01008002020600020208000b1001e704010300040801070100050b01020202e104010600590101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block100 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨37,1,false⟩,⟨181,1,false⟩],183,2⟩ : Box) :=
  MK (.cons y1Block99 (.nil)) 65 387 0x202398e038b008202020a000b02fd010d230115d50200053c0115d4040af705000520010aea040404000602b8010602d6010001000602b401db0406b5020100020206ad04030d000e120108b502000b6201060d01d1010004460105ab0200060801aa04020006070189010005080105880200070f01a70100060801a60402000607019501000602b701940100053801061f01e7040103000702cf01db01000601b60106200103ab0200060d01aa0100040d0103a302000602be01a20402000005000501015303a1011516011302b9010e0288010cff04010400163401000007c1040005080107c0040204000676010601000601c201068402001b370113730104e7020005080104e604020005001808010b3c01074201df010004420104300103cf0200061501ce01000c150103bf0200063701be01000b3701043901074801051b018d040103000a1b010202070000000385080005080103840403000517010080020206000600050d01eb0401000002e5020000020202e404021000610101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block101 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨37,1,false⟩],173,3⟩ : Box) :=
  MK (.cons y1Block98 (.cons y1Block100 (.nil))) 62 462 0x2023afa03a106000604a50113ef87040ac2ef02010002020ac2e3040311000a150116d7020005080116d602001e04980109fb0401000500053e010e0496010703fa01c301002632010b038101d901002403e2010603ac01050d01a30100047301048d02000603de018c04020004000a03f601f90100061901f801000f019d010003bb030006018401ba01000c01840130ad80a994aa8910bf8fc5e1cd05b8b9c8d1149be7cb0efad71cbd250f1d000e3f01af01000d02bf01f0ecc3ec81f2c101d692dab289d902aadab4e6e703e3ea899703aba9ed09bfc121e56f0824000501ee0108039c019104010000038907000602d9018801001c02ac010f03bd016603b1010703ad011d9003900082060004080127c102000c4f010ebf02000508010ebe0200187301061a0107fd0200061a010438010e02d00106ab040104001939011501840104ff020005080104fe0402000500180801091f0103ef020300050a01ee04020300072c01db01000b1201061a01cb01000e1a010701000a1c019701000b1c010425010201000a019801038d0401040009260106018401f50100060d01f40100050d01ed010005080102ec04020400046a010080020206050062010105040102020503000a0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block102 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨37,1,true⟩,⟨163,1,false⟩],193,2⟩ : Box) :=
  MK (.nil) 63 406 0x10270112a3020005360112a20403000701c0010bbb0200253a010551010a010105049601d9040103001901af010f2b01051301a701000a6c010585020006049001840100081b010b04a601e701000604a601e601000851010904aa018d0100151601fd01000e5d01074701d3040103000801cb0103c902000604ba01c801002904ba019b040103000703d5019301000b0382017b04bc010601ec010503a601b4ff04019ac10600053601019abf03001b4f01071d0110e7020005690110e60408bf0500051a0108b304040400061a0106019e010aef0405bd020100020205b704030e002545011501c30107b70203000501c801b60402000400240c010d2b0105970200050801059602000431010701c201063501f501001035010601a40104d9020300051601d801000c6501087901048302000f1e01056d01070100081e01f3040103000c31010601000412010a5101cb0100063d010700000003c1020700052a01c0040200040018080108260106140195010006140102020200060101040801038d04010000020200800202060d00720101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block103 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨37,1,false⟩],163,3⟩ : Box) :=
  MK (.cons y1Block101 (.cons y1Block102 (.nil))) 78 401 0x2023ddd03c20082080004150107d1f90403e8ff020100020203e8fc04031100081201062e01189f02000c5f010a0100067f010a0100057f01098d02000602f8018c01000a1b0108ad04010400050701bb0100060c01ba010005440106038401910100061601050a01b3040103000705b9019b010006028b01072001bf0100060d01be0100040d0104b10200061301b001000a1301048302000602f80182010006130104200103df0200060801de040200060701d102020005038401d004020004000502b7011001017803d0011003c0013bee03b3008206000c01e20139c902001401fe010dcb02000508010dca0200081301000009b7040005080109b602001b33010f5a0106dd020005080106dc02000b3f011b019301042501072301e9010004230104cd020300051601cc040203000c160106180104b302000f4601000100072e01e70100111201d904010004000e3401b50401000400062a01ab0401000400190801020200800202060700050a01038304010400067c0102fd040104007501010504010202050300080101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block104 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨37,1,true⟩,⟨157,1,false⟩],203,2⟩ : Box) :=
  MK (.nil) 65 407 0x28df0200050d0128de0200040d011101000604aa0111c404020400242e010632010a8302000b01a3011d06990109049601a90401000400061901f90100061901f8010010190105cf02000604a701ce0100081b010a03d20104d902000604db01d801001b6301060488018d040103000704c101ff01002904c101c70401000003bf0700062501be01001c04c70103a102000604a201a001000b038401770101081d0121d50200051d0121d40410f102010700041301ea0404000400074d01108b0200054d01108a0408870500054d01088502000f4d01294101000009c504000501870109c40404e5020100020204e204040e0019019b011b018301070101042a018f01000701c601042201090101052101e10401030016210105bb020005080105ba040204000d1e01094301053101c90401000400150c010c330104270104830200050801048204020400073c01086701f504010300093d01183501063d01bf0100043d01062d0103b7020300052a01b6040200040013080100800202060002020202070b00050b010202039904010600770101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block105 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨37,1,true⟩,⟨151,1,true⟩],223,2⟩ : Box) :=
  MK (.nil) 65 268 0x64d0121a902000501aa0121a80410d90500054a0110d4040404000d4a01293e010654010de10406f102010700041001f00403000400240c0110018001121a01cf0100061a01050e010901010501d70189040103000d210109440106cf02000400041001ce0100101f01072501af0100062501ae01001425010202020006220105930200050801059202000e018701060100075e01070a01cf0401030006520104bd04010400095f0119570108a1d1d98883b117b0a9ecd5a70dd4dfe18d2896aadd01c38f0d81570903010a2000040801070000000400050d01f70401000003ed0700062901ec010020290103c9020005080103c804020005001108010202008002020607007a0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block106 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨37,1,false⟩,⟨151,1,false⟩],213,2⟩ : Box) :=
  MK (.cons y1Block105 (.nil)) 75 389 0x2023fc403fa008208000862011abb02000519011aba0403000702fa0114eb04010400050701a9010005080111a8040300060701e101000508010ae0040300060701f5010005080109f40200044501061c01088f0200040a010502f401d9040103000a6101050a019b0401030007039501810401030008130105ad020006039b01ac0100091f01060f01ef04010300050701d70100061301d60100041301071501af01000603d1010502ac0107010102049003f7008207007c01010e01b2010a01a80128f50200232e010901ce010ef302001b01ce010f3e010b1901fb0100061901fa01000619010a250107af020005080107ae02000e52010202000300094c0108460106ef040104000e2e0105c50200061501c401000c150105a7020005080105a604020400092601051001070e01df04010300063b01052d01cb01000b3b0119330104830200050801048204020400050e01062201f701001c2201052501d10401000400110801020200800202060003b5020000020203b40402130001870101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block107 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨37,1,false⟩],149,3⟩ : Box) :=
  MK (.cons y1Block103 (.cons y1Block104 (.cons y1Block106 (.nil)))) 83 400 0x2023fe20485008208000408014cff040104002601e00111fb040104002201b60108e1020300051601e00100062b010e3501088502000c350107bb02000603be01ba01000b350107039b010d02cb01f301000c720105d302000603b801d201000b29010502c7010b029a0181010004370104ed02000603ac01ec04020300093401182c01060a019b0100040a010502f8018f01001c2201052501e50401000400110801020200800202060003c70a00060801c60402000602db01bb03b5008205000180010105018201047e010566013f9903db0082020257c30a0005080157c2040204000e57010ea502000419010cbd02000508010cbc0200041b01063e010b8f04010400050701ff010005080107fe02000a3c0106b9020300050a01b8040203000601fb0106950200041201070101060d01970100041d010585020005080105840200093201061301c704010300082201049b02000608019a0402000607018901000508010488040300050801040e0104080103e904010000020202020a007a010114160102020200130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block108 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨37,1,true⟩,⟨127,1,true⟩],337,2⟩ : Box) :=
  MK (.nil) 73 268 0x40401041a010602a7010fc30407e502010700043f01e1040303002201eb010abf02000525010abe0405a10500052501059f040404001002c20109f50200052f0109f4040581020100020204fa04040e001a2501089d0200050801089c040200050021720107930203000501d3019204020004000f550106df020300052201de01002001d301068d0200233201046e010a3c01c304010300197f0113670102020003000936010583020004360110c0b8aece84f518be98a5a0f1298b8191db0383e8fd04e4ed0d812d1908001f000504010202070300040101062f01e90100042f0104e3020300052201e2040200040011080102020080020206000000020204c704011000018b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block109 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨37,1,true⟩,⟨127,1,false⟩],289,2⟩ : Box) :=
  MK (.cons y1Block108 (.nil)) 87 321 0x33930200050801339202000b01e00106048001ab01000c1f01149102000501b90114900402000006000504d101d701000b34011d2c010bb704010400060399010adf020020220108e502001334010e1201c901000b12010502c301078f040104001a250106b5020005080106b4040200050010080109028601071401e30100041401090101060d019d0401000005830700050d0105820200052001fb0100061301fa01000413010501010204dd0300060d01dc0100040d0104d702000502b00104d60402040001a401010e43010a470124bb0404ff90d2bf90c904a3d2a8a5a105c1dab5a901d18aa305a7811ae501b90108032300042a01129d0200142a010626010412011ca1040e9305000529010e900403000500050c01060401060002020080000011b1020000020211b00408dd020100020208d804041d001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block110 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨37,1,false⟩],127,3⟩ : Box) :=
  MK (.cons y1Block107 (.cons y1Block109 (.nil))) 69 351 0x2023df105e60600057b010185830204000501ec01858202000a130123bb020005080123ba02000a440115bf020005080115be02000431010610011201000a10010515010e99040104000a15010bb502000601fa01b40402000005000b01010209bb05db008207006603cc010c03c0013ec305a90082060004130101b3e90459ff020100020259f404030f000e270141a102000c270113e5020005080113e404020005000d01a001118b02000c59010cb30200050d010cb20200040d010bb702000508010bb602000b5c01192f0108b9020300050a01b804020300060299010887040104001a250106f5020300052201f401001b37010501d201069104010005000a2501eb0100062501ea01000b2501111d0105ad02030005019801ac04020004000b08010080020206000202059704a400820e006901010f34010a0a0102020503000710013ddc04d00082020204090005040102020503000e0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block111 : CB (⟨[⟨3,6,true⟩,⟨5,4,false⟩,⟨29,2,true⟩,⟨37,1,false⟩],751,3⟩ : Box) :=
  MK (.nil) 110 253 0x2020c9c07fd06000822011a990a860400052201a006f203000a22010bf307f7040008280119ed09fd0400041c01088d06ee04001101b2019907de0300082a0115c609d50400041e0107a306db04000a2a0109019c018107c30082050006160110ed09ac0400041c0106d306c70400110188019a07b00300041c010e9f098e04000c1c01051801d807a20300051801e108f903000c180107c9079f008202020cb908f40c000c10010baf08e104001014010aa808cb040010140109be08b70400112201f608a903000a0e0108df08a604000414010c2e0108aa08990082000008000c0e010e06010a1201080c0104080106010102010001d40101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block112 : CB (⟨[⟨3,6,true⟩,⟨5,3,false⟩,⟨29,2,true⟩,⟨37,1,false⟩],577,3⟩ : Box) :=
  MK (.cons y1Block111 (.nil)) 54 324 0x2023bb40a8306000838011db70dc40400042c012fdf08b004001a018401072601b809cd0300092601970ce20300041a011b87088a04000e26013b9e09c10400092601aa0ccd0300041a0118a9088104000e26013aa309b50400093201bd0cb8030004260116ba07f904000832010c0601060c0134f109940400092401d80bff0300041801119607e104000c240128e009800400092801eb0bdd0300041c010fd407d304001070011ace08e50400092201fe0baf03000416010d8007bf04000a220117dd08d40400092601e30b930300041a010ca307b304000e260112d608bd04000828011edf0aed0400041c010ae207a20400072801090192010e9308940400092201f90aab0300041601098c078404000a22010dcd088e008206000616011bbf0aa10082020208ee06ff008200001000040501485e011901010201004f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block113 : CB (⟨[⟨3,6,true⟩,⟨5,3,false⟩,⟨29,2,true⟩,⟨37,1,false⟩],433,3⟩ : Box) :=
  MK (.cons y1Block112 (.nil)) 46 325 0x20201fc03ff060004080131fa0ff2040008730113ec10b30400056701f9970c03001401f401e004dd0300131601de04d80300135d01dd04d003001147018c03f1030004080135960e9304000801810116eb0ffb040005018101a4d60b89040013018101d904c10300131601d504be0300131601d404b90300135501c804ab0300103f0137f90cce040008770119bb0fbb0400057701d4ec0a8e04000577010e1601c7049d0300131601c00495030012160103b9049004000420010501001701870139fc0ba904000829011bcf0ef60400052901f0e109a104001129018f0aea0300092901bb0e0200051d010df7e908f605001029013aff0ad60400083b011ce00ecb0400042f01048ace08e90500043a01063801120601060c013b8e0a92008206000616011dcd0de00082020243ae08ba0082000f000504010202020300520101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block114 : CB (⟨[⟨3,6,true⟩,⟨5,3,false⟩,⟨29,2,true⟩,⟨37,1,false⟩],317,3⟩ : Box) :=
  MK (.cons y1Block113 (.nil)) 39 387 0x20209e117a80600051c01b206c603000a5a010703d3019916e80300061f0107c69a1af40500101f0115af16ce04000503a80102088bc618d10600100195011a8816a40400051c019f05fe0300101c011b89169c0400051c01a305f90300101c011cd3168c0400051c01ad05f10300101c011f8f15f40400056601b605e403001066012292150300052d0106da11e80400041d0107e4e511ea0500102501248c15bf040005028001ab11d50300057901cf8a10fe040010790125fe15a90400051c01d405bd0300101c01278f159b0400051c01d705b60300101c0128c015860400054101dd05ab03000541010c250180140200052d010df311900400041d010ac5d70eb90500107f012bd413c60400051c01e105970300101c012dd012b6040004080103e0058a04000516010e4701e404fa03000547010b310101f1048604000408012ffe118400820600061901129310d00400041f010884dc0ce100820000000a000404010812010203e204e900820202050a000504010202020300420101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block115 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨37,1,false⟩],113,3⟩ : Box) :=
  MK (.cons y1Block110 (.cons y1Block114 (.nil))) 44 263 0x1102c6010b02c20131d609910082060008210101a0a3030005200101a0a20450930201000202509104040f000a150144a5020005080144a404020005001d2a0121970200232a01057201158f04010005001b080100800202060002020fc106ba00820e003f01010646010438011216012b60011276012046011956012b1001041e010501000b3c010501a0011a16010c0601070187010a2c0158927be40400080d0101889d7bac0500070f01044c01e5bd52930400051901084d01dd17d8030004090104ebca2da005000c190105d417c4040004090105abec28af0500051001071b01078717bb00820202020205cbf926ab0082000000140005040102020203004c0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block116 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨37,1,true⟩,⟨103,1,true⟩],911,2⟩ : Box) :=
  MK (.nil) 81 246 0x184f0117d090adafbddb1892d6aeced51cb4dba6df34a0dd951ac3854bb90c890f081f000660010c01a0010db902001b2201062801dd04010300193d010701010515019d01000656010701000543010c8f02000508010c8e02000b2501123901d90100063901d80100106301060101051d01bf01000b01a0010a15019d01000615019c01000c15010b8702000508010b8602000c15010adf0200063f01de01000e3f01070801162d01b10100062d010460010aa9020300051a01a804020004001537010a81040104000a150109ed020300052201ec040200040011080102020080020206000000020209cb04011000019b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block117 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨37,1,true⟩,⟨103,1,true⟩],709,2⟩ : Box) :=
  MK (.cons y1Block116 (.nil)) 56 321 0x1401f1010601f9011ccf0408ddc0f7a2e1d373cdab9e8a8d02c7f6b4fad308f29ef5c93cd9e5b303cc87068f250826000542010ea702000801ea0100001bbf0400054b011bbe0408bab6a38bfcb9019dd19cdcbb9105c4f3818a9f02f3afed8106ffdb8903becd0a9901e103010a032b00043d010ddf020016640114700118d5020005160118d4040cab05000527010caa02000527010511010a480117ef02030004120117ee040bfb05000544010bf7040404001c44010202000000050004040108018c010901880114d7040aaf05000554010aab04030005003808010d500110b504089b0500053401089a0403000500100801082401041401040101061c01b10407df0400061c01d80100101c010f930407cb0500061c01c904030300040a01008002020600000002020ea904079702010002020794040318006b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block118 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨37,1,true⟩,⟨103,1,false⟩],607,2⟩ : Box) :=
  MK (.cons y1Block117 (.nil)) 116 461 0x41c010fe3bf03000e01d60101b7e7045c8106000514015bf30403040006380170c10438a705000504880138a00403040006110148a5020005080148a402000a38012bbf02000518012bbe040204000601b30128f70200040e01087b0122f90200046b0121b1020005080121b002000a13011bbd02000508011bbc0200041d010a010106130114b7020005080114b604020400082e0112ed0200060801ec040200060701c1010005080112c002000a590111a302000e1001108302000e10010f8102000a1a01050a01a90401030006029b010e950200061f01041d010dcb0200060c01ca040200040401050297010da904010000020202020c8209f7008202020cff0a870082180001e10101047701a2a70414d105000601e40114d1930300046a0103bcbb030005300103bcba0401de9f0700052e0101de9d0404050018019b017a81020005019b017a80043d8905000522013d80040400050013320153bf0429e3050005320129df02000b4c011044010b1a0139c1041ceb0500051a011ce00403000500072a010412012fff0418870500052d0117ff04030400092d01082501051d01000026e502050004120126e40413c7020100020213b2040400000202008002020617003c0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block119 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩],1607,2⟩ : Box) :=
  MK (.nil) 71 298 0xf08011702d70111f50200061d01f40100146b0111b1020300053101b00100044e011c94f0c3f5b3ab1097aca9eaa709b299b7e51e81a9ab7ddf04ab2d0905031e000d01bf0111a502001401c90110f30200065701f201000b640118029c01061a01c301000e018201061001051301a904010300084e0110a10200060d01a00100040d0110990200050801109802000c65011e92bcc9debcd913cfb3d781bd19fb82f6a5018de4d8c506b4f78118f2cd13db5103010a002500054701070a01f70401000400065201ef04010300091d010a5b01d90100062301d80100165b01070100042301b50100062301b401000c23010511019304010300063f010f8d02000615018c01000c15010f8702000508010f86040200050011080102020080020206070001860101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block120 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩],1303,2⟩ : Box) :=
  MK (.cons y1Block119 (.nil)) 78 253 0x2020202070500073e011bab040dd90500062401d50100133e01061a01af040d9d0400061a019704030004000b61011a89040d8505000537010d84040304001d029301052b0117df020005350117de040bf302010002020bef0404000f001501af010601bc0116a5040b9302020700226c01051b01c904010004000f019f0115b5020005080115b402000c150114f7020300051201f601000b018a01054d0114cf04010005002808010f750113c5020300050a01c4010004350104080113a504010400092b011323010700000012eb0600062501ea040200040010080109150112a7020005080112a604020000020200800202060d0001960101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block121 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩],1091,2⟩ : Box) :=
  MK (.cons y1Block120 (.nil)) 61 316 0xa0a0107080117470131b502000501910131b4041804000601bd0118da04040005000b2a012ffb041887050005770117fd02001802a1010601f70129ff040dfbb2efbf8f9539ade8bee08974d79b80d50381c9b9fb03eff6870a9a911cbd6f05030a032800042b0114ff02000b01d5010d0188012799020005490127980413d90500052c0113cc02001b4901057e0123b30411db0500061d01d9040303000801cd0122910200052e01229004119b05000541011188040404001c610110250120b70200056f0120b60410a10500052001109b0200066f01046d010a6b011ff30410850500054f010ff904030005002808010943010202070300051e011c850203000412011c84040e890500051c010e8204040400040a010601010412011bd7040df102010002020deb04030000020200800202061700700101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block122 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,2,true⟩,⟨37,1,false⟩],97,3⟩ : Box) :=
  MK (.cons y1Block115 (.cons y1Block118 (.cons y1Block121 (.nil)))) 46 450 0x1604980121af1cbd04000515019fb02dd804000815010e9c0aee008202020ad4aa100c000503ce010a23010392f903000548010392f80401c9c102010900042301c9bc02001c4601051901aff70457fd050005190157fb04030000019ae50900053601019ae4044db306000535014db202000b350117520169c50203000503d201c40434e9040005250134e202001252015bbf0200052d015bbe042de10500052d012ddf02000b2d010f25014cd102000525014cd00426ad050005250126a8020012250145ab020005250145aa0422d9050005250122d5040400050005080102020603000471018000003ac70500056a013ac6041db105000502a3011da3040404004801011a0187011a7d01160183030004080117d310f2040004350107e2c70bbe0500053d010e01d6010c06010927011dc810c8040004080159c6118404000437011ab5be10d700820700090101071a01000100080e01114b0119740200046b0127a90cf500820600040a01060005f3e9020600052501f3e80402f9ff02010800042101f9f40404040004100169e80891008206000701010504010c0c010a120110180102022b8d0ba700820202040b0007040105000202020500100101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block123 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,4,true⟩],83,4⟩ : Box) :=
  MK (.nil) 31 320 0x2020200057d018901000f1201af018103000f11019f7d02000f1101927c020006110109019e01877902000c02dc011102d201e501c00300050801a901bc03000569018701b60300050801e401b50300050801ca01ad0300050801bd01ac03000502b601ad01a803000c02c6011302bc011f01ca0101997a03000a0d01018276008205000a018c011702c001054c017c710200040e01050002000c120107e401c204000648010806017470008204000808010202008002020607000a01011a5801dd01a503001f01ae011566016f6d0200042201040100040401165601cb01a00300050801b6019d0300050801a901990300077e01970100087e011d7801090601091601043801c4019d03000438010201000842011c3f010704010400020201a801930082020201990191008212000501010504010202020300220101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block124 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,4,true⟩],73,4⟩ : Box) :=
  MK (.cons y1Block123 (.nil)) 39 334 0x412010ef901ad0400091201064f01c301a403000512010a02db01e8019903000c01a00168018503000501a001e702ba03000901a001f8019003000501a001f3018f03000c01a001040401020207030008350119018701a101000b018701127f01207501d4018b03000c75016d01000602cc0115d1029f008206000701ae01c1018a03000502a001be0189008205000f0801090e01019302010400041e01008002020605001601010a1201ac018603000f12019f01840300051201092201018402000601ba0105010007100106d601e404000a18010701010431019101c803000d1001f101c303000c100101dd01be0400055a0107019c01020202002e01011a4e0103e8019704000408010289018f0400050801c401860300050801b001820300050801a001810300050701947e00820202018a7c00820b000f0101091001020202000202040700080101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block125 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨67,1,false⟩],79,3⟩ : Box) :=
  MK (.nil) 45 302 0x2020cfc05c306000408010ef801c104000e12010abd01b604000e02e90104fe01a904000c01c6015a018b030004080112f7038404000902f401e6019e03000501ba01d8019d03000c01c601041001070100087701b901001b01ce01055d010701000401010901ab011901a30101a1020104002901010a01d7019d019803000c0191015e0187030004080113d002dc04000801ae0101fe0197040004080101f6019600820600070801131c010700000001b302010009001108010202008002020607001c01010a1201d9019203000f1201c4019003000a1201055e019c018d030004100105010007100114e5028804000c1801083601039701e304000d1001d401dd03000d1001ad01d703000d160105130101d601ca008206000404010606010404010202020300500101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block126 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨61,1,false⟩],97,3⟩ : Box) :=
  MK (.nil) 40 334 0x2024403000604f8010f8f049b008206000703dc01ff01b303000501ca01ac01b103000e01ed01000004b904001b2a01073a010740019901002401d30101d102000501dc0105040102020703000a01011103f4013401b60103e401ab04000c01b6014e018d030004080110c703d104000801d301039901aa04000501c701fe01a8008205001a2401052901f102010004000908011b02c30101b1020004060101ab020104002b01010a1201bd01a303000512010a34019201a1030005120109220101ca019c04000501ee01071001139902c704000b180109370107da029004000c1001059b028704000c1001049501ff04000e1601051201b501ed03000b12010411018c01e300820500040401040501020202020400250101123601a80193030004080101a20191008206001008010202008002020607000f1a0102020194018f00820202050b001c0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block127 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨61,1,false⟩],67,3⟩ : Box) :=
  MK (.cons y1Block126 (.nil)) 51 370 0x506010602d001042401be02af03000502f001d402ad00820500072201050a011dff040104000671010fa1040100000abf08001c03a20105e50202b2d3a993ffcb02cbe09efea303c6b7b6e304c3c7910399ed01b71b0903010a23000c690104cf02001302d5010501012301f501f10201bfdea7b786b902aefef484e90284acfdff04acd78505ecab0395050308030222001901b001045a01bd02a3008205005502cd010566010610010eb1028b04000c02cd0101f906c304000408011184028004000502ad01d701fe0082050004080122ad0403000a4a011d018d01000005a904000512010702aa01050c01c50201000400073201048102001c4b01038702000e1401051901d9010013190105018001970201000400190801020200800202060001ff02010c0055010107180106f506a304000408010e8b01e004000c180109c2068f04000408010dbd01d104000a180102020cb805cd06000408010cf701c10082020205000202020d00160101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block128 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,4,true⟩],59,4⟩ : Box) :=
  MK (.cons y1Block124 (.cons y1Block125 (.cons y1Block127 (.nil)))) 47 370 0x40e010ce603b40400050e01050190010fc702cc04000510010502d40102021194029406000e20010aca01bd04000a0e01049301b304000f048501df01bc0300050801e401b90300050801da01b50300050801d701b40300050801c601ad0300050801bc01ac0300052601ae01a90082050018520101b902000703bf01a8019703000503af019c019303000c03b7013403ad010202040300067d019806a80300052001f001e003000410010500020006029d0108f3069d040005028901fb01d703000408010fee01d6008206001c2401000004d704000b3b011933010801a401072a0102bd0200050601a701001332010b22010700000001fb06000c0e0101e70201000500090801020200800202060700460101041e010b018001145c020004080110a701c50400071201081f019201940300060e01051201d1018e0300041201020002000701010201b9019c0500050801ab019a0082020201a1019600820d002301010d100102020403000c0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block129 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨47,1,false⟩],109,3⟩ : Box) :=
  MK (.nil) 69 401 0x20217068b0500051801af029203000c180101d2050300054e0112c4028604000501c4010702de0105ae05d20400080c01069205c604000e2a0108e405960400090c019305890300080c0109c704fd0400061201070101020aa404a20082070006028a010ac103fa0400050801d203f40300050801b703e70300050801e003e10300050801e20302000502ea010a9803aa0400050801f603a30300050801d5039f030004080109a10399040004080108fa0390040004080107b4038e0400050801fa03810300040801059e02fa0400050801d802f40300050801b302ee03000501c6019302ec0300050801f002e70300050801de02e40300050801bf0202000501b201038e02db0400050801f102d20300050801e902d00082020202e102ce00820d004d0101040401045c012901a001020207f001e90600080c01058001e20400090c01f401da0300080c01038301d80400090c01bd01cd0300080c01029f01cb0400090c01fc01c60300090c01e601c20300090c01d401bf0300060c01020201c401bb00820202040b002c0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block130 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,4,true⟩],47,4⟩ : Box) :=
  MK (.cons y1Block128 (.cons y1Block129 (.nil))) 49 350 0x20210d429aa008208000e69010183c6198b0082070012340106d105d404000e340106100109b905c004001866010ad205b60400181c010d9a048604000e1c010a10010ec703c004000e2e01109102fc0400192e01ad02c303000f2e01a602b00300061c010876010a100111f002a70400061201086a01119a02980400043a01040100045c012d02b60107d105ad04000532019e05a1008205000410010cea03ea0400081001000002020fbc02fa08000e26010a6b020004080109e901e804000a0e01139b01d90400041201020002000701010201c301d10500050801c701ce0300070801c90100050801d001c80300050801d601c10300050801d301c00300050801d201bc0300050801ca01b90300052e01bf01b60082050020760102a201b50400050801f901b10300050801e101ac0300050801c601ab0300050801b201a40082020201a801a300820d004501010504010202040300080101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block131 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨43,1,false⟩],151,3⟩ : Box) :=
  MK (.nil) 30 312 0x20205a9028006000501ae01f701f1008203f50201000a0005220103c102001330010e01af01e101000d0e01bb01001501a1019501000506018301000e730101fb01f004000a0199012c019101048001f800820202039a01ea00820e000a01a901122801c501000f12010002a50300041601115e0183010004060101f30200077e01ee01e903000a7e0124760103ad01f1040004080102e201e3040009019a011301a0010a0195010a018201096c01f50201030005018c01e601e200820500210101040c01bb01e00300090c019701db0300090c018501d60300084a01028f01e000820600054201d501000a4a0101eb0201000500090801073401100101040c01dd01ce00820500042a01020201ef01d8060004080101d501cd0082020200800a0004040102020603000b0e010202050300220101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block132 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨43,1,false⟩],127,3⟩ : Box) :=
  MK (.cons y1Block131 (.nil)) 90 355 0x2020ef60d96060004080113ce0cfc040004080119b70cc804000408011ba50bcc00820600052601ae05b40300090c019705a603000901d401e8059a03000a1201050e01a704f803000b6c01ff04e40300081001054e01d404c90300080c0106f104b904001114018804a4030010640107ac04850400080c01079f03ff04000a0e0106e603f904000b0e01f303e503000b0e01d703e103000a1a01058603d30400080c0104e903cf0400081401081e01048f03bb0400080c0103fe03b704000612010701010203c103a800820202020002020d006801014601e00110b802b004000501e001ee029c00820500072201050a010fc3040104000629010aad0401000007f508000b29011221010a0e0104850200131901057201fd02010004001b0801008002020600020202d1029a00820e00430101040c01ff02930300080c0105b302860400090c01f202830300060c010202049a01f400820202050b00120101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block133 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨43,1,false⟩],71,3⟩ : Box) :=
  MK (.cons y1Block132 (.nil)) 43 315 0x4010106190101bd9f10a10082070009060109190103d205f7040004250102818c0bd3008207000c01d7010a100104f8049a04000a1c01042b010a100105d9048004000f03a301b603de030011019f01043f018203e0030005019f01db03b400820500040801248b040104002201e9010e9b020300050197019a0402001501bc0108dc03aa008206002b01f201c6039003000901f2010b01d8010f8a03a4040004080106f103810082060008150142c9020005080142c8040300123f0105019d010e830401000009d10206df80bfadd29106eb9cd0d7bf16d2de9dd142d2afb15cbce112ad570f080302290011260111160106eb02010005000b08010080020206000202059f02fa00820e003101010a1201e602e803000f1201d002dd0300091201040e010206ce02ca0082020205000202020e00260101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block134 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨41,1,false⟩],127,3⟩ : Box) :=
  MK (.nil) 92 542 0x44a010cff0200050190018b0c02000542010e970c03000570010fd60c03000504bc0113f10c03000501980117860b03000505a40119a00aef0400040c01050e018105870300070e01040d01f504f30082050007039c010203a304e905000501e801f204d70300050801af0402000601c801b804c20300050801c404bf0300050801d104ba0300050801df04b303000601800104b102000508018504a603000508018f049f03000508019b049903000508019f04930300050801aa04910300050801b0048b030006100104870200050801af04860300050801b403fd0300050801c203f10300050801bd03ee0300050801b803ec0300050801c403e90300050801a603df0300040801058703da0400050801f003d40300050801e603d20300050801d503d00300050801be03cc0300050801a803c703000508019703c303000501ec018903bf0300050801fc03bd0300050801ea03ba0300050801db03b50300050801cd03b30082020203b903af00820d007d010105040102020203002f01fa0102020eee02f10600090c01b002e20300090c01e102ce0300090c01c402c80300090c01b402b00300080c010f9a02ac0400080c0109ed02a10400080c0106d502980400080c01059002920400080c010488028b0400090c01cb02840300080c01038c02820400090c01dd01f90300090c01ca01f70300090c01ba01f40300080c01029c01f30400060c01020201f701ea00820202040b003a0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block135 : CB (⟨[⟨3,6,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨37,1,false⟩],151,3⟩ : Box) :=
  MK (.nil) 45 398 0x2020bb403f90600055d019c02b0008228af020800055a01ae01000b02ce011b5c010ee903ac04001d5c01e603db0300055c019302a403000603aa0128ef0401040006400111c702000b6f011367010ac003970400166701072f01fb03c203000502ce0190029903001201fa0112b702000501850112b604020400063a010bc304010400097b010b730108fe03840082000008001a018501038902930400090c01ee02890300050c01046d01e902800300086d010ca5038c0400056d01cf01fd03000a6d010d9d02000508010d9c04020000060010580107cb0200040601068b020006520105de02db04000c5201114801a901f003000848010bd202f30400050180019d01ee00820500080801020200800202060005d902010c00054001e702c803000e7e01053c018f01e90300080c0101fa01e70400040c010500020205e202d70800051201e402b2030006120104d102c90400041a0103a102a604000e1a01039a02b80082020202bd02990c000412010a010102b202a30400040a01020202a602a000820800530101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block136 : CB (⟨[⟨3,6,true⟩,⟨5,3,false⟩,⟨29,4,true⟩,⟨37,1,true⟩],271,3⟩ : Box) :=
  MK (.nil) 103 421 0x2020de409dc0600050801ca09cf03000501d201e809c603000508018609c203000501aa01f909ad030005019201f40991030005080189098a03000508019f09860300050801b608ff0300050801e20802000501ba0111fc08ab04000508018f07fc0300050801b807f40300050801cc07e40300050801de07cd030004080112d107b1040004080101c303db04000f1201da03cc03000a1201040e0101e903bf0400040e01020002020202119e06960a00050801ec0602000501900110bc06860400050801fb05fd0300050801c605f203000408010f9c05ed04000408010eb805ea04000408010cdf05e504000408010b9305d704000408010ab205ce0400050801e005ca0300040801099905c10400050801e505bd0300040801089505b80400050801de05ad0300040801079d05ab0400050801db059d0300050801b505980300040801069405910400050801fd058d0300050801ef05890300050801e105880300050801c805840300050801b104fe0300050801a204fa03000508019804f703000508018e04f60300040801058004f30082020204f604f000820e0001c70101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block137 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,4,true⟩],37,4⟩ : Box) :=
  MK (.cons y1Block130 (.cons y1Block133 (.cons y1Block134 (.cons y1Block135 (.cons y1Block136 (.nil)))))) 39 403 0x20211c325f60600054001087601aab30fb804000b0387018e03c603000a33010a190103ec05e60400041b0101fc8409dd0500050196010a1201d203ac03000612010902c201ea03a503000512010902cc0103860396040005100108029101d90b8203000501a101ab0adc0300050801ae0ad0030004080106ef0a03000501a10107e10abe0400050801890aad030004080109b90aa804000408010b9c0a8d04000508019309fe03000408010cf009ef0400043a010ddd09e1008206002c7b0109ac059c00820600053b01e9010004170103adbd04c805000702df01040c01b902de0300090c01b202cf0300090c01b002ca0300060c01020203a702b406000438010501000601012901f5012fa327e4008206000e190101eae30cb300820700081c010a100105c205ea04000e2e0108a805d10400182e010b83059a04000e2e010bd004cb04000a1c01044f010a10010cba04ac04000f12018e03fa03000e12010d9603e50400091201040e01020e8703c20082020204000202020e0017010110180102021be328c6008208000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block138 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,6,true⟩],43,4⟩ : Box) :=
  MK (.nil) 31 430 0x2020401b305000407011c01ae0300040701270100067e013f01a503000407014c01a1030004070159019c0300040701630100060185016b01000601f6016d019103000669018e01000503f201018d020004380174018a008205002d01980101b702000407011401b403000407013c01ac03000407014f01a703000407015701a403000407016a019e030004070170019a03000407017b019503000718018f010005080182018c03000610010770018501880300060186010768018801840300120184012301d90100020203000501d3019701970300050801a201920300050801a301900300050801a9018b0300075801870100050801af018303000507019a0100066001917b0200050701897a02000533018177020006650122610101b1018c0400050801b0018a0082050004530101850200065201018102000507019f7d02000507018c0100064a01847502000406017c740200042f01767202000c4a011b4001b37f0200050701ab7c0200050701927800820400042b01730100040601790100052501726f008204000e01010a1701020201807000820202716c00820d00080a0102020200250101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma y1Block139 : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,1,false⟩],31,4⟩ : Box) :=
  MK (.cons y1Block43 (.cons y1Block50 (.cons y1Block82 (.cons y1Block92 (.cons y1Block122 (.cons y1Block137 (.cons y1Block138 (.nil)))))))) 31 284 0x501be0101a802000407011901a1030004070122019e030004070126019c03000407012d01000654012f0198030004070135019503000638018d008203001e6a010701b003000407012301a903000407013201a5030004070142019f0300040701520199030004070158019603000407015b019403000407015e019203000407015c01900082020264018e00820c002301010732011010010b02bb01050601063a010b0a01090e010901900107300113dc74c9008202020509000e4401090e011010010614010e7c010001000a2c0108090106019101076a01095c012118010b53010704010501000504010c0c01070e010e1001053f010404010a110106bff446e900820202040002020200020211001d0101050401020203000400 (by decide +kernel)

theorem target_y1_closed : CB (⟨[⟨3,6,true⟩,⟨5,2,false⟩,⟨29,1,false⟩],31,4⟩ : Box) := y1Block139


end OddWeirdSubproblems
open OddWeirdSubproblems
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R3_H2_R1_H2_R1.H1 := by
  change rawFangClosedBelow [(3, 6, true), (5, 2, false), (29, 1, false)] 31 4 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp target_y1_closed
