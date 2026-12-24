import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
lemma zv08Block0 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],197,4⟩ : Box) :=
  MK (.nil) 30 280 0x203038902930600062201020301f001e100820800051a010c01d401c4028903000524010d32010406010b01c4019201fc03000501dc01065c010706010702d0011801d8013801d401bf02870300055801b1028200820500051201e90100051201ff01ee0082050004220101f101e804000501c601e901e400820500105001052c01a001fe03000d0190010418018e01fb00820203028401f600820d000b64018201f80082050005018801320186012576010203028a01f5008208000c018601020301fb01f20082020301f201ee008210000a16010401001634011c01860118019a010a14010606010566010403040300143e0119320106000303040500163c01172201000100182201110a010303070300200101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block1 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],191,4⟩ : Box) :=
  MK (.cons zv08Block0 (.nil)) 34 486 0x203048e029f060005019001ea029a030007019001d801fb030005019001c801f703000d04de019c01e90300050801cc01c90300051201f001d903000703f601df01d10300051601dd01d100820500096001e801d50300050801d801ce0300057c01d601ce03001001aa010401010f02bc01a3029903000502bc018b02940300063c0102a601f60400052a019b01f203000a3c010502ee01e501000f02cc01d6028e0300054001c602890300045801020301fe01ee06000501ca01f501ea03001402dc0104030003000c02e4019f028103000501c8019301fd008205000c1e010702dc018601fb03000570011002ec010474014f02ea01053001db029903000501ec010601e001e50100057801e401d500820500060c01040003030705000b4c010399029704000408010383029204000508019701f30300051201b501fb00820500052a01a201f40300052a019601f00300081001053401f601e3008205000d4401cf028c0300051001c002870300051a01f901ec03000548018901f30082050004220101fb01ec040004360101f201e800820600105801052c01ae0283008204030408000844010418019a028000820203028f01fb0b000520010810018c01fd00820303040800050d010203028301fa00820800050101190e010303070300480101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block2 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],179,4⟩ : Box) :=
  MK (.cons zv08Block1 (.nil)) 39 377 0x3030303000f66010701010e02de01b102ae0300095401bc01f30300055401d901d003000502de018601e103000702de01ef01d803000a42010401000410010d03c8010f3001ea02a8030005300105760101ee020005028a01e801dd0300042801073e010e02b60184029c008203060006028401ee01e7008205000518010d0284010901f8010a02e601be028d03000a1c010702c4010802e60191028600820306000a02e6010806015702e601074401115c0104ab02ac0400095c01b601f10300055c01d701cf0300045401028201e00082000700041001ec01d70300064a01076201c801c700820006000b4001040c01030302000e300103dc02a504000530010424018d01ed0082020301e501dc0b0004280106260104030603000c2201fb02990300063601020301eb01e5008200000a000a2801053001074801041e01040100043001041c01b8028b03000b1c010b20010203028c02840082040304000c00071001070601040302000407010303070300540101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block3 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨163,1,false⟩],197,3⟩ : Box) :=
  MK (.nil) 38 442 0x20304d602c4060005039001060384018101000701f801d70100053801a401ed03000701c6018801000468010001000602ec01043001030702000b01860104ae02c10400040801048a02ba0400051a01ca02890300057601b5029d008205000564018f02950300051801fa028f008205000c02d80101ff02000554018a01eb0300050801f501e30300051601f301e2008205000960018001e80300050801ec01df0300055801eb01de0300135801ec02b3030004080103cc02ad040007018a01810100051201e20292030007018201c9028a0300056001ba01000470010b01d2019201f603000501b601e801e4008205000d6e01042a01a702a800820500040e01020301fb01ef06000436010401000560010804010801a801038102a30400050801ed029d03000508018401f70300051201a70285008205000522019501fe0300053c018b01f903000b4c010c1a01e802a000820303040800050801040100074a01052c01d7029b0300050801c70296030006420101ff0200041c0101fe01f804000d3a01041e01c1029a0300051e01b30294008205000e240102030299029000820203028e028b0082100026160103030703004a0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block4 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨163,1,false⟩],181,3⟩ : Box) :=
  MK (.cons zv08Block3 (.nil)) 20 511 0x20305a602dd00820403040b000472019f029003000508018701e10300057201e801fa0300077201bf01ef03000418010416010401000462018101db0300054801eb01d3030004300104030703000c028d01fc02cd030005028d01d302c500820500044a01049b029d040005029d01f602970300083201050285018602860300056401f601db0300051201c101f1030007029d01a301e90300051801a001e7008205000801af010203029701e506000501b9019501e4008205000a1c0104010200040401051001e5040103000d4401ed01d50300054401ec01d5008201eb0700061901ea01000b4401043c010001000b01e801103401060801057501da01cd008201d907000601bd01d80402000501b5010080020308000007001302830104220104e902ca0400051001c102c20300053a01ed028d030004120104ad02a4040006320103f0029b040004180103d102950400083201051a01fa02840300056b01ef01da0300051201b101f003000728019601e703000516019301e6030004160108590101d20200051201a501ec00820500041b01028b01e30400042901028901e200820600066f0101e3020300050e01e2040203000b3201e401d40300053201e301d303000a320104030200071401df040103000e2501020301d3040006080101d201cc0082020300800303080d000501010c0e01030302000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block5 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨157,1,false⟩],199,3⟩ : Box) :=
  MK (.nil) 38 467 0x20304c402ce0600040801049e02c60400053a01d7028e0300051201e702a7008205000501da01b8029e0300056e019f0298030008320107039001870100053001e001da03000512019b01f20300075e018401e903000544018101e8008205000960019001ee0300050801fa01e50300055801f801e4008205001002ba01048502bf0400051001e402b80300051a01b20286030005018a0182029b030007019a01e40293030005018001d3028d03000d02be01a401fd0300050801f601ea030004580101e401e200820600097c01ed01e603000420010d7a01d502b2008204030408000444018a01f50300043a010403040004050005028a010804010501c601044c01a702ad0300040801038f02a704000508018e01fb0300051201bd028d00820500054401a8028503000544019d028103000c01a40101fb01f2008206000c5401038902aa008203030409000508010401000c3a01f402a50300050801e2029f0300050801a0028703000508018f01ff03000522018501fb00820500107601053e01db02a30300050801ca029e0300051e01900285008205000d5001041801ad02990300051801a1029303000a18010203029e02960082020302930290008210001b2801150c010303070300440101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block6 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨157,1,false⟩],191,3⟩ : Box) :=
  MK (.cons zv08Block5 (.nil)) 19 548 0x203059402da0600051201ea02d200820500044a0104e802a704000502ad01b802a103000d02cf0195028e03000508018001df0300051201db01f803000702cf01b801ef0300051801b501ee008205000801e101020302ab01eb06000501eb01a801ea0082050006060108290104010200050701f30100062f01f20100042f0101e302010400115201fb01da0300055201fa01da008201f90700062301f801000b56010577010a02890101e10200063301e001000848011102af01e601d2030005018801e501d2030006700101e50200061501e4040200050d0100800203080001dd08000601ed01dc04020000050018029901051801d70100052201d702cf0300053a01fb02920300041201058002ae008206000501f701b102a403000418010489029e008206000a76010388028c0400057601f801de0300051201c901f70300072801aa01ed0300051601a601ec00820500094601e801d60300051201ba01f303000701c3019d01e903000501b1019a01e803000801bb01051c01ef01000467010403000001df020108000f3101f101d90300077501d901000a310101ed020300051401ec040203000b0101061a01de01d10300054401dd01d10300043c010080030308000600041e0101d9040104000f010107440104260104ed02d100820303040900041a01fc0289030004080101f001db0082020302b901f40c00040a010203029901e900820800060e0104000203030307070005070103030200090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block7 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨157,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box) :=
  MK (.nil) 33 434 0x20305c403830600056201be02f60082020201b401b50b0005029e01ee02aa03000416011b8202e004000a4a010aa602d30400041a0179a802cb04000a5e01051a01a402af030005038701da01f1030004120106cb02970082060004160104ca028c040005160188028a0300062a0106480101e9020004140105f1029200820600071c01ef028600820203049102850b000a028b01052201030303040302cb0700060d01ca04020004000c01a301042a0102b50200060d01b401000501b3019d0100060187019c04020000040302030900057901810100040c01030302000502c201f50402000b02de012a01a10103b4020006080103b001f204002301a101c50100061f01c404020300076201bf040103000b01a901b10100060d01b00100050d01990100060187019801000b01a9010430018001f1008205002801b3010a080102f901e8008206000510010a6101082f010b4901090100050101050d01a304010000029f07000615019e0100082201030100042201930100050d0102920200040d0101ff020005080101fe040200050005080104030800020300800203080003030900000001e902011600350101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block8 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],157,4⟩ : Box) :=
  MK (.cons zv08Block2 (.cons zv08Block4 (.cons zv08Block6 (.cons zv08Block7 (.nil))))) 37 413 0x303020005019e01f901ee0300051a01cc01e403000f01e001c701e80300052601a501df03000f01e001c802f003000901e001cc029c0300054401a301e60300054401c802840082000600042a018801f803001201e00108028c0105c002ec008204070006019c01af029900820500052201e5010005019c01890282030007019c01d901f603000418010501fc010432019101e103000501c001f901d8008205000536011b01ee01055a01db01e70300051a01b401de008205000801b001070100044001b001e203000526019201d90300087401043c01020305d402e10082030900054e0103bb02930400040801029801e20400044601039c01fc00820600044a0102e701f10400043c010001000701ae010303070300071001100288010b018e01e501d20082050005019c01ca01000b018e01dd01d00300057801cc01c9030026018601360101043c01060100042c01043401041601da01cd0082020301ca01c60b00080e01020301d301cc0082000900060801050c0106140104030400030306000408010401000730011d01011114010303060300100101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block9 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨149,1,false⟩],199,3⟩ : Box) :=
  MK (.nil) 41 467 0x20304e302e2060004120104bb02d904000601b701048602ac04000501a501e302a603000d01b701f602930300055a01ed01e00300051201b901fd008205000603e50101f302000516019a01f203000b01ad01ac01f803000508019101ee03000602e50101ee008204000a0c0104010200040101051501e901de0300056501e801dd008201e7020800041e0101e6040204000f01010b01f80104a102d1040005018e01fe02c9030006018e01039502a00400051801ff029a03000d018e01c5028903000576018c01f40300050801f701eb0300051601f501ea008205000968018201f00300050801ee01e7030004360101ec01e6008206000e01bc0104020104030703000744010901a801044801e102bd030004120103c202b60400044001020302ca0400076801bb028c03000d01ba019301fc008205000c6801030302000b2201aa02b40300066001020301fc01f706000436010a6201044e01038902b30400050801f402ac0300050801ac0291030005080199028a0300054a018f02850300054a010d6201092401cf02a70300051001082c01bd02a300820303040800083a01041801a8029f00820203029c02990b000a10010203029d029b008208000a0e010401000b0e010303070300580101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block10 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨149,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box) :=
  MK (.nil) 34 382 0x20305c2038d0600056201940380008205000601b0010aaf02e80400041a013f9002df04000a4e01051a01c102b7030004080102ed01f80400041201099d02a50082060004340104e902980400041a0106bf02970400081a01030100051e010489029300820203058402910c000c028c010402010201000401010302ed0300061901ec01000502f801062d01d90100051f01bb01000602df01ba040200000303070004100107019e01990401030005400103010005740189040103000601013101ae01f201fc03000501ae01c701fc03002701ae01081201e504010004000e2401d30401030007019a01b5040103001101bc010601800195040103000578019001fb0082050029010107420103b101f2040004080103b001f1008206000f08010e69010b610103030303090000000800051501bd040103000b3f01af0100060d01ae0100050d019701000508010296040200050008250109150101fd020005080101fc040200050005080102030800020300800303080b003c0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block11 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨149,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box) :=
  MK (.nil) 36 324 0x303020009019601ff0100042301040201020100050101038f0200063d018e0100043501071801f701000903a301d30100040e01030302030400051101ad04010300061101029b02000601a6019a040200060189010301000c01013501c501910100040801020303f60284008208000501b301eb040103002a01d7010387020300050198018601000d029601f10100062701f0040203000701d401cd01001501d401a90100060801a804020006019301a20283008205002b0101091a01048601f900820203048501f80082030f00057d01065b0103fb0402810201070006018e01030002001008011064010a3101d70100063f01d601000b3f01060a01c50100040a01052301a90401000400082b010b1b01090100041f018d0100050801028c04020005000508010203080002030080030308000000020301fd040114003d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block12 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨149,1,false⟩],157,3⟩ : Box) :=
  MK (.cons zv08Block9 (.cons zv08Block10 (.cons zv08Block11 (.nil)))) 30 551 0x20305bd03950600057401a1038803000602ec010a9a02030005018e0120c902ee04000b6201043e01c302bd03000501e0018401fc030004120110d902b0008206000501b2019102a20300042e0109bc02a0008206000c028c01088b0404890201000203048504030e000501ac0103049d029c0500042c0105f6029a008206001a03e7010501f601a201f80300051a01f701ed00820500083001070100046401f001f10300054a01c601e700820500061601040a010501010d03af0104030403030304030709000c7401b802ef00820500042a01020303aa029b0600052e018d01e5030004260103890283040007019201d901f800820500063e01040003030400050196019201e303000564019101e2030005180108028101fa01da030005028101f901da03000422010701000d029701042a0105a302ec0400051201f702e100820500044a0105b602b3040004180104f902ad008206000a7201039d02990400077201e40100051201f2028200820500052c01cb01f70300051801c701f6008205000801b901020302bc01f30600054001b801f200820500042201043401064601840100040d0101f3020300054301f20402030010019901052101870100060801028501e10400094301055f010281020300040a01028004020400040a01042001113201061a01f001d9030004080101ef01d8008202030080020308000000020301eb040116000f0101071201040e01030302030303070700050701030302001f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block13 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨139,1,false⟩],183,3⟩ : Box) :=
  MK (.nil) 50 352 0x4030403030500106601cc02fa0300096601bb02a80300052a019801ec030004220103c20293008206000502c20184028603000d6601ad01ef03000544019001e500820006001101f801020302000e5401058f02f40400085401039102a40400052a01fe01e80300054c01f1028d00820500057001c6028003000a4a0105018c01ea010007018c01e101000f4201045a01c802ea0300095a01e6029b008205000501f0018301000552019501f70300065a01063a0101e601e300820007000b50010501c20110500107019001048302d70400095401bc028d0300040801028601f70082020301f001ed0c000444010642010a1001040c01030304030605000b2e0108320104560103c602cb0400053c010430018f0285008200000700042e010a10010303070300090a01000004030400071401041a01d902b403000e1a0104030200040f01020302b402ad00820403040b000508010303070300760101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block14 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨137,1,false⟩],211,3⟩ : Box) :=
  MK (.nil) 43 418 0x20304d102ec060004120104aa02e004000601ba01049202ba04000501a801ee02b403000d01ba01eb029d0300055801e601e3008205000503c2018600820300051601a101fc03000516019d01fb03000b01b001b0028203000508019501f70300050182019201000801a0010454010a620101ec01e50400056a01e901e40300064a010c7c0104020104030703000b6c010801d801048b02de0400051201e902d2030006019601039802a90400050184018302a303000d019601c002900300057e018e01fa0300050801f801f10300045c0101f601f0008206000970018401f603000430010a6e01050101030702000c2201e402d30300056401044001a8028a03000430010f5601cd02d1030004120103af02c90400043a01020302d002a00600055801c2029a03000d720197028900820500080184010728010414019c02c303000c1401042e01038502be0400054601085601041a01e602b90300051a01d502b20300041a010b1801d602b50082020302c602ae0b00052001081001cd02b200820303040800050d01020302be02b100820800080b010303070300680101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block15 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨137,1,false⟩],193,3⟩ : Box) :=
  MK (.cons zv08Block14 (.nil)) 24 507 0x20305ad02fd060005039201a702f003000603800108e002d2040004180107ec02ca04000d038001c102aa03000532019c01ed0300051201d80296008205000556019b028b03000418010394028904000801a501050296018302860300055e01fe028400820500074a01b30100060d01b20100056a019b0100065d019a01000d02f101ff01000601a2010a03e801175301b701f20300055301ab01f10300095301063901ad010005600197020000040004340104020200095301044301fe01f0008200000700150292019801e8030005019d019601e700820500052701041f019101000601cb01900402030007029a01fd01000b02ac010502a4010201000c02a40117029a01040e010420010303070300065e0105018301059802f7040004120104ed02eb00820600044a0105e602c9040004180105a102c2008206000a7501039702a604000508018101ea0300051201ff029100820500053101d602850300051801d10284030006180106230102c502800400054301c201ff00820500052f018f020200062a01043f0103030200040c01045301065d011001010515018e01ed0300042f0102860200041501028b0200050801028a04020400051201f901ec00820500080101051201f601e40082020301f501e300820d0004080101f304010000020300800303080d000901010c0e01030302000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block16 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,false⟩,⟨137,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box) :=
  MK (.nil) 39 328 0x30100051e0104b702ab00820203088902a90c000a02bf01061b010a590103cf0200061d01ce04020006260103010007038601af01000432010381020006190180010004110104130102d1020006039101d001000501a3010516010902f001b901000501ae0104010103020303001001013501c001cd0291030004080103ef029004002b01c001c50100061501c4040203000b01c501a70202000501b001a6040203000701c201f9040103001101cf010601a801cb040103000c01d20102b8028f008206002a01010a5e0104c7020006080104c20284008206000f08010e7001086801071a01090100071c010385040104000a4601030303030400060101050d01ef0401000002cd0700061d01cc04020004000825010a1501a90100061d01a801000b1d010515010303080002970600050801029604020000020300800203080d003e0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block17 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨137,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box) :=
  MK (.nil) 44 432 0x30100072c0107fb02000601db01fa0100041701040201064f0104870203000501af01860100083c0107028501df0100041b0103a70200062701a60100041f01092301ed0100052301041301d30100061f01d20100050188010401010302030300050d01a501000501a8019f01000601d7019e040203001401013c01dd0104f2029a0082020304a20299008207c9100005080107c80402040029029101061f01f9040103000b02ac01d5010006028d01d4040203000702a7019d040103001302b401e7010006029701e6040203001402ce0102cc029800820600360101071c01ec010006080105e5028c00820600040401043d010601940105cf0402d4b0b7d797e1e925e8f7fbbbc3e10ae493bfcaef02d99186a501e5cdd502ccaf0297390803012a00047401e7040300040010080118019b0105040102030903000701930103ad020300052401ac0401df020100020301d604040d000a440103030303090000070005440103910200054401e90100061d01e804020004000825010a1501bf020200051a01be04020300121a0104080102a904010005000508010201000b0801020300800303080700480101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block18 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨137,1,false⟩],149,3⟩ : Box) :=
  MK (.cons zv08Block15 (.cons zv08Block16 (.cons zv08Block17 (.nil)))) 26 568 0x20304e203b10600050492010601ad01a002d303000501ad0195028e03000501ad019802e103000801ad0101a4cc02cc050009048d01042601020191019c05000416010600020004560105c802a80400041801058f02a804000c0481010f9e02990400042c010eff029904000b0481010b02fb010602e3010701000448019403a603000501c601f8039803000601c6010a8603a60400041a01348f039a04000f01c701ba02cb03000501c7018e0287030004140116c902cd0400041401057e01ca02bd030004560120b302bb008206000c640114b7045ac1cac882df8c8f0189d89fdbc2fd8d02fa9ad483cedf4cc2f7a1ad1ee8a1e131aafd34c707831f070a03010002030a9b040336000502b9010304cd02b505000428010ad102b4008206000f01010c01bd019a039e030004120104fe039100820303020309d603920e00041b0101a3d5038705000734010701e20104ca02c404000538018d0282030004120115df02c1008206000576019f02b10300041e010ccc02af008206000c01cc01057e01c7028b0300051a01df01ff00820500083001070100044a019a028403000552019201f800820500061601040a010701010b1201040304030303040307090007740104260105b402ff0400044201040100041a01d002ac00820500053e01ef010004260103fe029900820600042c0103b0028b00820600063e01040003030303020302c701f30c00051801b801f203000a1801020302a501e90082020302a301e8008203030713000b0d01030302001f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block19 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨131,1,false⟩],211,3⟩ : Box) :=
  MK (.nil) 48 539 0x20304ec02f40600051201c402e803000601f901058302cc040004180104cf02c404000d01f901fc02a40300056d01f001e80300051201e3029200820500051601bf02870300051601bb028603000b01ef01d2028d0300050801b1028203000501c101ae028103000802a901020301f9020500053601f804020300041001000002000f03b8018001ef0300050801e701e40300051601fc01ed03000a01940101eb01e5040004080101e901e40400043c01008003030805000701010e018e0104020104030703000b7e010801fc0104a302e60400051201ff02da03000601b60103d802b904000501a401bb02b203000d01b601cf029803000702b4018501000508018f01fb03000516018c01f900820500090190019c028003000508018401f60300053a018201f5030010018001050101030702000c3001fa02de0300057601044e01b6029203000536018e01ff00820500060c010401000408010c5a01e202dd030004120103c302d10400043e01020302fb02ae0600056201e802a8008205000b7601a702910300076201122e01af02d203000d1401041a019c02ce030005680107018001087a010203038402c90600050801eb02be0300050801b402a40300051c01a0029b03000424010d2201f702c50300050801de02ba0300052a01a802a00300072a01081001ef02c30082030304080007340102e002c20082020302c902b700820e00080b010301001b1c0102030703005c0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block20 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨131,1,false⟩],193,3⟩ : Box) :=
  MK (.cons zv08Block19 (.nil)) 26 560 0x20305a603850600053201fa02f903000603b701099302e604000418010be202dd04000d03b701d602b1008205000504b901f3010004120104b002a404000703b701db02970300051801d3029603000801b3010502cd01b80291030005038d01b6010008039f01071801d504010300074201b7040103000b03ae019701000703ae010603a00187010008019f011d03ab01dc01fc0300055f01b901f903000f5f01cf01000502e001b302000004000440011463010502f401fa008203001b02cc01b501f103000501c201b201f000820500072b010602b201ab0401030007019c019501000601e2019401001102f1010502ae010900000001fb06000601de01fa04020004000802d6010901011e02e001040e010420010303070300065e010501830105b703800400041201058a02f300820600044a0107d802dc040004180106e202d40400083201051a01aa02ac0300051a018d01ef030004120103b7029e008206000547018102910300051801fc0290030006180106230102ed028c0400055801e8028b00820500054401a90100065401a80100041f010303020304000531018b04010300040901030301fd02050005019401fc040203000c0101113b01a901f70300053b019301f1008202a50700063b01a401000c3b01051e01f5008203000c01010515018c01ed00820203028a01ec008202890f000508010288040200050005080103030800020300800203080003030e000a2c01020301f1040106001001010c0e01030302000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block21 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨131,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box) :=
  MK (.nil) 43 401 0x4020105590107150104a30203000501f201a20402030006049b010701fe01f70100041f0103b90200062b01b8010004230105270103010007048001fb01000501c301041301df0100061501de010005150104010103020302af0500060d01ae01000503f701a701000603ea01a604020000030307001601013901c60184029e03000408010485029d04002701c601071201049302000b3601060a01eb040103000701b201af01001302a10106028701f3040103001402c70102d8029c008206002e01010a01b10105d50290040004080105ca028f008206000f08011601d901064a01050101055101bf0402fbf88ecba2e5a53fc3a89ee582a123b1b3d7b9bd42c9f8869165e2e18154b98932f502d71d070a032b00052b01df040303000c5c01090003030007210103a30200053b0103a20401d3020100020301d104040e00050c01030100060101051d01f504010004000825010a1501c90100062301c8010014230103030900000002b3080005080102b204020005000618010f080103030800020300800203080b00480101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block22 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨131,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box) :=
  MK (.nil) 47 451 0x603e2010c8302000508010c82020008170106520104f30200061501f201000702e40105130104bb02000601f901ba0100064c0107028a01eb04010300043e010201000604a2019f0100060e01072e01fd010005019a0104010103020302c50500060d01c401000501ba01bd010006028301bc01000604e8010501f701b50402001904e8013e01e90105ad02a80082020304bb02a700820e000408010b93040104002701f901041501df0100061501de01000c038e0104ab020005410104aa0402040007029401df01001302b2010601fa0197040103001302d501f70100060801f60402000602b001e002a500820500380101071801e80299030004080107d7029800820600041a0106790107b10403df02010700044301d804030004001008011c01ba010b2f0103f3020300052c01f20401fb0400062c01f9040403000c5a010404010203090004000b1e01cf0401e9020100020301e704030d00050c01030100050101051a0103990401000500114d01052301e3040103001223010303000300044001cb0100062d01ca04020004000618010f080103010004080103008002030800029f0200000203029e04020000030309000000029902011e00530101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block23 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨131,1,false⟩],149,3⟩ : Box) :=
  MK (.cons zv08Block20 (.cons zv08Block21 (.cons zv08Block22 (.nil)))) 26 580 0x20304cf03bb06000503f1010601ae019a02db03000501ae018d029403000502d501e002f703000801ae01448b02e0040009049b0104280102019901a405000416010601000502cd0105ed02b80400041a01059302b70400051a010958012ad102a70400042c0125be02a704000b048d010a0387010502f9010303070300042c01dd03b003000603a30103a202000701a601e2030200056c016cd103b804000f01a701bc02d203000501a70192028d0300041401168302e104000901a701d902ce03000570018d8702cc008206000a4101019acd020400041301019acc044dad02010002034da604040000110005018b01e802c6030004280113b102c4040011018b010c01e9018603a8030005018701ee039a00820500044f0109c903af0400041b0101998303a2050007360107028e0104be02cc0400057401910288030004140115fa02d304000414010501a001be02c20300041a011b8c02c00400081a010501c2010304d102ba05000424010ca402b9008206000501010d01d60105018801dc02970300057601ba028a00820500083a01070100045401ac028f030004540103d0028300820600040401041c01070100042e01aa03940300062e010501010b1201040304030303040307090007740104260105ad03870400044201040100041a01e502b30300052e01b301f4030004260104e602a600820600042c0103f8029800820600063e01040003030303020302f001fe0c00051801c601fb03000a1801020302c501f30082020302c201f2008203030713000b0d01030302001f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block24 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨127,1,false⟩],239,3⟩ : Box) :=
  MK (.nil) 42 428 0x203048a02e30600051201e902d80300077601c602bb0300056401ab02b503000d7601c002960300050801a1028703000508018901fc03000544018601fb008205000950019502820300050801ff01f80300041e0101fc01f70082060011029001f102e20300051201d102d60300040a01054e01ba01000546018a02b303000d5e01b10295008205000556018600820300074a018702810082050015018001bd02d70300054201a002cc0300050801fe02b80300050801e002ad0300053201d002a7008205000b01be0191028c008205000d7601a902d30300040801038e02000701a401e602b30300073601a90100052601bd02a30300103e010701ae010438019102ce0300050801f702c30300050801cc02ae0300050801b502a503000730019f01000438010c7601043601038202ca0400050801e902bf0300050801be02ab0300050801a902a10300051e019e029c03000626010d2201fa02c80300050801e202bd0300051a01b702a803000b1a01041e01eb02c70082020302d302bc00820d000501010730010700020302bb02ba0082040b001b2401020307030005080103030403004e0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block25 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨127,1,false⟩],199,3⟩ : Box) :=
  MK (.cons zv08Block24 (.nil)) 25 751 0x20305a60385060005039701fa02f903000603970108c602000605ea0108c402e204000d039701b702b103000501ef019601f30300051201eb02a80300072801a8029a0300051601a1029903000b05f2018401eb0300051201cb02a2008205000502d5018f029503000502dd018a0293030009039701c001ff03000702d101bf0100040e010403020304000512019d01000412010303020304000930018f040103000726018d01000501a0010b05ee01153f019b01f5008202bb0700064d01ba0100134d01041a019901000e04dd010b048d019f01f40300050186019c01f303000476010525019b01000601f4019a01000435010f02bb010c01fd01ff04010004000502a3010303080001f506000601ce01f401000e01ce011f029b01ff02fa03000502e501d602ee03000602e50105f802d9040004180105b002d104000c02e501038802a804000501a601f801ec03000502c50184029c0300072801da028f0300051601d5028e03000b7601e801e40300051201f0029603000701d501c9028a0300054e01c502890082050007028f019101f60082040302030289020c000501b0018804020300047e0101fd0200065901fc0100145901063f0101e702000575018c01f40300067f01052901f901eb0300055701f601ea0082050004080104030800020300800203080b0005100101ef02030004220101ee040204000a01011501c401d202f000820406000601c401ec02a0030004080101e601e50400053e01d8029200820500054e01b202850300063e01040304000405000501ba01080401047a01070100047a01b402eb0300040801048f02df040005220103049402c5050004180103f002bd0400042801092601d9029c0300050801bf028d0300050801a1028203000516019e02810300071e01043601b1028803000508019501fe0300052e019301fd008205000901010938010203049c02e800820800042001020302cb029a0600050801ad028b00820203029001ff00820d00060c010400030307050005070103030200170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block26 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨127,1,false⟩],193,3⟩ : Box) :=
  MK (.cons zv08Block25 (.nil)) 29 482 0x203059d038c06000532018e02ff03000522010309b802040005200112ae02ec040008320107049701b601000502b101b301f60300041201058602af0400062801048602a104000516018d029f00820500095f019f01ee03000503d501d002a803000703d501c6029b0082020303e9029900820d00071601fb0284008203030700050a01f304010300072301cf01000423010403020302ab0600061f01aa0100041f010303020304000939019b01000501c90199010006410198010005410109038d011d6901c301fd03000b7101ed0100060d01ec0100050d01cb0200000400044f0104020200136e01a70100060801a6040200063f01a0028200820500160101072701ce01f803000501cc01ca01f700820500053c01041f01c30100062701c20100042701051d01a704010300061d01040308030005150102030800028b0600050801028a040300050d0100800303080001ff020900053101fe0402000009ebded18cc5e5a505b6938fd2a8a70399de86a8e1039dcfad0b8d1f070108240004080109000000040004360101fb0401040027010107440104260105a1038700820600072a01d602b3030004080102a901f40082020304cb02aa0082000f00041001e5029b00820500060e0104000203030307070005070103030200070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block27 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨127,1,false⟩],181,3⟩ : Box) :=
  MK (.cons zv08Block26 (.nil)) 33 468 0x2030596039800820800062a01049502c00400055001d101fe030004220107bb02bf00820600052e01c802ae03000418010416010401000501aa01028d0200041e01038c028204000430010403070300052b010601b50105a4038e040005320189038103000522010309de0204000502c9011da202f00400063201074601f402b703000502b101bc01f8030004120105d002b100820600042c01049702a30400051801bd02a1030006180106470103d4029d008202030492029b008200001000050d0194028600820393070006790192040200060701fb0100060d01fa0100056a01d70100067c01d60100045d010303020300060e01af0100080e010534019d04010300053901030100260101062c0101ff0082038b0600050801038a04020005000e2701f30100052701d1010006018101d0010013018e01062c01ab04010300052401a40284008205001301010c2001e101fa030004080102dd01f90082020309000303090d00070101051b01d904010004000a3001062e01c90100060d01c80100050d01ad0100062101ac0402000400082901061901042101041f018f0100050801028e04020005000508010203080002030080030308000000020301ff04011400260101080a0103030200070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block28 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨127,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box) :=
  MK (.nil) 46 597 0x20305ad02a80082030900043e01030403058b0500050d01058a0200052901f50100060f01f40100062d0104bd020006029001bc0100051e01ed0100061101ec01000411010403020303a1060006029401a001000502870103010005028801830100052c01ff0100060801fe040200060701dd0100063301dc04020300061001071601d101000601f601050a01c504010300071701bd01000501e001b9010006048301b804020004000601db01b50402004e058001062a019602a703002201d301050d01f5010004490104e10200061501e001000c02ec0104ad02000601bc01ac01000502ec01e101000601ef01e001001402ad010501d50197040103000701df0108039901fb0401030005029601f602a6008205003301010502d30106ef0299040004080106dd0298008206000510010a01b301086f0108019b010940010483020005400104820403a48cbad5eca6a904f3d8ebcafcfb0e94a589b1fd0efaf59fe112f5d89f0fa11d070803012800047001810100051f01082701f50100062701f40401fb0400062701fa040403000a51010303090300057a0103d10200061701d00401e9020100020301e804040000039b1100050801039a0200081d0104030803000a5c01e50100061501e40100084701030100044701cf0100063201ce010004320103f188fa9ae3d2b728ec8fe7beb563e4d484a307a6ad910bf6fd0885391d00043c01054701cb0100061501ca01000c220102b10200060d01b00100050d01a9020200051201a80402030005120180020308000500040801029f04010000020308000408010299020104004f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block29 : CB (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨127,1,true⟩,⟨157,1,true⟩],163,2⟩ : Box) :=
  MK (.nil) 46 470 0x41d01000009c5020500055901c40404e502010600043d01e2010009018f010a01fb01087f010601e301067701052301092501c90100062501c80402a5040006019801a40404030006039a0103030200097301b70100067301b60402d6cccfe8f6f1b9478bbe9680d5831b9bbb869aed20e0b4b79304b4ba8d05a4b709ad15080328000550019b0404030009018f010502ca01089bede9dea1d7ad1ed2e6c1a4caf707b5f5f0e6b103cbcd95c901e8ccad019be3058b09082500082101048902000549010488040287020107000454018404040300040a01060101052d01c50401e3020100020301e204030d0006230104030803000943010303000000000385080005080103840200082801030100042801eb0100061301ea01000413010303090300046401e70100061501e601000c220102c90200060d01c80100050d01bf0100064a01be04020005420100800203080008bcb8a49b91a0ab1baf9090ba9fbb029beaaadab13feea79516c1993f9b1f0703010a0000042c000a4c01b30100044c0102ad0200060d01ac040200040501a9020200053201a80402000008b890ace5c08dcf03d7eed6ec8fe35abafce0f52f98a79106919308851f03082500040801090100050b01020302a504010600510101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block30 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,false⟩,⟨127,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box) :=
  MK (.cons zv08Block29 (.nil)) 50 417 0x504830188010004140115a002e7008206000702c801fb02cc008202032fc002d10b000603e701072f01d902b300820500041b0112ff0200052501054b010403030300061f01ff0100061f01fe040203000702c201df010006380106019f0105950203000502a301940402030006018c0104ad02000602bb01ac0100043b01040302030400091a01cd0100060c01050e01a90100040e010303000004000502ac01a304010300050701fb0100060d01fa0100050d01ef0100060801ee040200060701e10100060d01e00100050d01d70100060d01d6010005018401d1020200050a01d00402030006600102cd02000601a101530101065301cd02b2008210f3070005080110f202000970010a5301082401083b01060a01e1040103000601aa0105c5040104000a3c01050d01ff04010000049d0700050801049c0200081d010403080300051501020100041501c30100061501c2010006220100800303080003a10800060d01a00100040d01039b02000608019a04020300044401038002b0008206003201010a1a0102030aa702a3008202030a8302a200821000090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block31 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨127,1,false⟩,⟨149,1,false⟩],153,2⟩ : Box) :=
  MK (.nil) 56 520 0x203068002c4008208000408016cf70200042f01040201054c0107150107d502000602b601d401000633010505d6010602b601d3040103000701ce01ad0100043a01042c01020302000504cd01a301000604cd01a20100091101e90100060801e801000b2b01030100050a018f040103000704e8018304010000030302f90900061301f801000501c7010401010301000b059f01600101056b018f02c300823fd90700053f013fd8041fef05000501f8011fec02002c02950107a7020005080107a604020005000d270106af0200042701059702000602840196040203001102d1010602ad019301001302d9010602bf01dd040103000502b701ba02c1008205003601010a01c5012a9602b20400040801259802b100820600041a010601ad011fd5040feb0500051d010fea02000801ad01000010a50400054d0110a40408990500054d01089204040005001008011601c4010678010b480105bd020005270105bc0402e10500062701de04040300076501046d01074b0104f9020300051c01f80402bd0400061c01bc040400000206000b4e01049704028d02010700046e018b04030300097b010b1a010901000a2201bf010014220103030200050101052a01039704010400074c010a0801082701093401050d01d70401000002cf0700061501ce01000815010303080002c7060005080102c604020000020300800203080d00600101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block32 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨127,1,false⟩],139,3⟩ : Box) :=
  MK (.cons zv08Block27 (.cons zv08Block28 (.cons zv08Block30 (.cons zv08Block31 (.nil))))) 24 545 0x20303f603d200820403040b00067c018402ed0300055801f802a2030004260114cc03b20400087c0120ce03930400081a01040100066a01ad02de0300042201289602ca04000434010503c2010e01f901b203c2030005018f01a003b3030007018f0194048a0300041a015cce03f804000f019001a102e0030005019001890298030005019001e00389030009019001b502ec0300041a0122d702ef0400061b0108028e01058002d504000601df01e302e60082050011028f01070383010303070300042d01dd03b60300056a01c803a80300076a01be03e00300053701bac003d004000f6901ad02d703000569018502910300056901a502f00300096901be02dc0300056901a4c802da008206000e019b01052c01d903ae03000501bf01e203a003000501dd010309da03040005650175e203b804000422010a3501049802d10400056f0190028c0300052d01f102e10082050006190105d402ce0400041901019ced02cc05000a2e01020302f602830600041601159702d90400084201020304e402c6060004240113d402c5008206000b0101090182010202018c01b1060004080103eb02a10400041c010594029300820600086201040100051a0103ba02980400042601048a028b00820600064801043c010203058e039b00820800042a01020304b902c2060004080102e80280008202030b9802c20c00040a01020307b302b100820800060e01040004030303070700050701030302001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block33 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨127,1,false⟩,⟨137,1,false⟩],167,2⟩ : Box) :=
  MK (.nil) 57 551 0x20305f902e60082080005550105059f0111f50200064501060497010d9b0200050d010d9a0200040d0108f70203000502c201f6010004110104130106a30203000502cb01a201000544010514010701de01ab0401030008320102030200044c010504e101890100044c0103f5020004000503f301072201e301000608010605ec01050101039f0200060f019e0100040f010303038304000605a50182040203000603c201050801fb040103000505b401f002e5030004740102ef02e500820600620101057801c102e4008205001501de01073901108502000c39010c01000641010c94040204000601850108b7040104001102b3010601ef0183040103001202c80105950200050801059402000e03a30104b402e2008206002e01010a01840129e4020006080127f502d0008206000f08011601ec0109250109a1020005250109a00404d1050005250104d0020010019001000007e90400056b0107e80403f7020600053c01f40100076b010901b201068b0403829a8488d298e909afc69da7b78517eab3e5fad52398ee81837ba2e132f5150108032600042f010385040300050019660104dd0200062701dc0402b30400062701ae010014270104970200055b01049604028d020107000476018b040403001951010b3901090000000400070a01ad0100040a010515019f040103000a3a0103930200050801039202000825010201000a080109150102e3020005080102e204020000020300800303080d00640101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block34 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨127,1,false⟩,⟨131,1,false⟩],177,2⟩ : Box) :=
  MK (.nil) 58 623 0x20305e902fa008203034af30c000508014af20403000607010605ef011e8a0200040d010eaf02000531010eae02000431010535010a05960106038301c50100064f01082f0106f5020006038901f40402030008380102030200045301091201f5040103000a3101050c01d704010004000704bd0104bd0200073101041001e101000605af01e0040200000303030800080e01bb0100060e0107058401b1040103000504fc01a302fc0300046e0103a202fb008206005c01010503a301d302f40082050008730132a70200051f0132a6041995020107000415019301000c029c011901000604a90119920413828fa9dc9690af3e88c5a7b5d5c103a8c29eb8cded06c3c98bda8702b6a284d5028983f1028b8f510803010002030cc9040400000d913a000508010d9004020400120287010501e3018b04010300121d0106cf020005080106ce020016038e01058e02f8008206002d0101090290012bc302000608012a9902e4008206001501d6010925010fa10200053f010fa00407d1050005220107d002001072010601bb010bd90405ef02010700044601ec04030300061d010000089b0400053301089a04049d0500053301048d04040005000e7201053301051f01062f01f50100062f01f40402fb0400062f01fa0100092f010c019301073f01058b0200054901058a0402cb020100020302c504040e00195c010644010b2701050d01f5010004610103e30200061d01e204020004000b250109010005650103d10200062501d001001144010b3c010393020005080103920402000500092701050d01f70401000002f1070005080102f0040200050005080102030800020300800303080b006c0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block35 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],127,4⟩ : Box) :=
  MK (.cons zv08Block8 (.cons zv08Block12 (.cons zv08Block13 (.cons zv08Block18 (.cons zv08Block23 (.cons zv08Block32 (.cons zv08Block33 (.cons zv08Block34 (.nil))))))))) 27 623 0x20203a803e00082020203b503d00e0004080113f905e6040004080107f304d104000537019dab058f04000a3701055901e002f80300056101e302ab0300050185019c03df030009018501a30302000503c4010188a503b905000f018401cf02ec030004220127ad03ac04000b34010b03c90103e903d504000502ff01e803c603000524010308b604c40500041a013b9504cf008206000d60018002f00300056e01f702a4030004140114f30303000503ab0105038101aa02fc0300041a0139df039b04000a1a010503e101d502e403000438011ca00390008206000701011001a101060e018903ce00820306000801e5018802ea030004080102f202a004000502bd01b503a603000801e50101a0c703880082000009000552010a02d2010305e402d705000501dc01c302d60300081a010601b2012afa02000408010203298902c30082030900081e010918011820010c02d20105180105240107000003000722010702b601047c01020197019f008207000406010c01fc010b0298010458019a03a303000b5801b202c80300055801960285030004240116a002c80082000700053c0116cf02b604000d5601e002960300042c0105b5028904000434010e01880105a0039b0400065601000100042a01c102c2030004080103870280040004220115a202bc008206000460010ae402ab00820600041d01042a01020304bc028d0082020304a502810082000012000a3201042e01029a01d7040006100104010005100101fd01d20082040304000a0006460103030203000d1201020302030303040700073c0103030200190101070e010404010303070300050e01040302000404010303060300140101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block36 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨113,2,true⟩],137,3⟩ : Box) :=
  MK (.nil) 63 407 0x202019301fc060005420183039f0300043a0120d80393008206000d0188019f01cb03000501da01087801a701f20300050801a801c40300074201be0100054201b303810300054201e702e803000842010b01e001c201e2030005018201043601b401ec0300050801ab01bf0300052e01a001b90300053601bd02e90300053601bb02d403000836010b7e01b501e70300070801bb0082020201a501b5090004080106c402db04000446012fae02c70400064e01074a01040c01ef01cc0082040600050c0101d701c50400045e01070003030400074c01dd01f700820403040800062001d60100050801ff02ac03000518019d029d03000420010742010201c601d5050004080104dd02aa0400052401f2029b0300042401052201043c019c01ea00820500064c0103d302a304000416010390029504000b4c01f502980300051c01c9028a0300081c010462010303020302b4028a0800041a01029601fe008206000944010416019802830082020301ff01f80b00080e010203028a028200820800120a010e04010000030304030407007e0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block37 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨109,1,false⟩],263,3⟩ : Box) :=
  MK (.nil) 35 436 0x20303ef04000702bc01cf02e2008203030700057a01f001000572019902e703000a46010510019e0100050801cf02ab0300050801af029d00820500050188019c01000b7a01c002a503000764019501000554019f0296008205000e01f0010502a601046201d302e803000701c801dd0100050801c402f70300055a018302e90300054a01e102e003000d62019e029a0300050801b802a60300050282019c029900820500094401ab02a00300114e01c20100071801a502d90300054e019b02f2030007018001e40100053601c402db008205000b028401ac02a20082050005019e01a0029d008205000f3a01b902e203000510019c02d60300040801048602ee0400050801d102e00300052201b502d80300043a011201880103a702e104000508018b02d50300050801e202ed0300050801b402df0300043801039b02d60400105001041401070100041401ef02d3008204030408000c3801e802d00300081801050801ff02d900820500052001cc0100052001d102c503000e280103030200052401e102cf0300050801f602d80082020302da02cb00820d000e160102e002d5008206000e11010203070300460101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block38 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨109,1,false⟩],233,3⟩ : Box) :=
  MK (.cons zv08Block37 (.nil)) 21 552 0x20304c903850600043601040100041a018202b0030004080101f40103000603fb01ec02c200820500057401a302b10082050006140104010006039901840100041c010701000c01dc01c8038003000501dc01b902f303000603c50107a1038c040004180107b7038104000d01ec01f502ac0300050801cc02bd03000508018f02ae03000501dc018b02ac03000b01ec01b002b60300050801dd02a30300054901f602a60300093501b5028f008202b30700063d01b20100053d010401010301001101f001ad028c03000901b70196028303000543019102800082029107000601bb01900402000005000901e3011201e1010501880104c402fe04000501fb019e02f20300053a01d702a6030004120108df039b0082060004180106f50389040004180106a002ff04000d01d901e302ab03000501af01a502bb0300050801f402ac0300051601ee02aa03000a01d901038e02b40400050801cc01000701bb01dc02a40300093901a3028e0300043901050d019904010000029302080005140192040203000601010b6a019c028b00820500075e018702810300055e018301ff0300042c01008002030805000f010108040104760107000203048702f2080004120103e502e6008203030203058502f60e0004180104d002ed0400042801092601be02a20300050801e402af0300050801c002a10300051601bc029f0300081e01020302d302a80600050801a902980082020302ae029a00820d000a0c0103030200130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block39 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨109,1,false⟩],211,3⟩ : Box) :=
  MK (.cons zv08Block38 (.nil)) 36 805 0x20304b703980600055801b1038b03000505b9019b02ba030004140116c203d3040008700108f203bc0400041a012fa803af04000422010b05b501c902c003000502d701a101fe0300041201068902db0400072801e802c90300052801e002c7008205000949018e01f6030004120105bc02d304000703f101ab02b503000503df01b002bf008205000704df01a902a500820403020303910b000601c401900100041f0103030203040009019501f50100054301f10100060801f0040200060701d10100060d01d00100050d01c70100062701c601000b04f801bb0100040e0104030200075201b301000501d201af0100060d01ae0100056201ad01000601a601ac01001604e9012104d5019601fa03001251010389020300050288018801000b5101041c01ee02a10082050017048c01f1029603000501c201e9029403000604980104030803000a3401d90100061f01d80100041f010d03fb01c301000502ff01c10100061501c001000d03fb01a90100060d01a80100050d01a101000602dd01a001000903d9010803ba0197040103001401012303c801046e01c8038d00820403040800041a01a802b70300052a018c01f70300055a01e902cc030007019c01fa02ba0300041801041601040100041e01f401ec0300051e01c2028b0300041e0104030703000555010601ac0101ea01e8040005018401b60288008205000602de0103030700020304c603880a00054201bb02fb0300054c018502ae0300041201158b03ae040006320107eb039b04000418010ade038f04000420010930019302b3030004080101fe01f40400041201049d02c600820600051601ae02b60300051e01c502b400820500087e0103f602bf040005018a01f902a90082020303aa02ae0b00096e01d702960082030600061901c70100052301c50100062501c40100067c01050a01ab04010300073301a3040103000507019b01000657019a01001c6c01070c01cd02930082000600061a01b20289030004080102ac028600820600041f01030308000400050d01a104010000029f07000615019e040200050d01008002030800028b0200000203028a04021100100101101201030302000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block40 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨109,1,false⟩,⟨199,1,false⟩],201,2⟩ : Box) :=
  MK (.nil) 37 447 0x203048002c9060004080102c4028604000412010ab702ed040007028e01a302d40300041601078802d704000528010703f40101fd020004120108e302e400820600053201df02be030004140106a202cf00820600071001a702b2008205000669010501c2019d0100040e010403020300060c010503910103030200050a01a1040103000701f9019b04010300050701f50100060d01f40100050d01e90100060801e8040200060701db0100062701da04020300071001d10100066901094f01cb0100055901c9010006028401c80100067b013001010b01ad01ca028900820500040801048f0401040011018101064101b9010009018901046f0199010006080198040203000524019202ae008205001401010b1c01cc02a2030004080103c0029f008202030409000b2c0103bb0401df020100020301dd04030e0006220104030803000842010427010a7801fd040103000628010303080002e50600061301e4010004130103030200055501e10100061f01e00100111f01c30100051f01bb0100061f01ba0100061f0100800203080500061f01af0100041f0102a9020300051201a804020300040a01090100070d01020302a3040106003d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block41 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨109,1,false⟩,⟨193,1,false⟩],195,2⟩ : Box) :=
  MK (.nil) 39 467 0x203059a02b9008203030a000501ea01c70100063d010902c801cf0100040e01040302030400050f01e50100064e0103bf0200061f01be040203000702d7010601d401b7040103000507018b01000601da018a010009048c01fd01000601bb01050a01ed010009048001e30100040e0103030200075b01dd010005019701db010006038501da0402000668010301003b01010a028201f8029103000a018b0105af0200050d0105ae0200040d0104bf020300056101be040203001701ac01d901000c01ac0103b50200060801b4040200066b01ad02b5008205001b01010a2201d302a9030004080104bf02a600820600145d0104a7040295020107000453019304030300040d0106420103dd020300052401dc0401ef020100020301ee04040d00061a010403080300086101051a01039504010400064f01030100044f010309000000050007018b01f90401000005e6eea4b7a493b90789b2c080e7cd119c88e4db199fd0a10390ab06c53f0907010a2700072601f50100061501f401000d2601d50100061101d40100092601cb0100061501ca040200050d0100800203080002bf0800061101be0100041101050f01b7020200050a01b604020300070a01b10100060a01020302af04010600410101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block42 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨109,1,false⟩,⟨191,1,false⟩],193,2⟩ : Box) :=
  MK (.nil) 42 442 0x20305af02bc06000802f4010501d901c30100041201041e010902ca01e3040103000702da01e301000429010a2d0103f30200060801f2010005460105140107018a01c10401030008340102030203040009048201f50100057c01eb0100060f01ea01000603e30102e102000603a701e00100050182010401010301004101010a028d018802940082050004080106a1040104000a3f0105c9020300056e01c80100040d0104d102000601c501d0040203001301eb01e701000601eb01e601001602880103b702b8008206001c01010a1a01059102ab040004080104fa02a80082020700074701054a01ef04039cacaee5c0f8ed14d8aabf9dbfef01b7a2c9e7932ae1d6db0caddd1e91510108032400052b01b7040303000c640109000303040006200104b9020005430104b80402a5020107000456019c040403000a018301052701e90401fb020100020301f40403000e00114a01039f0200050801039e0200151d01fd0100062d01fc04020004000618010a0801082f01052701020100042701c50100062701c401000427010303090300050101051501bb04010300040d0100800303080002b5020000020302b404021100430101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block43 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨109,1,false⟩],175,3⟩ : Box) :=
  MK (.cons zv08Block39 (.cons zv08Block40 (.cons zv08Block41 (.cons zv08Block42 (.nil))))) 20 520 0x203048503bb008208000703e701f602db0300054901e802940300054901d9039703000849010190f602fb0500043c010803b8010401000d03b801056001b900820300072e01fd02d90300057901e40293030005028801bd039203000801d10143e102f70400084b010401000602f001b902a30300041e0106ab02b604000431010401000b02e001045f0103ad0200057d0187039f00820500044d0108dd03f3040006018f01d803e203000f018f01f802d0030005018f01f1028b0300041201149702fc040007018f01ef02db0300041801118c02e400820600081c01020304a102c50600041e010d8802db040013019f01a503ab03000501e3019f039d03000501e3018f02c903000501e301af048803000901e301d103ec0300041b0101acaa03dc050006340108300103f302ce0400056c01e5028a030004120113c802f80400072801dc0202000501ae010cd802e004000416010601980102ce02810400054401a702ee00820500051e019102c30300042a010aa902d80400070186010c4401b103a7008203030408000438018502cb030004080102db0287040004300112f002f100820600041e010a9102da00820600060e0104000203030307070007440104240104b303a40400040801049903970400040801039602c4040004140116de03f40400061401020308e503da008202036c8003cb008210000c0e0103030200150101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block44 : CB (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨109,1,true⟩,⟨163,1,true⟩],211,2⟩ : Box) :=
  MK (.nil) 42 471 0x2030200080394010e560106e50403b7050005560103b204030005000803a9010a02aa0103000008ecffd5a0c2fbf906afbba2d3e5990193abb4e6b101ed90d4d35ce99571a13f0724000501b7010c01b50105910402cb05000601b501c801000801b5010303080002ab9699c5cdba8f04c6b281bfe3d903c8c5dfdac501a1ddc3fb558ad121a76d150826000602820102030903000c6701cb04039ac69aedcdb0852dcef4e1c1be9d01bff9c8f4e9913ee6f3fbc51cbecf32f501d91d07010a032900054301a5010004430109ffedddf8acf4bf12bd969be594d721a28ad8a3e70a96b1c1e701ca889902a48b068f1303010a27000801010501e601bf0402a502010600046d019f040303000927010471010a4b01f50100044b0103e10200066501e0040203000a6f0103938da4fbacaffb04e68daddf8ecb06aa94a1a7d901d1c680b701a7d5f75495058b3108000026000b1401c704010300054301055a01071d01b70100051d01055d0103af020300050a01ae0402030006500103a9040100050005080102030800020300800403080b00063601f70401000400062a01f50100061301f4010004130104030200051701ef020200051201ee04020300040a010403090300050b01020302dd04010600490101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block45 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨109,1,false⟩,⟨163,1,false⟩],171,2⟩ : Box) :=
  MK (.cons zv08Block44 (.nil)) 55 569 0x20306ad02f000820800040d011fa9020004790119e10200050f0119e00200062d011101000631011101000531010ac302000604e901c20100041101040302030705000670010701000570010301000520010685020006038c018401000503a101f1010006039401f0010006500106330104f70200063b01f604020300071601d50100061601050a01af04010300070e019701000665010701cf018901000443010483020006080182040203000501ba01030303000003bb0700061301ba01000a130103b7020300050e01b6010006028701070a01af0100090a01970100040a010508018f01000601c801038302000408010203038202ee0600300287013401d90104a002c3008200000403080b000540011a81040d8305000517010d800403000016870800051f011686040b8f05000501e2010b8302000c01ff010fab02000527010faa02000427010501fb01eb04010004000801a10109370106db020005080106da040204000a01c30105e70200060d01e60100040d0105d5020005080105d40402000006000a520104e202ea008206002e0101063001319102d9040004080120ed02d60082060004080102030803000d4701040100093f010412010bf10405f90500061d01f804030004000725010aff02000525010afe0405c5020600044a0105bf0404000500050801030308000203008000000983020000020309820402f5ddd9b9f9cbbb06f3a6bcb3f0ad1cc6d5fbdfd728d4b893ff09b5d99508a9ef10971f09010a030100020304c1040444001f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block46 : CB (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨109,1,true⟩,⟨157,1,true⟩],211,2⟩ : Box) :=
  MK (.nil) 45 460 0x41a010601ae0108c10404a3050005270104a004030005000802ef01095d01068902000527010688040385050005270103840200083e01030100043e010702e10105a90200061701a80402db0400061701d40100041701059902000501910105980402d1050006019101cc040403000c0282010900028cabe2f7839fed2d8292a388b70a8bd894b5068b9e8d05d2b907d5310120000b019201054801b704039adaa7daeab0cb3ad685d68f999d04eadef2cae48b109ccc94beb720cd93d4cd26def4a11899ab128913070a033000051d019b04030300085b01049d0200055b01049c04028f0201000203028e04040e000c018e0106e49fbcbaae81f9069fea879ac6dd04f0e0b8e2870289f5a3dd6299f53f9b3120000501d5010a6e01fd04010300091301eb0100061301ea0402030008018f0103df0200060d01de0100055501d90100061d01d8040203000f0181010415019b020200051e019a040203000a64010501010309020009460103910200054601fd020200053901fc0402000003a09dbbdad8b6fb049ded93e9bedd06ba95c8d1d901d79ee6a30181b8a535d31d0907010a2a00040a0106010104080102f5040100050005080102030800020300800403080b00520101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block47 : CB (⟨[⟨3,4,true⟩,⟨7,4,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨109,1,true⟩,⟨157,1,false⟩],189,2⟩ : Box) :=
  MK (.nil) 52 432 0x701e00165dd0200062a0122cd0200050d0122cc0200040d010fa902000541010fa802000441010403020304000503bd01ef010005019901030100090e01ad0100083d010503b4018f0100061f01062d0105e3020300050a01e204020300071001b504010300073e010603a101830401030008130104e50200061b01e40100061b010701be01d10100041b0104c90200060801c8040203000501a901030100050801ed0100072d01030100071d01df0100041d0103c3020300051001c201000601fd01040101050801b701000602870103a90200040801020303a802fe008208005a01010601b00104ca02cf008273f3080005370173f20412cca08cf881c1a3589493b8cbf4991d98989faded0cc0e488a356bbc74f993f070803260004170139f9020004170140af020005330140ae04209f0500051c012097040404000743010731011c9d040e9302010002030e8e040300000df712000508010df604020400061a0104030803000d310108b10200081f01030308000783020700040a010782040200050005120106e702000612010080020308000600050801c7040100000203059d02fa00820d002f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block48 : CB (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨109,1,true⟩,⟨149,1,true⟩],191,2⟩ : Box) :=
  MK (.nil) 59 381 0x8580138ab0200051f0138aa041c970500051f011c9502000c0196011ac902000577011ac8040dad02010700041001a404040004000b2a010dc10406ed02010700045301e001000b0288010d22010601b501089d04049d02010700046c018e040303000733010c0281010501ca010602d90106db020005430106da0403af050005430103ad040404001f0287010601930109440104e9020006018d01e80402b7020500056801b404040000058da2b286a2b5fb0290a4e1ead08701d7aa85c68f06ef98c505ebd106c51d0907010a0000022b00054b01054e01cb0403b2faaa83e087b130aa84d5e080e901ee96cdc5b7fb0287f9a18c9701e78cc68102e2b2ad5ea53f13010a030100020302a504030037000a2b01030900000004b3070005080104b2040204001a410103d9020300051201d80402000400062401083401b50401000400062a01ab04010004000618010f08010303080002030080020308000c00040d0103830401000002fd020000020302fc040211006f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block49 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨109,1,false⟩],149,3⟩ : Box) :=
  MK (.cons zv08Block43 (.cons zv08Block45 (.cons zv08Block46 (.cons zv08Block47 (.cons zv08Block48 (.nil)))))) 55 867 0x20202e503e60082020202ef03d60e0004080111d706de04000504d2018904d803000537018f8305eb04000f04d201c702fc008205000504ff01af01000504d201fe048e03000904ff01e603890300051b01918403e10400081b01062b0104b402f00400050480018caa03d104000b04e301a5039b00820500040e012deb0200040e010810010eb70200075a010f23010aa902000508010aa8040204000a3b010203020006120109048e01b70100041d0104230106850203000503fd0184040203000422010503ae01d90100052c01040101030203030009018201c90100040c0103030200050a019304010300076c0185040103000502de01f103990082020303ef039800820d005001010702c301cd02e1008223a5070005270123a40411db05000503830111d202000b03a0010915010d9902000508010d980200141d0109d5020005080109d4040204000602c90102030803000b02de0106e20394008206002401010701cc01d80100067d0123cf02fc04000e03f9010a04960104040103010005049001039d03d904000502c301a203ca0300050382018a05f0030004080107d604c9040005370198fb059704000f02cf01d302f3030005029801d902a70300052d01f003e30300082d01058402ff04000502980194e003bd04000d02cf01d3029d030004140112c603d304000902a201be02e603000422012fbb03af008206000801f00106c4038004000801c90130e102e80400040801229d02e5008206000c4a0104010009420112b50200051d0112b404090400064201099a040400050007250110010006250110aa0408990500052501080100042501050801030308000203008000000cab020d00045c010caa04069d0201000203069504040e001601011401aa0103c103d00082020203c003c10c00053701e802e50300041401148905b3040008370107e004be04000537019ce704e704000422010a350103ea02ec040004080102e602a10400052d01f703c90300092d01f802f803000419010197b603a7050006180106140102d702980400041401139203bb0400061401020304c802e0060004210136ad039b008206000a0101081f0102027601c00500052301a902bb0300041b011fa602ce04000a23010403070002027801b90900040801048302b0008202030cb902c300820000100004040100000303070500140101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block50 : CB (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨109,1,true⟩,⟨137,1,true⟩],229,2⟩ : Box) :=
  MK (.nil) 62 364 0x4350115af0402e2fbf8fee5eca50dd5a4f1efe9852987abf7bbdf1a8adbfaa52584fcdb3bae931c871b0828000552010ad70403040016520100000d0300060390010db60402f38693e7dcb7e310c890a6edccfb2cd1cff59ab91ec9acaafd2bc49d9310daa305d30907010a03012c00044f01db040403002301e5010535010802c20107c3020005390107c20403e70500061401e10100043901052501fd0403c10400062501be040303000b5a010501ed0106c5020005350106c40403a3050005350103a2040404001167010f2501058d0200052501058c0402cb020100020302c604040e0009019301041301041701cb0100061701ca010005170109440104b9020005080104b804020400193f01062701044901f50100064f01f40100044f010303090300040101062201e904010300073d010a0801091201051b01c504010300061b01030308000303060004180103b7020005080103b604020000020300800203080d00740101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block51 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨109,1,false⟩,⟨137,1,false⟩],139,2⟩ : Box) :=
  MK (.cons zv08Block50 (.nil)) 47 447 0x20201f103fb06000532018103ea03000408010eae0887040005028701ee04f20300042201799007bb008206000b02b90102038b038d0082020202b902bc0d0004140111bb04ee0082060007029d01d0039a030005210187a404b0008206000a02840110c604d40400040801049203800400041701018499049a05000601a7010561018503af008205000411012cf302000508012cf202000a4001020100053e010caf0200053e010517010aff0200051b010afe04020400062b0102030200085d0109f7020005080109f60200052501040101030100051501f90401000003030700061301068302000508010682020006130104210105e50200060801e404020300055e01bb0100040801020305b803d006002201d4012601b40104f703800082060004370105afdf0413e8d8dabb99c8f32dd5e08387ebdf47a0a5cc9ebf399d99c38f0a85ba8902d89302850908032a0004280103cacb0403050012270122dd02030004120122dc0411bd020100020311ae0404000f000618010b08010d4c010544010bb903ca008206000d010117360102032dad03af0600040801248a03ac0082060004080103030800020300800203080b0016010100030300000500 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block52 : CB (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨109,1,true⟩,⟨131,1,true⟩],229,2⟩ : Box) :=
  MK (.nil) 72 323 0x4130101e7b70473dd060005270173db040304001227011f9d02000557011f9c040fcf0500053a010fce02001b0184010d6c010601fb010b850405c50500051d0105c204030400061d01000009f70400062d01f60405810400062d01fb01000962010701b4010a02c4010987020005350109860404cb050005350104c302001e6f01047e0106c10200051f0106c00403a30500051f0103a0040404000a01a10105d90200061b01d80402ef0400061b01ec0100071b010005bd0300054f0105bc0402e1020100020302de04040e0011450111019501030302000404010303090300040101062f01d70100042f0104c9020300052201c8040203000734010a08010e1201950100093e01071201048104010005000e1a01ef04010004000608010b1a0104080103d9040100050005080103030800020300800203080b0001880101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block53 : CB (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨109,1,true⟩,⟨127,1,true⟩],283,2⟩ : Box) :=
  MK (.nil) 60 397 0x41d0100000cc104000501b6010cc00406a9050005340106a0040404000f01ca010502e801020302000601c6010b4701a504049d04000647019201000447011698dad1a1f082912bfbb6b2e893e315bd958290e104b5d0beb703b782c306bebb04cd1f03010a27000502de010b7b01088f0404890500051a010487040304000c01b60107e50403f30500062101f2040303000502ad0107430106f1020300051401f00403bb0400061401b804040300062c0106c90403a50500052c0103a4040304000e01c101040100072401092201f30402fb020100020302f904030d000e01b901072301bb010004230105a7020300051601a601000e700106100105870200052001030100091001f701000564010a1f01e30100041f0104db0200062d01da0100062d01090000000400073f01c901000c3f01030100053f0104b3020300051a01b204020004000608010a3f01060a01950100040a01040801048f040104000c1b0104280103fd020005080103fc040200050006100107080102030800020300800303080b00700101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block54 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,false⟩,⟨109,1,false⟩,⟨127,1,false⟩],241,2⟩ : Box) :=
  MK (.cons zv08Block53 (.nil)) 37 519 0x2030fa105cd060004080103de038e04000416013cf004fc04000601a9010502c201e503bf030004080104fc039e0082060006620159c9020004240137bf0200050d0137be0200040d0128d902000601d401d80100081b0123ff020006019e0104030ed1040006038e01d00100042101050384018b0100040a010503bc019101000479010adf0200062101de040203000704010501dd010a27010a8102000508010a80040300055801098c049700820203098204960c000c79012602fc01010100046d0185fd040104000a790145d5020005170145d40422ef050005170122ea020004170128df020005620128de0414b1050005420114af020006019c012093048f0082060011010105018a012bbb03ec0082020325a703e900820e00041501059c9b0402ce8f070005200102ce8d040305000a59011d8702000517011d86040ec502010700046901c30100043a0115ef0200055c0115ee040382e1adc7c7cb9105df8d90c3eccd0e95c28dc7c511c3e3e0b516a486bf24ff81038f1f082800055e010af70200085e0102030800040004120110d30408ad0500055f0108a9040304000842010e9f02000542010e9e040394eeecb3c1938508b982e09bd6e90a9eb9f996ab03f897f2f904b4ba8d02d4a903b91d03010a032b00041d01078f04040400040b01008000000d8302000002030d820406c7020100020306c104041900250101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block55 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨109,1,false⟩],113,3⟩ : Box) :=
  MK (.cons zv08Block49 (.cons zv08Block51 (.cons zv08Block52 (.cons zv08Block54 (.nil))))) 48 479 0x20304cd03d2060004260123de0584008206000940010504010303070002030600055201d0039c03000408010fba05f404000552019903aa030004240179d7059a040012039d010646010c87089e04000408010596058004000416016ad208ee04000426010702ff01ed0396030004080110af05b5040004080104b003a304000418017fea04e9008206000a7001108605950400051e01f4038803000416013bb604cf008206000901b701f003b800820500042e01043a011a890200050d011a880200040d0114cd020005430114cc0200044301061001119302000410010201000401010501b50109ed0200061401020302000a6501088b040104000801d90107d50200060801d404020300044a01078f03f70400044a01078903f6008206002001011c5e0105810392008206000518010f080103030800020300800203080b0005340116a3040b9302010002030b9104030e00042201129403f000820600160101064e012db203d00400056001e203ce00820500070101096001052a0102028803f700820403040a00051c010398038a040004080102be02b9040004260111b704da0400060c01020368b904a00600041a010618010400020304f502fb00820203258603a300821200040701040307030007090103030200130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block56 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨103,1,false⟩],271,3⟩ : Box) :=
  MK (.nil) 32 543 0x20303ee02f3060005018601ce02e7008205000501a6019d010004120106c503a104000602e80105c4038f0400056c0185038403000a46010501aa01a201000703fc01bf0100050801c402ac008205000502ae01ad01000b7c01e301000701c8019b02990300054e01bb02a703001303ce01dd02ef0300057201be02e30300050801f3039a0300056a018803880300056a01d202fe03000d7201a4029f0300050801e502bb0300050801b802a9008205000501bc01aa00820300094c01d302b40300054c01af02a4008205000f02dc01d201000701d601b402e00300055801ca03960300050801e903850300055001b902fa03000d5801db02b80300050801b102a7030005018601b502a8008205000608010d028401bf01000701b601a202df0300040801058703940400050801b603830300044e01048d02f90400081a01050a01ca02b700820500052c01bc02b003000c01da0104140107000203038402dc00820403040d000c3801fd02da0300053801e402cf0300050801e102fb0300050801b302ec03000528019a02e30300123801055001d90100076e01ce0100050801d302fa0300050801a802eb00820500054601e201000630010f5201e102d70300050801b002f70300040801038b02e80400051e01f602e003000426010e2401039002ee0400050801f002e00300071c01d801000a1c010303020004180102fb02ea0082020302de02dd00820e00080e0102030700040306003f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block57 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨103,1,false⟩],241,3⟩ : Box) :=
  MK (.cons zv08Block56 (.nil)) 26 572 0x20304a003890600053a019302fc0300055801eb02ae030004120113ee03cd0082060004180107a803b704000418010aeb03aa04000d02d301f802b403000502a9019e02d803000508019202be0300051e01c602c403000b02d301f802d00300051c01df01000702a501ab02bd0300097901d902a30300057901cb0100060d01ca0100050d01c10100061901c001000419010703e801b50100056b01af01000602af01ae04020300070a01a904010300072401a7040103001201010f028901ce029f03000901da01b3029503000702ef0192008203000726010701e3010401020005019c010301000b6a019b04010300042801008002030805001101010e02df010702c7018c01000418010602d501020304a502fd0600041201048102f004000701b101c6039f030004180106de039404000d01b101d002aa030005018701b602c90300050801e702b40300051601fb02b703000b01b1019d02c20300050801ba02a0030005018b01e802b00300062f0105019d01980100064d01029f0203000512019e040203000401010b4c01a302950300090182018f028b008205000b019e01057801048c02f80400052a01ea02ec00820303020306a103980d0004180105ee038d008206000b5c01c102a70300040801039702c40400050801d702b10300051601e402b300820500083601038102bd0400050801ac029d030004140102d302ac00820600071a019d0295008202030700050e019704010300081001020302960291008208000801010606010407010303070300120101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block58 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨103,1,false⟩],229,3⟩ : Box) :=
  MK (.cons zv08Block57 (.nil)) 31 760 0x2030490039306000556018503860300053401fe02b6030004140114f403e50400086e0108a603cd040004180127b703be04000d04ea01aa02bc03000501ff018d01fb0300052801f502e50300072801c702c60300052801d402d0008205000901b901fc01f303000503da01ac02dc008205000514018e02b103000503fe01a602c800820500071901a502ac03000505c5018d020200050a018c040203000703fb01870100040c010704cd01e30100052901d90100060801d8040200062101030100096501cb01000904ae01c301000501cf01bf01000601db01be010009028301bb01000a02830122049e0101ef01ed0400050389019502a800820500097401ee029d030005028301e4029a008205000704ae01065a01d50100045a0108fefef0c7f4faad29f1968280edfd1aa4b2d4c2b713f0b8f69704d1d1cd04f8e5510703010a000003f3bf8d80ee9cb9038fc79da9f29904d3e39dcebf11d5a2f137bb018503010848000d039401d101000b03ba010601e301b70100060d01b60100050d01af0100061b01ae040203000c039401090100040f01a501000602ad01a4040203000701ee019d040103002901010c4a0187039003000436010401000468019802b9030005018e018201f90300043601059a02e0008206000524019a02cb008205000614010400020302ce02970800041c010701000702cd0105500192038b0300052a018c02fe0082050004720107d703ba04000418010efc03ad04000828010554018b02b5030004080104e002da0400050801a602c00300051e01f402c60082050008770104b002d1040005018301f102ab0300047b0103d302be0400096701f202a400820500051201ed010006770104630102030200050a01b904010300073501b10401000400047b01ab020200052601aa040203001801010b5a01e602a000820500071a01c702960082020302bf0293008203030303091200083401bd04010004000618010f08010303080002030080020308000303020f0009320102030295040106001601010c0e01030302000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block59 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨103,1,false⟩,⟨211,1,false⟩],213,2⟩ : Box) :=
  MK (.nil) 40 447 0x20303e302c9060004080102b1028604000412010aa702fe00820600053c018402d40300041601078102e600820600090191019e01fd030004120108d802f400820600052201c401000414010203069c02dd008200000a0005018a01a702be0082040302030900050f01fb01000531010303d10300062f01d00100042f010b1201c904010300051f010301000901fb01990100042c01038b02000601b4018a040200060701fb0100061d01fa01000601a501097801ef0100051701e90100062501e804020300076101e501000601900104030200050d01c1010005018201bf01000601fc01be040203003401010f028401a6028103000f5f01047a01ef0100066501ee01000b6501062801c50100047201052801b900820300140101074a01cd02ad030004080103be02aa0082060004080104030803000a3a01030900000003a50700061501a40100084101030308000387020700050a018604020300063e010381040104000a220102df0200060d01de0100050d01d50100062901d404020005210100800203080500060a01c704010300072501bf010004250102bb020300051801ba040200000303020309000c1201020302b7040106003b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block60 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨103,1,false⟩,⟨199,1,false⟩],201,2⟩ : Box) :=
  MK (.nil) 42 476 0x20305a302cd0082080008660105028101f701000421010403020006290104d1020006029b01d004020300044f01050a0197040103000702bd01075501094501cf0100052901bd01000603a201bc01000603a201051001a70100061e010902cd01990100040e01030100080e01910100060e010701ba018d04010300050193010303030300071701e10100056f01df010006039801de040203000a03b4014401010702dc01dd02900082050004080105db0401040011018e01064d01bf040103000a01a001048902000655018804020300077701ff04010300056f01d802c8008205001c0101051d01e502ba030004080104cc02b700820207000701a80104c5020005650104c40402a502010700043c01a204040004000801e3010953010301000c2601dd0401ef020100020301ee04030d00062f010303080300046c01030002000a5301b7010005530105410103b1020300054001b001000c4d010ae9c4af80ccc8ef0ac9e3e5c8a8fb02dabbfdbcf169e1d0bd0cbfe313cf01bd2000042a010303030309000000080006290103850200053301f90100063301f801000b3301060a01e90100090a01df0100040a01050d01d90401000002d7070005080102d6040200050005080102030800020300800403080b00420101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block61 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨103,1,false⟩,⟨193,1,false⟩],195,2⟩ : Box) :=
  MK (.nil) 47 664 0x20305ea02d6008203030a000502ae01f30100065f0109039801dd0100052301030100082e01058d0200051901058c020004190103030200050d01c70100042c0104bd02000602aa01bc0402000665010301000504de01f30100062d01f20100092d01dd0100062d01050a01c504010300071701b501000504a901ad01000604b101ac0402030007019001a7040103000501c10103020303000904e501f50100051701f30100061701f201000904e501ed010005019e01dd01000604b101dc01004c0582010b03be018e0299008205000c02f00108b5020004270106b902000601b901b80402030017028a01f7040103000a02b70104b7020300050a01b6040203000701c701ab040103000502a201fd02d100820500220101054c01ec02c2030004080106bc02bf008206000801dc0109b488ce9dc68edb1fcbfdc9c5e1852a858a80fbb1259581d98326a7dbc513bcb527b73909030a2700084b01068b02000501bf01068a0403a09487fcfccf9509dca6f4fbd39303e1ee9fbcbf05f0d2d3bf08d298810ddfcf10f31d03010a03012c00047b0185040403000601a5010403090300060101062401fd0402cb020500054701be04030004000801df01066601073f0104830403e3d6d0bfa2efa90797a7b3eed08508dee1d9ede70eded6d0df05f0cfd303b3d901bd090803012a0004690181040303000627010303080300063c01d70100043c01030309030005290103d10200061501d0040203000b27019f0202000512019e0402000525010a2b01038f02000c420103030200051501ff0100061d01fe0100085101071701f30100051701ed0100062701ec0100042701051d01e904010004000508010201000408010300800403080002c50900060d01c4040200040501c3020000020302c204020a004f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block62 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨103,1,false⟩,⟨191,1,false⟩],193,2⟩ : Box) :=
  MK (.nil) 50 500 0x203068102d900820309000b1b010bd902000508010bd80200051b010d03d20109bf020005080109be02000415010803bb0107870203000502f8010904dc0104670105a5020006029301a4010008110104cf02000603dd01ce04020300063201041e0103d1020004000502df01050d01c1010006049401c001000804940107018a01b10100051f010401010302fb0300061901fa01000603f101050d01e3010005019401dd01000603ff01dc040203005101010a02cd019f029c00820aef07000508010aee020009390107410108f70200040a010501b401df040103001201db01058f02000601b4018e01001402db01050801bd040103000501b9018b02d400820500220101071801f902c5030004080107b902c200820600041a0106019f0107a10403d30500062f01d0040303000973010501ba01020302000a01fb0106ad0200051d0106ac04039902010700046601960100061d010455010595020005270105940402cb0500062701ca040400040011590104930200055901049204028d0201070004610189040403000f2201043201074101052d01db04010300195401093c010387020005270103860200042701030302030900000700063701fb04010004000a1d01f1020200052201f004020004000508010201000b080102030080030308000000020302c704011000510101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block63 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨103,1,false⟩],191,3⟩ : Box) :=
  MK (.cons zv08Block58 (.cons zv08Block59 (.cons zv08Block60 (.cons zv08Block61 (.cons zv08Block62 (.nil)))))) 19 619 0x20303db03b9060007018201ab0082030004520107f404a104000537019eff04a904000c5101045d0102da0200055d01d20293030005019301c403a603000415010504ac018002e503000502c50192bc0389008206000a1c01020304c102ce0600041e0171cf02fe04001301a201e403b703000501e801da03a90300053601f202d203000501e801a404dc03000901e8018d049e0300041a0175b604a104000f01e901e902d80300057001e10292030004140113aa03a10400092a01ff02e403000416015ad1038404000b01e901ca028903000546018b039503000901bf01af010006740122ad02fa0400070189010e4601b300820300072c01e302d40300054201da028f0300057901f80398030008420120ab02fd00820600050e010601ff01030702000c01a101ec03b003000501a101e603a20300053701f802cd030004140114ce04c104000901a1019a0402000501850101a0dd048b05000a5e01054401ea02d303000501b201d6028d030004140112e00394040004140105018a01c302de03000416010dc602f9040004160106540102c00285040004120111c5038900820600061e0102c80200041e010af102ef008206000d4401045001fb03a40300050801f1039603000572018002c30300041401159604950400041401042001089503f80400042c013ab103e7008206000701010b54010497039900820600062a0103c102c004000548019c01ff0300042201079502ed00820600042e0105b302d6040004180104160104000203028201f30800041e010384029f0400041e01040100052201061601020301f701ef0082020302f3029c0082100004040100000303070500160101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block64 : CB (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨103,1,true⟩,⟨163,1,true⟩],229,2⟩ : Box) :=
  MK (.nil) 46 439 0x43d01065b0107ef040396e1f5a2bc988107e1c7b3b2c7ab2193a6afa0e34ab1d9bf95569fa6b92febfb76a50108032900053801f7040303000703c3010501bc010203030308050005040108039d010d3b01d30403af0400063b01a90403030004600112aed4e0d3c3cfd53894a3f38ed10fc7f7c5a904de98cb04c5e501a3061d000c01880106bb0403a30500052501039d02000b490107230105ab020300052401aa0402db0400062401d5010004490103030403090500045d010b3f0105830402cb0500062501c1040303000a5c01040100063701d90100063701d80402b30400061a01ac04040300060101072701bd0402a5020106000447019e04030000050006410104ad020300050a01ac010008510104a50200160187010b6501d304010300050196010a5301cf0401030008690103c7020300050a01c604020300073601ad010004360103f2d1bb9b9dafe116b6daa2cabed714fc98c4ddc116e3ecb19b0199a0bb02f4dd39150800000303092900082401a301000824010203080300051c010403080300042101030100060101040801038d04010400040d0100800303080002fd020000020302fc04021100550101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block65 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨103,1,false⟩,⟨163,1,false⟩],187,2⟩ : Box) :=
  MK (.cons zv08Block64 (.nil)) 49 496 0x20306b90398008224c70a0005390124c6020004390104030200061e010daf02000412010301000b2b010a990200062b010a270109e102000602e301e0040203000501a2010410010602e301b10100086701051501e90100061501e80100052c01074001069b0203000502c1019a04020300071f01eb0100041f0105d1020300051201d00100060290010a01b10105c304010400050c010301000b1001c1010006310109018d01bb010004170104af020300050a01ae04020300077601870100040a01050801f9010006019a0103e60200040801020303e40395008208002c01012a019701048902cc040006019f011dc1040ee1050005019f010ee004030400120295010501f101a5040103000a019901050d01c70100041f0109970200050801099604020005000801e40105380107850401040004300106c303910082060024010106260131eb02fc008202031fbf02f800820e000414013d81041ec305000514011ec0040304000622012af50415bd050005620115ba02000845010303080300073d0104350117930402dfbe97cde5f5cb08e6bda4effcff189bdf818ed7038ed6e2f701d4aad50185b901c70908032900041d010bc904030400061d0100000cc90205000412010cc80406a9020100020306a40404000f0005080104030800020300800203080b001e0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block66 : CB (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨103,1,true⟩,⟨157,1,true⟩],241,2⟩ : Box) :=
  MK (.nil) 47 489 0x30300000df1feb4ab85938d05b5d9c5d5cbaf0a93dbdcf48102e2cb8fd345a5a319e15101250006029701ddfefb9cb6afab0bc6898ecaac871292c8d5f6bf04ff96d4c707dd86b703ea8701ab090824000e03f9010881020005470108800404890500052001048002000e470106490106ab04039902010700040c019501000649010502b40109600105f5020300052201f40402fb0400062201fa040403000c01e101093c01b90402dd0400063c01dc01000601bf0101fddf93c6ecb3e14a8ab3f8d08f03b1fcdda149dadf018bb7058b09031d000d01830105950200094601ca010004460109b497dcbdf4e99907d9f486f7a9bb01f9ba8feefb0189a3e3d50389e88501beff67220006430104030903000c3d01ff0402cb0400063d01bf0100043d0108cd83defaf994d30bad92f4a8feff01a797bdf08f2be595e509c29d02d709072000097d01052701f50402bd020100020302ba04030d00125201048d0200050801048c0200093501055501043a0103fd0200060d01fc0100050d01dd0100060d01dc0100040d0103d10200064701d001000b4701051801040308000005000a1a01b50401030006270103010004270103090200050101050d01a104010000039b07000615019a040200050d01008002030800038f0200000203038e04021100570101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block67 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨103,1,false⟩,⟨157,1,false⟩],195,2⟩ : Box) :=
  MK (.cons zv08Block66 (.nil)) 47 460 0x20306aa03aa008204030203169d0e00050f01169c0200040f0103030ed30400050d010ed20200040d010de10203000502d001e00100072d01056a010c01ee0109bb020006270105049501c701000602cc01c60100063d010d12010555010803ea010502ae01890100040a01050d01e10100041b0106cf020005080106ce040204000524010301000514019b0100052801040101030100087c0105810200090a01cf04010300076801bd04010300056001a40100040801020304a203a9008208004f01010502c40102d9008201f5e5070005280101f5e4047af306000501b6017af202001401d30113b5020005080113b40200043b010c7d010daf040104000659010ccf04010005000901a201050d01f504010000088d07000601c9018c04020005690107b903a400820600270101051a0131d5038e040004080120f5038a008206000866010412014ae50425b30500051d0125b20403000500072d01148d0200052d01148c040a8902010700042301860100082d010401000708010203080300051d0100000aa50400052b010aa40405930500052b01059204040400041901008003030800020302030a00081d0108a7020000020308a604049d0201000203049304041500230101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block68 : CB (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨103,1,true⟩,⟨149,1,true⟩],211,2⟩ : Box) :=
  MK (.nil) 65 340 0x41301019f8d044fd10600052a014fc604030005000e64010d2a0112cd0409a90500052a0109a60200182a0106028b010ca3040693050005018b010691040304002302810107480107930200054c01079204038fe49ba8a9fdeb308df9dec8fc9d16f097e3befd25f0ac88a549a290ed18c3bd168f3f07010a032b00052701c9010004270103030303020306000a02950106d50200061f01d40403af0400061f01aa040403000a4d0106a1020005350106a00403910201000203039004040e001c019701052201f70100062201f60402bd02030007000b310109010007019c0104b9020300050a01b80100043d0104080104a704010400194001062801053801000100043801e70100060d01e60100040d0103dd0200062b01dc0100082b010201000a08010a1b01030900000003bb0700061501ba040200050d0100800303080003ad020000020303ac040211007b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block69 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨103,1,false⟩],149,3⟩ : Box) :=
  MK (.cons zv08Block63 (.cons zv08Block65 (.cons zv08Block67 (.cons zv08Block68 (.nil))))) 49 906 0x20201f603f406000532018903e303000408010ea907f9040005028101fa04e9030004220178f207a304000f04d0018e0387030005049d01b602b703000504fc019b04e303000904d001c503950300051b0185c404a7008206000a03da010506a901fa01000503fe0180d1049304000601a701056d01b103b5008205000603f701051401229b040104000849010201000556010201000907cd010bb302000511010bb204020400060385010a9b02000515010a9a02000628010607a3010901000601a40109a4040300040b010401010306d103000501910106d0040200000303020300000c00070a01e30100040a01050801c70401030004580105a203cb0400045801059e03ca008206004401010702b501be02eb00820500081f017ca50203000412017ca4043e9b0206000443013e9204040400114301057f011bfb0415afc586b1f2fda539fcb6bdc88ac509c78eaca9a13e8f9fa71f96b94aeb09030803010002030dfd0403002e000618010f080103010005080100800203080002030acd03c400820e001c01010c610125a30303000504b701228f03a704000447011101a7010603cb010703860102ba03e7040005019d01c603d703000408010ffd07aa040005019d01c504d9030005019d01838006a404000f019d01a102fd030005019d01c602af030005019d018d04aa0300092c01da038a03000418015c9903f804000d019e01bc02a50300053e01b8049503000971019c02f10300042a013ace03e7040016019f0102e303de0082020202eb030b00050801118d06030005080106fd04ce04000537018ccf05df04000422010a350103be02f604000501c201c802aa0300052d01ae04880300092d01eb03830300052d018dbc03dc040006180106140102c102a00400041401128003f604000801950104b002ea04000422010182d603cd008207000901010b0193016d01c50300040801049302c40400041d011e8002ee04000c25010401000525016c01be030004080103ff02b90400042a011dea02e104000a3f01043b01070100044901b10100041c01030100064901d802e50300054901d9029c03000549019a03c803000849010191f603a50082000800070e01040004030305000b5801020203bc03c500820800072e01de02e3030004080102de029b0400042601139403c10400060c010203628703a0008208000401010416010400020303d302ab008202030b8c02d1008200000403071700050701030302001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block70 : CB (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨103,1,true⟩,⟨137,1,true⟩],251,2⟩ : Box) :=
  MK (.nil) 72 292 0x1d01e701093f010fa902000571010fa80407d702010700046701d404040004000b22010d9f0406d502010700047201cf040303000e02c601066e010bdd0405ef050005350105ee0200136e010f250107e5020005250107e40403f302010700060290010401000b019b01055b0106d3020300051401d20403af0400061401a9040403000601880106ad0403990201000203039604030e00113d011101a601051301a70100045401064201059502000508010594020009019a010a080109150104d5020300051c01d4040203000a54010303020304000b3801bb01000b1201062601a50401030014470102030903000701010408010489040104000621010301000f290103f3020005080103f2040200050011080102030080020308070001880101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block71 : CB (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨103,1,true⟩,⟨131,1,true⟩],283,2⟩ : Box) :=
  MK (.nil) 72 299 0x4120117af040bdb02010700042b01d701002001810100000bd104000501a3010bd00405ef050005280105e8040404000901c901047c010301000c2401099f0404d10500062401cf0402000604010701ba010a400108d90404ad050005400104ac040304001957010b7a01040a01060101051701ed0403b70400061701b60403000006cd070005450106cc0403af020100020303a604040e000f01d50108019b01074e01051501e7040103000a530105c10200061b01c001000c1b0103010005230105a1020005080105a004020400143d01047c0104f70200064701f601000947010b1a01052d01d504010004001008010832010a1501a90100061501a80402000400091d01049b0200050801049a040200050005080102030800020300800303080b0001880101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block72 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨103,1,false⟩],131,3⟩ : Box) :=
  MK (.cons zv08Block69 (.cons zv08Block70 (.cons zv08Block71 (.nil)))) 42 712 0x301000606ae01a703a10300057701f806d10300052001e903af030004180170e505e104000d02fe018206a10300051e01c4039403000416016fbf05bd04000a02fe0105e303d2008206000a03a3011dcf02000a03870111f1040100000ff708000508010ff6040204000501e901a004c403000430010dc904c3008206002303cd01c5039d0300041801509b04bb04000c01e7012c840493040004080123b4048e04001203ad012be70200053c012be60402f2a0ad948fd6cd17eee296ceb1e328838fa691c30af586bc8d0992a1b10f95bb058b1f090329000603f50115f302000417011ea50203000501c901a4040f9d04000502f1010f920404000006000702ca010b01011803ca010701b501ca08a40082020204ce05840b000416015fe509fe04000626010503b001d2039803000503b001b40502000502b701048e03a6040004180179c40591008206000a6f010efc05c3040004080103ea02000601c60176db04f400820600085101068103c804000470014cbf02000559014cbe040204000638012afd0200040c010610011ea30200052c01040101030100041c010d8f04010400040801061a01030302000c5f010a9504010400040f010201000702cf0109c1020005080109c0040300055d0108d70491040004400108ce0490008206001e010114490104c2038b04000a51010449010203080033830600054a0133820419c7020600046d0119c104040400041a0121c8048900820600100101041e012d9003e8040004080121f603e304000469010080030308000194a702000002030194a60402ebca94ce99e4b9039ea1cbd582d50cd9aafafcfb5ef1eea563fcf943b701f10703010a03010002034a9304043f000f0101094a010622010000020202de039508000408010fe305cc0400041a013b8204fb0400041a010618010400020304cc03850082020322ce03d7008212000407010403070300070901030302000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block73 : CB (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨103,1,true⟩,⟨127,1,true⟩],349,2⟩ : Box) :=
  MK (.nil) 61 391 0x4200104030803000903a60109eb0404f70500064801f501000c01f201030300007bc3d2bda7eb9d44f3848bf6bd0fe2c6f3d302f1e8a301bdd104811f092100055d010b1e01d50404ad0400061e01aa0100063a010c540108a104049d0500051c010490040304000901a101061c01d90403f30400061c01ec0100093c01081c01b30403df0400061c01d901000554010b018a0107870403c90500062401c304030300066e0103030303080500050101071401f30403bb0400061401b90100041401051f01cf0403af020100020303a704030d000a480106a1020005080106a002000901aa010a480105770105e70200062701e60100054c01030100060101051501db04010004000a2501b90100062501b80402000400081001084501053d0103030800058b0600050d01058a0200050d01fd0100060d01fc0100040d0104f70200062301f60100062301073401e9040103000b1501db0100061501da040200050d0100800203080004c9020900050a01c804020300040a01020304b304010600730101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block74 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨103,1,false⟩],109,3⟩ : Box) :=
  MK (.cons zv08Block72 (.cons zv08Block73 (.nil))) 55 825 0x4140105fa07c204000414013ba30d9804000714010206c507a305000414013ebe0be40400081401089a05e4040004210139b8088f008206000703d9019bc507f400820000080005018601da06fd03000408011dfb06f9008206000508010b59010185d903000560010185d80442f3060005140142ec020008760162f90431c10500051c0131bc0200091c0107018d0134e7041abd02010700045001b304030004000810010d058701030308001fbd06000603e101bc040fe104000517010fde02000417011bd50200052b011bd4040df10500061401ea010008059b011a8f040d0400064f010d87020004330117c7020005039f0117c6040be70500051c010be3040404000e1c011587040ad10500051c010ac3020009440108048a01b904099d040006048a019c01000414010504a4018504088704000604a4018201000803a7010fb30407df0500051c0107d902000b1c010601d601fd04078b040006048801fe040303000c03a2010db006d9008206002b0101390489010501ec01f403df030004260120960688008206000903ef0105040103030700020300000202028603a80e000408010cf806fb0400052001c903b603000418016a8d06a804000c36010d8b06de040004080103ae039a040004160169ff05fd0082060008180105c003d9040004370104c203aa0400083701050196018304010300063b0127b1040100001f8108000508011f800403000577010ac904f00400043701179504ee008206000e01010a110104b0ab04e4008207000401010629012b9604b70082020323a104b200820e000417010391d70401c8f5070005150101c8eb0300080191016ec90437a7050005170137a40200043b0151d10200053b0151d00428eb050005240128e80404040009019b0105019301040308000400051701f70409bd0400061701bb010004420112850200051701128404098b05000517010982020004170110c102030004140110c00408a5050005140108a0040404000614010cf10406bb02060004350106b802000435010433010beb0403cbefd9b790a2fd0fac85f7d3f9f922fed181cac11ea8af918706def3a71ee1130108030100020305f504030000020300800203083800250101101201030302000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block75 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨101,1,false⟩],271,3⟩ : Box) :=
  MK (.nil) 32 446 0x20303f802f60600052a01d702ea0300060182010681039e040005018201df039303000d018201b502a503000558019302c90300050801ca02af0300051601e002b60300061e010702ac01c10100050801a1029c0300055401cf02b0008205000740019b029803000430010f02ea01e602f2030005018a01c702e60300045401020305e303980600050180019e038d03000d019001aa02a20300050801ff02c40300050801be02ac0300052e01d102b3008205000708010e2e01dc02f0030005018a01045201f402c20300055201c802b00300043a01047401020302000d01e001c802ee030005018001ab02e2030004080105e103a40400050801fb03910300056001c803870300087001054001e102c00300054001b902af03000458010301000601ce010701be010700040304000b60018402dd0300054c010c3801fd02dc0300077801d10100040801048003880400050801cd02f800820500052c01ee0100063c010e380102e802da008203030409000c2401b102fb0300040801038b02ec0400071c01e30100102401039802f70400050801f702e90082020302e402e000820d00060101080c0107010005040103030000020306003b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block76 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨101,1,false⟩],239,3⟩ : Box) :=
  MK (.cons zv08Block75 (.nil)) 27 481 0x2030484038f06000503b401045a019202b8030004080101fe01f8040004300105b002e50082060005019001a802d003000e03aa01038f02ad04000903aa01dd029e0300057201d4029a03001203aa0105028401ff038d0300053201f503800082050004680107bb03ca04000418010edc03bc008206000b019101ff02b7030004080104dd02e304000508019a02c10300051e01f102ce0300061e010502da01ad02db0300057701e6010007028201d102c60300095b01f202ab008202060004010103020200061901c9010004190102c10200067101c0040203000901a701b901001879010b5501e502a700820500074901c7029c008205000501ad0199008203000518010f08010301000408010300800203080002a3020a00051401a204020300040c0103030200060101052e019b040103001901010e6c01041c01a6029303000410010501b201055c0103800200095c01d702ad0300050801de02d403000554019802c003000f5c01be02a00300095c019e029203000536019701000454010464010e50010203049302fc0600042e01040100042e01c802aa030004080103ba02cf0082020302fd02bc00820e0006240104000303020302ae029d00820303060002030290028f008218000601010606010407010303070300140101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block77 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨101,1,false⟩,⟨211,1,false⟩],213,2⟩ : Box) :=
  MK (.nil) 42 373 0x20303e803a806000502ef01e3039a0300066b0107fa048c0400041b01019e9903fe008207000d02c201e002cc030004080102b8028804000412010de2038d00820600052c018f02d7030004180108b902f20400070280010503ad0103cd02c10082020307aa02e90082000f000601c401ea02c8008205000423010501b601b10100094001f50100060801f404020300082f0102030200050d01970100052d018b0202000518018a040200000500041101075c01ff0100057601040101030100054c01d30100046601030302003a01010b01f901ac028303000f5a010701840104a10200146a01052801c3008203000f01010c3201fa02b6030004080103e802b2008206001254010404010203090300060101061a01c90100111a01046d010428019f0100095b010a0801082f0109430102030303090500082901dd0100052901d5020200051c01d404020300061c010303080003030203080006010104080102cb04010000020300800203080d00400101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block78 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨101,1,false⟩,⟨199,1,false⟩],201,2⟩ : Box) :=
  MK (.nil) 44 366 0x20305be02d8008208000421010501cf01056401042301059d02000601db019c01000843010501ea01c70401030008350102030203000003cd0800060d01cc0100050d01bd0100060f01bc04020300041f0103af0200060801ae010005019801040101030100050f01f70100046b01030302e104000602f201e0040203004901010602db01e402930082050004080106d104010400120198010587020300054b018601001402920104b70200060801b6040203000570018602d3008205000f0101122601b702c400820203059602c100820d0004040103030903000c0101052401058b0402cb020107000601b901030002000e4e01072401048d04028702010700045a018604030300121a01053301d70401030019590109410103030900000003850800050d0103840200050d01f90100061901f804020004000a2901042701ef020200052201ee04020004000508010201000b080102030080030308000000020302c504011000490101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block79 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨101,1,false⟩],199,3⟩ : Box) :=
  MK (.cons zv08Block76 (.cons zv08Block77 (.cons zv08Block78 (.nil)))) 39 484 0x20303d103b50082080004250103a602000601af0107df049b04000501af019bd004a604000a4e010701c901d601000501af01ca02900300041401138f03a404000801d90104ce020300057801149c038704000c01ad01048502cb04000434010ee702fd008206000c03e4010612010403040303030407000903e60105028001fc01f10300051a018f02a4008205000803b801070100042d01f303970300057301f7038a00820500044d01089703e20400041b0101a0e303d205000f01db01b202bf03000501db019301fe030004120106f502f200820600052c01d002ca030004180105a002db04000801a701043301039602b4040004140104e602d20082060007019501ca02b500820500051101a70100060801a601000601a9010702a601e30100060d01e2010005019401d9010006018701d80402000003030700057b01cf04010300042c012001010c220101f301ef0400092a01041201a302b100820500070101054f01038a02a5040004080102fe02a200820600111d01e90100063701e804020004000618010a0801082701051f01020100081f01b50100041f0102af020300051201ae04020300040a010080030308000000020302a704010e002f01010718010414010303020302e5029f00820303070d0005070103030200170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block80 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨101,1,false⟩,⟨193,1,false⟩],195,2⟩ : Box) :=
  MK (.nil) 50 464 0x203068802e206000501b7010301000a16010baf02000816010d02ff01850100084301051601e9010006160106470109039d018104010300063201041b0103f10200061d01f0040203000701b201dd0401030008260103cd0200060801cc01000501be01050101038f02000603bb018e040203000802c001070a01f504010004000604a501ed0401030005049d01e302df030004680102e202df008206005101010a02f80196029b0300070192010744010acb020004440107d302030005018b01d2040203001201b70105cf02030005019001ce01001302d7010601ac01ed040103000501a401b302dc008205001801010e4201089f02cd040004080107d602c9008206000c7a0106220107910403c902010700047b01c804030004000732010c360105d50402ef0500063601ea04030004000e7301053601020300000400047801000000030009760104bb0402a50500052d01029d04030400092d01106401fd0100063701fc040281020100020301fe04040d00195a010642010427019d0100062d019c0402000400041a01050101051b018f01000c3d01030309000000038508000508010384040204000622010201000a080109120104080102d704010000020300800303080d00520101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block81 : CB (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨101,1,true⟩,⟨163,1,true⟩],211,2⟩ : Box) :=
  MK (.nil) 57 364 0x62d01128f0200052d01128e04098b02010700042301870404030009029b010d2501000009df040005390109de0404f705000501ca0104ef02000b62010d01e601030302000c03a10107d702000502980107d6040399e0baddabf59b10ffa487b4c6ab3f97adae91fd0180afb9cfc301fedfd4830185d28b76f503b907010a032f0004680103eb0404040022028f0106979dd0bc94c5e50aca90c5a5a0ed0c84d7c8fe910beed39c9302fed6812fcd0185090800002600132401a50402db0400062401d2040303000434010432010201000d2e0105830402cb0500062e01c104030004000b3e01020300000005000436010b5f0104e50402b302010700043b01b204030300175501045d01051d0103fd0200065701fc04020004000b32010203090300081001d304010300060101073701c701001137010a2f01091f01039b020300050a019a0402000005000408010393040100050005080102030800020300800303080b006a0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block82 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨101,1,false⟩],163,3⟩ : Box) :=
  MK (.cons zv08Block79 (.cons zv08Block80 (.cons zv08Block81 (.nil)))) 54 782 0x20202bf0400047301020202c903d3060004080110a70798040004080106ce04d4040005370184c8069604000f06dc01a602fa03000505c801c002ad030004140111e404a304000906dc01d003870300051b0189b003f304000f06db019202ed03000506db0185ec03e200820600095a01ab03a9008205000606b701050e0113e90200060e010604cd010ce50200083b01044e010a210107a9020005330107a804020400071201e704010004000503e4010801a00106b10200053601060101030000058105000515010580040204000505c9010502ba0104c1020300050a01c004020300076a01af040103000562019803a600820203049603a500820d004e01010704b0019302cf0082050004120169810434cd05000501a30134c0040300050008250109150111c7020005080111c6040204000f1a010762010be704010000060008500104480103030800020307e103a000820c001e01010c03810131e0038b04000408011f9203860400043d01008002030805000501d301358f041acf02010002031ac7040d001403c8010b6f016701c703000501d801fa02c703000422011ecc02fc008206000901ee010504010403070300047001f902bc0300047e011cc102ed00820600062e01042a01070100042a019603cc0082030600062a01af01c803000448010601000774010301000c2a0102039f03ca00820700041001020201b001c70082040306000403040f00044601030702000c7601c303be03000501f90106019401d802dd030005019401d80296030005019401ec03b80300080194012c92039804000866010801c90106a002e50400053801a7029e0300051601054e0109f4020006018401098d02cc040004220107010012018301c703bb030004120103c003ad0082060004500107cf04a40400041a016bce04bf04000a3601055701d302db030004080102d50294040004140112d303b30400041401043b0104e102e70400041a0121ea03930400091b01052f0104bb02d000820203018aa5038800820f00070101091c01020303ca03b7008203030400030302030303071300050701030302001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block83 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨101,1,false⟩,⟨157,1,false⟩],203,2⟩ : Box) :=
  MK (.nil) 67 511 0x20306bc03b20082080004230130bb0203000502f501ba04020300050e0105260114d702000a46010803f7010703b901ad040103000604010201000b16010801000505c601061a010a018d0107f102000525010401010302030303059b07000603da019a04020000030307000703ee018304010300056001e403bb030004600104e103bb008206004e01010503c5019e02dc008205001001b30124e9020005270124e80412b502010700041d01b401001401b901129d0200050801129c040204001c01c601098c03b6008206002201010801f20130db039e008202031fab0399008227af1000052d0127ae0413d90500052d0113d704040005000e6701092d010ddd0200056b010ddc0406f102010700046101ee04040300162a010601860109f9040581050005410104fc020026018601084a0106a5020005230106a4040399050005230103920404000500052b0103010007270105f5020300052201f40402fb0400062201fa04040004000c2a0107730105cb0402e7020100020302e504030e00196901115101048d020300043401048c0402000006e08ee5e5a2cf9703f68adcacf3d501b8b5e5d39f0397a7cfe943e8b102af1d01080000030309002e00073401fd01001b3401061c01082c01c50401000400062201bd01000822010201000a0801091201040801039f04010000020300800303080d007e0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block84 : CB (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨101,1,true⟩,⟨127,1,true⟩],311,2⟩ : Box) :=
  MK (.nil) 71 337 0xc1c01209504108f020107000451018a01001001d20112e304039ff0def8f2bce528faea88da9fef01a0e9bca7828f01a4edde9fa302aea78af503d0efff01b2a304e113010a03310004140109b1040304000602de0110d10408ad02010700046d01a8040303000f4b011302a001051701fd0405c50400061701be01000443010aad020005018b010aac0405a10500052c010596040404001101dd010d1c0108c30404a30500051c0104a104030400075501081c01f10403fd0400061c01f804030004000d01a50107af0403df020100020303d704030e00073a010c1d01e10100061d01e0040200040011640106a3020005080106a20402000500100801112f0105d5020300051201d40402000400061a01082201bb040100040006100107080103030800020300800203080b00050a0105910200040a01050801f704010000020304ef04c700820d0001850101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block85 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨101,1,false⟩],127,3⟩ : Box) :=
  MK (.cons zv08Block82 (.cons zv08Block83 (.cons zv08Block84 (.nil)))) 23 523 0x203368a13b606000410010c9107840082020203b303ba0c00041a0164e706ec04000a01ae0104150105b103e304000501b001a403ae008205000724014ddd04010400041c010ae405970400042d013598059504000415010c03db010184b6058a008207000a03ca0129b204d804000502ea01f504d10082050004080102030803000426018003030804000c01011a66018c03a503000408010d9e06f60400041c016c8906990400116601d403db0300076601a101000c66012beb04b00400042a0122a404a9040019660106018501b9039c03000501f801ce06a103000502b6019c05bd03001001860105f903d1040005018601b5038f03000c0186012dea0480040004490121e503fa04001601860104230159048a008204030408000579010403070300096701076101046b01f3038b030004080110a3058904000501cb0180df04c600820600083e010401000501ae01069503be040004180104b102ef040005180107600130c803bd040004360120f603b8008203030709001101950104030200040401030307000202029303ec0a000532019e03db03000408010efd07e80400040801069b04df04000422017cbb06e60400083601061c01039203810082020202b002b20c0004140111ba04c90400061401020304cb038e0600041a0174900491008206000a21010203049a02f4008202030182a703fe008211000e100103030200190101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block86 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],101,4⟩ : Box) :=
  MK (.cons zv08Block35 (.cons zv08Block36 (.cons zv08Block55 (.cons zv08Block74 (.cons zv08Block85 (.nil)))))) 45 518 0x4250119ac14d304000503bc01e713fd030004080126fa0cfb0400051d019bd30cb7040008610117e30aa7040004080117a80aa30400056e0180f809d7008206001002ea0107039a018604e903000d039a01051e01338d0fdb00820303020307b605ec0e0004210134f109810400080d0102fbb808e000820700060182011e9307d104000408011c9507cb0082020308000c460154ed0200051f0154ec042ab70500051f012ab6040400050009270137a3020005570137a2041bd30500052c011bd1020020570121c10410e9050005140110e004030005000543011aab040d9d05000517010d95020004430118d502030004120118d4040cab0500052c010caa04040005000610010708010303080002030080020308000c0004120113ed0409fd020100020309f604030000020312fd07a5008218003e01010e01e90103d303e4008202031ebb06c600820e000901cf010922011001e7010bc004c700820403040900050401030307030007019b010cb103f9008203070004060105040104030303020201a901ca0a000412010cb802a900820600057901ab01c60082030307e1029f0b00045d010701010301001d01011177010403040300085b010523017802860300052401e303af0300052401dc03c703000e2401020201840282060004080105f003a9008202032c9103af00820e000810010d01010504010303060300100101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block87 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨97,2,true⟩],113,3⟩ : Box) :=
  MK (.nil) 72 391 0x303049802df06000767010304fa03f6050004670127d905ac0400056f010911017601f303000a1201055e018201ee03000f1e01e5029d0300090192019501e403000a0192010501f801b5028700820306000674018502930300052201ab03c40300041a01318c03c504000422010b01900190028d030004080106ca03bc04000468012cb40303000501d001076e01040c01c401ee0300090c01a401e503000934018e01de0300052801041c01fa01db0082040307000900051e01ca008203000a01c40101d501ce0400046a0107000303020201b201f40a00052001f902f3030004180107cf02dc0400042001070180010201be01ed050004080105a702e00400041c0104ff02cb0400041c01061a010403020004460104b502ca040004240103d602b804000c2401028701fc00820600041c01020303b402bf0600052201f902ae0300093001043a01072a01020302c002a900820203029f029a0e00080e01020302b302a6008208000620010b0c010301000a08010401000904010303020001890101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block88 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨89,1,false⟩],263,3⟩ : Box) :=
  MK (.nil) 49 368 0x701be01fc02e00300055201ae02cb03000e5201063001030307000202038b038f0a00094a01de02b80300054a01dc03a403000501ae0192038603000d4a01c902d90300050292018902c50300136c018e038a0300096c01d202b503000408010685039d0400056c01de038003000d6c01b002d50300052201f602c103000422011201840103a202d20400054a01ec0100157c0190038603000901e001bd02b20300040801059403960400041801049602fb00820600041d01075c018a02d0030005019601d902bd0300145c0107010005120104030200104401020302c502bf0600042a010f3a019702f30300093a01da02fc00820500053201e40100103a010401010b2a01040c018102e90300052a010444019502f00082020302e202d90b000f2201040c01ef02e6008203030400020302ff02ed00821100053401076001062201020303030400042001050601070c010a40010203070300060601052e010601002b2d01030302002f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block89 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨89,1,false⟩],193,3⟩ : Box) :=
  MK (.cons zv08Block88 (.nil)) 28 471 0x20201e003d806000652010501b401e402f20300057001b00402000501ba0177a704a60400061a01054e01047001cd03bc0300044e0129ce02000803cc01111e01f003d403000a02ce0110520101fb03d104000b5201f002ec03000501e001d004c60300041a015e96048f04000f5e01c903b6030004300131bf039f0400043801075c010c5a01a603c403000a01860102f902e20400050186019d029a03000426011086049a0400080186014ce003ea0400041a010a01840106a703a604000458010cb90388040013018401c803b700820403040800045601100184018a02a203000901fa01045801d003b203000658010001000456018802d4030005019401a1028e030005019401ed03e90300060c0102032f8403c206000c01920105c803030005700106c802ed0400133e01d403ae0300093e010301000b220107018601059302fa0400042a01059502e20400105401020202eb03a700820800062a01038a02cb04000408010293028704000422010f8803030005540102030bab03ad00820800041d01042a01020304f402f7060004320104c802e004000e320104260102a302910082030304000303070003030303020304ad02e60082020303d102d000822200040801060100050701030302002b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block90 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨89,1,false⟩],107,3⟩ : Box) :=
  MK (.cons zv08Block89 (.nil)) 37 400 0x30307be05c306000603e0010e028e010da00c9b008206001201ba010fb20ad200820600063a010a01dc010601f20130ab109d0082020203e404a40c0004280120c407ef04001428010602b20102020498049b0600042e0123aa07830400182e0103ea17c80400064a0104df048f0400044a01269b068e040017019401020b8917b305000501f40103010012780129cb16cc00820303020305c603fa0e000432012a9204fd0400164a01040303030705000601a001030100043c010c8e06de040004180163aa06ae008206000b4a01db03ec03000428012d9704bf04001601d801020100057a01028d039204000408010cfc06ce0400041a0168f405e80082060006210106460105f703e3008202032fb3049b0c0013018e01060e01050401040307000400041701041e01070100053c0103ea0200043c0104000203030500121e019e03e8008204030400030304030d000d3a01040c0190028f0300070c010201a301dc00820700041801020306c003bf0082020330e503b200821000060a0106010007090103030200370101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block91 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩],367,3⟩ : Box) :=
  MK (.nil) 54 509 0x2030bb905bf0600051c019b03c103000414010ef904f10400081c010b8a05b504000501d8018a03be03000416010ceb04e904000a018e010ac205a40400051c01ef03b803000414010abc04dc0400081c010a92059b0400051c01de03b4030004140109a904d40400091c01eb05900300051c01d003b0030004140108c504cb0400091c01c6058b0300051c01c203ae0300051c01f404c70300081c010992058104000501fc01af03aa0300041601079104bf040004160106140108d104f3040004160106ac04b404000a2c0107c704e0040004160105cf04a5040004160106460106b904d00400051a01fe04970300041a01040201062a0105a404b90400051401a1048503000501ee01041801fa04b100820203048503fe0b0007028a01030203020304a904a300820b005c01010b2a01e003cf0300051201f303ab0300072a01b003c00300051801d3039f0300082a01051201c203ca0300051201df03a70082000600041a019603bc0300071a019b01000a540107000203049703c30800051801c103a103000d1801fe03bf0300051801b0039e03000d3001eb03ba0082020303a203990b00072801cb03ac0300040e01071001da03b700820500064201050a01c303b30300040a01020303a803a600820000000b00041401070801020100051c01060a01040302030303040700090b0103030200590101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block92 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩],331,3⟩ : Box) :=
  MK (.cons zv08Block91 (.nil)) 19 536 0x202028002ff0082020201fc02f20e000501df01f6068b03000501df01e003d90300041a015fbe0503000504a3010a420107ac03f104000501dd01c003c8008205000575010303b002fe0500041601072001cf04010300051801be03870300052401bd0386008205000b2801c401000b01cf019f02f403000501b3018702ea008203030408000503d1010701b301850401000005001001c70102f30203000501c401f2040203000401011c01c001050801fc00820202028102ef09000408010bf906810400053201e201000602c4015de505a404000418010801e80106bf03ea0400041201058103c3008206000501d601e803da030005019601cc03b503000701f2019c02fb0300050801b4038303000501d001b303820300090c01a902fe03000470010501ca018802f0030004080102f202e7008206000408010203080002030080040308000c00052201eb040103000501011501c80104580102e502e10400041801070100042601890100047a010403040300044001e303de0300052201c903b90300042a01040307030006260102028702f305000408010c8c050300061e01c703ca0300041601199205870400063c01042e0105ba03db0400054401af03b50082050006300102fc02f204000508018c02f90300042801038b02f80400040a010203038302f5008208000e2a010203058903d500820203048f03b1008210000416010701000901010a0c0103030200090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block93 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩],313,3⟩ : Box) :=
  MK (.cons zv08Block92 (.nil)) 30 500 0x20201f1038a06000502e201f602fd03000502e201f106a103000502e201de03e60300041a015fbd05dc04000e02e2010aac0487040004120107ae03db008206000501e0019f03f503000502d001c003cc00820500052201e6038900820500050a01ab04010300073601850100060e01073401f701000702c701e403950300052c01e2039403000618010e02c301049c039004000902c301e70381030005029b01c702f6008203c507000601f401c401000901f401ab010004120103030903000a028601a1040103000e02b80104030803000601c8018b04010004000902a60107d3999cecf8dd97099490a7ebdee35fc3b6aec909b5af118f01061b0004080109010008029d01fb010006029d012c029901020201f70400044601020201fb02fa06000408010be5069c040004080104e003e30400041a015ea305d2008206000c4f0108f40482040004330106aa03d600820007000501970103cb0387008203fb0800065301fa04020300072401ed04010300051c01db03910300052801d9039100820500080101070c01ee038d0300041401051901c102fe0082020303a502f300820d00057401a50100060d01a40100040d01039b0200050801039a04020005000618010f08010303080002030080020308000303020f00093801020302f5040106001e01010a0c0103030200090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block94 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩],283,3⟩ : Box) :=
  MK (.cons zv08Block93 (.nil)) 42 794 0x2030ba306ca0600056001cd03ff03000416015cbf06c304000926010202ac02c40500052e01b004b90300051e01fe02cf030004160110e104840082060008019c010bca04a3040005058001ce02ba03000414010cef03f2008206000705df01c5039d03000552010305c90300060d010502cc0105bf020300050e01be0100061b010760010502cd0104f30200061101f204020004000502910104df0200060801de040200065f01c203b20300053a01c003b103000e04eb011404df01069b03ad04000804df0105af039b04000503b601f0038f008205001001a60104a90200063501a8010004350108f8f1ccd5fad3bd0185acd4d3fb9b10acc290a901d9e48301b38b03b91f1303010a000024000503be01a30100060d01a20100040d010497020006039c0196040203001104ac01f301000572018ae8b9ebcefbc1019bcb98d7a7d922b29cfaeb05efeff302acc904e11d07081f000701b301e70100062301e6040203000e03f9010401000503f10105019001c90100063101c8040203000903a801060a01b304010300071f01ab04010004000a03d2019f01000602a7019e040203000702d30197040103001c01013003b2010501a301940386008203030700043601070100043601ef038e0300042201040100045c01e0048f030004320108aa03030005420104030400020303e202fa00820403070f000902ec01020201f2038b0082020201f802fe0e000408010bd806a4040004080104e203e80400041a015ec605e2008206000c7b010ac5048a040004080102c502c0040004510107e703dd040004510106170103ef038a008204bf0800061501be0402000400047e0105019001048b020300053b018a040203000601ee0103fd0200060801fc04020300052e01e903960300052e01e70396008205000a01010a540104ae039100820600071a01f60382030004080103d402f7008202030909000a2e01d104010004000636010546010203090300081401af0401030004730108710104080103a504010005000618010f080103030800020300800203080003030900000002ff020000020302fe04021d001e0101101201030302000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block95 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨79,1,false⟩,⟨277,1,false⟩],279,2⟩ : Box) :=
  MK (.nil) 42 490 0x20304eb03a200820800051101f7010008270107df02000602c601de0402000602b6010301000d3001f101000802e30105e70200060d01e60100040d0105d10200067d01d0010006028a010b01cb0191040103000702a901fb040103000501e601dd03b9030004400104da03b9008206002201010501ba01c503b40082050006790106aa03a20082020305d4039500820303000005cf021500056001ce0404d4fee2d9d8dcb53de0fcfc84e1eb038ac29e9e97e97dc780e8bb02ebcedd07c891188f0908032900053c01e70404000007a0f9e1f5c3aee501d6afa5e5e9f9018aa2dbf6e91fa4dbd309a8b35d13010825000c680105c10402e1020100020302e004030e000f018e0105018601055e01c10100065e01c00100066b0107f3bfc3f5a0be852bfa88a9d6ce8b21cabffbcccd2185adb38b0bc4b58b01c9a107ab1f13010a2700060101070e01086c01000100051501ad0100065e0109010005018e0104870200050d0104860200057101f90100061d01f804020300093c01051501040100041501d90100061501d804020300061f01030100041f01c30100061f01c20100041f01051501b904010300040d0100800203080003ad0800061301ac010004130104030200041c0103a50200060d01a40100040d01039d0200000203039c04020b004d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block96 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩],277,3⟩ : Box) :=
  MK (.cons zv08Block94 (.cons zv08Block95 (.nil))) 47 450 0x2030aed06d30600056a01c2048503000416015bee06df04000b6a01aa02c80300056a01d204c50300056a019702d303000416011ff8048f04000b6a01ab04ae0300056a01e402020005440114a003fc04000c01c801060183010b9606cd04000501aa01c9048103000416015ac706cc04000926010202ab02c505000408010cbb04bd0400040801038e02d0040004160118ad048800820600085e010c8904a7040004080102dd02bb040004140110f403f500820600074201de039f030008018e0107af020300056701ae01000501d901040101030100056301cb01000601fd0104fd020300051001fc040203000702f00106018b01e70401030005018301cb03b50300043c0104c803b4008206001801010a01a601078303af008200000800051b01fb039d030004080105ae0391008206000601800105a90200054b0105a80402db020100020302d404040e001e01870104a904010005000e7501f90100054101ed020200053401ec04020300194601082e010514010000000300081201b70100041201030302030900000700062201af04010004000508010201000b0801020300800303080000000203039304011000480101080a0103030200070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block97 : CB (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨79,1,true⟩,⟨271,1,true⟩],273,2⟩ : Box) :=
  MK (.nil) 46 452 0x601db01069902000501db01069804038d0500054601038c0404000019808fecafb7f8f70198b1c28eb9c2db0784afd8adb99307e8e9aaf7e16dfd8cb50185f702d71f092e0006029801080100084301f90402ff020500056801fc0100046801098ace84c1e3d3af2ab797b7f9af9917fd9eec98c51f97b8d4fd258cd1bd0aeec30fbd3f24000502c3010a640105eb0404e393ebbddae3b729cfac82e9deb33fa08bffb29f609bfae3bd27b4dc9914d6bf04cd1f03010a030100020302f504033300135b0105130104dd020300051201dc0402000005000501a201081c01d50100091c01c704010300045701020309000400070a019d01000501c7010418018d01000b7c0105450104030800020304b391e58de391930db5b8b780d4f512d891b6cae319a7d5ed8308d88491068ad901ed09032b00046e010d7001eb0100082f0103030800040006560103d30200060801d2040200000206000e6901c904010300043901008002030800078dcafea0cfddfb02adf0e4f8c9b1019a92b5d3e56ce0cfb9238ba303bb1d0907010a0000030303030930000a2801bb0100090a01b304010300071401a90100041401040303030400080e01020303a5040106004f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block98 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨79,1,false⟩,⟨263,1,false⟩],265,2⟩ : Box) :=
  MK (.nil) 53 388 0x55e01ad01000456010be502030005018501e401000835010ac30200040c0106100109c502000529010401010301000501d70105039301030305f1020500050a01f0040200000500050801d301000602fa0105ac03cd0400044a0105a903cc008206002601010a78010bb003c700820600066c0108e903b3040004080107cc03a60082060005019001056e0103010009480107a702000501c80107a60404a989d1d1c3cfeb33e280da9dd4b301c29bdc83e89b2edc89c9af0c8093b70ae2a53bcb019307010a032d00051c01d30404000400057801092201e50403b70400062201b2040300040013320106af0403990500053201039704030400175901046101030100092401ff0402cb020100020302bf04030d000c018001060101050d0105660104af020005080104ae04020400193701091f0103ed0200064701ec0402000400062201e104010300073d010a0801091201051b01bf04010300061b010303080002030900000003b10c0005080103b004020000020300800203080d00620101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block99 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨79,1,false⟩,⟨257,1,false⟩],259,2⟩ : Box) :=
  MK (.nil) 56 518 0x20305c903b200820303020b000516010dcd04010400060199010bf90401040004290105019901d904010004000502a1010601ad010701af01a901000601af01a8040203000601de0105028e01a70100061101a6010008038401068502000601fd0184040203000502c801d803d70300044e0105d503d6008206002a01010a0182010f9b03d0008206000676010afb03bc0400040801099103ae008206001002b3010401010a720107fb020300054301fa0404cd8899e4a0eab303bedf84d1e1e50ac8b48991f910d6bdb69b0f89ff9f27b1cf4ddb1d07010a2900067201fd04040300042c010501b9010702960107ad0403df020600055401d601000e018401040401030302000a02c60106ef020005760106ee0404e995eaa69c95d501f9c8e5c5dd8504d999d2c5f10df7ccf8a702eea7a102fbbd0885510803290004300103b7040404001157010a01ca0107310105a50402db020100020302d204030e000901aa0105110104df0200063b01de01000701a601000100052d01cb01001b610109490104830200056b0104820200046b0104fadefc95b8a691099386888dfae70285a2af8dbf03bbd3a2bd40d69b269313010822000408010900000300062201f7040103000737010a0801091201051501d104010300061501030100041501c30100061501c2040200050d0100800203080003b5020000020303b404021100690101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block100 : CB (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨79,1,true⟩,⟨241,1,true⟩],293,2⟩ : Box) :=
  MK (.nil) 51 442 0xf0286010702f201054201c30100094201a104030300067e010ee8e3da81e7cda9018ccfb2c3fb8d10dcd1caef0cafae970390ab1f091d000603b201051d01b50100061d01b40403a3020500053c019a04040004000701bc01069b0200053a01069a040587fbf59dd8e3c7029fc1d3f8c3fd04fda7db829b08ecf5d0a701b0e53f0301082400054701038d040404000601da0105cf0200064301ce0404e3e9b7bad7a9b33fa5b1f0809aad03d8c7d0ec85d712eed4a78e950aad99aded08b9eefd0dd8f323e302e7130a033100051701e7010004170105b5020005470105b40402db02010700046e01da040403000e01cb01040100083501f901000972010501b101072901d10100052901c30100062901c20402030009018e01060a01ab040103000723019f0100042301049102030005160190010006018c0102030903000b4f0104890200056901030100093f01fd040103000a6601030308a8a7bae8f8c2a923d2b0b78ac2cd19be81bebf9f6caf91ef6bceed06c51f0907010a2500070101061a01eb0401000400080801051f01020308000400050d01d50401000003d1070005080103d004020000020300800303080d005e0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block101 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩,⟨241,1,false⟩],243,2⟩ : Box) :=
  MK (.cons zv08Block100 (.nil)) 38 536 0x202029202df06000408010ca305b1040004080103a702eb0400041801618f04e604000820010502c701840591030004080102f702d4040004160134b804cc008206000801e001068a03c00082020342e50a00050d0142e40200040d01268502000508012684040300060701d10100050d0118d00200040d0113d90200050d0113d80200040d0111b9020005250111b8020008250110c10401040004060104030200050d01f1010004170109d302000601fe01d201000417010501f401970401000007f90700060d01f80100040d0107c50200060801c404020005019301078003f50400044a0106fb03f4008206003201010a180102850281040004180167d903ee008206000401010653011cbf03d704000408010ea503c7008206000733010539010ef1040704000601e40107b802000439010cdf0200053f010cde0406b5050005220106af040404000622010203080300051a010601ab010ae30405b30500051d0105b104030400040b010080000009db0600067a01da0404f70400067a01ed0100047a011cfaf492c3ab91b96fd6bc82a3c0fb029bfc9cb580b565aa91969d01c3bbf1b902ccf78931ff1327000532010897a0bfc19b9d8f25c5c1d7dec4e738f3e8b5fafb33e190a2e701a0c18bb71391cf188f02993f010a00000303082e00093201099102030004140109900404cb0500061401c804040300041401020308ef0404b9020100020304b704031000290101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block102 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩],241,3⟩ : Box) :=
  MK (.cons zv08Block96 (.cons zv08Block97 (.cons zv08Block98 (.cons zv08Block99 (.cons zv08Block101 (.nil)))))) 40 500 0x20309950791060004320150ea08e300820600087e010501c401cc03b703000d01ec019606f400820202049304990b0004160156f507d504000b6e019f02d40300056e01cc04f90300052001a502e00300041801478804b904000420010901ea019504de0300054e018502c903000420015eb604a30400116e01047e01bc06ea0300057e01ae04930300041601578707ad04000b7e01a202d00300057e01c604e80300052001ad02dc030004180162d104ab008206000a02be010bf204ce0400055e018802c503000430015f82049604000f02c2010601a501ec039f0082030300000303070002030ad706dd13000501ce01b9048b03000416015a9106fe04000926010202a502cb05000408010cab04d3040004080103a602d7040004160144d8049a008206000801c2010c8c04bb040004080102f1020300050182011ed20486008206000766018203a6008209930700050d0109920200050d01d102020006018c01040d0108b3020300057f01b204020300053f01030100050d01a1010004310106950200050d0106940200050d01fd0100060d01fc0100040d0105b7020300050a01b604020300064001059d0401040004380104fc03c1040004440104f903c100820600240101060c0108d003bc04000614010203078a03a90082020306a1039c008210000c0e0103030200170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block103 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨79,1,false⟩,⟨239,1,false⟩],241,2⟩ : Box) :=
  MK (.nil) 70 458 0x20305ff03c20082080004300102031bd30400050d011bd20200040d0115c90200050f0115c8020006220111e9020005080111e8020005048301040101030a8903000601ee0188040200000306000502a001089d0200040a01050801e501000603b501079d03f90400044801079703f8008206002c01010e01b40102890283040004190101bfd303f2008207000a019b012de503da008202030f9103cb008221c11000053d0121c00410e90500053d0110e0040404002101f301071d010ba90200051d010ba80405d70500061d01d40100081d0100000a930400055b010a9204058d020107000475018901000c5b010303020304000673010a5301099d0404d10500052f0104ce02001c6d0106cd02000501a70106cc0403af050005240103a60404040007019d01075601091a01e10402f50400061a01f00100041a01030100093a0105c50402e7020100020302e204030e00193a010c2201000100070a01dd0100040a01052501cd04010300073a010a08010a15019b01000615019a01000c470104870200050801048604020005000a1d01f50100061d01f404020004000608010b1d0103dd020005080103dc040200050005080103030800020300800203080b0001840101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block104 : CB (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨79,1,true⟩,⟨229,1,true⟩],311,2⟩ : Box) :=
  MK (.nil) 54 501 0x20302000503d401030100097401fb0404daae87a1d092c70490d08a9dea8105a08ea58af706bdeff2c347ddf348ad02b71503010a2700063501fd010004390107e7020300053a01e60404d2a9afe5e780870fcc8c89e1bed947e3f4a3f90f9f8ccd15d3e504cd13072100073f01f304040300043f010a02c80107bf0404c1e5c7c3bedeaf28ac85c8ef879542f5a7a4a2a53b8fbeccef13fcf59501f99b08851508032900051a01df010004040104010005019401051701d30403af0400061701a90403000006af070005270106ae040399020600044e010397040404000e01ff01040100044601df0100064601de0404f9e8b688e3c08534cb96f79cf7f36dc7bd958eaf749d87c8c74ea288ab0196c9c97da502d709030a030100020302ef040434000a019c0105a90200061301a80402000400071b0105950200050801059402000e018901071f01f70100041f01030302000601bf0104e90200061701e804020300073f01d50100043f0104cd0200064701cc010004470110b4ecd8c18bbbe715b3fcb788d7ff3190bac2af05a1fe9f02998507a31f1303010a2200060101051501bb04010300073f01041d01a70100061d01a604020004000608010b2a01048b0200060d018a0100040d01048502000508010484040200050016100107080102030800020300800303080b00640101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block105 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩,⟨229,1,false⟩],239,2⟩ : Box) :=
  MK (.cons zv08Block104 (.nil)) 34 496 0x20308a007a806000414014adb09ff0082060005280102028702e805000408010c8205e90400040801039a02f504000418015ee60503000901aa010503c501d705c3030004080102fe02dd04000416015ccc04f4008206000801b40105f803cb008202070005320144c502000424012b0100063c012b0100053c0121df0200052f0121de0200082f011eb90401040004060104030200050a01cf040103000702b4019301000417010ca90203000502bb01a8040203000655010a970401000009c3080005080109c20403000501860107d20492040004400108cf0491008206002801010a19010294028e040004190101c3e2048a00820700040101065e012df203f00082020310be03df00820e00041b0103d4990401ea9f02010900040f01ea8c02000435010198b303000501ad010198b2044ca70600051c014c99040404000e510119a9040cd502010700046f01d4010008510113d70403e8c7c384eeb8e318b9a19fada3d723fbfbf9958103a9e9e2d576a1c101baf15d1f08032700041c0109eb04030400095b010514010fad0407d7050005140107d602000814010da30406d50500061401d101000414010417010c9b0406930500051701068d040300000be10209000412010be00405f5020100020305f00404000f0005080102030800020300800403080b00360101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block106 : CB (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨79,1,true⟩,⟨211,1,true⟩],311,2⟩ : Box) :=
  MK (.nil) 62 404 0x51701e50406b50400061701b20100042b010c01000603b3010cb004069d05000514010698040404000614010bd10405ef050005140105e80200091401db0404f70400061401ed04020007029c01098d0404cb05000537010401000459010d01ec01040100062f01041b01030802000702e90107f1020300052201f00403fd0400062201f8040403000b01ad0109019501078d0403c90500061f01c604030004000501ab01052501eb0100062501ea0403b70400062501b5040400040009740103010005340106b90200061701b80403a304000617019c0100041701069f0200051d01069e0403910201000203038f04040e0008200105ff0200060d0105580105f1020300051001f00100050199010300000300072e01d50100094d011008010d3d01064e0105870200054e01ff0100063701fe04020300091201062f01e3040100040006100107080102030800020300800303080004c10e00061701c00100041701050d01b50401000004b10700060d01b00100040d0104a70200060801a604020000020304a1048b00820d00730101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block107 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩],211,3⟩ : Box) :=
  MK (.cons zv08Block102 (.cons zv08Block103 (.cons zv08Block105 (.cons zv08Block106 (.nil))))) 28 590 0x202069707cf06000414013dfa0d8c00820600071e019e069603000504d401880384030004160159ed05ec008206000904d6019005fc030004140158df05c70082060006180105e803df040004410106029e0126c10200080a0122fd0200040a010501e401d3010004170113db020005650113da0402040006360111ad04010400042e0108a604cb0400043d010ecc04ca008206001d0101043101898d04c1008206000803c4012d9004a20082020311e6048e008202aae10212000502a501aae0040195b106000520010195b0040405000a01830138d1020005500138d0041caf05000550011ca8020008500123f30403e798c5a7b0b3f30afed0bdc2c4c5028c80f69f9d01b8e2b0cd019fa5c30488b51e9f5107010a032b0004170111f90200042b011d890203000414011d88040ec505000514010ec4040404000602a8011acb040dad02010002030da50403000f0005080102030800020300800403080b002801010971014003d2008204060005710101ff02000601b5010bea06800400041a015cee05ab0400041a010618010401000422019a02950300052201d803ed0300062201040100065f0108220103029202900500042d01108e03e400820600084501043901083f016503c8008203030408000434018902e503000534018005d40300042c014d8c0581008206000862010400040303030707000754010650010202028f02e106000408010ca705b9040004080103a202ed040004180160d604ec04000a200102030bf60599060004080102fa02d50082020344a504d200820e000c0e0103030200150101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block108 : CB (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨79,1,true⟩,⟨199,1,true⟩],317,2⟩ : Box) :=
  MK (.nil) 61 438 0x43401149704048cddeadf9ee5ab0ce7a3dbcda18748bbbd83970993d38139b302d73901082200050194010a8b0200042b010f830200053b010f820407c7050005140107c102000801e9010dcf0406ed050005270106e7020010028501040308000b850600051f010b840405c5050005590105c2040404000a01c20109cb0200063a01ca0404ca9be1d087a3e723b6a9ca99f1f90cd5bee7d78912d1d28e9f039ec78523cd3f0903010a032800051701e501000417010901000601b601098c0404cb0500061f01c601000c360108b50200061701b404049d04000617019a010004170108890200051f0108880404890500051f010484040404000a4f0107bd020300051401bc0403df0400061401de0404030006018e0107910403c90500061c01c804030300074301082401db0403af020100020303ad04030d00070182010b3c01050d01990100044401060100065b01068c02000c150105e50200063901e40402000400081001083e010536010303080300060a01b10100040a01050d01a104010000059b0700060d019a0100040d01058d0200050801058c040200000203008002030800020304fb04b500821600710101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block109 : CB (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨79,1,true⟩,⟨193,1,true⟩],337,2⟩ : Box) :=
  MK (.nil) 59 446 0x12d7020005270112d60409b1050005270109ab040404000e02b301040308000e930600051f010e9204078b0500055c010789040404000a01f0010beb0200063d01ea0404c7deaab7baa4f513bd86d5c8b19113fbc2fdef9105968d9ef314c8e8cf19c7db19e7029715030a032b00051701f501000417010b0100061f010b8c0405cf0500061f01c6040403000a01b0010a8d02000501b8010a8c0405870500051401058604040400071401cd0404e90400064d01e60100083901098304058af1b0a5b083cf0283f98be8e1af05afc6a0ea8f0b9ef0c9d90da49b8d10decd10d50907010a032b00051401c10100091401e30404b30400061401b1040303000601b80108a904049d0500051c010494040304000a5001052701df0403f30400062701ef04030300070192010b49010789020005170107880403c9020100020303c40404000006f91200061501f804020004000a2501c50100062501c404020004000810010841010539010303080006850600050d0106840200050d01f10100060d01f00100040d0105e7020300050a01e60402000400061201d501000612010080020308000600050801c104010000020305ab04cf00820d006d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block110 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩],193,3⟩ : Box) :=
  MK (.cons zv08Block107 (.cons zv08Block108 (.cons zv08Block109 (.nil)))) 24 549 0x20329e014df060004080109ea06ba0400051401f507800082000600061f01fc069f0300041f0152dd06cb04000902c801cc03f400820500051801098904fb04000427013fc005a1008206000a02e20103d280059505000b02e201f904ed0300040801129c04d400820600080381012dd50200054d012dd40416ef0500054d0116ea0200084d0128e30403f292afb4deccc110ce9d8787a9c715b3d8ecfadd14f4a6b98101b0f68501d4df1d0726000602ec0114b10200042b0121db02000501c30121da0410f1050005140110ed040404000601840115b5040add02010700047a01da0403000005002402d601057701c5129b03000530019e06b1030004280154d006d8008206000610010400020303030707000802a6010501a30131fb119904000408010aab06ad0400041401569706c604000814010abb06920400043301558b069700820600063d0105dc03ed040006540140c9040100002f9108000508012f9004030005690108e604f20400042d011f8f04ff00820600080101080f010283a204f5008207000401010412012b9604d00082020311fa04ba00820e0004150106b88504039c8b0700056001039c82040300060005080102030800020300800403080017f70e0005380117f604048ce8eea5ee918902c387cfbb9ad902e6acc7b3cf5faad6f935828f0187a101ed0308032700051701fb010004170116c3020000020316c2040ba702010002030ba1040415001601010c0e01030302000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block111 : CB (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨79,1,true⟩,⟨191,1,true⟩],313,2⟩ : Box) :=
  MK (.nil) 65 368 0x38e3020005330138e2041cb50500051c011cb102001001ce011991040cc902010700044101c80100044b0115b90200054b0115b8040add05000534010adc0200136c0111029001051701f10406bb020500053801b8040300000c8307000550010c820404d4b8a2d59dfba50aa8c785b7e5c90bf6e2e4df9f15f18fab09e0fb209b51220009018d010681040404000f0293010b01d90109d102000501850109d00404e90500061c01e8010009018501081c01e90404b9020500054201b401000c4201043801089704058acef9a3d48a8f228fa086ddc2fb3fb3f8a7dfd301db94b7b1f11ac3e3bd3cae8102d70703010a032c00042701048b0403040012440107b7020005270107b60403df020100020303db04040e00074a01081d01042d01ed0100062d01ec04020004001008011132010691020005080106900402000500091d0105f302000400041801f20402000400050801020100050801008003030800020305c504d900820e00790101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block112 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩,⟨163,1,false⟩],411,2⟩ : Box) :=
  MK (.nil) 45 495 0x20205e50782060004140138820c9504000714010206a406e505000414013aea0afb0400081c0104b704a0040004080107bc05b3040004230134a407dc00820600060f0102bbad07c30082000009000601820124c306ef040004080112dc06c3008206000801ae010180e703000550010180e60404bfbc90db96e78709aee7c0d69fa70bdaa098d1ab1896a591cd1ac3e3bd38bb8f679302971f0703010c2e0005650140b302000902a9010b01810131c102000501e10131c00418e10500055a0118e002000802a1012be70404aef3e195c882cd3880cdc48fedb548eea5de86930282cfee8de501c18c9a8f01dba3eb06ed8312ad4f070a2f000501c40115f304030005000d2c011fcb040f04000654010fe50403000500081001086001055801030308030005140116bd040b9f05000514010b9e020008140114bb040aa705000514010a9d020008140113cd0409eb0500061401e604030300067301128f04098b0500055f010987040304000a400110cf020005400110ce040592f1f0d6e9e3fd2fd2cabbb0d1eb0eb2c0f3939f0bbc82a3d57f9dff41bb01931508032700041f0108a704040400040d010080020308000ef90209000414010ef80407c7050005140107bc0404000006000412010da90406d5020100020306d40403000002030cf006b600821800510101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block113 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩],137,3⟩ : Box) :=
  MK (.cons zv08Block110 (.cons zv08Block111 (.cons zv08Block112 (.nil)))) 34 520 0x4540106da14a0008202020d9813cb0c000408011afc0fca040004150101c79510ff0500087501159d0ca204000408010dc209a904000503c70183a60c9f04001001d0010801f40102020bf9148d06000422010e9f099704000e0382010803bc01229d13b50400040801269912a9040004080105e805d3040004210129a70ae10400050d01042b01a8ef0ab2008206000629011e9409970082020310ed08c900820e0004170104bc9f04029e95020800043101029e8f04040007018a0101e6c30405b680d0d5f8d4cf5eb0e3f8f8b701a7bf8eab02d1baef07839d088506030100020373a10403002b000502db010201000502d3015b8e08b3008206001a02eb01083a01051601063801a1079e03000c38010f6401041601e9069203000716010504010403070300043601fc05d700820500054001050401042c01020215b915f10600053801b206d90300073801c50100076e01063801df05a700820306000b380106740118ee15e1040004080108d706d50400042e0149b108a2040006360104030400020312ef0599008204030700000012000a2001288915980400052001d306be030004180151cd079600820600066701041e0105bf030300052d01099504ff0400042501409505ad04000a0f0103cebf05a10082070006250102032bc804f7060004080112cd04de0082060008080102030080030308070017190103030200250101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block114 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩],397,3⟩ : Box) :=
  MK (.nil) 69 405 0x20306fd04bb0600051201db048600820500053e01c304a50300053e019703f40300071201dc03b40300054001da03b30300070a01cf03ae0300073601ad039f03000d3601e304b70300053601b60483008205000601960103cc03b10400054601ca03b10300073401c00100063c0108019e0106bd04af0400041201058603fd0400074801ef049a0300053601d003eb0300071201b603ad0300056401b503ac008205000501e601ab03a70300041a010701a601042e01f204a50300051201d203f400820500054401a904900300051c01a403e3008205000901bc01057a0105a1049704000528019e03e80300075601e604830300052e01f803d803000a7e01058b04940400041801049003e604000d5801ef048f0300051601fd03e203000b3201d9048a0082020303ef03de00820d00053001aa0100083001045e010203020304ae04840800060e010401000410019403fd0300041001030100073601048603f80400040e01072801f903f6008205000a2c01030100090c010504010710010203030300000403040002030c0001850101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block115 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩],367,3⟩ : Box) :=
  MK (.cons zv08Block114 (.nil)) 24 502 0x203088e04df0600041201088104a404000701e201cb04c603000501d00180048f03000738019c03890300050801c903c803000501da01c703c703000701e201b603c203000601e2010502f201b101000501e201d803a103000701aa01d70100044b010801d80103c90200061301c80100062401090100041101c10100061101c0010008300103b70200061f01b604020300060295010901000801b301b10401000003a907000603a101a801001303a1011a02ae01ed04d703000501b201ae049d0082050005029c01ac04bf03000501ac01c0048903000701c0018f03860300050801ad03c303000501a601ab03c303000601a601049c03be00820600042a010501f801ad01000501a401c6039d03000601a4010201000801a401bf01000414010403020304000b3a01b70100090a01ad04010300072601a9040103001d0101065601b8039a0300040c01070100047001ba04cb0300057001c204930300087001048603bc0400041c01048403bc0400070a01f603b70300076601ce03a70300055401ab039700820500081201054c01a104010300041e0100800303080500150101042601079804c404000414010687048d04000414010303020303ee03b90800051c01ec03b80300070a01e003b300820500051501bc03a300820203039b03940082039b0200000203039a04021800230101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block116 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,2,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩],367,3⟩ : Box) :=
  MK (.nil) 74 429 0x20308a506820600051e01bb03d30300053e0193079803000b3e01b305fb0300052001b803d0030005019801d0078603000820010501b601bf05f10300051e01bf03c90300051e01cb06eb03000b1e01c805eb0300051e01c103c60300053c01e506db03000b1e01c705e40082020203c003c10b00041601478106c904000b1e01ce05e00300051e01c203bf030004160146d206c00400041e01063a0108d305d90400051e01c303bb030004160145a106b00400061e01030100042001d905cf030004080103b803b40400041801269d069904000601e001020100061601dc05c0030004160115b905030005019801064601088605b20400041a010eb605e2040008019401062a01078b059c040004140109d505bf040004140104160106e00594040004180108cf05b304000d3c01ff05850300051201ef059e0300071201dd04fa0300051201b305900300072a01c804f603000418010691058c0400061801030100052801059204e90400051201c404fc0300061201058004e6040004160105ad04f80400041e01040201020304ff04ec0600050801f704eb0082020304ea04e800820d00018d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block117 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩],337,3⟩ : Box) :=
  MK (.cons zv08Block115 (.cons zv08Block116 (.nil))) 41 582 0x20307ec06a3060004140143cc088c040008400109bf058a04000412010ed404ca008206000503a001f104f203000502fa01cb04b3008205000601a601039a02000503a201cf03e30300042001069103e20400090c01f303dc008200000700050394019c03c903000503a001d603b7008205000c01be01040100041501c30100061501c20100096601041f01a10100061f01a0040203000702dc019301000c01820104810203000501cf018001000732010003f70300062101f604020300070a01e904010300074801e301000502bc01d901000602bc01d8040203000a02de010ecc85b2bbfcaec30cec9ba8ce9f850c928fc499d306ecc5bed946edd74ddb0297152200041f010802d201c904010300090281010801f9013201011702f001052a01b303af030004180107000202018203840082040b000502a201098204fa04000426010bb704b900820600054e01a403ae008204030708000702b201042e0108e204f304000414010a9e04b400820007000501960103bd039104000508019803d30300041e01059903d304000601e001058303cd0082060006780104c303bc0400040801048d03ab00820600051f01082f01fb0100042f0103f10200063701f001000937010a0801081201062f01cb04010300061501030100041501bd020200051a01bc0402030004120100800203080003030203090000000e00055c01af04010300230101153e010202018c02ff0600041e010400020308b704ea0082020308fc04ad00820000020303f103a700820303071f000f010106080103030200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block118 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩],317,3⟩ : Box) :=
  MK (.cons zv08Block117 (.nil)) 49 544 0x603b1010a85059e040004330125d304ec008206000475010203049a03a706000603b901089f0401000007e7020900052401e60402000603f101fd03f90300042801079803f804000c0294010502e201e903f2008205000703a801d603de03000503b401e703ca00820500045601091a01e10402f50400061a01f0040303000602a60107038001c50402e7020100020302e204030d00173d010a7c010c039d01dd01000503af01cf0100062501ce0100093a010a08010a15019b01000615019a01000d02c6018701000602b1018604020004000a03b701f501000602f101f4040203000f039a0108038001dd01000902ee010501e50103d203c904000801a4015203850104140107e206aa040004140142a408a90400084a0109fa0590040004260113e904d40400060c01020303fa039e00820800052001f104010300052401dc03e9030004240106b403e8040004100108630106cb03e2008200000800051501e003cf00820203058c03bd008205890f000508010588040204000e019b01040100041501d50100061501d4040203000a6c0104b10200062f01b00100082f01000100061201a301000c5901050d018f0100043501048502000508010484040204000528010003f70300060d01f60100040d0103f10200063901f00402000400061201e50100081201030308000400051d01d50401000400090801020300800203080003c1020000020303c0040213004601010a0c0103030200090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block119 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩],311,3⟩ : Box) :=
  MK (.cons zv08Block118 (.nil)) 54 762 0x303020005049101f905a5030005049101cd02cd030005049101f004f8008205000803db01020304c403ab00820af90a0006049f01f80402000003030700050a01e704010300073601a7040103000540018b04810300052e01ce048003001202be010503df019b03fa008205000703dd01ab03e503000503f2018303d1030007049e01fb0403c10400062301bd04030004000d018d01068502000603bd018404038504000603fb0182040403000747010604e801e50402f504000603fe01f2040303001940010a6001f50100061301f4040203000803b40104e50200064d01e40100094d010a08010b57010704d301ad01000b41010604c10197040103000b0488018501000603e6018401001304cb010604d801eb01000903b7010804b1010604d001d603d003000474016004ce0105019a01a506c10300041c0140cc09950400091c01f105a30082020202cb02cc0b000414014eaf04f400820600075e01ed058c0300043e012cc104d90082060005028601b903a900820a8b07000517010a8a0200041701050d01cd0401000008910700050801089004020400053e018603ff0300042c0107bb03fe04000e02ee01060c0109bb03f7008206000601f40107ea03e20082020306d503cf00820e0004120106cd0403af0500051d0103a604030400040b01054601f90100064601f80402ff0400064601fc010004460107a7c2baaad8d9c926b98b9585b38312edb488ade710daf19fab04b1bbf104cd93188f5d09030a27000801ea0105db020300052401da0402ef020100020302ed04040d000e0194010403080300055b0105990200096501042201ed0100060d01ec0100052201dd0100061501dc01000c580104c50200060d01c40100050d01b70100060d01b60100040d0104a7020300050a01a604020300070a019f04010300063c0104910200093c01041d01ff0100061d01fe0402000400080801051f010203080003e7020700050a01e604020000000600041001e1040100000203008003030800020303d203ce00821500560101080a0103030200070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block120 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨73,1,false⟩,⟨283,1,false⟩],285,2⟩ : Box) :=
  MK (.nil) 60 470 0x20305a903bf0600044701040314df040005170114de04020400076601d5010004170111ef020005170111ee0200080383010dd9040100000cc308000508010cc2040204000501d901d804a20300043a010b8204ae04001c03d601060c0121eb04a60082060006500113b2048d040004080109ce03f600820600107d0109fb0200061701fa0405810400061701fd010004170109db020300051401da0404f70400061401ed0100082b01099f0404d1050005170104cf0200042b0107ff020300051401fe0404890400061401ff0404030006540107c90403e70500062401e4040303000e01d101040100081c01d90403af0400061c01ac040303000e01d101069104038d020600043901038804030400076501f7040695e6b0ffcad8f5289dca9be39a935ea7c894c1e140e5f8b4a915bb958103ca9d0de71f13010a030100020302fb04033200095801062401d10100052401bd0100060d01bc0100040d0105a50200061701a40100041701050d01990100043c01058502000508010584040204000a390104e9020300051a01e80402000400060801083601081c01c50401000400061201bf01000c1201000100041801a904010004000508010301000508010080020308000203049b03f500820e006f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block121 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨73,1,false⟩,⟨281,1,false⟩],283,2⟩ : Box) :=
  MK (.nil) 61 420 0x20305ae03c100820800051e0103030200060c0114ff0200040c01030100050198010ea9040104000638010d85040104000502a801df04a40300043c010bb504b104001e03e201060c015b9804aa008206000601b8011ea90490008202030a8b03f900820e0004380111d30404cee7db8ff7edd122dcc2ebaa9cf34e90fd91bb9f36a6e1c4f5138d97c10d83851c8701d907010a03012d00046201e901001c0180010a83020005019c010a820405aa93ee9e8eb98509bee2a29da9ff0dbef0e488f306bbfaa1cb38fddd5ab301bd0308032700041c010581040404000701a001074801089904049d0500051401048c040300050005340107e10403f30500063401f004030300114b011101a701051701a10403910400061701900403000006870700052f0106860403850201000203038304040e00073a010a08010a1501b10100061501b001000c4701058f0200050801058e04020005000a1d01f30100061d01f20100093a010c1d01cf0100061d01ce0100081d010301000b1d0104b102000400041801b004020004000b0801008002030800020304a203f800820e00710101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block122 : CB (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨73,1,true⟩,⟨277,1,true⟩],279,2⟩ : Box) :=
  MK (.nil) 60 422 0x4170115a9040ad702010700046a01d40100045d0113fb0200055d0113fa0404d48191c1f6adb7158792dabb8bd505fba8bb90cd05e6efd1c901fcace526df0297090827000501a50109fd02001801a5010b830405c50500061701c1040300000add0700061701dc0405b30400061701ae01000417010a9502000517010a9404058d0500051701058a0200051701d50100061701d40404ad020500053c01aa0100043c01089702000501a20108960405b9f7dde3dcf1b72495ae908e8f991c9ec18e8be930b0acfcfd10de82bb1b9b9b10c55d09070a032b00042401048b040404000e01a601040100071c0107950403cd0500061c01ca04030300097001061401c30403a30400061401a10403030006330106a50403990201000203039204030e00075201084001fb0100051701e50100061701e40100091701c9010004170105bd020300050a01bc0402000400061201a50100103901058704010005000608010b390104e1020300050a01e00402000400061201d901000c1201000100041801c10401000400050801030100050801008002030800020304b203fe00820e006f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block123 : CB (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨73,1,true⟩,⟨271,1,false⟩],273,2⟩ : Box) :=
  MK (.nil) 65 434 0x2030b8a048b008221950a0005170121940410d1050005170110ca02000417011b9f02000517011b9e040dd305000517010dcf0200041701198702000527011986040cc702010700041d01c304040300120180010cb70200061701b604069d04000617019b01000417010c8502000517010c8404068502010700047e018201000417010b01000601fa010baa0405d7050005170105d5020004170109c10200053b0109c00404e50500061401e00100085a0108f50404bb0201070006029b010301000e01c5010403080007df0600051f0107de0403f30500061f01ef0404030007018901043301ff0100063301fe0403c10400061401bf0100043301051f01dd0403af0400061f01ae040303000a6b0106ad0200061701ac040399020100020303960404000006931100051001069204038d0203000005f50b00060d01f40100050d01e70100060d01e60100040d0105cd0200061501cc040203000a390105ab020005080105aa0402000500060801083601081c01ff0401000400061201f701000c1201000100042001dd0401000400061001070801020100050801008003030800020304ba048900820e00790101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block124 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩],271,3⟩ : Box) :=
  MK (.cons zv08Block119 (.cons zv08Block120 (.cons zv08Block121 (.cons zv08Block122 (.cons zv08Block123 (.nil)))))) 30 495 0x20205ab06ff060004140134fa0cf30400091401c105d50300051401f705e703000901c301b005bd03000501c3018505c203000901d701a603c903000a01d70123af02000801d70120af040100001be10800050d011be00200040d0112ed0200050d0112ec0200040d0110d9020005080110d8040204000501ce01fe0402000502fb010e8f04c704002401ce01689304be04000a01cf01299304a30400041e010e01ff0105d006f6040004140136b90c8d0400091401c905cd030005029301bf05d203000901eb01b905b503000414014bd705af04000801d701059803c40400043e010401000501930119ff0200080a0118ab0200080a0115d10200080a010fe7040104000638010ea10401040004300106eb04a80400043f010cac04ba008206001a0101080f01039df204b20500041601065a0127d8049804000424010aba0480008206000c01c101067801053601d505c803000536018b0100042e01060a010d460102068506ec0500041401399b0bb70400091401cc05c503000414014deb05bf0400051401043901cb05ae03000439014ca3059d00820600050101094701020308c703e7008203030a000437010700020254039e0082090006180109ee05a9008202034aab058100820e0004130104030400020307b903d500820403070f0005070103030200170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block125 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨73,1,false⟩,⟨263,1,false⟩],269,2⟩ : Box) :=
  MK (.nil) 69 404 0x20305a503d0008203030a00060c0137f50200040c010301000501940119e70401000015f7080005080115f60403000602a5019a04b60300043a0111d804db04001803e801080e01428504d100820000080006330129c004b504000408010c8f049b0082060008540101b0ed030005340101b0ec0458b9060005140158b60404000500056a013f8d041fd10500051f011fc602000c01fb0127870200052f0127860413c70500052f0113c302001c62010ec502000533010ec40407a902010700046001a2040403000a01ad01051701ff0405c50400061701bf040300000a9d07000537010a9c0405930500053701058e0200134e011101ae0107e30200061701e20403f30400061701f1010004170107b90200054b0107b80403df0500062c01dc040403000741010a0801091c01051f01b90403a30201000203039c04030d000a4401068b0200050801068a02000c150105e3020300051a01e204020300073401101a01b10100081a010301000b1a0104080105890401000500130801008002030800020304e1049900820e0001810101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block126 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨73,1,false⟩,⟨257,1,false⟩],275,2⟩ : Box) :=
  MK (.nil) 69 426 0x203059803d500820303000000030324bb1100050d0124ba0200040d011d9502000508011d9402000603ac0107af04bd0400043501168f04eb04001203fb01080f010285bd04e100820000090006019501298304c3008202030ca904a8008201dce5110005200101dce4046ebf0600051f016eb202000c4e0145fd0200052f0145fc0423810500052f0122fe02001c01cf0111b302000501a00111b20408dd02010700047f01d901001001cf010cc70406a90500056d0106a304030005000559010bc704058df2d585f890d71aefd5f3fc95dd01a6e1a689cf8901eca4bcb4c104d9e9df0aded715893908032b0004340105e304030400114b011101b501051701c10404a30400061701a0010004620108910200052f0108900404890500052f01048804040005000e01a70108019f01043b01fb0100063b01fa0403c10400061c01bd040403000a4b01051f01c30403a3020100020303a104030d000a15010697020005080106960200143701051d01dd04010004000635010b1d0105b1020005080105b00402000500150801020100050801008003030800020304f604a600820e0001810101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block127 : CB (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨73,1,true⟩,⟨241,1,true⟩],317,2⟩ : Box) :=
  MK (.nil) 55 458 0x4140121d50410f1050005140110ea040304000601e20115b3040add05000517010ad90200043b0112d5020005430112d40409b1050005240109aa040404000e02ba01040100070296010e9104078b020107000702b3010a01fa010beb0200063e01ea0405a1c6fbe887b4a315dd90b0e3aafd4ae1d5dcf89502a3b3d0e08333bb99fd3ab0f136cd02ef03010a032c00051701f501000417010b0100061f010b8c0405cf0500061f01c6040403000a01b9010a8d02000517010a8c04058705000517010586020004170109cd020300051401cc0404e90400065001e601000801aa0109830405e2a4afb699a7d70ec99f8eaac8fb26b5b49deca537848e9fa96e8af2b13196cb63f51503010a032b00051701c10100044a0108e30200061701e20404b30400061701b1010004170108a9020005430108a804049d0500051c010494040404000a4d01052701df0403f30400062701ef04030004000608010b46010789020005290107880403c9020100020303c40404000f00063701f7040103000a150106c5020300052201c404020004000610010708010203080002030080030308000c00040d0106830401000005f10800060801f004020000020305e604cf00820d00650101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block128 : CB (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨73,1,false⟩,⟨239,1,false⟩],299,2⟩ : Box) :=
  MK (.nil) 66 390 0x203059203e7060004080107f604d2040004250137bf05a804000a0f0102a0c3059d00820000090006550128e304f904000408010cee04d900820600107f0131d502000502a50131d40418ed0500051c0118ea040404000e01ea0117d1040bf302010700047201e8010008680114ab0404eff0ca839794a70a9fdce3d294d31aa797a595d77fa8f18549f6df75d105cd1308250005019a010a9502001348011501e9010cbd0406a90500051401069e0403000500052c010bd50405ef0500056e0105ea04030005001001db010d420109b30405e1c8be91e99e8d09a185cce7cec90fafacaf948f17a895d3db1dfdbae11c938323f701ef1b010a032c00051c01d901000c5f01051f01d10404ad0400061f01a8040303000a1f010883020005750108820404890500052401048104040400073e010f240107a50403d3020100020303d204030e000747010b1a01052d01dd04010004001508010203080300091501068502000508010684040200000203008003030800020305e704d6008216007b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block129 : CB (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨73,1,true⟩,⟨229,1,true⟩],317,2⟩ : Box) :=
  MK (.nil) 59 437 0x41a0103f5bd0401fae3070005180101fade0300042b013401000602dc0134ca041aab05000514011aa502000801b50126d10413a9050005240113a8020010028a01040100075201179d040bcf0500051f010bce02000c01ca0111cd020005170111cc0408e90500061701e601000417011001000602ba0110820408870500051c010881040404000701b001070194010e8104078b050005140107800200083f010d890406c70500061701c40100042b010c850200050190010c8404068505000514010682040404000614010bcb0405e7020600053901e504030004000541010ae704058b89c1a0b393ff569bc7e1e79b990aa9bbf99adf0e85a6e5cb0fa8e69b168c9711d74909010a032b00041c0105b3040304000a5a0104120109ed0404f70500062701f604030004000608010b3e0108e50200061701e40404b30400061701b2010004170108cb0200053f0108ca0404ad020100020304a50404000f00161001070801020308000203008003030800079f0e00060d019e0100040d0107830200050d0107820200050d01f50100060d01f40100040d0106dd0200060801dc04020000020306d004f800820d006d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block130 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩],223,3⟩ : Box) :=
  MK (.cons zv08Block124 (.cons zv08Block125 (.cons zv08Block126 (.cons zv08Block127 (.cons zv08Block128 (.cons zv08Block129 (.nil))))))) 26 481 0x20316ad14b30600053c01d006020005018f0140ba089d0400063c010401000601b901d9059400820406000901b9010603b1010603af011be114900400053001fe069503000514018607e003000901df019205fb030004140144ce079f04000901df018403f1030004080107e904df040004230136e105d504000801af0102a79905c805000b01e60183059f03000501e601fe04fc008205001402a2011f8f13fa0400053601a1068e0300042e0145d607bc0400083601040002030dad04ed00820303070d000d2c0123bf13da0400052c01bf06840300052c0199078e03001801fc01258e130300053b0108c206810400051401ee0780030008140108d205e70400041f0147d906ca00820600062301059803e50082060005180107ee04cf0400042701378405a10400041101080f010393ee0595008200000900072e01fa04f203000408010cd204d20400046601008004030805000514012dc90416e5050005140116e4020004140104300128db0414b1020100020314ad04030e00120101103c010cd304b604000a680102032ecd0fba0600052c018305e8030004240149fd06a30400182c0131c40e9b0400040801099f05e0008202034c81068800820e00060c010a1d01040c0102030bc0048f0082030300000303070f00220101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block131 : CB (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨73,1,true⟩,⟨211,1,true⟩],383,2⟩ : Box) :=
  MK (.nil) 44 532 0x29eb020005320129ea0404fbcdcf9da0c8af5da6ef87e09302c19aa2bb25aad348ad018509071f000603ff0114f5020004390122b7020005610122b60404f5b1bdcea8da9510f5bf8285d6ff02f39494f98301b1cff4f338bb8f12ad5d1324000802b301119b040404000614011c85040e8902010700046901820100085f0119dd040cf902010700047101ee0100044b01169702000501cd011696040b8f05000534010b8b04040400074801100801087a010730010f870407c70500061401c30403000400051c010ebd0407a10500056e01079e04030005000d52010ceb0405e983b59aae9add0e93fcb5b095cb1ea6fbb9ce9903fbb8c68b01aaf99702f4dd08850185132900076a0106b504030005000810010801b3010501ab010303080004000417010b830405c50500065501c1040300000ac30700063e01c20405b7d99da2fff2ed6decb3e3ebe2fd02e6eab0cf9e8b02b8ffbcb88335cdbea13c81d50297312800045101051701a101000417010aa502000517010aa4040593020600043a0105920200043a0109ef0200064201ee0406baddc5d080b5d101d6b4ae92c6e95af5a3e99302aca3c0a952928b0189a903b90703010a2700064201f7010006420100800203080009b302090004350109b20406c2edf29bfdcce909f680daa6d3db38bfe9abc98b3ad08ff28d73bbe5e9179c9122cf4908030100020304d904040000020308f505cc00823b004f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block132 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩],199,3⟩ : Box) :=
  MK (.cons zv08Block130 (.cons zv08Block131 (.nil))) 50 633 0x51401cc06ce030005058501f00bbd03000714010205fa06b2050004140136a80ab304000904d501ad049503000504a501f2058b030004230130a407b804000804a50102dad407a105000a04d501248206dc04000504d501f606a5008203958108000536010395800401cacb070005150101cac003000801a60172fd0439c905000501a60139be02000c01a60138eb0200054d0138ea0404fae4cc92aab98518ecfdd998e0b315b8f083a9991790d0f6af11fcaedf0e94a321a701851f2900074d011cb5040404000701ee010b7d0121a702000501850121a6040587ffb5d8deb1c327c2afb88ccce72db384a0a3e15e8bee9d8312affeed1ab3d17df701ab07010a032c0004140110d3020008018d011ecf040fb50500051c010fa70200091c0107018d01188d040c870500052f010c8604030005000810010969010802d40112b5020005170112b404099d0500051701099a02000417011185020005170111840408c30500061701c2010004170110b902000502a60110b80408a50500051401089c02000802a6010fb10407df0500061c01d801000b1c0105019a010ea304079705000501f601079102000c028a0102030d83069d008208003901012301c801020209aa14fc060004080106d806b504000414013c8f09bf04000814010783069b04000414013d9e08df0400081c0104d40486040004080107b304f80400042301348706c600820600060f0101928a06b5008200000900063101269d05ff04000408010de605d200820600043301030308006ad30207000414016ad20435ab050005140135a904040000060004120142e50421bb020100020321b2040300000203008002030817001501010a0c0103030200090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block133 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩],191,3⟩ : Box) :=
  MK (.cons zv08Block132 (.nil)) 46 707 0x504c301b60dc8008203030202048704a00d000503bc01ae059803000423012cc508a104000903bc01adae088504000a03bc0121e207b1008202030dfa06f000820e0005039b01b5cb040582c0d2c5d78bb511f9dfc7f1eec72bcc92b49f30dca79961f9f50480db03b909030126000603fe01019ae503001403fd01448b0200055601448a040591b089d1ecea991df7a1fefacaa711b8c5d587b745a7d9951ab0e901db1f070824000503b701228504040005000e08011303af011fad0200051f011fac040fdb0500051f010fd6040404000a02bf011a970200052f011a96040d04000602a0010d8b02000b03ee011102d901148302000502f5011482040a8305000501dd010a81040404000503c9019b06e5008205004a03e101072801ef0100065b0130cd0cfb040008140105a806bf040004140132dd0bcd0400071c0102048d049e050004080106c4059504000423012de2088400820600060f0102cbed07e900820000090006360122dc079a04000408010e8606db008206000708010d01fe0162d10431ad050005140131a8040304000601af014eab04279d0500056d01279504030005000d51012ea704059aebfdfde7b6c31bb3e3eeb08b81339991a18c870e96a3ccff0ab2e08510fea912ad5d1d070a032b00042c0117930403000500081001086601055e01030100077d011d85040ec505000517010ec2020004420119e3020005170119e2040cf90500061701f1010004170118b7020005330118b6040c9f05000514010c9b0404000500053b011695040b8f0500051f010b8a040304000a1f0113f902030004120113f80409fd0500051c0109fc04040400040a01008002030800060004120111cb0408e9020100020308e50403000002030fb106d100821800450101093601061a010518010205b006d20082020333aa0bf600820f00061601040002030def06b600820303070d00070901030302000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zv08Block134 : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],73,4⟩ : Box) :=
  MK (.cons zv08Block86 (.cons zv08Block87 (.cons zv08Block90 (.cons zv08Block113 (.cons zv08Block133 (.nil)))))) 39 549 0x113a01050401180498011803dc010805e201039ae63ec9008207000c3b0110049a01678120e60400056401b70cde03000503e901ec9b12e00400075c010f0284010701d401055401019b13d6040004540107d61384040004080116b60f920400055401a6fb1392040008540113b60cb404000503d301ae08bb03000501ab0193f80da904001454010602ac010ca213a80082020211da12d70c000408011bfd0eee04000502ff01cfb20ef204000802ff01178a0c96040005038701ca0893030004570103dc830b8e05001502ff01041601a207fa03000716010504010401000501f0010ceb07d7008206000901da0107019a0103010005260122e412b70400052601c107b600820306000f2601040304030400020324f8128b008202030dc307ab1400047a01070100270287012601e9016aec16cf0400056701132401070296010202a005ee00820403040a000818010508010b39010a01b7010701e40151b52ae6008202020bab0c0b0005460109818b169005000e46010c019501020311b10ff706000415010184fc1acb0082070007019001e20cc603000408010ae009df008202030bdba410c500820f000e10011401990114018701040401040306000202038403bd0a00041501060100050401064d0101bbc177cf05000624010604010e4201060e010fe50bd20400080e01020312dd0bc30600040e01062801048802f30400040c01070002031a9709c8008203030c001101010504010303060300140101000100 (by decide +kernel)

theorem target_zv08_closed : CB (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],73,4⟩ : Box) := zv08Block134


end OddWeirdSubproblems
open OddWeirdSubproblems
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
  change rawFangClosedBelow [(3,4,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false)] 73 4 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp target_zv08_closed
