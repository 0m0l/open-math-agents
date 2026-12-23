import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
lemma zb12Block0 : CB (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨83,1,false⟩],89,2⟩ : Box) :=
  MK (.nil) 21 395 0x30602001302c7010a01ef01123d0105029f01810401000005f6d393e8bca0d702968fc4f88a91019bc4f38ef31099cedd07e8bd019923001f69017d01000507017c01000611011102e2011001d9016f01000507016e01000601a9010a0481010e55011c03a4015f040103001432010e03b80110038a011a02bd015d020103000a019c010626010511019f01000611019e010008019c01018b02000625018a010007018b0180030603001201a501018102030005029c0180010006660177bcb294e88cc701fab284b0a3cd4cda96f39738efbad101c5e503cb111d0004240106f7b19bcf8cbeb5108fd6f7de9bb102f1a0e2d18b019dd48a912491870fc51301082200160184017101000507017004020300040b010732010a01d70171040103000c01ae0116430165020103000a0101140c010e7d012601010a3301051e019e7c008204000a3801062001018b750082050004110101807100820500081a01040201060a017201000520010c220108120167670200040601716b00820400060601030602001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block1 : CB (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩],97,2⟩ : Box) :=
  MK (.nil) 21 406 0x80401041201092401b9010008240108010106038801060e01071e0197040103000802b2010e22010525018b01000a01a70112520101890203000502b70188010004660111baabe6c48bb79b23e8fcd584afed10e4af81daff0689a7cff902fdd5f362b5572100060187010e0e010a039e011c019401070280010a65016d02020005039001040202000835017901000602d301066f010884eda2edc3a78d64bcb8a3c1f57ffdfe9cf701a6e984933a82bd43ab1f030820001653016b0202000502f2010402020006060110320113260180030603000a0e010a02a3011801db01052b01b9018300820500071601af018103000415010e760101987a00820500052a018b75008204000630010766010845011024010188740082030607000a1501750202000f5601043901730100052101720100042101103901064b017902020004090178040203000611017504010300040a010a3b0171040103000a01010a3601082c01081c017a6f0200040601766d0200041001081c0103066c690082030608000410010e140103066a6800820600110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block2 : CB (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 21 470 0x42301054c01fb0100063701fa0100063701077601cb01000802f9010306020017019701b70100061501b6040203000a6c01019f0200064b019e040203000806010a53011a039b010902d101970100061f01053701850100063701840100063701052b019901000679010806011403b5010183020300050287018201000601d001188acfb684cbfb9f01fba8d882e0a48901a6f0939fb49958b8dfc9dd0681d5e102f6c101ed1126001101c801106b016d0100066b010e02c4016d01000567016c01000467015ecc91aa90fed701babcef8efd834dbbc1e6d163e18d9b12c9bd21891f1d00060195010e65011a01970161010007019701800100086601790100050701780402000501880166fce2cbd8e0f90292beaf93c1eb01d7c984cce51bab888102c5a17509011e00052c01042a01083001018fd98f95faf3f103c78bfbbec705bdeaadbd56c3fb4c931f0d03081c000410010c0e011e6901690401030006440161020200043c0160040200001af28bc7aab385ed01da9ef5b78ae4970184d2caaff8a16ae5a5aeff30ff9bd946d7a94bef270d010a2e000e1e010851011637015b040100001a98ca8da690e52dc1a5e9f6fb24c2c3d9ab01dea3bf40d51f03010821001001010a0601030602000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block3 : CB (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],79,3⟩ : Box) :=
  MK (.cons zb12Block0 (.cons zb12Block1 (.cons zb12Block2 (.nil)))) 26 480 0x410010705ea01af040103000e05ac010f4f018d0100064f018c01000a60010485e5cfbde4ca91158fa79fd7d1ab269b9dcad18b03de93d0fd01a9f5c101b3bb1d0108240018630101870203000504f4018601000a03d90179010005070178040203001604c7017701000507017601000602a3010803e9011c01b3016501000501f201640402000069b7cbafc494d109f4a2f1b4cf09e4ddd39512b4b2f50484cb04cd09030823000c01bd011e018b010701a801e0af8a9bc6d29102f1e79a9597950389cd84a6b33b95f5e562b502c30301081f00040c010c01cf010a01bd0126028e016104010000050020019a0114038b017d01000507017c0402000005000501cc0199c188e4c2dbf76fedacc4b1cb01d6c9919cfd14f7f7db07c91306000007f387b3c6949af71ad0f3c6caf9df15aac890a2e37eeda0cd6fd2e135c3063c000a4301080194010c02a1011c02bf0167010005070166040203000406010c01ee011a18011801f0010a1b01018d7603000e6301062201061e01066f010e018d010a7501106101018975030005070186740200040701018172008205000614017d70008204000a3201063a01706b00820400040e016967008204000a2001686700820400060101061601102201040c011a10010306030604002d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block4 : CB (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩],97,2⟩ : Box) :=
  MK (.nil) 21 529 0x40401062d010427010d01ce01d504010300076801b30100062b01b2040203000802c8010e0191010b1f01a30100061f01a20100062c01106e01019f0200060d019e0100040d010199020006110198010004110105048c018f0202000555018e01000a01b6010781d9dbfca6f1b522ceb78bc5c8a12986eec98bfd05cdab8a830286b5bd018cef07c91303010a27000804011402b2010a02f9010c04e80179040103000902bb018b04010300184e0179010005070178040203001c01b40167010005070166040203000a0801250189018001000819010503bd010802d9011002f7016d04010300057f01d3fcb2bfcca0eb0287b9c781ccf902b786becbd301e4a9c8b93ca1e3018feb1b010822000610011038010a2001187d01146901052c01e5018d00820500071601d6018a03000416010f018c01b3018200820500053b01a27d02000406016968008204000602010c76010e01f701102901019f7c03000a47010818010183020300051a010c01de01071801810100124901050d018c760200045401070a018904010300075a018504010300040a010a48017f040103000613017d04010000050016018f01083901756d02000507018b750200040701018673008205000a25010188740300040a010412016f6b02000406017a6f02000424010608010a3e010e2e01776d008204000412016c01000512010a160103066a68008206000e0e01030602000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block5 : CB (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 21 521 0x4230104110102d1020300050e01d001000c0399010281040104000b02c601800100074d01e10100064d01e001000a6c01072401bd040103000a5a010801a9010f028f01c1040103000c04d50101b30200061f01b20100061f010925019904010300050701b7020200051601b604020300080198010b01c30197010006430109ccf4ffe3d782f715e8a9d3c8dedd02a391b08bbd01889db0a912dadf03ed0620001c02b5017b01000801800110029c017901000467014798a7b7bafcaf02f19af9f6f3f703d6a18fa5cd2db4aaf71acb870b891f0108000022000602d001183f016d01000507016c01000745018001000418010e01b60101890401040020028f017701000507017601000c0297016b0401030006028a017101000501fb01700402000001faa0b0bfd7a1db08ce8698eb81059bcee2a17afbc315a7330903082100044b010c01aa012387d0b9d1efd723efe2f1fcef09bf93d6b57ca6e76ef11f0d031a001101f3011401ac01650401000044f2c5b9d29fd540ddf0b6acc369f7bfe69129be8e9101d781390920000c01ad015fa8ffd3a191c101a29aae89b59318abd2f4970ae782db02acc70597271303010a21000c5301040601042a011235011225015b01000507015a040203000406010614010000020010350103065b040100002b85dca8d0e5b31ac184f9f4b51aee94f5b702d7e78302acc707830d010825000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block6 : CB (⟨[⟨3,5,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],89,1⟩ : Box) :=
  MK (.nil) 19 436 0x306008004000a28010501001302e601051d019501000601ca010e02c601019302000501bd0101920402000001fba880e8d88e8b09c5c8f8d18f8f109691d7e18f02c4edb89303bb88b901ccb3750929000703ba0105caae98bfe09ffd11cc87afa29712fea5d5e909d2aaf909b18104a7271d000e02d20131c7a6c3838ebb0183f4a6c381d301cee7ec90e96a8eb0fd24b0c53f9b01991f00047b010a08012602f2017f01000802f20173010005110172040203000843017901000501f7017801000501f701a1dd82d2b9f6e516db93dcf28dd914b1ce9cdeff1fafe6e98d08efafa5588701ab1d03010a25000636010c320175a7a5a4aedbc703b5b7eaf3969d0886d5a0b701fdab9b01babf4f0901081e000c01c7011801d3016b040100000197c1a5cec0be990a95e6f5c8f48105efafbae0ef0784f9b6af38fa9b0abf24000770010a7a0101ef8a8cd3b590fb2da1e0a1a0d339ed968bcd14dfd7ad09b1810de71d1d000443011c57016b0202000423016a0402000002e7e3b4f78ccf01a79cb5fe8f04da829b02e6990597110301081f00061201060a010a2601030602002001010407015f040100000306000000000b00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block7 : CB (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box) :=
  MK (.cons zb12Block6 (.nil)) 22 403 0x404010a2f010a5a01053301a504010300065d0102b1020300051a01b001000433010406010616010a02a1010283020009400180010007019001fb0100061901fa01000619010b4e01eb0100063701ea0100063701075001d501000650010802d2010a1d01091701db0100061701da0100081701073e01c90100062901c8010006290109019101a901000c02fc01051501b30100061501b2040203000a01f10101a7020300056301a601000601a7010ca6a7c0dab2e3d504b4f5c8f4e9cf01cc88e980f1629aa120c11b1b00094f0104f880b0a3af8af701ab8e95e9b2c57eb28d87f10ab58ab908d6b17509011e00090185011120018501000801eb01063e01101a010183040104001601b201730401000059060005070158040203000801a70102ba849cc99ddff760f893aa81bb0bd8bdcddf03f9928519b1611109081d000e7101066b011a470161020200044b01600402000003c8a9ba948c9df10fc6fcaac1a7ed07c0a9dd8fd30287c7a1e949d8bd69c51d090827002001010407015704010000050008020103060200150101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block8 : CB (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩],97,2⟩ : Box) :=
  MK (.nil) 20 327 0xb1401bf01000e5201052f0197040103000a06011a02d70101910203000502f20190040203000c03ca017f01000c2f010625011c01a3017d040103000674011a70016b01000501c9016a0402000001a0f4aa89e79dc703fcff9ba4cbb903b9e8dfe68902d1ebd89501faaff9289f27090828000832012799da9fffc1dd26e0db8afeb52eaae7e3ff349ce7f9048299079f1b000b57011a7a010d01b2018ffecae8c3abcf02fab4b5ffa3af048dcaac92cb5c88c8b302f5cd079f0d010820000608010c01d50114210167010005070166040203000836010e01010e019e01052001e9018d03000c2601073701c1018500820500051a01ad018003000406016f6b02000413010c600101a97f00820500082101060b010195790300061e010c46010a1601756e0082030606000408010c1a01080e010c1c010602010a0a01030602000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block9 : CB (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 21 438 0xa1401029d02000c5501073101cb040103000c018a01073f01d10100063f01d00100063f010d5301bf0100061001094301a301000843010a450101a1020300052801a00100080186010a01a60114260101810403000703be010658011601ec017f0401000059f7a1ff96f3b734c6c6b9c58d53f4d6e3db05d49fa10180d902d31121001202cb01710100050701700402030006240140b29983ee90f163a6edc597ab43d6a7d2eb4bc38ff11aedaf0cf53303081e001201b8011c02fd017d01000507017c040203000a2f016f01000601ed013c8bb8b1a0ea831ae39aa6a9b115c3b68de5098882bf03a3c70597270908000020000a54011a01a201690100045c0102b99ce9ddacd6d70afb8dcbdce29309adbac4f49f05f9e4a6e906f7e5950592cf09b96713010a27000608010c0a010672011846016701000446010185aef187b2abab02f294adb38ddd01dffddfa2fb4ca3e09707f8f9048f13010821001a3a01061a015d040103000817015702010300040801040601040401041c011643015f02000003065e0402000002bbc89ffaabe2a904b8f3eaa4d68f059ef4e9b1c10480b9b8a910f9e108bb2701082d001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block10 : CB (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box) :=
  MK (.nil) 20 635 0x6170102010006430102d804020400085301051501e90100061501e8010007150180010004110101ef0200061701ee0100061701094b01d90100064b01d80100064b01091801b501000618010604cc010b4701b10100080195011301f6018d01000601f6018c01000601f6010604a3011247010501d201890100044e0119ceedb7bfa5f89501a1acc3d4debeef018897ecb2d2a947d291fad91bf6effd0d89851fcf1f0d030a2900041c011c0392017901000803a1015df9f7f6f2ce9b02f6c1a69ff59302bc8dd4eda56589cdb726e9b9089d130308000022000e02fd015ed8ebb49ee892a902ffaeb0d3bb8719fddbcbb903dec3b3029cc7470301081f000506011b0398010501d101870202000515018601000444010802a1017701000602810101beb09adbbac6ab21c59dcc989301b5dabce110ca9b18893303011b000501ba010a01b8017101000533017001000433011a86b6b391e58d528f81eb8ac924c2c3d9ab2dd7cee113c1e11baf09031d000b02d0016f01000501db016e0402000001faace3b9bff10682faf6f7ed018bf2fbe74cb2ed0fc5331d000501a1011cf1bda4adf2d39d1eb5ebebedacfb0ff683fec3cb058ee2cffd02bfb3d901fecd1b0908000026000a01b301019dc9a2eabd90c5018c9ecef0ab8b0191a49f849711afdeed12c9bd3aed671d082100042001180101080f0163040103000621010611015b04010300040a010a0801030100074201163e016501000540016401000440015dcb9dc199fe972b90b3aa8cfb37a688c5e709f6f6b9069dfd1f0600001d00041a01143f015b02000003065a0402000002e79d8797cbfcd501a291d0b1fbdf15d5a9a2cf0f87b4f50af0e902a11301082b00190101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block11 : CB (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],79,1⟩ : Box) :=
  MK (.nil) 20 588 0x30602000602e401074901a3010004490111ccede7f5ba9acd23dccec9f8d4f901ebd7d9d3a3039c82c10291f504cd1d112000055c011a6a010511019b0401030006480101890200050801018802000601e701028d96fbacdcd7fd0199a89fdcc9f701acd9d7befb40b7b7e908eead12ad571f000604a9010c54011c02f6017f01000552017e010004520166c3dff8b6fec702c9faf3dbdeab0adc9bd8a50acbf3e503828b0aeb39031e000703d3010a45011802a6017d0100053b017c0100043b0101c184c1c79a91019c88fad4c526a79bdb04c48101db010618000532011301df016f01000507016e040203000859016501000507016404020300063e010801b10171010005028201700402000003ebe58991c0f7ef32effcc482a6f101dbe796abc1c9018bc4b681970e9b95bb1ee30928000458010402010706010667019db194b6a0c4e317ebe3ecd8c30da2d1beb308e0e4bf3585111900094e010194b6f9c3fdf5dd03b89db9e0b79f089f82989c9301d2a0b3b701a8b0d7078313032200056401158ce4c1b1a0cd01e5c7a396cb02d1dec8ad0c909704811d061900051a011101be010a3101630401000004b5a8be87d387930bbdd7fc96f8e707d3fdc1abe309c2b3fcff63c5dd44910301082700080a010301000d730157020200044401560402000017bd8cd796ada501edaac9e6edc1049d80a6deb3038cc39c893289752703080000029fe2dfa8d6d10385a5ff9ceb2de698dd21979f09d91f0901080000034300051d0107b8ff90ae8ce319a5c8f7f7f502fbf7b7bf02f4dd048f1f0619000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block12 : CB (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩],73,2⟩ : Box) :=
  MK (.cons zb12Block8 (.cons zb12Block9 (.cons zb12Block10 (.cons zb12Block11 (.nil))))) 25 679 0xa01df01049304028d0201070004170189040303000c530102b10200062901b00100072901800100040e01051701bb040103000c01a40102970200050801029602000b03f301df0100061b01de01001303f301d90100062501d801000c038501115d01a50100061301a4040203000902cd01a10100064a01a00100044a015dc0aaf7ceb4eb4aff8e92e1a56eaaea92e3129e91c7331118000504011805a3010902c3018b0100060283018a040203000411014f01000507014e040203001e05b50155040100000ca9bda9f18c8ba125f3af9f91d7ab21cc94fbedcd028a9dbddd0288e3fb018feb390d08000043d2e888e2aff5019ea8e4fcf88701d9de8ea9cb5099869310ded50cf54f13084b000901cd0181cd89b782aacf03a5f8efca8ad70399d7e3f5f102a7c89edb0183bce7059727030822001a31014d0201030030048e010a03880101e90200062901e801000e5301051501af01000601e801072a01b30100061701b20100081701072e01a70100061301a60100061301051b01910100061b019004020300060188010a018401018f02000601e2018e01000601da010c0f0175040103000c6c01730100046c01618bb7988dac9f03dbb2ecdcb19f0ba595e0b4cd0299e5f19d0c90971b8f671f0008240107c5d6bb859c9511d0c0f9ac910cbee7b7bb068396c3039c8f03cb1f1c00064b010621011801e401670401030006260101c9d2e8e3a5c899038396fbbac58d02bb90cefbcf47f2dc9926a3ef1f0d1e00084b010e5d017104010300064401670100050701660402030004250101e1f38dd290b8bb049fcacf9fa3f505b6eff990d378c2f6bd04fda9048f1d010821000c080103060200061201124a01610401000049a0fbb2f7cc8b01c4c5b38bcc833bfef5f6fd0ba980c303a3c7068f0d01082400040801201a01030602002d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block13 : CB (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩],97,2⟩ : Box) :=
  MK (.nil) 19 368 0x61401051701e3040103000c580101ad0200061701ac01000417010b4501b10100061701b00100081701072e01a50100061301a40100061301051b018f0100061b018e0100061b010c01cf01018d0203000502b0018c040203000c5001750100050b01740100040b017301000551017201000451014cae84de93f18703e890d7f6babd0893c8e599b973beef970e9a8923d3391103010a000024000802e2011a01900167010005070166040203000701d901839dd1a6bdfaef78db9cdca4f33a8beda7bf1fbdf9c304cda501991b00110296017101000507017004020300061f0165020103000416010e01f2011014010c01b2011e01011401ae0102a0019604000c2601073801e5018d00820500051a01ca018703000406017d71008204000a2b01053301c4018603000413010c4a0101aa7f0300061f010c5b010a1701018474008205000620010c2801716b00820400081001081a010e2801060201061001080e01060401030602000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block14 : CB (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 22 475 0xa018a01029f040104000c5b0101cd0200063101cc0402030012018e01051701d101000601cb01095701c10100061301c00100061301051b01a50100061b01a401000c1b01072901a10100062901a001000829010425011401b101018302000508010182040204000606010657011601f1017f010004380161dee8cbcfbaaf54a8aec9f3ef019db6e386e101c1d3dcb91186bd5d0d1d000602e5011001b901710401030006250156cf8c8cb7f4950393fdece1b1eb7fb2ddacc36ca4bdb1098bcd10ef1d1d00066b011069011c02af017d01000507017c01000802b7017101000507017001000602a80158c4eda6a9a8cf038fdefbb4adcf62e293d4a915c2e0fb01b8df03cb0d01081f000a0285011c028f01690401000001dbfeceef91a8eb03b3abdcafcf8f07a18cd5dc97038de8edb331cf9d0181cb02850d08000001f9fe809dbee18d03aec5f1e6cfa50186c2eae4cf308e89af028cc3028b1301084c000e01a50147fdca87c0c2f309a481d9b1c10b9bca9911af390115000b440102e7a789adb2ccef2d90bfbcc19f10bac3d1c101a4bd8562b504810903081e00060a010a0c010a5d010c41011837015f01000507015e04020000050008080103060200061e01041a0106010112170103065f04010500110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block15 : CB (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 20 510 0xa04ab0102f502000a04d701051501f50100061501f4010007150180010004110101fd0200062701fc01000627010d4c01e30100064c01051b01bd0100061b01bc01000c01a701074101b90100064101b8010006018c01125f01052301910401000005001772018f01000672018e0100044b013896f9cc889dc542e4ff8fc4852cdebb95cb02b5ecef22d511061a0008039c011e02d2017d01000507017c0402030008029f010a02e7010b1b01910100061b019001001203b701018b0200050801018a040204000a01d7017b01000601ff010e01ea01730100043a0102aba5e79ddac78508aaafccabc2d915d790d6e1b316c28cdf931797c7cd08e3e911c143082500060194010a01b001710401000009f49a8ecf92ab18a29fbe9a8302c7a8ead115a9d91ad90199060000019bc99bf7b8efc701bdc2baf290b503d2ced9acd901c8f7fbb90289e1d703a3c705eb33084600093801aa8aadfde6837dc78582e319b6cadd079cf509f91d06000004de8b84c9bff354cbd2e8d528b185df09b181089d09062f000a4e0120019001080f0165040103000619010611015d04010300040a01085201084c0112480167010005520166010004520101fdf2addd99dacf0996d1ec9e9dbf01e1b9b2b8c5339693d72dd9c70783390108000023000a2d010a2701101f015d01000507015c040200000306030609000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block16 : CB (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box) :=
  MK (.nil) 20 546 0x30602000a02df01112b019f0100062b019e01000802b801165c010501cd0197010006110196010004110105049301850100050801018402000601eb011db6b8e9dbd0dd25c099a6defb11edb9c28509a7cfff049ab103931d010800002000080396011a03a4017b040103000601b301081001100383017901000501af01fceff5f390970a91b3b3f1ff03b5b3cdcf01c38cd701ac990481090308000040a0e1a9c1b5f157f7c8cf9da9058debeaf501eea4e563d1019939000b01b501019e86bebdb082a35080b4c3b9a329ed81d6a116cea4d32cbfc355811f0108000021001001f6016d01000507016c0402030008190163010005070162040203000601c00103060200040e010e01d4016d01000501d401a699d299ebd693039d89ec96fbc34cb0a9d6d92c99efdb40b5e10cf55d1d0004500101fadc9eacb9db8103e199b3f2d8cf07d59cb2b0bf039fa2cadf059aab510301080000230007600183a0b29bc3a2d114e584dfde86b534d2b496e7c33ec8e9e69f2fa089891997e108830908000026000701920180cdc099abb89d0f8c8ba791cecd22acf796daf91fcc87e6a9069efbad0aeeb50fc53303010a2600080801062201043c011c7a010306610401000005cad1e4f59dbf74be89e7e124c59ceb22e8db0ca90306000001b6e680ebc3db15e4b7efe90ec7de9b08819708f31d06370006270102f4d992e7e9f0a51286c0dda3e1ab02d1ebcaad91198c89810884af03931d090821001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block17 : CB (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 21 547 0x601810107b50403df02010700040801da040303000d6501970100060801960100073601ab0100062f01aa01000801a7010b2b01e901000a03df01029102030005180190040203000a18010a3001028702000630010a01d4010c02f9011301ca01bd0100044e01075201b90100062501b801000e52010f6001a70100062d01a60100062d010f7c019b010006580108560101bd0200063301bc010004330112430115019d01b3010006019d01b2040200050195010724019901000601de0104060108540111140193040103000c01010557018d0401000002b3c29382ba9cd308abd291e9d8b70aeaf0aa9d9502a2fbb18f21efb310c527110827000608010c57011602c001018b02000501cc01018a0402000002c1beb7bdc2f2d301918da8dec09972f0fdd2cb67ccd88720879d01f323000504010610010a01ef010c7a010d3b01060f01081d016d0401030005500180030603001201c3017b040103000c01b401790401000068e0cdadb8bc9b03d7d2f3d9cfc141d887b9b14291b3d11094c31deb02a11f0d010a00002900126f016d0202000457016c0402000003dedbffb79fe389199986dabea6f352e498f594fd5294af97e71584fcef0399ed039327082a00082f016381f4ac8bbed501f4fbc5a389b52885e7d7fb0bc9c7eb05c08504cd0903081f00061c010306020008010110370103065d04010000089ad5dcf1bbe72cdb9e9388a944e3eeca9730f8ecbf25edb923bb751f0d030a27000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block18 : CB (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩],73,2⟩ : Box) :=
  MK (.cons zb12Block13 (.cons zb12Block14 (.cons zb12Block15 (.cons zb12Block16 (.cons zb12Block17 (.nil)))))) 21 414 0x550100050701540402030006028c010c0190015b04010000109f8e9088a0829b4d80c2fbc8a68121d6c8cdb6ab0afc8ce2ef038ce9df02f0af03fb0308000002a2d0b6c5fc9beb0a82e2fdffefa70a8e8f9fd7932f8b8beb0cbca111951f01084d000901d701ca8ea9aeafacdd46a282d6a0a961f7b2e6a920b7b7c503ccff04db2711081e001c40015301000467010bdae98da78cdf15c597dfdd0698af850ac7f301ed1103010819001c01010802aa010702a201e10401f102010600045101f0040303000c51010513019f0401030005130180000002a90500061701a8040203000c01ba010289020005080102880200061301053d01d50100063d01d4040203000e1801073501cf040103000a01a701110180019f0100060180019e040203000801a7010570019b0401000041f6c8de99c0dd01ce84f3f3c4f56e87dae2df06e7a59577b302a11b0908230006230124bcd9adb585cf01b2eacee6f38d61aaffe1a5668197db0fbde501990600001f002056010187020300040a0101860402000006000625010a21011219015302010000030603060900370101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block19 : CB (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩],87,1⟩ : Box) :=
  MK (.nil) 20 563 0x60201092601cb040103000802df010d5901bf0100060e01074b01a30100064b010e25010b63019d01000663019c04020300060601061e011520019501000420011b01f2019901001201f201055501930202000501d30192040200000ad48f82b6acad1ecdb3c5efab0fb5cdec8123e4f742bd75031e0004250101a5c4d4bc9feef50496bda3b0fed506c79e9aea8f09b9d0df8d0599b0b14997570122000901d60101dfabc9b0e1b556a7dae78532e880952988e3068f1f0d01081900060a010e03d6011203ca01155401083b017301000507017204020300052a0180010008029a011220010181040104001202f0010a02d8017f0401000001c7ebe197b593cf04bcf2afb19cf305a0f2a7aec304b0ade8876eb5ab02f4dd0199110829000c01bd017101000501cd01700402000006c0b2b89fc894f71f9fbdc4ffe78146aefc95c4a71eeec49ee306f1e5ad02a79f01990308000001c3a0affae1c2c501c0d7c8b0f59b029d97fdc4d301e4a9c8b912c9bd2ab31d090800005000075701e4e6e8d5a0a9a30284c2bcfcea8b02b6b9dbcc91069ca693ef6ead8102889501ab1f03010a250008330102a9a8f58f9de7fb6f8285adbcd142dbaf8b8d02d1a9b72ecf751101081d000a76010a7401126e0161020200045001600402000013e7e4dc8396c129cf82a7a89b42f2d4e0d92db4a3d518b3ad32891f030800000289d8b5c29eb3db0398bc93e58bb10194facb85ef659eada302a79f01dd1b0108460006010104060104040103060200110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block20 : CB (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],67,3⟩ : Box) :=
  MK (.cons zb12Block3 (.cons zb12Block4 (.cons zb12Block5 (.cons zb12Block7 (.cons zb12Block12 (.cons zb12Block18 (.cons zb12Block19 (.nil)))))))) 29 618 0x6019d010bcd0405e7020100030605e604030e000a3a01071601e101000826010d03f401a301000a04a701051b01af040103001006e8010201000603e8010201000903e801067401073a01cd0100061301cc01000413010703b801c70100062701c601000427010a03f7011103fd01b3010006039101b201000a03bc010b038f01a50401030008250157010007038401800100044a01185c015f0100045c0108e99becfdb582f908000701a70144cfc7b68e8575f485cf8d57b8d5ed0fede32af37503010a1800086e010801f7012001cf01550401000029c7e4aa85c5cb04f0d6b0d88908d2a7ebcf049ec7c306e70d0600001ce1ad87ccad8510d497e3fbc91cbcd2f0e10c94e3e159c101c90301083e000647010c37010a88b1a697abed9527e088ec85e2934a97d7adfbfb02fc91a99901ac99470d01082100040a01040602000a0491010c0398013a01010a02d201072b01d501000a52010501cf01a50100062b01a401000a018b01092701a701000627010941019d01000641019c040203000802ef0105310189040103000c02aa011a02a4010187020005080101860200061f011201f70171010005070170040203000c01a8016f01000501b6016e0402000032e491dab3a28d0187f49890e1ab0ea18eb1c50887b58901b5bd1b0621000601980101fb9adbcd978101869ec2aba51db897a913f9cb0abb110301081a000a01011401a20163040103000620010196e8c288dbc88f01dee7dcc8dd936ef98bad05c0850481090600001c000c4801083c011836016d01000507016c04020300064401630100050701620402000005000602011a2f015d02010300121401030602002b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block21 : CB (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨61,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 20 346 0x6170102d3020005080102d202000c01e301071c01e501000c0181010f6501eb01000427010b039801d70100067501d60100067501091801b3040103000a018c010b2601af01000426010e76011b6e010f01b7010902a301890202000547018801000627011a02b70179010005070178040203000802b2011520018b01000620011402a20105150185040103000a01ec017704020005029401018cb3d5bdc88bb901a4d3b1c6a6c1438de6c0bd018fdab101a1c702d31d000774010e45016f010004450102e989c2c195b1970fc3adafccbb8d07e7e6faf8c3058eac85ad0dc6e51589611b08000024000c018a011068016d040100002480d68c90ab0bc28e90d115cda4e503a3c707c9011a000565010a2d0101bce8e5dbcfa5bb04a2d2a8e0a4d70293bba4bffb1db78da3158fc50abb3d01082100061a01164d01080a010a0801040601040401161901650201000003060700150101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block22 : CB (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨61,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 20 496 0x402010a24011528019f04010300060601185b01070e0197040103000a33010185020006029a014eee9c9acdd2eb02c48debf8e7df09f8a8b8d5c704b5c3f0ed16c4a516db5d13200005019a012603d7017d01000507017c04020300080a011403a0017b010005018e017a0402000007c2ceebcaa1a919888cf68adf39f5c6f8a307c7a89705fdc70ee33d090800007bb69cfc95c8bf02b187fcdce6b5029488f6bad92b968ba90e90c10481130344000501ed010501ef01d885f7bad59de906dfbec9f7d0f30bced3ead0cd0b8abb86890488818f14a9331103010a00002600140298016d01000507016c0402000521010802910163040103000565018001000a01e6016f0202000453016e0402000005cace8d89a3a8a50dd1f1aad98cc901d8a6a1da850cfdfdad06b5df12cb090308000002c4c086c991a7a1238cc1e6f0b19747c1cdcb95911a8ec0f5eb0fa8d48110aae705971f0d030a4f00042d01057d01b8a2a6cbdcf7b30984e4d1ae8bed1598f6c0d4b3078ff399b304da829b03b2e30cad3d080000260008580102a2dbeee4a79e9912f8a6db87bfab35bd86dbfddf038199b1b701b4dcad38a93d0d082300082f011eb0d28be096a9739abfdbd4f33d98aeed8925839ea56488c90180d91d09081f00062201030602000e0101101501030661040105000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block23 : CB (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨61,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 20 480 0x6210106a9020005210106a80403990201070004080194040403000c3d0102fb020300051601fa040203000a01c001091001d301000e03bd01028302000c77010b4901fb01000a5f01093501b70100043501074f01b30100064f01b201000c4f011502a101a101000416011101980197010006580108560101b70200063301b601000633010c02f9011801c20101ad020300050e01ac04020005028b01072201950100062201082001130191018f010006019101080296010f730189010004730101d3fd98e1e8b0cb72a6b4ffa5f7218296bda334afdbb30fede311c11303081f000a029a0145c3d584e6f6d9019cdba6a49bbd03e28aacc8fb01e4eba0c501faad9101f4bd02a11123000701ab011a2c0101870200062b011201c6011201be01770100060f010801af016b04010300054d018001000811017901000511017804020300084401770100054601760100044601018bfedc9cccffdb05fdf8faf1d9d307c48cf6b3b107afebb9c301869d8305971303082300040401063d010e3f016b0202000427016a0402000002ca878fe3c5d0dd0fabb6b5dafb01cc85bced0a89df21891d03010821000608010306020005120111300103065b0401000002e293e9e5d0eb02afc492cab10290b7fca10d96cb1b95590620000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block24 : CB (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨61,1,false⟩],83,2⟩ : Box) :=
  MK (.cons zb12Block21 (.cons zb12Block22 (.cons zb12Block23 (.nil)))) 21 399 0x703aa01eb0100062901ea0401fb02010600044301f5040403000c430102a30200061901a201001004a901028b0203000501e8018a040203000801980101d70200063f01d6040203000a01b1010b019701d10401030008019901090183019f0401030008029e01019d0203000570019c040200004ec7fff7e1ede302c9d69a83aff901e6ed8bd181029097949f0180d9019923000701a10130b9da84f69cbd02b8f483b6acd116b58e95e10ad08ebd0be6f90e8f330308000021001802fa010d01bb018704010300083601056c01ee01a8008205001001c50102a8019d008206000512019d019603000e0193010292019400820600082a01706b0200081001055d01e4018c0300061f010c73010a5901019f7f03000614010c4201686700820400060c010830010a58010c620101ad01800082060004100167670200082e010818010e7b010608010814016d01000914010655010416016c69008203060600102201061c016a6800820400140101041001008002000817015b01000507015a04020000030603060900390101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block25 : CB (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],87,1⟩ : Box) :=
  MK (.nil) 21 640 0x60201052a01cd0100061901cc0100082a01095a01c10100061101c001000802a60101a50200064901a401000649010c6701173f019d0100083f010f01cc019701000601cc019601000a02820115240199040103001c01e2010501880193040100000392fbe48fce8113e8dafabcbf01a483e2b557bcbf018bed02c31d0108000021f1e997d59ac706d5c5c98ddf03f4f3a501d1fd05971f3b0007320124d3e299adc3855386f9a3bb89209cabc3c110bb8d8f3f9b750600001c000c02e3010621011136018101000636018004020300087e017301000507017204020300056d01800100142701018302000508010182040204000606010601f60112028a017f0100043a0102b0cafeb3bd9e8907b6ad9ab5cac312b6f3cea5910ee5a2a6bd09e4e08d02b5ef01b723000602f7010c01d00171040100000788d79da0fb998908be80f69fc6e705e3fac2fad10591bca7d101c1a1a34997112600047a0102d098f9cedcc5c507a8c98396fdc774ddadb1ed61d6b7a724bfbf08830d030800002200075c01f7c78ba486e6ab1cf1edfba496e50787c6ac90950bf58c82e902c8bbb701f8dd01b71b09010a260008390102cdcab3c9cea1a708c6eaacc6f78101b189819ec13abaf5f305808305c71b090821000808010620010c01b9011201af0103066104010000159ab897d0a3b531ddfcddb6eb1cdfb888f304e3e9ff36f71b092100057601eeb1e3b585bce903eca0a6e6ccbd02f9e691d5e901d9b99e8118baff2ca9751f09010a000002f6c9abb19be7d102ffa1ff91eacd03bab0ecb5d504fc9dfddd05fcacdd2ecf02a11d0849000a2e0146b2ba91acc59501dd88cba9f08b01b794d781ad1a969cd5069dfd02f90d0108000003062400110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block26 : CB (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],97,1⟩ : Box) :=
  MK (.nil) 19 642 0x30602000c3b010283040104000802e9010901d301f10100065d01f00100045d01091201c50100061201041001072a01bb01000c02dc011d01f101b101000601f1010503cd01b70100067601b6040203000c029f011301bc01ad0401000002b2dbd0abc488bf0df2e4f4f6cbd316b9e2c3cdd507e5cfbd810bd7c19303f7d3089d3309030a00002e000e01d6011101ce019b0100067b019a0100047b017ef194e3afacd104caff849be7f701a299bcdc8f52cdc1b130bdc921e11f0d1f0007240137f4fdf7da9991228885e488d32d94e8cdc714a3d3d30ec98b14a9751c000a03810117410193010006410105530183010006530182040203000510018001000a2a011664010525019504010300060601060394010f42019301000642019201000442012ef9ebe1cda2e70189d2f4da91c70186bfb6b6ed0ae7cad945ff02850d1d00147e010502910181010005120101800402040008610179020200042c01780402000003ea81c2e1c6dceb0587d588dfa88b0ad3f7d18d9703c6dbbaf90580e19b42dd09260008018101019eabe59cacbdf50193a4f284f6e3018f9becbfcf67efc48905cc9504cd330108000023001001d8010601c2016b04010000188ba1c2bc9487018eaed2aaa4db04d8a594988b7abd8bf52ea7c75d092200051e01ab8bf6feee91028ba4d4aadd0188f1babf4c8dc1328901dd1f03081b000876010cc6b6c1e5d7f331b4d9a3aced01c6a4ccdfff0186d8f9a97baae34fc301ab01200005220106d8d0fba2faaf0e8faedabbf116df98b8dd07b2a3c504e09110c55d09081e00042f0101e0c2c3dbeed9cf03fba9de90fcd502e88affbff5038a99fbd704a8c6950cd0fd09871b09010a000029000608010306030604001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block27 : CB (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box) :=
  MK (.cons zb12Block26 (.nil)) 17 480 0xc680107d9020005080107d8020008018d010c01e70105f502000a019701053301bf0401bcaebba1bde1bb1089f3a0c3fedf5289dfe6aee704fdc2ecf902dce0891dcf1f0d08032600052501df040303000413010d03bf01a90100062901a80401df02010600042701d4040403000c039c01028502000508010284040204000d1001fb01000a5f01051901db040103000836010702ed01c90100050e0101c8040204000421016101000507016004020300051001800100040601141f010802a901690401030004060114380169010005400168010005400198b1a2e7a0c703d0c4ceb2c703bec9855ba701b70d1500050401041c01160194015f0100050194015e04020000149e94db8fc494bf029d98bde381dba105d3c88ed2fb9f01b39ce5d2c72ad5efff11d4ab03931f08000002ea88b3a39a85cf07b39493feaaa50180c4e495e524f2e2a50bd5a303cb114e000668010576019c91a8fa8dfccb01d788db959f8901a58ef0f9f143f7fde108eead49091d000477011479015302020004280152040200001fcdf58581ec9101f381aed9c4c551f1e0b19d2790bb9309c0bd04cd390908000026000402010608010a2b0101abf6eeccf1e88307c2cbf19bc8c10382f9adf9dd65a5fda74efdd11ac1270108000003062500130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block28 : CB (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 20 534 0x3060200083e01051b019f040103000602bd010a4e010201000602a2010201000502a201055801d50100064501d40100064501041001076e01c90100086e01106801136a01bf0100061301be01000a130101c50200065701c401000601a6010c75011501de01b904010300040601084d01084301114f01a50100064f01a40100044f0101a9d0bde5d68fbf0192ffe0dd80a10fa8ebd4cd01c0dab332895d09031d000d01b201062301133e019d01000613019c0100061301052b01890100062b018804020300050a018001000e27010d6a019f0100066a019e040203001a02e3010548019b040100007ee8ddbdca9cf101a3c785f9d0c101d88b96b2bf30ccec9753dd8537fb02f90d250005620112029a010501eb0187010005080101860403000512010c01fd017f01000537017e01000437010292fec3848dbaf70681b7bba2ed8b04fd8293b38303d583ade71cfaf701ab1320000c7701710202000445017004020000189698d88287ab4f8889cbbaa701949ffd9b995fa5e5971ec8fb20e75111082400046d01989ce2aef506e4aa9fc6e502b580e1cf1f9a8911af270917000a260112ed809f88c4e51af09494949f21a29cf7cd09c0f8df1c938303931b01081e000a4b01079d9aeff2f09f2e95d2cacdd318e18a80e937dbab9302d0f10aef3913081e00041b0101ed9bda81aaf109e7ecc5ab17a3b4ed1b92e341bd0d060000190004060104040103060200190101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block29 : CB (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box) :=
  MK (.cons zb12Block28 (.nil)) 18 457 0x614010a01af010ca5020008018c010c01af0108a702000476010a6601049b0401c0bd93cfda9feb06f191e6a4adc501f2db8fd3ab02f6809dc974bcab20e70d030803012700043c018d01000826010e2201052801f904028102010600043901fc040303000e5a01051301a1040103000813010297020005080102960200084c01071601ef01000621010e019f0101d90401040008019301630401030005210180030603000a1b016f01000507016e04020300124d016d020200042b016c0402000003a5b9a5a0dcb9ab02e5c7f0b5e19904aaa688f88774a596850181f7fd05e527090827000e0a010e54011a01df016101000454010bbeb1edf09df2b521edc78981b3873d84cdd2f9c16ba4d683c729aee6a719c0f71ac11303010a27000406010306020004060106180118018b01550401000049a7cfd38ee6a553baa7ac93951f8ca7cdcf40c9a6df69c51d1e00054401049383e99681b90ce58ff79ec702ead795eb02dad9836f9501b70d03081d00082d0108d2aedc9681bf20d1a09de59f0bcff6ce8302fe8eff03e1db570301081d000c1a010a01010e320103064d0401000014b2a4a6c9f6851b95b1f2ccd31de2d0abc918c0acd501e5eb3909030824000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block30 : CB (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],109,1⟩ : Box) :=
  MK (.nil) 19 560 0x45c014501000602930145f2042381050005620122f90404040008019e0107cf020005450107ce0401ba8bfaa69facbf01f692a7bdbaef3dd1bac3eb23a481fd23eedd06e706032200052901e7040403000a03c4010a02880106e7020005230106e60403b702010700042101b30404030006690108150102fd0200062301fc0100087901072901e90100042901072d01ab0100062d01aa040203000645010d2f018904010300084001052901f90100062901f80100123e01051101d10100087e010283020005080102820200061501072901f30100062901f201000a29010b4201e10100064201057401eb0100061701ea01000417010b01cf01db01000601b401da0402030006028c010f018901c7010006018901077b01bd0100047b0101e4c5ee8698f3c103a2d8d5a4b3c303e3a2fb8dbb039acac2bf01aec7fd02b5874301080000260005018701a58ef38edbc3a10a94c68686c1a31bb1f3edddd70a9cc3cdb101aff1a501c08702850d23000901910106180119019901b3040100000500071b019b0100061b019a0100081b0104170106560101b70200061501b60402030005390180010004350101b3020300055601b20402000002fca484e5dffacd11dc87c897a3ff2bc099f285dd03e9adebbb198cab059713010827000404011a42011114019704010300102201018d02000621010e4c010c13017b040103000c3101042101790401000008edb9eb8297810bc7f58be6db46eda0e524c3f70ae1111c0007040103060200130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block31 : CB (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨61,1,false⟩],67,2⟩ : Box) :=
  MK (.cons zb12Block24 (.cons zb12Block25 (.cons zb12Block27 (.cons zb12Block29 (.cons zb12Block30 (.nil)))))) 25 697 0x6d01000507016c040203000806d3011a01e9017901000507017804020300106c01770100056e01760100046e0102a4c681e681f8930abaf39c93ed8f07cb93e1fd3dced167ff431b1b000801f60172fe9bc2b0bf83028dfccf97bd9304c6cbb5e5e90f9ebcc5a90bc5a48104948b04db1323000701cc011605c6016b01000564016a010004640109b089d7fffd9ef71aa2dfd7a7a8e103a2bdeaadd341c1cda507c4d904a71f03082100100a010801b5012005bc015d01000502c5015c040200005bb896d5e8ee8d069feacfa4e7bb049bca9be58502d19dd8f502e9cfb5098727090800000ea997ccd5e9930e9388dd9cab24ceaea7bb0c8ce0fb08fb8b5d0d44000a25010be4a4bca4a3ff1bd5a383d4cf33b6a2b4c137e6b9eb01c5ab1b09011c00050195012001af01530401000018fbd9acf8f5830188b3e6e995bd01d8a894f4e101a9f2c6f10b83db11af390908000008e5ce8ea3aae303d6b4be8fcb01a1abda993ebfd941bd01dd0d03084400083b011a81c2ebb3e18dd3139f9cecc293b91bf1b18ef0e104c5b3dedf01a08ae102999501ab110825000608010e0c012603af010507010601ec010ca60420dcbdac808cd7d91bdcebb6edf09735c5bfabdded10c6b3d4e301f1bb9903f7d305e50d0803010003060693040431000c4001050801e901000444010d3001ab0100061b01aa0402030008790102b3020300051801b20100062f010616010a4e0102a70200064e01041501055001cf0100061301ce01000a130101c90200063d01c801000801cb011601c501051901b3040103000e2e0101a7020005018f0101a6040204000825015704010300050a01800100044a01125001063c015f0401000009ebe3b5b2d4d89716b786e3cbe5b56db0a7f6e1c340e8b7f1d741b7b7bb41d49f09b95d1f010a2c000635010806011e2b015701000507015604020000030603060900270101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block32 : CB (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 20 426 0x802f70105a401b004000a3201094c01b201a40300051401f3019d00820500073801d2019c0300055301a1018003001001fb0102c3019a0400040c010702ba016f01000c019101028501920400041b010e01f501075801917a02000501a901fa01900300085001052001aa01840300084e010a0196016f6b008204000642010189020300051a0188040203000a4e010d48019478008204000a029a01680100055c010c7e017b01000501bd017a040203000e0180010c5101053501bf018503000601cf016e6a0200052c01a47d02000412010c01da01676702000413010c01cc0101907700820306018d7600820c00040a010c01eb0106020103060200073401106101770100040501750100080b010421010101000f4001045001730100057d01720100047d016f0223c9b482dc83f30193bed4afc5d303e5a580f37cbabb46c35703010803022000106901756d00820400042401081a0171040103000611016f040103000e3f01062701736c00820400060601081d016b020200040b016a04020300081601041201030602000a01010606010410010306706b00820306686700820c00110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block33 : CB (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 21 546 0x601ac01059d02000803b9010512019f0401d302010600045a01cf04030300041101062c0105048b01d10100061501d0010008540105150187010006150186010008028b01041101028f0200050801028e02000617010901df01f30100061301f20100061301051b01c70100061b01c601000801e7010b01cc01c301000601b101c201000601b101051c01a10100061c011501f10197040103000637010701e10193040100004494c287c3cbb9028cdbcec5c8ef0693d7e4a3ef03d68283e95e9bc135c31f0308000028000c75010bb6dec2f0a0908f38be8ed4bf9ec959f88b84d2d56189bedfa307aee1a702fdc902a111240005039701154801810100061b0180040203000a02b201072d01ad0100062d01ac0100062d01082b01165f0101970200063c01960402030006018a011236010515018f040103000a01c4017f04010300050701870100050801018604020400187f0177010005130176040203000a620175010005740174010004740113c48aaa929b74f2e3a3831cdab0e72cdf811cab610d030800001a000c64010288d9e493a994c70995f5ee81ca8f0ba9e0f68ffd06ae9be89504da829b24893b1308230020018f0169010005070168040200000306000860018003060300105a01064601690401000001aeefe4818896a3728194d3a38d09a785bbfb03f4e9e70a98a90fc51101082400041c0116f698d58aaac106dbb5d88aa51099cedd03f7d3068f011700050601030602001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block34 : CB (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 21 437 0x67401059d0402d102010700041401ce040303000c3d01051901d9040103000e790102b9020005080102b80200062b01093d01f301000c01800107038401ed0100063501ec040203000c6501132d01af0100042d01074701ab0100064701aa0100084701115b019b01000616010f4501910401030006170106130101af020006028801ae04020300060601060184011f018a01a5040103000b30018f01000601e30134ecd6a3f8c3f537cfe7c2ddd52c98aad5eb13dd89e109bac3118b27031d00052c01074c0194e7f8c784a6a102ce96a9d5b4a904a5c092d59d01c4c3b0cb37dcb709e3111f00084f012001010550018501000601900193988cfadaf302e5afd8a6aee13bb6e5c2f101aac19b019ca7130301081d00060801080a01082d010e018201018302000529010182040204000e01010929010850016901000507016804020300053b01800100060901750401030006460173010004460102b7b5f2839adaed03b6ddfd92f78503daefca9eff41e4b1d92ab1c3288d670d082100040401041801163b010306670401000040c9bbb9bac9e1338ebb8589a51b96e9f8db13d691930884af0ae13909082500210101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block35 : CB (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨83,1,false⟩],87,1⟩ : Box) :=
  MK (.nil) 20 675 0x60201052a01cb0100061901ca0100082a01095d01bf0100061101be0402030006340101a30200064c01a20100084c0158fe89a7a3ea9f54bbde9faea112adca94a539e3d7018fc1019d09031c000b068e01152d019d0100062d019c040203000a01f90119230195010006230194040203001401dc0105790199020200051c0198040203000a0295010f01f901910401000009fd97969ed7d542d787aa9b993adadfef9b39a9f3a95ad7d70294e9068f1f0d010a000001b4e48dd8be8bff089795f4ff91c504b7c2c9b38505e2d5a39f01faad910197e775094c000904af010182fc99c493b30590e5ef999309efd394890cb0b4d578a701ab06000002e886c3b892bb01aacbd49fa5238bd88d1080b50fc575090136000502cb010e0293010c03e4011836017f04010300083d017301000507017204020300052c018001001403aa010802a0010181040104000601a701120292017f0100053d017e0100043d0101f3d3c9e8a7fd8507c29dbac0f1a302c0acea90dd04d1ff9ee107d69ec7158901ab1103010a26000c01cf017101000501e101700402000006d8f2919beb9cbb0ec382bb8694815f85ffafcf3dabfe911d00042801df1f0200045b0101ffd6c79de2c8a708f3b387a4e78d18839ce7c6db10cf839c9301fdf7ab01a1e502f91f0825000a65010b01cf01d4e689c193a09b0db7d0e3dff6a77697e4a4d70efbcaa9058d9702a10d03081f000841010291ed86e99cfec50dd9d7b9af90dd0c9dc7e3fab503b1ffeba50882fc9f02a9d102f91f09010a2700060c01087a010a6801146c0161020200044801600402000013f7e0cfa1bfd31c88eaa5fcc12288baa0f143f7fde108d5bd06e313210004210101f7e88ee2e581ef5bef9c9287ef5b9ae295fd2099c0af15b8eb02df11010800002100080a01030603060400130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block36 : CB (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 19 660 0x64a01029d0200084a01052901e70100062901e601000a0391010d019801d7040103000702aa01b50100063501b40100063501052901c30100047b010e01ba010f7301ad0100067301ac010008730102bca3c7a7e2d08b04f5f185d985f106ecbcc2bec1068ccbbebd03f6d7d301c7ad4f22000c05cc011b7101a30401030016210101a9020300051c01a804020300061c011334019f01000434010c01a8010647011d019a018f0100045f0101db8df9c0e3d7b75e8888b3b48b3eaae1b6c1279de3f91fd7d937fb39111e00072601018790b48bc4d1e9038ec5ecf38d8b42c1b2b0f532a78fb521efb3068f3b130800002200165b010803b1017b01000507017a040203000503a0018001000402010c28011120018b040103000606010412010e039101041a010189040104001001f9017901000501f901780402000006e285dfe68c9da116bbb9d7b194df31abd3d8e3cd56bd9d92ef4e82c0d31b92e302a1130800000296f2d58b97bba9049d8de7e5b2bd01affd978aa723d5d08903f7d30481134b00041f0137c481d584aacd48d0a7a69c892bd0f7a5b903a1d6d162b502df111b000a77010490a9d08ee9d18b0dcdc7c8c1b49319b29aeebdfb2ec9a9f2cf01a58dc34997751303010a2500084a0102ecfea2f3a1fbd903e0bbd6a4d5a50187d9a8edb52a80e9d504eb8502850d03200005210115f79cece18fa706a3c4e68ba902b8e7ebff02ddff8f1dad01b10d01081d001001840167020200044b0166040200000abd90b5d8b3e302a3b9d789ef699e9fd527bded37fb01990901082000042b0103879ff3dcb9e6c905ccc9a3d4edab05b284f6f49701d2fba89902c6fdcb22d55703220009230109c58fbccf9ec50190bad1d9d71ae9cbeb1ca7c11dad01b1030108000003061f00130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block37 : CB (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],79,2⟩ : Box) :=
  MK (.cons zb12Block32 (.cons zb12Block33 (.cons zb12Block34 (.cons zb12Block35 (.cons zb12Block36 (.nil)))))) 23 473 0x602a701588b042c8705000503af012c8502000e03af01059d0200050801059c02000847010c01a40104ab02000601af01051e01f10100061e01f00401bf020306001003ac0102e10200061301e001000a2c0102810203000502fe018001000419010c039a0101e90200061301e80402030009039701e10100060d01e00100040d0101d30200061101d201000411010f02f90113039f01b7040103000856015b040103000a03a7010803f00118018d016501000507016401000a01b7011802a701630402000f02c5015b0100057c015a0100047d0109eeb19bf8adecb528f5e88181b1e726c1a1fdb3b707d985d7b347ddf31fbd751303010a2400080a012402e10106019d010ba70405d7020100030605d304030e0006170107018101dd0100060801dc01000419010d2d01a10100065d01a00100065501091801ad01000a18010c1a0102a30200081a010678010b3901cb0401030008130101c7020300052601c6040203000806010c4d010f1601b104010300040e010e1b0101a504030005070157020103000a010107570180030603001651015f020200042b015e0402000008f0aa83a5f5abfb13f7e0cfa1bfd3228ee5abda83029d88acd756e08723d327090827000406010306020008060103060200630101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block38 : CB (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],101,1⟩ : Box) :=
  MK (.nil) 19 680 0x30603950400060801052d010802fe01051b01ad040103000c6f0105069c019501000508010294040204000703d201dd0100064301dc01000443010602be010193fc80fbdd89db2094edf9a3d332d988b08f0c9283a702c4d10d0903081e001301e701d10100062501d001000c3801114c01c50100061301c401000613010502d701cb0100063901ca040203000601bf010b01ab01bf01000801eb01083d010d7601a90100067601a801000476017ec983efa2d8cf6cd1aab1818f4dffaac0dd049a948737fb511900050296010601aa0127cb97c4819b92b15593e3e5dba5df50aab293ce8f2595e7a5850dbfb1a901a7f101a70108000027001e4f0101a1020300051001a00402000501fe010940018b04010300054601800100040201080a011401ba0117018c01a3010007018c010502b401156a019f0100056a018cd1d1f988aafd0e94b98cd5c2b524dba8e4da911bbcbabccd01c2e5bf3be95d1d210007270101f490f7e3febfd507b8a6d6f6d99108f2f2dd91b719f1829902ba9f089d1e000b018801131c01890401030004140110029b01040e010181040104000452017302020004480172040200001cf6c1829299c3018482af8ce6b91be5d699f93d87ddd722e29325ab21000501d3010cf4f7a0addfad0baa9ff3eaf506bfae9983048aeedf0aa0a5048103011d000901b30115f7d58aaad48b02b2b9b5ebffab03d79984eaff049881f88d03e5b9a14fc301ab2100043f0101bbd7efe89ddb01d8e0a5c08905b39a9f02cff55111061700086f010ca1c6e8edc1fb728f8895f4e128a196d09b24aac7f705efc10597031c0006220107bceaceadf0c10a93eff791dd0a8abd8ae30ec5dad90698bf04cd1f01081e00042b0102f1c4f0c2cab3e509cdedd1dca6930497a886d78902d7aba1b301abe6ef3f9b090308000003062700170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block39 : CB (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box) :=
  MK (.cons zb12Block38 (.nil)) 18 504 0x614010a01a20110d104010400060192010c01c1010a8b0405870500051d01058504030400040b01052901d10100062901d00402b30400062901a801000829010425010a01a30104a90200051d0104a804029502010700041301940404030008130102dd0200061901dc0402030006690108440102b10200062101b001000a7301051101a30100081f01028d0200050801028c0200065201071601f901000621010e01960101e10401040008018a01650401030005590180030603001201c80171010005070170040203000c01ab016f01000501c1016e0402000001afe0edfac3efa901aad9c6dcccd331c7f4b0b50acec9d302c9fd0d21000701e801087101180297010a4b0163040100000ff3d5d8a1c6dcb92ed9f1faf2e295268582dcd1cb078e9dc7850199baa515c75d260005019201e197fd8ed38136bacfc9c31eeac7b1058af506e31106000018000801aa010c01ae011201a4015701000501a4015604020000529cdacb83bd810986ea8f9b839f1ccaffd2e1bd24d0dcf9b723edcc892df6cf3cfb5d11090a00000bbf9986adf3f120ba8da4dfe70cfd9efffb01eea4e5019abd02f90903084b00082f011ae7d5e696fda970d8b893fe9f6bc8c7e0b538dc9ced35c9af5ba7049313081f00081001080e01040601030602000418010c0101060f014f02000003064e04020900050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block40 : CB (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],105,1⟩ : Box) :=
  MK (.nil) 21 448 0x602010504af01d50100061b01d401000845010a01b7010201000601cb0102b4040204000701ba01f10100061901f00402030008039801074401e30100061d01e201000802a8010d01d401d50100062701d4010006270109028d01db01000a01d4010501ad01cf0100065d01ce01000601ad017fefb5c7d2cecded02f497dcd8d58ef702879081b6eaf50183e3d0bbf96fa7deff0880d5108b5d13010a2a000850011301ef01bd0401030006320101b50200065001b40100045001019cba88a19ac3d54ec282deb09343b1f6b6d31e91afad02aad904cd031d00080297011001bb010f3701ab0100063701aa0100063701097e01930401030006270106230110540101af020300051201ae04020300052d018003060300074501a9010004450162d5e4edebf2b909e0dea6e4bb0489db9aa10c9bfb06c50118000504010626010e2a010f200191010004200104020103060200060e010e14010187040104000a0101060901770100040901042501750401000002e2fa9fc39faf04f7b1da9b8d08b1ddeeb101b7c2d70cf5270d010800000306000002bbccaab4f6fbdb03f7da9ffaf8ed02b686cda5ff46f9f2b92487af17c1751f09010a4a00130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block41 : CB (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box) :=
  MK (.cons zb12Block40 (.nil)) 18 506 0x2000602010c02f30113eb0200051d0113ea0409fd0500051d0109f50200061d01052901fd0100062901fc0402ff020500054701fe01000847010443010a02ab0105bb020005570105ba0409bff5efc58ad5c504cad488db9da50cedcef0dcf509f6f6b90d89851f0d010803012500041c01dd040400000500060601045d01062701072301d701000a01d00102c9020300051001c80402030006018c010625010293040104000e018c0101f702000501b80101f604020400081b016904010300055401800100121501750401030012590173010004590102f185d0f5f196d90e8798d7ecc1811ebfaadae4f30293b3baad01f8abdf01a0c921000e0a01076d010a01f4011463016704010300041c011602950163020200042a0162040200000495cfa38ee9b5f311cfc5a4b7d9e53b84baa8ae97079aedd2e1018edbfb09b706260004160116018b01590401000041f9e9ecc39de703819a999aea8501dcebdbcb956fa7deff0196cbf95ba701b1250006018e0101d39ef0f5f88b09c0a48acfaf06d0a1cfbf3ffd8b30a15d09031a00092d0102de9ff2e2a8c98115fdf5f1dcb4ef10d3a0bdf2d70d83fd848d0199baa501b3bb019909082500144401043001510401000011b5bd9c96c6d691289d9fdefe9edb37cca1c2bc951afad080e114f4d6b10996a3108b1f09010a000003063000210101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block42 : CB (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box) :=
  MK (.nil) 17 532 0x404010426010477011803a4010181040104000538018001000855017f0100046b0102e5b586d0bbeb810ded8a9e8bd4f51daf91d4dad9068df1dc8d02e2c4bb028cc301c9030800002700120198017101000507017004020300060a01106d01040602000c02a7016b0401000003b0da9aeaf0d5fd04b0cdf085a88306b78acbcb89048083ebeb04e4fd9f0384e104db3b0d030a00000896b6ffbce787ef0b8c94b0d89cbb09e8a4b08087029f9fd2f107eda133064d000a01ac012401aa0161020200044f01600402000047ab9badf780c301a3c4f784edab0a859583bfa919b89cd08513abf6c90ee1e506c51303010a000002f2c8f3bda6f508b8c7e7c78905e2def38101b4b0a702a0b502c333014a00092d0101ebaaa9c5adc7bb08919c9bcffcd320ea86f4b5930de8eba6e701d8f3d301a1e504811d24000578011a0281011001dd015704010000529c92fd8adbbb09c0e4edbec1cf0cd087f2858118e7aea2fd03dff89903c5e903cb1d0800004de7d19cd0a2c901f8a6c5edb7e943b3d3d9b51ce7ae8316a68109b70301084a0008018f010a018b012d94efb0f0a09b01bdeaf2fdb4bd07bed1eaf8c90392c1adf36c968d64f943110800001e8fcf80b0f4ed718df4dfc18338f1eaf5eb2fb2a6c71590ff02c3130340000d30010b8cf0d4fdb2e7e740d2a896cdaaa51090c5f496a506bfb8e9db01ffe09f3d9f01f71d0824000e1201030603060400190101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block43 : CB (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],115,1⟩ : Box) :=
  MK (.nil) 21 495 0x602820108240110a10408990500052401089002000624010626010c04c1010cf90406bd020100030606bc04030e00087501066f01074101e10100060801e0040203000903b101c30100060801c2040203000901ba01e50100065c01e401000630010f019101b504019d020500074301075c01db0100061b01da01000845010b03ac019f01000619019e0100041101055e01ad0100061901ac01000802e0010801d901029702000645019601000845010a0292011a028a010513018101000a02b701028d0200050801028c0200081701073601f90100061501f8040203000a01800101e10200062101e00100042101096f01d304010300092a01d30100061701d2010006170109019e01c70100061301c6010006130105018b01a9010006018b01a804020300062001041c010452010f018d01cb040103000536018003060300077b01c50100047b0102a2d6a59289c0e306859c91e9bcd71acac3cc8fef0281c5e38123bdcf03931d1121000901a50112019f0111019301a50100064901a4040203000622011401010527019904010300040c01080a010413010d4a01850100064a018404020004420184a486be8ffab916d5c19cbaa6dd0fb7948bc6e707e68c94f701d1c6c101cddb0199010824000404010417010401010c170101830200000306018204020b000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block44 : CB (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],65,1⟩ : Box) :=
  MK (.nil) 17 543 0x404010814010712019f0100071201800100040e010521019b0401000005000e04df010715018f01000615018e040203000a6001018702000508010186040204000a01eb011401ef017f0100053f017e040200043801caf7fde3b2d5b304819384deea835fdb83c0d71e85d19f1a839320e7752703010a21001201ac01710100053801700100043801028092f6869ca8db01ccaddfd9f9e102efe7cf97f903fa9de0cd50cdb701b3d53321000c02f3016f0202000422016e0402000008fccfd9e2b98d0e809bf8d2cb069a9e91ff24b0c50bf1091d00072e01069c94feafc9c08912b7add3fdcbd50ea3dacc92a905e69cd79f0196a8f55e9302b5030824000704010d02bc01060191011a01b0016301000445010bb1b1e0f4aae0ff01e6f9f2d6fdd7b507e1b5cbc5e7d902eda5e6dcf908eaaced05a9dd03932703010a2a00166b01550100046b0154a1a28bd98fd501c2db94faaab103a9d0ffb5b70195e3ec8b39aacb07eb09030821000e01a50106b5e099c398eb14ff9eefa7e70490b2ddcf7fafd501f5af01b10903081d00160101043b014d040100000295819bbdb1a704e484cbf2f309a3ba9b46c301991106000001c280d9b4b6e35ca5a388f565c9cc9f14cb9f16db3b09010837000e2f0168b1a8a493c2bf25a8fbf7839f7bf4c4cae101ce9387588702f91a0005060104040103060200102d0123e39db787a59b7fd882caf08d43b9a4959739c0aacd0fbefd3d1301081d00130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block45 : CB (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],139,1⟩ : Box) :=
  MK (.nil) 17 552 0x402010c0184010bdd0401000006000e570108870200050801088602000801950104930200052701049204028d02010700047a0189040403000415010404010b3601d30100061f01d20100041f011301ac019901000629019801000a29010703a301b501000f019501830202000501cc01820100082601051101cd0100061101cc010008380102b10200062701b00100083a01074801ad040103000817010501f50197020200053101960100061301055a01df0100064501de01000445010804010a16010712019f010008120108028401029304010400062a0104110101e70200061501e60100061501072301d90100062301d804020300057501800306030008028d0109029b01c5010006029b01c4040200000588ceb6b082f2f31488f9bee3eeb315afe883d1891cbfb3d5a311e882cb16f29708eb1f03010a000004e8d3e9f992b2a51ebbb8bdf3e7a508a2c4ed9bc103a7c59ed702e0f48701a1e504a70d09030a5500085d0102c3c198ffa4fe9f06cfcbc6ffdbaf019de882b8c952a28dcf13f9cb1dad01ab11080000029b9bc4a1ddd8b10cc180beffbae717e8ade6caa916cfa383b70e8fbca915beb52ecf51084900040101064d01061a01160101054a01a30401000002e0adbfe1e5d2bb04b3c98be2b3e147f5f784e35f82e49d0cfb9d5d2100090a01060401123e0101a102030004290101a0040200000c8080f7f5cea97693e1ebc18d01a9b8c680b362fec3bf6ecfc502df0d0108000003062900130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block46 : CB (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩],83,2⟩ : Box) :=
  MK (.nil) 19 364 0x306008004001201960173010008038e010e7f017101000502f701d0f1cb92b0dfc703a6de84efdbb904d18aeeafa30392cdd3d102bbf1f744d31b092100070293010281ebc49cd5eefb01ab8bb0bdb9b319a9a9ed950ee4c3f70291f5271c000f0a010e02a1011801f8016504010000159ef292c989bed102c8a4e292aae0dd01f8d2b0cabd950480b195e3ff0e8bda9b0a89df14a90d08000002fc87d9a78f8bc10a92f5bab1c4a906cafa97b99304b5a6a09901b7d6cd02a9d104a71b08540008018601087c012802a40159010005018701580402000001b7d8f7b8b68c990591daeaf680b90ad9f2aae4f5109c94bbe10389f4e701dbc503fb032900057d011201a20103060200060801082101160192016904010300040601143c0169010005440168010004440114919df3f291db36d08dabb1e504dcd0d58f0ba59120e75d0901081b000404011a49015f0202000415015e0402030013180180010014160103060200270101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block47 : CB (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 21 483 0x60201090e01d1040103000b2501d30100062501093701c50100063701c4010006370107019701a7010006038b01084601131f01a10100061f01a00402030015028c01990100062d019801000c2d010801b6011101df019d01000601df019c0402000005001d01f40195040100000500082501a19c80e9bf02d293ffa36ab6fd02cdbf06c506000001aae5f0b7d0e191089aadd4db868b02e78b9dd8a905b0ddf5ed04c5dcb921c511013700052d010501a401dab2d3e7d9b4b9178890d9ba89d709b1decdf6fd02d58ffadb03e2f4bf05fd8909ed350800002600066501073501f599e3b2c8c49507c09cbe82fa8101d1eccef49b33bc88d313a6db44915d090800002200123c010183020300053701820100041101061d0175010005070174040200054c0100800200040601061c01131e0183040103001201c3010801ad01018104010400064201730202000432017204020000059392f7efe9b68b1cd8f0dac3c2d576bdb8ccc08b02b49ad999d302a085da8735a8cd21c56513030a2e00046b010e6901075501d1afa5def7fab516b0a599e5d19b2ab8f79ceca30b84c5edad03a6cef702b7fd089d350824000a340155a88da3d6fd9301a9cddee0f78b039890a5ffa558b4b8e50df48d0eb31d09082000060a010306030604001f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block48 : CB (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩],97,2⟩ : Box) :=
  MK (.cons zb12Block47 (.nil)) 22 540 0x601a5010eed0407b9020100030607b604030e000c47010508018504010300050701a7010005080104a60200086c010b01d701bf0100061001091801bd01000a18010c018d0102b1040104000903b7018003060300073801d30100061301d201000a03e60101cd0200062501cc040203000e02aa010d03ae01b701000601e401b6040203000630010d028701a901000803aa01061a01099501d4008206001402ae0106ae01b7040005028a01c7018f03000614010a530105fa01b50400060d0106029d017b01000d6001bd01ab03000420011001d701094401d3019303000a3001090388018a770082040007019001d001880300060f010802a401730100045401083801054a01a10100060801a00402000607018501000601bb018401000601e1011002ec010a02c8010901a301e901980082050005029001887602000e4b017f0100050280010d3d01c80187030004270101c20185008206000c01c90106080109150197790200061501081301052701947802000a01b0010420017d020103000c3d01018702030005120186040200051f01086d0104770104010200061e017d01000425017b01000529017a040203000e018f0109560181040103000625017f0100050b017e0100040b01790100050b01780100040b017702020004110176040203000c50010a4201080f0103060183720500040d01061d010180710300080a01736c0200061201080e0103066c690082030608000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block49 : CB (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨89,1,false⟩],97,1⟩ : Box) :=
  MK (.nil) 20 767 0x30602000c3b010283040104000803c00109028001f10100065d01f00100045d01091201c50100061201041001072a01bb01000e03b5011b02c801b101000a038b0101b702000601a301b6040203000602d20108420111029301ad010005029301f2e88f9fdfe9a507adece4a7c3b70d9df7a9e9b50ebd98b6c1018edbfb5bc1028b11220005018201054f01a4d58ffbfbb3adff058de5898dceb2d1098cbbadacc8d90bdfa9e4a6fb09a7eb93cd01a3f1ab2af301ab1f0d0a2d001b02c3019b01000601a5019a01000501fa01b29f81d3fce0bf09aad78ea394cd18ffd3968e9d0cd5e7f48908f192b303d58f04cd1d23000701f70176acb4a184c8eb0180debcd7c7fb018ba5c88ea301d5a595cf01a6918141bd1320000625010cd1ce82e7bcfba310f2bc92efb39703c791d8e4ab56b6fdcf05acb906e30d1f000603d40117430193010006430105550183010006550182040203000579018001000406010a26011467010525019504010300060601041701030602000f490193010006490192010004490101a5e09585d0c88902ace294bac2c701a8b3c4c48f658cc9d761e1dd6c8901dd20000602ce011602f0010181020005120101800402040008620179020200042e01780402000004ddfec1a582f1830492d098b0d9eb0b98c9e4dbe90fc7eefce113d9adfd2587391103010a2a0006260102a7bcee90ae94e508d788ae9ce28d4990dab9e918fbced70bac8507ef1f011f00056001100101044c016b0401000019a4bfeab1ae8901abe1a58a9b8b0ab0c5edf3d502f2fc919d6397db01e49305e50908000007f3bcf6e6e6cf01c9f78187fd04aadcdd9b07a387ef06b7c903cb09034700096b010da5d58393adab32aeec98a3b328e2b381bb16a1aaf908e9933909031c00052201078bb5ccc1d0c70bc290a3d9bf218dd1c8870d8fa7ed01d6ed01ab1b011d00054a0102ebb3a7e7fdf6a10c8482f4ee9aa574d3ed9aff2dbbf7c719e1ef2ecf570d080000030624000422012afdccf589a28b14c9ffe6e6af069b81a2dd0296fd9501969b02a11109081e00190101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block50 : CB (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨83,1,false⟩],103,1⟩ : Box) :=
  MK (.nil) 20 529 0xa01be010e01d1010f870407c70500051a0107c30403040008018201052901b90402dd0400062901dc040303000a03c0010a0487010583020005490105820402cb02010700041c01c104040300086c010666010b6801c901000810010758010501d301072d018b0100062d018a040203001301aa01ef0100062f01083b0102c7020300051801c60100083b010e039b0102a90200040e01093e01e904010300062e01056901dd0100061901dc01000a028b010702c501cf0100062501ce01000802c501072f01d501000801c7010501cd01c90100062b01c8040203000802ef010f018801bb0401000005000501b701b101000601a201b001000501b70186d087ad99aea1039fc6e5df8af306c2eabdce9b07c7b1e48d01d6c1c367ff01dd13220007029e0161c481b39de7cd5f9d938c93f72681b7dc9b1fd8cfab1c9b851dad01dd1d03010a21000a0601100183010d019801a70100061001090188019104010300061b01061701055301ab0100061501aa0402030005590180010004320101a70200063e01a60100043e0102b3d6b696c9bb0584c79198ef02dedcf0cd018a8b8b42ad019f0600001d00147201018f020300051a018e04020300085301064f01080c01018504010400040101040b0175040100007502070004260174040200001398abc891aaf73ccdced8be9711b09ef0fd0da3cc8906cfab3509010800002400040601030603060400190101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block51 : CB (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨79,1,false⟩],111,1⟩ : Box) :=
  MK (.nil) 18 491 0x4020107039201970100063101960100123e01051101e9010008770102910200050801029004020400062b01056201ff0100063d01fe01000a019c010b3b01eb01000802ab01072b01f5010008018e01073801e50100062501e40100133801d30100043801056701c50100061301c404020300092701c70100062701c601000627010d01b801b9040103000801be01019f0200062d019e0402030006180106140109018d01bd0401030005390180010004350101b9020300057801b8040200000389acc6a2eed7d11496b4b7e2b3ef1f84b7dcd5d10ca7bd94e71eabc902f91b0126000702840131a7c899efbce301d8b9efc5a1894ba0b0d2c567c9bc8901a384fb0cf5061e000801e0011230011320019b040103000406010601ae010e010104350101910401000003e5d3bfb09ebff533f6b4d4edc39b01badfa28788b30399c4a1bebf01df84a5bd76ddab0288955d11010a31000663014fa9b9b2f09095019892b4d8e08902be8c81b9c74ffaa5cb13cab32af301dd0320000d79017f01000544017e01000444010298aecbb7c5eba1048ef9d8dcd6e709f8d1afd1ab0b84c5edad0396bee10191ab0285090825000404010412010c35017d02000003067c0402000005cbd0e1ebe38718ffd3968e9d3eadc6bd93249c868b0e8295078535090829000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block52 : CB (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩],79,2⟩ : Box) :=
  MK (.cons zb12Block46 (.cons zb12Block48 (.cons zb12Block49 (.cons zb12Block50 (.cons zb12Block51 (.nil)))))) 22 608 0xa02de0109b302000501a00109b20401aef9a6efd695ef11b29e888de79d39948ffa93d12681b7dc9b4cc987ed06b7c90fc51b2700074401d901000a05a3010c480108970409bd83c3f6d5b3d5098091d4828b871a82d8d6e79b12c2abc79702a786a901969b350326000604b801048b040304000673010a04dd010902f5019b040103000901b8018501000601cc010704cd01092701e301000804dd0102bd02000604ac01bc040203000e018a01050496019701000602e9016f01000507016e040203000625010803c3011401a9017b0100070484018001000802bb0179010004710102c6ddd8e88fff9512bfa2818893a32ad0eddad9c10f9ebcc5a902bcfeb302d8cd01f7010825000404011601b5016d01000507016c010006028b010e2501040602001101b5011001cb0116018e015d0401000022feb38dc5a6fd36a0869ae8b703bbd2c8e10384e4b977d5750901080000019eefa8eaffc79d029ef7cda7b0b702c7b1c381b701a1b484a320b4f701994200070e010848010a6f01141d0155010005470154010010028c01083e016701000416010614010a01a70107d702000601a7010a01b50105f5020005080105f40402040008019e01053201bf0401c7c3efdd8999b311c9b7cae8e3cf089db0c4a59103bfbad6e140c799089d030108032500052701df040300000500062901063e01053c01a90100062f01a80401df02010600042d01d404040300041501051b01800100083501028502000508010284040204000d1001fb0100061001040e01051901db040103000411010a220101c90200050e0101c80200060d0161020000030660040209000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block53 : CB (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨73,1,false⟩],125,1⟩ : Box) :=
  MK (.nil) 21 479 0x4020108150105b9020005080105b804020400103e0104bf020005080104be02000801b30102f9020300051201f801000601a2010b2601d701000a26010b6901b701000802b301071401c701000a1401094501a901000a019401030606859ff79cdea7e313bfa49cc0beab23f9be8bcc8504f3bdb49b01ea96b74a855d030825001402d401028d0401040007029201f701000601a701f60402030008039f010f02a901f901000614010d029501e501000410010b1801bd0100081801061401096301eb040103000551018003060300075101e3010006510118e2e18694928b8939cfc0f1def2b70e8cd1bdf3b504a0e1fac17eacdb01c711010822000f3501c70100063501c6040200052d010b018a01b9040103000406010801e4010d01a401ab01000601a401aa0402000002b4d292d8859fb508fef5f6f482f706fbc8a1b5df4f90bfbf099aeb0cf5571103010a28000664010184ce8af99a9cfd01f1d1f9ab89c33abfa9a9af11b5ae9302a79f03ed0301082000140101053d01910401000017a1a790d0a59914b6c9b7e1d7228fbb87f901ffc7a90185df01f7092100043c01103e01018f020300042701018e04020000098991e1a5aaab4cdb9ffa96a708a28fe6f704e69ba50480db5d030108230006040103060200130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block54 : CB (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box) :=
  MK (.cons zb12Block53 (.nil)) 19 513 0x200082f01042901083a01051301c7040103000801aa01058702000508010586020008420105018f01d5020200051601d4040203000a0188010901fb01870401c502010600042d01c304030300041b017d01000507017c04020300062001061c010401000951010712018d040103000531018003060300066201018b02000461012cf7d793dcc4cf668cf49dd5a555b5bbcbed2ca1f6bb01a7f1570d01081d001001d9011a0181017b01000501d7017a040203000c6e01730100046e0104bed2afb7f1d2f304a3d7b7ddd8dd08d999a3a4df01c581eaeb16f7871ac10199030823000a24011ace85c2cccfeb61c7c695ed0a90d68762b502a1111500050a01125c011002b101670401000002f6b0d398c098ff0c93e4dfcf958d02fdd88ed79102f6a1e9c701fceef903e1db07ef750d010a2c000a0a01084c01164a01670100054c0166040200044501b8b4cbf880b2810da6f8af8ee6c310c4e4c3cdfb02d08ccf9d5cb4d7499701ab0d0822000404011a01a7015d020200044e015c0402000002e89790d18e9903fa8cd5e4d901a0fdcbcd09cbcb07852703010800000d9afc97f6b389bb22e8c0cad4e6eb2ef8b6d0c1e91cbcd2f0e10ba99cb505c0851889019f03010a4a000c3d010dfbb3baf7c79ed137838e8293eea16cefbce1b4c50182abbae58f0e8bda9b02ba9f5d110825000e100103060200170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block55 : CB (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box) :=
  MK (.nil) 18 518 0x40401062a01040602000a3d011337019501000737018001000501f601930202000522019204020005450108028a011201a0010187020005019f010b03f3017f040103001077017901000501e101780402000004c0a6bfb99483d728b7cb8a8c94890184dac597a4cf0ff8ac81c10bea90af0cd6ef11af01dd082c000a270102e7e8e6d5c0cced25c4f7d2a39710fccee8e305e1d3bb01d4b502df1c000774010802fb011401de016b0401000003a1e987e8a8a4dd07db9eafdaf4bd08bca08ecd8101808af4d50ccf9322d575112600072701018df09e95bbc4d903f3e9ac8594d7059fd49591a75d92bbe516a68111af1d090821000c6c010c68016b01000501d5016a0402000009abfca7c7afc53fd8b5ce83a566de9dddf10183b787e51be2ff02a3030123000826018ba2b78ac9b4b57de0a9a3dad901c6c1d3dd9b15a6c4a703e1db0bc71b09081f00080401064e011001010a0187015f0401000019d992dbbff9def966c2c99a9bfbab01f5bce9d9d1ad79cbbcaebf25c794ab5e9ef15bc102f909030a2e000a550111fbb0e9d385a54483b7f1f4e30dbac8e5b51cf5ad03930d0903081b000a3601530100055a01520402000023fdfecbc7a3db4387f7a2af11afdeed46e733111900070c010836010c34014b020189a5ecf6ddc30a89ab88c7c70e94cebdfb11bed2c91094c30cf5090308030200000306030628000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block56 : CB (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],131,1⟩ : Box) :=
  MK (.nil) 19 513 0x402010c02c00107b302000842010e01e80105df0200042a01091c01b70401df020100030601db04030d00040a010629010521018b01000c40010501d301e10100061301e00100061301052901f70100062901f601000a01a501096a01cf01000c01ed0102ad020006019701ac0100067c010747018f01000447016797c0cf84b08aff0195c9d8f9a5938b01dabeba9c99b720848ddfd706c1849101d1fd02850326000702cb01106e010542019301000814010b6f01fb0100066f01054a01cd0100064a01cc0100081b010417010702c001830100050801028204020400084101072f01f9040103000625010d7501d70100062701d6040203000a5401051501c70401030005360180010004320101b70200064e01b60402000446019ccefca2b2d19b4dd0e2d1cd993295d5c19d2ccfc4d109e2f11db3131c000c01b0010a6a010f66019b01000666019a0100046601059bc0ec91b0bda757a1e8e39aaf01859ad7c7d116e2d5ad04aec9039327031f0007610172c9c0819886a5038e96f5e8a2d92e96c6bcf720c1c6c913a6db21c5330d08000021000415010e670101970203000425010196040200001290f396c9ede72bee838dd7bd02cf8b8bc70ead9916db3509010800002300040601030603060400042701028adfb1cf90de8f05e0f496f1d0a70fc9c0b4e6f709f89fc4c32bb28b2af3018b09082300150101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block57 : CB (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box) :=
  MK (.nil) 18 462 0x80401061901073801ab0100061501aa04020300064a0104130101a70200062301a601001054010b310199010006310198040203000a029901051f018f04010300057c018001000e1b01018702000508010186040204001a018d01770100051b01760402030012700175010005740174040200046d01eba595aad4d509b6adc6daa30392e180bb03e1e6f15bc104a71d011b0007280105aed8ee98ab84dd0ed5bab4c797af0be7b4d495f106a8f2b2cb22a2f7068f0d030822000804010847011402c5016901000551016801000451011bc6f59cdbdab98b11bbc2c2f1a2bb3bb1b7e8d714cc97c508acd903dd131e000601e8010c01ec01060401104c01590100054c01580100044c013fb196e8d685d90399edccc99bd106e781a2dd9302d0b4ee8901faad91499702c311082300080a01050196011101a20151020200044601500402000007bafcd28d9908bfe9a59117f19acd02a79f05b1130600003edf8bedf58ddd08beb7cba6f6ff05b3edf48c8708f7a080d504f4d3c34997048f1103010a00004400083c016dd8a5bff4c18707a4f384d696b707b2f6ab8eb703a5b1e9dd02fefcb902b4a70285030824000406010406000004000608010301000b0c01040603060400130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block58 : CB (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨67,1,false⟩],147,1⟩ : Box) :=
  MK (.nil) 15 504 0x402010a3c010a4f010ed90407ad050005180107ac020004180108490105b30402db02010700047601d904030300040f0108150104cb020300052801ca01000c01b401092601f10100102601049d02000c1401071201d1040103000e7801038f0200044b01057c01df0100061301de0100085501000002e50400061701e401000a1701052b01bd0100062b010b019d01055701f50100082d010a170102c90200062701c801000c3c01051501b9040103000a2a010285020005080102840200061501073601ef0100061501ee0100071501800100056c01d70100062101d6040203000704010501d5010b01a101bd0100061301bc040200050b0105018e01b1010006018e01b00402000005a38ed585e8c5931af28bfcdf90fd7fa8848e83f33acf89c8dd0f91b6c702889502f9280008230101fab5a0abd4cbfb01a3a1999bb0b5018edfbdd116ba990e91510d011c000701820163f3cfb1afeaa101acafc5c593d743a4abb197088accaf0c909701b51b0108000021000415010e01800101ad02030004230101ac040200000d99bee4bcd0fd70a0f5b9fa8d06ef81ee87499a8704a71b061f00062301089ec1e8e791850bebc7dfaeff1c9cc3a8c50294ecd16f9502f913030800000306000003aa8f8387a3ff9b04cabdfbf9c0d706e58c9684bd109aace5b102a3f4c55297750d084600170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block59 : CB (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨61,1,false⟩],73,1⟩ : Box) :=
  MK (.nil) 19 496 0x4040104170107018601e30100062701e2040203000f3901db01000c270101c30200065f01c20100065f010b3a01b30100073a01800100097201a5040103001e3b01074a019704010300040b010529018f01000629018e01002001bd010195020300050e01940402000005000801e101018b0401000003b0bcfc82fd930c8c89b2a9830cb08cb28504e4b303931d1e00072901048898b0bde686e96cc28cbfa6c743cc8df98f09a1b3e30986a109b93909081f0008040108080106029001180189017b0100050f017a0100040f010406000071050005070170040203000606010c4d011002b80165040100001ecba8a786bff130faf495deed5c83dea4e3629f8aab1ea6c366a375030823000c028b01200283015b0202000467015a0402000005d3c88ed2fb9f12c6e2eb93c92fb1d1ce850bd5c8b103919d04a5110908000005a083b08fa1ad11a2ffaab18f0be885ce990ec683ef0698bf0de9751d08000002cdc8b3baa9990dfa9c8891fb1ffcb792c131caefa90d898520e73d0362000b430123e7ad88e7fb1888f0e5ad02fb869103a99f02850d0903080000538f89f8dc9fa701d1eebcfab5e345d8c79ed936a4a1d724baf31dad1f37000c29015483fb9ceefecd028d90e3c8bbbf02c6828abcf728d6f5f70285a97509010800002100101201030603060400170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block60 : CB (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩],61,2⟩ : Box) :=
  MK (.cons zb12Block52 (.cons zb12Block54 (.cons zb12Block55 (.cons zb12Block56 (.cons zb12Block57 (.cons zb12Block58 (.cons zb12Block59 (.nil)))))))) 19 583 0x627012bbccb0415dea9070005250115dea503000624010622010c01d4010de90406f7050005200106f402000620010431010a02c3010b870405c502010700041301c301000602f90104150105c7020300051201c601000a5e0107039801dd01000c029401074a010b02800102fd0200067301fc0401bf040006049e01be0404000005000e038a0104f102000603e001f001000c03cb010503ce01bd01000827010501dc01a101000603d201a001000c028f01051501eb040103000a01e80102b70200061301b601000a26010283020005080102820200061301056f01ed0100066f01ec01000802d701070e01f90100064401073601e5010004360109a5aada8fe8b18112d0ffb485eaf31d8bc8eba9a116d4a78a8f09df898b01a0c951110824000408010902c701c7040103000c6e0105018201bb010006018201ba04020300080b01490401030008520104120127c10413e3050005190113e004030400050701870100051f011786040bc905000535010bc302000c01950108b9020005080108b802000a01aa010a270105e70402f505000501ad0102f304030400040f0101930203000501aa019204020300087f0108040104430108690107cf0200053f0107ce040cf8a5c8e7d7d48511e7d0ce98abc91485acd3c0e1069ca693ef69cc9f30b947010803012700044301e7040403000a150106d9020005080106d8020007150180010004110104bb020005080104ba040300051101040101071b01cd02020004160103cc0401e902010700040c01e604040300060c010306018304010600110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block61 : CB (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],77,1⟩ : Box) :=
  MK (.nil) 17 548 0x40401085301083901028302000508010282020011018f01f9040103000f7d01d901000612010b01d701c704010300061b01061701053e01b70100061501b60100083e01054c01a50100062901a401000629011001ed010b6a019b01000623019a0100076a018003060300076c01a1040103000637010197020006470196010004470106e481f2e892fdc905d99eefa9b1ff03d1a4d4bbb502e0b480ad029bb3cd67ff03cb22000c01d5010401000b1901018b0203000514018a0100062b010c64010183040104000e50017901000507017804020300084c0107a5f1c7a9bcc9d1349bc19280e08301e18f8a99f48b0186af8addeb64e7b6cb0cd6ef15f93b11090a29000858011021016b04010300040601063b010306020012410169010004410118a9c6948996d50498c482b8fd44c288c909e4d514bb33170007028901086501167e015f0100047e0101b397f9b3bc86f904cceef4e0ac9d0d86a0f9eab91fdb9589cb31f6ced90ce48111090800006aa1a5808d9295018dd3acd2d0cf2681b7dc9b1c9b8544913b0940000a01a0012698a6caddbc9f4fa4ff9daca924a5eadbd924d3f105b127180013018301046d01530401000002d8bf8185aab105ebc6f2c09308a5e5b4f30abb92ef029ba504930600002dd185decfa39d01dbb5e8a5d29b01d0b480f9c915a6c4a71abcfd328901dd0308440008290141a5b5ca8b94b50282a7868f938157f4a1ae83029bb3cd0c8113030108000003062100110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block62 : CB (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],53,3⟩ : Box) :=
  MK (.cons zb12Block20 (.cons zb12Block31 (.cons zb12Block37 (.cons zb12Block39 (.cons zb12Block41 (.cons zb12Block42 (.cons zb12Block43 (.cons zb12Block44 (.cons zb12Block45 (.cons zb12Block60 (.cons zb12Block61 (.nil)))))))))))) 25 523 0x200060801ef01000675019eee0401cfbd020108000503bd01b704040300050701e90100052f0130e80418c1050005590118b402000659010412010515018701000c01800109c7020005080109c602000e03e70106d9020300055401d801000b01ca01e1020200056501e00401f10400066501f001000825010a210107b30200056f0107b20403df02010700043601d9040403000e120106c3040104000a2e01050383019b0100062e010b028c01c50401e3040005029a0101e2020008029a01094401f501000b2301ad0100062301ac01000823010721018f040103000601e501000002a1020500050e01a0010006028601065f01028502000477010a8fda819c87f6ff6a969dc39ce5cb6bf3ebe482ff4c96a2f2b536a6c6d918d5f109b97513010a2700040401062a010692f8f1c786c09321e1c2fdeee2833da7b4dacdf910cc8089d775929105b11d0908000024000c2001111801df040103000410010c010105019b01cf01000601ab014d0100053c014c010006018e01080e01081e01060181010ca10406930500051f010690040304000a1f010a850200051f010a8404058302010700041501820404030005150180010004110105dd020005080105dc0403000511010a3e0104b1020005190104b00402990201000306029804040e00040f01018b020300041101018a0402040004070141020200050901030673040105001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block63 : CB (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩],89,2⟩ : Box) :=
  MK (.nil) 19 524 0x61f010c058a01018d0203000512018c01000a03ad010705810189040103000e0283010c01fd011a01f7017904010300085101730202000504dd010502d301f7a1dc82b1a09704b3fff3a2edfd0281c2e2ccbf7980f2cd7ec4a35ba7018d030821000608010803cb010806010803cd01180187016701000501f001660402000004d6bed3ccbcd18313a9cbe3fbd8f111cfcca4b8ed16a1fbe0a9059fd2dd0698bf0bb12800087f010296c0d1feeae5890cf3dea0f0ed910afdcbd2e9f307f6d7fcf902e59ce101ead704a70d09030a27000404010602bc010748011b02d201650401000003ebf8d6c0cc86eb78a4ee82d49b01d8bfe6b5a301fdb4bac910c08f1dc7270308000028000502c90117028a015d0201000005000627010623010301001101e1017d01000507017c04020300053201800100042e017b0202000501ed010402000003a984dcf2d3fcc121e8d883c0d12583e88df936ede3cd23a9ef01ab20000701db0114f4fdcfe0c1ab34eedd948ed963f8c0b7b13b86d4d328e8db6113031c00153f016d0401000005a5908dbdf1a2e11aa5cad7e4c7bd33b6ccfbf1b971c0d4f4ab18e1e5c91fb19512dd018d080000032e000f3001040201030602000d28010d0e0104060200120101081b0101867403000406017c01000506017d70008204000a1c017a6f0200080a01726b008203060600040801060c010306686700820600130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block64 : CB (⟨[⟨3,6,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 22 575 0x408016a680082030606000903f601e701001862010703f301ef0100061b01ee04020300092501e304010300050701d30100065501d201000901b601cb0100040c0107039e01bf01000901aa01a101000802bb011c01aa01091b01e90202000602df01062e010d04d601df0100061301de01000b01c401cf0100063301ce040203000a01d8010c039d010d5f01bb01000501c8019f01000667019e04020300070a01990100040a0106029601040102002201be010501dd01d4018f008205000f5301d901000d048301d10100061701d0040203000d01d101c30100061301c201000413010f02ff010602a0010d029c01b101000601db010421010b02860197010005028601930100064901920100084901220101062101051301e8018d0082050007018201cd0100061101cc01000802b20101b30200060801b2040200066901910202000556010e01010901e101d2f2cf8fdb9498f504fdac8a9be5a3cb0291b39fb8f4c30297ca87d2fd01c2ebeab176c3a703931f03010a00002d000b01d501c7040103000901b001c10100061101c0010008019d0101b50200060d01b40100056c01af0100061d01ae0100061d0109019401a504010000018f07000611018e040203000731018b01000631018a0100083e01160185010b5a01bd0100060d01bc0100040d0101b70200061301b60100041301073a01ab0100061301aa0100061301052701a70100062701a6040200051f010610010515019d040103000a27010189020300041a010188040204000c0101080a0103060200070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block65 : CB (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩],101,2⟩ : Box) :=
  MK (.cons zb12Block64 (.nil)) 29 593 0x306039401fc060004080102fa01f4040006240107b6029a04000e2c010902d401b201c600820500051e01da01ea030004080101ca02000803df010c03b50105ab01e604000d028001a8018b03000414010c1e01048d01d80400041e010e06a00109028f01a301880300054a019a01d00300040601716f02000410010901a0018f01cb008205000730018c01000a140109028f018a01a50300040c01052101af018603000442010902ad01c30401030007028f01e50100061501e401000615010703a601c70100067d01c6040203000902dc01ab0100043201220185010b01b301a801a4008205000b028a01a401000601a5010863010625010863010a250101c502000601bf01c401000601bf010810010448010c048c011e03a5010e5201053a018701a400820500051c01ad0100075201ae01ab0300081401093601a2018100820500082601060c01028901a10400085101126b01050c01c0018500820500073301a10100063301a0040203000c02cc010d3c01bb01840300043b010601d10103060191040006080190040200072f017c008203000c4e010802840105120192780082030606000513018b01000613018a04020300093501870100060d0186040203001a2801103a01018102000540010180040204000d64010809017704010300096601103f01790100041c0177010005070176040203000e6e0171040103001201010e2e017d01000414017b0202000409017a040203000609017504010300061101730100082e010c28010811016f04010300040a0103060200080b016d04010300060801030602000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block66 : CB (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨97,1,false⟩],111,1⟩ : Box) :=
  MK (.nil) 20 684 0x3060200083e010534019d01000a019001093e01ef0100061101ee01000803db0102930200062d01920100062d01061001051b0187040103000642010b04c3018101000508010280040204000637010a23010d02f601ef0100062701ee040203000601ac01074e01f701000a018e010502cf01e70100064801e601000448011993b3e6f192b714dbb1d5cfd301c9cff49f03c6db07c9511800095001117001d9040103000701a701c70100060d01c60100040d0101cd0200066701cc040203000f4001bb01000610010930019f0100083001042c01040601041a0103060200140101051501bf04010300053701800100053301bb010006019301ba0402000004d78aa9d5f3d59f0196b6bcbecc9109cdb2d5db02c7b4ed05a9a309f509230008280101fd9fe9f0e3df9504a0c887d5a7ed0ceafec2a8fb049bbdce9929e3950fc5750121000702c8011d83bcba95e6a311fcade8cf950d9eb4bba701fa93ed01a0c903cb0d1c000e02f8010f23019d01000623019c040200051b010501ce010f029601019302030004550101920402000005e3d4eb92e4a4bb1cc9af9baaefb50e96dbcd9f930387befbbb04c8d7db01c5e501ab0d09030a00000298fcf1f5c8fcbb03a095b1aaa8c302e7e6b8c9ad0394e791ef11e6df05970d01500005018f0109aadaf0a188d711b299dbc08706a4c7f9d9019b8ad917bf01ab1f0d1c000b01c20102cafabdadf7e9d902aeacd8f8de8503a1e1abeddb0289e0aea90b81a317bf02df1303010a25000801011058017f010004580103f5a3ba9c8695f1268df69a8af9b722ff8bb4969703d0cff3eb26b8a104a71b09082200042d01000040d5dcf4b0b6bf0197d1b1b7b5b901a3fce8eb02ded7c977df33061d000e330103067d040100000cfa9b83e6a3a51e8aaeb7cacf3acdb8809766ad8ee913d3cd1cab09010825000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block67 : CB (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨89,1,false⟩],123,1⟩ : Box) :=
  MK (.nil) 21 467 0xc44010599020005080105980200041b010e2f010401000603940104a80200065b01071c01ef0100041c010602010616010b019a01cf01000458011001f0011401ec0102b10200061301b001000a7a0102c1020300051401c0040203000801a801094201a304010300065301579ec2bccf90e4c95ab1a7b8abc8f10195cdfe80e3cb48cfefa6890aaeff8d01f48706e31103010a2800107e01028f020004420105018201f30100061d01f20100041d010849010901a201fb0100066501fa01000665010d3c01e101000410010b5301bb0100082c010428010439010c45010f01f101e7010008390104130101e10200063d01e0040203000601c401091201c701000612010b01b801b70401030004110100800200096501a90100066501a8010004650102d9b1b390d5fcf704edd1cdc2df9f0383a88ccad771abbdf16d91cf0cad0903082100053301ace48ea3d0efff02b8cfe88cf0df02aee2c297f10fd5e8bd09b18109f51d00150181010191020300053a01900402000046d9bbd6b6fceb49e6da8d9cff2e96c6bcf709baf7e10382d302c309012200113a01062a01018d040100000a93afeaccd2a93afbaeddae8f309c9faae9379bdfe50fe09d02a11303082400040801030603060400130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block68 : CB (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨83,1,false⟩],137,1⟩ : Box) :=
  MK (.nil) 21 626 0x601b0010b8d02000508010b8c02000854010e01d70107df02000801d70104890200052b01048804028702010700046a0184040400000500080601061901071d01cb0100061d01ca01000c01c20109018301930100061501920100081501052c01af0100061f01ae01000a019001052701fd0100062701fc040203000c01ac010a3401077301db0100061101da040203000703ce01ad0100066201ac04020300067401111401b9040103000a6201074601930100064601055401dd0100065401dc0100042101080401041901082f01029d0203000512019c01000a480106028201029104010400040801133801ed0100061501ec0100061501072301d70100062301d604020300050a018003060304000502ea010b01ca01c301000601ca01c20402000006a798dcede4b6d515bc99f8ac84ad238299ffdbc903b4bb8e9302c7ee9d03d1fb09b91f08000002ece39be5b5a48b0ea2d0cbf5c2e30fb0d1ddfb811988a8b2db0c85d2c70ca91b014e00092c01048fd19bcebfbce10eedcdf0dfa5f50eedb1cbe1bf10a6eebbe70dc7d1fd4e9d018d1323000901fd016ff9f58ef7ffd90193fec2a5f7bf53ddc7f7ef1bc7bc9303bbf7069f1f031e000b77011601d00101a3020300056a01a20402000004a6c1ddfea6d1971a8baea4ade3c114bea987accb14eddfdf8b29be8e913de1dd75092800070185010280d3f6b69ef08d06bde9eed395ed3ddaceb19b179ec7d908c483018d13010800002200145d01042501019f040100001889f5b2a7d7f73497cac1a3fd0daef8db9f08e9fddd0288af13062100062401129cb4eb88f2d12ae49d95b08139dd8391914897a28f2ed3c935c3750308000003062200150101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block69 : CB (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩],83,2⟩ : Box) :=
  MK (.cons zb12Block63 (.cons zb12Block65 (.cons zb12Block66 (.cons zb12Block67 (.cons zb12Block68 (.nil)))))) 21 640 0x614010803ba010c0484010bc90405e7020107000431010b1c010701d201c90404e504000601d201e4040303000a770105c90200065201c801001002b50104a5020300054901a4040295020106000467019204040300090388018901000670011401b10105a5020005080105a40402040009038101045b01e904010300060182010902e701c501000e02c30107019a01fd0401bf040005290101be04030400080b017b040103000708010904a70109ed0404f70500062701f6040303000415010e290108c5020005290108c40404a3020100030604a204040e0008018101057b010803dc01a30100060801a201000613010503a6018b0202000501bb018a0100081f01051101f501000801930102c10200061901c00100106601020100064d01029a040204000b01d4010e4601080401041901082a01019f02000615019e0100071501800100041101019b020300051c019a01000459010c3a010b12018d01000612010a6501018504010400040a010408011a01ff017f01000570017e040200046901abf5e3f39fe79b098db392e5b8d548abd69da506f5dd0417000601c4011601ca016f0401000001d093b985f4dabf02819cd8eabe830181c8a1f98d01828fe7eb64c9fb11c12f010800002900080183016f0202000425016e0402000007ddcfb293a0cf0f8cf4bae09302a983dffd0185c5bb01bcaf01992000072d0107dee8f2ecc8adcf15999281cfe5bd0784da93b6a904bbffedcf02ebd0a937fb1f030823000604010425016fe1dbeec1e1991b8df184d9c702c1f19be76da4df218933061900081e01030602001a4301030663040100000cf7e7e1cade848904e3f7ec848be1068981e4a48501cbf6ecff1282970ea91b01082900250101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block70 : CB (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],149,1⟩ : Box) :=
  MK (.nil) 22 596 0x402010e01cb01139d0200053f01139c0409cf050005180109ce04040400063b01052701f50402fb020100030602fa04030d000415010a3d0105058401a5010005080105a402000803c8011203a301073701f901000c01c5011002ff0104930203000512019201001002d80104c502000a1401092f01ed01000a7a010602d501091301cb0100063201ca04020300060101052401b50100044b01057401ef0100062a01ee01000413010646010383020006029001820100061701093501cb0100063501ca01000a01b3010501b801fd0401000005000c0401041901097e01d70100061501d601000c01930102c70200066901c60100087e0123e49de0c89af48927ddb1deffe0e72fc48da08a890293b3baad19829f13910903082200065e010bd8d4ffd3869fbf09a4f1a891eb8b0ccfa1fbf2bb0285bbd9dd6fdced66b97520001002c5010295020005080102940200041501094001f70100062901f60100077a018001000406010859010d3401dd0100061701dc0100081701071d01c50100061d01c40100061d01062101091d01b50100061d01b40100061d0103060200040f010801b00101bf0200061101be0402030006360101b1020300042d0101b00402000019b5d4ddfab3af0188fdc5a199b301f68ea58fb102b8d0fac304c6cb8102afe9510128000724011587b1cfde9aeb2693ecb7b78d21cdfc86d5039fb3a902dcd702c313030800000306000005f2ece6e9b1b502cdebddd79d019699a6ed5dd28d01b58313063e0004230156fcdac4fd93e7018fa0ebf598f70ffbe2f4b312b1f8931b92e3749d1d01081f00190101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block71 : CB (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box) :=
  MK (.cons zb12Block70 (.nil)) 18 596 0x465016b01000601d6016baa040cf5bacfb6f68299629cd485dbb348abd69da55da9a59118dce522931b092100066d0135d5040404000804c00124c10412a302060004570112a0040304000a01840109e1020005080109e00200066f010e01e10106b3043794cba9eed5af01e3e1b2f386f1068a92a9b8d308cdb4818904eab995068f9b04e31f080301000306039904033000095a01950100044801080401061901075801af0100061501ae01000815010501c401ab0100064301aa040203000824010712019b040103000a3f01051f019104010300052d018001000402010b02b901890100050801018804020400062f010c1a011a01a501770401030004060106029d011201860175040100000a95deb6bec4ed4289b992f1df0293bcf9f5d10185c5fea524b0c50ea95d23000802c50101dbb9d7da90b703f4ccadb0cd01aeb0a18501ba955d1f0618000701c00190d3e294f880a502f398b2b1a5cf06cdd2b298cb0885d682fb3f9d9739b301a92000046b0118019d01690401000020fbd2dff490d4d92ababaa682b4cf25b0e2c7ebb32080a7a8b130d5a71889391d0827000601c30101e4b4fdc4a3f4c50cd5aad1d79bdb13f5f5ebe89f03baf4aed30298c1ff5ba702a1110824000c300101c5c9bea68c98cd01dfd9a8f1aca703a7e0e0ef01b4dbc907c91f0d010800002000060401146b01065101590401000055b888fb92f0cd028edae3debffd01abacf6c3cd01b5f2e5ad01a1f0eb66b9130308000009fbb68b97e6b12ee180e1d9db3dfdadade70bb59ad5039fa5018d1b090800004900060801030603060400130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block72 : CB (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box) :=
  MK (.nil) 17 573 0x80401041901093f01d50100061501d401000d1501cf0100061501ce0100082a010501dc01b90100061501b80100061501072901ab0100062901aa010007290180030603000601e6011123019f01000623019e040203000a03aa010f4b01910100064b0190040203000801ee010d9988b481acabdf588bfef7b0f9f32fe08fd2ad9306999397df07e19ed103a6cd3311082400151f01890100061f0188040203001401ab01018f02000611018e04020300063601018702000555010186020004540104b8ed89c9ddc7dd0ca3f3b2aaee910becbaefd08d05c7b5ee8f02c1b6a123d35d130823000804010627011801e101770100050701760100044401060201082101040100051301060f016d040103000408011801970163010005019d01620402000073fc89f5d3bfe702c5b8c2e983d901ece0e6dea3018fd0f7a32ad6d30ea9391b08000036c0cd8b89e8e703e9ab9fb1bcc105b4a7f1ebb703a987b8d56481b340d53901480009019b0114b8f3c68db1acd90e889bd985898f18a9f6d597e312eefec8c7058991e104add7391303010a2600060601041c011601b10159020200044b01580402000001928efbf6e7bcad2292bddecd9b2fc59ccdbf05b5b6ad2afb01ab1f210004240137facef9c6c3e501c98ddc8ef09105aae6cbb5e107e3d7c98f05e4aad32397490d08000003250009230111aef0e3c283b11d92dca19ef928d8a9bda30ce284fd06b5df39061b000827011f94a293dcfdd501839a84a6cfdd52a7a1f0f74ca3e0971faebb05e50d01081f001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block73 : CB (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],177,1⟩ : Box) :=
  MK (.nil) 18 467 0x601a0011abf02000543011abe040da105000543010d9f040404000603e9010412010801a8010e8d0401000006001601d601098d0200051901098c0404cb02010700046501c6040403000507019f01000508010b9e040204000c560107e90200050d0107e80200040d0106fb0200060f01fa04020300051501e10100061501e001000c01b001069b0200050801069a0200063b01071601cb01000a62010b4c01ff0100064c01093a01f30100066001f20100061301056201d70100066201d601000c6201082c010c6f01048f0200081201042701051901eb040103000a2e010549018101000601e301800100082e01051901c90100061901c80100041901040401030600800400041301029d0200050801029c02000601ad010f7001f50100057001fdc68f98d8bec503be8d98b682b903969cd0c28102c4ad9edd34899f368139090821000608010801990142e9b3a2dbb2910b85cb8ec0fd04c0cb92e903d4d3970291f502c30301081e000a0101136f01dd040103000627010d5901ed010008590101d7020300054801d6040200000500040201062a010585aa8385a2cac50aaaf4d9efc2f759d8afd88160bbcdcb1fd7d902f91b010820000612010e010104080101bf0401000003060800090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block74 : CB (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],75,1⟩ : Box) :=
  MK (.nil) 19 485 0x404010a53010b7801e70100111201df040103000627010901b201c50100065401076601b70100061b01b60100041b010704018003060300054b01a90100064b01a80100044b0118028801075e0199040103000a27011329019101000629019001000801bb010c0197010d74019701000674019601000874010566018d010004790107aaf0f0adc3a79b20e2d4c4dbf8a50c88fbdc90dd03d2bf908b12b1a7389701ab0d090324000702d10142c9b9d7dfd79104dd85f8bae101b4b395c565c2d57ae5018d19001501c3010183020005080101820200061e010c0192017b0401000073060005070172040200051e01047e011402aa016702020004620166040200002ac0fa95d3cef502c08fafbc8da304d2bbfb98a908fbb6b3cf0194edd701c5e5028509080000019cdee3feeb80f1d7099cb38fa8888fb103e5abf9c2acf323b0e0f1dd42c5bab343ffcd499702a30d030a56000401010a01a8010624011a01aa010a0188015b0401000067eaa692f5cd349bb9b4b502e7f29f0185b9751303010800007dafaff4ffdce706eee3e4dabdc90bb4b5e9e1ff12aac6f2d7108cc7930794f315d15d03010a44000a40016689f1faa3b68703f3b2dcc9faf102f087cab9bf04f3b98fe301d6c1c36f95062000060a01080c010a0a0103060200170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block75 : CB (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],79,1⟩ : Box) :=
  MK (.nil) 18 498 0x404011056010515019d01000c5401020100060286010292040204000a3f0101ed02000601f101ec0402000005000d4a01d70100081801061401091e01c3010008320108019c010d01bd01af01000801bd010b01a901a30100071201800100090e01ab010006019701070189019f0401000005f680d8d09f8df11e87f79ffca9f907d9f0f9a4cd04fea2b1f11ab7f723d309032600072a010486d1a8b6f3ccef1194ebc8f6e48307f7de85bee30f91d7d7c901f3f3b15ba701f722000801b5011243010502e10193020200051401920402000566010c2c01018902000a2b010802e0011876017d01000619010417010e5d016f040103000c3a016f01000501a6016e0402000023deaedecfccf10aec8685a5a108e7b7a8970fdef89709e6d7258b01ab1d23000501c0011601ec010a01d00163040100006f93ecf4a6a89d019feec3bbb2e501c286a09fd944aea2cd10f9e1048f130308000041e3b3c7b3a10684b197e922848f1deb391139000708010401001701900157020200044201560402000004fcbe95b796f903dcb7c298eb03fabf89d302c9dda561cd330d1f00041d0102afba92a6ca9d01a8f3dec0ad668fefd138ad89019ba95d1f011a0009260101aabab2bca6eb09abd2c1b1eb17b8ead8e913c2fcb50881970cf5390908000020000a0c01030603060400150101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block76 : CB (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩],67,2⟩ : Box) :=
  MK (.cons zb12Block69 (.cons zb12Block71 (.cons zb12Block72 (.cons zb12Block73 (.cons zb12Block74 (.cons zb12Block75 (.nil))))))) 23 773 0xa32010802dd010feb02000a02dd0115ff040b810500051e010aff040304000c02cf0105018a01e50404f7040006018a01f20100060498010501a101c901000601a101c80402a504000601a101a40100044e011202dc010b01000601cc010bae040fdbfbae84e0a6bd23fd8ce5ecf98f37cac9c990d104bfa5a48502bfebcf04f8eb08eb1303010a03012c00043401d701000c1f0109b70200051f0109b60404df020107000503be010834010502bb01cf01000602bb010d05ad0104a10203000502ca01a004029502010600042d0190040403000a02da010b02b801b101000c02e00102dd0200061d01dc04020300073401c3040103000903a001af0100061301ae01000a01d20102cd020006038d01cc01000601bf010702c601a101000622010a03a4011103a201f901000a019f010903e601e101000603e601e00100060d014f01000526014e0402000b048a011201a10110ab020005230110aa0408990500052301089502000623010a7a010c010006038f010cce0406a902010700042301a7040403000801be0105f5020300055c01f404020300063e0106140106cd02000c1401074a01e701000638010902fb01890401c504000503920101c404030400061e010853010c3901059302000812010801d00104db0200082701053b01c3020200053001c201000801ad01091601f70100041601040401030600800400040101052301bf01000868010801f6010b62018f01000662018e010004620105dac3c2ce878d8913a5c3eabb999117a58bf889f91bc191b2d10b8fbdb509e0a730a1330d010a2700040401157701f104010300060194010c5b010285020005080102840200064201074c01e90100044c010395abd3e4f9e1950280f4eff39bc76eea9ac4ef03b8ffaf5feb01990301081f00040101056d01cf0100066d01ce040200054c010c0101055501bd040103000419014b0229cddda0a916c6e6890996a311af0d0106031400053c01040601030602000411010a2e012891020005190128900414930201000306148804040e00040f0101b1020000030601b004020b00110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block77 : CB (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],89,1⟩ : Box) :=
  MK (.nil) 17 571 0xc06a9011d01000602b0011d90040e04000647010ec80404040006019a010a03a30113fd020005710113fc0409ff02010700041801fe040403000a0281010a02920109870404cb02010700041e01c3040303000e02880105bd0200060c01051201ef01000c028a010515019701000c019a0104ff020005080104fe040204000b04f001f101000b02d501850100063d018401000c52010b4c01cb0401a702010600047001a50403000005000702a201e501000701e801c70202000501e101c6040203000b2701e70100062701e601000c4001051501b701000c3e01029102000508010290040204000629010425010501d501eb01000601d501ea0402000501cd01093201d50100085401090e01e301000d2001cf01000612010b2201c90100060e01071401b901000614010d2001ab04010300055801800100041c01132c01990100042c010a68011802bf01052501850100083a010634010e380101830200057c010182040204000401010e1f017304010300040a010449010c01d9010833016d040100002683b282d2aef30198f38fd19bf30188deb585b95e9af7c313a19d26df571103010a000029000a0198010e01960163020200044801620402000005a59cda92f78f0b8fc299c4b91f9297a3eb12dc8dd350e895499701b71108000002e5d1a8b592a903a2bdcff0a305d8d48ad7028cb9d301abdf05e51f014300092c01758f8489e6d8d706f9c0b3a4ffcf18d4c5cd9c970dbef7f3e905eebbc702c0c702df03082400040601060a0108080103060200190101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block78 : CB (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],93,1⟩ : Box) :=
  MK (.nil) 20 467 0x306059504000508010594040300060701dd010005080104dc0402040006270105018301bf020200054401be010008019701092a01f70100113e01bf0100082c010828010726018d01000834010b6901f10100086901080e010283040104000b3501e901000635011801c50101e30200067f01e2040200057701071401cd01000614010d2401bd0100072e0180030603000801da01112601a704010300071c0199040103000650010401000d52010513018f04010300083801018d0200055c01018c0200045b012294baf9a386eb01a2ce92b9b38f0ecae9b6ad028fe38b04f5f702c31f031e000701d3011860010840017b0401030008410175010005530174010004530126fbbcf2c38ebb16e2b8d194dd10b987fdad05dfdff109b93b0d03081c000801c5010801bb011c01c10169020200044d01680402000002f78cd8ccba8d26d2b8bebaed4bcac4a9a946ee80b557bcbf499703cb1f0d010a00007acbe291f49cfb0197e9c5ae87db02a596bda3e9088ec197fb71eabb1dc75d090849000a54014c86c48ddef501a6bba6dbdd03ce80a58d13f9cb3cfb019918000525016eecebba93ed830180ef91c39fcf02d9ded9e2e735beaebb01c6e101061d00040601060a01080801030602001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block79 : CB (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],113,1⟩ : Box) :=
  MK (.nil) 16 472 0x602d20115e50200051f0115e4040af702010700041501f2040403000a0190010a8502000527010a840405830201000306058204040e000415010e0186010401000601f90104a002000a0186010902dd01bb0100112001f90100040e01091201a1040103000837010702ab01890100080e01051701cf040103000c770102a7020005080102a60200041b010704018003060300052801f50100061301f401000b2801d30100061501d201000d4b01c50100061301c401000a130101bf0200062301be01000838010c029401071501ad0100061501ac040203000a210101a1020300052401a004020300040c01066e010401000501da011170019501000470016ad39d9787e5df02829ee5afd2b1018adfcbe4b301b3a6aa8d7feed301d4b501ab1308000052b7cfdd83cac302f8adc5dbc59d0ba6e8978e8506e1b1bba33afae71ac11f03084600081c011c740101810200047301018f8cc6fcba9ec704ec96fcfee7950796ca89828d05ee8a99c573a8e349975d1103010a24000628013e80b095ecb9c3019cf4c8add9b903e1f194fcad0984e0d2c733b8eb46e701dd13080000032500053a010614011001010420017f0401000003e9bbd3e8b1f15db39cdaa93486ffeb06b7c90fc527060000030620000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block80 : CB (⟨[⟨3,3,true⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 17 468 0x404010a260106019c011101aa01a301000801aa010601a601090192019f040103000501cd010d6a010195020300057501940402000004d5f482a887febf01cfefe7f1eabf53ad879bef25bae7b112cba7068f1d012400082901bce29f9ac090f50ab48eb582aefd0e85d0f1edd50885c5e7f36dc7853be9018b03210005018a01041e010c2801131e01890100071e01800100101a010408010181040104000416011002c0017301000507017204020005370104ffcabff9989a8b069eb2f8acc0b3078e84e897a778f0adf121e6d51f9f611f20000564010c01fe017102020004520170040200005283e0d3ebb2ed05f3c8b19da9e308ead0af889d158cefd2db1aa3df11af75132500054e0112fbb8a8b2c8ef01badcf9a1b6eb0eaec4b3e6d70eb5d2d9d908c791f106b5df039301230009700135c5d1bef9dee314a8dce0e9d1318ab6bee579e8ccdd15bccb1dc7391103010a000009faafefad888b0be98ed6d0ab01e99fccbb07d2ad0abb330d01083d00062f0106dff4daab8dccab10bcb096c4abcf15b4e7d6dfd10add87f0f504989f8b018da301ab0d08000003062900082a0103c58699f6c6f8d301c4a7c9f985993496c9cde717b39cb10986a11393390d09030a22001f01010065020100000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block81 : CB (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩],89,2⟩ : Box) :=
  MK (.cons zb12Block80 (.nil)) 22 696 0x404010a2d01063b011101a601c10100063901c001000439010704018003060300093501bb0100060c01051501ab0100062901076d01a90100062301a801000623010d03ad019d04010300050701930100064a01920100064a0102deece2cd8aac9d0589b5d0d0dd9d0ef388b4fde9048e82bacf02b5ecef0185b901ab1b09010a27001401c80101810203000502d4018001000703f901f8ad90b38e9be93addaeebe1b6b501a4dee39af8853ea8ffa9ef0598fccb41bd39132200077d0156a08fdadcb0ed028898ad9bf7c101f0f491f4fd01a5cf85db39d8f513b911090821001264017d010004640140eab5c58986b701dae9a282879736ccd5ab9734dea2f90998e575111c00046b010db4c896cbd4ff3be2e3afdae701b3dbfdc4f145a0b3ad09b1810ab5091d000603cf011c018b016f0401000015dada88cbf7fedf4eb3979ce3f58b1cb6a8e3f0bf13c0e0f0bd069981ef02d6e5028b01082a000a06010a01ce011c25015f01000507015e01000601d1011a01010b2201b501820300052101a77e02000601bd01019c7b008205000d6901a37d0200056901a07c0200040d01075501957902000602970106018b015bafb3feb3b792c506ebadc3ea90a10197edbcb79d3cb6d8a51aea910de727030821000609017f01000e45010601d7010a3b010183720300043a0101817200820500040b017b04010000790207000501a8010402020008018a0171010006018c010e0188017a6f008204000402010c01c1017301000507017204020300084101710100057c0170040203000e019d0107aa9acac097d3a915c8dac39ca8f302b580bae9b701e194818b09dfc102df0d0308000024000a32016d040103000a21016b02010300060101081401786e0082030606000e26017101000426016f020200040b016e04020300081001060a010411010609016b0401030004060103060200130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block82 : CB (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 20 529 0x404010a34010e51011702b001e304010300065a01065601053f01dd0100063f01dc0100063f01051c01c70100061c010801e3010d01ed01c301000603be01092301b50100062301b401000723018001000603ce010d6501a70100061d01a60402030008018f010b48019b01000648019a04020300043b01ac8c8ebad7bd02e4f09ed282c102cff184bfdf21b3aff318e9ff07830d03081f0008028c01040100114f01018f020300054e018e04020005028b0106b58e9698f682c511a1b9d9b597bd2898f995a89b0cd4d1afd1099cf0dd06e0af3913032400050193010702920116039101018b0401000022dfa4abb9f4ff028efdd097a0e902fcb1dba0d321cbb38961ec8b3cfb27240004200104cb92cab6b1eb04c99eb387d90485aea5a306dea9d702f687048f0901081e0006350107b4d2e0e780b9e5208ffb9e96a8a52ab98484ac9d1e97a9e8e317dedae91aa3df01ab1b09010a000029000c01d8015f9ad4c9ebfdc301cc89808ac5fd10baafdcd776d6f902c31319000961011c01c6017b020200040d017a04020000040607000632017101000601bf0102abe6f581b9d0e146a480949dab4f88afe6f132c59fbf15acf122d51c000559010e57010c14011469016501000469012491c59ce786e513ffd4ca809f0ac482cce301a6afa57c9f3309030800001e000e1001040201030602000408010826012201010407015b04010000030607000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block83 : CB (⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 20 385 0x30601d00188008208000f3701bb0100113701b501000b01a701ab0100063d01aa040203000f048201a501001466010f01850189010006290188040203001401010b02a801ad0100064101ac01001101ae01a7040103000f019c019d040103000838010b019201930100061b0192040203001152019f01000621019e010009018c019901000901e30191040103000f01b8010d01ba018704010300156501a90100062501a8010008650109018901a3040103001340010601b4010d4001090195018f0100065701135d019b01000615019a0100062201077201970100060d019601000548018f0100063b018e040200053301030602000b65018b040103000a34010c0101076f01910100060d01900100040d01018d0200061d018c040203000a2701040b010d45010e5b010531018504010000029c87c2b0e3870888c5b2e0f3128ed8bc8b06e792cb07dfdb02b5130308230006270101830200050c0101820200040b017d0100050b017c0100040b017b02000003067a04020900110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block84 : CB (⟨[⟨3,6,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],101,2⟩ : Box) :=
  MK (.nil) 23 419 0x41201092201a501000802ae010e3e010b0387019501000d04ad01fd0100060d01fc0100052a01f30100061d01f20100083f01040f01094701e10100060d01e00100054701b90100061501b8040203000b03e101b10100062501b0040203000f01bf01a701000801dc010b01b9010503bc0199020103000874011a01010513019d01000613019c01000a2601028f0203000501b7018e04020300091901f70100061901f6040203000601920109028901ed0100064301ec01000f4301db01000614010d7901b5010006670103060200091d01ad0100056701a501000601c601a4040203000d018201a1040103002601010e120102850200060188010b3801f9010004380101a38bcdcbc88edb0294cde8e9edb12db4c885c52ad291b745aebf0aef33110820000654010d5201e50100043e011eacb696b684bd5fd48be6c0f1019bc787f3fb2bf0b1ff09f9c505e51b010800002100073d01dd0100063d01dc04020300071401cd01000c1e01070a01ab0100040a01051501a504010300040d01061e01019d0200060d019c0100040d01019b0200000306019a04020b001f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block85 : CB (⟨[⟨3,6,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,2,false⟩,⟨43,1,true⟩],101,2⟩ : Box) :=
  MK (.nil) 28 376 0x704c3019f01000701cd01810100064301800100040d0102d30200061901d2040203000701a701bf04010300050701a3010006018001a2010004150109028c01e30100061501e201000a4c011301e0011c01010534018001000530018f01000608018e0100080190010f02b801f301000602b801f20100047101061a010d1c01c7040103001901e901b50100150294019901000412010d02be01dd01000801ec01051901d30100061901d20100081901092a01c50100061701c40100082a01071301c10100061301c004020300092501b10100062501b001001101fd01ad01000a01aa0101a702000601d801a6040203002801010647010816010b4101e30100062b010c01b20102cd020300051001cc0100067901091601a901000838010d12019b01000412010c2a01028302000f5301cf04010300060601062b010b3901c504010300071f01b90100041f0101b7020300051201b604020300040a0103060200091001a701000c1001030601a504010600250101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block86 : CB (⟨[⟨3,6,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨31,1,true⟩,⟨43,1,true⟩],101,2⟩ : Box) :=
  MK (.nil) 26 446 0x703fd01b9010007049301970100066c01960100063801051001e301000410010b01d601cf04010300050701af01000601a001ae0100052c01eb0100061f01ea0100041f010d02a8010503ba0101cf0200060d01ce01001301e3011e02ab01091301a70100061301a60100073201800000038705000608018601000834010f029501d70100061501d6010006150107028001c5010006028001c40100087c0109029201a501000602920108cb87bbc38aacef03f1c8e5959c977ef6bdf0db18c0c9dd0df4e70d8d1d000508010b2f01e50100060d01e40100050d01d90100060d01d80100040d0101cb0200061501ca0100061501072d01c70100062d01c60100062d01045d010b02ad01b504010000050607000901fc01b30100060801b20402030006028e0101a40082040028029801102b010b4901f70100064901f60100105601135201dd040103000c32010e01990102b70200060d01b60100040d0102a7020300052001a6040203000606010a2e010c4901028d0200090a01d50100093f01cb0100063f010c3d0101bf020300050a01be04020300071001bb04010300060101070a01ab0100040a0104080101a90401000003060800270101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block87 : CB (⟨[⟨3,6,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩],101,2⟩ : Box) :=
  MK (.cons zb12Block84 (.cons zb12Block85 (.cons zb12Block86 (.nil)))) 27 414 0x3067f7200820600084b01051701a30100074b019101000667019001000a01980101e601ae008206001c0101086e01072401dd040103000601ae0101a7008204000e0101091d01db0100067801da040203000701a601c501000b0c01a30100060c010556019504010300050701cd010006019201cc01000a03ac010801ad0108019b011c0101091301cf0100061301ce01000b1301bb0100061301ba01000613010501e6019b01000601e6019a010008029d010901ad018d04010300094d01f90100060d01f80100054d01c90100062d01c80100062d01071201bf040103000663010901a601b30100046d0101b10200061301b001000413010701c001a30100060d01a201000501c001a1010006019e01a0040203002601e0010c019e010b1201af01000c12010515019f01000c2701028502000508010284040204000f1201f901000412010d4b01e70100064b01051501bd0100061501bc010004150108240101b50200060d01b40100040d0101ab020300051601aa04020000050004020103060200040101070a01a70100060a010306019b04010600290101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block88 : CB (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩],101,2⟩ : Box) :=
  MK (.cons zb12Block83 (.cons zb12Block87 (.nil))) 38 604 0x306028101ab060004080101c401910400070a01cd01cd03000804ad010a970200051f010a9604058d0201000306058b04040e00061501056d01ef010006019101ee0402030009028101c601b1030005019e019a01000440012801010906a401b7018d03000703b101b701ca030006120109039501bd01b300820500040a010d6801d90100080185010503c701f90100061101f8040203000702e001ad0100060801ac01000701c8018801bf00820306028601be00820d00225f010a02a70105a704010400050701eb0100067f01ea01000d018601a301000a019e0101eb01bd008206002801ac0107b1020005170107b002000802ee0106a10200043b0104ef0200061101ee040203000601820104b3020005080104b2040300060701c701000601df01c601000801f6010501b6018b0100040e01097601db0401030007029b01d10100046c01065c013401011002ae010c02aa0102ba019904000d01fe01e901001232010801fe01061a011101bc018d0100067d010c01ca0102810203000501a1018001000658010901e001eb0100061d01ea01000a1d010b4301e30100061501e201000801d001052e01d30100060801d2040200060701a90100061f01a80100097e019f01000d01b4019d0100065f019c040203000c01011a01a70102ad0198008203060800042001052501e10100062f010e01830108410101d50200062101d404020300073601cb0100083601073401bf0100060d01be0100040d0101b9020300051201b804020300040a010306020008320101ad040104000a2a0101950200040601018f020104000c01010c0e01030602000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block89 : CB (⟨[⟨3,4,true⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 31 615 0x306028e01ac00820800042f010dcb02000533010dca0406ed02010700042901e50404030004140108da01ce008206001403c40106010006029c0106dc02000903d2019901000602ba0198040200060701f50100061901f401000b1901cb010004190102c102000601e301c0010006018b010501d70195040100000506030601c801b20d002802b2010e1c0109870404cb02010700045601c3040303000e03d10107b50403df02010700045201da040303000a03a00105c50203000501fd01c401000825011403de0104f902000602fb01f801000802fb010702fd018d01000633010802ae010d03c801dd0100062701dc01000a03f401051701c1040103000d1701a30100061701a201000f03a1019b010006018b019a01000678010703b401f901000603a101f801000903fe01f304010300067c0101bb0082030606002e03f6010a7e0105ff040104000711018301000608018204020300085d0102b302000601e601b201000801ff01050a01f5040103000702fa01e701000642012a02f601083f01045b010c37010c53010a150104f5020300051201f4040203000e120104b102000a1201071e01d30401030005240180030603000e1e01050801b104010300063e010a1f010b1901fd0100061901fc040203000801da010717019701000617019601000e610102850200050801028402000d2801f10100061301f004020300093d01eb0100061501ea0100082201052801d30100060d01d20100052801cf0100061b01ce040200051301030602000a2c0101c50200060d01c40100040d0101bd020300050a01bc0402030006360101b704010400280101080a0103060200070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block90 : CB (⟨[⟨3,4,false⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩],101,2⟩ : Box) :=
  MK (.cons zb12Block89 (.nil)) 32 441 0x30602b10288060005048d01a301ff0300053001eb01d90300040c010501b501910384008205001003d301074201fe01cf030004080101c301b00400060a01059f02ae008206000601f70102a101d604000424010b95029c040014018f0105028e01bd01aa008205000503bb01fc02a703000a1401074d01ec02860300044d01081101050c010c02f601040b0119d7040cf90206000701810106fb0200054f0106fa02000470010501a501e104010300076601b3028d0082030604c9028c00820d002601e2012d9502000521012d940416d1020100030616ca04040e000601c3010fbd040100000ceb08000508010cea0200063f01047801178ff49cee92cb852282e7a8fedf83118087eee99307f7e5b8c34cbbc326a50320000c390105bd020005080105bc0200063b0101b9af82b3fbdaf301d382e8d1af832e9df893eb12b9e1a502cdbf04a709010820000c2b0104db020005080104da04020400067a0103f90282040004480103f10281008206001e01010e56010c480102020187018e0600050801ee01dc0300040801028201b60400081201060e0102d701d504000a1001030604c101e600820800060601030602000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block91 : CB (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨97,1,false⟩],141,1⟩ : Box) :=
  MK (.nil) 21 544 0x802010804f5011001000601ff01108202000c53010c02c30109ed0404f702010700040e01f6040303000601be01052101c90402a5020106000602bc010301000c03960104990200050801049802000819010901cd01fd0100062101fc0100083601117201b90100060801b801000d4d01f30100061b01f201000a1b01091d01db0100061d01da01000801fa010d0188019f01000608019e01000825010a02db010b63018301000608018201000625010602b801112501db0100062501da01000e54010f6e01cd0100062f01cc01000e02df01051b01c10100062b010d3f01a50100063f01a401000802b0010701e801e704010300062f01082b01124201051b01af0100061b01ae0100041b01070401800306030005029c01a3010005080102a20200042301060201030602000f6b01ff0100066b01fe0100046b013afbccf8d0829f01ab90ecafbb9103d8a9fe9df521abbadb08e0e706c511091f000722011dabe5b39ff1db25e5d5fcb5cf1eebb6ef85029486f55ba7750901081c000404010c6b010d3101e10100063101e00100074801800100070a01cb0100040a01051701b904010300040101092e01a90100061701a8010006170103060200071701b50100061701b4040200040f01094f0101a5020000030601a40402000007f2fad1fb87cf28f6ad94affb71ddd5e3a53adee1bd0d94cf04cd1303082b00041c0102d5c1998e8aa701e0a3be8a912f8fdacf14e1971cab61061800110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block92 : CB (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨89,1,false⟩],163,1⟩ : Box) :=
  MK (.nil) 19 501 0x67a0109f10200052b0109f0040581020100030604f8040400001000060201082901072701e30100062701e2040203000a02b6010601000560010c01a001059d0200050801059c0200061701043301051501fb0100063d01fa0100043d010b019301fb0100060e01071201dd010008018501092101c70100052101a50100064e01a4040203000801010952018f0100065201057801a50100065401a401000c27010a1f01097201a3020200051801a20100085101041401063201055d018b04010300063901041e0102cd0200060d01cc0100040d0102a70200061701a6040203000c3901029b0200050801029a0200070184018003060300111c01f9040103000406010866010d3901df0100043901048bcba491c29a890df9a68efd87df25f6e985fd8f33c9fcd9f102edf7a71b9b59030823000c2b01051301c704010300091f01d90100061f01d80402000517011001ad0101c3020000030601c2040200001c83f4c298cfed01ff95b684f89106d0f6f2ffb901eec9a8f703ac93f104c8c102f9090800000994c6998a8adf0ebcf59fddaf0ce1a7989b7f94c90185b901810901085000065101158db7cdb0ade11be19b8cfacb0385909d8f01cac1f9018bed028b0d1c000621010881d8c3b3a5d716c9b99f8ff718bef7bded08e3849b028691130301081d000a0601030602001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block93 : CB (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨83,1,false⟩],187,1⟩ : Box) :=
  MK (.nil) 17 486 0x86c01060389011fc9040feb05000529010fe4040304000a01ef010a0191010e9302000527010e9204078b0500052701078902000627010e25010ba302000533010ba20405d702010700043e01d1010006019f010a01a901051301d501000a02a90106850200050801068402000801c701041c0105cd0200060d01052401058302000517010582040204000c01e00104cd020300056101cc010006018e010502a501ff0202000501a201fe040af7f3eafebfa501d19798e89e870593e3c4a78d02afd2fed9019b96c120a3270108030100030601bf04042d000a24010e1c01091801f501000e5401083c0104c10200083c01054401c50100061301c404020300062701000003810205000544018004020300040c010d28010501ab01060401008003060400081e01112201b70100060183010c01c0010f7b018f0100056101e2aabcbdc588ab03a1daccaafbe17fbad0929b7efe93e913a19d0fc55d1303010a21000a01800102bfc8bb9cbbea9b6ca9f9c18a9f029edaeae0890ad9c9dd01dedd5d061d00135f01ed0100041a01040201030602000e45010285020004450105b8b2b5d0e4c9b503b7c1889e99f701b5ac8bb4a101899c9b8733c8b919a50181030823000404010e2e010b1201e501000c120104080101cf0401000003060800110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block94 : CB (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box) :=
  MK (.nil) 20 878 0x804010828011001c0010b06d2018701000818010614010901a201fd04010300065b0105078e01e30100062f01e2040203000852010e068b010f4401dd0100061701dc0100061701092d01cb0100062d01ca01000703b3018001000604010621011101f101b901000601f101b80100060386010462010f7601a9010004760105ae86e3dcefa78f01f7b7f99cf58f01a5c4b7f2850edaf88505c08503ed1e00050189010501a301d7cbdfc99285d33090d0e899d51c87dcc38b0ec6b7d51186bd09df3909081e000624011862010d16019b04010300040e010a3601054b01a50401000003a79bccca99cda901a1df9fed8f833388ac848302b2d3a31fbd4f06000023000e03d80113019501990100063c01980100043c01019ad9e7c0beb08b06e9a8dcb0eb509986937a8fc11f9f1d0600001b000601b201040602000d59018f01000659018e010004590106c49bc78d98f51a8db9b79aa93ebc89b2fd2dccfebd38d1eb1ac5111c00061c0123fdb29992c319e3ecd08303ade5bb03e3a10abf391316001404ba01018502000508010184040204000a01db010a0294017904010000148dc0a1e4de99c50cc8d5d4d1dbc506efc9e589854ca5be9f75d1ad7c9f0d24000801da01108cf9cdfbefeca709bcc6efcce9f90ab59cf180c90abec4bb08e3c302a1091f000e03bc010401000b70016d01000507016c040203000601920127dd80e7aebfad25d6e58ea3c909d9bf91cd09bfc8d1029ba50285131c000a02f7010d94db8ceca2c8d923b4e9efa5efe14ffab9ecaed115d5be999b20ebea9f04b4cb0ebd5d03010a27000406011073016b0100057d016a0100047d0147daf0a6d9e4d502b0f4d0bafef901fc9eaee9df5192c3c91bbcf70d8d5d03082000040601030100072c01082a0102d5f2e3a2fed4b507a9a8c48df9a90ba094d69aef398d84f125cff533061e00080801041a011401cb0161020000030660040200003199a680bbf901a787d0fd85099b8ed309b1810481030600000182f5c1e395c7c701edcec080e2bf06e0b4d0b8c302e4a1e7b5448cc927a701ab0d0800002ab981aec1a6a110a6a790e6e707c5bc97990189bbb301dbc51103640004510123a9bc908cd19f76e2fbf9e9bd02bc99afbeef029abcfdb503a492bb02ccd304cd1b22000d2c0135eaf9909f9fcd038df7df8fe8e30194e58de0e34789a6b919e1ef3f9b27010820001f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block95 : CB (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨79,1,false⟩],211,1⟩ : Box) :=
  MK (.nil) 24 571 0x2000507010602930155ee042a04000601cf012af702000601cf010e01a4010ddb02000508010dda04020400067f010a02a6010c01000604c9010c8a04020400090c01ef040103000842010ba50200081b010901000604bb0109ec0402040006270108a70401000006000b43018f01000643018e01000a03b501051201f10401fb040006019d01f8040303000421010404010c2d010a680107010006530107f40403fd02010700044201fa01000c6a010c02c50106f7020005080106f6040204000a4901041e0104ef020005080104ee040300060701f50100061701f4040203000d3301d5010005410103d40401ef020100030601ea04040e000624010601df010602be010f01bf01ff01000801bf01000002c504000601c701c40402000005dbc2d3918bbfc50aedf5e4b8afc909a4a9e1d305b5b6ad02f28701dd06000030d2ca80c3c9df01f782b4c6cfb902f592b0a1910a8e9d9303c3950393110108450009018501e7cad58fb2988762afc6aea7c501f6a7ac93fd0282eded019a99391101081e00054f01e2a6fdd083fd9306f99e898cd0a10df2e79ec0f56eabfbbd2afbad07c9111e00186201051b019504010300051b018003060300094a01b70100064a01b60100084a01064401189ccbd69ba5990dc090c3cee909ccffdfa310aff4d52af301ab0d011c00075c01105601028b0200050801028a040300051301040f0108330101ed020000030601ec040200000ff88b9ff88e93289aa8e6e3b33dab86fde50ba0ae990df4e70ae12703082b000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block96 : CB (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨73,1,false⟩],83,1⟩ : Box) :=
  MK (.nil) 17 746 0xc040108019101051b01e90100061b01e804020300105a0102d70200061501d601000c150102a7020300051601a604020300062a010c05c001029d02000414010f7f01ff0100081e010653010f3901e30100083901072901cd010004290101c90200065701c801000657011501f101b901000a01f101071601c701000802bf010d01c901c301000601c901052b01b50100062b01b40402000523010a04010a0184010901a801a701000601a801a6040200000db1c9b68399b3448eeddde6ab13fcffad970a8de5d10b9085068f130108230006470106a2fdd694f39ac70de2faf7a290ab0f82e9e5db03fde6e108eb09061c000425010a8591e8c6abb709f5dfc2d68701a99f87bb0c83cb0393131800050c0120039801051d0199040103000547018001000c5c01018b020005029401018a040200000698f4a1e5d29ff325e8d0a48ef2fb03b8e5eff0bd62c3bedd2be9cd4c9301991d03010a2a00060801141b0179040103000e01f0010a01e801770401000059b5cf8fdcce8f01eadae48ccdb3038da495d2d70696d3dfc703b2f0c1078df31cab130800001cf2f8f6f5a4830284a4f88eb902e0daccfd2be9cd35851b0600000380bd99d591c104adcdb0b1a505d4e9c6c1079991eb13a19d0de72b62000a02b20137af978cc0bfed169298b7b9c95accc7e69131a6bac512b8cd1ac101811f03010a21000408010a4f011463016b01000569016a010004690150f3a19fa3a9831a88e2b5cb891df9a1f5af3ec5c8c161c3b939b9391b08000020000c1001060201040a010c0801041e011801bc015d02000003065c0402000005e396c4fab5c720aabfa098ad16c4ea82c70ca4bcf913f9cb0fc51109080000048bcac1e185a304fdeac6c8c907d7d2caf309ac90c362b51f4400041e01e6bfbad4fc8707f9ae94caf323bfdab9ff11a9ab930592cf029706000001b3fcf99a82974485bae9f174b6c8d96c93990ab5130334000c260178b4c3b0e3b905a589b6feb10cae8588e768b8e30187b104cd2701081c00190101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block97 : CB (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨73,1,false⟩],83,1⟩ : Box) :=
  MK (.nil) 18 457 0x616010801e6010e0187016cff0436c10500051a0136bf020006300109018101f50403fd040006018101fa040303000857014ca90426990500056b012694040304000a01e2010d01000602d9010db80402040006019901019ed1f38184a0df02c3bddbe6f6cb1ef084f0bd0cf1c7cb07b7ab01dd09030820000e1401088504010400104d0107850403c902010700044301c2040300000500080401041901081f0104f9020005080104f802000a56011001bd010702b001e504010300063c01091b01a10100061b01a00100041b010f250183010006250182010007250180030603000e01ec01055501c7020200050c01c601000642010501cb0189040100003ba8bfc888d8f3018cb7d6c08ef97fecefa9d32ebdf0ff2190c907c90d010824000b2501ef0100062501ee040200051d01060187010413010d019501b9010006019501b80402000015bcacfce0f58b01bfdfb5adbae30b88f7bec507f7cedf03a6cd0aeb1f220006450112ad9ae681d7a762e1de8cd7a935bdc3a3891bd691cb18cadd39b901ab1f09010a210004200107bf809c9be79f0dfbfb87ea93068ed5f0f9078698ef7c9f330d010800001e00042501030602001b010100028d0200000306028c040200000e00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block98 : CB (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨71,1,false⟩],87,1⟩ : Box) :=
  MK (.nil) 19 645 0x3060200050801a101000749018b01000608018a04020300073a0180010004110102c10200061701c0040203000c6801029b0200050801029a02000602d301051e01f901000a7f01040100127f01d90100043d0111b5feafe096d7cb4ddcbfb8f3c1cd349aa3a0889923fff0fff70eabf59f03828b02a12724000501af010f4201c701000824010b1001d30100061001091e01c1040103001403ac01070e01bf01000803ab0105019c01b10401000016caf8ccb385db019eb8c6e0abf70288c8e496f502e3e0f3af6299e335c35d110326000801c6010dece3faeae8c753dbffe0e3a91a9dd4bded01fe828f01e1e30393131c00080394013fa9e8a5beb1019c8bfca28b6adfe6bd01f4b29501898105e51d01081c001e01d001092101a30100062101a204020300054f0180010006510105010009590101930203000565019204020300042e010eafa4c8fee2cea540afa09eb7ceb101d6aaa28badef01e38bcaa2a367f5c48b1feecf2af303930d010a2a000406010e01f401060187011444017f01000601830101e8bdfbe4a6a6ab0491cb8ee5ab62e297a303828b01dd110619000c66011801a8017d0100043f014396c0b3c28a8f01ef969096ede901bca3c589ad03c8dc9706f5dd05971109082000066501041001101f016f04010300040601061201124a01690100044a014ef8abec9692e701e4a3d8cbb0fd6ed5a2fcc10993c8a904b3af01dd1b01081f00040801081a010306020016780103065f0401000003ba8094ef80dd03e3c7a586c9068eb8db078a8301ab13031f00041c0134bfe38bdba701849bcfd8a102eef4e3e556b1c72587750d180008250129c999a4ee85c36498f7b1f18101cfb2abbccb57b6e78717e5e501ab2b01081f001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block99 : CB (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩],71,2⟩ : Box) :=
  MK (.cons zb12Block81 (.cons zb12Block82 (.cons zb12Block88 (.cons zb12Block90 (.cons zb12Block91 (.cons zb12Block92 (.cons zb12Block93 (.cons zb12Block94 (.cons zb12Block95 (.cons zb12Block96 (.cons zb12Block97 (.cons zb12Block98 (.nil))))))))))))) 27 622 0x608010a59010cf10406bb05000604f401b8040303000821010604a9010e01000602fe010ed2040204001073010adb0405b305000603dd01ad01000c049801074d010504a501116301d30100043f012ef5fde7d59698d179f7c49a9ca0d97abb82df998754b798affb28d6f5f715ffbf17ed3303010a000029000614010b1201f101000612010b028601c5040103000a03c2010503ff01a504010300091301d10100061301d001000b2001ab0202000501ce010501840102fd0200067701fc01000803b101056901e1040103000502f901c09bf1eda9c51b9986c98be3209fc08fcf3aaca38118cadd089d2b01081d0005038d01bdb0c39094fb1a8fe5d9f302f987913cfb01ab1d06000017002003b30102ab0200050e0102aa0200060d01570100051b015601000a01a8015304010300071301d30100061301d20100061301057901bb0100067901ba01000479010c77011c0100060280011cee0405c5eae4e8c9e8cd35fbb2aab183bb33b5de81d1ab0586efd8950891f0e7018bed04cd1103010a2a000501f8010eb7040404000801b6010c3b010ba70405d70500053b0105d304030400040f0101a30203000501d301a201000874010402010824010401010801b10111830408c3050005250108c1040304000625010a21010d830200052d010d820406c702010700042301c10404030006120103060200067001079f040104000522018006e30300061101e20402030006150106cb020005080106ca0403000513010c4a0104ef02030004330104ee043ddaa0b8f7d18f029ce0eeeed99315de838f9f12d0d0bd15bccb07c9130108030100030602b704042b00060c010306018d040106001f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block100 : CB (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],93,1⟩ : Box) :=
  MK (.nil) 20 663 0x4060200050801fd04010300050701c90202000504c001c801000c740107038001b301000e01eb0102f1020300050c01f004020300040c01051401b901000501fe01053d01040100073d010289040104000858010c01ca010b01dc01ef0100062701ee04020300072f01800100094701ff01000639010501b501e701000601b501e601000a01b5010c01e9010f5401e30100063e01073001cf01000430016bed88cf95de9115e7c5f1d6d90aaad3dca90ec7f39309ffb101c91101081e000d1601cb04010300132001bb04010300050a018001000437010865010b3101a501000431010401000d5701018f0203000516018e040200055c01043a010a5d01018b0200045c0128c1c2da89e48b0988e492bcbb1195e3ea8b01b7d3f315895d031a0005029b0109039d011a039b017b020200040f017a040203000c01990173040100000180f2e89dfd81ad13e9e1b9c1dac73fabe6889e8f3c98fa91f50191c4f1bd4f98d377b301990d010a00005a8484848da7c50286c3baf5929903b9f9b0c8db018c8ef9e16d91cf17ab5d010800005300062a012dd48ada899a8736ca95fda8ad3c9ed9a1ab24d4f5c504f5f701dd1f03081e00061c010401001301ef010801d501670401000002f8a48492fff1059da581f4cd0aa3e7cfd702cc81af07d0c917bf02a31f0800006e8cacd9a6c1e70294a984a1b0fd01b8c0abf1cf01a695dabf29deb5048109010847000a018a011db7eaf3a48109ec898ee508d1c7ed02c5c3068f1d03160006440169aeee90dbc5d309f1e0f4dd8cab1d95dbf0c9914feff0856bb0ef5e9301dd030800001cfcb6b9909ef173bdc0f5bebf39ff90e69b0ac2b6a9098bcd570d010800004200071e01c3faa7d7e2f901b0c58ea3ab01fcbaeb02c5c309f9131600070801030602001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block101 : CB (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],107,1⟩ : Box) :=
  MK (.nil) 17 558 0x30602000a01e601099302000634010c02b001069104038d020107000408018804030300040e010726010803d101ad01000412010d5c01eb010006270104250105018e019501000639010702d801093501d90100071001800100072501d3010008310102a90200063901a801000a019a01090c01b7040103000401010519019f040103000a3a010503c1018101000508010280040300060701db0100063101da01000831010801b0010801a6011101ae01b30100062101b20100062101081f010b018d01af010006018d01ae010008018d010e019101057101a10401000046b9e882cfe09f60fbcebdb5ab43e9acb3ad0ad08ebd19cab113931121000802910126d1a0a2bca09101c8d791b2c08f02eb8e91cac11af0a4cf0390ab04cd1d091f000501eb010a6f01132b01950100062b01940402000523011661010701de018b020200042501018a040200002d8fbfc488ac8b15e5ae8ee7b707a6a1aa877583e507831d0600002100081b01101f0179040103000408010406011001ba010445017704010000049a8bdf81ab9308a0a1f0d3ed07f9a4f7b504cd99b901acab028506000002aaeaffaba88f1482dcb0fab71fb48ddbe304aec79d02c3c101dd0d0108410008650102cfa5c3d6a2cf0abec1bbf9cb0ba7fcbc8773a4dd749d3303010800001a95a3f983b301a2e7b7c722dfe1039327092f000731010180dfd888efc3e506ef9be7fadf9905adcd8094b901eed0dcf901c8d68902e69902df1d03010a000003062b00130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block102 : CB (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],113,1⟩ : Box) :=
  MK (.nil) 16 665 0x30600800306030608000f039101f7040103000801b1010902fd01dd040100001784bcafc3e1f4a56da1fc9fb9cded7db6b696aee540caf28fdb0fe38587039eb126000503b60102fbbef78bc199b304aeaac89cda8506eff1eaa59705f3d299b501e5829f0187b101dd1103010a000029001704bb01c70100067e01c60100067e0117f0e4bcba8fcd9102aff284c1d4d1e3018bc3f5cff1e701beb583e48354a4ccd15db7f9130308000029000a55010a97f28fcccad4ab0dada5948af4f906d7e19a9f9501e7acd0df3eb3cb0187b120000602bc0108028d010f2501c10100062501c00402030006060115018701b1010006018701b00402000043dbd2d08eadb50297c7ed85f4ff02f9bb93d0b738a1f4c3459eb916db030124000701a50110dc91ebd29bef20a9a3fce583128df3fb8904f4bddd05d9a901b11b01081e001a0101051f01a104010300041701110291019701000601a60196040200000191d39ccee694a31384c2979bd50180e1a2c12487af17c101b11f2000046e0158e5ced5daaee90181f5c686b79d3fb8e0cfe910e2afe704b3f5078309031e000d028c0126bdf4bbcd93a550ec84baa3a750df81c2a56dfee0cf01f894cb01ecc502850d09030a2300057b01c6c1f5c5d8df019ffc98e7811c81b7d32187e72bab1b09010819000f6b01830100066b01820100046b0169cb85d08dbddd78e385a2cef101eab7f59ca11ef4e38d0bd2c70daf091d000421011bd88ef2e7f0a95587a4aab68f01cf8f88bb9b168c8ce710c08f1cab270308000021000608010406010658010c5601018102030004430101800402000004ebe3abf3f3af06c0b4ce94c106ec8e9fa10fd4c501dd1d0004240103acea94de9b910aca83b6c5d31fbecbd7f91dbed48923b3bd20e73b11080000030622000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block103 : CB (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩],59,2⟩ : Box) :=
  MK (.cons zb12Block99 (.cons zb12Block100 (.cons zb12Block101 (.cons zb12Block102 (.nil))))) 20 530 0xf03a801bbcd0403ddf10207000503bf01dde6040304000601940106019c011edf040fb505000525010faf040304001002e9010ec90203000502be01c80407a9040005290107a404040400080281010c03b0010adf02000519010ade0405b305000501f90105af04040400050701c3010005080106c2040204000835010a170104b1020300052c01b001000a3f010d019c01c501000614010c250104870200042501071701ab01000602aa01aa0402030008018e010763019f0100082d0102e30200063501e2010004350104060200090c01f901000632010519010701f7010a220102ab0200052c0102aa040204000a0f0171040103000c53010801b30167a902000501850167a80433db05000501850133d40404040005120180030603000610010e8b020004100106018401056b01c501001201c901057a019b0402f387b8b9e3cb19d0e9d6f3cf1bc4c0bb57c4bb52fd018113010803011f00043f01cd04030300083f016b01000a01830114ff020005190114fe040ad102010003060abf04040e00050701970100050801099602000a4501091e01d50100060c0104080107ef040104000e250105910401040008130103f50200060801f404020300050a01060100091801b104010300100101043401038b0403ab96878088a108c9cd87b8bd08fa83c5b307dd97ef0cd4d11589510308030100030601c504032a00040d015d02000003065c040209000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block104 : CB (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],145,1⟩ : Box) :=
  MK (.nil) 17 590 0x4170110019f0118a1020005210118a0040c9105000521010c90040404000c01900110ef0200052d0110ee0408bf02010700041001b701000757010703be0108a5040104000513018000000b9305000508010b92020008110107b9020005080107b80200107a010501000603980105a80402db02010700041801d4040403000618010a02eb01051701bb01000653010802d50102af0200061301ae040203000852010289020005080102880200061501075301fd0100065301fc01000601d9010d01e701e7010009160180030603000901d101d1040103000406010604010801a5010d018601bf010006018601be01000501e40191a79eb0abf9f703b6a7d9ef958b28c6adae9f07bee2ab1dcaad01810903081f0006640137d68999d3bb970380eae79598d301b4f09ef8c903808dc7b75c82a7019f090120000601be01d286f8bcb4f504b1af97e8d307f9ffc6bb03b1eebd04fcb501f70901081d000e0101046b01065e01ac040203000604010301001301f001053c01b90401000056e38f878bb1ab0ff8e7c5d6e30cc591aaa740d1b132891306000020000417010301000501b3010b5a01a90100065a01a80100055a01addf9de1acf0f303fec6cea9e99701f09190c1a934ece7af05e0db01f713031f000522011cc4f7a9c6bed34681bca8ebc349b480aae9718185f5248ae101dd0301081e000a5501019d0200000306019c04020000019c96fcdb8db303bf8fe493836b8ed7b3199ef7248b3909010827000424015cebaee1d1f2e37d8adcc8fbcb02c6cc93c7049ecbb104d1cd06e306000004062000130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb12Block105 : CB (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],43,3⟩ : Box) :=
  MK (.cons zb12Block62 (.cons zb12Block76 (.cons zb12Block77 (.cons zb12Block78 (.cons zb12Block79 (.cons zb12Block103 (.cons zb12Block104 (.nil)))))))) 23 550 0x618010a28010301000d03810109cf0404e90500062201e70100082201081e01070496019904049d0400055401048c040304000a740105bb020300051001ba01000602950109048c01d501000d04980193040103000d03ec01ff01000601e801fe04028104000604b501ff04040300062001041c010a01010903f0019b01000a6501114901d70100064901077601cf0100064901ce010004490102c18ae983e1fb01c4caa28ec101afc39e8914e1cd16db03a71d01081c000a0101092f01a301000802b301041b0102c90200062d01c804020300071001bf01000a02c5010513019701000a4d010201000602e401029404020400054601f70100064601f60402000602cd01d1eccbe7bb8117ab86dbad06d0bac1018e8d03831b1500097101051b01f101000c018d01071101db0100061101da0100081101019102000527010190020018029e01061b01368902000525013688041b8505000525011b84040404001001b2010da702000552010da60406d5050005250106d302000a01b201710100042a010a3f0118d9040caf050005018d010cac0403040006100106250108ef020007250180000007c1020600051e01c004020300081e01071a01f30100060c0104080107d3020006270106190105ab020004190104bd020005270104bc0200064701051b01ed04010300041301060101071b0195010005210103940401d3020100030601ca04040e00040101040b015d040100005902000003065804020e00150101000100 (by decide +kernel)

theorem target_zb12_closed : CB (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],43,3⟩ : Box) := zb12Block105


end OddWeirdSubproblems
open OddWeirdSubproblems
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  change rawFangClosedBelow [(3, 3, false), (13, 1, false), (17, 2, true), (19, 1, false), (29, 1, false), (31, 1, false)] 43 3 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp target_zb12_closed
