import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
lemma z3Block0 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨83,1,false⟩],89,3⟩ : Box) :=
  MK (.nil) 22 400 0x6019501029f02000a330101c10200061301c001000a130101a50200063501a4040203000a019c017104010300080195017d01000507017c040203000645017101000507017004020300053e0199c6eae191f68f05ffbcfff0a48504d7c8d1d59d01f39b9bd102f789cb01d2d729010823001002d6010b02e801dec3d1929f9f8d02998be799a98f02dcf799d79357ba8d8909d6b50ca90d1e000677011242011001ed012804cd010a019f0151a8c6c7b2fce701819ce095b5a538b183b3f714a3d1ef0790f911c11b0b081f000608010c42010866012003c601145a01077c01e7018d03000701f601de018b03000406017e7102000c01860114029e011402ce011202ac01237a01be0184030004080101c4018600820600076601b90183008205000a0186011668017b6f00820400083001756d02000c40011c01c2010a360101ab018100820600043a0101a6018000820600082401103001736d0082030606000822011c26010616010c2001080601081e01142601040201030602000406010608011e180103060200250101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block1 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨79,1,false⟩],89,3⟩ : Box) :=
  MK (.nil) 27 558 0x601be01051501db01000c460102810203000502ec01800100094601db0100061301da01000a130101b70200062201b6040203000a01c30179010007029d0180010005110195010006110194010008110101870203000501a40186010008018c01790100050b01780100040b0173010005720172010004720101d1a5f7fda6e6e30393d3e9d0af9d02c4ae98d1890390c6b3e30193e0ef0198b963030824000e0699012ea2b39db4d58569e9fbe2e1f12df4eca5fb10df8fe50417001e03f8016b01000507016a040203000c01ac010902c301b4cb8aa0dcd59507cde7968cb5c505bccbf8f0b30191b39bf10bb5cb02f129030821000608010c39010a018d011602ba016904010300040c011601ba01028c019304000601c2010281019104000501b0018b7702000406017b010005029f011b01f201987a02000620010a6e010e12016c6902000c0486010a60011001a1010a019b010822010a0290011d01d001d7018a0300051801de018b0300061d0107038c01d001880300051f018072020004060168670200064b01085301018b02000408010502e50185008203000c0101183901095f01857302000a0190017e70020004540106028c01122a011c029a011201b201071401bf0186030004080101c402000601cc010501c001b9018503000a28011040017c7100820400082401756e00820400080c012228010c18011e24010e50010a0601062c010c3001040201061a010a1601018a01870082030608000c0a01030602002f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block2 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],97,2⟩ : Box) :=
  MK (.nil) 22 451 0x306020009029501e10401f102010600043b01f004030300040f01044a0104240102c30200061101c2010008110102890203000502d201880100061301052e01d50100061101d404020300073c01870100061d01860100071d018001000c01b50101a90200061f01a80100087f010511019701000801c00101850203000502b6018401000460012debe7ca99d88fb30397b6eb90dbfca702d0d992fef2cf6b8db8db8116b5cbe5409901f90b09010a28000406010e01e8017d04010300187f01750100050701740100080f016d01000507016c0402030014038c011001010701d6011202cf0173040103000637016901000501f80168040203002001010a01e701071401a0019c030004080102af019e0082060006260102c3019b0400050701957b0200040701018e7803000422011401d701070e01ad0180008205000801d30101a17c008205000a0199010801a8010601b201125c017701000e6801084701766d0082750201000073026cb2eeaca5f2ab04befbfa9ea70387a9c5fd4ff1cf74a3079f390908030229000412010c68010e40010a24016f040103000e35016d040103000801010822010a0601061201040601040a01080801030602000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block3 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 22 485 0x602b70106dd0403af02010700040801ae0403030008340102dd0200061301dc01000a1301028902000508010288040204000b1e01990100061001090e01af0100060e010703e901970401030005018a01f09d9687eb80dd04e5ffef9ce5ed40cec7ea8702c8d7a301bbf9511b000501b2011003b0011bf587c7afb29f44b59fb5cbaf10a3b69fcd03d3aab706c38701d103011d000902d5010a5b011003a301136401830100063b01820100080f017901000507017801000a11016d01000507016c01000844010a029b010187020006290186010006290106028001106c010501c501810202000501f3018001000c02cf01730401000003b9e5d89bcdc4c905888b86f385fd03c0fc94fdb301dbb3b9bf1d839f0d9b1b0108000029000e01ae012801d7016701000501dd0166040200000b95f4c4ffbde71e99ccd6a59b2487d3c6a702f8e8ab04839d290d0b08000052e899a0d0858507afda99e1f4bf6ce7b8ada91bd8c1d52782df1b8f7b41000a5e0101abebca89e09b95289194be82ab11e4c2d99904eb8ebd0189b501d1131d00083701040201030602000a370101d7ec88dcacfdf30b8a9a9dc3a1ff05d5dbffeda95182fde103d8db04956303082100103f010633011a0101061901610100050701600402030008060103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block4 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩],79,4⟩ : Box) :=
  MK (.cons z3Block0 (.cons z3Block1 (.cons z3Block2 (.cons z3Block3 (.nil))))) 26 130 0x801013701df01a57e0200061801103201706b008204000804012026010816012022012c01ed012201a7011e0195010712018474020004070101877500820500061301018173008205000812010c1a01225801144201144601184c010614010406010608011a32011e4601040201030602000e1e011c1401030602003d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block5 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩],97,3⟩ : Box) :=
  MK (.nil) 25 359 0x80197010520018a01940300040801029801960400067d010e02b501028801930400050d01957c0200040601706b0200051f01ef020200054a01ee01000601900108540101a3018f04000502cb01a1018e008205001601011702c3019a7a02000b02c30191770082030606001e01930173020103000c62016f01000507016e040200053c010a01b1016d69008204000635016d024aaf90e8a1fbe101c0c8a3cdd2990193ffcddad303dbb5a501fda502eb0d0b08030224000811016b020103000401010c2e010a01fe010c4c01127601081201726b008204000610010c26016c690200042c010c02aa0110018a01093201ed01000602920101f5019200820600071e01e4018e0300082a010c2e01070d018d78008204000447010501d30185740082030606000a20010836011644013832011c28010606010e5001080601081e01144001040201061a01060801081a0101a00190008203060800100e0103060200390101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block6 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],97,2⟩ : Box) :=
  MK (.nil) 22 362 0x63e01049b044c8e8fb0beeaabed0688f4f4ff9cc1a70fc4e99ba09c9f08acbf8293af0284b2f5e959929f390b03010a03012f00040c018d040303000902dc01db010008210102990203000502cb019801000a5801051101df040103000726018b01000615018a0100071501800100051101af0100061101ae01000911019d01000611019c0100081101018902000613018801000a4201018102030005029b018004020300084d011e01820179010005070178040203000a18016f040200090b0165020103001002af017b0100051b017a04020300122e01770100050701760100080f016b01000507016a040203000444013801010c37010a4b0102a2019f0082060004470102dd019d0400050801a30181030004070101867503000622010e67010a5d0101b401820400042a010a4d010857010a2701083f01796f008204000c27017502010300040c010e0a010822010a0601061201040601040a0108080103060200150101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block7 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 21 438 0xa049b0107b70403df02010700040801db04030300040e010449010b03a101e1010008490102eb0200061301ea01000a4901029102000508010290040204000725019d01000625019c01000725018003060300093501cb0100041f010501cb01b3010006019401b201000601940107160199040103000e03ac010570018f0100047d0112c397fbb1edf112a6e99597a1238fb2a5c707abb6b3029db301ab1b01081e000a01df012feca3b1e78db923ceffc0e3a90893a9b2cd04b5b8d3130118001d02e701074e0185010006370184040203000a1c0179040103000c0196016d040103000632010a01d9010189020006170188040203000c74010183020005080101820402040006550175020200042f01740402000006b19f80cfc2a89519a3a2aa86819f0187fafcabfdad01a9feefe2fb3a98e19d51c705e50d082b001010010866010a080108240124018d01670401000002a7b783a4c9f1e12787b99da98b21e6e787ef31cbf1ad10a29114f103010824000404010639010c5d0154fcfdb7e0ce8f65d1e8dea7f501b6a6e2a91e948b0cbf17000404010610010a2801030602000422011c01010a060103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block8 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 22 446 0xc01ff01049d02000a01e70102eb020005590102ea04039b84c49294bdcf38bdbbe2ed97ef0589c4e5ae8a9f01d3c5c5be8126fec0ad33e3cb19f92909010a030300003000091001b501000410010b01a401d50100096c01b30100062f01b20100122f010e2701077b019f0100063d019e01000c01a3011801010738019704010300074f01890100063e018801000e02d9017901000802d9010a02a1010517019b01000460010643010501dd0195010006110194010008029b01018302000518010182040204000406010a1b017701000507017601000601f3011201ce010801e101710401000011a5a48bfcc4a930c3e6e4929372e295dd8b16f6b09503fc930495390d08000074ff9fd0a1b7e70191cbb4acb6b901e0c2f8e9c362b9e8c354e18127d11b034400053f0105019201c8bd8ae383a107969bffe0c16ec4d1d129a5b50ed9391600051d01398fd2b5c6adb970f0a5daa6cb53edcacbbd5489ef2c8b530b01081b00085101019caaacde81958d04deaff3aad9ed03cbabd9ae8301b5b1cdf737bab94ba10d0b082200062701040201030602000c01010613016b01000507016a04020300080f01040701610401000003060700050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block9 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩],83,3⟩ : Box) :=
  MK (.cons z3Block5 (.cons z3Block6 (.cons z3Block7 (.cons z3Block8 (.nil))))) 29 369 0x30602000a6f010903b301e401a80300050801af018603000535019a7d02000422011602eb01054e01d20189008205000802f401776f020004080101c001850400040601696802000802d4011002de01061e0110019e01041c01040102001003880109028501877400820185020194a0e88ffb99b901eaa486c2a7e96cb498ddb752dadaed1fbfa911af06030227000a029e01018102029ab69bdbc1bfb513a2b6cca1baeb28f9b6e09da90a889b96d30ed79aff1d839f08b7010803022a000810017b0100040501790202000b71010e0181016ce7f2ebe6998bc104f6c7d0f8aeccdd058399afe4f69102a6f880c19d20e282bb058bef1ae501db13010a2b000a48017f0202000409017e040203000609017b0100080901750401030006190173040103000801011653010a0f01018d760300042c01086201065c010824010820016a680082040004140168670082030606000e2e012c65010402012e37010407015f04010000030607002d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block10 : CB (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 24 464 0x30602000c01c4016d6a0200051001c701b30300061001726c0200057c01d801b60300047c010a01c6011202940105ac01b10400050801b80189030005019401aa018400820500061b010401000801f801e30100061b01e20100061b010508019b01000701b9018101000608018001000803dc01028501ab0400043a01028101aa04000a66012003de01056601e0018f0300040c01064e017d710200040601746d0200051a01da01000412010802010501800196018a008203060194018900820d000801011a02f8010b24019d01000c24011201a8010502810193040103001001a2010e019c0101910200045d01018d0249cd87bbad90fb01cdd0d5c291d30ed882c98705b5ed8704ad8b01f7390b0803018b020327000501b60102be93e4fccbefff04bab694a2ed9d03e6a6edb9932ec6eae70ee68108d30603200007019d01057b0183020103000a1b017d020103001201a401161201065a010456010a2c0102979ac9cda882ff02c5b3ad94d4c101d8de8ff4d101f2c8d4f776b0b54fd9390b0822000c420101890200060d01880100040d01018502000508010184040300050c010632017f0100050b017e0100040b017d0202000419017c04020300100101060a010806010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block11 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 23 457 0x30611b5040005270111b40408dd020100030608da04040e0004150104040104460106230105a5020005080105a4040204000b029101cf01000e01f40102c5040104000702a901ad0100061d01ac0100071d0180010004530109018901f9010006018901f801000601a801061a01113601e701000d0e01c7040103000b7c01a9040103000c03be010b01ca019d01000a01d7012003ba010d0183010a01010b400191010006400190010006400107680183040103000c01e8017501000a59010c64010501f2019b01000613019a0100061301051101950100061101940100051101047d01970202000512019601000452010c2701018d02000c029f017d040103000e01db011c01df016f0202000447016e040200001599eb9cb7cbdf1ae3bad2dcff22d78af9eb15b9f8a10ed8c705d90600000184f1e5aa8eeead01b198cc98df8f35c9929ecd12ceb2e502eaf502df13010843000e7601058ebacff4d99b06aaead2ded503ad8993c30c84d106a3130301081b00084d01019ed8d4fbced2890b859bc9eae78118f19e94b0f1088db8d1b909b4848f04ece505e509082500040401040e010c2201080201082f01081a01140101060d01670401030008060103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block12 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],89,2⟩ : Box) :=
  MK (.cons z3Block10 (.cons z3Block11 (.nil))) 24 545 0x2000a01830106a30200063f0109048b01cf0401e902010600041101e704030300072501cd0100062501cc046702010003066604040b000804820102a504010400071101f50100061101f4010008110101c90200063d01c801000d019701b701000c01ef0108039801135a01af0100065a01ae0100080189010e86bbcc8dc5e4b12ac3d4c4dee98b0ab2b3d6d397068eb0ffb904d4e7d302b59b02f12703010a27001c02ac01075801a70100065801a601000d58019501000810010723018301000a01e101610100050701600100087f01092501ab01000425010a2b0101a3020300050e01a201000833010501e3018d0100060199010803ba011046017f01000507017e040203001a74017b01000507017a0100042b010c02f601144301770100051701760402000d01fa01047301057a01040202000c5c0167040103001202c3011001c201019a7a03000406016d0100054701019177008205000a01a6010801e10101907703000429010e01ca0173020103000a3701726b008204000414016f01000506016e6a02000429011001c3016f01000507016e040203000801820106060103066b68008269020195f2ddb0c2dca702f4a38ec5e3d105f69d9c85810388f6e4c702dec7cf01c3c502f10d03010a030231000c73010a47016d0237f28dc0b1ccd957bcdff8e2e72ac6dfd0930fa0cb99048c9112e906030220000609016b02010300121e01060201060c010a08010a0601030602000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block13 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 25 602 0x4080108320111d70408ff0500051a0108eb0200041a010a360105e10402f502010700042c01f0040303000b01f501f3047f02010003067904030b000701af01800100063201051101ff01000801c90102b1020005080102b002000903bb01ef0100061301ee040203000901b501e701000601b501e604020300094801d701000a48010c83fa9aefdcf097039bcfeaed96a1019ffd81b78509c2a3fd02e9810cbf01ab090822000c0e010f4001cb01000a01da01120a010a6d011901be01bf01000d5b01a90100064d010501e2019301000626019201000a04c201690100050701680100081501053301c70100063301c601000833010b3501bb0100060e010727019f0401030007019a019701000601890196040203000620010d2e018d040103000724018f01000424011a02f80105450187040103000602820116bb99adbaf38943a4e8dc98db6f99bdf3bd1ea5ebc90589f306e52701081e00167201018b02000611018a010008018b0101830200057b0101820200047a016685b59ca8ecad0282b8fbf19cb902b2b3a4a0d301aaacc0e759eed104811e00071f010df9c6cec88da103d0a8b989d301b4a2f4b755e1b334c30918001101ac011601b6017d04010300080183017101000507017001000801d501570201000009a7f0b999fa878110a9ef9ff5b2f90c84eee4ef9507a8d687fd02acd78302e5cb09ed1303010a2c000628011a9aa0a2bdeebab73ffcfcdcc5b9cd3e8bf3a8b2eb10a3c1c7ff1f9ebb12e96309082200060e01121a01122c01060201061601201201041e010e01010a17015d01000507015c0402000003060700090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block14 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨89,1,false⟩],97,2⟩ : Box) :=
  MK (.nil) 23 331 0x602860105a70402db02010700041301d30403030008370102bb0203000503af01ba01000a01c00101f50200061101f401000924019301000613019201000413010701a401a70100061101a60100041101050193019101000608019004020006018b01a595a89f9cf6e907b0bac59190a70acea985f8ff6ffcb48f5eb1ef26e11d000b01c6010c6c011e64017d01000c64017301000a570169010005070168040203001002c901018102030005028601800402000005000a0294011c01a2017b040103000a01c9016f040100000ed28bdda3c3f715d3b8cee4ed12e5d6bbfd12e4a8fb09beaf0eff290b082300060a010e6401105001120c012001b4011a019c01084e0102ab01a400820600053e019201a2030004080101ac02000820010c34010a2a0101c10185008206000a04011622010a0601061201040601040a0108080103060200190101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block15 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 21 495 0x669010bd30405ef020100030605e904030e000904bb01a5020200052601a40402000005000a02cc0102af02000d1e01a501000410010b01a501bf0100040e0109019701a301000661010803ea01153d01910100043d01249ef7d2c9fd94d90782c2cbcfc9ab0bbcb6d1f3f727abaead1883fb11af03010821000c03ab010b4a018b0402000b03b8017f0402000903ab017301000507017204020300062c01085e010714018f01000614010c02d90101890403000702ee017b0202000430017a0402000006f8a2aec1e9b19527e4ebd2aadfaf349aaecf958b0b96ddb5d502d3ef8303d4f503c31303010a2c00042b010a290102bff08894aedef55a95939eaac90ed990eed501e5f6d10191cf0a871c000f01d4010c01e2010a01ce016b0401000012d9f38da88dfd0feee59289ef05f0c3fe87038fcdb318c28d1ee3030108000076b9aea9d3aded04b1c48b838b97288cbfd6dddf1ead89edb101b3ef8d348d0d0b0847000901a00182f2f7b0e58303f49dd39ee11cd3d4a9019aa6e141973906000037a9a9ac84b48724e4aeeac59137cab3f59918b9ae9302ccd303ad1b0308380008380167c7e0e0b8b281079cb09fe0ccaf01b0e59e97fd27d7f4915abf511b00050401060a0108100103060200080a01062301100101061301650201030008060103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block16 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨83,1,false⟩],89,2⟩ : Box) :=
  MK (.cons z3Block15 (.nil)) 23 412 0x801870105ab020005080105aa02000b6401a50100067c01a40401d302010600040e01d2040403000b4701c3040196e1e5e2e3e1e502c5eda790e89902c0d3aba39f07e6bf95c104a9c68f6caf390d080361020300002b00072301e90100062301e8040203000b01a601bf040103000b6f01a90100062901a80100085a011801930101a10200061101a0010004110105350191010006350190040203000c01e2017f01000a3a015f01000507015e040203000a02bf0101a5020300051401a4040203000a2201070e019d0100084a010501f001890100063c010801dc01160194017b04010300141b01770100064f011462017301000434014f91b49ac0e3e10189dddab7f7a17ed6d1bcf761b2c2c71d919538a91c00130282016f040103000c01970165040103000e01de010e01d4010e4c0104d201ad040004080101b9018904000628010c26010a1c0101db018d008206000418017e72008204000e2a010c32010628011064010c4a010824010832010a2201060e016c690200040e010810016967008203060600081801060401100e01030602000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block17 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩],83,3⟩ : Box) :=
  MK (.cons z3Block14 (.cons z3Block16 (.nil))) 30 230 0xa01c5010701c101920199030006300102a601970400040701019e7f03000627011601b80101a47d0300060191016c69020012019301124d01736c0200046301726b00820400060f016f01000507016e040203000806011450010c70010c52011401a601028201940082060004200101fa0192008206000824011252010a48010a01c4011001a2010a0c01243c011801a8011c28011018010c3a010c20010616010e2801041401040601081a010870011052010c4601083e013a0101052f01800100040801061c01030602001601010407016304010000030600005d02010c00470101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block18 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],97,2⟩ : Box) :=
  MK (.nil) 21 598 0x72bf02000602cb01be0439a30201000306399f04040d000c04ab0104b1040104000c04930102f30401bf020600082e01b90100061d01b8040203000904ab01fd04010300071101d90100061101d80100096401b50100065301b404020300087b010f04b001a704010300070e01a501000d0180019f01000472011003fc010502ab01990100061101980100041101052c018b0100062c018a01000a11017b01000507017a0402030010049301019d0203000514019c0402030006028c010b03a60195040103000b03ae01830401000005000e04bc0177010005130176040203000a01db0173020200044b01720402000016dfccc494b9fb4ffe80e4bbf103f7f7dff7835fddccb92bf1a9489b018f2300042201018d93cbea98ac990296a0dcefc5c117f390f1b30ef5a1f1019abd01d113031f00094901099ffbe2c48e8f09cea8edc08131a2adfd19b49119a72903010800004f97f4e1b19ea903e1eddfa1f8af139382fcd1990794b9b999029890df05ab9d0cbf01a908410008370101dce2e6b8faa6b911fcd9c1b9bedb1bb1f2b791a7129a8182f51be2daf907a1cd04811b0825000c01860114018e016b040103000e01c7010a01cd010a5301079c01b70400056801c2018d030006290112018b01054101e601930082050004190101857400820500106401086e011436010716019d7b0200046301019a7a008205000a3001019304010400082e010a018c010a08010e62010a24010c42010a3401746c0200060e01062601706a008204000a2a01736c00820306716b00820a00040401080c010812010608010a060103060200090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block19 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 21 427 0x40201052501d70100062501d601000825010b3301c9010008740101ab0200064101aa040203000802d6011741019504010300142501018f0203000522018e01000603cc01087e0113018a0191010006018a01077c01890100047c010193efc5878199930a94aee19bb8b93ac2b1f6f3b50ad7a5bfd51386e7f108b5d701d5030825000629011f8d94e189f5f102b29f91a892f510baf5f1e1f7779dfb95018dc7a919f9390b092100060195010601910112029f010c01ff010183040104000c01e30175040103000a01ce01590401000003e1c0e7ab83fbd108bda4c9f9e49509ed8d83c7df07f8d98aed7cebff27b363250006019b0108cca7c8b4e0ff7ae8efd0eeb30c9cacaceceb0b959086ef06e49cd105eebf15d1390b010a25000637010e700108b6d88fc8a9eff330ea96e9fede8b24d4f8aeb1c7018a88f7ff2c9ee70187c31b01082300040801083b010c410102e7e5fef5ea97cf02a6b9bb858dab7fe3c5f9a17fc4e6f7018cff9702dbe502f10b03010a25000c1a010c1201080601041c010e01010820016101000507016004020005080100005902000003065804020b00070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block20 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],83,2⟩ : Box) :=
  MK (.cons z3Block18 (.cons z3Block19 (.nil))) 25 481 0x453017faf0200051d017fae043fe10500051d013fd702000a02970108010006049f01088004048905000601bb018001000801fa01028d020300051a018c0401890201060004330186040403000d01f501052d010901e7010903b701053001dd0100061f01dc04020300073601d701000636010703a801cf0100061101ce040203000701b301b501000601b301b401000601b3010901df019b01000e03d8016d0401000005000e01920109850404cb02010700041301c204030300083f0104b3020005630104b204039fd9e0f1f7c9c11691d3f6f5daa127b8e88a86cd15fbee84df0bc3c0f77d9102f127080301290004260199040403000b01ce01dd047102010003066e040300000d000a2301028d0200094d01d90100064d01d80100117101bb01000871011201a7010f018301b10100085b01019f02000613019e0100061301050184018b0100060184018a01000a01a701650100050701640100087301092201b701000822010b2801ad0100060e01071a01950100061a010e18010525018501001255010b23018101000623018004020300083001106001018302000508010182040204000406010621017b0100062101081f01123201770100060f010823016b040100000500060601030602000812011a0e01030602001f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block21 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],97,2⟩ : Box) :=
  MK (.nil) 24 584 0x876010a01000605e9010aae0405a10500051a010597040404000c05f50104d70402b302010700044f01ab040303000701bd01e30100066d01e204018ebaacbe90bcc10498b89bda97cd029af8d9bcc903aa95b99301d5b6cb01e9bf02f12709010a030100030671040431000c03da01029502000d0e01dd040103000b2101c904010300096301c70100063f01c60100063f010701b701bf01000601b7011202ab011101af01b50100061101b40100095b01a10100061301a001000613010537018d01000620018c01000a01a60165020200075701052801bb0100061701ba0100082801075401b10100061101b00402030007039c019901000643019801000a039c010f02e70187040103000601d60110049f01091b01830202000603cc0112018301018502000602be0184040203000a019a017d0401000022c3aba6eb88f0e329d5fbccefeded06e7aac2d7cd04a5d0e3e101dfa7f706a3210108280008040114420179010005070178040203000815016d01000507016c040203000604011201d801160189010c01cc01095101d2019203000629011201a401055501f9019f00820500052701907902000801bc010c01da010c01d401050195018901000724018701000424010e010109018e01bb0184030005018d01b70183030008018c0101af020300057301ae040203000e0183010c7f011077010a2d01060a016767008204000a59010a37010183720300060e010628017e70008204000a36010182720082030601807100820c000a1a01060201061001080c010608010a060103060200090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block22 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 23 380 0x30602000c01a0010ab10405a105000518010598040304000b2b019d040195020106000433018e0403030008330102f5020300050e01f401000c029a0102950200115c01e701000f5c01d90100061101d80100095c01bd0100061301bc0100061301053801a10100063801a0040203000c02fc016f01000812010901ac01e10100087501073801d30100061101d201000901d301b10100062701b00100092701070295010f4f019b0100064f019a0100064f011424010b6401930401030006019f011001f601092901970100062901960100062901072d018d0100062d010c170101910203000512019001000623010a0182010187040104000841017901000507017801000801a80101fadaf6d4f88ead0d98ffc18d87bf09a8defca7df58af92a30182a4c1018acb01ab210824000831010e3b0108f28199d7c2c307faa8f886f50483c8d8b303ef8cef01948d7b061b000a0e010a1001060801080e010a0c010e21010a1701630100050701620402000003060700090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block23 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 22 522 0x200054001f30100064001f20401bf020100030601b904040d000801cd010401000601ba010401000701ba01075001e5040103000b0197019d0100060197019c0100045e015ffabaf8aabcc6c103bd89b0b187e7c5158ab7a7d7f1eb10d1bac2a9ed03dce19ab50885b902f1010800002b000b120193040103000a019f01054a010902970101df0200061301de0100041301076101b90100066101b801000a01ce017b01000507017a01000c50010293020005080102920200083b010b5101fd01000d6101cd01000943018003060300056d01b10100066d01b001000a01a10116039e01096801a70100061001090e01ab0100060e01074a019f010008029b010e01e701071501a30100061501a201000c15010199020300051001980100061f01082d010185040104000675016301000507016201000601b5010a0192010c01ef01710401000010e2ba8cf394c30f86ebe885a929d5cb9dbd3cf8d88718b28b068b03010800000192e4e9a5c2bad502908afc9d82cd09b5a6fbaedb188eb1f58d19bb9e912aaec93bad630d010a4c000828013784e2e5b5853098f3b8872fc983a542a48f0ac5011500054401060e010a2701146f016b01000507016a04020300040601063e016104010300060601043101030625bd888982c5ebcb119f89a689d1c91c9fefd3fcaf11d9cee89114e9fce3078ff706a301082700140c0103060200130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block24 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box) :=
  MK (.nil) 20 460 0x306020006130102c90200061701c8010006170108450102ab020005080102aa0200095501eb0100061901ea01000a1901072b01c50100062b01c4010009019c018001000d6501b901000a650101c70200061101c60100091101bf0100061101be0100091e01b10100060d01b00100040d0101bb0200061101ba010008110101b5020300051201b40100085401091001a70100061001084c01019102000801ab0169010005070168040203000601e501141d017f01000507017e040203000412011202b20179010004600119f1e491eae49d01edf5c7a9e4f303a3e7eda5f34efa90a316a1c702e90600000394e7e9add4abef37d1f7aea79736c6cbd9cb7ff5db9130faa751c7390b09010a41000a1d011001d2017101000c01d20167040100000ed5acb4c6ce9501ccd6d1b9a7c903e6c1d494c30797888a950790dfdf63b702f1290800000a8ae3a2cac90ab7869aa307b9fcd902a7d34901063f00043301030602a7badccba299ed03d0a1f8d7bec30debc0d38af118aaebebd927d889cf5fc5ed15d1130d030a00002b000e2f010cfae1f7fcaca7b50eaef2f185e0e50eb2c9b3d9892cbfaadf32aae90ac909010821000820011a0101060d0157040103000806010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block25 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],79,2⟩ : Box) :=
  MK (.cons z3Block21 (.cons z3Block22 (.cons z3Block23 (.cons z3Block24 (.nil))))) 23 617 0xb2801dd0401ef020500054901ee040303000c06bb01068b040104000b02eb01c70403f8bed2b0e6cc9115a8c0e3b581b512fbcadeafb90cb8b0e4ef03c892f113c163030803012700047f01e3040303000a01ca01074301fb0100062101fa0402030006790100000200051101ef04010300073301d70100060d01d60100040d0102cb0200061501ca01000c260102b70200061101b60100081101028102000508010280020006028101093d01cf0100063d010502c7018501000602c70184040203000c0298011401a401070e018d01000801a30105028f0181040103001203a8010c048d01a99ce384c9de8309a685b3f9aec5108e83a4d08902e6a09fb301fc9dcd11950d20000c02a7010ae38afbd0d2bf0fdb98f082a104eae69efb01a5948301e08501d50d01081e000a50010a02b0011654016701000a02d8016101000507016004020300080282010c03ba010c01f4012402f6010801b2011201ca0101830200050801018202000c028c0177040100000dbcefbfc388dc9d01bfd3bff99db4f54fddfa93d38d04e6b096ad49f3e3469306000002ffd58391b6c7cb23ccc0f9d9c28301b98892bd98bb40faa2b0d10fcbdcdf03aaab01db0b084e00043301093701a3fcb3c1d9d9d91a8fd9c7ba9ff538968f84d5f304d28c81c111ddb4d73ef7c502f12713010a2600060e010a12010801b4010e01d50112180118720161040103000c43015b04010300164001770100050701760100046c01080f016d040103000a3e01226f01094f018003060300040801062b01143f016b01000507016a040203000620010816016c690200040801030668670082060008080103060200190101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block26 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩],71,4⟩ : Box) :=
  MK (.cons z3Block4 (.cons z3Block9 (.cons z3Block12 (.cons z3Block13 (.cons z3Block17 (.cons z3Block20 (.cons z3Block25 (.nil)))))))) 27 268 0x14019d017301000801c3016b01000501c3016a040200000b8bf69e949fd3b74df1b685b79a9703a7d4c18bdaf301b9bcdf8aef019ce79de707ace105eb1b080000028fd3b38fe990b1128c9b82a6c4f1338adbead6f30698a9c0c901808eab03c3290151000702c001082e013201b8010802f1011a028e016901000802ca0163010005019d0162040203001070015802b8011a7c01124e016f01000507016e0402030006430167020200042701660402000070a6ceb0e09ffd4da8dc85a5b504afab88bf01b2f7bb0189b501ab130308000025000834011872010f5a01800100060201040c010a26011842010e1e0165040103000406010611015f040103000c0e0103060200590101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block27 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩],101,3⟩ : Box) :=
  MK (.nil) 25 271 0x656010714019101000603da01029f01a004000802980102bb019c0400053c01a7018403000406016f6c020004220112019a010903a601ab01810082050008019601726d020005039a019f7d008204001016010c03ad010c0191010c6f01756e0082730500080b010419010101000c21010a49016f0202000411016e040203000601011202be010e64013262010826016e6d020010028e01140180010c018601223c011201cc011401c0010c10010a60010c018201085a010c4601095401c7019e03000854010516018d018803000408010190018a0400043c01072e018a0187008205000c36010a4401040201030602000c2e0101a6019700820600060e010a180116140103060200310101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block28 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],99,2⟩ : Box) :=
  MK (.nil) 24 398 0x801ac01054301a201a30300053401b101a503000a01a6011102ec018401a10300053a01b2018703000406017a01000503ef0102cf0200060801ce040200060701bb010005080102ba0402040006018a010503ae01ca019c0300054601c8019c03000801d6011c4a010a400101be0184008206000802fd01796f020004080101af0181008206000402010a2a011a02a60101870203000948010e0198010e9e88cdf59786b315e2d0aac28bb508f6b1c2c3e306b9a3f7a502fed3bd01e18901d11b0825000a19017f040103000c66010c62017e70008204000638017d01000405017901000405017502010000730246ef82a897fa9301cdc094f9eea770f591c2e9408fb99923b6d519f9060371020328001070010e0e01086c010a0193017702020004090176040203000641017304010300082a016f0223f1bfc58bf3df4cd484f7a9d953899e959319ebbda107aed70ab3270108030222000c0101083b010a060108130101847303000416017d7000820400061801060a017c700082030606000a080103060200150101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block29 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨89,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 22 567 0x67e010c8f0406930201000306068704030000100007018501a90100067801a801000a470102b3020005080102b202000901a901a70100062301a60100072301800100091f01dd0401030007018601c10100062901c001000429010901a101a304010300080486010931019901000631019804020300080e010e6601111b01930100061b0192040203000c0101050383018d01000611018c010008110101810203000529018001000a1101730100050701720402000534010a019e010714018f040103001102e901890402000703b3017b020200042e017a0402000007f28ef393e0f0db1897addbe597a108eef5bab4fb0480dd848169908140b102a913270007029b010f3201a0c3ade1d4e1f904bdecdeabf6ab01b3f2b0d8c902d3ac81eb19d7f10a8713030821000e0e010601dd0110028e010a01cd016b04010000139e9ae0bac2d701ff8cbbefefa95aa891eceb0ccf8d9b0189b501ab130d08000077edbab1cf8be30da8cdcccff38b70988b84e98b03ede282868b3c82d6c72eb4bf0d0349000901a20105a1dc80cbc6e906e4c992b1c945fccdc333e7b701f316000424013fa6a4f6a8f3e902ccef9289e5e103aac4e1dd8d018cc283df23bced1b061e00086201018aebe4cb9ca0d303a6d1dee0b1e705afd5cb84910affc1f4d701e499b101aedb08d30d03010a2700040401040c01062d0106290101baeb8fa1a2eea705e5abd6edb1db06e8ac89d1a12ad789398703c30301081f000a2f011c0101061301650201030008060103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block30 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 24 398 0xc04e5010a02c60108b001bb0400050801d001910300053701a70183030004220114039801070e01e8019503000603d101054e018e78020004080101fb019004000503da010503d4010c2001081c01082b011602bb0101a30200062e01a2040203000a01a6010c010109029e01a17d0082019f0600060197019e01000b01cf01990201d6c389fc97cd9f0693a5a7d29337f0b5bb35efaf06e71306031c00057101043601018d0202b8c38f89ebc8c71aa2beb1fda0872491bcccc3bd06c486e4f534daf744fd018b0b080327000539010766010101000e01010e019001082801073801950100060d01940100040d0101910200062b0190040203000664010a01eb0105130189040103000913018701000613018601000a13010181020300041e010180040204001001010841010a0185010a0f0101a67f0300065a010806010c2a011226017a6f00820400041001776e00820400040a010a24010c1601736c0200040601726b00820400082a01061601756d0082030606000c1c010402010a0e010a060103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block31 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 23 483 0x84f0108fb02000c6501058302000657010901a001950401d302010600041101ca04030300074b01c10100064b01c0040203000801de012001b201028d040104000b02d401e301000901f201bd01000601f201bc01000601f2014dc28afac2f786bf03ee84e3ba8b969702b2f491e6b48701a6efe9c5ed24d1aad70adaf112a1532700053f010801d7010d4b01ad0100064b015cf3f78df7aabb34f8a0b5b0ff18fcd6b3bb0ff3d8e305e0b30cbf01ab2103010a2100070401054201174e01a50401030008760101f2f298a1a7ddab08b48391d7cf9763b890a68f03beee835f91751b000502ad011c01b2010762019d0100046201052c018f0100062c018e01000a11017f01000507017e01000c320106130101a30200061701a20100061701085301019b020300050e019a01000601d00106380101870200046601129299e29599cde30190edbde8d6c2c1519ca796b1a302b6f784cb01bbaa9901a4a901f90d03010a28000601011671017b01000573017a04020300100101044201750401000001968c8990db9b02aecb84e3fb27d6f9f73984810cbf2903010800002fe9f1d0e3dbe50199e6b8e1dbf101a49aaae7cf20f2e0db5fd5bf27063e00041a010e0101061e016f01000507016e04020300080b01650201000003060700050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block32 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨83,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 23 395 0xc02b1010c9f0406930500051d01068f0403040008460105850200051b0105840402cb02010700042901c201000419010501be01e90100067701e8047f020100030674040400000d000a01e101029f040104000b5f01e301000e01bd011101e901c701000610010901b101c3040103000c019b010b01e101b90100062101b801000d5e01a30100065e01053d018f01000626018e01000a3d0167010005070166040203000a01860101bf0200061701be0402030006250107018301b5010006018301b40100060183010724019b01000824010c48010f28018901000628011c0181010529018304010300085b011601c0010187020005080101860200065d0106019b017f040100001de198f8e1d8b576cfb7dc968f01aff79199ad24dda183249d8516f97522000667010663011c0197017b01000507017a04020300084a016f01000507016e040200000500053501afeea8bba1edf10585a8ef90aecd01fddb88ffbd1c9fc08106d89904810d03082000060c010a16010306020004100124160103060200290101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block33 : CB (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 24 549 0x430010c4201706e0200051001e501be008205000412017a7102000501bc01f001c300820500061a011604e5010a01be0108e601c60400050801da019503000501e701b9018900820b06000661010bce0473d9d291f8fdad8505b98ff5b0f39eab019e9fc5dcabef01c6a9bed4ed01819ef1bb018fa181068b2913030a03013100042601e7040403000507018701000508010986040300060701b3010005080106b2040300060701cf010005080105ce02000801aa0102fe01bf0400054d01f501be03000667012204c101070e01f4019c0300061b010603e2017b01000406017e72020004080102a7019704000412010b01a701b7019603000501a701b5019603000601a7012003da0101c302000601a101c20402000005000960018b0271f5929ab5908ce102bde9bbb889b3b108f584bbe787d30185cd83f8b701adc4e2af08dcbf04f30b09010a03022f001a02f901077d01b3040103000c01b90101850200040801030601840182008208000601011401a501051301af01000601cf01ae040203000901e901a9027b8186f9ecd4a34df4c9ddadcf0588d6b19169908174a305c7060301a7020321000d10019f01000410010b01c4019b040103000801da01090199010101001601b6012218011614010a2d010b2701a30100042701019f0200062d019e0100082d010827010925019501000a250101930203000512019204020300040a0103060200081e01018b04010400140101060a010806010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block34 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 23 437 0x802ac011d87040ec50500052b010ec30200082b01089b0200050801089a040204000c02d101049704028d02010700042d018b040303000b01c401d9046d02010003066c04030b0007520180010004130102c1020300050e01c001000c01970102870401000006000501be01d50100060d01d40100040d0101cf0200060f01ce04020300052f01c30100062f01c20100122f01152d01b90100062d01b80100042d011a02db01076501af0100062101ae01000d65019b01000625010544018901000625018801000c4401051301bd01000a500101b50200061f01b404020300072301b701000c230101ab020300050e01aa01000601fa01071001930100061001091a018b0100041a010848010c44010183040100002bb5efb6b0a085a301bed985f592bc9d01e78bd29ba2fb019984b6dbe55fdbccf72481cf19f929092e00045d010a6301205f017f01000561017e01000461014fd497c4b09cb304c0cbddbcf4a90499b6cd97c302adefd58b03ecc093019eb101c90b03010a26000612010602010608011e5b017b01000507017a01001c34017701000507017601000a11016b01000507016a0402000003060700230101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block35 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 21 475 0x402010901a901d7010008660107018401cb0100061101ca01000801840101ab0200067301aa040203000c03c601131c01950401030012019e010743018f040103000a0388010c038e0115760193010006760192010008760105680189040100002c91af909183fb2bd5ab9595e112e6fae4c70490b7b715bb01a91f000701f30102bab3e7d3f8e107ab91d7e7bf61cfcaff4c88bb01f48707d31b1a000a02da011603840101850200050801018402000a0382017701000507017601000802f10104899d8d9ac2b98708d9b0c3d2e2f10b9fc2cfda9b038ab7c7c101cbd4934a851b21000420010c8e9ac4bbc2831399a380d0a52398b7a8ed0ce6f0bd06feef0ed951030800005a94b7a8acebc10ff0c7cfc3ff1abefd87df079fe2f301c19303ad1b010800004000066901248fcfb1e3938e870dcab7c7f8a1910be3ffa1abf302caa7fdcd2ca3bf3df14313080000240010530109c5aedcc6a4f4e51a8c91caf8a8d32bdf998fa2cd0fc8d1b48705b6a5df029db303c3290b010a27000a14010c1601060201030602000836010d3e01d0fcbab6e49ac10a88c29db1e2cf07c7bdd9f5db01b3b5868931e5f316f9670b082100121a01100c010c0801041c010e0101081501610100050701600402000003060700070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block36 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],89,2⟩ : Box) :=
  MK (.cons z3Block33 (.cons z3Block34 (.cons z3Block35 (.nil)))) 29 533 0x45101057201dce1046ebf0500051d016eb004030400084b0108010006029a01089c04049d0500051b01048e0200041b01051d018f0100061d018e04018902010600042f01870404030008590102db020300050e01da040203000a0e01028702000d01b301eb040103000701d701caedd8f9dc91cb05a2d4a1c2d8d1408decdfdf1dbab0e114dfb3018f0301081f000a03e3010a01c501086b011b4501dd01000802900106cab0bda4c2b6f50495c5d7f7aca90293adee9ea95db0c8e354e7db4cc90b010821000e01010d019801cf0100060e0107018a01b504010300081301019d0203000577019c040203000c4d016d04010300081e0101ae01840400040601776e0200051e01b00181008205000a01cc0108028e016b68020004080101af018004000438011001ee010185020300114b01050901847300820400041f01018002000506017f710200043b011023010e17017f0100063001042e010c41017b6f008203067a6f0082790b0005018501780100080185017504010300040a010a5f017104010300100101064c017d01000405017901000405017502010000730233a2dedfd296bb08c7cd868b870188c6b6ad45ec9f4deb710b0108037102032600165501040801030677020400040901760402030006380173040100006f0224b2c2e9a290eb01eaf497ee92f959b4e3ccd71af794c704c3b9068b1b0108030228000801010a08010a0601030602000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block37 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 27 588 0xa06900134ed020005310134ec041abd05000518011ab6040404000b3801d90401ad020100030601ac04030d00050701cb010005080105ca0402040007019701e10100066101e001000659010701ad01cd0401000002bf0700063e01be0100043e012ad98ce0d5d5b0f910febbe5bca58f07b6fb9ea88502a2f5e7a7019baae102a4b904f32103010a27000b5001a30100065001a2040203000901c001801293e7ca9782e2e315fbd6c7fd92ab10dba59ef8ed01a3a4e3811dfd8336e301d113230007048b0112350102950200060185019401000c61010573018d0100065e010e01a1010f019901f90100061101f8040203000701ff01d50100061301d4040203000902bb01b30100067501b2040203000c0387017701000c740102850200050801028402000651010d01f001f1040103000b3d01c504010300073301b7010007018b01800100102f010501c601ab0100067701aa0100067701072c01ad0100082c010a3401192c01a10100062c011001de01153b01a50100083b01019b0200064f019a040203000901bb011302a0010b12019d040103000a340105130193040103000822010183020005080101820200080f016101000507016004020300104f016f01000507016e04020300062c0116d1b0fec2dc9f3db593e6aef96cf594ed8947f39ca93ec98f61e73901081e000408010c18010c018101087301064a010a69012263016901000507016804020300040601062e015f040100000500040201030609d389f5cc93dfd76db4dd92a7d708e9bfaef75bfaf901d8d11b1c0007080103060200210101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block38 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩],79,3⟩ : Box) :=
  MK (.cons z3Block27 (.cons z3Block28 (.cons z3Block29 (.cons z3Block30 (.cons z3Block31 (.cons z3Block32 (.cons z3Block36 (.cons z3Block37 (.nil))))))))) 27 381 0x802d001080201260391017f01000c01e401750401000009aaecd5e1a6a4c911fac9c0898ebb2accbfc0eda327f5c1a48705a6c8a10187c301d10308000001c1b69ce989d6b910ebd587aa9112c9b6ffa30194b8cf03ad0b09010849000c2c010a0384011a1801181c011c66015f0100040f010a0390015904010300183c0173040103000a01db016b040103001201011e03a9011e3f0169010005070168040203000e01de016a68008204003003d6010853010a4f0104db01ae0400050801c2018c030004070101927a008205000c3a01114501d8018d0300042f010a5b0108650106310110029501018e76030012018801018704010400082a01140296010c58010c01cc010c16010612016d6900820400040a010a1801690100050601686702000412010c018c016b680082030606000a1601040c010c2001061a011b01ae01800100064601166a016d01000507016c04020300062d01650202000417016404020300124401040201160a010a0e0140340103060200570101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block39 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],83,2⟩ : Box) :=
  MK (.nil) 21 444 0x306008004000c01fa0120019e010193020300050e01920402000516010701df0185010008018a0171010005018c0170040200000294bed7ce8bddb9098ecdfcb88af50dc0ebc6c1ef17dedd98d92ef2b38122a37b0d27000501e0010e7f014ef89785a185e501e5f6cad6cacd45addce7df05defad501c19302f1130d081f000401011e54016901000a02f0016301000553016201000a0391010f029c018001000c01f8011c02bf010183020008029b017901000502be0178040200000faab0d9c694baed49d280ebbef8894ed5aa84ff8713849afdeb0ad294c103a6cd590b03012a00042901bbd1f8c99182970cb9a8aadca4e9248ea4e2dfc10bafa086c908de92ff02affd05912913030a260006540105db93dec7f2c2e904938db8f48ca301839ac6afe107cfa3914aed131c000f79010493b3e2e4b4a99514eef3a7f1b1d51dd7c1a3c2a302beda879f01a686fd159d0d0308230008160110420104020106019d01180e010e1c010418011823016101000623011c2e0175040103000651016d020200041f016c040203001001010c3601776e0200061a010a2001080601726b0082030603066f6b00820c000e0c0103060200130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block40 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 25 451 0x3060288040006250108048201077901a101800300052e01947b0200050801a801a40300041f01039102000608019001000f018c01e101a3030005018c01de01a2008205001e04d501074301f30100064301f201000c4301053101a304010300075d0195018f008205001a01f50101dd0200063d01dc0100043d010b01ee019a018c03000501ee0199018b008205001401b4010501c801d50100061301d4040203000902a701cd0100061b01cc01000628010603ab0107028c01bf0100060d01be0100052001b90100061301b801000413010702ac01af01000601ec01ae01000502ac01970206e6bfd69daad1e33fa5d6feabbadf20e6b8bda9d906d992f3a15790f151c71b0308030226000c300107019401950100060194011a029901132c01920100040801062401142c0108020104240101910188008203060190018700820e001001010c4a010b4401c301000644010b1701bd0100061701bc0100085501074f01b10100062901b004020300061401060101051501ab04010300040d0103060200051501a30100061501a2040203000508010101000511018d01000611018c010008110101890203000428010188040204002001010604010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block41 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box) :=
  MK (.cons z3Block40 (.nil)) 22 543 0x41e010c029d0102d901c6040004080102c301cb0400041a011201f50108c101dc0400050801db019b03000501a201cc019503000602890127eb0473ebfcca859acbf902efd1afa9b1a98301edc4ab9c8c9f05878cfef10287de8766e9510d0b010a032b0004170113f50403000015ad08000502ba0115ac040ad702010003060ad604040e0006400104f401d4040004400104dc01d304000847011602b0010e04aa0109029c01bd018b030005070181730200052401d601000424010a01fd0108039801736d02000406016a680200054d01d5018a03000445011002f001071f019b01000854010501bd01857b008204000d3501987a00820400052c019478020005440193780200043d011024010f1801910402000577010e1c01090701018d76008205000823010902870189040103001b01e8017f040103000901ef01120101060a01018f020104000456010754018b0278f6c2bdb29db504e1b4fcfafbb10cbfd592e4a903c5d7b2f112d4b90fa5130d08030189260004230101850212a6ee85c5a1c707aed9f0809901acc1d9d5269781018309060301830203210004390105490181020292b6dda79dd5bd04ebcd9980efb9038ef3ccf4b903ecbae1f309c7a306fb1b0b0803022600165d010c17010187020300051201860402000525010a38010183040104000c20017d040100007b0207000415017a040203000a01010a08010806010618010c0601030668670082000003060a001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block42 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 21 395 0x40201056801dd0100060801dc040200063a01878485e780b4bbc301a6b8d1e0a18cbd18c4d499b6890297aed0f301bb96a17f995103082400065401095c01e30100061501e20100061501074701cf0100061101ce0100091101af0100061101ae010009019f01a30100062501a2040203000c039e010f690199010006690198040203000724019b040103001c01b701053b0191040103000e0e010a01e001190183019501000611019404020300070192018d01000672018c010004720156e4ecf2c98c9f02d4cee6e6bf8d20e7e0918102dd868701b89301ab0d1d000826012d8ccd85cfca9f02dccba7dfa0a701ddfea4e2ef76b98af121b4ab14f121030820002001fe010187020005080101860402040004080108018b017704010300062b010195a49899a19ab179a6ccf189933082fbdda341978ddb40b11b061b000a4d011e0199010786a5c8d3f6e5a928b3ada49e93e907b3f7f7918903869dc3855599d7348d01db0b03010a000027000602010410010e1a01061801161401221201030602001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block43 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 22 408 0x8400102950200050801029402000625010d01f401ff0401030007019b01cf0100062701ce040203000767018001000621010f6301b10100066301b001000663011072011d7601a7040103000a4001164201056c01ad0100061101ac0100086c0101a10200065b01a00100045b010e6e011864010b1201a3040103000a01e80105130199040103000801d60101870200050801018602000802ae0163010005070162040203000a01f2010e01da010e01d001710401000012e1aed2ae93e16eabd3fb99e701c8b8a1e4870184e3fcdb1992a30985032300052501f9c7c8b39bd2a701e0caf39dccbf06aea5ec96b50eacd1ddb9078df4c10999270108000001b7ccff90b9cfdf089ed685df94d504b9f8da8bef01d7d9d4fb6e93eb0ff17b0d08000014b39cacbfa5a72fc1ffa5ac9d2bffeeb8a73ff79fcd108881169f1b03086600042401093401829fffa2c7d701cf84dda4c93ccb81db45cdaf1e951b061700060a010843010e180106020103060200041c010e0101081e016b01000507016a0402030004060104090103066104010500070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block44 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],89,2⟩ : Box) :=
  MK (.cons z3Block41 (.cons z3Block42 (.cons z3Block43 (.nil)))) 29 565 0x72e01f70100062e01f60401bf0205000502dd01bb0404030008049301049b0200050801049a020011039001083c013bbe85bcc7fc83fb05bcc581ea8ce102e5f2bf95954eac9ea909f3e702b91b1f00066001071b01b70100061b01b60100081b010a03af01029f02000601b3019e040203000c02e7010502e3019dbf81c7ba96ad01c4f2c6ceaf93238985ef910ce1d8bf068d9f15bb0301081f001601010902850187040103000b03ca01df01000810010803ba010e01d7017b0401000005000c029d0109a70200051b0109a60404d702060004400104d304040400070186019701000601860196040187a5e790eededd03a6b1ac8f989506eba3e498bb1bdddab9e919a19ea51ddbb55d9b0b03010a0301000306018b040432000701b60180030621aa97c3d2b5b2a932fccd9891fa8f1efcd4a9e302f5c99b01bf85630620000e019701073401df020200054701de010008110102e9020300050e01e801000601e3010710018f01000e1001028502000801d3010701c301f104010300063101062d0101b78da381ce9ed101fbcf89aaefab018cd3f7e6f3188483c109ff8117b17b0d082100040401040a0104080106018001155701e30100063401e201000434015cfad2e9dd86abd945b79596e6d0ab01ea9393d3af44f98dfd30e5910ed95103082100072301df0100062301de04020300140101052101d50100062101d40100082101051301b904010300081301019f0200050801019e040300050a01040d016f02000003066e040209000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block45 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 22 536 0x801a801051701e301000e03c90102c1020005080102c0040204000701f101f90100066a01f801000801f1010d2201e104010300065401085001116601cd010004660112e1da90e6fa91ed01cbecbbfb999b33909c82e520dbb0e909bef3530d01081f000701b601d3010006018701d201000701b6018001000a0183010c7b01154201c10401030007530182fcb2c68297ed05cbaff88b839b20e5c3f79306868d9305d68107910901081f00143701051101c704010300061b0101b90200062f01b801000a0187010a03b301135801bd0100061501bc0100061501074301af0100061301ae0100061301053001970100063001960100080f016b01000507016a040203001602d70101830200050801018202000652010427011e02ce017d040103000422011c028b0175010005070174040203000406010601b10169040100001bf895da85b28f4cd7a5ee93a50a90ddcee9029bc2b902819b06a329090800007591aff1f59d08e5c5e58abb0af3bca7e913fe85c306d8990d9b4940000420010e938cd0e1a899198bf5fe8e9f0cfaddcab903cddcc501a4a904951b00053f010bffe08cedb08723c4c6cf92a775cf95c49574829da97f8bdb2489290d08000009a4caefc2928d07ff8eebfef5129cb1cef502b5f1c901cec1533a000731010c6701042101030605f4d2efa1d3e7139ec2dcd7c102c7b8bcb746a2bd2e99630d01081d00040801083a013401010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block46 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],87,1⟩ : Box) :=
  MK (.nil) 17 514 0xa70010f2c018d0100082c011e01c8010551018701000601cb01052a0183d7f3a9acff03af998fbd8316b588e1039c9f03ad15001402da011470010183020005018a01018204020000018bfbbbe7d8a4d770f784cd90b501a9e0a0e8eb22c9c8cb018df17f06000041bbcbbb978bd901cfa481e9c6d913928b98f501c0ae8d01e0c71b0641000501f8010703ae011e03ac011002ca017d040103000601b1017101000503b10170040200000af19095999de76ea89ee19ecb02e3cae685fb0380c5cdb50190e2e542f9630b08000029f1adf189c59116cfcb818fb505dcdeeafd07c0e18704b1c501db4300055f0121d491f9cab59d01ddea83eac19702cd83b285bf01b295aef70eb79f1f89290b032100047a011d88af95cdf3a737c3c8f5d9cd25cac0f38d13fe85c315db990eb3131c0004750134a0c4bbc4b172e69df6f142c390d114c99101db0b03010818000e01c60110760112bd818ab180b355f4b4cb96ff01928c9cb4cf029bc6dbff10dff108d7510d0b010a000059bef0b3d4c7812cfffdf9c33c8c848b18a8bd269b7b0d3b0006270102a2a191fdf6dcdbaf0af4f095ed84dd0499d3ec97d501b2ffddbf1f8b9f03c329030823000818010e140110360104020103060a88c29db1e2cf3393e3b9d39339a090f13d98cd19f939061a000a0a010438012e01010411015f01000507015e040200000306000000000b00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block47 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box) :=
  MK (.cons z3Block46 (.nil)) 27 587 0x635010601000602e101069404038d020107000408018a040403000c04d80111990408cf0500051b0108cc04030400067e0105db020300051a01da0402ef020100030602ed04040d0006100106670105950200086701052501a70100062501a6040203000e52010c190104870200050801048602000801d801091901f701000601c701f60100060199010d7401dd01000801bd010802840102e09a96d2d488b912ebe6eff0bdc731fd8bd2bbd333aec196fb11d8fbe705ccf1018f0d0b010a27000501c4019ab2b186ce8efb30889cfae5bb1390f7f3df0a90fcf90184a102a92901081e001001010902c001a101000801810102c5020006018301c401000b1301fb0100061301fa010006130105018801950100060188019401000a02bf010701f701c30100080184010502c801dd0100061501dc01000d02f8018d010006028b018c0100084c01051301a301000a02c001028502000508010284040204000639010435010665011101a601eb01000601a601ea040200000500094a01f101000701f4018001000636012501c001db040103000637010671010701aa01a2f0abc1aec5bd05b4ddbfe7fc910299cafbe8d946a89d9d0cccdb23d3210308200008018101040601145901077101e30100061101e2010008710101cf0200066001ce0100046001040201030601c8a7e9d485a79101a2b29083d889019abdd1e372c583169f03061d00042001180101092501d301000c3b0101c3020300051001c204020300061001060e0101a50200061601060901710100040901040701570401000003060700050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block48 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],79,2⟩ : Box) :=
  MK (.cons z3Block39 (.cons z3Block44 (.cons z3Block45 (.cons z3Block47 (.nil))))) 30 459 0x40e01053301ab040103000602ec01060186011801f6010504ba01a10100061101a001000802a101019102000604a90190040203001601c0017901000501d3017801000501f1019fd3cadddfb5df06ecb590919cdb099e81d6f1b114b5d9a30b8e970e9103010820000a02da011a0180017101000e039d01690401000017d1e4e0c9b38747b3dd8888c12292d6f3e104b9c7b906b9bb08833901082300082c014ddda188998f9724baa38bd6fd09c1f5c089089fb7c709ff8108831303081e000a1e011801010801c60104970200051d01049604028d0500052b01028b0404000006000601a30107b3020005080107b204030005029101071a01fb040281020100030601fd04030d00050180018001000764010501de0141a89cc1faed92c954b996d2d982e32af1bbe4e3b505d586a8ad028de59b15bb2101082300042b0122c9ffaaed9c8a9701a3b1f7a082c7890cb9f7f6c4e30898d9929101c58e8720c101f9290b010a27001124019d01000424010602010606010e3401051a018101000612010b2601f3010006260107040180030603000e0101070e01cd0100060e01061001028f02000a1001051301d904010300040b01040f0101890200000306018804020b000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block49 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩],83,2⟩ : Box) :=
  MK (.nil) 22 341 0x606010801b601140492010702bb019b01000611019a0100085c01018d0203000501ac018c040203001201d3017504010000019a9684f58bbb9744f1edb1bb850a8e8d91cd01ed879358bb1303010822000e2e016f01000507016e01000a02ea01670100050701660100045f01142c010a029a010841010a43011a01d001018902000801cf017f01000507017e01000601fa01120181011401fb016b0100050193018993fae7dc999728a69bb7baf4d139fac78c95b901bfdf89e8fd0186d8f3815bbcf30eff2125000f2d0101d1befef4b5b7c35ffaf1fca3fb15fa8afc9d01cebadf01abdf07d35901081f00080c01082a010e48011c0184016501000a47015f01000529015e0402030009400180030603001446017b01000507017a040203000406010615017104010300060e010e0c011c3a010a1e017d700200040801080601776e008204000a0a0103060200190101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block50 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 22 628 0xa069d0110ff020005600110fe040395b0d5a4b0e4fb32b4a4d984cb10facf9dbb1295d4d5039c9f12a7630b0803230004180108bf04040400062801052b01b704019d020106000460019b0403030006210107049101050284010504bd01af0100061701ae01000617010904f6018b01000615018a01000828010504e101850100050801028404020400094801f90100062701f80100062701092501f101000625010901d901e70100062101e6040203000b02aa01c70100062201053b01a90100062401a8040203000c02d001730100085d01052801f10100061701f00100082801077d01e10100061101e001000802830101bb0200066c01ba0402030007019f01800100041a0111019d01a101000801ab011a93a590c2c484dd26c7b3b8d8c29301e7bfec8ed30ac5deed02c89905e50301082100060101150186019b01000608019a040200067e01819da7b580d5d9d704dcf6f5c4dfc7c7049dbce5d0aac9028af586f0f11eefffe114b2ef0cbf7b0b010a2a000622010e2e010b47019d0100060e0107390193040103001c02940101970203000512019604020300040a010a4301018d040104000c01d3017d01000433010601ba010c01c6010801bc010c01df010801a0016b0401000014fec5aab388dd18e1da9ae103f89b0eff01ab1800044c0102968dc3e1f2aadf03b4a3a9f2b4eb2381aa8eff04c1a1af08abcd4cc57b1e0004260101f1ffcc9ebba7ad6eecd9bea5f50583c2d9808f09e0acc9a301a3ff8504c8d904db010824000a320102a9b783c5aee90499cba78ce903bebce7ad0594a0df02b50b0301081c00060601060e010a3701040201030602001a01010a1101650201000003060700090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block51 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 24 406 0x72e01b50100062e01b40401df0400062e01da040403000801a201050100064c01050100054c010501c101a3010006018601a20401d302010600043f01d104040300040e010a1401051b01c101000c4901075a01a50100064301a40100064301071001f301000f1001c7040103000d0288018101000c01910102b50200061701b4040203000c3601029b0200050801029a04020400077901e10100067901e0040203000a2e01102c01112601bd04010300070c0180010008028d010a4701091401b3040103000625010b6301b7010008630101ab0200062d01aa040203000601c80103060200146101071501af0100061501ae01000c150101a3020300051001a20100061f01082101018d020008019b0167010005070166040203000a0a0114630177020200044701760402000008f691a9f9a7c3068a8adfabc104bbbeb8e704fafde70583c904ff210308000007f3b98bcce9b71de0ad81ed8527ecc0a3e70eebf8dd0494ab03c3470908430004060103060200041801120101060d016f0401030004060104090103066504010500170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block52 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 20 401 0x30602000702c4019b01000608019a01000417010a470102ed020300050e01ec01000c02df01029102000a1c010618010b2601df040103000701f0018001000420011701c001d10100086b010b4a01d70100060e01073c01c50100063c01096101cb0100061501ca0100061501074c01bb0100064c01ba0100064c010962019f040103000a01b1016f01000a55010c65011002d601018902030005260188040203000e40011402b3010183040104000e028d010601ef011201f30120028d017b01000507017a01000c028d016d04010000308aceafa9b8d102b1d6dd87e0970484e0df8fef098edddd8302b5e68701aadd079b6103012a000b290133f2ccf9e2c0a93c81cca8e19b05ece082c701e5f6d106b1d701ab130d030a000005e7b7e38cf6f5bd01c8da9aa9cdb102dae8b2aba1029cde9a9b0181b0bd05eb13010844000a2d0106350106a1b8cfbe81c75ae794e8b102ffe3d701a4df06e90b0301081900040401040e01161e01141801040201030602001c01010411015d01000507015c040203000806010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block53 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩],83,2⟩ : Box) :=
  MK (.cons z3Block50 (.cons z3Block51 (.cons z3Block52 (.nil)))) 28 490 0x701b001044b019f0402d10400065c01cf040303000801c8010bc70200053f010bc6040befcaeee6e6d6d502fd9baaa08aa90796f193988702d38eb2b940bfb5018a8f068d530b010a032a00041b0105e30404040006570104f5020005270104f40402bd02010700043c01ba04040300041501081b01073201b101000602b501b00100041f010704018001000a770102ff020300050e01fe040203000b3801af01000f1001ed04010300061a010701c9018f040103000608010a3c01054001bc01c9030006400107e401e60400050801d9019d0300053801cd019903000426010e6f011002f401028f01a600820600053101a6018203000531019d7e008204001201a1010801ab010b5d01a4018f0300055d01a201000422011402dd01093301d5018f00820500071001ec018e03000801c301050701dd010005080101dc0402040008440106019601018b020006019501018b00820400120280010c68010a0601083e01061e01776e0200040601706b008204000a56010a4e010407010632019c7b02000c018801050701051a0195790200065e010a6e01019a7b030004450101987a008205000c1e01080201060c010c0e010a30010836010806016c690200040c01061401696700820400061001041401060c01030668670082060004060103060200210101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block54 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 18 508 0x306008004000406010846010f250195010006250194040203001a5a01018f0203000555018e040203000e04980102e3bcd2a1e6abaf12f4b7a9918d913ddeb5c4f58f11e293a5d104fafde704bd8f03c30d03010a27001d01860189010005018601d0f5becae99ccd05848acfbdf49509b08daff79901e7bdabb501f9c98118d7210d08000003a5a0a8f4c4b49f129fd1feb49fab04dab4aebddf05c7cbccf10590a3c501fce5079b1b48000501e0011002f9011202cf011002e5010183040104000a700175040100000ac4e082d7ee8502ee8483f8d504eae69efb1cfe9720ad02af291f0004450123e1d3cad6eec116f4b1e78b8719888add8b13b7faed19b491449d01c9030800001dcebf8d9195d701abc3e3eaefdb0195e5d2ccd101c6c9fbcb31d3870eff01d50942000901b9011001e90134a680d3ffb8c313bd8de6abcd0da29fe5e721b4bdbd1ba2e705e50d091d0005530105f18dce9a92eabd50b6f1fde994890297b1c988a79901ab8de9b0c903bd8cf4cb0e8fc304db09080000068aaeb3d3afb4e707dfe384bdaedf169085c7efb12dfbaa928909e0eeeb1bddb918d71303010a5100062e010c44010dbcf3e7afb4bd15a5e3a098ad0bf6a3879f0590a3c520ff7b09010800001e000818011620010618011014010402010306020026010104110163010005070162040200000306000000000b00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block55 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box) :=
  MK (.cons z3Block54 (.nil)) 22 535 0xa310108e50404b302010700045801b204030300050701f1010005490169f00434fb050005180134f8040404000a01b80107f30403fd02010700044301f9040300000306000505890105b704010400101b0104c90200066501c801001001f7010b5d01ef0100085d0102f30200061301f2010004130107019601950100060196019401000f0196019d040103000a04960104a1020005080104a002000471010a028101051601d30100060e01071c01c70100161c01053301810100061e010e5201092501ef01000425010801a50102850200050801028402000a3c01051101f7040103000701a101e10100061b01e001000801a101045f01072801e70100061501e60100061501076001d30100061301d20100061301054d01b10100064d01b0040203000a01910177040100005b06000507015a01000a019401083e01043801040201127e0101ab0200061101aa0100085f010199020005080101980200074e018003060283a69ed3eb9ee0f709a1f3b7b1d7adf302a1c09d92c7a5049094cfee9b79b288c36cc5cd78874f0d010a2e000406010e01a1017f01000507017e040203001c018c01770100050701760402000005000a5f016d0401000038b7ba96afb19904abd39fa197bd0dcae1a4ffcf03c9bff1e701b8c285068d27010827000834010d9dd2b6bd94e58717d3efa7d6ecf903da82c9a39501cbfddfb5239dd708c10600002200040201080801030602001f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block56 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box) :=
  MK (.nil) 18 501 0x60601040401062901095501cf0100065501ce0100065501072601b501000702a4018001000443011403c90105210191040103000401011325018f01000625018e040203001a048701018702000508010186040204000c02e1017b040100000ff2ffc19bf0c5f3019cc4f1a9c3ddff109af7fdfb92e3019295f1c2e303a08eede103affca301edfb02f1290d0a33000502e7019eaf8a9b939e8d7ac883a4d1cd35b7fbf5e50af0e481469303c32903081d000b028001cea0b5c9aa948f08a2b18aecbd810f89feae931a8fdf3d9f01ab0901081d000a14010401000901d0010e01cc010a01b00161040103000a029a015b0401000023d9e8b8d0c98b01fa8bb99d9fb103c2eee3c8c701f9a49cbd69908114b5060000068397c5d7d5f6bb1aafeab481c3d106e4dee8b7c13690ed9144a1c30ed903010847000658013becbd808f809539adace9de8f11fc98c3c506cff8df61c306e50901080000518091effe9fd58b01cfcab481cad7ad05c5e8cfe3e1f9059ad9f094bd03f0998beb02f5d69301cf83130d030a00004e000e08011a7d011cd2b4e6d0f3f301c6978c85e0a302c3f3c29ab101f4befdab2a9ec510d51b03082100042c0107b5edb68ead8cc7208df8bba7cbc91a8cf4b6f3f138bde1d1b727ae94991598fd08d3018f0d010a28000806010a0e01040201030602002b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block57 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],79,1⟩ : Box) :=
  MK (.nil) 21 456 0x832010c0189010781040104000b04b901ed0401fb020100030601f604030d000623010843010a530102bd020300051601bc01000601b3010f2601cb0100060e01071801a301000e4801091201ad01000612010a018d01028b02000410010b2601d7040103000b01dd01870100081801061401095701af01000703b00180030603000a01860113018801a7010006018801a60100060188010406011602c901076e019f01000602d90106330123dcbe988eb5e3910be9d8edd2daa30189f1feb69b06c3fb8d048eb315d12901082100040101090a010901ea011401ec010199020300050e0198040203000a01c30101850401000006001201bf017501000501bf01740402000072ebcfdfa4bf53b2aebbd501a2b8b6811f9ebb06e70b0600000c90b5c1baa9a302c0d497b1cb13e8e2ed07b2f305e50b0336000448010ab79ec5b1bda7099798b0dc9f0cc4c5d6b103f1b1af07d8cb08d3490d081e000a6a0120b8dbbbcedd9933a2a89effc95bd4808eb74597d8cd27d58703c30d010800001bacd9f2f998c70bf583cc96cd048da88ff774a1ed19f975063900040601062901030602000c01010613016d01000507016c04020300080f0104070163040100000306000000000b00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block58 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩],103,3⟩ : Box) :=
  MK (.nil) 29 208 0x40e010502e7019c01af00820500052a01b801ad03000a0381011e0181010182760300180180012e78013001ac010814017a73008203060600101e012001c6010a01a401243c0120029c010806010e68010656011001ac01029701b304000d5801b201970300055801b6019900820500074401ad01950300043401164a01040201133601da01aa03000836010526019701910300042601019a019200820600062a010c1801071e01c101a90300081e01060c010c280101ae01a2008203060800040a011a120103060200390101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block59 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 23 483 0x30602000c2601082c0106f501b60400041e011003c001070e01da01920300061501055301927a0200051a01eb018e00820500080201055c019e018d03000503b2019c018c008205000601011602e1010a048501070298019b040103000a01c0010c01010902c101997a00820400057f01970201e3f1d5deb294a108f0ed92e6e1e502b7d89282c301e4d8b59f01f681b1449301951309010a03022a000942019301000802b8010534018b0202c6b78295b6fbc516ae83b3c2b4f901a49fe9aef504d39ded04d0db07c30b010803022500063201093a018902010300061a0101830203000b018d010e02b101080201030602000a6b01018f02000644018e01000444010ce1fabaf5cfa681059796be848a9f02d7dcd6adcd0191debaf933e3cb52f101f72709010a2500040801091f018b0100041f010185020300051201840100060194010a1a010181040104000c01010a01a201126c01019c7d008205000a5d01080183016968020004070101987a0300044e0110018f01770100084201706e00820400061d01766d00820400060f0173010005070172040203000c3201061301716b00820400060d01710100040d010825016d0201000005001031010408016c690082030606000a15016b0401000005000a08010a060103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block60 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨89,1,false⟩],97,2⟩ : Box) :=
  MK (.nil) 25 542 0x801870108c90200054a0108c80404ad020aeebf8df8fcb3ef72e1d09586e703f7b3b1b901e2b8874f8f0106030423000c01ec0104a304029502010700044e019104030300074e01db0100064e01da04018ff7d9f7fda8df0991ccea83ede953ed80d9828108d5c59089019cfdeb3acf1b030803010003066d04042d00083e01028b0200050801028a04020400077301d70100067301d6010004730109018d01c301001032010e2801132201b901000a04a7010c01e4010b4d01af0100094d019d0100064d019c0100064d01092c0189040103000a02b0010b03cc01b501000c01b6010703b801ab0100044b010513019501000613019401000a130101850203000502900184040203000c02bc011857017f01000457010187cde5e2c6ddbd62edb5fb9ce101cff09ceec701e9d1b5c9028bcdf158d539090822000a01ed011003c9011661017b04010300085a0114400177010005070176040203000c02f1016b0401000005001201e801160198011201de0108ca01c70400041e011201ba0105018401ee019c00820500053a01a00180030004080102ab019804000406016d6a0200042c010c3c01087c010c01bc01052601860183030004260101850200041e0110010108140101b3018204000a76010c5c0101a7040104000630010a34010c0a010c22010c50010c14010a2401061401040e010616017e710082030606000c1a010602010306716e008206000e0e010a060103060200090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block61 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 26 443 0x30602000e049f0102cd01c3040004080102de01c804000a04990108c301d804000420011203e701070e01ff01000416010430010602de0101840200040801038901a104000406017e7100820400100495010a03c70167afa2e3aca5e5bf2cf4c5839596c902acf1d0c7fe810cd086b193e101afeaaea935e2ff51bf530d010a2a000b01fc01d3040103000d03950196018a0082030601940900041e011001010902c501d2018900820500071901cd0100061901cc04020300087501077b01c50100061f01c40402030007019001b701000d019001b30100061301b20100041301077d01a90100064901a8010005490193020103000c02da011801a9011001fd01053401bd0100060d01bc0100040d0101b70200062701b601000627010b01ba01ab040103000a150101a7020300051201a604020300066001090193019d04010000018b024597c3838bbe9313b78bdf91eb04c8c893a105c29304a51b06030223001a01bd010c30010f6201b6018803000661010806010638010e55010538018279008204000c1f0101947800820500082f010a2d010a2f01061701018d760082030607000c1c010402010a0e010a060103060200150101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block62 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 25 556 0xc01ce0147b90423e70500051d0123dc04030400081d0107d1020005490107d00403eb02010700042001e804040300062e010531018904018902010600044c0184040303000738018001000b7101b704010300071101d30100061101d20100087b0102830200050801028202001301e001e701000a02af010df4e4c4dbc3cfcd1f9efabbfef8b508e2abc1ab8f01d0d5a3f11395850ac9018f130823000a10010a01fe010d2f01df0100062f01de01000f019b01d901000801c9010f01d501cd0100062101cc0100062101074d01b30100064d010501b4019b01000626019a01000a4b016d01000507016c0100081501052501d50100062501d4040203000663010b028001c70100092101a90100062101a801000f2e019d04010300075901950100060d01940100055901970100063b01960100063b010901b1018d04010300080185010801f1011101f701910100061101900402030006340101890203000575018804020000018ba982acc7afc908c29b8c8ebe930995b2c8e0a3099fc5fd0897810ba10d24000822010f949fcbea98e113d89baebca9719dccab3f83dd01a7a302a929031b00056a010866010e01ae011201a60101830200060f01084201750401030006410107d2daac9199aaa505b7eddcd7e99505dde2e5f4e90599fbcb9106c7ce8b02aae707911b082500061001040c010a42010306020016600101aca5ecf89ed9f10ed9eb8ecea711f8b3c1d105ee979705b3f1290b01081e002e120103060200270101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block63 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨83,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 23 391 0x30648b70400051b0148b604249d0500051b01249b04040400072b01df0100062b01de0401b302010600047b01af040403000621010703de01e90100082d0102d3020300051c01d20100066b01062a010426010b1001970100083e010772018f01000972018001001803ad010b5801fb010008210101d70200067a01d601000f01eb01b301000a37017901000507017801000659010a3201028702000a22010901b401f3040103000b5e01c70100061001094e01ab04010300061501052b01a30100062b01a201000a0190010a01c6010f3101a70100063101a601000631010748019b040103001201c7010715019f01000615019e01000c1501019502030005100194040203000c67010183040104000653016101000507016004020300063e010c5a010c50016f0100047b0101cff6d1eee1cf02e7a4aa84c1028dbc80b50ca4b306a10b0901081b00082c01061001081a010a18010a1201062b01030602000418010801010a2001690100050701680402030004060104090103065f04010500090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block64 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩],83,3⟩ : Box) :=
  MK (.cons z3Block58 (.cons z3Block59 (.cons z3Block60 (.cons z3Block61 (.cons z3Block62 (.cons z3Block63 (.nil))))))) 32 506 0x100187010a610102ac01b1040004080102bc01b40082060006140104c401b00400041e011002c801070e01cd018e0300064c010501fa018a78020004080101ce018a04000437010c01c1010806011001b9010c01b301018c770082030607000750018b0201b8bb93b8c6c1d708ec89e8eabeab06eff9e698b37f9ef8ed22d09501b729032200054b010185025fecdbb6f1cec90be8d8a9adbb57b1baf50baeeb15a71b060301830203200008420101810202c9ada7ecdc92c1788dcdcfb2df03abbfa19343afe3059f130901080320000903c0017d0202000b50011002ba010a0c010e5401018302001003de017d040103000617017b040103000801011001fc010c01de010a02fd010c01da01706b008203066e6b00820a000404010a43011401c0011802a5010a74017f040103000a5901750401000009f3b9bbc6c7bce50181c3e5ee8dcce701b6c4db97fba94bc9e6b4eb04df8aed01a2b3530308000001f4b3c195ade39502f8f4b9a8d2f704b697e9ede7028a94ebc901d6f706a15901084f00060c011001bb01080189010c10010a019b01184d015f040103001a01a90173010005070172040203000631016b020200041b016a04020300040101142201746c02001a5501074101800100060601042f010c19010a11016904010300081801060e016b6800820306060006060103060200250101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block65 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 29 732 0xc5001053801b701c8030004080102c701cd04000a04b80107d701e704000422010a7d011007be01028c01a5008206000801ac010901b401b401870300052b018b770200040801048301aa00820600074401e1040103000d4f01f801a90300054f01f501a80300044f01220389010704c701f30100065701f201000457010b01a501a5019003000501a501a3018f03000801a5011206ce010903d801e904010300091901df0100052301cf010006018501ce040203000902bd01c70401030007039a01bb0401000001a1020109000603f401020102000e14011601d5010a0391010902c1019a018b03000501ea0198018b03000c02b801091301d50100061301d40100041301071b01cd0100061b01cc040203000c019f010502fa01bf0100060d01be0100050d01b90100060d01b80100050d01af01000603c001ae04020300060296019bddc9bce0bde133b6bf8be1d301f0c28f8901a7c6d3039e9103ad0301081e000c0295010c01ca011202d9010c03ba010702d501c0018c03000417010c03ec010602f60173010004080101ea018e04000e03a1010701f001a5025ba0b3e8cf85d3a5028cc3cc8195facd03a8abcdb994bd02f5d3cffba17287c49f06c38703ad1b08032b000701fc010501e7018d7e008204000d028f01a37d008204000406010759019b01000859011402ce010802c801056f01970201e9bee3bceadbf5019ee0c9e1dcdb01e08fb192e910e2c9e90f9dd9270620000646010901a70193040103000d750102e3dec5fab69dbd07a0dfc3829c9107c28b9fc9ad0882c6d2c704a2e4b903f5e902c10d03010a03022900070a0189020103000618010183020300195d010801ad01018f02000615018e040203000a019c01018b0200060d018a0100040d01018502030005100184040203000c16010181040104000c01010c2a010a1c01080c016c01000506016d6902000414010608010824016a6802000a0601686700820400101801080601030603060400190101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block66 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 21 432 0x40201093a01f30100066201091501fb0100061501fa040203000b01ca01e30100061b01e20100061b01072801bb010004280101af0200061101ae0100095b01a30100061d01a204020300077f01a50100067f01052d019b0100062d019a01000a3e011444010754019f01000611019e01000854010195020006430194040203000c56011a02f201051501970402000b02fb01018f0200050801018e040204000408010823017d0402000702d701080201140280010e0288010e01e2016b0401000018d7ccfcbce6a72ccee7a6e8a75a9ce8c5df01a6fac5c74ffda501bfdf02af032500046a01a8d9aca98c9b9f02aeb2cab1dfb30cd1eae5a9d507eadc9dff0184d3b91fdb1b20000445010290e381b4b4cbe302c0b5fd96e1bb08b2a7daf9810af395b1870cb1a6a5049ae701f7290800003597e6c0fddcb732ace8aef5db02df9994b1019af7996caf7b03010843000c5601069d90a3989f81018ecd8e9aa518fe91fd3cafb551bf06993d010800002b80d6cdace6a11e80a3f5a8ef06b397cee76c9b0432000410010e1601040201030602000e0e01042501160101080f01650201000003060700070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block67 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 24 392 0x62b01051201bb0100092e01dd04030300082e0105b7020005080105b602000432010503f801a90100062901a80401df02010600046801d4040403000c019d0102e5020006018601e40100080186010f018201c501000901f7018001001201010b5a01a70100095a01f70100065a01f6040203000d1001c901000610010901900181040103000a620102b9020300051401b801000625010c01a301029d0200046701051301e30100061301e201000a130101bf0200061501be0100061501077d01b50100067d01b401000a018c0110019201132a01b90100060e01071c01ab0100041c010c52010b1201af040103000a4401051301a301000a01b401018f0200050801018e04020400061f0167010005070166040203000410010463010c16011665017701000465010cec988b8692cd0efbc0c6bfbb2afae08138a904000001b0f3a8f1dcfabf02c38a9f8eb3b90297e5bcd1970185d1e5934996a1068b35000b060103060200041a01140101060d016f0401030004060104090103066504010500170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block68 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 25 482 0x97d01a10100060801a0040203000c05b70102f30200061101f2010008110102950200050801029404020400092b01f90100062b01f8040203000b6101e104010300074901e701000b018201d30100065d01d2040203000d019d010d0289011901c101d90100060e01072b01c7040103000a1901052501cd0100062501cc01000625010b5801bb0401030008130101a1020300054501a001000c04a6016f01000a3801140182010a0e010f30018901000830010a0181011c56010183020008550114c0fbd8c8e0ad07abd097f18b0fa9fd82c70583a1914f8f4f061a000c02b201062b01082d011802a6017f040103000c029f011e0299017b01000507017a01000802a9016f010005029a016e0402000001ac8597d9e8b103a2cbfcde8d01d6deb69b42f18163cd02f13d0d03010a00000393eb99b7e1a30189d98188ed53f8e78904829b06990d06000007c5bfafd796850fe4c6e8f7d104968bd5cd2bb4bb0fdd7b03015900056401042a0153d0c08db9c8e901e0c8fa828d9504a498a5ccb704aec8839503f8fc8d07910d010822000812011446010e8dc6ccb0f9d102b5b1a3f0b302d593e4c101898ba10189b502af21030800002000080a011a1c01040201030602002801010411015d01000507015c040203000806010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block69 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],83,2⟩ : Box) :=
  MK (.cons z3Block65 (.cons z3Block66 (.cons z3Block67 (.cons z3Block68 (.nil))))) 28 584 0x73801b10100063801b00402db0400063801d80100041d010604ec010c9f0200051b010c9e0406930500051b01068f040404000601a101058502000501f30105840402cb05000502ac0102c2040404000501f101c0e1aab2e4e6d5d31d8cbef39ed2955bc0b5bee31dd2af8516a1c715b302a9130d030a2300063e0144a79ed581c8f0ad02c9b589a0fbf6d702cbc3eb80e78901ac9b96d2d352ca8bf32cccdf44937b09010a2a00156801f3040103000a01f501092001d90100060e01071201cb01000612010b3201b701000432010804010601b9011a038e010501950183010008210102b3020300055101b2040203000d039001ef0100060186010502a4019101000602a4019004020300060c010c02e70112c10409a302060004390109a0040304000b6401bb047fb3baeaa4edf509aee1f5aa89a71bffc8edb59b08ad9ccce70987d1bf058de13d0b080301000306019d04032e000412010404010306008004000a590104d50401040007018601a901000601a801a801000601a001073a01b10100083a012dd184e8b18380bf15c6eef4afdbd105fed6a791d70283ada4bd49ca935bd929010822000401010b43018d0401030006580113f3b3c69ed9b7f343e6acf4f5ed831dc8c8adb5ed05c9bcd6d50186b4f9019ecf01d10b09010a2700040401061201082b0102810200065e01073b01fb0100063b01fa0100043b010602010608010a2d01080101104a0101e9020300050e01e8040200052801071001c901000a100104080101a904010400040a01040d0175020000030674040209000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block70 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],83,2⟩ : Box) :=
  MK (.nil) 22 448 0x11029701b9040103000703c001a50100061501a4040203000601f0010503ab0187010006039a0186040203000a71011403ff010b048e018301000a01c5017d01000507017c040203000c029b0173040100001bbfa8c8efe2c301b9f4fcecefed75e897bfc92986eb9302e5cb07d33d0323001102f801029f8681c3f5d1f904b7e2edb7ace308a5f6dcaab34df0f7bb4a95e307b549030821000e01011202d7010401001302cb0157020103000e019a01030602000902c901a10100040e0109018801910100065901163c01790100053c01d6c4c9b192dbf90cf5d3eadcced704e8a1d987d91d97cb9129d6b3159d3d031f000501a6011224017101000a2f010501ff01040102000401010f02880180030603000701b3019504010300082a01018d02000611018c010008018e01018102030005018f01800100067d010c4e0105019a0104010000038bc498c7f1bef1039bce9fe6f48301e0f8e8dba92ffac99108dc8d06e929090825000616010802010c37010608011a7c016701000507016604020300040a010a19010190770300042201063001103201060a016d69008204000414010806016967008204000402010a14010a060103060200130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block71 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 24 457 0x55301cf0191008205000a01a3010901b0018b7702000406017401000503df0102b4019900820306080010029401072601c70100060185010937018e01000416010401010d02b201c30186008205000701ba01b90100061501b80100064001072b01870100062b01860100160297010c039d0101b302000601aa01b201000601aa01050801ad04010300053401a30100045f01019f0266fac5cae8fba303d9efa1d1e5c902ae8e93928b0fc3d6f301f4d507b50d0903010a03019d02032a00056201970201aebbf8d8d8f5c105f38588dc9dd334ec83c6c503998fc770b702df0603019502032400061c010183020104001879010a7f010a018f0101a70200061f01a60100061f010b2301a101000523019901000623019801000423010c5b01050d01950100047601018f0200057d01018e02000c7c011234010a018801080c017a01000506017b6f02000660010a01b4010c6601770100070601043c01756d00820400040701730402000b740171020200055101040202000c01010c6a016b6900820400060a01063201081e010a4201080601716b0200040c01062801706a0082030606000a0d016d02010300041101060f016b020103000a0c01080a0103060200070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block72 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 30 453 0x30602a201ac008208000847010a69010501e601c3018d030005018501a30181030004080104f201ba040004290107b7020005080107b604020400083e0106a502000c4a0102cd01b80400044c0102c701b70400044c011e04af010803a101074e01c30100044e010b028801c6019b030005028801c4019a03001001c2010c01d8011202df01050c01b10100060c01050801a1040103000507018701000601ea01860100070f01fb0100060801fa040200060701e90100060d01e801000502b101c101000601f701c001000a01bf0101ad0200050601ab01000702a00108d9c9b4ffb0d9b90fe3c5ede1a4d70ba7f58fb4b964bc83872fc4fd17b1130d08030223000901d1019d0199008205001014011a36010a020104450101b801970082030601b6019600820e000401011601c9010d1d01910100061d019004020300123e010283020005080102820402040010210101ed0200062d01ec04020005250106018a010e6801050d01e3040200041b01d5020200050e01d40402000001b302010900043d0101a102010000019f0201d48fd5eeaa97e70dacecabd2a8f11faf95e4d8a918ae91adeb5c98ab72b13d010803022d00101c011801010604010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block73 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 25 703 0x73d01d301000604a601d20477c5a5aecee99906d5dc96f6d4fd0afdb19ac28107f0b1d693038ac1ff0486fd06fb2108032700053c01e9040403000801aa010c8704068505000526010683040304000a0e0105ef02000432010901bd01bd0401df020100030601de04030d00080287010f01bf01f30100080183011bd2c3aff9ebe0a131ebc5d0d787ff3fcce481efeb1e89e7cfef06bea2ef03bca3049523000829010b96e889a2f2fcd90f9abb92f588af0ae7fba6c9eb05a8fab19301b8cfd937e1090108000025000a03f0010701b801dd01000601a301dc01000601a3010b3c01d10100063c01047a0108080122029901074001b101000d029501fd01000f1001cd010006100109019c018301000c01f501051501c3010007018a0180010004110102d10200061501d001000c01f5010201000601f50102a60200091e01e90100060d01e80100040d0101d50200061101d401000801c20101c30200064401c2010004440129bbb5d5d79d98d305859482938eaf04a5affe8db973f2d5e530a6ff20c129010821000b4b01c70401030009019501b90100066d01b8040203000c01a201083a011a01a401070e01bd01000802cb01052701af01000a5c01086801061901071501b30100061501b20100081501051301a70100061301a601000a13010191020005080101900403000501f601061f01670100043b01060201030602000e0e010801aa011801a601790401000017f6d2dee3f0b337a1bb9abd9d6ac3fa8da315fbcfb70881a9059f1b21000567018eeaddf08fb7a50bd487becaf58f1a96cb9a82870d929baf9f0e9d9aeb35ed3d2000042401029bd2e0f2f4a1ed09c5db87ddd9cd0994caedbe957ca998d338e6f55abf01d1030800002dcb888985848916bcaae0e6b117cdbec88102bb88c140b9750301084000041801140101040701710401030004080100006702000003066604020b00150101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block74 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 17 508 0x60a010b30018d01000830011658011150018704010300062c011097faaae2c9e705eadfdb89a303c5aaf2b903f8c1f104a7b104f31b001102c6010a10011004970101830401000002ba908ce2c0a1ad1fd09283faff0d90bcf2b306d1c0e701fb81290d0108000001abe6d9fdbea3b301f3aaad80b30296f980ed26a6b30400000d8c80b39397890df0fae1b5ef36d6bfb30ebcf901ab130657001001c7011e03aa017f01000507017e040203000a02a70171040100000d8be0b19199ff01a5bfe2baeef501b6bed888f943e8d7ef20e6ff09ed22000561013bb2d9df9cef8d01f69da8abeff901b8d0d8a2c90383b5f3fd7ac9ef01b893028b0908000030c897f3b2f1d316eca4dde6e11bdb928f870d84d7dd04e5ab028b40000501ed0174d1a0cad6db039d8b839ac747ca928926eeeb2f9701db130319001f01d1011a98bcffe2f8d159ebfcd281b102d5d4c7ee8105c9a8faa703b389d50294fb05e5130d030a00000381ac8dcbdff7950bf298ade781cf0bcdd29fb5bb1781ad929d0ecdeec709a7f102f10d0b010a00007cda9a80bff5d70396e8ade09f01c9c0c0b326eeeb14f10168000514010c4a01083a010a3e010a2c0120c899ebde94fb32b1adf8abe52dc2f4aaa72af4c6bb0eb08107d30b01081e000a24010402011618010424011a01010411015f01000507015e040200000306000000000b00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block75 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],93,1⟩ : Box) :=
  MK (.nil) 18 511 0x30600800400101a010529019f040103000421011b6001990100063901980100066001060e010a0498010804960113270193010006270192040203001c03fd01018d0200050801018c0200080483017d01000503f4017c0402000029eb88b1c2e9d739e7f0fcf7c95798b7a9d52d84a1a124a8cf089d20000501d60105b880e8cf91f5b30d86b9d4cfeadf0fb6b5dbb504cfaa9503d8db01b70b1e00063401083a010a2c0105fec1d3d7e49d18b5ce86eff325d49bebe10da5e4cf02e5cb09db13011d0005028801081601060282011001fe016d040100006187d3feb08b0da6d889891582d5b909a6a90c18000760010bc2feebc5def936d0c6ad9ffb71d1bfb0db6ec099cd019afcad77990c830d0b010a00000693a1d3f2e9cb02ead08bcfc701a3afe1a11af48f02b50b3c00054701028fb9d7cfe8a904a499c6adf909d3cdefdd029c94d7018cef130901081d000a710116ccdeab89b9ef099db2bdc08f079a99de8d06efe499058b990791031c0004200101e0cba1d8c2ed02d0a18bac8f06f08fbba713c6d4b907f3ef15b30b0108000045eae7d6b9a7d901cec88bade38746ae95bbe50f95a8b114b2ef0cef7b1b083f001241010627010db8cc99f6bf8f08b7ba86fbe50bd3b0e5c505d297a7779902a90d0b081d00060c01040601060401042a0120010104110167010005070166040200000306000000000b00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block76 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],83,2⟩ : Box) :=
  MK (.cons z3Block71 (.cons z3Block72 (.cons z3Block73 (.cons z3Block74 (.cons z3Block75 (.nil)))))) 28 744 0x61d0112a902030005049501a804099d04000604950194040403000803e1010eeb02000535010eea0407b902010700041a01b50100060493010c3b010623010701000902aa0106e7020300051201e601000a4f01070397019f0100100489010516019d040103000e01010503a00183040103000705a701bf01000601ba01be040203000d7101bd01000f03ef01a904010300100192010502f801d301000449010903eb01810401c10204b1f1a99accafd702e186f2b0c9dd03e0a08a998904d5d0dcd702b588c302e19101b70b03010a032d000501f301094901cd01000903c401a50100060d01a40100040d0102af0200061301ae01000a7d01028d02000603a4018c01000629010602eb010b3d0197040103000703f701fb0100064101fa01000e01d501160594010701f8018101000d03e901e901000603a501e8040203000d01e301bf040103000a20017d040103000611015d04010000050012049f0106ad04039902010700040801960100041a010a01bd0112ed0409bd0500051b0109b60403040006730105f1020005210105f00402fb02010700046601f804040300040f01041501041d0104b3020005080104b2040204000a1c010f7901e701000433010b040180030603000b028401a90100066d01a8040203000b02cc01c901000f1001fd01000410010b4b019504010300083701071401cb040103000869010901f2019301000801ab0102a70203000501f5010701c20104120109018601dd0401030006300102efedcbbaafc7ed089ea6a68799b11cb19a9f9ae909a1ae93f502d1e4a351c702f1210d010a26000801e301123601074401e50100061101e4010008110101d10200063301d0040203001601ab01051501d504010300061501051301c50100061301c401000a220101a7020005080101a60200080f0173010005070172040203000c4a0103e402b104000414010c2e0102b801d0040004080102c901d5008206000818010888028600820600040a010a0e01080c0106040103060200110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block77 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 19 531 0x40401081f010b01d001b101000601d001b001000701d001800306030620beb69b9a92d0a565b6b2ced7ef9d01c4b7eca7f7a970a2f2908d0199eabaad13968f0fdd510b010a0000419085ece4a3d7e501bdfe9890b4cdd930e9ebd180a91bb889dbad0ad6eff368af3d035300050496012001010c0c01053f01a70100065d010610010835010c4b011603d00101a10200065b01a004020300062801152c019f0401030006038b010c06011202fd0105110199010006038001042a01051e010186040204001402d401750200000306740402000001878880e59aed02c5cae9aedf07888eeb8d0aa7c3e114b2ef0c8321010800001293e2aeb6ad951a96fce9deb95cfe838389029ff7bd9f04e5ab04810d030800000db1be97f1e39f30e4eaf69ac901dc80fefb8571b3e5d56aadf701bf85089d0b03010a00000bd4c09bde9d811f85f9969cb337979f95a945e7f5975cc893018acb290b08000004d6a4f58bd0c91a88c5f1e08d11cfdcceb917a2d1dd1bd7ad06e513010801b0000c01900133c38988ae8bb70184dfdaad87f7648384a6b949e4b59102c5e17506000024bcedc6fba5f3778bcd8fa89101bffbad92c922d994c907b5ed130600001ee9f58bd3c8e927bf85cfbead298cc4a4f71cd8a39d1790d305e50d0b08000037b6839fecbf1bfc91a0ff0ba6d3d9048fc70cbf0b0901087400040a010a1a01030602001401010407016d040100000306000000000b00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block78 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box) :=
  MK (.cons z3Block77 (.nil)) 26 876 0x2000c02d9010855010ea302000e04af010c85040104000a03a2010c018901051901e101001007e201089902000508010898040204000a01c60104e302000b01b801890100066001880401c502050005018b01c40404030008019b0105039301bd04610204000472015e04030300040f010815010a9102000508010a9002000a0291010a01d30107a1040104000701bb01f7010006018101f60403c3fcdedbb989e9489adfb59ea9db08f4b1fe88a2c30fb9b1b3f7a1098df2bd9d05afb0b302b98d02a927090a030100030601fb040438000601b50107069d01a10100060e01076f01e304010300091301f30100061301f20100061301056001c10100066001c001000660010a6f0102da8b949df0e7f907c5caf1bcfdc90aabe6c5c9e105dabc989343d6c951c705c701082300105401051701db01000601a501094c01d101000611010901ba0102a70200063b01a601000801ba010601b6010804c70116049801071501b10100061501b001000c01c8010201000601a0010201000c01a001d90100061101d801000946018901000622018804020300060f016301000a03d40106350101e50200061301e401000b5a01d10100061101d00100041101051501b70100061501b601000736018001000432010193020006210192040203001201010513018f01000613018e01000a1301018702000508010186040200000307000902a1017b04010000128decfca7c4cffb55c8b6d1f2aca521cecbef9da30fceacbe8301c0bee113c525000501ae010bc095f4a58b9e8d21d7a4cbfc9c890be3bae488ed0689cecdaf0280e38b449361092200042601e6b183ddf490bb36bebbadfac6eb1fecb387c9b1129cebe88d0bfef19f05e0b31b21000444010894979ceed391830689b8fae89e9f0394b8adca9702c0e3fbd32292a713c563200004740101d3c3b0e3aafddf0fd1a7f5bac3039d93859b0282ce8101f4d54f0301081e0004660120ddb1f38ae9fb06d7a083f2d901dabbf5ad1f9ebb42f97b1b0b1a000535010d3101d199d7d5bae4c739938482baa5df23f5cac4df8502bbc3d3f301feb79104e6d701d1030824000c1a0104060200081e0108210116260161040103000406010619015b04010300145101040201030638f283b998efa8dd25e4fd8ec2b9832ca3bee4d1cf14d4f2e2e903adf8e10288e309871b03010a29000e0c0103060200210101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block79 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],83,2⟩ : Box) :=
  MK (.nil) 21 403 0x1101f901c701000d01f901af01000801f9010901e7018d01000801f8010e018f010502c0018b01000602c0018a01000421010b01a6018301000a7d017901000501db0178040200000b94f6b9e7b285f11cd0db93e5a0ff1cb6b492b0df0bd1a6f0bf069982db02e3ff05eb03082a000610010a2001067d010a14010401000b02f6011601a1015f01000c29015904010300100187010902a501ab0100060e01070297019904010300066301080f017f01000601f4011a02ab017701000507017601000644010823016d040103001a010107018b01800100087f010195020006110194040203000741018702020005018a01860100040b01730202000501910104020000039da69da0f6ca9f0ff5f9a7afeb9d1781b3e5c6ad02fed4abcd5e93e5018ef97b1308270006230101d9cbf9efb8b9b70294e3b7f8f0f12ef4e5dff90588f4c70791c93d061d00060e010402010e56010a11016b04010300083901060f0101987a0300041201062001060a01726b0200040a010412016e6a02000406016d69008204000c060103060200130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block80 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 22 436 0x75001b70100065001b60477eec8e0bbae910389b38ca8f48708c7d8e9acb30599a2dfb30bd4ecd9018dc50eb30b08032700052e019b04040300085f01089d0200050801089c02000802b80104010006039601049804028d0201000306028c04040e0005019701978d86b5ff8ecec103c0dcae96e9abf7018de0cff3cd8b01d1f7c9e29f3fc1f6f722ecf719812103010a00002c00061d010d029e01b10100060801b001000a1901072d01830100060801820100090182018001000414010b5701d90100040e0109350197040103000d018e01df01000b01da018b01000637018a0402030008018901071401f101000614010c01a101020100055501051301ff0100061301fe01000a130101d30200062101d201000621010b1f01c504010300050701d50100066f01d40100066f01093a01cb0100060e01072c01bb0100062c010a0601041601174e01bf01000612010b3c01b101000a20010199020300052901980100045601082d016b04010300122601061201018304010400040a01202b017f01000507017e0100063501040601243c01770100050701760100080f016b01000507016a04020000030607001f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block81 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 20 451 0x801bb0104ad02000425010b2701dd0100065201dc01000c04fe0102cb02000814010b6301f101000801b001072a01fb0100061101fa0100082a0101e30200061901e201000619010646010501c801e901000601c801e80402000005000d3b01d30100061001092b01b1040103000a7d01770100071e018001000a3e010b220195040103000c02e3011324018f040103000802cf01142e010535018904010300060601060c0112019c010d019601850100050801018402000802d3017701000502c40176040200000ccea2b5f289db48f1c0f0c1b55e91e98e95038ebfb70189b5751f000501b60137a5f9b19bc88f4cc1bdddc3992687d387cf08d680fb15819f0d9b090108000029fb828cf2e8ff01fe90e2dea6ff068dd8969cb907c5f1a1fb0b8cc6b90191a965090843000875011001a10101ffabf0ebf6bb6e85fde3c329a8dbcd03d4f50fa52906000005c9e6aaa1fcdf2b9781f1cebd11be92e6e312bcf59538d4e74deb3d0b03010a0000338cf8b5dcf8a128ee86e9a3f367d18ed4d15a87cfef5ce4b5049503010800005b000a1e010e22010818010a08010a0e010402010306020026010104110163010005070162040203000806010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block82 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],89,2⟩ : Box) :=
  MK (.cons z3Block80 (.cons z3Block81 (.nil))) 27 448 0x61b01099b0200053201099a0404d10500063201cd040403000904a801e6f10473bb0500051b0173b804030400065101080100067701089e04049d02010700041a018f040403000412010818010a01910104d50200041c0107040180030603000d01d901f90401030006110102f90200061301f801000a1301029902000601c6019804020300081901019f02000602e3019e0402030008260109019801a701d20300062e0107e8029404000424011802cd01056a01aa01ae00820500053201c8018f0300053201ac0184008205000a0189010a02e7011101de01d601a00300054501d3019f03001245010c5d01050701c3010005080102c20402000006000b019901c6019b0300057301c4019a008205000a0101100294010c01e2010a350107018e018f7902000501a10170008203000a34010a2c01062601061a01052601c701860300055e01c30185008205000c35010a02010306018702050005320186040203000e01010e0e010a6e010840010181720300040701018071008205000832017c7002000406017b0100051801083c01726c0200080a017a6f0200061401061001061e01760100090a01756d0082030606000c0a0103060200110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block83 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨83,1,false⟩],97,1⟩ : Box) :=
  MK (.nil) 18 527 0x404010417010701ac01ab0100065501aa01000702960180030603001a04bb01052b01a1040103000408010a03e3011301c1019b01000601c1019a01000501c10189e1d68eb5bfa907f383bf90cea905ab8ecee1b74efeab8d018eb38b2fdd1e00052001029a80a6e1b0a5ef0280c9ea8bc08d7791fa839f03808ec11e9551131c000602d001056a01c690c0fb8ec68b03e1b882ecf887039786a9b0eb0185e3f29914e4eb15d1530108000030f6f8b79693c70cac8d99e2a10bd1b6c4dd04d0b2ab01918d04a527094000070286010e0188011402d201019502000611019401000802d001018302000502c0010182040200003185ef94ce95a704b1b7ddb5e8f706d5f597afeb0586b983e102ede5dd03c4f10efd2903010a000007a3efc087cd94e503bafabd8996d5028fa4b6c6c540ae8e8512decd3d0d034d000578010c01d2010a019a0171040100006d85ede287a94cafd8909703ac919dcd01d2c0c301f9131c00053f010ddbb5fbc0e88518cbc78296d50ee5c3ebf104b4a9ff01fe810699290d08000008f7e69aeaa8bb27caf0ebd58d50b09a98e503f7d4ab02e2b9530901083d000a5c0110b4cd8ecefb7089c395f901c995fcf901cbe0e701fe810b896309081c00040601063001082e01042001041e01069bbc9dabaac301f1ec90f9bb0b97d8ef02c5e101ab011700050401041a011001010411016b01000507016a040200000306000000000b00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block84 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box) :=
  MK (.nil) 23 526 0x61801060195010e0191010504b801d10406ed02010600041101e8010008018f01069d0200050801069c02000b029301cd010006038c01cc0401e902010600041001e60404000005000b028c01cb0406d599f6ae99f3018092c29ff58d058ee9ac83871096bfb5af28edca973af6d30ac979080327000425016504030300085501044f010c018c010b9d0405cf050005180105ce040304000a470104ed0402b702010700041701b6040303000601ad01074101ed0100064101ec040203000c260109039501810100060e01072d01cb0100124e0102d9020300051201d801000425010c02da0102ad0401040009018401ed0100067101ec01000d01f4018f0100081801061401093201bd01000702f001800100085a011201a1010f4a01b3040103000801e70107018301b10100061301b00100061301057001ab0100067001aa040203000606010e01a901076001a9010004600102e7e5f0ab9185e312caafa289f2bd1eac8caabab50b9597a8d703afbea103ee9d01d50308250004040106660116760101a3020300050e01a2040203000a3901018d0200060194010d87f18acaafcb8d11cc8e9ef8afcd1dfe85fbbead13b9a3e4ab049990eb07b5ed1e952713010a000029000816010a1401040201030602000646010c01010e17017b01000517017a040203000801010613017301000507017204020300080f01040701670401000003060700050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block85 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],79,2⟩ : Box) :=
  MK (.cons z3Block79 (.cons z3Block82 (.cons z3Block83 (.cons z3Block84 (.nil))))) 22 593 0x62a01076501e30200030006058f0102010007068501c50100061501c401000803f001050395019b0100063f019a040203000602d8011801b9010b05a3019701000a059101018f02000602d7018e01000f03dc01810401000010f984b6bac5e89f019e9caadec8d9a301d9a3cdb0cfd902a28cfabbd502dbd4c6fb56e59b25bd032d0005250107e78dcaa2a9d4c73ed7afb1a599d730e4a7d6c3993c99efb516d0bb0ac94f1b20000b6e0104010007038c010e640108019f011401ab01650100080299015f01000501a8015e01000501ee01c0a38ac4f3af059cc9d7c9e90aa3b68dd90dcfe78d0df29106991b1b000847011e53010cbeff89fdf9f8950fda8ef2ac95910bf2ba9ec7a902c8d2c8f10288b0f714af390b0823000404010801db010c0a010e038d010c6d010502db01a9fb02000602da01a9fa0455830500051d0154fd0200041d010601960135b5020005270135b4041ae905000576011ada02000601ab010e1b0108fd020005080108fc02000c01ca010a01da01055701d301000801c601049b0200050801049a0200041301077901e90100067901e8040203000d01b401b5046103000535015a040303000413010c3401068302000508010682020008460103c5020300051201c40401e302010600046601e2040403000614010b4001ab0100044001040201062c0102b90200061101b8040203000629010295020300051801940100044b010704018001000a2201029d0200081201091001ff01000a2a01051101cf0100081a010185020300040a0101840402000006000407016104010000030607000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block86 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],115,1⟩ : Box) :=
  MK (.nil) 18 470 0x3060200051a01eb040103000645010641010b1801db040103000801ab010d01b501d70100065d01052501cf0100062501ce0100072501800100093801cd04010300091701cb0100061701ca01000617010902f401c301000602f401c20402000502ec01075801a501000603c5011fc6b7e484a1a08f029a80a6e1b0a5ef100007770104ecd1d286ad02e1aef8ff08cf98e70caed507b50d0903010c1900040c010801e3011502ed01910100046e010790f887ff97809f2f80fda589c19d41faa692d1f721cca1a0890faaede1108fff09e31b03010a000006959d99938d96d303d79195a5878102c2fff4cc8b21a5d3ab0683d1059f3d48000642010a10011101ff018b0401000012df85e6cd9bf92dbd96f0cfb315cdf2c48d26efbcc712a4e30cef3903220005250162cda09fc7958f01d195dce1c79d03b4dfb0a0f501cd82e69d4390f302df0d1f000e019201060601042801030655eeb18bcef0f524e8b68ca5971393e4879501d3b6d30bf9011b00070c01185e010187020300055f01860402000008a2958bd1f2f329f1bdc8eca54fb1b9bcdd02cd8ea34deb1b06000002c4cdb4ddb88138bde1d1b710c7e2b118f68117b11b0301083a00040601061a011601010408010181040100000306000000000c00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block87 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box) :=
  MK (.cons z3Block86 (.nil)) 21 524 0x2000c4e01228304110400063401118102000b1a01043e01e90403b702010600043c01b4040303000d01a301810401830400051a0101800200041a010a01dd010daf0406d9020100030606d704030e000411010b1b01c70100061b01c60100122c0104fd020300052901fc01000411010501b701f7010006029101f6040203000a65010a2201049502000c120105018801b301000a2a01054601b70100081a0101a9020006018201a80402030006110173040103000e03af015701000829010a2501020100066001020100056001091201f501000a1201075001b70100070180018001000801d00110028901051301b30100061301b201000a130101a7020300051001a6040203000c01cd010195040104001001c10179010005070178040203000a01f0010a0194017104010300062601055401040100000281ccb287e5816580d7b3b125c4fbeb4ae5970fdd01061b000667012af8f3eab1b8c30398ee95d590f311f2dca8adff2deeb6bed97dc8d3d531a0a501acff01db03010a28000601850104330169c6f3b7a4a2a7ab06c6fee0a7e591eb0598daf2c1eaad09a3deffa79d0184aca2fd25918f02df030829000a60011e58015301000558015201000458012cffb9dd98e4e901c4edf7bbf9f503cd85d4dad72199909b18ecd10d0b010800002100040201030602000c0a01041c0100000200141d015702000003065604020900130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block88 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],83,2⟩ : Box) :=
  MK (.nil) 23 565 0x4040104250107019801ef0100062301ee040203000b058401cd040103000b02e701a10100066201a001000a02e70132a3daaba1c8acd501deddadc88588e30192cad4cfadaf4ecd8cc69318cea9813acf21030825000406012203eb010513019d01000613019c01000413010701cc019301000601cc019201000f03dc01850100046e01040100053b0101deb3c0bac98ad113e3ecbccae6fb0e9dcaeba5d503be9cbccf3e8ebf449301d1130d030a25000c60010a02b6010c1c011c03ac0167010008019801610100053e01600402000f04b0010801e40116029801083f0101c90200061101c80100041101051501b10100061501b0040203000a029d01018f02000601ea018e0100044501160191010910018b040103000d01c6018301000a01c6017901000501a40178040200000ba5f387bcbde49f018bd2c8c3e5d3a507c280da919af710e0a3c9a2ef0ed8ca8bcb079f81c303b3fb07d303010a33000a1a01121e010a01cc011401ce01040602000a22011e0101062f0101b7020300051001b6040200055801095b01a90100060e01074d019701000730018001000869017d0100041f011601c001076601083d016d020200040b016c0402030008280101ae018004000406016d6900820400080201041201146201060a017e700200040a01040e01796e00820306786e00820a00040901750401030006370173040100006f023aefc1e8bfb6fd02eea1eed4b8b1508af1ebab078692b703caf7430d0b08030227000a01010a060103060200130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block89 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 26 570 0x55701e20198008205000a01af01097d01987d02000503e8018a01000603ef01e801a80082030607000e01fc010505aa01870100050801028604020400063001076a01ac019200820500124a010904ea01ed04010300083e01070c01a10100060284010802aa012002b7010803f20101e50200060d01e40100050d01db0100060d01da0100051c01cb0100060801ca01000702e201c50100060d01c40100057f01b90100067201b801000602c601075d019d020200070181011c01bc010e0487010a888eb9afb6b8df07cfceacfbe3c702b8c4a2eda96c82edfd6bcc973acf0b010821000401010501fa01d10100060d01d00100040d0101c90200064f01c8040203000d2201bb01000601ca010b019201b501000f1001ab040103000d01db019304010000018f07000678018e01001201b401163b01082d010c0701052a0190770082040012019a010d019c018a75020005019c0189750082018906000608018804020300060b01740082030007430185040103000866010183020300067701040b017d0100050b017c0100040b017b0202000419017a040203000e01010933018072008204000608010606010801a4010e018001067001071401847300820400090d0106540101827200820500044d0102e9ec81f3bbdf9702fe8dc0d5d08b01b7f69cded532dec5e715ea8b0190b30ac90d03010a25000618017f01000405017b0100040501770100040501750201000005000e0c010a2001060e010a1e01040201040a01080801060c0103066867008206001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block90 : CB (⟨[⟨3,6,false⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 31 412 0x416010602da010634010491040104000c029c01028501ab00820306028001aa0c001002a0010c01f0010836010b029801f30100092c01e50100060801e4010007029c01bd010006029501bc04020300090c01ff0100060c01050801e704010300050701c301000601e601c20100041901050801f9040200063d01db01000602ac01da040200042801d50211a5a89e9dd6efeb15d1c4fbd0938f0185c4e0a9ef0bc5d7af05a1d504a53903080302000001c329000702b401b7020103001410011014011a02b0010a020104510101ee01a60082030601eb01a500820e001001010618010a3101051d01950402000601a00180010004130102f9020300052601f8040203001626010d1c01cb04010300060601040e01030602000d1001b9040103000c018301029d0401000001e30800060801e204020300053601c9020184acbf84c7a2e54b97e9d0cdc305949dd29d4ea7c50cef09060301c70203000001c50201270006420101b30201040004380101a90202b3aad7e6fefdc30be1e9fda5ef6f88b8e926a1d53d9f1b0603021e00181a0103060200190101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block91 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 18 709 0x306008003066c91eeadd0b8ad1be68cf48bbf03e2e5a9a503878faf27b301f70b010823000a04a5011320019304010300180101050196018d0401030007028601c1b4af9dbc9302fcca9d99f74dd8eced1789e102f10b0917000d01de01d7c2eba8f3a8d30f97efc68bfae304f0dad4dff704e1fcc58b01fa87dd3db11f0005280102a3a583bbc9e3b55bf8b7d3d7f501a1b8afd6f505ee9797048fc712a127090820000804e2011501a3018901000601a3018801000501a301bcb196efa5e38b159195a9878f0fdcbffebb03ab99a101edad630b1b0004480102f7dcc2c9a68ad902ef8f958a87f30384d4d1d19702ef91d9c301cb838d3acf630908000032bc989cf9d3cb49a1b9ebc9fb6b88d5d2c50185f2e0ab01ab98e94deb0183010846000c01ed0124048f0101830203000502c10182040203000601ac0175020000030674040200000881d2afa2f9891b9be7b4d68b38bdc0a18d22a3cba301a7a302f1292700041e0121aacbcaa9feb32cf2fc98b4e70aadab96e50898c9d134ef7b190005019a0116eeeb86f3aad5648fe2ebbcab07f191e98b0488e9c351bf01ab091b00047b01568384dcd38e912ce98c81dd932084f984c713e3feb731e5f315bb018f130d030a00004eb6e8f8d4b7d34aabbcebc8df4189c7f3b90bfbc49f04c8d92706000040001c028e012e88f7a3af98bb2d85a0c985db27f7c2c1e70bf0ebd70184a129030108000005f1fca9b6acf49d24bcc2fbf780ed45fcdc9f89d757bbc2dfd52ef197ab2fbcf327b343134400042901058fd1ce8594ede91af6c09dc0a9e7168cbaeb9f9f20e183afa510a195b111ee8909874309010a270004350101e5f09a8fcf9ed910b7cade9ac8ad08b9d28f8d9905b0e79ed1039edfd101d6f708ed0b09010a27000e44011dc7d8edc3bf8b2c928fd3d706868d9301bf852114000a14010c2801182c010602010426010c08011618010306030604002b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block92 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],97,2⟩ : Box) :=
  MK (.cons z3Block89 (.cons z3Block90 (.cons z3Block91 (.nil)))) 27 597 0xa04dc0108ab04049d02010700045e01950100041a010a01f701409304208f0500051b01208904030400061b0107c50203000504bd01c40403e7040005059b0103e204040400085f0105a1040104000a4301092601f30100061101f2010008110104db0200061501da01000c630104b902030005018301b80100043d010b04018001000a04f0011b04cc01e50100063c01e4010009019001ed0100066401ec0100087f01075e019104010300090180019d0100065c019c010004410108018201050c0193040103000802f90104b502000612010b029901c904010300072c01c30100062c01c204020300070292019d04010300075601ff0100062401fe010008110102870203000501f0018601000b01ac01ed0100062101ec040203000802db01086001077801f50100061101f4010008780101df0200066701de01000467010501e501800306030611a9e7b2cb84bcbd11b4cda7e9a4cb078eee96c6f1018efbb9f903b6850c8327090827000a16011001010701a901e304010300061501051301d10100061301d00402030008360101af02030005018101ae0402030006230177020200040d01760402030006010105019a01a502be008205000a3401053a019e01d9030004080102ad01de0082060008180107aa02b700820600060a010c22010c018001029a01b304000416010406010a780101c80193040004080101b6018c0400043201058401d10082060004140163b50401040006420113f30409fd020100030609f9040300001000040201030604af01d000820306049c01ce008210001a01010c040108060103060200090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block93 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨89,1,false⟩],97,1⟩ : Box) :=
  MK (.nil) 19 606 0x508018001000402010a52011502d301a30200000400040a010402020006028e0101a297a8da8bdb02e294f89ea33a9feab750c2cf63cd02f1031900060199010c08011201ef01050288019b01000504dd01cfe18af4e5b0e502f4e1b1e89ce502caa0cdc0b101f389979101e0eb8f01a6bb290b220005270103888da18cf3abf70682b7d8e0ba9b03e092feec8f02f6fdc6fb5b85b155c301d10d22000502980134d5ebce93a8a501bae1d1f488d947d58590bf4dc3f2e130fdc763091c0006540107018401fecb92dab2b38b0adcecf5f3aedb02c494d3c89b3ececcf73f83dd019ca701ab1308000001ac8981ff89dad303a9a6c486fa9108e2f587e7a1028af7c19d01dbc2e301a4a9019701084900050e010902c2011002e5011c02db0101950200061101940402030006019f01018302000514010182040204000a02a30173020000030672040200007ce892fb9ae13dc3a3bcc948a6c99120a2af0a870906000010919ea2fbace11afd98c48ca52f95bffbb11f81839510aad71e9501b71303010a00000d9980b8c2c4c337a9e0cbd68736d594ecdf52a2a4bf1ba2e72489018f1308000005ebef8098aef3148ffae7c38108e4a9f2dd01aaf3d32c8b018f0d030800000186000a3e011ff3f78cffbf18b795ffd908fddcfd0191cf06e70b06000001bc92fca08df77387bec2f10196d4a5a715828b348d2e000853010a670154a9fdf3998cfb049aa0d1a8e573aef6813f83dd38a91b06180008520131fffcbed1dbc101c6b293a497ed0fd983bbe10fb795f108f99707d31301081f00040401042001030602001a01010407016b040100000306000000000b00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block94 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 22 536 0x67e0110d10200051b0110d00408ad0500051b0108a804040400062e0105d30200051d0105d20402ef02010700046b01e90404000005000602810104af020005080104ae040204000702b701c5010006028e01c404020300071001dd0100061001091c018d01000c01bf010802b0010704c001a50100082f0102e7020300051e01e60100085101084d010d1201f5040103000e03d80102c30200061001095201f90401030007029501950100066e019404020300064101063d0106ed91b1abd6d3ff02c4aa96e2e3c734c1aa9ba506868d930393a7271c000763010f7701c5010004770104040103060080000006001701f001bb0100066701ba01000867010ae8e9c8f781b903a1ddd7bac32efee6b10fe4ff0fdd0b090119000501ab010626011801a101051d01b101000a0290010b2f01b10100062f01b0040203000c0281010601ed01135a01a90100061101a8040203000635010193020006490192040203000601b30108c0b5d3d8d9c51186faf7cf9b19f896b2bf0edb91830aa5951b95431c00046c0118019f010183020300044f0101820402000003aef3eac6b6ef8309b395dcc0b1df0adf9dffe5930595c9a2f9019df3b33d9f0901080000029a88ceebdee1b705acde84aae9d750cedafde916a9fab70de1e712ed290b084b00040a010a12011235017d0100063501040c0104060106200103060200160101080f017501000a0f0104070169040100000306000000000b00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block95 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],113,1⟩ : Box) :=
  MK (.nil) 21 719 0x404010801f3010e90aef7a0b9c7e703f1eed68489b701e9b9c9c6b707d3e8bd0383ef069943010821000801da01041b01155301e10100065301e0010008019d01060199011cebfbb5abd6a3a523cfa489e2b0e320e7f9c19e9b1df5fadbe313f8ae970c8cad1ff701f709260006039001114a01d30100064a01d2040203000868011cf7ebb5bca0fb36d782b0dd9710aaa2aca7098cb0d140b101f72903081d000c0181010f04be01c7010006019301c6010007019301800100151a01c5040103000803dd010f4a01c30100064a010adfdac7a5e3851de6f7d495870db6c9ab910d82828101ff9505c70600001e000806011d3101bb01000804c80101a102000603ab01a00402000503a3011901c3018d0401000004a89df483e3aceb1f94a2f3b9cc971e90dcffe39504a4eec5b3018acbe90181a57b0b2800047701a7f1c7a8f49e8b0fc6ddf6dfa4e306d484f9e7ed02809bfec901c2e6ff25d3290308000001beffb7cde8c0b1038cb6d8808bdd01e0dbf5a2ef02def4eba901a7c6d30184a101f70d0b010a4b000902840199b5cbc787e8c706bba6f8e3b0d702daf8e6bbbd50f1fbb914cfd9059f210d082000041e011a02d3010501c801870401000036e99ab7d6f5a70289eed0f0bde161dcafa3c917f5d0e105ab9d02df0600002fa2aeb081f6cf018cf9baf0bcc303f1e09c9d9d04c4c7a9cf63ffcf75db018f1b080000228dcb9e86f68124b288a2f4ed13b9b5908d03b2c8ed01e0c702df0b6400041a0140faa686f6b52f86c695ef428691852b90831ff7210d010818000e1e01040c010e0e012001840101830203000467010182040200000c8bfe8db0cedd1586eca6a8eb18d3b3abb55b85b175db3906000008d3bfa48485b72086dd91cd9d60f58cc1a979a2e5fd01cfaf01f71b03080000038ee9aeafddc907dae1d1f8f106f3a0e5ff0490b7b730e1511301085d000a260103060200061e011a01010407017d040100000306000000000b00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block96 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box) :=
  MK (.cons z3Block95 (.nil)) 30 621 0xa05bf011201000602dc0112a20409930201070004480191040403000c02b10105e90402f50500051c0102f404030400040b010503cc01f501000602a501f4047f0300051c017a040403000804ed0109ff020005330109fe04058102010700041201ff04040300061201097401ed01000a019601054f018b0100064f018a04020300107f010590ae84e4d1ced30289e59bc3808d3fbbf2afe70ed5f9b506ecb308d33903082000060a010e02fd0104e5020300050e01e40100065501071401d701000614010c03c00104b50200060e01073701c9010008019f010a72010b039201e3010006029301e20100083e010903b5019101000a01d801054a01a501000801c80101a302000601a701a20100040b017101000507017001000c019c0157010005070156040203000629010a25010297020005080102960200046e01091201e901000a1201075e01b10100075e01800100047b010292cac7bae0b8954ab5a68cf4ad41b0d8aded1af794c709c0cf04a51301081f000c01c2010f01c801ad020200051001ac040203000d1001a1040103000408010801930101910401040008190177010005070176040203000601b4011201e7016f01000507016e04020300062c016702020004240166040200000196f3b3ccff9d40b89afebb018596edf36cc4a301acff531303082000061f0108d0d08fdaeed7028ac0eff09b02ceb09b9967b59b76f3791800044e011d71010197dc9e9681910ebbd8e2becf368fa3d4e7019db2a4e502e5d09702a4b9059f210d010a24000837010435010402010306288d9ea2f4efbe950ae4ca83c6cec5048a97b48fdb5287cfad05b8cf02f120000d0e0103060200210101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block97 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box) :=
  MK (.nil) 19 568 0x83e010713018501000601980184040203000a05a10102b30401040006150104400101d90200065a01d80100045a01060401008003060185c8f78198e6d5089185e5eba88904dae8fccdff05c7b9d9a30191e9a102a90301082700105201051301d104010300091301c10100061301c0040203000903e401ab0100062f01aa040203000a76011672010503b501870100057f010186020005018d01fba4cb94aeb29d0691fbe683cfb305a58eb9818d039bc0f1af02b7f7950189b501f70108000040a6c8aefb879f48f880a7d7bf5a99cadfe12792fb8521aac50af5290b0844000c038f012203df017d01000507017c040203000630017301000501c60172040200000282a1d78acaf911a2abc8f3a742fdb8c1c7018aa9adc94189932ab51322000802f8011e86eebdd8d1e32291dcd6e2db41aba3c7fd10acf8f112e3a703c30d0b081e001602d8010802be0123c8f7b8b7cd84a901eab7b494f3a8bb15e0a3d69db510fbe9d8b70c8a8de30a9f9302df01082600140101200290015902020004280158040200000c9cfdc5bab28f3384a9b1d18328fab4fa9d32b4b0a915ea8b469303fb010824000801b60116b8d9c4f5fbb10daff683ebc510edd6d38909d896bf61c349031a0004320110400101efccf9efd9dde512b7939ca4b8b91efdc7dc83049aaf890190bb02f11b010820000c1e010654010a1e01164e010836015d04010000208fc9979391fb3cd9bfcca2970aa2fa8db5029f90fd01c8eb130d03082200061001040201080801030602001f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block98 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],145,1⟩ : Box) :=
  MK (.nil) 16 474 0x306020004270106a3a784a396a904aaf2dbffb701e8da9ddd4cbd8915bb510301081b000c01bc011d01cc01a50401000008a3eb9084e0c99b05aca7c4f6d3a72f97cde2f51fbcdea341bea10ff97b0b08000007b5fd8fc1ccbb9906c4b0a9c9f48524aee5d38709f1b89501c19303ad0b4500044a0106b3baa992dfa7a12cdbee88c39dd704c980f6cea301cbba87cd2eef8f2ab3511303010a000001ecdeccfff5d8bf09c3aa9a90e0bb05f4ced981910590eb8de761af85779929010800004a000c02f2011802ea01184a01062c0143dd84abf692816884ec86c6c77eab8afeef21c885cd28df8132a50d031d000d0185011701ce019d040100003addabc7bcbc8340859cf3a3f30494ef86c301f48fd3779905910d20000468012fd9f3f3a8e085049c8ef681ab8b0b9e8f97bcb106d984c1e303c2ccb73fd7130d0800007099be99dec101aff8d5aed346edb6bf138ba540b101f71b0b3d0005018701084b011cb29afef9d0dd06cfa98497d903c994b7a104b7a1c54deb291303081c0006250158a3c398fccccb03809eb6a9ffc74598b9b1f30289fdf915bb3d061b00080a011048010a2c0101970401000044fbe8ff9dd314c9f8c4ff03c7c5af5fe5630d0301081c000a0c0106080106060103060200170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block99 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],95,1⟩ : Box) :=
  MK (.cons z3Block98 (.nil)) 24 478 0x612010846010db302000e03d10108e7020005080108e604020400063d0100000200051101ed0100081f010c9702000508010c9602000c01bc010ac102000c03fc0106db02001001ae0107d90200061501d8040203000a01ed0107bb020005080107ba02000672010a01e40105a902000803ae0107038201a30401d302010600040e01d1040303000b039401c30407e5fbdecfbcd510ae8c85bff924dec3bbc13186ead3459da30289ff02a90b09010a036102032800040b010501ad01ad01000601ad01ac01000601ad01077601a301000801b3010a01af011a83abced1d8ade502a4efb5c8d0b0d503abb4abb99cdf12fdb4d1cf039883f55fe501db0925000522016e84e9f18dc38722d283ffb8e106958c86b103d7e1db01e0c703c30301081e001601010529018b0100043d010602010601a00110019c0102810200050801028002000449010f1c01f90100081c010618010d7101f70100077101800100084b0101f50200060d01f40100040d0101f30200066601f2010004660155b184feb6cbf10892ff90d1c1a103818ecfa4f5018599c28928df813c89510b03010a2300061c0103060200140101070e01e70100082a01050d01bf0100041c0101910200050801019004020400080f010407017f040100000306000000000b00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block100 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],73,2⟩ : Box) :=
  MK (.cons z3Block88 (.cons z3Block92 (.cons z3Block93 (.cons z3Block94 (.cons z3Block96 (.cons z3Block97 (.cons z3Block99 (.nil)))))))) 28 544 0x40101081d0118dd0200051d0118dc040caf05000565010cae040404000902fe01c701000602fe01c60406b5c38bf692f124b19bfd96cf09e0d8c49f09bbda9904c3b902a92709080321000501e301a304040300040d015f01000547015e01000604a7010801b00105019801b9fd045cff05000533015cfe040304000601e3010c01df010c03ab0116c30200052b0116c2040ba705000563010ba1040404000a02a90107cb02000a038e01048302000601c501820413efe5d7dcb8d102f7a897b7cdcd0bfccbc0c29b01f7b0c0d31cd5e918d739090803240004190102810404040008019c010501b201d5046b03000521016a0100043d010821010386a902040005150186a80401c39d06000601bd01c394040404000408010801a20140f70420bd05000501a20120bb02000801a20109a1020005080109a002000801ce010e01ca01075401e70100065401e6010008110104a3020005080104a202000613010501b801ed010006018501ec01000b01b801b701000601b801b6046102030500104701069302000508010692020008018801051201c90401e5020100030601e404030d00081401091801ad0100041801060201030602000b2f01bb0100082f01029702000633019601000433010704018001000c58010515019f01000c420102810200050801028004020400082d0101d10200061101d004020300061a010185020300040a010184040200000600040701610401000003060700170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block101 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box) :=
  MK (.nil) 22 656 0x83e01071301c9020200053901c8040203000a06930102db04010400061501041b0101ed0200065d01ec040200000500060401008002001003c1011047010d3d01e30100061001092d01cf0100062d01054d01b70100064d01b60461020305001003d5010533018d040103001003a3011802800101830200050801018204020400060199017901000502bd01780402000059bfebc2c89cf50c97a6eef7cff94392e99be7f123d688cdfb019cb3f501a1d3018f2700041d013de6b38286828931af87ce9e891fcfbbf2a52dab8d12cb4703190004710135cdeac4a180f356c7d3b1a2c711b49ad4db03e8d0c501c5c902eb0d0b0800002fc7e7e79bb2850284daf3a6d6ef049a8cc6c7f5068ce7958b01bded9365c103c3130d030a45000c320119e0b4ba969ef720ffc9a182d522aba1c8ef06f1b7ff0be38b02f14301081e000612010a01c3010802f7010406030604001401b101180396016101000611010a0385015b040103000a0601084501125d016701000569016601000469011eda9e9fc3bdb135dfd5d1eeb35bfadef8950987d1bf01afed03ad1301081e000812010e10010601ca010e01b8011601f301610200000306600402000001e0ebb1abb4c902b6dde49edb03cff0eab1039288bb03e9b715d1630b08000043f7ccf187cee707b4f9e1e39b08cae6849906fec6bd06cbd70ed91b0308000039cedffed5ecfb018ef0c088f4e12891bbbdfb099ac0f703e39102f1090108000031a0e9a8b9a78503fada9fee8b8905c5b3eff5fd13959dcfff1cf5ccd10df58d01d50b090190000e3f0106390103060ecef7fdd3a2a9d94187a3f7fcb9db7cf6a8c9b38d01d6a7cba1af01d0b58f9d44ec8f01fe8101f903010a2d00040801081801100101060b0103064d04010500050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block102 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩],135,1⟩ : Box) :=
  MK (.nil) 19 512 0x30602000404010e4501054101ab0100064101aa01000a01c101093f01a301000612010b71019304010300061b010a17010291020300051201900100076f0180030603000744018d01000644012beaedb6adc6fde501ad96fdb4c8eabb7ba7b5edf29f43e89ae2c904ef87bb02c9fd03c3130d030a28001401f001028b02000601f0010b4601ff0100061101fe01000803ff0101cf0200063501ce0100063501080a010801ba011703b901b101000602c901b004020300066b010b7d01af0100047d0107d6e6c58dfbccd50e858ea6d2c1b71ee9849da8ab0bb6ca98af0affd39d0780b50bdf1303010a000006fee4fff087baab24f5debfd8fcd343ead98dc3a9019bfd809f8d06a4a48f09dda1059f134e000d019501081401182c01040a010408011c01ef0105018c01a7040100001984f6b1b9c2c5569afe8180bb1efef3cd8108e9bc8b059aab06e72000051d0112a99ec0e39a8b05f5f3c1d9dd01d98c87b35c868759c1130301081b000406010a018a0105c5e2d396f2ad0bfa91a4cbf75ce9c4b1149aa70987470b01081a000a6201137001a10100067001a0010004700104cd9dca86a98f11f3afb0e38909b6fd85930ac0bfa112839511af1b0b08000012dcc28dd5ff1dabccb5a130c8c7df13a58939090600003700080c01042701030602001a0101041301019902000508010198040200000306000000000c00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block103 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩],67,3⟩ : Box) :=
  MK (.cons z3Block64 (.cons z3Block69 (.cons z3Block70 (.cons z3Block76 (.cons z3Block78 (.cons z3Block85 (.cons z3Block87 (.cons z3Block100 (.cons z3Block101 (.cons z3Block102 (.nil))))))))))) 30 501 0xa02860102f5020005530102f40401bf0500067501ba040403000a04f2010fb30407df02010700044301d90100065d010804c10109fd02000433010b04018001000815010bdb02000508010bda02000452010c04a101079702000a01ee010502ac01f30401fb02010600041101f904030300076101d30100061501d2046b0201000306690404000001870f00064c018601000c019f0163010005380162040203000801011801a7010511019b0100087301018d0200060199018c040203000e7001770100053c01760100043c0101c4ec87dfa8b4ad07eefed2c292a903d6f9d9cf970198fcd4ff01e9dfb302e3ff0883010825000c24016f01000507016e040203000c01f1016701000a01e2011202ab010a01d70108018f01018b0203000501cc018a040203000615017f01000507017e0402000512010c01e3016d0202000430016c0402000003d6d8f5b2d79be70ec1c8b185859f32b8ff82cacf0c8ed2edd30c9be0d911a19912e33d21030a2c000623010283d78ca28bbc811ddd9dedcafd06b6f7d3f504a5e4ab7389390901081d000610010601ae010c0180011c7c016501000e21015f0401030009360180010004080101810200060f010820017b040103000a5d0171040100000500043e010a10010a0c01163a010c18017d70008204000602010812010a0601030602002b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z3Block104 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩],61,4⟩ : Box) :=
  MK (.cons z3Block26 (.cons z3Block38 (.cons z3Block48 (.cons z3Block49 (.cons z3Block53 (.cons z3Block55 (.cons z3Block56 (.cons z3Block57 (.cons z3Block103 (.nil)))))))))) 25 164 0x40101054901060bb103000508010bb00200041f0107040180030603000801860107f1020005080107f004030005190106500104d504010400040b0105420183010005530103820416c9cecfd9edb96b82f4ddb3bb01b4bccadccb01d78fd1bd028cff8f028fbd05912103010a03012a00041001c10404030004080104010104160101bb046102010003065d04030c00040d014f02000003064e040209001f0101000100 (by decide +kernel)

theorem target_z3_closed : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩],61,4⟩ : Box) := z3Block104


end OddWeirdSubproblems
open OddWeirdSubproblems
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
  change rawFangClosedBelow [(3, 3, false), (11, 1, false), (13, 1, false), (19, 1, false), (41, 1, false)] 61 4 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp target_z3_closed
