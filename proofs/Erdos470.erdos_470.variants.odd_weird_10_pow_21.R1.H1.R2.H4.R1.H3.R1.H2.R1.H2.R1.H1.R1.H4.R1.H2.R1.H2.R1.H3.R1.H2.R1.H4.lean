import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

section
namespace OddWeirdSubproblems

open Finset

/-- Multiplication by a new prime gives an affine equation for the excess over twice the number. -/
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

/-- A core subset sum may be extended by one multiple of the new prime to
represent the excess of the squarefree extension. -/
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

/-- A certified interval of core subset sums excludes all supported prime extensions. -/
theorem squarefreePseudoperfectOfInterval {m q s h a b : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.divisors, ∑ d ∈ t, d = x)
    (hlo : a + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  obtain ⟨t, ht, hsum⟩ := hcover (s - (2 * m - s + h) * q) (by omega) (by omega)
  exact squarefreePseudoperfectOfSubset hq hfresh hs hdef hh ht (by omega)

/-- A fresh divisor extends a covered interval whenever its two translates touch. -/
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

/-- Complementing within the divisor set reflects an interval of covered sums. -/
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

/-- A proper-divisor interval may be shifted by the core before adjoining the prime. -/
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
end

section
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

theorem tailUpper_nonneg {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 ≤ tailUpper p r := by
  induction r generalizing p with
  | zero => simp [tailUpper]
  | succ r ih => exact mul_nonneg (limitingIndex_nonneg hp) (ih (by omega))

theorem tailUpper_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) (r : ℕ) :
    tailUpper q r ≤ tailUpper p r := by
  induction r generalizing p q with
  | zero => simp [tailUpper]
  | succ r ih =>
    exact mul_le_mul (limitingIndex_antitone hp hpq) (ih (by omega) (by omega))
      (tailUpper_nonneg (show 1 < q + 2 by omega) r) (limitingIndex_nonneg hp)

theorem tail_prod_upper {p : ℕ} {xs : Coordinates} (hp : 1 < p) (h : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ tailUpper p xs.length := by
  induction xs generalizing p with
  | nil => simp [tailUpper]
  | cons x xs ih =>
    rcases x with ⟨q, e⟩
    obtain ⟨hpq, _, hq, _, _, ht⟩ := h
    simp only [List.map_cons, List.prod_cons, List.length_cons, tailUpper]
    exact mul_le_mul ((index_le_limitingIndex hq.one_lt).trans (limitingIndex_antitone hp hpq))
      ((ih (show 1 < q + 2 by omega) ht).trans
        (tailUpper_antitone (show 1 < p + 2 by omega) (by omega) xs.length))
      (coordinate_prod_nonneg xs) (limitingIndex_nonneg hp)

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
end

section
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

theorem tailUpper_eq {p : ℕ} (hp : 1 < p) (r : ℕ) :
    tailUpper p r = (tailNum p r : ℚ) / (tailDen p r : ℚ) := by
  induction r generalizing p with
  | zero => simp [tailUpper, tailNum, tailDen]
  | succ r ih =>
    simp only [tailUpper, tailNum, tailDen, Nat.cast_mul, limitingIndex]
    rw [ih (by omega), div_mul_div_comm, Nat.cast_sub (show 1 ≤ p by omega)]
    simp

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

theorem tail_den_pos {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 < tailDen p r := by
  induction r generalizing p with
  | zero => simp [tailDen]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

theorem close_of_upper_le_two {b : Box} (hnext : 1 < b.next) (hbound : b.upper ≤ 2) :
    b.Closed := by
  intro xs ys ⟨hxs, hys, hylen⟩ hvalid hw _
  have hprod :
      ((xs ++ ys).map fun x => index x.1 x.2).prod ≤ b.upper := by
    rw [List.map_append, List.prod_append, Box.upper, ← hylen]
    have h := slot_prod_upper hxs
    exact mul_le_mul h (tail_prod_upper hnext hys) (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans h)
  rw [coordinate_index_eq, divisorSum_eq hvalid, ← Nat.abundancyIndex] at hprod
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (hprod.trans hbound)

theorem close_of_upperNum_le {b : Box} (hnext : 1 < b.next)
    (hbound : b.upperNum ≤ 2 * b.upperDen) : b.Closed := by
  intro xs ys hmatch hcoord hw hprim
  have hslot (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hfit⟩ := exists_fit_of_mem hmatch.1 hs
    rw [hfit.2.1]
    exact hfit.1.one_lt
  have hden : 0 < b.upperDen := Nat.mul_pos (slot_den_pos hslot) (tail_den_pos hnext _)
  have h : b.upper ≤ 2 := by
    rw [Box.upper, slot_upper_eq hslot, tailUpper_eq hnext, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (b.upperNum : ℚ) / (b.upperDen : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast hbound
  exact close_of_upper_le_two hnext h xs ys hmatch hcoord hw hprim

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

theorem close_split_slot {b : Box} {i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).Closed)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).Closed) :
    b.Closed := by
  intro xs ys ⟨hf₂, ht, hr⟩ hp hw hprim
  rcases forall₂_slot_split hf₂ hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hp hw hprim
  · exact h₂ xs ys ⟨h, ht, hr⟩ hp hw hprim

theorem close_split_next {ss : List Slot} {p r : ℕ} (hodd : Odd p)
    (hskip : (⟨ss, p + 2, r + 1⟩ : Box).Closed)
    (htake : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    change p ≤ q at hpq
    by_cases heq : q = p
    · subst q
      have hfit : Slot.Fits ⟨p, 1, false⟩ (p, e) :=
        ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by
        simp [List.append_assoc]
      rw [eq] at hcoord hw hprim
      exact htake hq (xs ++ [(p, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hw hprim
    · have hlt : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hqodd
        omega
      exact hskip xs ((q, e) :: ys) ⟨hx, ⟨hlt, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hcoord hw hprim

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
end

section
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

/-- Verify that each next divisor touches the current interval, then extend. -/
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

theorem cover_of_verified_divisor_interval {n a b : ℕ} {ds ws : List ℕ}
    (hnodup : (ds ++ ws).Nodup)
    (hdiv : ∀ d ∈ ds ++ ws, d ∣ n ∧ d < n)
    (hbit : bitIntervalOk ds a b = true)
    (hgrow : growIntervalOk a b ws = true) :
    Covered n.properDivisors a (b + ws.sum) := by
  have hnd := (List.nodup_append.mp hnodup).1
  have hc := cover_of_growIntervalOk hnodup (cover_of_bitIntervalOk hnd hbit) hgrow
  intro x hlo hhi
  obtain ⟨t, ht, hs⟩ := hc x hlo hhi
  exact ⟨t, fun d hd => Nat.mem_properDivisors.mpr (hdiv d (List.mem_toFinset.mp (ht hd))), hs⟩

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

theorem cover_of_validated_bits {n a b : ℕ} {ds : List ℕ}
    (hd : divisorListOk n ds = true) (hb : bitIntervalOk ds a b = true) :
    Covered n.properDivisors a b :=
  cover_mono (divisorListOk_sound hd).2 (cover_of_bitIntervalOk (divisorListOk_sound hd).1 hb)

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

theorem cover_reflected_bits {n a b : ℕ} {small ds : List ℕ}
    (hd : divisorListOk n ds = true) (hsmall : small.toFinset ⊆ ds.toFinset)
    (hs : small.Nodup) (hb : bitIntervalOk small a b = true)
    (hab : a ≤ b) (hb' : b ≤ ds.sum) :
    Covered n.properDivisors (ds.sum - b) (ds.sum - a) := by
  obtain ⟨hnd, hsub⟩ := divisorListOk_sound hd
  have hc := cover_mono hsmall (cover_of_bitIntervalOk hs hb)
  rw [← sum_toFinset_of_nodup hnd] at hb' ⊢
  exact cover_mono hsub (subsetSumIntervalReflect hc hab hb')

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

/-- Each weight is at most `G` plus the sum of the preceding weights. -/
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

/-- Append fresh weights in order to a covered central interval. The budget
allows each weight to exceed its preceding weights' sum by at most `G`. -/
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

/-- Raise the exponent of `p` by appending the scaled proper divisors of `u`,
then the old full number `m`. The two budget tests express the first interval
lift with additive inequalities over naturals. -/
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

/-- If the first interval lift succeeds with a positive lower endpoint, the
same ordered cofactor divisors and budget tests certify all higher exponents. -/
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
end

section
namespace OddWeirdSubproblems

open Finset

/-- Each proper divisor is at most `g` plus the sum of the smaller proper divisors. -/
def GapUpTo (n g : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ g + ∑ x ∈ n.properDivisors.filter (· < d), x

instance (n g : ℕ) : Decidable (GapUpTo n g) := by
  unfold GapUpTo
  infer_instance

/-- Multiplying by any prime propagates the proper-divisor gap bound,
including when the prime already divides the core. -/
theorem GapUpTo.mul_prime {u q g : ℕ} (hg : GapUpTo u g) (hu : 0 < u) (hq : q.Prime) :
    GapUpTo (u * q) (max (q * g) (2 * u - ∑ d ∈ u.divisors, d)) := by
  let G := max (q * g) (2 * u - ∑ d ∈ u.divisors, d)
  have hle : q * g ≤ G := le_max_left _ _
  have hult : u < u * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hu
  have hsub : u.properDivisors ⊆ (u * q).properDivisors := by
    intro d hd
    obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdvd.trans (dvd_mul_right u q), hlt.trans hult⟩
  have hsum (d : ℕ) : (∑ x ∈ u.properDivisors.filter (· < d), x) ≤
      ∑ x ∈ (u * q).properDivisors.filter (· < d), x := by
    apply Finset.sum_le_sum_of_subset
    intro x hx
    obtain ⟨hx, hlt⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hsub hx, hlt⟩
  intro d hd
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd
  rcases (Nat.dvd_prime hq).mp hb with hb | hb
  · subst b
    simp only [mul_one]
    have hal := Nat.le_of_dvd hu ha
    by_cases h : a = u
    · subst a
      have hB : 2 * u - ∑ d ∈ u.divisors, d ≤ G := le_max_right _ _
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hB
      have hsumu : u.properDivisors.filter (· < u) = u.properDivisors :=
        Finset.filter_true_of_mem fun d hd => (Nat.mem_properDivisors.mp hd).2
      have hs := hsum u
      rw [hsumu] at hs
      omega
    · have hap : a ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨ha, lt_of_le_of_ne hal h⟩
      exact (hg a hap).trans (Nat.add_le_add ((Nat.le_mul_of_pos_left g hq.pos).trans hle) (hsum a))
  · subst b
    have hap : a ∈ u.properDivisors := Nat.mem_properDivisors.mpr
      ⟨ha, (Nat.mul_lt_mul_right hq.pos).mp hdlt⟩
    rw [mul_comm a q]
    have hscaled : (u.properDivisors.filter (· < a)).image (q * ·) ⊆
        (u * q).properDivisors.filter (· < q * a) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hy, hylt⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyu⟩ := Nat.mem_properDivisors.mp hy
      refine Finset.mem_filter.mpr ⟨?_, Nat.mul_lt_mul_of_pos_left hylt hq.pos⟩
      rw [mul_comm u q]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyu hq.pos⟩
    have hsumScaled := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hscaled
    rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum] at hsumScaled
    exact (Nat.mul_le_mul_left q (hg a hap)).trans (by
      rw [Nat.mul_add]
      exact Nat.add_le_add hle hsumScaled)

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

/-- Sorting the proper divisors gives a duplicate-free increasing list
whose prefix gap is bounded by `g`. -/
theorem GapUpTo.prefixGapBound_sort {n g : ℕ} (hg : GapUpTo n g) :
    PrefixGapBound g n.properDivisors.sort := by
  let ds := n.properDivisors.sort
  have hd : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  apply prefixGapBound_of_sortedLT (Finset.sortedLT_sort n.properDivisors)
  intro d hmem
  rw [← sum_filtered_toFinset_eq_listSum (Finset.sort_nodup _ _) d, hd]
  exact hg d (hd ▸ List.mem_toFinset.mpr hmem)

private theorem le_gap_add_sum_smaller_of_prefixGapBound {ds : List ℕ} {g d : ℕ}
    (hg : PrefixGapBound g ds) (hd : d ∈ ds) :
    d ≤ g + (ds.filter (fun x => decide (x < d))).sum := by
  induction ds generalizing g with
  | nil => simp at hd
  | cons w ds ih =>
    rcases hg with ⟨hw, htail⟩
    by_cases h : w < d
    · have hmem : d ∈ ds := (List.mem_cons.mp hd).resolve_left (by omega)
      simpa [List.filter_cons, h, Nat.add_assoc] using ih htail hmem
    · exact ((Nat.le_of_not_gt h).trans hw).trans (Nat.le_add_right _ _)

/-- A gap certificate in any order, including prime-power layers, bounds
the gap after sorting the same proper divisors. -/
theorem PrefixGapBound.gapUpTo {ds : List ℕ} {n g : ℕ} (hg : PrefixGapBound g ds)
    (hnd : ds.Nodup) (hds : ds.toFinset = n.properDivisors) : GapUpTo n g := by
  intro d hd
  rw [← hds, sum_filtered_toFinset_eq_listSum hnd]
  exact le_gap_add_sum_smaller_of_prefixGapBound hg (List.mem_toFinset.mp (hds.symm ▸ hd))

end OddWeirdSubproblems
end

section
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
end

section
namespace OddWeirdSubproblems

open Finset

/-- Append fresh weights in increasing order. The sum of the fresh weights
smaller than `d` is the extra budget available when inserting `d`. -/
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

/-- A gap bound for the old proper divisors gives a central interval lift
for a prime already present. The divisors of the prime-free cofactor supply
a disjoint budget for the new weights. -/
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
end

section
namespace OddWeirdSubproblems

open Finset

private theorem properDivisorSubsetOfDvd {n m : ℕ} (hm : 0 < m) (h : n ∣ m) :
    n.properDivisors ⊆ m.properDivisors := by
  intro d hd
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdvd.trans h, hdlt.trans_le (Nat.le_of_dvd hm h)⟩

/-- Increasing the exponents of primes already present preserves the
central interval if each prime passes the lift budget at the original core. -/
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
end

section
namespace OddWeirdSubproblems

/-- Saturating at most \(r\) fresh prime factors above \(t\) bounds the
deficiency of the current prefix. -/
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

/-- The bound on the next prime and the accompanying lower bound on the sum
of the proper divisors, written without rational denominators. -/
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

/-- The fresh-prime budget for a deficient prefix, given a saturated upper
bound from its smallest possible new prime. -/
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

/-- The divisor-sum ratio of a fresh cofactor with at most (r) prime
factors is at most the product obtained by saturating each at (t). -/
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

/-- Apply the budget to an actual abundant coprime extension whose fresh
primes are at least (t). -/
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
end

section
namespace OddWeirdSubproblems

open Finset

private def primeLayers (p : ℕ) (full : List ℕ) : ℕ → List ℕ
  | 0 => []
  | e + 1 => primeLayers p full e ++ full.map (p ^ e * ·)

/-- Read the full layers in exponent order, then the final proper-divisor layer. -/
def primePowerProperDivisorList (u p e : ℕ) (ds : List ℕ) : List ℕ :=
  primeLayers p (ds ++ [u]) e ++ ds.map (p ^ e * ·)

/-- The maximum of the first and last full layer bounds and the final proper
layer bound. Here `s` is the sum of all divisors of the cofactor `u`. -/
def layeredGapBound (u p s g : ℕ) : ℕ → ℕ
  | 0 => g
  | e + 1 =>
    let f := max g (2 * u - s)
    max (max f (p ^ e * f - s * ((p ^ e - 1) / (p - 1))))
      (p ^ (e + 1) * g - s * ((p ^ (e + 1) - 1) / (p - 1)))

private theorem mem_primeLayers {p e d : ℕ} {full : List ℕ} :
    d ∈ primeLayers p full e ↔ ∃ j < e, ∃ b ∈ full, d = p ^ j * b := by
  induction e with
  | zero => simp [primeLayers]
  | succ e ih =>
    simp only [primeLayers, List.mem_append, ih, List.mem_map]
    constructor
    · rintro (⟨j, hj, b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact ⟨j, hj.trans (Nat.lt_succ_self _), b, hb, rfl⟩
      · exact ⟨e, Nat.lt_succ_self _, b, hb, rfl⟩
    · rintro ⟨j, hj, b, hb, rfl⟩
      by_cases h : j = e
      · subst j
        exact Or.inr ⟨b, hb, rfl⟩
      · exact Or.inl ⟨j, by omega, b, hb, rfl⟩

private theorem nodup_append_primeLayer {p e : ℕ} {full tail : List ℕ} (hp : 0 < p)
    (hfull : ∀ b ∈ full, ¬ p ∣ b) (hprev : (primeLayers p full e).Nodup) (htail : tail.Nodup) :
    (primeLayers p full e ++ tail.map (p ^ e * ·)).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨hprev, htail.map (mul_right_injective₀ (pow_ne_zero e hp.ne')), ?_⟩
  intro d hd d' hd' heq
  obtain ⟨j, hj, b, hb, rfl⟩ := mem_primeLayers.mp hd
  obtain ⟨b', _, rfl⟩ := List.mem_map.mp hd'
  have hpow : p ^ (j + 1) ∣ p ^ e * b' :=
    (pow_dvd_pow p (Nat.succ_le_of_lt hj)).trans (dvd_mul_right _ _)
  rw [← heq, pow_succ] at hpow
  exact hfull b hb ((Nat.mul_dvd_mul_iff_left (pow_pos hp j)).mp hpow)

/-- The layered list enumerates the proper divisors exactly once. -/
theorem primePowerProperDivisorList_spec {u p e : ℕ} {ds : List ℕ} (hu : 0 < u)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup) (hds : ds.toFinset = u.properDivisors) :
    (primePowerProperDivisorList u p e ds).Nodup ∧
      (primePowerProperDivisorList u p e ds).toFinset = (u * p ^ e).properDivisors := by
  let full := ds ++ [u]
  have hu' : u ∉ ds := fun h => Nat.self_notMem_properDivisors (hds ▸ List.mem_toFinset.mpr h)
  have hfull : full.toFinset = u.divisors := by
    rw [← Nat.insert_self_properDivisors hu.ne', ← hds]
    ext d
    simp [full]
  have hfullNd : full.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hnd, by simp, ?_⟩
    intro b hb c hc hbc
    rw [List.mem_singleton.mp hc] at hbc
    exact hu' (hbc ▸ hb)
  have hfullDvd (b : ℕ) (hb : b ∈ full) : b ∣ u :=
    Nat.dvd_of_mem_divisors (hfull ▸ List.mem_toFinset.mpr hb)
  have hfresh (b : ℕ) (hb : b ∈ full) : ¬ p ∣ b := fun hd => hpu (hd.trans (hfullDvd b hb))
  have hprev (j : ℕ) : (primeLayers p full j).Nodup := by
    induction j with
    | zero => simp [primeLayers]
    | succ j ih => exact nodup_append_primeLayer hp.pos hfresh ih hfullNd
  refine ⟨nodup_append_primeLayer hp.pos hfresh (hprev e) hnd, ?_⟩
  ext d
  change d ∈ (primeLayers p full e ++ ds.map (p ^ e * ·)).toFinset ↔ _
  rw [List.mem_toFinset, List.mem_append, mem_primeLayers, List.mem_map, Nat.mem_properDivisors]
  constructor
  · rintro (⟨j, hj, b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    · have hbu := hfullDvd b hb
      refine ⟨?_, ?_⟩
      · simpa only [mul_comm u (p ^ e)] using mul_dvd_mul (pow_dvd_pow p hj.le) hbu
      · calc
          _ ≤ p ^ j * u := Nat.mul_le_mul_left _ (Nat.le_of_dvd hu hbu)
          _ < p ^ e * u := Nat.mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hp.one_lt hj) hu
          _ = _ := mul_comm _ _
    · obtain ⟨hbu, hlt⟩ := Nat.mem_properDivisors.mp (hds ▸ List.mem_toFinset.mpr hb)
      rw [mul_comm u (p ^ e)]
      exact ⟨mul_dvd_mul_left _ hbu, Nat.mul_lt_mul_of_pos_left hlt (pow_pos hp.pos e)⟩
  · rintro ⟨hdiv, hlt⟩
    obtain ⟨b, q, hbu, hq, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hq
    by_cases hje : j = e
    · subst j
      have hbu' : b ∈ u.properDivisors := Nat.mem_properDivisors.mpr
        ⟨hbu, (Nat.mul_lt_mul_right (pow_pos hp.pos e)).mp hlt⟩
      exact Or.inr ⟨b, List.mem_toFinset.mp (hds.symm ▸ hbu'), mul_comm _ _⟩
    · have hbu' : b ∈ u.divisors := Nat.mem_divisors.mpr ⟨hbu, hu.ne'⟩
      exact Or.inl ⟨j, by omega, b, List.mem_toFinset.mp (hfull.symm ▸ hbu'), mul_comm _ _⟩

private theorem prefixGapBound_mono {G H : ℕ} {ds : List ℕ}
    (h : PrefixGapBound G ds) (hGH : G ≤ H) : PrefixGapBound H ds := by
  induction ds generalizing G H with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, htail⟩ := h
    exact ⟨hd.trans hGH, ih htail (Nat.add_le_add_right hGH d)⟩

private theorem prefixGapBound_append {G : ℕ} {xs ys : List ℕ}
    (hx : PrefixGapBound G xs) (hy : PrefixGapBound (G + xs.sum) ys) :
    PrefixGapBound G (xs ++ ys) := by
  induction xs generalizing G with
  | nil => simpa using hy
  | cons d ds ih =>
    obtain ⟨hd, htail⟩ := hx
    refine ⟨hd, ih htail ?_⟩
    simpa only [List.sum_cons, add_assoc] using hy

private theorem sum_scaledList (v : ℕ) (ds : List ℕ) : (ds.map (v * ·)).sum = v * ds.sum := by
  simpa only [List.map_id, id_eq] using List.sum_map_mul_left ds id v

private theorem sum_primeLayers (p : ℕ) (full : List ℕ) (e : ℕ) :
    (primeLayers p full e).sum = full.sum * ∑ j ∈ range e, p ^ j := by
  induction e with
  | zero => simp [primeLayers]
  | succ e ih =>
    rw [primeLayers, List.sum_append, ih, sum_scaledList, sum_range_succ, Nat.mul_add,
      mul_comm (p ^ e) full.sum]

private theorem prefixGapBound_primeLayers {p H f : ℕ} {full : List ℕ} {e : ℕ}
    (hfull : PrefixGapBound f full)
    (hbound : ∀ j < e, p ^ j * f - full.sum * (∑ i ∈ range j, p ^ i) ≤ H) :
    PrefixGapBound H (primeLayers p full e) := by
  induction e with
  | zero => trivial
  | succ e ih =>
    rw [primeLayers]
    refine prefixGapBound_append (ih (fun j hj => hbound j (hj.trans (Nat.lt_succ_self _)))) ?_
    have hb := hbound e (Nat.lt_succ_self _)
    exact prefixGapBound_mono (hfull.scale (p ^ e)) (by rw [sum_primeLayers]; omega)

/-- Within the full layers the difference is monotone in one direction,
according to which of `s` and `(p - 1) * f` is greater. -/
private theorem layerGap_le_endpoints {p s f e j : ℕ} (hp : 1 ≤ p) (hj : j ≤ e) :
    p ^ j * f - s * (∑ i ∈ range j, p ^ i) ≤
      max f (p ^ e * f - s * (∑ i ∈ range e, p ^ i)) := by
  let F (i : ℕ) := p ^ i * f - s * (∑ k ∈ range i, p ^ k)
  change F j ≤ max f (F e)
  have hF0 : F 0 = f := by simp [F]
  have hF (i : ℕ) : F (i + 1) =
      (p ^ i * f + p ^ i * ((p - 1) * f)) -
        (s * (∑ k ∈ range i, p ^ k) + p ^ i * s) := by
    have hpf : f + (p - 1) * f = p * f := by
      calc
        _ = (1 + (p - 1)) * f := by rw [Nat.add_mul, one_mul]
        _ = _ := by rw [show 1 + (p - 1) = p by omega]
    dsimp only [F]
    rw [sum_range_succ, Nat.mul_add, mul_comm s (p ^ i), ← Nat.mul_add, hpf,
      pow_succ, mul_assoc]
  by_cases h : s ≤ (p - 1) * f
  · have hm : Monotone F := monotone_nat_of_le_succ fun i => by
      have hi := Nat.mul_le_mul_left (p ^ i) h
      rw [hF i]
      unfold F
      omega
    exact (hm hj).trans (le_max_right _ _)
  · have hm : Antitone F := antitone_nat_of_succ_le fun i => by
      have hi := Nat.mul_le_mul_left (p ^ i) (Nat.le_of_not_ge h)
      rw [hF i]
      unfold F
      omega
    have hh := hm (Nat.zero_le j)
    rw [hF0] at hh
    exact hh.trans (le_max_left _ _)

/-- The layered enumeration is duplicate-free, contains exactly the proper
divisors of `u * p ^ e`, and has the endpoint bound computed by `layeredGapBound`. -/
theorem layeredGapBound_sound {u p e g : ℕ} {ds : List ℕ} (hu : 0 < u)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup) (hds : ds.toFinset = u.properDivisors)
    (hgap : PrefixGapBound g ds) :
    let ws := primePowerProperDivisorList u p e ds
    ws.Nodup ∧ ws.toFinset = (u * p ^ e).properDivisors ∧
      PrefixGapBound (layeredGapBound u p (∑ d ∈ u.divisors, d) g e) ws := by
  obtain ⟨hn, hd⟩ := primePowerProperDivisorList_spec (e := e) hu hp hpu hnd hds
  refine ⟨hn, hd, ?_⟩
  cases e with
  | zero => simpa [layeredGapBound, primePowerProperDivisorList, primeLayers] using hgap
  | succ e =>
    let full := ds ++ [u]
    let s := ∑ d ∈ u.divisors, d
    let f := max g (2 * u - s)
    let H := layeredGapBound u p s g (e + 1)
    have hT : ds.sum = ∑ d ∈ u.properDivisors, d := by
      rw [← hds, sum_toFinset_of_nodup hnd]
    have hs : s = ds.sum + u := by
      rw [hT]
      exact Nat.sum_divisors_eq_sum_properDivisors_add_self
    have hfullsum : full.sum = s := by simp [full, hs]
    have hfull : PrefixGapBound f full := by
      apply prefixGapBound_append (prefixGapBound_mono hgap (le_max_left g (2 * u - s)))
      refine ⟨?_, trivial⟩
      have hf : 2 * u - s ≤ f := le_max_right _ _
      omega
    have hends : max f (p ^ e * f - s * (∑ i ∈ range e, p ^ i)) ≤ H := by
      rw [Nat.geomSum_eq hp.two_le]
      exact le_max_left _ _
    have hproperEnd : p ^ (e + 1) * g - s * (∑ i ∈ range (e + 1), p ^ i) ≤ H := by
      rw [Nat.geomSum_eq hp.two_le]
      exact le_max_right _ _
    have hb (j : ℕ) (hj : j < e + 1) : p ^ j * f - full.sum * (∑ i ∈ range j, p ^ i) ≤ H := by
      rw [hfullsum]
      exact (layerGap_le_endpoints hp.one_lt.le (Nat.le_of_lt_succ hj)).trans hends
    change PrefixGapBound H (primeLayers p full (e + 1) ++ ds.map (p ^ (e + 1) * ·))
    apply prefixGapBound_append (prefixGapBound_primeLayers hfull hb)
    exact prefixGapBound_mono (hgap.scale (p ^ (e + 1))) (by rw [sum_primeLayers, hfullsum]; omega)

end OddWeirdSubproblems
end

section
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

def chooseSlot (b : Box) : Option ℕ :=
  ((b.slots.zipIdx.filter (fun (s, _) => !s.fixed)).foldl
    (fun best (s, i) =>
      let key := s.prime ^ (s.exponent + 1)
      if (b.remaining == 0 || key < b.next) && key < best.1
      then (key, some i) else best)
    (b.slots.foldl (fun n s => max n (s.prime ^ (s.exponent + 1) + 1)) 1, none)).2

def replay (witness : ℕ → List ℕ) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if 2 * number b.minimum ≤ divisorSum b.minimum then minimumOk witness b
    else if b.upperNum ≤ 2 * b.upperDen then true
    else match (chooseSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
    | some (i, s) =>
      if s.fixed then false else
      replay witness fuel {b with slots := b.slots.set i {s with fixed := true}} &&
      replay witness fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
    | none =>
      match b.remaining with
      | 0 => false
      | r + 1 =>
        replay witness fuel ⟨b.slots, b.next + 2, r + 1⟩ &&
        if b.next.minFac = b.next then
          replay witness fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
        else true

theorem replay_closes {witness : ℕ → List ℕ} {fuel : ℕ} {b : Box}
    (hlo : 1 < b.next) (hodd : Odd b.next) (h : replay witness fuel b = true) :
    b.Closed := by
  induction fuel generalizing b with
  | zero => simp [replay] at h
  | succ fuel ih =>
    rw [replay] at h
    split at h
    · exact minimumOk_closes ‹_› h
    split at h
    · exact close_of_upperNum_le hlo ‹_›
    split at h
    next i s hs =>
      have hi : b.slots[i]? = some s := by
        have hb := Option.bind_eq_some_iff.mp hs
        obtain ⟨j, _, hj⟩ := hb
        cases hg : b.slots[j]? <;> simp_all
      split at h
      · contradiction
      · have hf : s.fixed = false := by simp_all
        obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
        exact close_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
    next =>
      rcases b with ⟨ss, p, r⟩
      cases r with
      | zero => contradiction
      | succ r =>
        obtain ⟨hskip, htake⟩ := Bool.and_eq_true_iff.mp h
        have hodd' : Odd (p + 2) := by
          obtain ⟨k, hk⟩ := hodd
          exact ⟨k + 1, by dsimp at hk; omega⟩
        have hlo' : 1 < p + 2 := by dsimp at hlo; omega
        apply close_split_next hodd (ih hlo' hodd' hskip)
        intro hp
        exact ih hlo' hodd' (by simpa only [if_pos hp.minFac_eq] using htake)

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

def replayWithCuts (witness : ℕ → List ℕ) (cut : Box → Bool) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if cut b then true
    else if 2 * number b.minimum ≤ divisorSum b.minimum then minimumOk witness b
    else if b.upperNum ≤ 2 * b.upperDen then true
    else match (chooseSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
    | some (i, s) =>
      if s.fixed then false else
      replayWithCuts witness cut fuel {b with slots := b.slots.set i {s with fixed := true}} &&
      replayWithCuts witness cut fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
    | none =>
      match b.remaining with
      | 0 => false
      | r + 1 =>
        replayWithCuts witness cut fuel ⟨b.slots, b.next + 2, r + 1⟩ &&
        if b.next.minFac = b.next then
          replayWithCuts witness cut fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
        else true

theorem replayWithCuts_closes {witness : ℕ → List ℕ} {cut : Box → Bool} {fuel : ℕ} {b : Box}
    (hcut : ∀ box, cut box = true → box.Closed)
    (hlo : 1 < b.next) (hodd : Odd b.next) (h : replayWithCuts witness cut fuel b = true) :
    b.Closed := by
  induction fuel generalizing b with
  | zero => simp [replayWithCuts] at h
  | succ fuel ih =>
    rw [replayWithCuts] at h
    split at h
    · exact hcut b ‹_›
    split at h
    · exact minimumOk_closes ‹_› h
    split at h
    · exact close_of_upperNum_le hlo ‹_›
    split at h
    next i s hs =>
      have hi : b.slots[i]? = some s := by
        obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
        cases hg : b.slots[j]? <;> simp_all
      split at h
      · contradiction
      · have hf : s.fixed = false := by simp_all
        obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
        exact close_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
    next =>
      rcases b with ⟨ss, p, r⟩
      cases r with
      | zero => contradiction
      | succ r =>
        obtain ⟨hskip, htake⟩ := Bool.and_eq_true_iff.mp h
        have hodd' : Odd (p + 2) := by
          obtain ⟨k, hk⟩ := hodd
          exact ⟨k + 1, by dsimp at hk; omega⟩
        have hlo' : 1 < p + 2 := by dsimp at hlo; omega
        apply close_split_next hodd (ih hlo' hodd' hskip)
        intro hp
        exact ih hlo' hodd' (by simpa only [if_pos hp.minFac_eq] using htake)

end OddWeirdSubproblems
end

section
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

def growPrefix (a : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | b, d :: ds =>
    if a + d ≤ b + 1 then d :: growPrefix a (b + d) ds else []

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

def bitWitness : List ℕ → ℕ → List ℕ
  | [], _ => []
  | w :: ws, x =>
    if (subsetBits ws).testBit x then bitWitness ws x
    else w :: bitWitness ws (x - w)

def peelGrowth (a : ℕ) : List ℕ → ℕ → ℕ → List ℕ × ℕ
  | [], _, x => ([], x)
  | w :: ws, b, x =>
    if b - w < x then
      let (ds, y) := peelGrowth a ws (b - w) (x - w)
      (w :: ds, y)
    else peelGrowth a ws (b - w) x

/-- Recover an actual subset from the bitset and translated central interval.
Every proposed subset is checked independently by `witnessOk`. -/
def intervalWitness (ds : List ℕ) (x : ℕ) : Option (List ℕ) :=
  let short := smallPrefix 1024 ds
  let bits := subsetBits short
  if bits.testBit x then some (bitWitness short x)
  else
    let a := effectiveLow bits short.sum
    let b := short.sum - a
    if b < a then none
    else
      let extra := growPrefix a b (ds.drop short.length)
      let high := b + extra.sum
      if a ≤ x && x ≤ high then
        let (ws, y) := peelGrowth a extra.reverse high x
        if bits.testBit y then some (ws ++ bitWitness short y) else none
      else none

def cofactorWitness (fs : Coordinates) (p i target : ℕ) : Option (List ℕ) :=
  let rest := fs.eraseIdx i
  let ds := sortedDivisors rest
  let shifts := [0, p] ++ rest.map (fun t => p * t.1)
  shifts.findSome? (fun w =>
    if w ≤ target then
      (intervalWitness ds (target - w)).map (fun chosen =>
        if w = 0 then chosen else w :: chosen)
    else none)

def hintedWitness (fs : Coordinates) (i h target : ℕ) : Option (List ℕ) := do
  let (p, _) ← fs[i]?
  let scaled := p * h
  if target < scaled then none
  else
    let ds := sortedDivisors (fs.eraseIdx i)
    let chosen ← intervalWitness ds (target - scaled)
    pure (if scaled = 0 then chosen else scaled :: chosen)

def hintedWitnessOk (fs : Coordinates) (i h : ℕ) : Bool :=
  let n := number fs
  let s := divisorSum fs
  match hintedWitness fs i h (s - 2 * n) with
  | some ds => witnessOk n s (sortDivisors 30 ds)
  | none => false

theorem hintedWitnessOk_closes {b : Box} {i h : ℕ}
    (hok : hintedWitnessOk b.minimum i h = true) : b.Closed := by
  unfold hintedWitnessOk at hok
  dsimp only at hok
  split at hok
  · exact witnessOk_closes hok
  · contradiction

def suggestedWitness (fs : Coordinates) (target : ℕ) : Option (List ℕ) :=
  fs.zipIdx.reverse.findSome? (fun ((p, _), i) => cofactorWitness fs p i target)

def automaticWitnessOk (fs : Coordinates) : Bool :=
  let n := number fs
  let s := divisorSum fs
  match suggestedWitness fs (s - 2 * n) with
  | none => false
  | some ds => witnessOk n s (sortDivisors 30 ds)

theorem automaticWitnessOk_closes {b : Box} (h : automaticWitnessOk b.minimum = true) :
    b.Closed := by
  change (match suggestedWitness b.minimum (divisorSum b.minimum - 2 * number b.minimum) with
    | none => false
    | some ds => witnessOk (number b.minimum) (divisorSum b.minimum) (sortDivisors 30 ds)) = true at h
  split at h
  · contradiction
  · exact witnessOk_closes h

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- Compute only divisors that could take part in a small subset sum. -/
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

def largestDivisorSearch : Coordinates → ℕ → ℕ
  | [], B => if B = 0 then 0 else 1
  | (p, e) :: fs, B =>
    if B = 0 then 0
    else if p ^ e * number fs ≤ B then p ^ e * number fs
    else if fs.isEmpty then p ^ cappedExponent p B e
    else
      let lo := cappedExponent p (B / number fs) e
      let hi := cappedExponent p B e
      (List.range (hi + 1 - lo)).foldl (fun best j =>
        let w := p ^ (lo + j)
        max best (w * largestDivisorSearch fs (B / w))) 0

/-- Select a large divisor without forming and sorting the divisor list.
Higher primes lead the exponent search, and a whole feasible tail returns
its product immediately. The returned weights are verified by the caller. -/
def largestDivisorUpTo (fs : Coordinates) (B : ℕ) : ℕ :=
  largestDivisorSearch fs.reverse B

/-- Suggest a small witness by subtracting descending divisors until the
remainder can be represented in the short, computed bitset. -/
def greedyWitness (fs : Coordinates) (seed : List ℕ) (bits : ℕ) :
    ℕ → ℕ → ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, cap, target =>
    if target ≤ seed.sum && bits.testBit target then some (bitWitness seed target)
    else
      let d := largestDivisorUpTo fs (min cap target)
      if d ≤ seed.sum then none
      else
        (greedyWitness fs seed bits fuel (d - 1) (target - d)).map (d :: ·)

def sparseHintedWitness (fs : Coordinates) (slot h target : ℕ) : Option (List ℕ) := do
  let (p, _) ← fs[slot]?
  let rest := fs.eraseIdx slot
  let shift := h * p
  if target < shift then none else
    let ds := sortDivisors 20 (divisorsAtMost rest 1024)
    let seed := smallPrefix 1024 ds
    let target := target - shift
    let chosen ← greedyWitness rest seed (subsetBits seed) 64 (number rest) target
    pure (if shift = 0 then chosen else shift :: chosen)

def sparseHintedWitnessOk (fs : Coordinates) (slot h : ℕ) : Bool :=
  let n := number fs
  let s := divisorSum fs
  match sparseHintedWitness fs slot h (s - 2 * n) with
  | some ds => witnessOk n s (sortDivisors 30 ds)
  | none => false

theorem sparseHintedWitnessOk_closes {b : Box} {slot h : ℕ}
    (hok : sparseHintedWitnessOk b.minimum slot h = true) : b.Closed := by
  unfold sparseHintedWitnessOk at hok
  dsimp only at hok
  split at hok
  · exact witnessOk_closes hok
  · contradiction

/-- Suggest only those adjoining weights needed by a specified interval
endpoint. The additional strict lower bound keeps them above the seed. -/
def sparseGrowth (fs : Coordinates) (low seedMax target : ℕ) :
    ℕ → ℕ → ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, hi, previous =>
    if target ≤ hi then some [] else
      let bound := hi + 1 - low
      let value := largestDivisorUpTo fs (min (number fs - 1) bound)
      if value ≤ seedMax || value ≤ previous then none
      else (sparseGrowth fs low seedMax target fuel (hi + value) value).map (value :: ·)

def sparseIntervalWitness (fs : Coordinates) (target : ℕ) : Option (List ℕ) :=
  let ds := sortDivisors 20 (divisorsAtMost fs 1024)
  let seed := smallPrefix 1024 ds
  let bits := subsetBits seed
  if target ≤ seed.sum && bits.testBit target then some (bitWitness seed target)
  else
    let low := effectiveLow bits seed.sum
    let high := seed.sum - low
    if target < low || high < low then none else do
      let growth ← sparseGrowth fs low (seed.getLast?.getD 0) target 64 high 0
      let (large, rest) := peelGrowth low growth.reverse (high + growth.sum) target
      if bits.testBit rest then some (large ++ bitWitness seed rest) else none

def sparseWitnessHint (fs : Coordinates) (slot h target : ℕ) : Option (List ℕ) := do
  let (p, _) ← fs[slot]?
  let shift := p * h
  if target < shift then none else
    let ds ← sparseIntervalWitness (fs.eraseIdx slot) (target - shift)
    pure (if shift = 0 then ds else shift :: ds)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- Return the largest weight at most the cap and the unexamined tail. -/
def takeLargestWeight (cap : ℕ) : List ℕ → ℕ → ℕ × List ℕ
  | [], best => (best, [])
  | d :: ds, best =>
    if d ≤ cap then takeLargestWeight cap ds d else (best, d :: ds)

def scanGrowth (low target : ℕ) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, high, ds =>
    if target ≤ high then some []
    else
      let (d, rest) := takeLargestWeight (high + 1 - low) ds 0
      if d = 0 then none
      else (scanGrowth low target fuel (high + d) rest).map (d :: ·)

/-- Reuse the sorted divisor list across all growth steps of one interval.
The caller checks the resulting weights and overlap inequalities. -/
def sortedGrowth (fs : Coordinates) (low seedMax target high : ℕ) : Option (List ℕ) :=
  if target ≤ high then some [] else
    let ds := (sortedDivisors fs).dropWhile (· ≤ seedMax)
    scanGrowth low target 96 high (ds.takeWhile (· < number fs))

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

def coordinateGap : Coordinates → ℕ
  | [] => 0
  | (p, e) :: xs => layeredGapBound (number xs) p (divisorSum xs) (coordinateGap xs) e

theorem coprime_coordinateProduct {p : ℕ} {xs : Coordinates} (hp : p.Prime)
    (hv : ∀ x ∈ xs, x.1.Prime) (hf : ∀ x ∈ xs, p ≠ x.1) : p.Coprime (number xs) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  rw [← pow_one p]
  exact Nat.coprime_pow_primes _ _ hp (hv x hx) (hf x hx)

theorem coordinateGap_sound {fs : Coordinates} (hv : PrimeCoordinates fs) :
    ∃ ds : List ℕ, ds.Nodup ∧ ds.toFinset = (number fs).properDivisors ∧
      PrefixGapBound (coordinateGap fs) ds := by
  induction fs with
  | nil => exact ⟨[], by simp [number, PrefixGapBound]⟩
  | cons x xs ih =>
    obtain ⟨p, e⟩ := x
    have htail : PrimeCoordinates xs :=
      ⟨fun x hx => hv.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp hv.2).2⟩
    have hp := hv.1 (p, e) (by simp)
    have hf := hp.coprime_iff_not_dvd.mp (coprime_coordinateProduct hp htail.1
      (fun x hx => Nat.ne_of_lt ((List.pairwise_cons.mp hv.2).1 x hx)))
    obtain ⟨ds, hn, hd, hg⟩ := ih htail
    refine ⟨primePowerProperDivisorList (number xs) p e ds, ?_⟩
    simpa only [coordinateGap, number_cons, mul_comm (p ^ e), ← divisorSum_eq htail] using
      layeredGapBound_sound (e := e) (number_pos htail.1) hp hf hn hd hg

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

/-- A covered interval reaching the midpoint of the full divisor total
extends to its reflection by taking complements. -/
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

private theorem properSum_coordinatePower {rest : Coordinates} {p : ℕ}
    (hv : PrimeCoordinates rest) (hp : p.Prime) (hf : ¬ p ∣ number rest) (e : ℕ) :
    ∑ d ∈ (number rest * p ^ e).properDivisors, d =
      divisorSum rest * powerSum p e - number rest * p ^ e := by
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number rest * p ^ e)
  rw [((hp.coprime_iff_not_dvd.mpr hf).symm.pow_right e).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp, ← powerSum_eq_sum, ← divisorSum_eq hv] at hs
  omega

def liftCoverOk (fs : Coordinates) (p e a : ℕ) (data : CentralCoverData) : Bool :=
  let rest := fs.erase (p, e)
  let u := number rest
  let s := divisorSum rest
  let m := u * p ^ a
  let T := s * powerSum p a - m
  let v := p ^ (a + 1)
  data.ok m T &&
    decide (a ≤ e ∧ 0 < data.low ∧
      v * coordinateGap rest + 2 * data.low ≤ T + 1 ∧
      m + 2 * data.low ≤ T + v * (s - u) + 1)

/-- A small central certificate at one exponent verifies the interval for
the original core. The cofactor gap bound is evaluated arithmetically. -/
theorem liftCoverOk_sound {fs : Coordinates} {p e a : ℕ} {data : CentralCoverData}
    (hv : PrimeCoordinates fs) (hm : (p, e) ∈ fs) (h : liftCoverOk fs p e a data = true) :
    Covered (number fs).properDivisors data.low (divisorSum fs - number fs - data.low) := by
  obtain ⟨hrest, hp, hf, hnum⟩ := erase_coordinate hv hm
  let rest := fs.erase (p, e)
  obtain ⟨ds, hd, hds, hgap⟩ := coordinateGap_sound hrest
  simp only [liftCoverOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have hsum := properSum_coordinatePower hrest hp hf a
  have hcover := CentralCoverData.sound hsum h.1
  have hcofactor : ∑ d ∈ (number rest).properDivisors, d = divisorSum rest - number rest := by
    have ht := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number rest)
    rw [← divisorSum_eq hrest] at ht
    dsimp [rest] at ht ⊢
    omega
  have hraised := cover_raise_coprime_prime_power_add (a := a)
    (number_pos hrest.1) hp hf h.2.2.1 hd hds hgap
    (by rw [hsum]; exact hcover) (by rw [hsum]; exact h.2.2.2.1)
    (by rw [hsum, hcofactor]; exact h.2.2.2.2) (e - a)
  rw [Nat.add_sub_of_le h.2.1, ← hnum] at hraised
  have hT := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number fs)
  rw [← divisorSum_eq hv] at hT
  rw [show divisorSum fs - number fs = ∑ d ∈ (number fs).properDivisors, d by omega]
  exact hraised

end OddWeirdSubproblems
end

section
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

/-- The two initial rational budget tests, cleared of denominators. -/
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

/-- Follow the actual prime-power tail of a primitive abundant completion.
Every unfinished prefix is deficient, which supplies the fresh-prime bound
at each step. The two division-free budget inequalities remain valid as the
prefix grows. -/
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
end

section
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

/-- Append the fresh prime first, then the old full number, then the
remaining scaled proper divisors. The three budgets persist at all powers. -/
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
end

section
/-! Integer budgets for switching between two orders of adjacent divisor layers. -/

namespace OddWeirdSubproblems

/-- Sufficient conditions at the box minimum for either of the two central
interval lifts to apply at every later deficient prefix. -/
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
end

section
namespace OddWeirdSubproblems

/-- A jump covers every possible head prime in the skipped interval. -/
theorem close_jump_next {ss : List Slot} {p stop r : ℕ}
    (hskip : (⟨ss, stop, r + 1⟩ : Box).Closed)
    (htake : ∀ q, p ≤ q → q < stop → q.Prime → Odd q →
      (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    by_cases hqcut : q < stop
    · have hfit : Slot.Fits ⟨q, 1, false⟩ (q, e) :=
        ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (q, e) :: ys = (xs ++ [(q, e)]) ++ ys := by simp [List.append_assoc]
      rw [eq] at hcoord hw hprim
      exact htake q hpq hqcut hq hqodd (xs ++ [(q, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hw hprim
    · exact hskip xs ((q, e) :: ys)
        ⟨hx, ⟨Nat.le_of_not_gt hqcut, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hcoord hw hprim

theorem forall₂_append_singleton {ss : List Slot} {s : Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits (ss ++ [s]) xs) :
    ∃ as x, xs = as ++ [x] ∧ List.Forall₂ Slot.Fits ss as ∧ s.Fits x := by
  induction ss generalizing xs with
  | nil =>
    simp only [List.nil_append, List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at h
    obtain ⟨x, _, hx, rfl, rfl⟩ := h
    exact ⟨[], x, rfl, .nil, hx⟩
  | cons t ss ih =>
    simp only [List.cons_append, List.forall₂_cons_left_iff] at h
    obtain ⟨x, xs, hx, hxs, rfl⟩ := h
    obtain ⟨as, y, rfl, ht, hy⟩ := ih hxs
    exact ⟨x :: as, y, rfl, .cons hx ht, hy⟩

/-- When the fresh prime is small, the minimum with exponent one is already
nondeficient. A pseudoperfect certificate for that minimum closes the entire
box, including all greater exponents of the fresh or old primes. -/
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

/-- If a fresh factor makes the minimum nondeficient while another distinct
prime is still required, every member of the branch has a nondeficient divisor. -/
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

theorem headRange_empty_of_composites {ss : List Slot} {r lo hi : ℕ}
    (h : ((List.range (hi - lo)).all (fun i => decide ((lo + i).minFac ≠ lo + i))) = true) :
    HeadRangeClosed ss r lo hi := by
  intro q hlo hhi hp _
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  have hbad := h (q - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (q - lo) = q by omega] at hbad
  exact (hbad hp.minFac_eq).elim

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

theorem headRange_nondeficient_prefix {ss : List Slot} {r lo hi m s : ℕ}
    (hr : 0 < r) (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hcut : (2 * m - s) * (hi - 1) ≤ s) :
    HeadRangeClosed ss r lo hi := by
  intro q _ hqhi _ _
  apply close_nondeficient_squarefree_prefix hr
  rw [hm, hs, Nat.mul_add, Nat.mul_one]
  have hq : q ≤ hi - 1 := by omega
  have h₁ := (Nat.mul_le_mul_left (2 * m - s) hq).trans hcut
  have h₂ := Nat.mul_le_mul_right q (show 2 * m ≤ 2 * m - s + s by omega)
  rw [Nat.add_mul] at h₂
  omega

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

theorem sigma_after_head (ss : List Slot) (q : ℕ) :
    divisorSum ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
    = divisorSum (ss.map Slot.minimum) * (1 + q) := by
  rw [List.map_append, divisorSum_append]
  simp [divisorSum, powerSum, Slot.minimum]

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
end

section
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

def zeroRun : ℕ → ℕ → ℕ → ℕ
  | 0, _, lo => lo
  | fuel + 1, bits, lo =>
    let mid := lo + 2 ^ fuel
    if bits &&& (2 ^ mid - 1) = 0 then zeroRun fuel bits mid
    else zeroRun fuel bits lo

def bitRunsAux : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | fuel + 1, bits, offset =>
    if bits = 0 then []
    else
      let first := zeroRun 11 bits 0
      let start := bits >>> first
      let mask := 2 ^ (1025 - (offset + first)) - 1
      let missing := mask ^^^ (start &&& mask)
      let count := if missing = 0 then 1025 - (offset + first) else zeroRun 11 missing 0
      let low := offset + first
      let next := low + count
      if count = 0 then []
      else (low, next - 1) :: bitRunsAux fuel (start >>> count) next

def bitRuns (bits size : ℕ) : List (ℕ × ℕ) :=
  bitRunsAux size (bits &&& (2 ^ size - 1)) 0 |>.map (fun (a, b) => (a, min b (size - 1)))

def makeCoverage (fs : Coordinates) : CoreCoverage :=
  let proper := (sortedDivisors fs).dropLast
  let small := smallPrefix 1024 proper
  let bits := subsetBits small
  let a := effectiveLow bits small.sum
  let b := small.sum - a
  let growing := if a ≤ b then growPrefix a b (proper.drop small.length) else []
  ⟨proper, small, growing, a, b, if a ≤ b then [⟨0, a, b + growing.sum⟩] else []⟩

def IntervalSource.endpoints (c : CoreCoverage) (t : IntervalSource) : ℕ × ℕ :=
  if t.kind = 2 then (c.proper.sum - t.high, c.proper.sum - t.low)
  else (t.low, t.high)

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

theorem intervalSource_ok_covers {n : ℕ} {c : CoreCoverage} {t : IntervalSource}
    (h : t.ok n c = true) :
    Covered n.properDivisors (t.endpoints c).1 (t.endpoints c).2 := by
  unfold IntervalSource.ok at h
  by_cases h0 : t.kind = 0
  · simp only [if_pos h0, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [IntervalSource.endpoints, show t.kind ≠ 2 by omega, if_false]
    have hcv := cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2
    intro x hx hy
    exact hcv x (h.2.1.trans hx) (hy.trans h.2.2)
  by_cases h1 : t.kind = 1
  · simp only [if_neg h0, if_pos h1, Bool.and_eq_true] at h
    simpa only [IntervalSource.endpoints, show t.kind ≠ 2 by omega, if_false] using
      (cover_of_validated_bits h.1 h.2)
  by_cases h2 : t.kind = 2
  · simp only [if_neg h0, if_neg h1, if_pos h2, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [IntervalSource.endpoints, if_pos h2]
    apply cover_reflected_bits h.1.1.1.1 _ (tightlySorted_nodup h.1.1.1.2) h.1.2 h.2.1 h.2.2
    intro x hx
    apply List.mem_toFinset.mpr
    have hx' := List.mem_toFinset.mp hx
    rw [h.1.1.2] at hx'
    exact List.mem_of_mem_take hx'
  · simp [h0, h1, h2] at h

structure SweepInterval where
  source : IntervalSource
  multiple : ℕ
  shift : ℕ
  remainUntil : ℕ

def sweepIntervalOk (n s first stop : ℕ) (c : CoreCoverage) (a : SweepInterval) : Bool :=
  let (low, high) := a.source.endpoints c
  let slope := 2 * n - s + a.multiple
  a.source.ok n c &&
  decide (s ≤ 2 * n ∧ (a.multiple = 0 ∨ (a.multiple ∣ n ∧ a.multiple < n)) ∧
    (a.shift = 0 ∨ a.shift = n) ∧
    s ≤ high + a.shift + slope * first ∧ low + a.shift + slope * (stop - 1) ≤ s)

theorem sweepIntervalOk_closes {ss : List Slot} {first stop : ℕ}
    {c : CoreCoverage} {a : SweepInterval}
    (h : sweepIntervalOk (number (ss.map Slot.minimum)) (divisorSum (ss.map Slot.minimum))
      first stop c a = true) : HeadRangeClosed ss 0 first stop := by
  dsimp [sweepIntervalOk] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact headRange_squarefree rfl rfl h.2.1 h.2.2.1 h.2.2.2.1
    (intervalSource_ok_covers h.1) h.2.2.2.2.1 h.2.2.2.2.2

def bestSweepFrom (n s first stop : ℕ) (ss : List Slot)
    (c : CoreCoverage) (sources : List IntervalSource) : Option SweepInterval :=
  ([0, 1] ++ ss.map Slot.prime).foldl (fun best h =>
    sources.foldl (fun best source =>
      let (lo, hi) := IntervalSource.endpoints c source
      let slope := 2 * n - s + h
      [0, n].foldl (fun best shift =>
        let endAt := min stop ((s - (lo + shift)) / slope + 1)
        if first < endAt && lo + shift ≤ s && s ≤ hi + shift + slope * first &&
          (best.map SweepInterval.remainUntil).getD first < endAt
        then some ⟨source, h, shift, endAt⟩
        else best) best) best) none

def bestSweepInterval (n s first stop : ℕ) (ss : List Slot)
    (c : CoreCoverage) : Option SweepInterval :=
  (bestSweepFrom n s first stop ss c c.central).orElse (fun _ =>
    let runs := bitRuns (subsetBits c.small) (c.small.sum + 1)
    let sources := runs.map (fun (l, h) => ⟨1, l, h⟩) ++
      runs.map (fun (l, h) => ⟨2, l, h⟩)
    bestSweepFrom n s first stop ss c sources)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

def minimumAutoOk (fallback : ℕ → List ℕ) (b : Box) : Bool :=
  minimumOk fallback b || automaticWitnessOk b.minimum

theorem minimumAutoOk_closes {fallback : ℕ → List ℕ} {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : minimumAutoOk fallback b = true) : b.Closed := by
  rcases Bool.or_eq_true_iff.mp h with hm | hw
  · exact minimumOk_closes hnondef hm
  · exact automaticWitnessOk_closes hw

def bestDeletionBound (ss : List Slot) (stop : ℕ) : Option (ℕ × ℕ) :=
  let fs := ss.map Slot.minimum
  (List.range ss.length).foldl (fun best i =>
    let ds := decrement fs i
    let z := number ds
    let t := divisorSum ds
    let d := 2 * z - t
    let jump := if d = 0 then stop else min stop (t / d + 1)
    if z < number fs && (best.map Prod.snd).getD 0 < jump then some (i, jump) else best) none

def sweepStep (fallback : ℕ → List ℕ) (ss : List Slot)
    (c : CoreCoverage) (first stop : ℕ) : Option ℕ :=
  let fs := ss.map Slot.minimum
  let n := number fs
  let s := divisorSum fs
  match bestSweepInterval n s first stop ss c with
  | some a =>
    if sweepIntervalOk n s first a.remainUntil c a then some a.remainUntil else none
  | none =>
    if first % 2 = 0 || first.minFac ≠ first then some (first + 1)
    else
      let b : Box := ⟨ss ++ [⟨first, 1, false⟩], first + 2, 0⟩
      if 2 * number b.minimum ≤ divisorSum b.minimum && minimumAutoOk fallback b
      then some (first + 1)
      else none

theorem sweepStep_sound {fallback : ℕ → List ℕ} {ss : List Slot}
    {c : CoreCoverage} {first stop next : ℕ}
    (h : sweepStep fallback ss c first stop = some next) :
    HeadRangeClosed ss 0 first next := by
  unfold sweepStep at h
  dsimp only at h
  split at h
  · next a ha =>
    split at h
    · have eq := Option.some.inj h
      rw [← eq]
      exact sweepIntervalOk_closes ‹_›
    · contradiction
  · split at h
    · next hc =>
      have eq := Option.some.inj h
      rw [← eq]
      apply headRange_single
      intro hp ho
      have hc' : first % 2 = 0 ∨ first.minFac ≠ first := by simpa using hc
      rcases hc' with he | hn
      · obtain ⟨k, hk⟩ := ho
        omega
      · exact (hn hp.minFac_eq).elim
    · split at h
      · next hb =>
        have eq := Option.some.inj h
        rw [← eq]
        apply headRange_single
        intro _ _
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        exact minimumAutoOk_closes hb.1 hb.2
      · contradiction

def sweepReplay (fallback : ℕ → List ℕ) (ss : List Slot) (c : CoreCoverage)
    (stop : ℕ) : ℕ → ℕ → Bool
  | 0, first => decide (stop ≤ first)
  | fuel + 1, first =>
    if stop ≤ first then true
    else match sweepStep fallback ss c first stop with
    | none => false
    | some next => decide (first < next) && sweepReplay fallback ss c stop fuel next

theorem sweepReplay_sound {fallback : ℕ → List ℕ} {ss : List Slot}
    {c : CoreCoverage} {fuel first stop : ℕ}
    (h : sweepReplay fallback ss c stop fuel first = true) :
    HeadRangeClosed ss 0 first stop := by
  induction fuel generalizing first with
  | zero =>
    simp only [sweepReplay, decide_eq_true_eq] at h
    intro q hqlo hqhi
    omega
  | succ fuel ih =>
    rw [sweepReplay] at h
    split at h
    · intro q hqlo hqhi
      omega
    split at h
    · contradiction
    · next next hstep =>
      exact headRange_join (sweepStep_sound hstep) (ih (Bool.and_eq_true_iff.mp h).2)

def closeSweepOk (fallback : ℕ → List ℕ) (ss : List Slot) (fuel first stop : ℕ) : Bool :=
  let fs := ss.map Slot.minimum
  let c := makeCoverage fs
  match bestDeletionBound ss stop with
  | some (i, jump) =>
    if first < jump then
      let ds := decrement fs i
      let z := number ds
      let t := divisorSum ds
      decide (i < ss.length ∧ z < number fs ∧ (2 * z - t) * (jump - 1) ≤ t) &&
        sweepReplay fallback ss c stop fuel jump
    else sweepReplay fallback ss c stop fuel first
  | none => sweepReplay fallback ss c stop fuel first

theorem closeSweepOk_sound {fallback : ℕ → List ℕ} {ss : List Slot}
    {fuel first stop : ℕ} (h : closeSweepOk fallback ss fuel first stop = true) :
    HeadRangeClosed ss 0 first stop := by
  unfold closeSweepOk at h
  dsimp only at h
  split at h
  · next i jump heq =>
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact headRange_join (headRange_decrement_nondeficient h.1.1 rfl rfl h.1.2.1 h.1.2.2)
        (sweepReplay_sound h.2)
    · exact sweepReplay_sound h
  · exact sweepReplay_sound h

end OddWeirdSubproblems
end

section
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

theorem sweep_threshold_closes {ss : List Slot} {p r : ℕ} {fallback : ℕ → List ℕ}
    (hdef : divisorSum (ss.map Slot.minimum) < 2 * number (ss.map Slot.minimum))
    (hcheck : r = 0 →
      let b : Box := ⟨ss, p, 1⟩
      closeSweepOk fallback ss 5000 p (nextThreshold b) = true)
    (hskip : (⟨ss, nextThreshold ⟨ss, p, r + 1⟩, r + 1⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  apply close_jump_next hskip
  intro q hp hq hprime ho
  cases r with
  | zero => exact closeSweepOk_sound (hcheck rfl) q hp hq hprime ho
  | succ r =>
    apply close_nondeficient_squarefree_prefix (Nat.succ_pos _)
    have hu := threshold_odd_product_le ho hq hdef
    have h := Nat.mul_le_mul_right q
      (show 2 * number (ss.map Slot.minimum) ≤
        2 * number (ss.map Slot.minimum) - divisorSum (ss.map Slot.minimum) +
          divisorSum (ss.map Slot.minimum) by omega)
    rw [Nat.add_mul] at h
    rw [Nat.mul_add, Nat.mul_one]
    exact le_trans h (Nat.add_le_add_right hu _)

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

def wideReplay (fallback : ℕ → List ℕ) (cut : Box → Bool) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if cut b then true
    else if 2 * number b.minimum ≤ divisorSum b.minimum then minimumAutoOk fallback b
    else if b.upperNum ≤ 2 * b.upperDen then true
    else if 0 < b.remaining && b.next < nextThreshold b then
      (if b.remaining = 1 then closeSweepOk fallback b.slots 5000 b.next (nextThreshold b) else true) &&
      wideReplay fallback cut fuel {b with next := nextThreshold b}
    else match (chooseWideSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
    | some (i, s) =>
      if s.fixed then false else
      wideReplay fallback cut fuel {b with slots := b.slots.set i {s with fixed := true}} &&
      wideReplay fallback cut fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
    | none =>
      match b.remaining with
      | 0 => false
      | r + 1 =>
        wideReplay fallback cut fuel ⟨b.slots, b.next + 2, r + 1⟩ &&
        if b.next.minFac = b.next then
          wideReplay fallback cut fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
        else true

theorem wideReplay_closes {fallback : ℕ → List ℕ} {cut : Box → Bool} {fuel : ℕ} {b : Box}
    (hcut : ∀ box, cut box = true → box.Closed)
    (hlo : 1 < b.next) (hodd : Odd b.next) (h : wideReplay fallback cut fuel b = true) :
    b.Closed := by
  induction fuel generalizing b with
  | zero => simp [wideReplay] at h
  | succ fuel ih =>
    rw [wideReplay] at h
    split at h
    · exact hcut b ‹_›
    split at h
    · exact minimumAutoOk_closes ‹_› h
    next hnondef =>
      split at h
      · exact close_of_upperNum_le hlo ‹_›
      split at h
      next hguard =>
        obtain ⟨hr, hnext⟩ : 0 < b.remaining ∧ b.next < nextThreshold b := by simpa using hguard
        obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
        rcases b with ⟨ss, p, r⟩
        cases r with
        | zero => exact (Nat.lt_irrefl 0 hr).elim
        | succ r =>
          have hnd : divisorSum (ss.map Slot.minimum) <
              2 * number (ss.map Slot.minimum) := Nat.lt_of_not_ge hnondef
          apply sweep_threshold_closes (fallback := fallback) hnd _ (ih (hlo.trans hnext) (nextThreshold_odd _) h₂)
          intro heq
          subst r
          simpa using h₁
      next =>
        split at h
        next i s hs =>
          have hi : b.slots[i]? = some s := by
            obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
            cases hg : b.slots[j]? <;> simp_all
          split at h
          · contradiction
          · have hf : s.fixed = false := by simp_all
            obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
            exact close_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
        next =>
          rcases b with ⟨ss, p, r⟩
          cases r with
          | zero => contradiction
          | succ r =>
            obtain ⟨hskip, htake⟩ := Bool.and_eq_true_iff.mp h
            have hodd' : Odd (p + 2) := by
              obtain ⟨k, hk⟩ := hodd
              exact ⟨k + 1, by dsimp at hk; omega⟩
            have hlo' : 1 < p + 2 := by dsimp at hlo; omega
            apply close_split_next hodd (ih hlo' hodd' hskip)
            intro hp
            exact ih hlo' hodd' (by simpa only [if_pos hp.minFac_eq] using htake)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- A structurally recursive composite test for certificate replay. Finding
any proper factor is sufficient to omit a prime branch. -/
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
end

section
namespace OddWeirdSubproblems

/-- A supplied seed and its adjoining weights certify an interval without
recomputing or sorting every proper divisor of the core. -/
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

def literalSweepOk (ss : List Slot) (stop : ℕ) : ℕ → List SweepAction → Bool
  | first, [] => decide (stop ≤ first)
  | first, a :: acts =>
    sweepActionOk ss first a && literalSweepOk ss stop (a.stop first) acts

theorem literalSweepOk_closes {ss : List Slot} {first stop : ℕ} {acts : List SweepAction}
    (h : literalSweepOk ss stop first acts = true) : HeadRangeClosed ss 0 first stop := by
  induction acts generalizing first with
  | nil =>
    simp only [literalSweepOk, decide_eq_true_eq] at h
    intro q hlo hhi
    omega
  | cons a acts ih =>
    obtain ⟨ha, ht⟩ := Bool.and_eq_true_iff.mp h
    exact headRange_join (sweepActionOk_closes ha) (ih ht)

structure LiteralInputs where
  point : Box → List ℕ
  sweep : Box → List SweepAction

theorem literal_threshold_closes {ss : List Slot} {p r : ℕ} {acts : List SweepAction}
    (hdef : divisorSum (ss.map Slot.minimum) < 2 * number (ss.map Slot.minimum))
    (hcheck : r = 0 →
      let b : Box := ⟨ss, p, 1⟩
      literalSweepOk ss (nextThreshold b) p acts = true)
    (hskip : (⟨ss, nextThreshold ⟨ss, p, r + 1⟩, r + 1⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  apply close_jump_next hskip
  intro q hp hq hprime ho
  cases r with
  | zero => exact literalSweepOk_closes (hcheck rfl) q hp hq hprime ho
  | succ r =>
    apply close_nondeficient_squarefree_prefix (Nat.succ_pos _)
    have hu := threshold_odd_product_le ho hq hdef
    have h := Nat.mul_le_mul_right q
      (show 2 * number (ss.map Slot.minimum) ≤
        2 * number (ss.map Slot.minimum) - divisorSum (ss.map Slot.minimum) +
          divisorSum (ss.map Slot.minimum) by omega)
    rw [Nat.add_mul] at h
    rw [Nat.mul_add, Nat.mul_one]
    exact le_trans h (Nat.add_le_add_right hu _)

def literalReplay (inputs : LiteralInputs) (cut : Box → Bool) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if cut b then true
    else if 2 * number b.minimum ≤ divisorSum b.minimum then minimumOk (fun _ => inputs.point b) b
    else if b.upperNum ≤ 2 * b.upperDen then true
    else if 0 < b.remaining && b.next < nextThreshold b then
      (if b.remaining = 1 then literalSweepOk b.slots (nextThreshold b) b.next (inputs.sweep b) else true) &&
      literalReplay inputs cut fuel {b with next := nextThreshold b}
    else match (chooseWideSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
    | some (i, s) =>
      if s.fixed then false else
      literalReplay inputs cut fuel {b with slots := b.slots.set i {s with fixed := true}} &&
      literalReplay inputs cut fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
    | none =>
      match b.remaining with
      | 0 => false
      | r + 1 =>
        literalReplay inputs cut fuel ⟨b.slots, b.next + 2, r + 1⟩ &&
        if mayBeOddPrime b.next then
          literalReplay inputs cut fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
        else true

theorem literalReplay_closes {inputs : LiteralInputs} {cut : Box → Bool} {fuel : ℕ} {b : Box}
    (hcut : ∀ box, cut box = true → box.Closed)
    (hlo : 1 < b.next) (hodd : Odd b.next) (h : literalReplay inputs cut fuel b = true) :
    b.Closed := by
  induction fuel generalizing b with
  | zero => simp [literalReplay] at h
  | succ fuel ih =>
    rw [literalReplay] at h
    split at h
    · exact hcut b ‹_›
    split at h
    · exact minimumOk_closes ‹_› h
    next hnondef =>
      split at h
      · exact close_of_upperNum_le hlo ‹_›
      split at h
      next hguard =>
        obtain ⟨hr, hnext⟩ : 0 < b.remaining ∧ b.next < nextThreshold b := by simpa using hguard
        obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
        rcases b with ⟨ss, p, r⟩
        cases r with
        | zero => exact (Nat.lt_irrefl 0 hr).elim
        | succ r =>
          have hnd : divisorSum (ss.map Slot.minimum) <
              2 * number (ss.map Slot.minimum) := Nat.lt_of_not_ge hnondef
          apply literal_threshold_closes (acts := inputs.sweep ⟨ss, p, r + 1⟩) hnd _ (ih (hlo.trans hnext) (nextThreshold_odd _) h₂)
          intro heq
          subst r
          simpa using h₁
      next =>
        split at h
        next i s hs =>
          have hi : b.slots[i]? = some s := by
            obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
            cases hg : b.slots[j]? <;> simp_all
          split at h
          · contradiction
          · have hf : s.fixed = false := by simp_all
            obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
            exact close_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
        next =>
          rcases b with ⟨ss, p, r⟩
          cases r with
          | zero => contradiction
          | succ r =>
            obtain ⟨hskip, htake⟩ := Bool.and_eq_true_iff.mp h
            have hodd' : Odd (p + 2) := by
              obtain ⟨k, hk⟩ := hodd
              exact ⟨k + 1, by dsimp at hk; omega⟩
            have hlo' : 1 < p + 2 := by dsimp at hlo; omega
            apply close_split_next hodd (ih hlo' hodd' hskip)
            intro hp
            exact ih hlo' hodd' (by simpa only [if_pos (mayBeOddPrime_of_prime hp)] using htake)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- Recover a short interval proof using a selected shift and endpoint. The
arithmetic checker subsequently verifies every generated divisor and sum. -/
def recoverInterval (fs : Coordinates) (first h shift : ℕ) : Option LiteralInterval :=
  let n := number fs
  let s := divisorSum fs
  let d := 2 * n - s
  let candidates := sortDivisors 20 (divisorsAtMost fs (min 1024 (n - 1)))
  let seed := smallPrefix 1024 candidates
  let lo := effectiveLow (subsetBits seed) seed.sum
  let hi := seed.sum - lo
  let goal := s - (shift + (d + h) * first)
  (sparseGrowth fs lo (seed.getLast?.getD 0) goal 96 hi 0).map (fun ds =>
    ⟨seed, ds, lo, hi, h, shift⟩)

theorem recoverInterval_closes {ss : List Slot} {first stop h shift : ℕ}
    (hcheck : match recoverInterval (ss.map Slot.minimum) first h shift with
      | none => false
      | some cert => sweepActionOk ss first (.interval stop cert)) :
    HeadRangeClosed ss 0 first stop := by
  split at hcheck
  · contradiction
  · exact sweepActionOk_closes (by simpa using hcheck)

def packedIndexWitness (fs : Coordinates) (slot h : ℕ) : List ℕ :=
  let n := number fs
  let s := divisorSum fs
  (sparseHintedWitness fs slot h (s - 2 * n)).getD [] |> sortDivisors 30

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- Read a bounded base-128 natural number from a byte list. -/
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

/-- Read a backward copy with the overlap semantics used by LZ compressors. -/
def copyFromBuffer : ℕ → ℕ → Array ℕ → Option (Array ℕ)
  | 0, _, buf => some buf
  | n + 1, distance, buf => do
    if distance = 0 || buf.size < distance then none else
      let byte ← buf[buf.size - distance]?
      copyFromBuffer n distance (buf.push byte)

/-- Token 0 is followed by a run of literal bytes, token 1 by a backward
distance and copy length. The checker validates the resulting mathematical
certificates regardless of how this byte stream was produced. -/
def expandTokens : ℕ → List ℕ → Array ℕ → Option (Array ℕ)
  | 0, [], buf => some buf
  | 0, _, _ => none
  | _ + 1, [], buf => some buf
  | fuel + 1, token :: rest, buf =>
    if token = 0 then do
      let (n, bytes) ← readVarNat 64 rest
      if bytes.length < n then none else
        expandTokens fuel (bytes.drop n) (buf ++ (bytes.take n).toArray)
    else if token = 1 then do
      let (distance, rest) ← readVarNat 64 rest
      let (n, tail) ← readVarNat 64 rest
      let buf ← copyFromBuffer n distance buf
      expandTokens fuel tail buf
    else none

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

/-- Use one packed natural for the backward-copy window. The replay checks
the values obtained from the decoder before using them as certificates. -/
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

def decodeSweep : ℕ → List ℕ → Option (List SweepAction × List ℕ)
  | 0, rest => some ([], rest)
  | n + 1, bs => do
    let (action, rest) ← decodeSweepAction bs
    let (actions, rest) ← decodeSweep n rest
    pure (action :: actions, rest)

def decodeWitnessRows : ℕ → ℕ → List ℕ → Option (List (ℕ × List ℕ) × List ℕ)
  | 0, _, rest => some ([], rest)
  | count + 1, previous, bs => do
    let (delta, rest) ← readVarNat 64 bs
    let value := previous + delta
    let (ds, rest) ← readLengthPrefixed rest
    let (rows, rest) ← decodeWitnessRows count value rest
    pure ((value, ds) :: rows, rest)

def decodeSweepRows :
    ℕ → ℕ → List ℕ → Option (List ((ℕ × ℕ) × List SweepAction) × List ℕ)
  | 0, _, rest => some ([], rest)
  | count + 1, previous, bs => do
    let (delta, rest) ← readVarNat 64 bs
    let value := previous + delta
    let (first, rest) ← readVarNat 64 rest
    let (size, rest) ← readVarNat 64 rest
    let (acts, rest) ← decodeSweep size rest
    let (rows, rest) ← decodeSweepRows count value rest
    pure (((value, first), acts) :: rows, rest)

/-- The typed checker receives the decoded data and verifies every rule. A
missing row gives an empty payload and can pass only when that payload itself
justifies the requested closure. -/
def unpackedInputs (raw : List ℕ) : Option LiteralInputs := do
  let (pointCount, rest) ← readVarNat 64 raw
  let (points, rest) ← decodeWitnessRows pointCount 0 rest
  let (sweepCount, rest) ← readVarNat 64 rest
  let (sweeps, []) ← decodeSweepRows sweepCount 0 rest | none
  pure ⟨fun b => (points.lookup (number b.minimum)).getD [],
    fun b => (sweeps.lookup (number b.minimum, b.next)).getD []⟩

def packedInputs (count value : ℕ) : Option LiteralInputs := do
  let data ← expandTokens count (bytesFromNat count value) #[]
  unpackedInputs data.toList

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- Decode the factor and shift hint for a sparse point witness. -/
def decodePoint (b : Box) (data : List ℕ) : Option (List ℕ × List ℕ) := do
  let (tag, rest) ← readVarNat 64 data
  let i := tag / 8
  let j := tag % 8
  let fs := b.minimum
  let h := if j < 2 then j else ((fs.eraseIdx i)[j - 2]?.map Prod.fst).getD 0
  pure (packedIndexWitness fs i h, rest)

/-- The old rules close a minimum without using a payload when the number
is perfect, an extension is required, or a deletion is nondeficient. -/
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

def decodeStreamAction (b : Box) (first top : ℕ) (bs : List ℕ) :
    Option (SweepAction × List ℕ) := do
  let (tag, rest) ← readVarNat 64 bs
  if tag = 0 then
    let (gap, rest) ← readVarNat 64 rest
    pure (.composite (first + gap), rest)
  else if tag = 1 then
    let (ds, rest) ← decodeRankDivisors (b.minimum ++ [(first, 1)]) rest
    pure (.point ds, rest)
  else
    let selector := (tag - 2) / 2
    let useCore := selector % 2
    let j := selector / 2
    let h := if j < 2 then j else (b.slots[j - 2]?.map Slot.prime).getD 0
    let n := number b.minimum
    let s := divisorSum b.minimum
    let shift := if useCore = 0 then 0 else n
    let candidates := sortDivisors 20 (divisorsAtMost b.minimum (min 1024 (n - 1)))
    let seed := smallPrefix 1024 candidates
    let lo := effectiveLow (subsetBits seed) seed.sum
    let hi := seed.sum - lo
    let slope := 2 * n - s + h
    let stop := min top ((s - shift - lo) / slope + 1)
    if (tag - 2) % 2 = 0 then
      let goal := s - (shift + slope * first)
      let ds ← sortedGrowth b.minimum lo (seed.getLast?.getD 0) goal hi
      pure (.interval stop ⟨seed, ds, lo, hi, h, shift⟩, rest)
    else
      let (ds, rest) ← decodeRankDivisors b.minimum rest
      pure (.interval stop ⟨seed, ds, lo, hi, h, shift⟩, rest)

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

def streamReplay (readPoint : PointReplay) (readSweep : SweepVerifier)
    (prune : BranchPruning) (cut : Box → Bool) : ℕ → Box → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, b, data =>
    if cut b then some data
    else do
      let (closed, data) ← prune.verify b data
      if closed then some data
      else if 2 * number b.minimum ≤ divisorSum b.minimum then consumeMinimum readPoint b data
      else if b.upperNum ≤ 2 * b.upperDen then some data
      else if 0 < b.remaining && b.next < nextThreshold b then
        (if b.remaining = 1 then consumeWholeSweep readSweep b (nextThreshold b) data else some data).bind
          (streamReplay readPoint readSweep prune cut fuel {b with next := nextThreshold b})
      else match (chooseWideSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
      | some (i, s) => do
        if s.fixed then none else
          let data ← streamReplay readPoint readSweep prune cut fuel {b with slots := b.slots.set i {s with fixed := true}} data
          streamReplay readPoint readSweep prune cut fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}} data
      | none =>
        match b.remaining with
        | 0 => none
        | r + 1 => do
          let data ← streamReplay readPoint readSweep prune cut fuel ⟨b.slots, b.next + 2, r + 1⟩ data
          if mayBeOddPrime b.next then
            streamReplay readPoint readSweep prune cut fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩ data
          else some data

theorem stream_threshold_closes {readSweep : SweepVerifier} {ss : List Slot} {p r : ℕ} {data : List ℕ}
    (hdef : divisorSum (ss.map Slot.minimum) < 2 * number (ss.map Slot.minimum))
    (hcheck : r = 0 → ∃ tail,
      let b : Box := ⟨ss, p, 1⟩
      consumeWholeSweep readSweep b (nextThreshold b) data = some tail)
    (hskip : (⟨ss, nextThreshold ⟨ss, p, r + 1⟩, r + 1⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  apply close_jump_next hskip
  intro q hp hq hprime ho
  cases r with
  | zero =>
    obtain ⟨tail, h⟩ := hcheck rfl
    exact consumeWholeSweep_closes h q hp hq hprime ho
  | succ r =>
    apply close_nondeficient_squarefree_prefix (Nat.succ_pos _)
    have hu := threshold_odd_product_le ho hq hdef
    have h := Nat.mul_le_mul_right q
      (show 2 * number (ss.map Slot.minimum) ≤
        2 * number (ss.map Slot.minimum) - divisorSum (ss.map Slot.minimum) +
          divisorSum (ss.map Slot.minimum) by omega)
    rw [Nat.add_mul] at h
    rw [Nat.mul_add, Nat.mul_one]
    exact le_trans h (Nat.add_le_add_right hu _)

theorem streamReplay_closes
    {readPoint : PointReplay} {readSweep : SweepVerifier} {prune : BranchPruning} {cut : Box → Bool} {fuel : ℕ} {b : Box} {data tail : List ℕ}
    (hcut : ∀ box, cut box = true → box.Closed)
    (hlo : 1 < b.next) (hodd : Odd b.next) (h : streamReplay readPoint readSweep prune cut fuel b data = some tail) :
    b.Closed := by
  induction fuel generalizing b data tail with
  | zero => simp [streamReplay] at h
  | succ fuel ih =>
    rw [streamReplay] at h
    split at h
    · exact hcut b ‹_›
    obtain ⟨⟨closed, input⟩, hprune, h⟩ := Option.bind_eq_some_iff.mp h
    cases closed
    · simp only [Bool.false_eq_true, if_false] at h
      split at h
      · exact consumeMinimum_closes ‹_› h
      next hnondef =>
        split at h
        · exact close_of_upperNum_le hlo ‹_›
        split at h
        next hguard =>
          obtain ⟨hr, hnext⟩ : 0 < b.remaining ∧ b.next < nextThreshold b := by simpa using hguard
          rcases b with ⟨ss, p, r⟩
          cases r with
          | zero => exact (Nat.lt_irrefl 0 hr).elim
          | succ r =>
            have hnd : divisorSum (ss.map Slot.minimum) <
                2 * number (ss.map Slot.minimum) := Nat.lt_of_not_ge hnondef
            have hs : ∃ mid,
                (if r + 1 = 1 then consumeWholeSweep readSweep ⟨ss, p, r + 1⟩
                  (nextThreshold ⟨ss, p, r + 1⟩) input else some input) = some mid ∧
                streamReplay readPoint readSweep prune cut fuel ⟨ss, nextThreshold ⟨ss, p, r + 1⟩, r + 1⟩ mid = some tail :=
              Option.bind_eq_some_iff.mp h
            obtain ⟨mid, hmid, hend⟩ := hs
            apply stream_threshold_closes (readSweep := readSweep) (data := input) hnd _
              (ih (hlo.trans hnext) (nextThreshold_odd _) hend)
            intro heq
            subst r
            exact ⟨mid, by simpa using hmid⟩
        next =>
          split at h
          next i s hs =>
            have hi : b.slots[i]? = some s := by
              obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
              cases hg : b.slots[j]? <;> simp_all
            split at h
            · contradiction
            · have hf : s.fixed = false := by simp_all
              obtain ⟨mid, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
              exact close_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
          next =>
            rcases b with ⟨ss, p, r⟩
            cases r with
            | zero => contradiction
            | succ r =>
              obtain ⟨mid, hskip, htake⟩ := Option.bind_eq_some_iff.mp h
              have hodd' : Odd (p + 2) := by
                obtain ⟨k, hk⟩ := hodd
                exact ⟨k + 1, by dsimp at hk; omega⟩
              have hlo' : 1 < p + 2 := by dsimp at hlo; omega
              apply close_split_next hodd (ih hlo' hodd' hskip)
              intro hp
              exact ih hlo' hodd' (by simpa only [if_pos (mayBeOddPrime_of_prime hp)] using htake)
    · exact prune.sound hprune

theorem checkUnpackedBlock
    {readPoint : PointReplay} {b : Box} {cut : Box → Bool} {fuel count value : ℕ}
    (readSweep : SweepVerifier := .ofActions decodeStreamAction)
    (prune : BranchPruning := .none)
    (hcut : ∀ box, cut box = true → box.Closed) (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : streamReplay readPoint readSweep prune cut fuel b (bytesFromNat count value) = some []) : b.Closed :=
  streamReplay_closes hcut hlo hodd h

def checkPacked (readPoint : PointReplay) (readSweep : SweepVerifier)
    (cut : Box → Bool) (fuel : ℕ) (b : Box) (count value : ℕ) (prune : BranchPruning := .none) : Bool :=
  match expandPackedTokens count (bytesFromNat count value) 0 0 with
  | none => false
  | some raw => match streamReplay readPoint readSweep prune cut fuel b raw with
    | some [] => true
    | _ => false

theorem checkPackedBlock
    {readPoint : PointReplay} {b : Box} {cut : Box → Bool} {fuel count value : ℕ}
    (readSweep : SweepVerifier := .ofActions decodeStreamAction)
    (prune : BranchPruning := .none)
    (hcut : ∀ box, cut box = true → box.Closed) (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : checkPacked readPoint readSweep cut fuel b count value prune = true) : b.Closed := by
  unfold checkPacked at h
  split at h
  · contradiction
  · split at h
    · exact streamReplay_closes hcut hlo hodd ‹_›
    · contradiction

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

theorem checkPackedCuts {readPoint : PointReplay} {readSweep : SweepVerifier}
    {b : Box} {cuts : List Box} (prune : BranchPruning) (hcuts : ClosedCuts cuts)
    (fuel count value : ℕ) (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : checkPacked readPoint readSweep (fun q => cuts.any (boxEqual q)) fuel b count value prune = true) :
    b.Closed := by
  apply checkPackedBlock (readSweep := readSweep) (prune := prune) _ hlo hodd h
  intro q hq
  obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hq
  have hqc := (boxEqual_iff_eq q c).mp he
  subst c
  exact hcuts.closedOfMem hc

end OddWeirdSubproblems
end

section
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

def centralCoverFromGrowth (fs : Coordinates) (growth : List ℕ) : CentralCoverData :=
  let ds := divisorsAtMost fs (min 1024 (number fs - 1))
  let seed := smallPrefix 1024 (sortDivisors 20 ds)
  let low := effectiveLow (subsetBits seed) seed.sum
  ⟨seed, growth, low, seed.sum - low⟩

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

def liftedSweepStep (b : Box) (first stop h shift p e a : ℕ) (data : CentralCoverData) : Bool :=
  let fs := b.minimum
  let n := number fs
  let s := divisorSum fs
  let slope := 2 * n - s + h
  liftCoverOk fs p e a data &&
    decide (s ≤ 2 * n ∧ (h = 0 ∨ (h ∣ n ∧ h < n)) ∧
      (shift = 0 ∨ shift = n) ∧
      s ≤ s - n - data.low + shift + slope * first ∧
      data.low + shift + slope * (stop - 1) ≤ s)

theorem liftedSweepStep_closes {b : Box} {first stop h shift p e a : ℕ} {data : CentralCoverData}
    (hmem : (p, e) ∈ b.minimum) (hok : liftedSweepStep b first stop h shift p e a data = true) :
    HeadRangeClosed b.slots 0 first stop := by
  simp only [liftedSweepStep, Bool.and_eq_true, decide_eq_true_eq] at hok
  apply headRange_of_valid_core
  intro hv
  exact headRange_squarefree rfl rfl hok.2.1 hok.2.2.1 hok.2.2.2.1
    (liftCoverOk_sound hv hmem hok.1) hok.2.2.2.2.1 hok.2.2.2.2.2

def readCentralCover (guided : Bool) (fs : Coordinates) (input : List ℕ) :
    Option (CentralCoverData × List ℕ) :=
  if guided then do
    let (growth, tail) ← decodeRankDivisors fs input
    pure (centralCoverFromGrowth fs growth, tail)
  else some (buildCentralCover fs, input)

private def certifiedLiftedAction (b : Box) (first top selector : ℕ) (data : List ℕ) :
    Option (ℕ × List ℕ) := do
  let (slot, rest) ← readVarNat 64 data
  let (gap, rest) ← readVarNat 64 rest
  let (p, e) ← b.minimum[slot / 8]?
  let base := (p, slot % 8) :: b.minimum.erase (p, e)
  let (cert, rest) ← readCentralCover (decide (32 ≤ selector)) base rest
  let j := (selector % 32) / 2
  let h := if j < 2 then j else (b.slots[j - 2]?.map Slot.prime).getD 0
  let shift := (selector % 2) * number b.minimum
  let stop := min top (first + gap)
  if liftedSweepStep b first stop h shift p e (slot % 8) cert then some (stop, rest) else none

private theorem certifiedLiftedAction_sound {b : Box} {first top selector stop : ℕ} {data tail : List ℕ}
    (hc : certifiedLiftedAction b first top selector data = some (stop, tail)) :
    HeadRangeClosed b.slots 0 first stop := by
  unfold certifiedLiftedAction at hc
  obtain ⟨⟨slot, rest⟩, _, hc⟩ := Option.bind_eq_some_iff.mp hc
  dsimp only at hc
  obtain ⟨⟨gap, rest'⟩, _, hc⟩ := Option.bind_eq_some_iff.mp hc
  dsimp only at hc
  obtain ⟨⟨p, e⟩, hslot, hc⟩ := Option.bind_eq_some_iff.mp hc
  dsimp only at hc
  obtain ⟨⟨cert, rest''⟩, _, hc⟩ := Option.bind_eq_some_iff.mp hc
  dsimp only at hc
  have hm := List.mem_of_getElem? hslot
  generalize hok : liftedSweepStep b first (min top (first + gap)) _ _ p e (slot % 8) cert = ok at hc
  cases ok
  · contradiction
  · have he : min top (first + gap) = stop := by simpa using congrArg (Option.map Prod.fst) hc
    exact he ▸ liftedSweepStep_closes hm hok

def liftedSweep : SweepVerifier where
  run b first top data := do
    let (tag, rest) ← readVarNat 64 data
    if tag < 32 then (SweepVerifier.ofActions decodeStreamAction).run b first top data
    else certifiedLiftedAction b first top (tag - 32) rest
  sound := by
    intro b first top data stop tail h
    obtain ⟨⟨tag, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · exact (SweepVerifier.ofActions decodeStreamAction).sound h
    · exact certifiedLiftedAction_sound h

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- The modulus carried by the minimum prefix and the divisor sums at its
fixed exponents. -/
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

/-- The modulus survives all admissible exponent increases, and adjoining
any tail preserves both divisibilities. -/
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

theorem paletteModulus_dvd_of_matches {b : Box} {xs ys : Coordinates}
    (hmatch : b.Matches xs ys) :
    paletteModulus b ∣ 2 * number (xs ++ ys) ∧
      paletteModulus b ∣ divisorSum (xs ++ ys) :=
  paletteModulus_dvd_append hmatch.1 ys

/-- In particular, the fixed modulus persists at each intermediate prefix
formed by adjoining the first \(j\) coordinates of the fresh tail. -/
theorem paletteModulus_dvd_take {b : Box} {xs ys : Coordinates}
    (hmatch : b.Matches xs ys) (j : ℕ) :
    paletteModulus b ∣ 2 * number (xs ++ ys.take j) ∧
      paletteModulus b ∣ divisorSum (xs ++ ys.take j) :=
  paletteModulus_dvd_append hmatch.1 (ys.take j)

end OddWeirdSubproblems
end

section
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

/-- Central coverage, low subset sums, and the arithmetic budgets exclude
every weird completion of the box. -/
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

def paletteBudgetsOk : Box → ℕ → CentralCoverData → Bool :=
  paletteBudgetsOkWith false

theorem paletteBudgetsOk_closes {b : Box} {G : ℕ} {data : CentralCoverData}
    (hdata : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (hok : paletteBudgetsOk b G data = true) : b.Closed :=
  paletteBudgetsOkWith_closes hdata hok

theorem CentralCoverData.seed_sound {data : CentralCoverData} {n T : ℕ}
    (hok : data.ok n T = true) : data.seed.Nodup ∧ data.seed.toFinset ⊆ n.properDivisors := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hnodup, hseed⟩ := divisorListOk_sound hok.1.1.1
  refine ⟨(List.nodup_append.mp hnodup).1, ?_⟩
  intro x hx
  exact hseed (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx)))

def paletteWithOk (b : Box) (G : ℕ) (data : CentralCoverData) : Bool :=
  data.ok (number b.minimum) (divisorSum b.minimum - number b.minimum) && paletteBudgetsOk b G data

theorem paletteWithOk_closes {b : Box} {G : ℕ} {data : CentralCoverData}
    (hok : paletteWithOk b G data = true) : b.Closed := by
  obtain ⟨hdata, hcheck⟩ := Bool.and_eq_true_iff.mp hok
  apply paletteBudgetsOk_closes _ hcheck
  intro hv
  exact ⟨CentralCoverData.sound (properSum_of_validCoordinates hv) hdata, CentralCoverData.seed_sound hdata⟩

def paletteLiftOk (b : Box) (G p e a : ℕ) (data : CentralCoverData) : Bool :=
  liftCoverOk b.minimum p e a data && paletteBudgetsOk b G data

theorem paletteLiftOk_closes {b : Box} {G p e a : ℕ} {data : CentralCoverData}
    (hmem : (p, e) ∈ b.minimum) (hok : paletteLiftOk b G p e a data = true) : b.Closed := by
  obtain ⟨hdata, hcheck⟩ := Bool.and_eq_true_iff.mp hok
  apply paletteBudgetsOk_closes _ hcheck
  intro hv
  have hc := liftCoverOk_sound hv hmem hdata
  simp only [liftCoverOk, Bool.and_eq_true, decide_eq_true_eq] at hdata
  obtain ⟨_, _, _, heq⟩ := erase_coordinate hv hmem
  obtain ⟨hsnd, hsub⟩ := CentralCoverData.seed_sound hdata.1
  have hdiv : number (b.minimum.erase (p, e)) * p ^ a ∣ number b.minimum := by
    rw [heq]
    exact Nat.mul_dvd_mul_left _ (pow_dvd_pow p hdata.2.1)
  exact ⟨hc, hsnd, hsub.trans (properDivisors_subset_of_dvd (number_pos hv.1) hdiv)⟩

def paletteOk (b : Box) (G : ℕ) : Bool := paletteWithOk b G (buildCentralCover b.minimum)

theorem paletteOk_closes {b : Box} {G : ℕ} (h : paletteOk b G = true) : b.Closed :=
  paletteWithOk_closes h

end OddWeirdSubproblems
end

section
/-! Build a central interval from a short prefix of a box's known factors. -/

namespace OddWeirdSubproblems

open Finset

/-- At each known prime, check the two inequalities for lifting the cover
to all powers of that prime. -/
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

def prefixPaletteOk : Box → ℕ → ℕ → Bool := prefixPaletteOkWith false

theorem prefixPaletteOk_closes {b : Box} {G k : ℕ} (hok : prefixPaletteOk b G k = true) :
    b.Closed := prefixPaletteOkWith_closes hok

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open scoped BigOperators

/-- The prime factorization of `n` as an increasing list of prime and exponent pairs. -/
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

theorem primeCoordinates_sigma {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => ∑ i ∈ Finset.range (x.2 + 1), x.1 ^ i)).prod =
      ArithmeticFunction.sigma 1 n := by
  rw [primeCoordinates_prod_map,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp

/-- A nonzero natural number has an exact increasing coordinate list for its
prime powers and divisor sum. When the number is odd, so is every row prime. -/
theorem exists_primeCoordinates {n : ℕ} (hn : n ≠ 0) :
    ∃ xs : List (ℕ × ℕ),
      xs.Pairwise (fun x y => x.1 < y.1) ∧
      (∀ x ∈ xs, x.1.Prime ∧ 0 < x.2 ∧ (Odd n → Odd x.1)) ∧
      xs.length = n.primeFactors.card ∧
      (xs.map (fun x => x.1 ^ x.2)).prod = n ∧
      (xs.map (fun x => ∑ i ∈ Finset.range (x.2 + 1), x.1 ^ i)).prod =
        ArithmeticFunction.sigma 1 n := by
  refine ⟨primeCoordinates n, primeCoordinates_pairwise n, ?_,
    primeCoordinates_length n, primeCoordinates_prod hn, primeCoordinates_sigma hn⟩
  intro x hx
  exact ⟨(primeCoordinates_prime_pos hx).1, (primeCoordinates_prime_pos hx).2,
    fun ho => primeCoordinates_odd ho hx⟩

/-- The first two coordinates in the branch with exact valuation one at three
and a factor of five. All remaining coordinates start at seven. -/
theorem primeCoordinates_three_one_five {n : ℕ} (hodd : Odd n)
    (hthree : n.factorization 3 = 1) (hfive : 5 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, 1) :: (5, n.factorization 5) :: xs ∧
      0 < n.factorization 5 ∧ ∀ x ∈ xs, 7 ≤ x.1 := by
  have hn : n ≠ 0 := by
    rcases hodd with ⟨k, hk⟩
    omega
  have h3 : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hthree]
    decide
  have h5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hfive, hn⟩
  have h5' : 5 ∈ n.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide, h5⟩
  let tail := (n.primeFactors.erase 3).erase 5
  have htail (p : ℕ) (hp : p ∈ tail) : 7 ≤ p := by
    have ⟨hp5, hp'⟩ := Finset.mem_erase.mp hp
    have ⟨hp3, hp''⟩ := Finset.mem_erase.mp hp'
    have hp1 := (Nat.prime_of_mem_primeFactors hp'').one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp'')
    omega
  have h3bound : ∀ p ∈ insert 5 tail, 3 ≤ p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · decide
    · exact (by decide : 3 ≤ 7).trans (htail p hp)
  have h5bound : ∀ p ∈ tail, 5 ≤ p := fun p hp => (by decide : 5 ≤ 7).trans (htail p hp)
  have hn3 : 3 ∉ insert 5 tail := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · contradiction
    · have := htail 3 h
      omega
  have hn5 : 5 ∉ tail := by
    intro h
    exact (Finset.mem_erase.mp h).1 rfl
  have hfac : n.primeFactors = insert 3 (insert 5 tail) := by
    rw [show insert 5 tail = n.primeFactors.erase 3 from Finset.insert_erase h5',
      Finset.insert_erase h3]
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_,
    Nat.Prime.factorization_pos_of_dvd (by decide) hn hfive, ?_⟩
  · rw [primeCoordinates, hfac, Finset.sort_insert (· ≤ ·) h3bound hn3,
      Finset.sort_insert (· ≤ ·) h5bound hn5]
    simp [hthree]
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

/-- The ordered prime coordinates of an odd multiple of three begin with
the exact valuation at three. -/
theorem primeCoordinates_three {n : ℕ} (hodd : Odd n) (hthree : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 := by
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, hthree, hodd.pos.ne'⟩
  let tail := n.primeFactors.erase 3
  have htail (p : ℕ) (hp' : p ∈ tail) : 5 ≤ p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp'
    have hmin := (Nat.prime_of_mem_primeFactors hmem).one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    omega
  have hlo : ∀ p ∈ tail, 3 ≤ p := fun p hp' => (show 3 ≤ 5 by decide).trans (htail p hp')
  have hn3 : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) hlo hn3]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- The product of the least possible distinct odd primes after the slots. -/
def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailMinimum (p + 2) r

theorem tailMinimum_mono {p q : ℕ} (hpq : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r generalizing p q with
  | zero => simp [tailMinimum]
  | succ r ih => exact Nat.mul_le_mul hpq (ih (by omega))

theorem tailMinimum_le_number {ys : Coordinates} {p : ℕ} (h : TailFits p ys) :
    tailMinimum p ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [tailMinimum, number]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, _, hprime, _, he, ht⟩ := h
    rw [number_cons]
    simp only [List.length_cons, tailMinimum]
    refine Nat.mul_le_mul (hpq.trans ?_) ?_
    · simpa using (Nat.pow_le_pow_right hprime.pos (show 1 ≤ e by omega))
    · exact (tailMinimum_mono (show p + 2 ≤ q + 2 by omega) _).trans (ih ht)

def Box.ClosedBelow (b : Box) (B : ℕ) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    number (xs ++ ys) < B → (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

theorem closeBelow_of_minimum_ge {b : Box} {B : ℕ}
    (hB : B ≤ number b.minimum * tailMinimum b.next b.remaining) :
    b.ClosedBelow B := by
  intro xs ys ⟨hf, ht, hy⟩ hcoord hlt hw _
  have hxpos : 0 < number xs := number_pos (primeCoordinates_left hcoord).1
  have hx : number b.minimum ≤ number xs := Nat.le_of_dvd hxpos (minimum_dvd hf)
  have hy' := tailMinimum_le_number ht
  rw [hy] at hy'
  rw [number_append] at hlt
  exact hlt.not_ge (hB.trans (Nat.mul_le_mul hx hy'))

theorem closedBelow_of_closed {b : Box} (h : b.Closed) (B : ℕ) : b.ClosedBelow B :=
  fun xs ys hm hv _ hw hp => h xs ys hm hv hw hp

/-- A root with no fixed coordinates covers every odd integer of the given
support, and the lower product bound rules out sufficiently long supports. -/
theorem noPrimitiveWeirdBelow_of_roots {B k : ℕ}
    (hsize : B ≤ tailMinimum 3 (k + 1))
    (hroots : ∀ r ≤ k, (⟨[], 3, r⟩ : Box).ClosedBelow B)
    {n : ℕ} (hn : n < B) (ho : Odd n) (hw : n.Weird)
    (hproper : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  obtain ⟨ys, horder, hprime, _, hprod, _⟩ := exists_primeCoordinates ho.pos.ne'
  have hlocal (x : ℕ × ℕ) (hx : x ∈ ys) : x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 :=
    ⟨(hprime x hx).1, (hprime x hx).2.2 ho, (hprime x hx).2.1⟩
  have ht : TailFits 3 ys := by
    apply tailFits_of_sorted (by decide : 2 < 3) _ hlocal horder
    intro x hx
    have hp := ((hlocal x hx).1.one_lt)
    obtain ⟨a, ha⟩ := (hlocal x hx).2.1
    omega
  have heq : number ys = n := hprod
  have hlength : ys.length ≤ k := by
    by_contra! hl
    have hmono : ∀ s t : ℕ, s ≤ t → ∀ p : ℕ, 0 < p →
        tailMinimum p s ≤ tailMinimum p t := by
      intro s t h
      induction h with
      | refl => intros; rfl
      | @step t h ih =>
        intro p hp
        exact (ih p hp).trans (by
          rw [tailMinimum]
          exact (tailMinimum_mono (show p ≤ p + 2 by omega) t).trans
            (Nat.le_mul_of_pos_left _ hp))
    have hh := hsize.trans ((hmono _ _ (by omega) 3 (by decide)).trans
      (tailMinimum_le_number ht))
    omega
  exact hroots ys.length hlength [] ys ⟨.nil, ht, rfl⟩
    ⟨fun x hx => (hprime x hx).1, horder⟩ (heq.symm ▸ hn)
    (heq.symm ▸ hw) (heq.symm ▸ hproper)

def replayBelow (B : ℕ) (witness : ℕ → List ℕ) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if B ≤ number b.minimum * tailMinimum b.next b.remaining then true
    else if 2 * number b.minimum ≤ divisorSum b.minimum then minimumOk witness b
    else if b.upperNum ≤ 2 * b.upperDen then true
    else match (chooseSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
    | some (i, s) =>
      if s.fixed then false else
      replayBelow B witness fuel {b with slots := b.slots.set i {s with fixed := true}} &&
      replayBelow B witness fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
    | none =>
      match b.remaining with
      | 0 => false
      | r + 1 =>
        replayBelow B witness fuel ⟨b.slots, b.next + 2, r + 1⟩ &&
        if b.next.minFac = b.next then
          replayBelow B witness fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
        else true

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

theorem replayBelow_closes {B : ℕ} {witness : ℕ → List ℕ} {fuel : ℕ} {b : Box}
    (hlo : 1 < b.next) (hodd : Odd b.next) (h : replayBelow B witness fuel b = true) :
    b.ClosedBelow B := by
  induction fuel generalizing b with
  | zero => simp [replayBelow] at h
  | succ fuel ih =>
    rw [replayBelow] at h
    split at h
    · exact closeBelow_of_minimum_ge ‹_›
    split at h
    · exact closedBelow_of_closed (minimumOk_closes ‹_› h) B
    split at h
    · exact closedBelow_of_closed (close_of_upperNum_le hlo ‹_›) B
    split at h
    next i s hs =>
      have hi : b.slots[i]? = some s := by
        obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
        cases hg : b.slots[j]? <;> simp_all
      split at h
      · contradiction
      · have hf : s.fixed = false := by simp_all
        obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
        exact closeBelow_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
    next =>
      rcases b with ⟨ss, p, r⟩
      cases r with
      | zero => contradiction
      | succ r =>
        obtain ⟨hskip, htake⟩ := Bool.and_eq_true_iff.mp h
        have hodd' : Odd (p + 2) := by
          obtain ⟨k, hk⟩ := hodd
          exact ⟨k + 1, by dsimp at hk; omega⟩
        have hlo' : 1 < p + 2 := by dsimp at hlo; omega
        apply closeBelow_split_next hodd (ih hlo' hodd' hskip)
        intro hp
        exact ih hlo' hodd' (by simpa only [if_pos hp.minFac_eq] using htake)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- A rank list specifies a lower bound for each initial prime coordinate.
When fewer coordinates occur, the unused lower bounds have no effect. -/
def RankFloor : List ℕ → Coordinates → Prop
  | [], _ => True
  | _ :: _, [] => True
  | p :: ps, x :: xs => p ≤ x.1 ∧ RankFloor ps xs

def gapOk (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all (fun j => decide ((lo + j).minFac ≠ lo + j))

def floorSteps : List ℕ → Bool
  | p :: q :: ps => gapOk (p + 2) q && floorSteps (q :: ps)
  | _ => true

theorem no_prime_of_gapOk {lo hi q : ℕ} (h : gapOk lo hi = true)
    (hlo : lo ≤ q) (hhi : q < hi) (hp : q.Prime) : False := by
  simp only [gapOk, List.all_eq_true, decide_eq_true_eq] at h
  have hn := h (q - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (q - lo) = q by omega] at hn
  exact hn hp.minFac_eq

theorem tailFits_weaken {p q : ℕ} {xs : Coordinates} (hp : p ≤ q) (h : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, ht⟩ := h
    exact ⟨hp.trans hlo, hpos, hprime, hodd, he, ht⟩

theorem tailFits_gap {p q : ℕ} {xs : Coordinates} (h : gapOk p q = true) (ht : TailFits p xs) :
    TailFits q xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, hx⟩ := ht
    have hq : q ≤ r := Nat.le_of_not_gt fun hlt => no_prime_of_gapOk h hlo hlt hprime
    exact ⟨hq, hpos, hprime, hodd, he, hx⟩

theorem rankFloor_of_steps {p : ℕ} {ps : List ℕ} {xs : Coordinates}
    (hsteps : floorSteps (p :: ps) = true) (ht : TailFits p xs) : RankFloor (p :: ps) xs := by
  induction ps generalizing p xs with
  | nil =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      exact ⟨ht.1, trivial⟩
  | cons r ps ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hpq, _, _, _, _, ht⟩ := ht
      obtain ⟨hg, hnext⟩ := Bool.and_eq_true_iff.mp hsteps
      refine ⟨hpq, ih hnext ?_⟩
      exact tailFits_gap hg (tailFits_weaken (by omega : p + 2 ≤ q + 2) ht)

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

private def roughFloors : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]

/-- Fang's two starting primes are sufficient below 10^21. The bound uses
the smallest possible ordered support and the limiting prime-power indices. -/
theorem smallOddAbundant_has_three_or_five {n : ℕ} (hn : n < 10 ^ 21)
    (ho : Odd n) (ha : n.Abundant) : 3 ∣ n ∨ 5 ∣ n := by
  by_contra! h
  obtain ⟨xs, horder, hcoord, _, hprod, _⟩ := exists_primeCoordinates ho.pos.ne'
  have hnumber : number xs = n := hprod
  have ht : TailFits 7 xs := by
    apply tailFits_of_sorted (by decide : 2 < 7) _ _ horder
    · intro x hx
      have hprime := (hcoord x hx).1
      have ho' := (hcoord x hx).2.2 ho
      have hd : x.1 ∣ n := by
        have hpow : x.1 ^ x.2 ∣ number xs := by
          apply List.dvd_prod (List.mem_map.mpr ⟨x, hx, rfl⟩)
        have he := (hcoord x hx).2.1
        exact (dvd_pow_self _ he.ne').trans (hnumber ▸ hpow)
      have h3 : x.1 ≠ 3 := fun eq => h.1 (eq ▸ hd)
      have h5 : x.1 ≠ 5 := fun eq => h.2 (eq ▸ hd)
      have hp := hprime.one_lt
      obtain ⟨k, hk⟩ := ho'
      omega
    · intro x hx
      obtain ⟨hp, he, hodd⟩ := hcoord x hx
      exact ⟨hp, hodd ho, he⟩
  have hlen : xs.length ≤ roughFloors.length := by
    by_contra! hl
    have hr : RankFloor (roughFloors ++ [61]) xs :=
      rankFloor_of_steps (by decide +kernel) ht
    have hb := number_ge_floor_product hr (by simp; omega) (fun x hx =>
      ⟨(hcoord x hx).1, (hcoord x hx).2.1⟩)
    have hh : 10 ^ 21 ≤ (roughFloors ++ [61]).prod := by decide +kernel
    rw [hnumber] at hb
    omega
  have hr : RankFloor roughFloors xs := rankFloor_of_steps (by decide +kernel) ht
  have hbound := floorIndex_upper hr hlen (by
    intro p hp
    simp only [roughFloors, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have hrat : (roughFloors.map limitingIndex).prod < 2 := by decide +kernel
  rw [coordinate_index_eq, divisorSum_eq ⟨fun x hx => (hcoord x hx).1, horder⟩,
    hnumber, ← Nat.abundancyIndex] at hbound
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp ha).not_ge (hbound.trans hrat.le)

theorem support_lt_of_floor_product {p B n : ℕ} {ps : List ℕ}
    (hn : n < B) (ho : Odd n) (hp : 2 < p)
    (hfloor : ∀ q ∈ n.primeFactors, p ≤ q)
    (hsteps : floorSteps (p :: ps) = true)
    (hprod : B ≤ (p :: ps).prod) :
    n.primeFactors.card < (p :: ps).length := by
  let xs := primeCoordinates n
  have hlocal (x : ℕ × ℕ) (hx : x ∈ xs) : x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 := by
    have h := primeCoordinates_prime_pos hx
    exact ⟨h.1, primeCoordinates_odd ho hx, h.2⟩
  have ht : TailFits p xs := by
    apply tailFits_of_sorted hp _ hlocal (primeCoordinates_pairwise n)
    intro x hx
    obtain ⟨q, e⟩ := x
    exact hfloor q (mem_primeCoordinates.mp hx).1
  have hr := rankFloor_of_steps hsteps ht
  have hlen : xs.length = n.primeFactors.card := primeCoordinates_length n
  have heq : number xs = n := primeCoordinates_prod ho.pos.ne'
  by_contra! hc
  have h := number_ge_floor_product hr (by omega) (fun x hx =>
    ⟨(hlocal x hx).1, (hlocal x hx).2.2⟩)
  omega

private def floorTo61 : List ℕ := 5 :: roughFloors ++ [61]

theorem oddBelow10Pow21_primeFactors_card_le_sixteen {n : ℕ}
    (hn : n < 10 ^ 21) (ho : Odd n) : n.primeFactors.card ≤ 16 := by
  have hf (q : ℕ) (hq : q ∈ n.primeFactors) : 3 ≤ q := by
    have hprime := Nat.prime_of_mem_primeFactors hq
    obtain ⟨k, hk⟩ := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
    have hmin := hprime.one_lt
    omega
  have h := support_lt_of_floor_product (ps := floorTo61) hn ho (by decide) hf
    (by decide +kernel) (by decide +kernel)
  have h17 : n.primeFactors.card < 17 := by simpa [floorTo61, roughFloors] using h
  omega

theorem coprimeThreeOddBelow10Pow21_primeFactors_card_le_fifteen {n : ℕ}
    (hn : n < 10 ^ 21) (ho : Odd n) (h3 : ¬ 3 ∣ n) : n.primeFactors.card ≤ 15 := by
  have hf (q : ℕ) (hq : q ∈ n.primeFactors) : 5 ≤ q := by
    have hprime := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    obtain ⟨k, hk⟩ := ho.of_dvd_nat hd
    have hmin := hprime.one_lt
    have hneq : q ≠ 3 := fun heq => h3 (heq ▸ hd)
    omega
  have h := support_lt_of_floor_product (ps := roughFloors ++ [61]) hn ho (by decide) hf
    (by decide +kernel) (by decide +kernel)
  have h16 : n.primeFactors.card < 16 := by simpa [roughFloors] using h
  omega

theorem coprimeThree_oddAbundant_primeFactors_card_ge_seven {n : ℕ} (ho : Odd n)
    (ha : n.Abundant) (h3 : ¬ 3 ∣ n) : 7 ≤ n.primeFactors.card := by
  by_contra! hc
  let xs := primeCoordinates n
  have hlocal (x : ℕ × ℕ) (hx : x ∈ xs) : x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 := by
    have h := primeCoordinates_prime_pos hx
    exact ⟨h.1, primeCoordinates_odd ho hx, h.2⟩
  have ht : TailFits 5 xs := by
    apply tailFits_of_sorted (by decide : 2 < 5) _ hlocal (primeCoordinates_pairwise n)
    intro x hx
    obtain ⟨p, e⟩ := x
    have hd := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1
    have hp : p ≠ 3 := fun heq => h3 (heq ▸ hd)
    have hlo := (hlocal (p, e) hx).1.one_lt
    obtain ⟨a, ha⟩ := (hlocal (p, e) hx).2.1
    omega
  have hf : RankFloor [5, 7, 11, 13, 17, 19] xs :=
    rankFloor_of_steps (by decide +kernel) ht
  have hlen : xs.length ≤ 6 := by
    have h := primeCoordinates_length n
    change xs.length = n.primeFactors.card at h
    omega
  have h := floorIndex_upper hf hlen (by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have he : number xs = n := primeCoordinates_prod ho.pos.ne'
  rw [coordinate_index_eq, divisorSum_eq ⟨fun x hx => (hlocal x hx).1,
    primeCoordinates_pairwise n⟩, he, ← Nat.abundancyIndex] at h
  have hlt : ([5, 7, 11, 13, 17, 19].map limitingIndex).prod < 2 := by decide +kernel
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp ha).not_ge (h.trans hlt.le)

/-- Exact ranked bound using the five smallest permitted prime divisors. -/
theorem oddCoprimeThreeAtMostFive_abundancyIndex_le {n : ℕ} (ho : Odd n)
    (h3 : ¬ 3 ∣ n) (hc : n.primeFactors.card ≤ 5) :
    n.abundancyIndex ≤ (5 / 4) * (7 / 6) * (11 / 10) * (13 / 12) * (17 / 16) := by
  let xs := primeCoordinates n
  have hlocal (x : ℕ × ℕ) (hx : x ∈ xs) : x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 := by
    have h := primeCoordinates_prime_pos hx
    exact ⟨h.1, primeCoordinates_odd ho hx, h.2⟩
  have ht : TailFits 5 xs := by
    apply tailFits_of_sorted (by decide : 2 < 5) _ hlocal (primeCoordinates_pairwise n)
    intro x hx
    obtain ⟨p, e⟩ := x
    have hd := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1
    have hp : p ≠ 3 := fun heq => h3 (heq ▸ hd)
    have hlo := (hlocal (p, e) hx).1.one_lt
    obtain ⟨a, ha⟩ := (hlocal (p, e) hx).2.1
    omega
  have hf : RankFloor [5, 7, 11, 13, 17] xs :=
    rankFloor_of_steps (by decide +kernel) ht
  have hlen : xs.length ≤ 5 := (primeCoordinates_length n).symm ▸ hc
  have h := floorIndex_upper hf hlen (by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide)
  have he : number xs = n := primeCoordinates_prod ho.pos.ne'
  rw [coordinate_index_eq, divisorSum_eq ⟨fun x hx => (hlocal x hx).1,
    primeCoordinates_pairwise n⟩, he, ← Nat.abundancyIndex] at h
  exact h.trans (by decide +kernel)

end OddWeirdSubproblems
end

section
/-! Certified dynamic lower bounds for the distinct primes in a tail. -/

namespace OddWeirdSubproblems

/-- Advance past at most `fuel` odd composite numbers. A stopped scan is
still a lower bound, whether or not its returned endpoint is prime. -/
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
end

section
/-! Propagate a divisor interval using the size bound on each fresh prime. -/

namespace OddWeirdSubproblems

open Finset

/-- The next prime is at most the supplied ceiling, since its suffix
contains as many prime factors at least that large as there are floors. -/
def freshSizeLiftOk (B C G : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Bool
  | _, _, [], [] => true
  | base, total, lo :: floors, hi :: ceilings =>
    decide (B ≤ base * (hi + 1) ^ (floors.length + 1) ∧ hi * G + 2 * C ≤ total + 1) &&
      freshSizeLiftOk B C G (base * lo) (total * lo) floors ceilings
  | _, _, _, _ => false

private theorem suffixPower_le_number {ys : Coordinates} {p : ℕ}
    (ht : TailFits p ys) : p ^ ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [number]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, _, hq, _, he, ht⟩ := ht
    rw [List.length_cons, pow_succ', number_cons]
    exact Nat.mul_le_mul
      (hpq.trans (by simpa using Nat.pow_le_pow_right hq.pos he))
      (ih (tailFits_weaken (by omega) ht))

/-- A checked table of suffix ceilings verifies the existing interval-lift
inequalities even when the new prime exponents are larger than one. -/
theorem freshSizeLiftOk_sound {B C G base total P : ℕ}
    {pre ys : Coordinates} {floors ceilings : List ℕ}
    (hP : 2 ≤ P) (ht : TailFits P ys) (hf : RankFloor floors ys)
    (hlen : floors.length = ys.length) (hB : number (pre ++ ys) < B)
    (hb : base ≤ number pre) (hs : total ≤ divisorSum pre - number pre)
    (hCT : 2 * C ≤ divisorSum pre - number pre)
    (hratio : number pre ≤ 2 * (divisorSum pre - number pre))
    (hok : freshSizeLiftOk B C G base total floors ceilings = true) :
    knownTailLiftOk C G pre ys = true := by
  induction ys generalizing pre floors ceilings P base total with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨p, a⟩ := y
    cases floors with
    | nil => simp at hlen
    | cons lo floors =>
      cases ceilings with
      | nil => simp [freshSizeLiftOk] at hok
      | cons hi ceilings =>
        obtain ⟨hPp, hp3, hp, hpodd, ha, ht'⟩ := ht
        obtain ⟨hlo, hf'⟩ := hf
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [freshSizeLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨hBhi, hGhi⟩, hok'⟩ := hok
        have hhi : p ≤ hi := by
          by_contra! h
          have hpow := Nat.pow_le_pow_left (show hi + 1 ≤ p by omega) (ys.length + 1)
          have hh := Nat.mul_le_mul hb (hpow.trans
            (suffixPower_le_number (p := p) (ys := (p, a) :: ys)
              ⟨le_rfl, hp3, hp, hpodd, ha, ht'⟩))
          rw [number_append] at hB
          exact hB.not_ge (hBhi.trans (by simpa only [hlen] using hh))
        let T := divisorSum pre - number pre
        let q := p ^ a
        let next := pre ++ [(p, a)]
        have hq : p ≤ q := by simpa [q] using Nat.pow_le_pow_right hp.pos ha
        have hq1 : 1 ≤ q := hp.one_lt.le.trans hq
        have hn : number next = number pre * q := by simp [next, q, number]
        have htNext : T * q ≤ divisorSum next - number next := by
          have hsum : divisorSum next = divisorSum pre * powerSum p a := by
            simp [next, divisorSum]
          rw [hn, hsum, show T = divisorSum pre - number pre from rfl, Nat.sub_mul]
          have hpower : q ≤ powerSum p a := by
            cases a <;> simp [q, powerSum]
          exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hpower) _
        have hb' : base * lo ≤ number next := by
          rw [hn]
          exact Nat.mul_le_mul hb (hlo.trans hq)
        have hs' : total * lo ≤ divisorSum next - number next :=
          (Nat.mul_le_mul hs (hlo.trans hq)).trans htNext
        have htMono : T ≤ divisorSum next - number next := by
          simpa using (Nat.mul_le_mul_left T hq1).trans htNext
        have hratio' : number next ≤ 2 * (divisorSum next - number next) := by
          calc
            number next = number pre * q := hn
            _ ≤ 2 * T * q := Nat.mul_le_mul_right q hratio
            _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 htNext
        have hstep₁ : p * G + 2 * C ≤ T + 1 :=
          (Nat.add_le_add_right (Nat.mul_le_mul_right G hhi) _).trans
            (hGhi.trans (Nat.add_le_add_right hs 1))
        have hstep₂ : number pre + 2 * C ≤ (p + 1) * T + 1 := by
          have hs₄ : 4 * T ≤ (p + 1) * T := Nat.mul_le_mul_right T (by omega)
          change 2 * C ≤ T at hCT
          change number pre ≤ 2 * T at hratio
          omega
        simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hstep₁, hstep₂⟩, ?_⟩
        apply ih (P := p + 2) (by omega) ht' hf' hlen
          (by simpa only [next, List.append_assoc, List.singleton_append] using hB)
          hb' hs' (hCT.trans htMono) hratio' hok'

private theorem fixed_core_eq {ss : List Slot} {xs : Coordinates}
    (hfits : List.Forall₂ Slot.Fits ss xs)
    (hfixed : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction hfits with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have he : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hfixed s (by simp))).symm
    simp [he, ih (fun t ht => hfixed t (List.mem_cons_of_mem _ ht))]

def boundedTailPaletteOk (B : ℕ) (b : Box) (G k : ℕ) (ceilings : List ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  let m := number b.minimum
  let T := divisorSum b.minimum - m
  b.slots.all Slot.fixed && data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G && lowModulusOk data.seed data.low (paletteModulus b) &&
    decide (2 ≤ b.next ∧ Odd b.next ∧ 0 < G ∧ 0 < data.low ∧ data.low ≤ m ∧
      2 * data.low ≤ divisorSum pre - number pre ∧ 2 * data.low ≤ T ∧ m ≤ 2 * T) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    freshSizeLiftOk B data.low G m T (tailPrimeFloor b.next b.remaining) ceilings

theorem boundedTailPaletteOk_closes {B : ℕ} {b : Box} {G k : ℕ} {ceilings : List ℕ}
    (hok : boundedTailPaletteOk B b G k ceilings = true) : b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw _
  have hmod := paletteModulus_dvd_of_matches hmatch
  simp only [boundedTailPaletteOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hfixed, hdata⟩, hliftlow⟩, hlowmod⟩, hP, hodd, hG, hC, hCm, hpre, hCT,
    hratio⟩, hknown⟩, hfresh⟩ := hok
  have he := fixed_core_eq hmatch.1 hfixed
  change xs = b.minimum at he
  subst xs
  let data := buildCentralCover (b.minimum.take k)
  have hvmin := primeCoordinates_left hv
  obtain ⟨hcover, hnd, hseed⟩ :=
    prefixCoverFromData hvmin hdata hpre hC hG hliftlow hknown
  have hT := properSum_of_validCoordinates hvmin
  have htail : knownTailLiftOk data.low G b.minimum ys = true :=
    freshSizeLiftOk_sound hP hmatch.2.1 (tailPrimeFloor_correct hodd hmatch.2.1 _)
      (by rw [tailPrimeFloor_length, hmatch.2.2]) hsize le_rfl le_rfl hCT hratio hfresh
  have hdense := (lowDensityOk_sound hnd hliftlow).mono hseed
  have hfull := knownTailLiftOk_sound hv hC hG (hT.symm ▸ hCT) hdense (hT.symm ▸ hcover) htail
  have hdiv : number b.minimum ∣ number (b.minimum ++ ys) := by
    rw [number_append]
    exact dvd_mul_right _ _
  have hsub := properDivisors_subset_of_dvd hw.1.pos hdiv
  apply hw.2
  rw [divisorSum_eq hv] at hmod
  apply pseudoperfect_of_central_and_modulus hw.1
    (hCm.trans (Nat.le_of_dvd hw.1.pos hdiv)) hfull _ hmod.1 hmod.2
  intro x hx hdx
  obtain ⟨s, hss, hsum⟩ := lowModulusOk_sound hnd hlowmod x hx hdx
  exact ⟨s, hss.trans (hseed.trans hsub), hsum⟩


end OddWeirdSubproblems
end

section
/-! Exclude a small abundance excess by restricting the cofactor to one residue class. -/

namespace OddWeirdSubproblems

/-- If a fixed divisor-sum factor divides both values of the abundance
equation, the two cofactors agree modulo that factor divided by its gcd
with the coefficient. The first member of this class at or above the
cofactor floor gives a lower bound. -/
theorem cofactor_ge_of_excess_residue {A S E L r t : ℕ}
    (hS : 0 < S) (hL : L ≤ t)
    (hr : S ∣ A * r + E) (ht : S ∣ A * t + E) :
    let M := S / Nat.gcd S A
    L + ((r % M + M - L % M) % M) ≤ t := by
  let M := S / Nat.gcd S A
  change L + ((r % M + M - L % M) % M) ≤ t
  have h0 : 0 < M := Nat.div_pos (Nat.le_of_dvd hS (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hS)
  have he : A * t ≡ A * r [MOD S] :=
    Nat.ModEq.add_right_cancel' E
      ((Nat.modEq_zero_iff_dvd.mpr ht).trans (Nat.modEq_zero_iff_dvd.mpr hr).symm)
  have hmod : t ≡ r [MOD M] := he.cancel_left_div_gcd hS
  have hLmod : L % M < M := Nat.mod_lt _ h0
  have hsum : L % M ≤ r % M + M := by omega
  have hLadd : t ≡ r % M + M [MOD M] := by
    calc
      t ≡ r [MOD M] := hmod
      _ ≡ r % M + 0 [MOD M] := by simpa using (Nat.mod_modEq r M).symm
      _ ≡ r % M + M [MOD M] := Nat.ModEq.rfl.add (Nat.modulus_modEq_zero.symm)
  have hsub : t - L ≡ r % M + M - L % M [MOD M] :=
    hLadd.sub hL hsum (Nat.mod_modEq L M).symm
  have hle := (show (r % M + M - L % M) % M = (t - L) % M from hsub.symm).trans_le
    (Nat.mod_le _ _)
  omega

/-- The bound rejects a hole when its first available residue exceeds
the cofactor ceiling. -/
theorem cofactor_residue_excludes {A S E L H r t : ℕ} (hS : 0 < S)
    (hL : L ≤ t) (hH : t ≤ H) (hr : S ∣ A * r + E)
    (hcut : let M := S / Nat.gcd S A
      H < L + ((r % M + M - L % M) % M)) :
    ¬ S ∣ A * t + E := by
  intro ht
  exact hcut.not_ge ((cofactor_ge_of_excess_residue hS hL hr ht).trans hH)


end OddWeirdSubproblems
end

section
/-! Bounded divisor palettes with certified exclusion of missing low excesses. -/

namespace OddWeirdSubproblems

open Finset

private theorem residue_number_of_fits_mul {ss : List Slot} {xs : Coordinates}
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

private theorem properSum_ratio_of_dvd {m u T : ℕ}
    (hm : 0 < m) (hu : 0 < u) (hdiv : m ∣ u)
    (hT : T = ∑ d ∈ m.properDivisors, d) (hratio : m ≤ 2 * T) :
    u ≤ 2 * ∑ d ∈ u.properDivisors, d := by
  have h := Nat.abundancyIndex_le_of_dvd hu.ne' hdiv
  rw [Nat.abundancyIndex, Nat.abundancyIndex, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_divisors_eq_sum_properDivisors_add_self, ← hT, Nat.cast_add, Nat.cast_add,
    div_le_div_iff₀ (by exact_mod_cast hm) (by exact_mod_cast hu)] at h
  have hr : (m : ℚ) ≤ 2 * T := by exact_mod_cast hratio
  have hs : (0 : ℚ) < m := by exact_mod_cast hm
  have hineq : (u : ℚ) ≤ 2 * ((∑ d ∈ u.properDivisors, d : ℕ) : ℚ) := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show (0 : ℚ) ≤ u by positivity),
      mul_pos (sub_pos.mpr hh) hs]
  exact_mod_cast hineq

private theorem odd_number_of_factors {xs : Coordinates}
    (h : ∀ x ∈ xs, Odd x.1) : Odd (number xs) := by
  induction xs with
  | nil => simp [number]
  | cons x xs ih =>
    rw [number_cons]
    exact (h x (by simp)).pow.mul (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem odd_of_fits {ss : List Slot} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits ss xs) (h : ∀ s ∈ ss, Odd s.prime) :
    ∀ x ∈ xs, Odd x.1 := by
  induction hfit with
  | nil => simp
  | @cons s x ss xs hx _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx.2.1 ▸ h s (by simp)
    · exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) y hy

private theorem odd_of_residue_tail {p : ℕ} {ys : Coordinates} (ht : TailFits p ys) :
    ∀ y ∈ ys, Odd y.1 := by
  induction ys generalizing p with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, _, _, ho, _, ht⟩ := ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ho
    · exact ih ht y hy

private def cofactorHoles (S M C bits : ℕ) : List ℕ :=
  ((List.range (C / M + 1)).map (M * ·)).filter fun e =>
    decide (0 < e ∧ e < C ∧ (¬ 4 ∣ S ∨ e % 4 = 2)) && !bits.testBit e

private theorem mem_cofactorHoles {S M C bits e : ℕ} (he : 0 < e) (hC : e < C)
    (hM : M ∣ e) (h4 : ¬ 4 ∣ S ∨ e % 4 = 2) (hb : bits.testBit e = false) :
    e ∈ cofactorHoles S M C bits := by
  simp only [cofactorHoles, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', he, hC, h4, hb, and_true]
  refine List.mem_map.mpr ⟨e / M, List.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.div_le_div_right hC.le)), ?_⟩
  exact Nat.mul_div_cancel' hM

private def cofactorResiduesOk (A S L H : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | e :: holes, r :: residues =>
    let M := S / Nat.gcd S A
    decide (S ∣ A * r + e ∧ H < L + ((r % M + M - L % M) % M)) &&
      cofactorResiduesOk A S L H holes residues
  | _, _ => false

private theorem cofactorResiduesOk_excludes {A S L H t : ℕ} {holes residues : List ℕ}
    (hS : 0 < S) (hL : L ≤ t) (hH : t ≤ H)
    (hok : cofactorResiduesOk A S L H holes residues = true) :
    ∀ e ∈ holes, ¬ S ∣ A * t + e := by
  induction holes generalizing residues with
  | nil => simp
  | cons head holes ih =>
    cases residues with
    | nil => simp [cofactorResiduesOk] at hok
    | cons r residues =>
      simp only [cofactorResiduesOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact cofactor_residue_excludes hS hL hH hok.1.1 hok.1.2
      · exact ih hok.2 e he

private def cofactorFixedSigma (b : Box) : ℕ :=
  ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

/-- The interval hypotheses for the core and every tail position, together
with one certified cofactor residue for each missing low excess. -/
def cofactorPaletteOk (B : ℕ) (b : Box) (G k : ℕ) (ceilings residues : List ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  let m := number b.minimum
  let T := divisorSum b.minimum - m
  let S := cofactorFixedSigma b
  let floors := tailPrimeFloor b.next b.remaining
  data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G &&
    decide (2 ≤ b.next ∧ Odd b.next ∧ 0 < G ∧ 0 < data.low ∧ data.low ≤ m ∧ 0 < S ∧
      2 * data.low ≤ divisorSum pre - number pre ∧ 2 * data.low ≤ T ∧ m ≤ 2 * T) &&
    b.slots.all (fun s => decide (Odd s.prime) && (s.fixed || decide (0 < s.exponent ∧
      s.prime * G + 2 * data.low ≤ divisorSum (b.minimum.erase s.minimum) + 1))) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    freshSizeLiftOk B data.low G m T floors ceilings &&
    cofactorResiduesOk (2 * m) S floors.prod ((B - 1) / m)
      (cofactorHoles S (Nat.gcd S (2 * m)) data.low (subsetBits data.seed)) residues

private theorem odd_excess_mod_four {n E S : ℕ} (hn : Odd n)
    (hS : S ∣ 2 * n + E) : ¬ 4 ∣ S ∨ E % 4 = 2 := by
  by_cases hs : 4 ∣ S
  · right
    obtain ⟨u, hu⟩ := hn
    obtain ⟨v, hv⟩ := hs.trans hS
    omega
  · exact Or.inl hs

theorem cofactorPaletteOk_closes {B : ℕ} {b : Box} {G k : ℕ}
    {ceilings residues : List ℕ}
    (hok : cofactorPaletteOk B b G k ceilings residues = true) : b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw _
  let m := number b.minimum
  let u := number xs
  let n := number (xs ++ ys)
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  let C := data.low
  let T := divisorSum b.minimum - m
  let S := cofactorFixedSigma b
  let floors := tailPrimeFloor b.next b.remaining
  simp only [cofactorPaletteOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hdata, hlow⟩, hP, hodd, hG, hC, hCm, hS, hpreT, hCT, hratio⟩, hslots⟩,
    hknown⟩, hfresh⟩, hresidue⟩ := hok
  have hxs := primeCoordinates_left hv
  have hvmin := minimum_valid hmatch.1 hxs
  have hm : 0 < m := number_pos hvmin.1
  have hu : 0 < u := number_pos hxs.1
  have hn : 0 < n := hw.1.pos
  have hnodd : Odd n :=
    odd_number_of_factors fun x hx => (List.mem_append.mp hx).elim
      (odd_of_fits hmatch.1 (fun s hs => (hslots s hs).1) x)
      (odd_of_residue_tail hmatch.2.1 x)
  obtain ⟨hcover, hnd, hseed⟩ := prefixCoverFromData hvmin hdata hpreT hC hG hlow hknown
  have hTm : (∑ d ∈ m.properDivisors, d) = T := properSum_of_validCoordinates hvmin
  have hdense : DenseLowSums m.properDivisors C G := (lowDensityOk_sound hnd hlow).mono hseed
  obtain ⟨extra, hExtra, hEq, hprimes⟩ := residue_number_of_fits_mul hmatch.1
  change u = m * extra at hEq
  have hmu : m ∣ u := ⟨extra, hEq⟩
  have hsub := properDivisors_subset_of_dvd hu hmu
  have hTu := properSum_of_validCoordinates hxs
  have hleT : T ≤ divisorSum xs - u := hTm ▸ hTu ▸ Finset.sum_le_sum_of_subset hsub
  have hratio' : u ≤ 2 * (divisorSum xs - u) :=
    hTu ▸ properSum_ratio_of_dvd hm hu hmu hTm.symm hratio
  have hcofactor (q : ℕ) (hp : q.Prime) (hd : q ∣ extra) :
      q ∣ m ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] m).divisors, d) + 1 := by
    obtain ⟨s, hs, hfix, hp'⟩ := hprimes q hp hd
    obtain ⟨he, hbudget⟩ := (hslots s hs).2.resolve_left (by simp [hfix])
    have hsm : (q, s.exponent) ∈ b.minimum := by
      exact List.mem_map.mpr ⟨s, hs, by simp [Slot.minimum, hp']⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨hrest, hq, hnot, hnumber⟩ := erase_coordinate hvmin hsm
    have hrest' : PrimeCoordinates rest := hrest
    have hnot' : ¬ q ∣ number rest := hnot
    change m = number rest * q ^ s.exponent at hnumber
    have hc : ordCompl[q] m = number rest := by
      rw [hnumber, Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq hnot']
    constructor
    · rw [hnumber]
      exact dvd_mul_of_dvd_right (dvd_pow_self q he.ne') _
    · rw [hc, ← divisorSum_eq hrest']
      simpa only [Slot.minimum, hp'] using hbudget
  have hcoverU : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [hEq]
    exact cover_mul_existing_prime_factors hm hExtra hG (hTm.symm ▸ hCT)
      (hTm.symm ▸ hcover) hdense hcofactor
  have htail : knownTailLiftOk C G xs ys = true :=
    freshSizeLiftOk_sound hP hmatch.2.1 (tailPrimeFloor_correct hodd hmatch.2.1 _)
      (by rw [tailPrimeFloor_length, hmatch.2.2]) hsize (Nat.le_of_dvd hu hmu) hleT
      (hCT.trans hleT) hratio' hfresh
  have hfull := knownTailLiftOk_sound hv hC hG (hTu.symm ▸ hCT.trans hleT)
    (hdense.mono hsub) hcoverU htail
  have heqN : n = m * (extra * number ys) := by
    change number (xs ++ ys) = _
    rw [number_append]
    change u * number ys = _
    rw [hEq, Nat.mul_assoc]
  have hdivN : m ∣ n := ⟨_, heqN⟩
  have hCN : C ≤ n := hCm.trans (Nat.le_of_dvd hn hdivN)
  have hsubN := properDivisors_subset_of_dvd hn hdivN
  let total := ∑ d ∈ n.properDivisors, d
  let E := total - n
  have ha : n < total := hw.1
  have hE : 0 < E := Nat.sub_pos_of_lt ha
  have hσ : divisorSum (xs ++ ys) = 2 * n + E := by
    rw [divisorSum_eq hv, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change total + n = _
    dsimp only [E]
    omega
  have hfixed : S ∣ 2 * n + E := by
    rw [← hσ, divisorSum_append]
    exact dvd_mul_of_dvd_left (fixedPowerSum_prod_dvd hmatch.1) _
  have hM : Nat.gcd S (2 * m) ∣ E := by
    have h1 := (Nat.gcd_dvd_left S (2 * m)).trans hfixed
    have h2 : Nat.gcd S (2 * m) ∣ 2 * n := by
      rw [heqN, ← Nat.mul_assoc]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    simpa using Nat.dvd_sub h1 h2
  have hAttained : HasSubsetSum n.properDivisors E := by
    by_cases hEC : E < C
    · by_cases hb : (subsetBits data.seed).testBit E = true
      · obtain ⟨ds, hds, hs⟩ := testBit_subsetBits hnd hb
        exact ⟨ds, hds.trans (hseed.trans hsubN), hs⟩
      · have hhole := mem_cofactorHoles hE hEC hM (odd_excess_mod_four hnodd hfixed)
          (Bool.eq_false_of_not_eq_true hb)
        let t := extra * number ys
        have hL : floors.prod ≤ t :=
          (tailPrimeFloor_product_le hodd hmatch.2.1 hmatch.2.2.ge).trans
            (Nat.le_mul_of_pos_left _ hExtra)
        have hH : t ≤ (B - 1) / m := by
          apply (Nat.le_div_iff_mul_le hm).mpr
          change n < B at hsize
          have hle : n ≤ B - 1 := by omega
          rwa [heqN, Nat.mul_comm] at hle
        have hselected : S ∣ 2 * m * t + E := by
          rw [Nat.mul_assoc, ← heqN]
          exact hfixed
        exact (cofactorResiduesOk_excludes hS hL hH hresidue E hhole hselected).elim
    · change Covered n.properDivisors C (total - C) at hfull
      exact hfull E (by omega) (by dsimp only [E]; omega)
  obtain ⟨ds, hds, hs⟩ := hAttained
  apply hw.2
  refine ⟨hn, n.properDivisors \ ds, Finset.sdiff_subset, ?_⟩
  have hsum := Finset.sum_sdiff (f := fun d : ℕ => d) hds
  change _ + _ = total at hsum
  dsimp only [E] at hs
  omega


end OddWeirdSubproblems
end

section
namespace Rank12ParentReplay
open OddWeirdSubproblems

inductive Tree where
  | size | ratio | primitive
  | palette (k gap : Nat) (ceilings residues : List Nat)
  | exponent (index : Nat) (fixed raised : Tree)
  | prime (taken skipped : Tree)
  | composite (skipped : Tree)
  | cut (index : Nat)

def check (cuts : List Box) : Tree → Box → Bool
  | .size, b => decide (10^21 ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod)
  | .ratio, b => decide (rankedUpperNum b ≤ 2 * rankedUpperDen b)
  | .primitive, b => decide (0 < b.remaining ∧ 2 * number b.minimum ≤ divisorSum b.minimum)
  | .palette k g cs rs, b => cofactorPaletteOk (10^21) b g k cs rs
  | .exponent i fixed raised, b =>
    match b.slots[i]? with
    | none => false
    | some s => !s.fixed &&
      check cuts fixed {b with slots := b.slots.set i {s with fixed := true}} &&
      check cuts raised {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
  | .prime taken skipped, ⟨ss,p,r+1⟩ =>
    check cuts taken ⟨ss ++ [⟨p,1,false⟩],p+2,r⟩ && check cuts skipped ⟨ss,p+2,r+1⟩
  | .composite skipped, ⟨ss,p,r+1⟩ =>
    decide (¬ Nat.Prime p) && check cuts skipped ⟨ss,p+2,r+1⟩
  | .prime .., ⟨_,_,0⟩ | .composite .., ⟨_,_,0⟩ => false
  | .cut i, b =>
    match cuts[i]? with
    | some c => boxEqual b c
    | none => false

theorem sound {cuts : List Box} (closed : ∀ c ∈ cuts, c.ClosedBelow (10^21))
    (t : Tree) (b : Box) (hp : 1 < b.next) (ho : Odd b.next)
    (ok : check cuts t b = true) : b.ClosedBelow (10^21) := by
  induction t generalizing b with
  | size => exact closeBelow_of_ranked_minimum_ge ho (of_decide_eq_true ok)
  | ratio => exact closedBelow_of_closed (close_of_ranked_upper hp ho (of_decide_eq_true ok)) _
  | primitive =>
    obtain ⟨hr,h⟩ := of_decide_eq_true ok
    exact closedBelow_of_closed (close_minimum_with_tail hr h) _
  | palette k g cs rs => exact cofactorPaletteOk_closes ok
  | exponent i fixed raised ihf ihr =>
    simp only [check] at ok
    split at ok
    next => contradiction
    next s hs =>
      simp only [Bool.and_eq_true] at ok
      obtain ⟨⟨hf,h₁⟩,h₂⟩ := ok
      apply closeBelow_split_slot hs (by simpa using hf)
      · exact ihf _ hp ho h₁
      · exact ihr _ hp ho h₂
  | prime taken skipped iht ihs =>
    obtain ⟨ss,p,_|r⟩ := b
    · contradiction
    · have hp' : 1 < p+2 := by omega
      have ho' : Odd (p+2) := by rcases ho with ⟨j,hj⟩; exact ⟨j+1,by dsimp at hj; omega⟩
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ok
      exact closeBelow_split_next ho (ihs _ hp' ho' h₂) (fun _ => iht _ hp' ho' h₁)
  | composite skipped ih =>
    obtain ⟨ss,p,_|r⟩ := b
    · contradiction
    · have hp' : 1 < p+2 := by omega
      have ho' : Odd (p+2) := by rcases ho with ⟨j,hj⟩; exact ⟨j+1,by dsimp at hj; omega⟩
      obtain ⟨hn,h⟩ := Bool.and_eq_true_iff.mp ok
      exact closeBelow_split_next ho (ih _ hp' ho' h) (fun hprime => (of_decide_eq_true hn hprime).elim)
  | cut i =>
    simp only [check] at ok
    split at ok
    next c h =>
      have heq := (boxEqual_iff_eq b c).mp ok
      subst c
      exact closed b (List.mem_of_getElem? h)
    next => contradiction

end Rank12ParentReplay
end

namespace RankTwelveExport
open OddWeirdSubproblems
abbrev RawBox := List (ℕ × ℕ × Bool) × ℕ × ℕ
def decode (b : RawBox) : Box :=
  ⟨b.1.map (fun s => ⟨s.1, s.2.1, s.2.2⟩), b.2.1, b.2.2⟩
def fitsBox := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) (xs ys : List (ℕ × ℕ)) => List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) b.1 xs ∧ (ys.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) p => p ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)) (fun _ => True)) b.2.1 ∧ ys.length = b.2.2
def closed := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) => ∀ (xs ys : List (ℕ × ℕ)), fitsBox b xs ys → ((∀ x ∈ xs ++ ys, Nat.Prime x.1) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) → let n := ((xs ++ ys).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod; n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
theorem tail_iff (ys : Coordinates) (p : ℕ) :
    (ys.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) p => p ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)) (fun _ => True)) p ↔ TailFits p ys := by
  induction ys generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    simp only [List.foldr_cons, TailFits, ih]
theorem fitsBox_iff (b : RawBox) (xs ys : Coordinates) :
    fitsBox b xs ys ↔ (decode b).Matches xs ys := by
  simp only [fitsBox, decode, Box.Matches, List.forall₂_map_left_iff, Slot.Fits, tail_iff]
theorem closed_iff (b : RawBox) :
    closed b ↔ (decode b).ClosedBelow (10^21) := by
  unfold closed Box.ClosedBelow
  simp only [fitsBox_iff, PrimeCoordinates, number]
end RankTwelveExport

open OddWeirdSubproblems Rank12ParentReplay RankTwelveExport

namespace RankTwelveCertificate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3518 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],75,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime (.palette 4 3 [548, 1266, 14984] [8488375417, 5676531051]) (.prime (.palette 4 3 [545, 1230, 13884] [3136250939, 9408752817]) (.composite (.prime (.palette 4 3 [538, 1195, 12655] [15409997431, 6652801893]) (.prime (.palette 4 3 [534, 1163, 10662] [1511239313, 4533717939]) (.composite (.prime (.palette 4 3 [528, 1078, 8872] [18094173709, 14705330727]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [508, 1001, 7317] [18904223171, 17135479113]) (.composite (.prime (.palette 4 3 [503, 964, 6686] [6846588607, 751170621]) (.composite (.composite (.prime (.palette 4 3 [495, 935, 5878] [12468872341, 17618021823]) (.prime (.palette 4 3 [493, 897, 5333] [2466348503, 7399045509]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [481, 861, 4721] [4957009033, 14871027099]) (.prime (.palette 4 3 [479, 838, 4316] [8298661067, 5107388001]) (.composite (.composite (.prime (.palette 4 3 [473, 807, 3902] [16174245281, 8945545443]) (.composite (.composite (.prime (.palette 4 3 [467, 782, 3541] [16914300959, 11165712477]) (.composite (.prime (.palette 4 3 [463, 759, 3225] [13546803451, 1063219953]) (.composite (.composite (.prime (.palette 4 3 [458, 733, 2975] [2553557329, 7660671987]) (.composite (.composite (.prime (.palette 4 3 [453, 717, 2695] [12306985423, 17132361069]) (.prime (.palette 4 3 [451, 694, 2499] [15778862057, 7759395771]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [443, 672, 2296] [6664326787, 204385161]) (.prime (.palette 4 3 [442, 662, 2204] [750966269, 2252898807]) (.composite (.prime (.palette 4 3 [439, 652, 2016] [19318916761, 18379559883]) (.prime (.palette 4 3 [437, 630, 1781] [6694734683, 295608849]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [429, 595, 1561] [11003232047, 13221100941]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [421, 574, 1438] [10322391779, 11178580137]) (.composite (.prime (.palette 4 3 [418, 566, 1377] [16504232671, 9935507613]) (.prime (.palette 4 3 [417, 559, 1307] [14372590073, 3540579819]) (.composite (.prime (.palette 4 3 [415, 547, 1242] [11408103349, 14435714847]) (.composite (.composite (.prime (.palette 4 3 [411, 538, 1153] [19649846803, 19372350009]) (.prime (.palette 4 3 [410, 525, 1072] [9058762637, 7387692711]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [405, 508, 983] [13191680167, 19786445301]) (.composite (.composite (.prime (.palette 4 3 [401, 496, 917] [6646830781, 151897143]) (.composite (.composite (.prime (.palette 4 3 [398, 485, 869] [2131167259, 6393501777]) (.composite (.composite (.prime (.palette 4 3 [395, 478, 826] [7085953393, 1469264979]) (.prime (.palette 4 3 [394, 471, 790] [7179699827, 1750504281]) (.palette 4 3 [359, 391, 462, 757] [6416323517, 19248970551])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3519 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨53,1,true⟩],75,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.palette 4 3 [555, 1436, 23188] [5790396013, 17371188039]) (.composite (.prime (.palette 4 3 [546, 1353, 18885] [7852160369, 23556481107]) (.composite (.composite (.prime (.palette 4 3 [533, 1252, 15520] [7322801243, 21968403729]) (.composite (.composite (.composite (.prime (.palette 4 3 [518, 1175, 13410] [20238901891, 12144699273]) (.composite (.prime (.palette 4 3 [511, 1140, 12157] [17273261927, 3247779381]) (.prime (.palette 4 3 [508, 1108, 11264] [23775665509, 22754990127]) (.composite (.prime (.palette 4 3 [501, 1077, 10268] [23567771561, 22131308283]) (.prime (.palette 4 3 [498, 1048, 8651] [18010765903, 5460291309]) (.composite (.prime (.palette 4 3 [492, 971, 7198] [18447818579, 6771449337]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [474, 901, 5937] [19665083101, 10423242903]) (.composite (.prime (.palette 4 3 [469, 868, 5424] [7014315617, 21042946851]) (.composite (.composite (.prime (.palette 4 3 [462, 842, 4769] [3870797771, 11612393313]) (.prime (.palette 4 3 [460, 808, 4327] [13948830793, 17560489179]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [449, 775, 3831] [14153620823, 18174859269]) (.prime (.palette 4 3 [447, 755, 3501] [22329547477, 18416636031]) (.composite (.composite (.prime (.palette 4 3 [441, 727, 3166] [11730850111, 10906547133]) (.composite (.composite (.prime (.palette 4 3 [436, 705, 2873] [3998339329, 11995017987]) (.composite (.prime (.palette 4 3 [432, 684, 2616] [23244118181, 21160348143]) (.composite (.composite (.prime (.palette 4 3 [427, 661, 2414] [2784550799, 8353652397]) (.composite (.composite (.prime (.palette 4 3 [422, 646, 2186] [8389605713, 882813939]) (.prime (.palette 4 3 [421, 625, 2028] [9101963767, 3019888101]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [413, 605, 1863] [19051872797, 8583611991]) (.prime (.palette 4 3 [412, 596, 1788] [2747664739, 8242994217]) (.composite (.prime (.palette 4 3 [409, 587, 1635] [8732555591, 1911663573]) (.prime (.palette 4 3 [408, 567, 1445] [21214933573, 15072794319]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [400, 536, 1266] [441475057, 1324425171]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [392, 517, 1167] [5863010749, 17589032247]) (.composite (.prime (.palette 4 3 [390, 510, 1117] [16886324801, 2086968003]) (.prime (.palette 4 3 [389, 503, 1061] [13239116263, 15431345589]) (.composite (.prime (.palette 4 3 [387, 492, 1008] [16451483819, 782445057]) (.composite (.composite (.prime (.palette 4 3 [383, 484, 936] [21424074893, 15700218279]) (.prime (.palette 4 3 [382, 472, 870] [12882222547, 14360664441]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [377, 458, 797] [13723584377, 16884749931]) (.composite (.composite (.prime (.palette 4 3 [374, 447, 744] [13403189411, 15923565033]) (.composite (.composite (.prime (.palette 4 3 [371, 437, 705] [15221284229, 21377849487]) (.composite (.composite (.prime (.palette 4 3 [369, 430, 670] [17951382383, 5282140749]) (.prime (.palette 4 3 [368, 424, 641] [3211451437, 9634354311]) .ratio))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3520 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],45,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨53,1,true⟩],75,4⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3519,(by simp)⟩) (.composite (.prime (.exponent 7 (.palette 4 3 [351, 660, 2209, 80001] [20989199473, 19792481619]) (.palette 4 3 [134, 182, 322, 1702] [437009759, 411547677])) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime (.palette 4 3 [575, 1615, 33049] [1654045637, 4962136911]) (.prime (.palette 4 3 [570, 1531, 28271] [7264373899, 21793121697]) (.cut 0))))))))))) (.palette 4 3 [126, 162, 266, 1058] [391376759, 274648677])) (.composite (.composite (.prime (.exponent 7 (.prime .primitive (.composite (.composite (.prime (.palette 4 3 [566, 1598, 35006] [10388007727, 4179575181]) (.composite (.prime (.palette 4 3 [555, 1531, 29688] [23485023179, 16486173537]) (.prime (.palette 4 3 [550, 1451, 25396] [19514748133, 4575348399]) (.composite (.composite (.prime (.palette 4 3 [535, 1361, 20830] [2320151971, 6960455913]) (.composite (.prime (.palette 4 3 [527, 1282, 16965] [23015622623, 15077971869]) (.composite (.composite (.prime (.palette 4 3 [514, 1186, 13941] [14490498581, 16487047743]) (.composite (.composite (.composite (.prime (.palette 4 3 [500, 1113, 12046] [19415589997, 4277873991]) (.composite (.prime (.palette 4 3 [493, 1080, 10920] [26127492809, 24413582427]) (.prime (.palette 4 3 [490, 1050, 10119] [21952373803, 11888225409]) (.composite (.prime (.palette 4 3 [484, 1020, 9223] [18609813287, 1860543861]) (.prime (.palette 4 3 [481, 993, 7771] [24457442401, 19403431203]) (.composite (.prime (.palette 4 3 [475, 920, 6466] [6875662493, 20626987479]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [457, 854, 5333] [4630383667, 13891151001]) (.composite (.prime (.palette 4 3 [452, 823, 4872] [10874630639, 5639443917]) (.composite (.composite (.prime (.palette 4 3 [446, 798, 4284] [550030757, 1650092271]) (.prime (.palette 4 3 [443, 766, 3887] [5395434631, 16186303893]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [433, 735, 3441] [18797204441, 2422717323]) (.prime (.palette 4 3 [431, 716, 3145] [6932412859, 20797238577]) (.composite (.composite (.prime (.palette 4 3 [426, 689, 2844] [14745626737, 17252432211]) (.composite (.composite (.prime (.palette 4 3 [420, 668, 2581] [25956804943, 23901518829]) (.composite (.prime (.palette 4 3 [417, 648, 2350] [25819835627, 23490610881]) (.composite (.composite (.prime (.palette 4 3 [412, 626, 2168] [14941664033, 17840544099]) (.composite (.composite (.prime (.palette 4 3 [407, 612, 1964] [12933315071, 11815497213]) (.prime (.palette 4 3 [406, 592, 1821] [14579429689, 16753841067]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [399, 574, 1673] [18760902899, 2313812697]) (.prime (.palette 4 3 [397, 565, 1606] [25976726413, 23961283239]) (.composite (.prime (.palette 4 3 [395, 556, 1469] [23257649897, 15804053691]) (.prime (.palette 4 3 [393, 538, 1298] [2683868491, 8051605473]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [386, 508, 1138] [11739194719, 8233136157]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [379, 490, 1048] [5541190483, 16623571449]) (.composite (.prime (.palette 4 3 [376, 483, 1003] [26603159567, 25840582701]) (.prime (.palette 4 3 [375, 477, 953] [3157122121, 9471366363]) (.composite (.prime (.palette 4 3 [373, 467, 905] [22096267973, 12319907919]) (.composite (.composite (.prime (.palette 4 3 [370, 459, 840] [9686457731, 2074925193]) .ratio)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 3 [119, 150, 224, 710] [630251132951, 298221226053]) .size)) (.prime (.palette 4 3 [329, 559, 1572, 33858] []) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 3 [532, 1437, 26143] [26292532483, 17712848649]) (.prime (.palette 4 3 [527, 1362, 22364] [28085808941, 23092678023]) (.composite (.composite (.prime (.palette 4 3 [513, 1277, 18343] [2338471067, 7015413201]) (.composite (.prime (.palette 4 3 [505, 1203, 14939] [30228911671, 29521986213]) (.composite (.composite (.prime (.palette 4 3 [493, 1113, 12277] [12384387037, 6570786711]) (.composite (.composite (.composite (.prime (.palette 4 3 [479, 1045, 10608] [29018798069, 25891645407]) (.composite (.prime (.palette 4 3 [473, 1014, 9616] [4857058993, 14571176979]) (.prime (.palette 4 3 [470, 985, 8911] [7731909731, 23195729193]) (.composite (.prime (.palette 4 3 [464, 958, 8122] [27450027199, 21185332797]) (.prime (.palette 4 3 [461, 932, 6843] [1694855177, 5084565531]) (.composite (.prime (.palette 4 3 [455, 863, 5694] [24098020261, 11129311983]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [438, 802, 4696] [3862700459, 11588101377]) (.composite (.prime (.palette 4 3 [433, 772, 4291] [21954108103, 4697575509]) (.composite (.composite (.prime (.palette 4 3 [427, 749, 3772] [22555217389, 6500903367]) (.prime (.palette 4 3 [425, 718, 3422] [22230681887, 5527296861]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [415, 689, 3030] [4523873857, 13571621571]) (.prime (.palette 4 3 [413, 671, 2770] [26134909043, 17239978329]) (.composite (.composite (.prime (.palette 4 3 [408, 646, 2504] [2540228249, 7620684747]) (.composite (.composite (.prime (.palette 4 3 [403, 627, 2273] [30402390311, 30042422133]) (.composite (.prime (.palette 4 3 [400, 608, 2069] [13742054179, 10643788137]) (.composite (.composite (.prime (.palette 4 3 [395, 587, 1909] [6901488841, 20704466523]) (.composite (.composite (.prime (.palette 4 3 [391, 574, 1729] [30076775767, 29065578501]) (.prime (.palette 4 3 [389, 556, 1604] [28223765153, 23506546659]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [382, 538, 1474] [21622332523, 3702248769]) (.prime (.palette 4 3 [381, 530, 1414] [21398266901, 3030051903]) (.composite (.prime (.palette 4 3 [378, 522, 1294] [12425557969, 6694299507]) (.prime (.palette 4 3 [377, 504, 1143] [1235698307, 3707094921]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [370, 476, 1002] [1020481463, 3061444389]) .ratio)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.palette 4 3 [112, 131, 175, 390] [300508679, 2044437])) (.composite (.prime (.exponent 7 (.palette 4 3 [317, 517, 1323, 21104] [14806409161, 12037889883]) (.exponent 7 (.palette 4 3 [109, 124, 157, 297] [99259201391, 297777604173]) .size)) (.prime (.exponent 7 (.palette 4 3 [314, 499, 1224, 16835] [14425397447, 9995373141]) (.palette 4 3 [107, 119, 143, 230] [357789839, 173887917])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [308, 478, 1108, 12670] [19956358289, 23889810867]) (.exponent 7 (.palette 4 3 [103, 111, 124, 160] []) .size)) (.composite (.prime (.exponent 7 (.palette 4 3 [304, 459, 1000, 9910] []) (.palette 4 3 [101, 105, 109, 119] [72299879, 216899637])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [299, 436, 906, 7986] [31913752279, 14787912837]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [293, 418, 843, 6642] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [290, 410, 802, 5911] [19599208531, 12924063993]) .size) (.prime (.exponent 7 (.palette 4 3 [288, 402, 772, 5283] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [286, 394, 737, 4285] [34791732733, 7231185399]) .size) (.prime (.exponent 7 (.palette 4 3 [284, 387, 677, 3500] [35300397659, 6958216977]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [282, 368, 617, 2784] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [274, 350, 560, 2263] [10544009153, 31632027459]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [272, 341, 536, 1929] [37151572501, 52088931903]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [268, 335, 502, 1673] []) .size) (.prime (.exponent 7 (.palette 4 3 [268, 325, 478, 1460] []) .size) .ratio)))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3521 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],45,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [307, 532, 1574, 37015] [8992745171, 26978235513]) (.palette 4 3 [113, 141, 216, 698] [526072807, 228996021])) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 3 [508, 1400, 27631] []) (.composite (.composite (.prime (.palette 4 3 [492, 1298, 23089] [33836112671, 20554994013]) (.composite (.prime (.palette 4 3 [483, 1243, 19581] [2284966267, 6854898801]) (.prime (.palette 4 3 [478, 1179, 16750] [33827437109, 20528967327]) (.composite (.composite (.prime (.palette 4 3 [466, 1105, 13739] [23060457683, 28704701049]) (.composite (.prime (.palette 4 3 [458, 1041, 11189] [13171036879, 39513110637]) (.composite (.composite (.prime (.palette 4 3 [448, 963, 9195] [15011866213, 4558926639]) (.composite (.composite (.composite (.prime (.palette 4 3 [435, 904, 7945] [17112056381, 10859497143]) (.composite (.prime (.palette 4 3 [429, 877, 7203] [38476103257, 34474965771]) (.prime (.palette 4 3 [426, 852, 6674] [4718893019, 14156679057]) (.composite (.prime (.palette 4 3 [421, 829, 6083] [22321958551, 26489203653]) (.prime (.palette 4 3 [418, 806, 5125] [35652169073, 26003163219]) (.composite (.prime (.palette 4 3 [413, 747, 4264] [34390145389, 22217092167]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [398, 694, 3517] [13388552291, 40165656873]) (.composite (.prime (.palette 4 3 [394, 668, 3214] [12052794847, 36158384541]) (.composite (.composite (.prime (.palette 4 3 [388, 648, 2825] [12706735861, 38120207583]) (.prime (.palette 4 3 [386, 622, 2563] [7864719863, 23594159589]) .ratio)))))))))))))))))))))))))))))))))))))))) (.palette 4 3 [107, 130, 182, 468] [577228423, 382462869])) (.prime (.palette 4 3 [296, 487, 1276, 22332] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [289, 463, 1167, 17243] [37259722789, 20032045167]) (.exponent 7 (.palette 4 3 [101, 114, 142, 257] []) .size)) (.composite (.prime (.exponent 7 (.palette 4 3 [285, 450, 1074, 13919] [37668996953, 15862978059]) (.exponent 7 (.palette 4 3 [98, 108, 127, 196] [628118498143, 1884355494429]) .size)) (.prime (.exponent 7 (.palette 4 3 [283, 434, 994, 11104] [21906418231, 15798025893]) (.palette 4 3 [97, 103, 116, 152] [623531647, 521372541])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [278, 416, 900, 8356] [51821275297, 47526033891]) (.palette 4 3 [93, 97, 101, 105] [254614543, 89232429])) (.composite (.prime (.exponent 7 (.palette 4 3 [274, 400, 812, 6536] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [270, 379, 736, 5267] [15451658567, 46354975701]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [264, 364, 684, 4381] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [261, 356, 651, 3898] [51968466563, 18284714889]) .size) (.prime (.exponent 7 (.palette 4 3 [260, 350, 627, 3484] []) .size) .ratio)))))))))))))))))))))))))))) (.exponent 6 (.palette 4 3 [100, 117, 147, 229, 787] [14109478529, 10607654787]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [290, 488, 1318, 24503] [36183427943, 17477771829]) (.exponent 7 (.palette 4 3 [104, 125, 171, 415] [1632522068677, 2210168164431]) .size)) (.prime (.palette 4 3 [287, 468, 1202, 19803] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [281, 445, 1099, 15291] [17137363711, 51412091133]) (.palette 4 3 [98, 109, 134, 228] [165162133, 495486399])) (.composite (.prime (.exponent 7 (.palette 4 3 [277, 432, 1012, 12343] [26989411547, 26324727441]) (.palette 4 3 [95, 104, 120, 173] [380132557, 381460071])) (.prime (.exponent 7 (.palette 4 3 [275, 417, 936, 9847] [52157818069, 44150689407]) (.palette 4 3 [94, 99, 109, 134] [704094253, 594407559])) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 3 [399, 847, 7410] [8307329441, 24921988323]) (.composite (.composite (.prime (.palette 4 3 [390, 784, 6090] [48678750827, 24606236481]) (.composite (.composite (.composite (.prime (.palette 4 3 [379, 736, 5262] [2100910099, 6302730297]) (.composite (.prime (.palette 4 3 [374, 714, 4770] [22456421303, 6654255909]) (.prime (.palette 4 3 [372, 694, 4420] [59746204501, 57808597503]) (.composite (.prime (.palette 4 3 [367, 674, 4029] [57512701529, 51108088587]) (.prime (.palette 4 3 [365, 656, 3394] [30277556767, 30117662301]) .ratio))))))))))))))) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [266, 384, 765, 5796] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [262, 364, 693, 4671] [58522691333, 38959305999]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [256, 349, 644, 3885] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [253, 342, 613, 3457] [30018678137, 12644399211]) .size) .ratio)))))))))))))))))))))))) (.exponent 6 (.palette 4 3 [95, 107, 130, 181, 462] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [280, 451, 1139, 17790] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [273, 429, 1041, 13736] [35318479537, 48613486611]) (.exponent 7 (.palette 4 3 [95, 105, 127, 205] []) .size)) (.composite (.prime (.exponent 7 (.palette 4 3 [269, 417, 959, 11088] [46678406549, 18605203647]) (.palette 4 3 [92, 100, 113, 156] [693073219, 392691657])) (.prime (.exponent 7 (.palette 4 3 [268, 402, 887, 8845] [6239752123, 18719256369]) (.palette 4 3 [91, 96, 103, 121] [328058851, 140912553])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [262, 385, 803, 6657] [44940263101, 67359669303]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [259, 370, 725, 5207] []) .size) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.composite (.prime (.palette 4 3 [352, 657, 4196] [18018886763, 54056660289]) (.composite (.prime (.palette 4 3 [347, 637, 3803] [34588004911, 27870254733]) (.prime (.palette 4 3 [345, 619, 3524] [29495397437, 12592432311]) .ratio))))))) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [249, 337, 611, 3490] []) .size) .ratio))))))))))))))))))) (.exponent 6 (.palette 4 3 [91, 101, 116, 148, 301] [29266004681, 38031383643]) .size)) (.prime (.palette 4 3 [205, 271, 424, 1024, 13286] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 3 [261, 400, 900, 9764] [27572366173, 13906756119]) (.palette 4 3 [90, 96, 106, 137] [563330363, 734291889])) (.prime (.exponent 7 (.palette 4 3 [259, 386, 832, 7789] [46847366771, 69820359513]) (.palette 4 3 [88, 92, 97, 106] [248027, 744081])) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 3 [369, 754, 5862] [13216893319, 39650679957]) (.composite (.composite (.prime (.palette 4 3 [361, 697, 4817] [75895970893, 74776040679]) (.composite (.composite (.composite (.prime (.palette 4 3 [351, 654, 4162] [59389837541, 25257640623]) (.composite (.prime (.palette 4 3 [346, 635, 3773] [13132375777, 39397127331]) (.prime (.palette 4 3 [344, 617, 3496] [3227599859, 9682799577]) .ratio)))))))))))) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [251, 355, 680, 4585] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [247, 337, 616, 3695] [13104708547, 39314125641]) .size) .ratio))))))))))) (.exponent 6 (.palette 4 3 [86, 91, 98, 109, 145] []) .size)) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 3 [255, 378, 808, 7350] [74266283167, 73035163101]) (.palette 4 3 [87, 90, 94, 100] [892589479, 653934837])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [250, 362, 732, 5532] [18721655929, 56164967787]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [247, 348, 661, 4327] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [243, 331, 599, 3486] [8090710319, 24272130957]) .size) .ratio))))))))) (.exponent 6 (.palette 4 3 [84, 88, 91, 95, 103] [58909060721, 33006887763]) .size)) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [249, 359, 722, 5380] [6503151383, 19509454149]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [246, 345, 651, 4208] []) .size) .ratio))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 3 [241, 336, 626, 3888] []) .size) .ratio)) .size) .ratio)))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3522 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],33,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],45,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3521,(by simp)⟩) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [226, 347, 698, 2692, 136831] []) (.exponent 6 (.palette 4 3 [110, 141, 209, 442, 3698] []) (.exponent 6 (.palette 4 3 [53, 57, 62, 72, 99] []) .size))) (.composite (.prime (.exponent 6 (.palette 4 3 [222, 335, 644, 2250, 85809] []) (.exponent 6 (.prime (.palette 4 3 [132, 187, 351, 2092] [16417500467, 821039001]) (.composite (.prime (.palette 4 3 [129, 174, 299, 1475] [2654786623, 7964359869]) (.composite (.composite (.prime (.palette 4 3 [125, 161, 263, 1034] [21087168877, 14830044231]) (.composite (.composite (.prime (.palette 4 3 [122, 154, 234, 772] [17711402659, 4702745577]) (.prime (.palette 4 3 [121, 147, 213, 624] []) (.composite (.composite (.prime (.palette 4 3 [118, 140, 195, 482] [5476601243, 16429803729]) (.composite (.prime (.palette 4 3 [116, 136, 179, 389] [6873393511, 20620180533]) (.prime (.palette 4 3 [116, 131, 166, 310] [17963641097, 5459460891]) (.composite (.composite (.prime (.palette 4 3 [113, 126, 150, 233] [15986257439, 23743041117]) (.composite (.prime (.palette 4 3 [112, 121, 135, 182] [1503312907, 4509938721]) (.composite (.composite (.prime (.palette 4 3 [110, 115, 123, 147] [10925006329, 8559287787]) (.palette 4 3 [105, 108, 110, 114, 122] [3696315281, 11088945843]))))))))))))))))))))))))) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 3 [323, 592, 1875, 57675] [24231155341, 13327680423]) (.exponent 7 (.palette 4 3 [123, 164, 273, 1227] [717365312003, 756381580809]) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [314, 548, 1646, 40458] [31008933559, 26240291877]) (.palette 4 3 [116, 146, 226, 763] [538403003, 378421809])) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 3 [523, 1464, 30201] []) (.composite (.composite (.prime (.palette 4 3 [507, 1357, 25237] [16274663059, 11720373177]) (.composite (.prime (.palette 4 3 [497, 1300, 21403] [9086746943, 27260240829]) (.prime (.palette 4 3 [493, 1232, 18309] [4263376561, 12790129683]) (.composite (.composite (.prime (.palette 4 3 [480, 1156, 15017] [182247607, 546742821]) (.composite (.prime (.palette 4 3 [472, 1089, 12230] [32359733891, 22871969673]) (.composite (.composite (.prime (.palette 4 3 [461, 1007, 10051] [34764018977, 30084824931]) (.composite (.composite (.composite (.prime (.palette 4 3 [448, 945, 8684] [13918842649, 4652911947]) (.composite (.prime (.palette 4 3 [442, 917, 7873] [21816939653, 28347202959]) (.prime (.palette 4 3 [439, 891, 7295] [29318353951, 13747829853]) (.composite (.prime (.palette 4 3 [434, 866, 6649] [35851121579, 33346132737]) (.prime (.palette 4 3 [431, 843, 5602] [5238089917, 15714269751]) (.composite (.prime (.palette 4 3 [426, 781, 4661] [24097004681, 35187398043]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [410, 725, 3845] [7417228039, 22251684117]) (.composite (.prime (.palette 4 3 [405, 698, 3513] [9173383763, 27520151289]) (.composite (.composite (.prime (.palette 4 3 [399, 678, 3088] [1730067569, 5190202707]) (.prime (.palette 4 3 [398, 650, 2802] [6243026827, 18729080481]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [388, 624, 2481] [843680597, 2531041791]) (.prime (.palette 4 3 [387, 608, 2267] [28844507503, 12326290509]) .ratio)))))))))))))))))))))))))))))))))))))))))))))) (.palette 4 3 [110, 134, 190, 511] [202101467, 606304401])) (.prime (.palette 4 3 [303, 502, 1334, 24409] []) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 3 [477, 1220, 18847] [26867381911, 38551380933]) (.prime (.palette 4 3 [472, 1156, 16122] [3089774297, 9269322891]) (.composite (.composite (.prime (.palette 4 3 [460, 1084, 13224] [9242565839, 27727697517]) (.composite (.prime (.palette 4 3 [453, 1022, 10770] [16903312507, 8659172721]) (.composite (.composite (.prime (.palette 4 3 [442, 945, 8850] [12928880329, 38786640987]) (.composite (.composite (.composite (.prime (.palette 4 3 [430, 887, 7647] [15764198273, 5241830019]) (.composite (.prime (.palette 4 3 [424, 861, 6933] [567826381, 1703479143]) (.prime (.palette 4 3 [421, 836, 6424] [9130257527, 27390772581]) (.composite (.prime (.palette 4 3 [416, 813, 5855] [7609946083, 22829838249]) (.prime (.palette 4 3 [413, 791, 4933] [10556608709, 31669826127]) (.composite (.prime (.palette 4 3 [408, 733, 4105] [23951757937, 29804509011]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [393, 681, 3385] [3762662303, 11287986909]) (.composite (.prime (.palette 4 3 [389, 655, 3093] [3647771851, 10943315553]) (.composite (.composite (.prime (.palette 4 3 [383, 636, 2719] [12082332313, 36246996939]) (.prime (.palette 4 3 [381, 610, 2467] [24916995779, 32700222537]) .ratio)))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 3 [103, 117, 149, 281] []) .size)) (.composite (.prime (.exponent 7 (.prime (.palette 4 3 [463, 1123, 15214] [42109663069, 37280310807]) (.composite (.composite (.prime (.palette 4 3 [451, 1053, 12479] [27639476203, 38394089409]) (.composite (.prime (.palette 4 3 [444, 992, 10163] [40791274439, 33325144917]) (.composite (.composite (.prime (.palette 4 3 [434, 918, 8352] [37040753933, 22073583399]) (.composite (.composite (.composite (.prime (.palette 4 3 [421, 862, 7217] [6445018021, 19335054063]) (.composite (.prime (.palette 4 3 [416, 836, 6542] [26909016737, 36202711011]) (.prime (.palette 4 3 [413, 812, 6062] [22063760179, 21666941337]) (.composite (.prime (.palette 4 3 [408, 790, 5525] [24983984591, 30427614573]) (.prime (.palette 4 3 [405, 768, 4655] [29018844793, 42532195179]) (.composite (.prime (.palette 4 3 [400, 712, 3873] [28385649749, 40632610047]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [385, 661, 3195] [2819060731, 8457182193]) (.composite (.prime (.palette 4 3 [381, 637, 2919] [9190711127, 27572133381]) (.composite (.composite (.prime (.palette 4 3 [376, 618, 2566] [7813212701, 23439638103]) .ratio))))))))))))))))))))))))))))))))) (.palette 4 3 [100, 112, 133, 214] [574433747, 486514041])) (.prime (.exponent 7 (.palette 4 3 [290, 447, 1039, 12137] [14076074699, 42228224097]) (.exponent 7 (.palette 4 3 [99, 107, 121, 166] [2695643458163, 1404569132889]) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [284, 428, 941, 9134] [47856224813, 44625698439]) (.palette 4 3 [95, 99, 105, 115] [284836547, 236116041])) (.composite (.prime (.exponent 7 (.palette 4 3 [280, 412, 849, 7144] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [276, 391, 770, 5757] [47481855643, 31134718929]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [270, 375, 715, 4788] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [267, 367, 681, 4261] [59069749927, 51056955381]) .size) (.prime (.exponent 7 (.palette 4 3 [266, 360, 656, 3809] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [263, 353, 626, 3089] [59675846761, 45454522683]) .size) .ratio)))))))))))))))))))))))))))))))) (.exponent 6 (.composite (.prime (.palette 4 3 [126, 169, 286, 1341] [18722126887, 2956422261]) (.composite (.composite (.prime (.palette 4 3 [122, 156, 251, 940] [5057083813, 15171251439]) (.composite (.composite (.prime (.palette 4 3 [119, 149, 223, 702] [14012372971, 15432139713]) (.prime (.palette 4 3 [118, 143, 203, 567] []) (.composite (.composite (.prime (.palette 4 3 [115, 136, 186, 438] [7177093667, 21531281001]) (.composite (.prime (.palette 4 3 [114, 132, 171, 353] [2276134159, 6828402477]) (.prime (.palette 4 3 [113, 127, 158, 282] [18249652193, 1538998179]) (.composite (.composite (.prime (.palette 4 3 [111, 122, 143, 212] [18884233991, 3442743573]) (.palette 4 3 [103, 109, 117, 129, 166] [1975650089, 5926950267]))))))))))))))))))) .size)) (.cut 0))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3523 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩],45,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [302, 521, 1523, 34627] [37634113849, 35187131307]) (.palette 4 3 [112, 138, 209, 653] [587883893, 324481119])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [294, 497, 1354, 25848] [8487271063, 25461813189]) (.palette 4 3 [106, 127, 176, 438] [595117397, 346181631])) (.prime (.palette 4 3 [291, 476, 1234, 20891] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [285, 453, 1128, 16131] [23412142511, 21304628493]) (.palette 4 3 [99, 111, 137, 240] [617936933, 414640239])) (.composite (.prime (.exponent 7 (.palette 4 3 [280, 440, 1039, 13021] [6931182667, 20793548001]) (.palette 4 3 [96, 106, 123, 183] [472617437, 698267031])) (.prime (.exponent 7 (.palette 4 3 [279, 424, 961, 10388] [32409781349, 43980033327]) (.palette 4 3 [95, 101, 112, 142] [10246973, 30740919])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [273, 407, 870, 7817] [13079013923, 39237041769]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [270, 391, 785, 6114] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [265, 371, 712, 4927] [25030940053, 10330144959]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [259, 356, 662, 4098] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [257, 349, 630, 3647] [65189336137, 48772611291]) .size) .ratio))))))))))))))))))))))))))) (.exponent 6 (.palette 4 3 [98, 115, 144, 222, 736] [33391342531, 32503028553]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [285, 477, 1275, 22922] [9563010037, 28689030111]) (.exponent 7 (.palette 4 3 [103, 122, 166, 388] [1035953260943, 241301871789]) .size)) (.prime (.palette 4 3 [283, 457, 1162, 18526] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [276, 435, 1063, 14305] [33456281789, 45320571447]) (.palette 4 3 [96, 107, 129, 213] [161035007, 483105021])) (.composite (.prime (.exponent 7 (.palette 4 3 [272, 423, 979, 11547] [13966918993, 41900756979]) (.palette 4 3 [93, 102, 116, 162] [721203623, 544543989])) (.prime (.exponent 7 (.palette 4 3 [270, 408, 905, 9212] [9902549951, 29707649853]) (.palette 4 3 [92, 97, 105, 126] [435067847, 495670101])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [265, 391, 820, 6932] [46491468377, 9949054731]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [262, 375, 740, 5422] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [257, 356, 670, 4369] [66645216847, 54219631341]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [252, 342, 623, 3634] []) .size) .ratio)))))))))))))))))))))) (.exponent 6 (.palette 4 3 [94, 105, 127, 175, 432] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [275, 441, 1102, 16642] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [269, 420, 1007, 12850] [56593228883, 47450189049]) (.exponent 7 (.palette 4 3 [94, 103, 123, 191] []) .size)) (.composite (.prime (.exponent 7 (.prime (.palette 4 3 [408, 927, 10373] [22489205767, 2704942101]) (.composite (.composite (.prime (.palette 4 3 [397, 870, 8508] [16682261329, 50046783987]) (.composite (.prime (.palette 4 3 [391, 819, 6929] [56452503077, 39832158831]) (.composite (.composite (.prime (.palette 4 3 [382, 758, 5694] [40276317719, 56066277957]) (.composite (.composite (.composite (.prime (.palette 4 3 [371, 711, 4920] [30277995103, 26071310109]) (.composite (.prime (.palette 4 3 [366, 690, 4460] [40620729491, 57099513273]) (.prime (.palette 4 3 [363, 671, 4133] [16567715497, 49703146491]) .ratio)))))))))))))))) (.palette 4 3 [91, 98, 110, 146] [635664521, 108030363])) (.prime (.exponent 7 (.palette 4 3 [263, 393, 858, 8275] [17243919857, 51731759571]) (.palette 4 3 [90, 94, 100, 113] [297826409, 893479227])) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 3 [377, 777, 6227] [20859341773, 62578025319]) (.composite (.composite (.prime (.palette 4 3 [368, 718, 5117] [66347415631, 55125190893]) (.composite (.composite (.composite (.prime (.palette 4 3 [358, 674, 4422] [57908101847, 29807249541]) (.composite (.prime (.palette 4 3 [353, 654, 4008] [10729689259, 32189067777]) .ratio))))))))))) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [255, 362, 701, 4871] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [250, 344, 635, 3925] [42442186849, 46373216547]) .size) .ratio))))))))))))))) (.exponent 6 (.palette 4 3 [90, 99, 113, 143, 282] [16247274139, 48741822417]) .size)) (.prime (.palette 4 3 [202, 267, 415, 990, 12429] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 3 [257, 391, 870, 9134] [22389981527, 67169944581]) (.palette 4 3 [88, 94, 103, 128] [344067697, 12790611])) (.prime (.exponent 7 (.palette 4 3 [255, 377, 805, 7287] [74394998809, 72311949387]) (.palette 4 3 [87, 90, 94, 99] [865499473, 557673459])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [250, 361, 729, 5484] [67815660943, 40340986029]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [247, 347, 658, 4289] []) .size) .ratio)))))))) (.exponent 6 (.palette 4 3 [85, 89, 96, 106, 136] []) .size)) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 3 [251, 370, 782, 6876] [5704566173, 17113698519]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [246, 354, 708, 5175] [77575965611, 60027429633]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [243, 341, 639, 4047] []) .size) .ratio)))))) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [245, 351, 698, 5033] [8946459397, 26839378191]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [242, 337, 630, 3937] []) .size) .ratio))))) .size) .ratio))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3524 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩],43,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [278, 467, 1293, 24963] [15722796853, 47168390559]) (.palette 4 3 [103, 124, 177, 471] [595352321, 796627203])) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 3 [445, 1150, 18635] []) (.composite (.composite (.prime (.palette 4 3 [432, 1066, 15571] [6252507913, 18757523739]) (.composite (.prime (.palette 4 3 [423, 1021, 13206] [17606183501, 52818550503]) (.prime (.palette 4 3 [419, 968, 11297] [23629661827, 11523199881]) (.composite (.composite (.prime (.palette 4 3 [409, 908, 9266] [54899492149, 45966905247]) (.composite (.prime (.palette 4 3 [402, 855, 7546] [28650469337, 26585622411]) (.composite (.composite (.prime (.palette 4 3 [393, 791, 6201] [16713507539, 50140522617]) (.composite (.composite (.composite (.prime (.palette 4 3 [382, 742, 5358] [23903331643, 12344209329]) (.composite (.prime (.palette 4 3 [376, 720, 4857] [52933447871, 40068772413]) .ratio))))))))))))))))))))) (.palette 4 3 [97, 114, 149, 315] [945717089, 858291747])) (.prime (.palette 4 3 [268, 427, 1048, 15061] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [262, 406, 958, 11629] [4787815187, 14363445561]) (.palette 4 3 [91, 100, 117, 173] [765537521, 317753043])) (.composite (.prime (.exponent 7 (.palette 4 3 [258, 394, 882, 9387] [29546471359, 17400471357]) (.palette 4 3 [89, 95, 104, 132] [583375049, 760695387])) (.prime (.exponent 7 (.palette 4 3 [257, 381, 816, 7489] [16863821873, 50591465619]) (.palette 4 3 [87, 91, 95, 102] [827379881, 503280123])) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 3 [365, 739, 5636] [35925521677, 28622184231]) .ratio)) .size) .ratio)))))))))))))))) (.exponent 6 (.palette 4 3 [92, 106, 129, 188, 531] [7450155607, 22350466821]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [263, 428, 1083, 16525] [7317856129, 21953568387]) (.palette 4 3 [94, 110, 141, 280] [1067343731, 975814233])) (.prime (.palette 4 3 [260, 410, 987, 13356] []) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 3 [390, 902, 10313] [5338774543, 16016323629]) (.prime (.palette 4 3 [386, 855, 8821] [3118770401, 9356311203]) (.composite (.composite (.prime (.palette 4 3 [376, 802, 7235] [45997242887, 62300352021]) (.composite (.prime (.palette 4 3 [370, 756, 5893] [2743014931, 8229044793]) .ratio)))))))) (.palette 4 3 [89, 96, 110, 153] [440849699, 209440617])) (.composite (.prime (.exponent 7 (.palette 4 3 [251, 379, 831, 8324] [10408048621, 31224145863]) (.palette 4 3 [86, 91, 98, 117] [209302571, 627907713])) (.prime (.exponent 7 (.palette 4 3 [249, 366, 768, 6641] [33086477027, 16889403561]) .size) .ratio)))))))))) (.exponent 6 (.palette 4 3 [88, 97, 114, 148, 311] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [254, 396, 935, 11997] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [248, 376, 855, 9264] [21774687911, 65324063733]) (.palette 4 3 [86, 92, 104, 138] [1192592333, 1104202599])) (.composite (.prime (.exponent 7 (.palette 4 3 [244, 366, 787, 7478] [85418304547, 78157556841]) (.palette 4 3 [84, 88, 93, 105] [628229957, 647902671])) (.prime (.exponent 7 (.palette 4 3 [242, 353, 728, 5965] [51904262669, 64190535207]) .size) .ratio))))))) (.exponent 6 (.palette 4 3 [84, 91, 101, 121, 203] [21897949903, 65693849709]) .size)) (.prime (.palette 4 3 [189, 246, 372, 841, 8960] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 3 [236, 350, 739, 6585] [30650461979, 91951385937]) (.palette 4 3 [81, 84, 87, 92] [313243789, 939731367])) .ratio)) (.exponent 6 (.palette 4 3 [80, 82, 86, 90, 98] []) .size)) .ratio)))))))))))) (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [108, 133, 197, 580] [33234900511, 14568768093]) (.composite (.composite (.prime (.palette 4 3 [105, 127, 175, 433] [17589733777, 10201234611]) (.prime (.palette 4 3 [105, 121, 159, 350] []) (.composite (.composite (.prime (.palette 4 3 [102, 115, 146, 270] [31373036729, 8983176747]) (.composite (.prime (.palette 4 3 [101, 112, 134, 218] [15216369853, 3081142839]) (.prime (.palette 4 3 [100, 108, 124, 174] [6052640531, 18157921593]) (.composite (.composite (.prime (.palette 4 3 [98, 104, 112, 131] [6670616357, 20011849071]) .size)))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [91, 102, 122, 165, 384] [34914517937, 8965628691]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [90, 99, 113, 142, 279] [7284128159, 21852384477]) .size) (.prime (.palette 4 3 [89, 96, 106, 128, 208] []) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [87, 92, 100, 112, 153] [2390543863, 7171631589]) .size) .ratio)))))))))))) .size)) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [257, 415, 1036, 15119] [22325944901, 66977834703]) (.palette 4 3 [92, 106, 134, 256] [481312639, 229637757])) (.prime (.palette 4 3 [255, 398, 944, 12219] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [249, 378, 863, 9435] [80628902797, 76741886631]) (.palette 4 3 [87, 93, 105, 140] [786567151, 1145401293])) (.composite (.prime (.exponent 7 (.palette 4 3 [245, 368, 795, 7616] [24093859169, 72281577507]) (.palette 4 3 [84, 88, 94, 107] [544583959, 419451717])) (.prime (.exponent 7 (.palette 4 3 [244, 355, 735, 6076] [23101068463, 69303205389]) .size) .ratio)))))))))) (.exponent 6 (.palette 4 3 [86, 95, 110, 142, 285] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [248, 384, 895, 10976] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [242, 365, 818, 8475] [15204029059, 45612087177]) (.exponent 7 (.palette 4 3 [84, 90, 99, 126] []) .size)) (.composite (.prime (.exponent 7 (.palette 4 3 [239, 355, 753, 6841] [17692015343, 53076046029]) (.palette 4 3 [82, 85, 89, 96] [553233433, 310477899])) .ratio)))))) (.exponent 6 (.palette 4 3 [83, 89, 98, 116, 186] [29917029707, 10124480481]) .size)) (.prime (.palette 4 3 [186, 240, 361, 804, 8197] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 3 [231, 340, 707, 6024] [78795639751, 16193823573]) .size) .ratio)) (.exponent 6 (.palette 4 3 [78, 80, 83, 86, 89] []) .size)) .ratio)))))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [88, 98, 115, 151, 321] [41835082697, 11310437211]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [86, 94, 106, 130, 233] [25214939399, 12203256597]) .size) (.prime (.palette 4 3 [86, 91, 100, 117, 174] []) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [84, 88, 94, 103, 128] [21446689183, 64340067549]) .size) .size)))))))))) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [241, 369, 842, 9734] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [235, 351, 770, 7516] [16295819641, 48887458923]) (.palette 4 3 [82, 86, 94, 112] [1058795923, 140637369])) (.composite (.prime (.exponent 7 (.palette 4 3 [232, 341, 709, 6067] [4004370557, 12013111671]) .size) .ratio)))))) (.exponent 6 (.palette 4 3 [81, 87, 94, 109, 164] [44934459473, 45223443699]) .size)) (.prime (.palette 4 3 [181, 233, 347, 757, 7269] []) .ratio)))) (.exponent 5 (.palette 4 3 [78, 82, 89, 98, 115, 183] []) .size)) (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 3 [178, 227, 335, 718, 6530] []) .ratio) (.exponent 5 (.prime (.palette 4 3 [78, 82, 86, 93, 110] []) .size) .size)) .ratio))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3525 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩],31,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩],45,6⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩],43,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3523,(List.forall_mem_cons.mpr ⟨node3524,(by simp)⟩)⟩) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [223, 342, 683, 2604, 128003] []) (.exponent 6 (.palette 4 3 [108, 138, 205, 428, 3459] []) (.exponent 6 (.palette 4 3 [52, 56, 61, 70, 93] []) .size))) (.composite (.prime (.exponent 6 (.palette 4 3 [219, 329, 630, 2176, 80273] []) (.exponent 6 (.palette 4 3 [104, 130, 182, 339, 1957] [16841591539, 24694661337]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 3 [318, 579, 1814, 53954] [15326924519, 14319021237]) (.palette 4 3 [121, 160, 264, 1147] [326104777, 318694491])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [309, 536, 1592, 37848] [33604418021, 29574311343]) (.palette 4 3 [114, 142, 218, 714] [285567217, 197081811])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [300, 512, 1416, 28253] [10197184427, 30591553281]) (.palette 4 3 [108, 131, 184, 478] [508233553, 205460979])) (.prime (.palette 4 3 [298, 490, 1291, 22834] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [291, 466, 1180, 17631] [39814376419, 29734831017]) (.palette 4 3 [101, 114, 144, 263] [298892257, 237056931])) (.composite (.prime (.exponent 7 (.prime (.palette 4 3 [453, 1086, 14232] [16699860311, 2606952453]) (.composite (.composite (.prime (.palette 4 3 [441, 1019, 11674] [2205721217, 6617163651]) (.composite (.prime (.palette 4 3 [434, 960, 9507] [35287041301, 10875866943]) (.composite (.composite (.prime (.palette 4 3 [424, 888, 7813] [5159637607, 15478912821]) (.composite (.composite (.composite (.prime (.palette 4 3 [412, 833, 6751] [45861737519, 42599955597]) (.composite (.prime (.palette 4 3 [407, 809, 6120] [18183108643, 7056697449]) (.prime (.palette 4 3 [404, 786, 5671] [4458327641, 13374982923]) (.composite (.prime (.palette 4 3 [399, 764, 5169] [5179373869, 15538121607]) (.prime (.palette 4 3 [396, 743, 4355] [17284280747, 4360213761]) (.composite (.prime (.palette 4 3 [392, 689, 3623] [701475391, 2104426173]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [377, 639, 2989] [36150129329, 13465131027]) .ratio)))))))))))))))))))))))))))) (.exponent 7 (.palette 4 3 [98, 109, 128, 200] [1261269039673, 411170877099]) .size)) (.prime (.exponent 7 (.palette 4 3 [285, 437, 1005, 11354] [28716882721, 37338780003]) (.palette 4 3 [97, 104, 117, 155] [637350937, 592813131])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [279, 419, 910, 8545] [40513114567, 16000169301]) (.palette 4 3 [93, 97, 102, 108] [145441033, 436323099])) (.composite (.prime (.exponent 7 (.palette 4 3 [276, 403, 821, 6683] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [271, 382, 744, 5385] [33885870737, 42291826611]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [265, 366, 692, 4479] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [263, 359, 659, 3986] [36403777973, 41930110239]) .size) (.prime (.exponent 7 (.palette 4 3 [261, 352, 634, 3563] []) .size) .ratio)))))))))))))))))))))))))))))) (.exponent 6 (.composite (.prime (.palette 4 3 [124, 165, 276, 1254] [5098590773, 15295772319]) (.composite (.composite (.prime (.palette 4 3 [120, 153, 242, 880] [11482191407, 6067929741]) (.composite (.composite (.prime (.palette 4 3 [117, 146, 215, 657] [26668306049, 23247629187]) (.prime (.palette 4 3 [116, 140, 196, 531] []) (.composite (.composite (.prime (.palette 4 3 [113, 133, 179, 410] [8659365673, 25978097019]) (.composite (.prime (.palette 4 3 [112, 129, 165, 330] [25358580461, 19318452423]) (.prime (.palette 4 3 [111, 124, 153, 264] [16500105187, 21121671081]) (.composite (.composite (.prime (.palette 4 3 [109, 119, 138, 198] [15606155989, 18439823487]) (.composite (.prime (.palette 4 3 [107, 115, 125, 155] [151862777, 455588331]) (.palette 4 3 [102, 106, 109, 113, 125] [12604610491, 9435186993]))))))))))))))))))))) .size)) (.cut 0))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [112, 145, 217, 467, 4129] []) (.exponent 6 (.palette 4 3 [54, 58, 65, 76, 111] []) .size)) (.composite (.prime (.exponent 6 (.palette 4 3 [110, 139, 200, 390, 2589] []) (.palette 4 3 [52, 55, 58, 61, 63] [342918829, 98355207])) (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [134, 184, 325, 1740] [18583427129, 14812625067]) (.composite (.composite (.prime (.palette 4 3 [130, 170, 286, 1220] [15321030011, 5025433713]) (.composite (.composite (.prime (.palette 4 3 [127, 163, 254, 911] [3355080437, 10065241311]) (.prime (.palette 4 3 [126, 156, 231, 736] []) (.composite (.composite (.prime (.palette 4 3 [123, 148, 211, 568] [18840728509, 15584529207]) (.composite (.prime (.palette 4 3 [121, 144, 195, 459] [18932452433, 15859700979]) (.prime (.palette 4 3 [120, 139, 180, 366] [4394009791, 13182029373]) (.composite (.composite (.prime (.palette 4 3 [118, 133, 163, 275] [19865332057, 18658339851]) (.composite (.prime (.palette 4 3 [117, 128, 147, 215] [3864611021, 11593833063]) (.composite (.composite (.prime (.palette 4 3 [115, 121, 133, 173] [2224154447, 6672463341]) (.composite (.composite (.composite (.prime (.palette 4 3 [112, 116, 124, 144] [8371284439, 4645025157]) (.composite (.prime (.palette 4 3 [111, 114, 118, 128] [2365221803, 7095665409]) .size))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [128, 165, 273, 1117] [11285296039, 11526257397]) (.composite (.composite (.prime (.palette 4 3 [124, 158, 243, 833] [13165385353, 17166525339]) (.prime (.palette 4 3 [123, 151, 221, 673] []) (.composite (.composite (.prime (.palette 4 3 [120, 144, 202, 520] [3261447281, 9784341843]) (.composite (.prime (.palette 4 3 [119, 140, 186, 420] [9996744277, 7660602111]) (.prime (.palette 4 3 [118, 135, 172, 335] [19817077499, 14791971057]) (.composite (.composite (.prime (.palette 4 3 [115, 129, 156, 252] [21421172093, 19604254839]) (.composite (.prime (.palette 4 3 [114, 124, 141, 197] [13394002369, 17852376387]) (.palette 4 3 [107, 112, 118, 127, 158] [17550291347, 7991612601]))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [104, 121, 152, 229, 739] [14036203433, 16987775739]) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [116, 140, 197, 536] []) (.composite (.composite (.prime (.palette 4 3 [114, 133, 180, 414] [10735170893, 4293474279]) (.composite (.prime (.palette 4 3 [112, 129, 166, 334] [17992918561, 26066717283]) (.prime (.palette 4 3 [111, 125, 154, 266] [7176331247, 21528993741]) (.composite (.composite (.prime (.palette 4 3 [109, 120, 139, 200] [6277976489, 18833929467]) (.composite (.prime (.palette 4 3 [108, 115, 125, 157] [19090718557, 1448078871]) (.palette 4 3 [102, 106, 109, 114, 126] [21455489831, 8542392693]))))))))))))) .size) (.prime (.palette 4 3 [101, 113, 132, 177, 400] []) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [100, 108, 124, 156, 294] [702212287, 2106636861]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [98, 106, 117, 140, 221] [924735899, 2774207697]) .size) (.prime (.exponent 6 (.palette 4 3 [98, 103, 111, 125, 162] [12166177813, 2073686079]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [96, 100, 104, 108, 117] [16848126451, 13328328153]) .size) .size)))))))))))))))))))))))) (.exponent 5 (.palette 4 3 [52, 56, 61, 69, 84, 133] []) .size))) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [161, 211, 315, 594, 1992, 67256] []) (.exponent 5 (.palette 4 3 [88, 102, 127, 178, 327, 1817] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 3 [158, 205, 297, 527, 1577, 40794] []) (.exponent 5 (.prime (.exponent 6 (.palette 4 3 [97, 117, 152, 246, 994] [27309295303, 10895074389]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [96, 111, 137, 206, 638] [9184764707, 27554294121]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [93, 105, 126, 173, 422] [35193494873, 18403852299]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [91, 101, 116, 149, 306] [29316053111, 39516696933]) .size) (.prime (.palette 4 3 [91, 98, 109, 134, 229] []) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [89, 94, 103, 118, 168] [42585926287, 17979797421]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [88, 92, 97, 106, 126] [49190878379, 31337125377]) .size) .size))))))))))))))) .size)) (.cut 1))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3526 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,false⟩],33,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [213, 322, 632, 2319, 101520] []) (.exponent 6 (.palette 4 3 [103, 130, 189, 381, 2743] []) (.exponent 6 (.palette 4 3 [50, 53, 56, 62, 74] []) .size))) (.composite (.prime (.exponent 6 (.palette 4 3 [209, 311, 583, 1938, 63665] []) (.exponent 6 (.palette 4 3 [99, 122, 169, 302, 1552] [19146632473, 25152255819]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 3 [300, 536, 1615, 42791] [38085720053, 35102779359]) (.exponent 7 (.palette 4 3 [114, 148, 235, 910] [697323273499, 231017346897]) .size)) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 3 [496, 1418, 30017] [26510563933, 35007352599]) (.prime (.palette 4 3 [491, 1330, 24944] []) (.composite (.composite (.prime (.palette 4 3 [476, 1233, 20843] [10054275941, 30162827823]) (.composite (.prime (.palette 4 3 [467, 1181, 17677] [17640181657, 8396205771]) (.prime (.palette 4 3 [462, 1120, 15121] [1908827639, 5726482917]) (.composite (.composite (.prime (.palette 4 3 [450, 1050, 12403] [38961402593, 27835529379]) (.composite (.prime (.palette 4 3 [443, 989, 10101] [9188977909, 27566933727]) (.composite (.composite (.prime (.palette 4 3 [433, 915, 8301] [11070863623, 33212590869]) (.composite (.composite (.composite (.prime (.palette 4 3 [421, 859, 7173] [43206796751, 40571711853]) (.composite (.prime (.palette 4 3 [415, 834, 6502] [14604698947, 43814096841]) (.prime (.palette 4 3 [412, 810, 6025] [16482488249, 4923125547]) (.composite (.prime (.palette 4 3 [407, 787, 5492] [19195243021, 13061389863]) .ratio))))))))))))))))))))))))))) (.palette 4 3 [108, 132, 194, 566] [186679699, 560039097])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [283, 474, 1261, 22407] [44593968449, 34838929347]) (.palette 4 3 [102, 121, 164, 379] [602105011, 157265433])) (.prime (.palette 4 3 [281, 454, 1149, 18110] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [275, 432, 1051, 13983] [6829802473, 20489407419]) (.palette 4 3 [96, 106, 128, 208] [458821219, 551938857])) (.composite (.prime (.exponent 7 (.palette 4 3 [271, 419, 967, 11288] [44442843821, 14596960263]) (.palette 4 3 [93, 101, 114, 158] [765311851, 646885953])) (.prime (.exponent 7 (.palette 4 3 [269, 405, 895, 9005] [5522988067, 16568964201]) (.palette 4 3 [92, 96, 104, 123] [414503179, 418984737])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [263, 388, 810, 6777] [18483783829, 55451351487]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [260, 373, 731, 5300] []) .size) .ratio)))))))))))))))))))) (.exponent 6 (.palette 4 3 [97, 117, 152, 246, 995] [23207508337, 34149219411]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [285, 482, 1356, 27463] [9414004843, 28242014529]) (.palette 4 3 [105, 128, 186, 518] [143680031, 431040093])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [277, 460, 1206, 20500] [16780664581, 50341993743]) (.palette 4 3 [100, 118, 157, 347] [558836159, 777026877])) (.prime (.palette 4 3 [275, 441, 1099, 16569] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [269, 419, 1005, 12793] [55267100237, 43471803111]) (.palette 4 3 [94, 103, 122, 190] [663780911, 192379533])) (.composite (.prime (.exponent 7 (.palette 4 3 [265, 407, 925, 10327] [8623618849, 25870856547]) (.palette 4 3 [91, 98, 109, 145] [374834519, 225021957])) (.prime (.exponent 7 (.palette 4 3 [263, 393, 856, 8238] [33967133423, 35339761869]) (.palette 4 3 [90, 94, 100, 112] [194226551, 582679653])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [258, 376, 775, 6200] [22779653801, 68338961403]) .size) .ratio)))))))))))))))) (.exponent 6 (.palette 4 3 [94, 108, 133, 197, 584] [40483685257, 36862306971]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [269, 442, 1136, 18179] [26845769119, 19822299357]) (.palette 4 3 [97, 113, 147, 308] [883791341, 627540423])) (.prime (.palette 4 3 [267, 423, 1035, 14693] []) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 3 [402, 946, 11345] [14583609553, 43750828659]) (.prime (.palette 4 3 [399, 897, 9705] [46232711231, 1077448893]) (.composite (.composite (.prime (.palette 4 3 [388, 841, 7960] [40108315097, 51514602891]) (.composite (.prime (.palette 4 3 [382, 793, 6483] [24081699661, 3434756583]) .ratio)))))))) (.exponent 7 (.palette 4 3 [91, 99, 115, 169] []) .size)) (.composite (.prime (.exponent 7 (.palette 4 3 [257, 391, 871, 9158] [62329052851, 41271139353]) (.palette 4 3 [88, 94, 103, 128] [934883381, 780816543])) (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 3 [377, 806, 7306] [56246088563, 18974579289]) (.composite (.prime (.palette 4 3 [371, 759, 5950] [47220097519, 66778449357]) .ratio))))) (.palette 4 3 [87, 90, 94, 100] [791692949, 351245247])) .ratio)))))))))) (.exponent 6 (.palette 4 3 [89, 99, 117, 156, 343] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [260, 408, 981, 13199] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [254, 388, 897, 10191] [9556369721, 28669109163]) (.palette 4 3 [88, 95, 109, 152] [780324563, 92269689])) (.composite (.prime (.exponent 7 (.prime (.palette 4 3 [377, 826, 8227] [59150387029, 15544473087]) (.composite (.composite (.prime (.palette 4 3 [368, 774, 6748] [37237612723, 30759494169]) .ratio)))) (.palette 4 3 [86, 91, 98, 115] [69915227, 209745681])) (.prime (.exponent 7 (.palette 4 3 [248, 364, 764, 6563] [71056935059, 46766709177]) .size) .ratio))))))) (.exponent 6 (.palette 4 3 [86, 93, 105, 127, 223] [30275488273, 24470957619]) .size)) (.prime (.palette 4 3 [193, 252, 384, 882, 9857] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 3 [242, 362, 775, 7244] [84827882309, 70989400527]) (.palette 4 3 [83, 87, 92, 102] [387125779, 1161377337])) .ratio)) (.exponent 6 (.palette 4 3 [81, 84, 89, 94, 108] []) .size)) .ratio)))))))))))))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [107, 136, 201, 416, 3274] []) (.palette 4 3 [52, 55, 60, 68, 88] [453674767, 198022701])) (.composite (.prime (.exponent 6 (.palette 4 3 [105, 131, 185, 348, 2053] []) .size) (.prime (.exponent 6 (.palette 4 3 [104, 127, 170, 290, 1380] [13889284261, 16081817583]) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [120, 153, 243, 885] [9527897653, 671654559]) (.composite (.composite (.prime (.palette 4 3 [117, 146, 216, 661] [16601410651, 21892193553]) (.prime (.palette 4 3 [116, 140, 197, 534] []) (.composite (.composite (.prime (.palette 4 3 [114, 133, 180, 412] [15868945427, 19694797881]) (.composite (.prime (.exponent 7 (.palette 4 3 [112, 129, 166, 333] [809485196479, 418788824637]) .size) (.prime (.palette 4 3 [111, 125, 153, 265] [14947005233, 16928977299]) (.composite (.composite (.prime (.palette 4 3 [109, 119, 139, 200] [14871740471, 16703183013]) (.composite (.prime (.palette 4 3 [108, 115, 125, 156] [25252587523, 19933685769]) .ratio)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [100, 114, 140, 204, 586] [25641608891, 14122740273]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [97, 110, 130, 176, 425] [33619273397, 31077724191]) .size) (.prime (.palette 4 3 [97, 106, 122, 158, 317] []) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [95, 102, 115, 139, 233] [38735462269, 37122278007]) .size) (.composite (.prime (.exponent 6 .ratio .size) .ratio)))))))))))))))))))) (.exponent 5 (.palette 4 3 [50, 54, 57, 64, 74, 105] []) .size))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3527 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩],31,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [153, 199, 292, 538, 1715, 49899] []) (.exponent 5 (.palette 4 3 [83, 96, 118, 161, 282, 1348] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 3 [150, 193, 275, 477, 1358, 30267] []) (.exponent 5 (.prime (.exponent 6 (.palette 4 3 [92, 108, 138, 212, 738] [14915179519, 44745538557]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [90, 103, 124, 178, 473] [50559049531, 48356695473]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [88, 97, 114, 149, 313] [14862704929, 44588114787]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [86, 94, 105, 128, 227] [6127567663, 18382702989]) .size) .ratio))))))))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [258, 423, 1113, 18521] [51306325469, 11441090967]) (.palette 4 3 [95, 112, 153, 349] [420434953, 1261304859])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [251, 403, 990, 13826] [39514894643, 39390303129]) (.palette 4 3 [90, 103, 128, 234] [669743977, 689992251])) (.prime (.palette 4 3 [249, 386, 903, 11174] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [243, 367, 825, 8628] [88196370091, 85172513793]) (.palette 4 3 [85, 90, 100, 128] [174335353, 523006059])) .ratio)))))))))) (.exponent 6 (.palette 4 3 [87, 98, 117, 162, 394] [24718351, 74155053]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [244, 387, 933, 12260] [11892587657, 35677762971]) (.palette 4 3 [88, 99, 121, 207] [528584203, 101607969])) (.prime (.palette 4 3 [242, 371, 850, 9909] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [236, 353, 777, 7651] [45205992049, 34696140627]) (.palette 4 3 [82, 87, 94, 114] [829776187, 1005183921])) .ratio))))))) (.exponent 6 (.palette 4 3 [83, 90, 103, 128, 231] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [235, 358, 806, 8901] []) .ratio) (.exponent 6 (.palette 4 3 [79, 85, 92, 104, 150] [74325772359, 28334495957]) .size)) .ratio)))))))) (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [100, 120, 169, 430] [8637949463, 25913848389]) (.composite (.composite (.prime (.palette 4 3 [98, 115, 151, 321] [41429092121, 10772698443]) (.prime (.palette 4 3 [97, 110, 137, 259] []) (.composite (.composite (.prime (.palette 4 3 [95, 104, 125, 200] [35635211137, 50148344451]) .ratio)))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [86, 95, 110, 142, 285] [58345229881, 47331789483]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [84, 92, 102, 122, 207] [17419505047, 52258515141]) .size) .ratio)))))))) .size)) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [238, 376, 892, 11217] [89422420333, 73979235399]) (.palette 4 3 [86, 96, 116, 190] [1049123447, 1528303461])) (.prime (.palette 4 3 [236, 360, 813, 9066] []) .ratio)))) (.exponent 6 (.palette 4 3 [81, 88, 100, 122, 211] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [230, 348, 771, 8144] []) .ratio) (.exponent 6 (.palette 4 3 [78, 83, 89, 100, 138] [10209704611, 30629113833]) .size)) .ratio)))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [83, 91, 104, 130, 238] [37792388881, 37247292723]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [81, 88, 96, 112, 173] [65777403967, 28154714301]) .size) .ratio)))))) .size)) .ratio)))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [86, 100, 124, 171, 308, 1609] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [84, 97, 116, 152, 244, 976] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [94, 109, 134, 200, 597] [18042260767, 13189125981]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [92, 103, 123, 167, 395] [29999646733, 43944076839]) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [99, 114, 144, 287] []) .ratio) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [90, 101, 119, 160, 361] [36265501697, 8313166851]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [88, 97, 110, 138, 262] [34848294479, 48720806637]) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 .ratio .size) .ratio))))))))))) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [121, 146, 186, 263, 450, 1243, 25358] []) (.exponent 4 (.palette 4 3 [72, 80, 90, 106, 135, 204, 685] []) .size)) (.composite (.prime (.exponent 4 (.palette 4 3 [120, 142, 178, 241, 385, 968, 14004] []) (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [84, 95, 111, 151, 341] [54170206447, 20444996301]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [82, 90, 102, 126, 226] [66298523773, 39071745399]) .size) .ratio))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [81, 88, 99, 121, 206] [61738075697, 10860962451]) .size) .ratio))) .size) .ratio))) .size)) .ratio)))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3528 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩],25,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,false⟩],33,6⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩],31,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3526,(List.forall_mem_cons.mpr ⟨node3527,(by simp)⟩)⟩) (.composite (.composite (.prime (.exponent 4 (.prime (.cut 0) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [154, 202, 297, 550, 1774, 53341] []) (.exponent 5 (.palette 4 3 [84, 98, 120, 165, 291, 1441] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 3 [152, 196, 280, 488, 1404, 32354] []) (.exponent 5 (.prime (.exponent 6 (.palette 4 3 [93, 110, 141, 219, 789] [10330587541, 30991762623]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [91, 105, 127, 184, 506] [12628629929, 37885889787]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [89, 99, 116, 154, 335] [24905991371, 20232578913]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [87, 95, 108, 133, 243] [56234158757, 47623820271]) .size) (.prime (.palette 4 3 [87, 92, 101, 119, 181] []) .ratio)))))))))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [262, 432, 1151, 19799] [50699323231, 18524952093]) (.palette 4 3 [97, 115, 158, 373] [1026597827, 606219081])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [255, 412, 1024, 14779] [61516880977, 36136178931]) (.palette 4 3 [92, 106, 133, 250] [204159203, 612477609])) (.prime (.palette 4 3 [253, 395, 933, 11945] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [247, 376, 853, 9223] [62958308729, 20671866987]) (.palette 4 3 [86, 92, 104, 137] [828919187, 13183161])) (.composite (.prime (.exponent 7 (.palette 4 3 [244, 365, 786, 7445] [38786628733, 27311207799]) (.palette 4 3 [84, 88, 93, 104] [215319323, 645957969])) .ratio)))))))))))) (.exponent 6 (.palette 4 3 [88, 100, 119, 168, 421] [41603737669, 8501683407]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [248, 396, 964, 13106] [42651545923, 44471501769]) (.palette 4 3 [89, 101, 125, 222] [510662297, 140601291])) (.prime (.palette 4 3 [246, 380, 879, 10592] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [240, 361, 803, 8179] [38970976571, 22298708913]) (.palette 4 3 [84, 88, 98, 122] [685491113, 665087739])) .ratio))))))) (.exponent 6 (.palette 4 3 [84, 92, 105, 132, 247] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [239, 366, 833, 9515] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [234, 348, 761, 7347] [65120450357, 90234439071]) (.palette 4 3 [81, 85, 93, 109] [487384871, 1462154613])) .ratio)))) (.exponent 6 (.palette 4 3 [80, 86, 94, 108, 161] [10445773741, 31337321223]) .size)) (.prime (.palette 4 3 [181, 232, 344, 749, 7106] []) .ratio))))))))) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [89, 102, 123, 175, 460] [31534230401, 41392732803]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [87, 96, 113, 147, 304] [16544255699, 49632767097]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [85, 93, 104, 127, 221] [16327317533, 48981952599]) .size) (.prime (.palette 4 3 [85, 90, 98, 114, 165] []) .ratio))))))))) .size)) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [242, 384, 922, 11990] [17706783887, 53120351661]) (.palette 4 3 [87, 98, 120, 203] [120028093, 360084279])) (.prime (.palette 4 3 [240, 368, 841, 9691] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [235, 350, 768, 7483] [22660855399, 67982566197]) (.palette 4 3 [82, 86, 93, 111] [791318797, 856081191])) .ratio))))))) (.exponent 6 (.palette 4 3 [82, 90, 102, 126, 226] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [234, 356, 797, 8705] []) .ratio) (.exponent 6 (.palette 4 3 [79, 84, 91, 103, 147] [56676240929, 70495461987]) .size)) .ratio)))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [92, 106, 134, 255] [21794524321, 65383572963]) (.prime (.palette 4 3 [91, 102, 122, 206] []) (.composite (.composite (.prime (.palette 4 3 [89, 97, 112, 159] [60736947017, 39467327451]) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [82, 89, 98, 116, 185] [52812656213, 79136016639]) .size) .ratio)))))) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [227, 342, 750, 7720] []) .ratio) (.exponent 6 (.palette 4 3 [77, 82, 87, 97, 130] [36409915571, 109229746713]) .size)) .ratio))) (.exponent 5 (.palette 4 3 [75, 79, 84, 91, 103, 145] []) .size)) .ratio)))))))))))) (.exponent 4 (.palette 4 3 [78, 91, 108, 139, 205, 430, 3500] []) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 3 [55, 59, 66, 79, 120] [14389790989, 11612560167]) (.composite (.prime (.palette 4 3 [54, 57, 61, 66, 75] [6443642873, 3552522219]) .size))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [50, 52, 55, 58, 61, 63] []) .size) .size)))) .size))) (.cut 1)))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3529 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨31,1,false⟩],33,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [124, 163, 256, 597, 6737] []) (.exponent 6 (.palette 4 3 [60, 66, 76, 98, 182] []) .size)) (.composite (.prime (.exponent 6 (.palette 4 3 [121, 157, 236, 499, 4224] []) (.exponent 6 (.palette 4 3 [57, 62, 68, 77, 103] [91359770017, 274079310051]) .size)) (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [152, 217, 416, 2839] [2702219357, 8106658071]) (.composite (.composite (.prime (.palette 4 3 [148, 201, 365, 1992] [2159217959, 6477653877]) (.composite (.composite (.prime (.palette 4 3 [144, 191, 324, 1487] [2791552265, 8374656795]) (.prime (.palette 4 3 [142, 183, 296, 1201] []) (.composite (.composite (.prime (.palette 4 3 [139, 174, 270, 927] [6771850993, 7749795027]) (.composite (.prime (.palette 4 3 [137, 169, 249, 749] [6390338261, 6605256831]) (.prime (.palette 4 3 [136, 164, 230, 597] [6387394171, 6596424561]) (.composite (.composite (.prime (.palette 4 3 [133, 157, 208, 449] [3675432445, 11026297335]) (.composite (.prime (.palette 4 3 [132, 151, 188, 351] [9099906113, 2168202435]) (.composite (.composite (.prime (.palette 4 3 [130, 143, 170, 283] [1991767883, 5975303649]) (.composite (.composite (.composite (.prime (.palette 4 3 [127, 137, 158, 235] [3122937331, 9368811993]) (.composite (.prime (.palette 4 3 [126, 134, 151, 209] [1879535639, 5638606917]) (.palette 4 3 [120, 125, 132, 145, 187] [1346730259, 4040190777])))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [144, 195, 349, 1822] [5985803011, 4249309449]) (.composite (.composite (.prime (.palette 4 3 [140, 186, 310, 1360] [2821329901, 8463989703]) (.prime (.palette 4 3 [139, 178, 283, 1099] []) (.composite (.composite (.prime (.palette 4 3 [136, 169, 258, 849] [5758030709, 3565992543]) (.composite (.prime (.palette 4 3 [134, 165, 238, 685] [8908927465, 13018682811]) (.prime (.palette 4 3 [133, 159, 220, 546] [5284767911, 2146204149]) (.composite (.composite (.prime (.palette 4 3 [131, 152, 199, 411] [11650682801, 7535849235]) (.composite (.prime (.palette 4 3 [129, 146, 180, 321] [1179734533, 3539203599]) (.composite (.composite (.prime (.palette 4 3 [127, 139, 163, 259] [2794461367, 8383384101]) (.composite (.composite (.composite (.prime (.palette 4 3 [124, 133, 151, 215] [7086249983, 7550650365]) (.composite (.prime (.palette 4 3 [123, 130, 144, 191] [5584092595, 3044178201]) (.prime (.palette 4 3 [122, 128, 139, 171] [5874928649, 3916686363]) (.palette 4 3 [118, 121, 125, 132, 139] [1961269151, 5883807453]))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [136, 179, 292, 1206] [6510906583, 4111107717]) (.prime (.palette 4 3 [135, 171, 266, 975] []) (.composite (.composite (.prime (.palette 4 3 [132, 163, 243, 752] [6884351471, 5231442381]) (.composite (.prime (.palette 4 3 [130, 158, 224, 607] [13881497995, 10801269921]) (.prime (.palette 4 3 [129, 152, 207, 484] [3360944933, 10082834799]) (.composite (.composite (.prime (.palette 4 3 [127, 146, 188, 364] [567949667, 1703849001]) (.composite (.prime (.palette 4 3 [125, 140, 169, 285] [7415273119, 6824207325]) (.composite (.composite (.prime (.palette 4 3 [123, 133, 153, 229] [9687791701, 13641763071]) (.composite (.composite (.composite (.prime (.palette 4 3 [120, 128, 143, 191] [11909526701, 4885356039]) (.composite (.prime (.palette 4 3 [119, 125, 136, 170] [10674416137, 1180024347]) .ratio)))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [132, 165, 252, 875] []) (.composite (.composite (.prime (.palette 4 3 [129, 157, 231, 676] [13590106817, 6500071491]) (.composite (.prime (.palette 4 3 [127, 152, 212, 545] [14996525029, 10719326127]) (.prime (.palette 4 3 [126, 147, 196, 435] [16698210923, 15824383809]) (.composite (.composite (.prime (.palette 4 3 [123, 141, 178, 327] [16948294541, 16574634663]) (.palette 4 3 [113, 122, 135, 160, 256] [2375559299, 7126677897]))))))))))) .size) (.prime (.palette 4 3 [112, 127, 155, 227, 654] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [123, 146, 199, 480] [7528286765, 3165052551]) (.prime (.palette 4 3 [122, 141, 184, 383] [5991908515, 17975725545]) (.composite (.composite (.prime (.palette 4 3 [119, 135, 167, 288] [11190694933, 14152277055]) (.composite (.prime (.palette 4 3 [118, 130, 151, 225] [5737939001, 17213817003]) (.composite (.composite (.prime (.palette 4 3 [116, 123, 136, 181] [12769914611, 18889936089]) .ratio))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [109, 120, 138, 179, 361] [622553543, 1867660629]) .size) (.prime (.exponent 6 (.palette 4 3 [108, 117, 131, 160, 264] [19915765417, 17480655867]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [106, 113, 123, 139, 191] [17535574399, 6913057917]) .size) .ratio)))))))))))))))))))))))) (.exponent 5 (.composite (.composite (.prime (.palette 4 3 [62, 69, 81, 107, 217] [2367749059, 7103247177]) (.composite (.prime (.palette 4 3 [61, 66, 75, 89, 136] [4082082071, 3384174021]) (.prime (.palette 4 3 [60, 64, 69, 74, 91] [7395827725, 4463338791]) .size)))))) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3530 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨29,1,false⟩],31,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [178, 291, 760, 12312] [6765892097, 3162551811]) (.composite (.prime (.palette 4 3 [174, 277, 674, 8595] [4225120669, 4107799767]) (.prime (.palette 4 3 [172, 265, 593, 5973] [5423322863, 7702406349]) (.composite (.prime (.palette 4 3 [168, 247, 506, 4210] [5326340587, 7411459521]) (.composite (.composite (.prime (.palette 4 3 [163, 229, 444, 2953] [7633096753, 5764165779]) (.composite (.composite (.prime (.palette 4 3 [159, 218, 395, 2204] [5695146271, 8517876573]) (.prime (.palette 4 3 [157, 209, 360, 1782] []) (.composite (.composite (.prime (.palette 4 3 [154, 199, 329, 1375] [1946151287, 5838453861]) (.composite (.prime (.palette 4 3 [151, 193, 303, 1110] [8352683059, 7922924697]) (.prime (.palette 4 3 [150, 187, 280, 886] [4133470973, 3832850679]) (.composite (.composite (.prime (.palette 4 3 [147, 179, 254, 666] [8482893131, 8313554913]) (.composite (.prime (.palette 4 3 [146, 172, 229, 521] [848424103, 2545272309]) (.composite (.composite (.prime (.palette 4 3 [143, 163, 208, 420] [983756461, 2951269383]) (.composite (.composite (.composite (.prime (.palette 4 3 [140, 156, 193, 349] [7880327237, 6505857231]) (.composite (.prime (.palette 4 3 [139, 153, 184, 311] [6804788929, 3279242307]) (.prime (.palette 4 3 [138, 150, 177, 278] [4676331923, 5461433529]) (.composite (.prime (.palette 4 3 [137, 147, 169, 225] [2019324847, 6057974541]) (.prime (.palette 4 3 [136, 145, 155, 184] [5204934041, 7047239883]) (.composite (.prime (.palette 4 3 [135, 138, 141, 146] [2291199733, 6873599199]) .size))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 4 3 [65, 75, 92, 136, 397] [27162428219, 81487284657]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [125, 166, 261, 617, 7201] []) (.exponent 6 (.palette 4 3 [61, 67, 78, 101, 194] []) .size)) (.composite (.prime (.exponent 6 (.palette 4 3 [123, 160, 241, 516, 4516] []) (.exponent 6 (.palette 4 3 [58, 63, 70, 80, 110] [326724560459, 57554322657]) .size)) (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [155, 221, 430, 3035] [10390120159, 7609564317]) (.composite (.composite (.prime (.palette 4 3 [150, 205, 377, 2129] [9213880141, 4080844263]) (.composite (.composite (.prime (.palette 4 3 [146, 196, 335, 1589] [2686177987, 8058533961]) (.prime (.palette 4 3 [145, 188, 306, 1284] []) (.composite (.composite (.prime (.palette 4 3 [141, 178, 279, 991] [3420401339, 10261204017]) (.composite (.prime (.palette 4 3 [139, 173, 257, 800] [8537177863, 2050737429]) (.prime (.palette 4 3 [138, 167, 238, 638] [2332395881, 6997187643]) (.composite (.composite (.prime (.palette 4 3 [136, 160, 215, 480] [2006132927, 6018398781]) (.composite (.prime (.palette 4 3 [134, 154, 194, 376] [2902979371, 8708938113]) (.composite (.composite (.prime (.palette 4 3 [132, 146, 176, 303] [4295641177, 1106525451]) (.composite (.composite (.composite (.prime (.palette 4 3 [129, 140, 164, 252] [2119650449, 6358951347]) (.composite (.prime (.palette 4 3 [128, 137, 156, 224] [10783524253, 8789776599]) (.palette 4 3 [122, 127, 135, 150, 200] [5339326193, 4237580499])))))))))))))))))))))))))))))) (.palette 4 3 [57, 60, 63, 65, 70] [180208211, 5151993])) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [147, 199, 361, 1948] [9500665409, 2799309507]) (.composite (.composite (.prime (.palette 4 3 [143, 190, 321, 1454] [475179023, 1425537069]) (.prime (.palette 4 3 [142, 182, 292, 1175] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [138, 173, 267, 907] [21517661671, 64552985013]) .size) (.composite (.prime (.palette 4 3 [136, 168, 246, 732] [11798171747, 9691828521]) (.prime (.palette 4 3 [135, 162, 228, 584] [3728918989, 11186756967]) (.composite (.composite (.prime (.palette 4 3 [133, 156, 206, 439] [1493607163, 4480821489]) (.composite (.prime (.palette 4 3 [131, 149, 186, 344] [8853728279, 858498117]) (.composite (.composite (.prime (.palette 4 3 [129, 142, 168, 277] [12588761213, 12063596919]) (.composite (.composite (.composite (.prime (.palette 4 3 [126, 136, 157, 230] [7840846741, 10671196863]) (.composite (.prime (.palette 4 3 [125, 133, 149, 205] [6766872017, 7449272691]) (.prime (.palette 4 3 [124, 131, 143, 183] [3266677699, 9800033097]) (.palette 4 3 [120, 123, 128, 137, 148] [2332875637, 6998626911]))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [139, 183, 302, 1289] [4301035997, 12903107991]) (.prime (.palette 4 3 [137, 175, 275, 1042] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [134, 166, 252, 804] [886789854949, 694114030767]) .size) (.composite (.prime (.palette 4 3 [132, 162, 232, 649] [9886643993, 744409419]) (.prime (.palette 4 3 [131, 156, 214, 518] [5852798071, 3100632933]) (.composite (.composite (.prime (.palette 4 3 [129, 149, 194, 390] [6689349217, 5610286371]) (.composite (.prime (.palette 4 3 [127, 144, 175, 305] [7760490101, 8823709023]) (.palette 4 3 [117, 125, 136, 159, 245] [7979182063, 9479784909])))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [134, 169, 261, 936] []) (.composite (.composite (.prime (.palette 4 3 [131, 160, 238, 722] [11314519723, 1815200769]) (.composite (.prime (.palette 4 3 [129, 156, 220, 583] [7056985271, 5106776613]) (.prime (.palette 4 3 [128, 150, 203, 465] [4222956217, 12668868651]) (.composite (.composite (.prime (.palette 4 3 [125, 144, 184, 350] [1462096879, 4386290637]) (.composite (.prime (.palette 4 3 [124, 138, 166, 274] [6617331227, 3787814481]) (.composite (.composite (.prime (.palette 4 3 [122, 131, 150, 220] [7795686569, 7322880507]) (.composite (.composite (.composite (.prime (.palette 4 3 [119, 126, 140, 183] [528339553, 1585018659]) (.composite (.prime (.palette 4 3 [118, 123, 133, 163] [7187568941, 5498527623]) (.prime (.palette 4 3 [117, 121, 128, 146] [5488375447, 400947141]) .size)))))))))))))))))))))) .size) (.prime (.palette 4 3 [113, 130, 159, 235, 699] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [125, 149, 206, 513] [6038533327, 18115599981]) (.prime (.palette 4 3 [124, 144, 191, 409] [7618881569, 4650574947]) (.composite (.composite (.prime (.palette 4 3 [121, 138, 172, 308] [10957994183, 14667912789]) (.composite (.prime (.palette 4 3 [120, 133, 156, 241] [8017045459, 5845066617]) (.composite (.composite (.prime (.palette 4 3 [118, 126, 141, 194] [13818010513, 5041892019]) (.composite (.composite (.composite (.prime (.palette 4 3 [115, 121, 131, 161] [8361477641, 6878363163]) (.palette 4 3 [111, 114, 118, 125, 143] [9996261737, 11782715451])))))))))))))))) .size) (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [122, 141, 185, 386] [3282961093, 9848883279]) (.composite (.composite (.prime (.palette 4 3 [120, 135, 168, 291] [9133943491, 8124815433]) (.composite (.prime (.palette 4 3 [118, 130, 151, 227] [9390513023, 8894524029]) (.palette 4 3 [110, 116, 124, 137, 183] [8331979309, 5718922887]))))))) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [119, 134, 165, 283] [16974469997, 11298434631]) (.composite (.prime (.palette 4 3 [117, 129, 149, 221] [16395127921, 9560408403]) (.composite (.composite (.prime (.palette 4 3 [115, 122, 135, 178] [13063716187, 19378660881]) (.composite (.composite (.composite (.prime (.palette 4 3 [113, 117, 126, 148] [14437325699, 3687001737]) .ratio)))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [108, 115, 126, 143, 204] [5942819861, 17828459583]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [107, 112, 117, 127, 156] []) .size) .ratio))))))))))))))))))))))))))) (.exponent 5 (.palette 4 3 [58, 66, 77, 95, 141, 424] []) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3531 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,2,true⟩],25,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [118, 154, 236, 532, 5343] []) (.exponent 6 (.palette 4 3 [57, 62, 71, 87, 144] []) .size)) (.composite (.prime (.exponent 6 (.palette 4 3 [116, 148, 218, 444, 3350] []) (.palette 4 3 [55, 58, 63, 69, 81] [202178467, 249553641])) (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [143, 200, 370, 2252] [13408991447, 8812579461]) (.composite (.composite (.prime (.palette 4 3 [139, 186, 325, 1579] [629228213, 1887684639]) (.composite (.composite (.prime (.palette 4 3 [136, 177, 289, 1179] [11746633691, 3825506193]) (.prime (.palette 4 3 [134, 170, 263, 953] []) (.composite (.composite (.prime (.palette 4 3 [131, 161, 241, 735] [1904362387, 5713087161]) (.composite (.prime (.palette 4 3 [129, 157, 222, 594] [13300937279, 8488416957]) (.prime (.palette 4 3 [128, 151, 205, 473] [7557350833, 6964855059]) (.composite (.composite (.prime (.palette 4 3 [126, 145, 186, 356] [1615092151, 4845276453]) (.composite (.prime (.palette 4 3 [124, 139, 167, 278] [5700609923, 1394632329]) (.composite (.composite (.prime (.palette 4 3 [122, 132, 152, 224] [10787345441, 947641443]) .ratio))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [136, 180, 311, 1445] [8292559177, 7742553051]) (.composite (.composite (.prime (.palette 4 3 [133, 172, 276, 1078] [15000319879, 10730710677]) (.prime (.palette 4 3 [131, 165, 252, 872] []) (.composite (.composite (.prime (.palette 4 3 [128, 157, 230, 673] [9884511263, 12518409309]) (.composite (.prime (.palette 4 3 [127, 152, 212, 543] [2811463291, 8434389873]) (.prime (.palette 4 3 [126, 147, 196, 433] [14236095797, 8438038431]) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [123, 141, 177, 326] [1251004941779, 1011394908537]) .size) (.composite (.prime (.palette 4 3 [122, 135, 160, 255] [14998270927, 10724563821]) .ratio)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [129, 165, 260, 956] [13140518341, 867524943]) (.prime (.palette 4 3 [128, 158, 237, 773] []) (.composite (.composite (.prime (.palette 4 3 [125, 151, 217, 597] [8118901517, 5079689511]) (.composite (.prime (.palette 4 3 [123, 146, 200, 482] [15263701729, 7237075107]) (.prime (.palette 4 3 [122, 141, 184, 384] [7451594543, 3077768589]) (.composite (.composite (.prime (.palette 4 3 [119, 135, 167, 289] [17866228841, 15044656443]) .ratio))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [124, 153, 225, 694] []) (.composite (.composite (.prime (.palette 4 3 [121, 145, 205, 536] [6494579459, 19483738377]) (.composite (.prime (.palette 4 3 [119, 141, 189, 433] [20609074543, 18989412429]) (.prime (.palette 4 3 [119, 136, 175, 345] [20924671361, 19936202883]) (.composite (.composite (.prime (.palette 4 3 [116, 130, 158, 259] [10930568807, 11372800821]) .ratio)))))))))) .size) (.prime (.palette 4 3 [107, 120, 144, 202, 518] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [116, 135, 177, 381] [21707450951, 16572833493]) (.prime (.palette 4 3 [115, 130, 164, 304] [14462107177, 19111561851]) .ratio))) .size) (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [113, 128, 159, 287] [14250690029, 17049383367]) .ratio) .size) .ratio)))))))))))))))))))) (.exponent 5 (.composite (.composite (.prime (.palette 4 3 [59, 65, 75, 95, 172] [3711402121, 56616123]) (.composite (.prime (.palette 4 3 [58, 63, 69, 79, 108] [3619499237, 10858497711]) (.prime (.palette 4 3 [57, 61, 63, 66, 72] [5254479079, 4685846997]) .size)))))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [94, 112, 142, 206, 406, 2807] []) (.exponent 5 (.palette 4 3 [51, 54, 57, 61, 66, 75] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 3 [93, 108, 134, 183, 322, 1702] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [105, 125, 162, 264, 1042] [15145200137, 21874804251]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [103, 118, 148, 221, 689] [23432873963, 17286830529]) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [114, 137, 191, 500] []) (.composite (.composite (.prime (.palette 4 3 [112, 130, 174, 386] [18504804503, 26063418309]) .ratio)))) .size) (.prime (.palette 4 3 [100, 111, 129, 171, 374] []) .ratio))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [101, 116, 144, 211, 631] [25745154007, 19404416901]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [99, 112, 133, 182, 458] [30206132569, 26361680907]) .size) (.prime (.palette 4 3 [98, 108, 125, 164, 342] []) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [108, 128, 172, 406] []) .ratio) .size) .ratio))) .size) .ratio)))))))))))) (.exponent 4 (.palette 4 3 [51, 55, 60, 66, 77, 98, 184] []) .size)) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [93, 110, 140, 201, 393, 2626] []) (.exponent 5 (.palette 4 3 [51, 53, 56, 60, 64, 70] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 3 [92, 107, 132, 178, 311, 1593] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [123, 158, 255, 974] [12552970319, 12527395053]) (.composite (.composite (.prime (.palette 4 3 [120, 151, 227, 727] [15535976033, 21476412195]) (.prime (.palette 4 3 [119, 144, 207, 588] []) (.composite (.composite (.prime (.palette 4 3 [116, 137, 189, 454] [16681712137, 24913620507]) (.composite (.prime (.palette 4 3 [115, 133, 174, 366] [10078457165, 5103855591]) .ratio)))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [116, 145, 214, 645] [15377542259, 17859671385]) (.prime (.palette 4 3 [116, 139, 195, 521] []) (.composite (.composite (.prime (.palette 4 3 [113, 132, 178, 402] [13963402219, 13617251265]) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [99, 112, 134, 184, 468] [26508428239, 16696494957]) .size) (.prime (.palette 4 3 [99, 109, 126, 166, 349] []) .ratio))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [100, 114, 141, 204, 590] [24581647685, 12058494927]) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [110, 130, 176, 428] []) .ratio) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [95, 107, 125, 166, 380] [34088761169, 25158223347]) .size) .ratio))) .size) .ratio))))))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [52, 55, 59, 64, 70, 84] []) .size) .size))) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [80, 89, 103, 126, 168, 285, 1334] []) .size) (.composite (.prime (.exponent 4 (.palette 4 3 [78, 87, 98, 115, 144, 222, 737] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [105, 126, 173, 425] [818574499, 2455723497]) .ratio))) .size) .ratio))) .size) .ratio)) .size) .ratio)))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3532 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,2,false⟩],21,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨29,1,false⟩],31,6⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨31,1,false⟩],33,6⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,2,true⟩],25,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3530,(List.forall_mem_cons.mpr ⟨node3529,(List.forall_mem_cons.mpr ⟨node3531,(by simp)⟩)⟩)⟩) (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.cut 0) (.prime (.cut 1) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [98, 117, 151, 222, 456, 3539] []) (.exponent 5 (.palette 4 3 [53, 57, 61, 66, 75, 95] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 3 [96, 113, 142, 197, 361, 2147] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [133, 175, 296, 1313] [17465558167, 14699400645]) (.composite (.composite (.prime (.palette 4 3 [129, 167, 263, 980] [2910662809, 8731988427]) (.prime (.palette 4 3 [128, 160, 240, 792] []) (.composite (.composite (.prime (.palette 4 3 [125, 152, 219, 612] [11284132097, 15003759363]) (.composite (.prime (.palette 4 3 [124, 147, 202, 494] [13037670181, 1415736687]) (.prime (.palette 4 3 [123, 142, 187, 394] [13971476267, 4217154945]) (.composite (.composite (.prime (.palette 4 3 [120, 136, 169, 296] [16727796941, 12486116967]) (.palette 4 3 [110, 119, 131, 153, 232] [2091373379, 6274120137]))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [126, 160, 248, 869] [7204404379, 408496593]) (.prime (.palette 4 3 [124, 153, 226, 702] []) (.composite (.composite (.prime (.palette 4 3 [122, 146, 207, 542] [12673943123, 16817112825]) (.palette 4 3 [108, 120, 142, 190, 438] [965527481, 2896582443])))))))) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [121, 148, 214, 631] []) (.composite (.composite (.prime (.palette 4 3 [118, 141, 196, 487] [283539869, 850619607]) (.composite (.prime (.palette 4 3 [117, 137, 180, 393] [23164677553, 22372440339]) (.prime (.palette 4 3 [116, 132, 167, 313] [16720517471, 3039960093]) (.composite (.composite (.prime (.palette 4 3 [114, 126, 151, 236] [12766463417, 14738594091]) .ratio)))))))))) .size) (.prime (.palette 4 3 [105, 117, 139, 193, 471] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [113, 131, 169, 346] [13951761881, 15153049995]) (.prime (.palette 4 3 [112, 126, 156, 276] [19787850679, 5959080741]) .ratio))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [102, 111, 124, 152, 260] [19038435275, 569395041]) .size) .ratio)))))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [123, 155, 237, 795] [8067800903, 1070984661]) (.prime (.palette 4 3 [122, 149, 216, 643] []) (.composite (.composite (.prime (.palette 4 3 [119, 142, 198, 496] [5032921567, 15098764701]) (.composite (.prime (.palette 4 3 [117, 138, 182, 400] [8007463739, 889973169]) (.prime (.palette 4 3 [116, 133, 168, 319] [12224435317, 13540887903]) (.composite (.composite (.prime (.palette 4 3 [114, 127, 152, 240] [10710366355, 8998681017]) .ratio))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [104, 119, 144, 205, 577] [13780191667, 15637888281]) .size) (.prime (.palette 4 3 [103, 115, 135, 184, 431] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [110, 127, 162, 317] [23558898685, 12417272823]) (.prime (.palette 4 3 [110, 123, 150, 252] [4158703571, 12476110713]) .ratio))) .size) .ratio)))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [115, 138, 193, 512] []) (.composite (.composite (.prime (.palette 4 3 [112, 131, 176, 395] [17829916099, 24574225737]) (.composite (.prime (.palette 4 3 [111, 127, 162, 319] [2164022063, 6492066189]) .ratio)))))) .size) (.prime (.palette 4 3 [100, 111, 130, 173, 382] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [107, 122, 152, 281] [24807876103, 8881777173]) .ratio)) .size) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 3 [98, 108, 125, 164, 343] []) (.composite (.composite (.prime (.exponent 6 .ratio .size) .ratio)))) .size) .ratio)))))))))))))))))) (.exponent 4 (.palette 4 3 [54, 60, 69, 81, 102, 158, 535] []) .size)) (.cut 2))) (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 3 [72, 85, 109, 174, 648] [51935056871, 155805170613]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [69, 79, 98, 141, 379] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [68, 76, 90, 118, 237] []) .size) (.prime (.palette 4 3 [67, 74, 83, 98, 159] [171244907, 513734721]) (.composite (.prime (.palette 4 3 [66, 70, 74, 82, 102] [1996900183, 903007749]) .size))))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [68, 78, 95, 137, 354] []) .size) (.composite (.prime (.palette 4 3 [67, 75, 88, 114, 222] [4702769459, 3254563737]) (.prime (.palette 4 3 [66, 73, 81, 95, 149] [193020673, 579062019]) (.composite (.prime (.palette 4 3 [65, 69, 73, 80, 95] [3640554437, 67918671]) .size)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [60, 65, 72, 83, 104, 186] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [59, 63, 68, 74, 83, 113] []) .size) .size))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [65, 74, 88, 122, 281] []) .size) (.composite (.prime (.palette 4 3 [64, 71, 82, 102, 176] [4150833113, 5668908939]) (.prime (.palette 4 3 [63, 68, 75, 85, 118] [1275886531, 3827659593]) (.palette 4 3 [59, 62, 65, 67, 71, 76] [594397633, 1783192899]))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [58, 62, 68, 77, 93, 147] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [57, 60, 64, 68, 73, 89] []) .size) .size)))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [57, 61, 67, 75, 90, 138] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [56, 59, 63, 67, 71, 83] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [52, 54, 57, 60, 63, 65, 70] []) .size) .size))))))))) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3533 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,false⟩],33,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 3 [307, 593, 2108, 83864] []) (.exponent 7 (.palette 4 3 [121, 172, 329, 2045] [707629271897, 650571358731]) .size)) (.prime (.exponent 7 (.palette 4 3 [304, 566, 1854, 58278] [10033687739, 30101063217]) (.palette 4 3 [118, 161, 282, 1355] [730148273, 481429779])) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 3 [528, 1583, 41081] [17045181227, 10119182721]) (.composite (.composite (.prime (.palette 4 3 [510, 1475, 32497] [24349276229, 32031467727]) (.prime (.palette 4 3 [504, 1384, 27004] []) (.composite (.composite (.prime (.palette 4 3 [489, 1283, 22565] [40419619213, 39226135719]) (.composite (.prime (.palette 4 3 [479, 1229, 19138] [27743943521, 1199108643]) (.prime (.palette 4 3 [475, 1165, 16371] [10689664687, 32068994061]) (.composite (.composite (.prime (.palette 4 3 [462, 1093, 13428] [40510263529, 39498068667]) (.composite (.prime (.palette 4 3 [455, 1029, 10936] [11872618397, 35617855191]) (.composite (.composite (.prime (.palette 4 3 [444, 952, 8987] [37801980479, 31373219517]) (.composite (.composite (.composite (.prime (.palette 4 3 [432, 894, 7765] [5084855623, 15254566869]) (.composite (.prime (.palette 4 3 [426, 867, 7039] [3665167451, 10995502353]) (.prime (.palette 4 3 [423, 843, 6523] [36646018177, 27905332611]) .ratio)))))))))))))))))))))))))))) (.palette 4 3 [113, 146, 230, 874] [658349513, 266033499])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [288, 490, 1389, 28818] [42320839909, 34675707567]) (.palette 4 3 [107, 130, 190, 543] [701769713, 396294099])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [281, 467, 1235, 21512] [47228327083, 39144078849]) (.palette 4 3 [101, 120, 160, 364] [655648337, 257929971])) (.prime (.palette 4 3 [278, 448, 1126, 17386] []) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 3 [426, 1029, 13425] [46398286981, 22981838223]) (.prime (.palette 4 3 [422, 976, 11484] [48311019467, 28720035681]) (.composite (.composite (.prime (.palette 4 3 [411, 915, 9419] [26989217069, 22861139847]) (.composite (.prime (.palette 4 3 [404, 862, 7671] [13787198257, 41361594771]) .ratio)))))))) (.palette 4 3 [95, 104, 125, 200] [703728353, 402170019])) (.composite (.prime (.exponent 7 (.palette 4 3 [268, 414, 948, 10837] [32458155727, 35849925741]) (.palette 4 3 [92, 100, 112, 152] [396980537, 336434091])) (.prime (.exponent 7 (.palette 4 3 [266, 399, 877, 8645] []) (.palette 4 3 [91, 95, 102, 118] [139971353, 419914059])) .ratio)))))))))))))))))) (.exponent 6 (.palette 4 3 [99, 124, 178, 346, 2266] []) (.palette 4 3 [48, 50, 53, 56, 61] [2587793, 7763379]))) (.composite (.prime (.exponent 6 (.palette 4 3 [201, 296, 547, 1761, 52593] []) (.exponent 6 (.palette 4 3 [95, 117, 158, 275, 1282] [29293364189, 10389752727]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 3 [286, 502, 1468, 35349] [24234977449, 25212303867]) (.palette 4 3 [109, 139, 214, 752] [452482727, 368018421])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [278, 466, 1288, 24797] [46581840331, 32887106913]) (.palette 4 3 [103, 124, 177, 467] [505532927, 527169021])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [270, 444, 1146, 18510] [11457471397, 34372414191]) (.exponent 7 (.palette 4 3 [97, 114, 149, 313] [2648763501983, 939148945629]) .size)) (.prime (.palette 4 3 [268, 426, 1045, 14960] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [262, 405, 955, 11551] [44645618669, 66655632327]) (.palette 4 3 [91, 99, 116, 172] [400535567, 212176941])) (.composite (.prime (.exponent 7 (.palette 4 3 [258, 393, 879, 9325] [56846398273, 28061309379]) (.exponent 7 (.palette 4 3 [89, 95, 104, 131] [3733793717303, 1083472426149]) .size)) .ratio)))))))))))))) (.exponent 6 (.composite (.prime (.palette 4 3 [111, 143, 223, 822] [38079831163, 29103560049]) (.composite (.composite (.prime (.palette 4 3 [108, 133, 196, 576] [32965737697, 13761279651]) (.composite (.composite (.prime (.palette 4 3 [105, 126, 174, 430] [10133033839, 30399101517]) (.prime (.palette 4 3 [104, 121, 159, 347] []) (.composite (.composite (.prime (.palette 4 3 [102, 115, 145, 268] [26712717383, 37570185429]) (.composite (.prime (.palette 4 3 [100, 112, 134, 216] [2424920131, 7274760393]) .ratio)))))))))))))) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [271, 452, 1232, 22686] [13267535159, 39802605477]) (.exponent 7 (.palette 4 3 [100, 120, 169, 428] []) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [264, 431, 1096, 16935] [33103372793, 34547443179]) (.palette 4 3 [95, 110, 142, 287] [414717787, 164775441])) (.prime (.palette 4 3 [262, 413, 999, 13687] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [256, 393, 913, 10568] [64270788961, 46016969763]) (.palette 4 3 [89, 96, 111, 157] [814274443, 284067489])) (.composite (.prime (.exponent 7 (.palette 4 3 [252, 382, 841, 8531] [57244538117, 16303193871]) (.palette 4 3 [87, 92, 99, 120] [669438547, 928937721])) .ratio)))))))))))) (.exponent 6 (.palette 4 3 [90, 103, 125, 179, 482] [28294163981, 34129242663]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [256, 414, 1032, 15018] [22176939707, 66530819121]) (.palette 4 3 [92, 106, 134, 254] [87741313, 263223939])) (.prime (.palette 4 3 [254, 397, 941, 12137] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [248, 378, 860, 9372] [42800012659, 45827627097]) (.palette 4 3 [86, 93, 105, 139] [747549457, 1028348211])) .ratio))))))) (.exponent 6 (.palette 4 3 [86, 95, 110, 141, 283] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [248, 383, 892, 10903] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [242, 364, 815, 8419] [13877900413, 41633701239]) (.palette 4 3 [84, 89, 99, 125] [1133464639, 701949117])) .ratio)))) (.exponent 6 (.palette 4 3 [82, 89, 98, 116, 184] [30780230069, 12714081567]) .size)) (.prime (.palette 4 3 [186, 240, 360, 802, 8143] []) .ratio))))))))))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [103, 130, 188, 378, 2705] [17128128887, 24867950181]) (.palette 4 3 [50, 52, 56, 62, 73] [632657771, 502371393])) (.composite (.prime (.exponent 6 (.palette 4 3 [101, 125, 174, 316, 1696] []) .size) (.prime (.exponent 6 (.palette 4 3 [100, 121, 160, 263, 1140] [25935428633, 16399801419]) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [115, 144, 221, 731] [13938706409, 8321673147]) (.composite (.composite (.prime (.palette 4 3 [112, 137, 196, 546] [4005673703, 12017021109]) (.prime (.palette 4 3 [111, 131, 179, 441] []) (.composite (.composite (.prime (.palette 4 3 [108, 125, 164, 340] [7526721151, 22580163453]) (.composite (.prime (.palette 4 3 [107, 121, 151, 275] [25029285467, 8098964241]) .ratio)))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [108, 132, 185, 484] [27567087077, 7338757551]) (.prime (.palette 4 3 [107, 126, 169, 391] []) (.composite (.composite (.prime (.palette 4 3 [105, 120, 154, 302] [29899562029, 14336182407]) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [94, 105, 122, 160, 351] [20794433641, 20515243323]) .size) (.prime (.palette 4 3 [93, 101, 114, 144, 262] []) .ratio))))))))))))))) (.exponent 5 (.palette 4 3 [49, 52, 55, 60, 68, 87] []) .size))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3534 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨23,1,true⟩],31,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [191, 278, 505, 1559, 41221] []) (.exponent 6 (.palette 4 3 [91, 110, 146, 243, 1005] [6972918037, 20918754111]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 3 [269, 463, 1300, 27706] [32429833985, 37132172547]) (.palette 4 3 [102, 128, 189, 589] [130021327, 390063981])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [261, 429, 1141, 19435] [20529463379, 61588390137]) (.palette 4 3 [96, 114, 156, 366] [1191337831, 1067458101])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [254, 410, 1014, 14508] [67383277469, 51756508887]) (.palette 4 3 [91, 105, 132, 245] [950911495, 346179093])) (.prime (.palette 4 3 [252, 393, 925, 11725] []) .ratio))))))))) (.exponent 6 (.composite (.prime (.palette 4 3 [105, 132, 198, 644] [33374509955, 46204105353]) (.composite (.composite (.prime (.palette 4 3 [102, 122, 174, 451] [29596263545, 34869366123]) (.composite (.composite (.prime (.palette 4 3 [99, 117, 154, 337] [27500362583, 28581663237]) (.prime (.palette 4 3 [98, 112, 141, 272] []) (.composite (.composite (.prime (.palette 4 3 [96, 106, 128, 210] [52383600751, 49311953229]) .ratio)))))))))))) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [255, 417, 1091, 17781] [67740101599, 55561405341]) (.palette 4 3 [94, 111, 149, 335] [891168323, 1306292937])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [249, 398, 970, 13273] [49867235281, 67568983923]) (.palette 4 3 [89, 102, 126, 224] [150014819, 450044457])) (.prime (.palette 4 3 [247, 381, 884, 10728] []) .ratio))))))) (.exponent 6 (.palette 4 3 [86, 97, 115, 159, 378] []) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [241, 382, 914, 11770] [77112366019, 46763473737]) (.exponent 7 (.palette 4 3 [87, 98, 119, 199] [2244163291673, 1286029844043]) .size)) .ratio))) (.exponent 6 (.palette 4 3 [82, 89, 101, 125, 222] []) .size)) .ratio)))))))) (.exponent 5 (.palette 4 3 [81, 93, 113, 151, 256, 1114] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 3 [145, 186, 262, 448, 1234, 25003] []) (.exponent 5 (.prime (.exponent 6 (.palette 4 3 [88, 103, 129, 192, 609] [30027965083, 33257646033]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [87, 98, 116, 161, 391] [36375539015, 47134345173]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [84, 93, 107, 135, 259] [39567962885, 48962582799]) .size) .ratio)))))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [246, 396, 1012, 15300] [85126851889, 84407093139]) (.palette 4 3 [91, 105, 139, 288] [530862221, 9499047])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [239, 378, 900, 11421] [45720419359, 42176001117]) (.palette 4 3 [86, 97, 117, 193] [828586349, 902671431])) .ratio)))))) (.exponent 6 (.palette 4 3 [83, 94, 109, 147, 325] [47488192747, 68026479297]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 .ratio (.exponent 7 (.palette 4 3 [84, 93, 110, 171] [457746789719, 1373240369157]) .size)) .ratio))) (.exponent 6 (.palette 4 3 [79, 86, 96, 116, 191] []) .size)) .ratio))))) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [85, 96, 113, 154, 355] [40115935727, 52239060429]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [83, 90, 103, 129, 235] [36538312061, 32992596087]) .size) .ratio))))) .size)) .ratio)))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [96, 118, 160, 280, 1329] []) .size) (.prime (.exponent 6 (.palette 4 3 [95, 114, 147, 233, 893] [9208215793, 27624647379]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [93, 108, 132, 196, 573] [8650209653, 25950628959]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [91, 102, 121, 164, 379] [26082353135, 30517473741]) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [82, 93, 111, 142, 221, 806] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [91, 104, 126, 181, 493] [9208802363, 27626407089]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [89, 98, 115, 152, 326] [33192335393, 44311170147]) .size) .ratio))))) .size) (.composite (.prime (.exponent 5 .ratio .size) .ratio)))))))) .size)) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 3 [141, 179, 251, 422, 1130, 20948] []) (.exponent 5 (.prime (.exponent 6 (.palette 4 3 [85, 99, 122, 176, 510] [7880313889, 23640941667]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [84, 94, 110, 148, 327] [36969236837, 37291887663]) .size) .ratio))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [235, 374, 926, 12819] [6341029507, 19023088521]) (.palette 4 3 [87, 99, 127, 241] [332462807, 997388421])) .ratio))) (.exponent 6 (.palette 4 3 [80, 90, 103, 135, 272] []) .size)) .ratio)) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [82, 92, 106, 141, 298] [10140742877, 30422228631]) .size) .ratio)) .size)) .ratio))) (.exponent 4 (.palette 4 3 [70, 77, 87, 101, 126, 185, 566] []) .size)) (.composite (.prime (.exponent 4 (.palette 4 3 [116, 138, 171, 229, 361, 880, 11568] []) (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [81, 90, 104, 137, 282] [8924056907, 26772170721]) .size) .ratio)) .size) .ratio) .size)) .ratio)))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3535 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨23,1,false⟩],25,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,false⟩],33,6⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨23,1,true⟩],31,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3533,(List.forall_mem_cons.mpr ⟨node3534,(by simp)⟩)⟩) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.cut 0) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [194, 283, 516, 1612, 44064] []) (.exponent 6 (.palette 4 3 [92, 112, 149, 251, 1074] [35800131527, 15380616021]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 3 [274, 474, 1344, 29617] [45816224107, 24653679681]) (.exponent 7 (.palette 4 3 [104, 131, 196, 630] []) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [266, 439, 1179, 20776] [31717613233, 31705656339]) (.palette 4 3 [98, 117, 162, 392] [376757261, 1130271783])) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 3 [419, 1049, 15508] []) (.composite (.composite (.prime (.palette 4 3 [406, 972, 12959] [48068156533, 3210728799]) (.composite (.prime (.palette 4 3 [398, 931, 10991] [43374264041, 59625921723]) (.prime (.exponent 8 (.palette 4 3 [395, 883, 9401] []) (.palette 4 3 [94, 103, 128] [21889666159, 65668998477])) .ratio))))))) (.exponent 7 (.palette 4 3 [93, 107, 136, 262] [2420452877549, 3100868331207]) .size)) (.prime (.palette 4 3 [256, 402, 956, 12534] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [250, 382, 874, 9678] [30245793527, 10840927461]) (.exponent 7 (.palette 4 3 [87, 94, 106, 144] []) .size)) .ratio)))))))))))) (.exponent 6 (.composite (.prime (.palette 4 3 [107, 135, 204, 688] [12202657729, 36607973187]) (.composite (.composite (.prime (.palette 4 3 [103, 125, 179, 483] [2237354131, 6712062393]) (.composite (.composite (.prime (.palette 4 3 [101, 119, 160, 360] [31140024157, 42870611991]) (.prime (.palette 4 3 [100, 114, 145, 291] []) (.palette 4 3 [90, 97, 109, 133, 225] [17480847983, 1893083469])))))))))) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [260, 426, 1128, 19007] [49021899317, 8635479711]) (.palette 4 3 [96, 113, 155, 358] [271968769, 815906307])) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 3 [407, 1003, 14189] []) (.composite (.composite (.prime (.palette 4 3 [394, 930, 11856] [50522413577, 74661563931]) (.composite (.prime (.palette 4 3 [387, 891, 10055] [59591044429, 24961779687]) .ratio)))))) (.palette 4 3 [91, 104, 130, 240] [823340641, 1188260643])) (.prime (.palette 4 3 [251, 390, 914, 11467] []) .ratio))))))) (.exponent 6 (.palette 4 3 [87, 99, 118, 164, 404] []) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [245, 391, 945, 12582] [72485760641, 44419509123]) (.palette 4 3 [88, 100, 123, 213] [397599859, 1192799577])) (.prime (.palette 4 3 [243, 374, 861, 10169] []) .ratio)))) (.exponent 6 (.palette 4 3 [83, 91, 104, 129, 237] []) .size)) (.composite (.composite (.prime (.exponent 6 .ratio (.exponent 6 (.palette 4 3 [80, 85, 92, 106, 154] [67216198607, 12535400301]) .size)) .ratio))))))))))) (.exponent 5 (.palette 4 3 [82, 94, 115, 155, 265, 1190] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 3 [147, 188, 267, 458, 1276, 26727] []) (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [105, 132, 199, 651] [36314013319, 2392822677]) (.composite (.composite (.prime (.palette 4 3 [102, 123, 175, 457] [8078641861, 24235925583]) (.composite (.composite (.prime (.palette 4 3 [99, 117, 155, 341] [9965963467, 29897890401]) (.prime (.palette 4 3 [98, 112, 141, 275] []) .ratio))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [88, 100, 119, 167, 418] [40754653357, 6028450311]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [86, 94, 109, 140, 276] [47106533143, 10554650949]) .size) .ratio)))))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [250, 405, 1046, 16355] [51754837883, 75120703089]) (.palette 4 3 [92, 108, 143, 308] [1396547311, 1221352653])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [243, 387, 931, 12209] [65659739381, 18881861343]) (.palette 4 3 [88, 99, 121, 206] [534312079, 118791597])) (.prime (.palette 4 3 [241, 371, 848, 9867] []) .ratio))))))) (.exponent 6 (.palette 4 3 [85, 95, 112, 152, 347] [21725964857, 65177894571]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [236, 372, 876, 10827] [43945169519, 31655745357]) (.palette 4 3 [85, 95, 114, 183] [603336541, 140346903])) .ratio))) (.exponent 6 (.palette 4 3 [81, 87, 99, 120, 204] []) .size)) .ratio))))) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [86, 97, 115, 159, 380] [9855681253, 29567043759]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [84, 92, 106, 133, 251] [16269654847, 48808964541]) .size) .ratio))))) .size)) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [231, 361, 838, 9905] [14627343211, 43882029633]) (.palette 4 3 [83, 92, 109, 167] [587513489, 1762540467])) .ratio))) (.exponent 6 (.palette 4 3 [79, 85, 96, 115, 186] []) .size)) .ratio))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [81, 88, 100, 122, 210] [54973456807, 79274262261]) .size) .ratio))) .size)) .ratio))))))))) (.exponent 4 (.palette 4 3 [75, 88, 104, 132, 193, 391, 2891] []) (.exponent 4 (.prime (.exponent 5 (.palette 4 3 [50, 53, 57, 62, 72, 99] [3108241349, 9324724047]) .size) .size) .size))) (.cut 1)))) (.exponent 3 (.palette 4 3 [69, 78, 91, 109, 140, 208, 439, 3646] []) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 3 [58, 64, 73, 91, 158] [11898770393, 11860048779]) (.composite (.prime (.palette 4 3 [57, 61, 67, 76, 99] [3761447701, 11284343103]) .size))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 3 [55, 59, 63, 70, 83] [4218478063, 12655434189]) .size)) .size) .size)))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 3 [54, 58, 62, 67, 77] [994017677, 2982053031]) .size)) .size) .size))) .size) .size)))) .size))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3536 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩],19,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],75,4⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],45,5⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],33,6⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩],31,7⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩],25,8⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨19,2,false⟩],21,8⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨23,1,false⟩],25,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3518,(List.forall_mem_cons.mpr ⟨node3520,(List.forall_mem_cons.mpr ⟨node3522,(List.forall_mem_cons.mpr ⟨node3525,(List.forall_mem_cons.mpr ⟨node3528,(List.forall_mem_cons.mpr ⟨node3532,(List.forall_mem_cons.mpr ⟨node3535,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [373, 779, 3315, 233938] []) (.exponent 7 (.palette 4 3 [151, 233, 545, 6322] []) (.palette 4 3 [61, 70, 89, 170] [346910027, 141248481]))) (.composite (.prime (.exponent 7 (.palette 4 3 [363, 740, 2942, 163315] []) (.exponent 7 (.palette 4 3 [143, 214, 459, 3983] [733621545551, 651057839853]) (.palette 4 3 [56, 62, 71, 97] [188777911, 116592933]))) (.prime (.exponent 7 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.cut 0)))))))))))))))) (.exponent 7 (.palette 4 3 [140, 202, 394, 2639] [374249889719, 271390334757]) (.palette 4 3 [54, 57, 60, 61] [315296933, 46409199]))) (.cut 1))))))) (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [158, 247, 595, 7546] [10817599373, 4540759719]) (.composite (.prime (.palette 4 3 [154, 235, 528, 5268] [10783395961, 4438149483]) (.prime (.palette 4 3 [152, 225, 464, 3660] [13851987107, 13643922921]) (.composite (.prime (.palette 4 3 [148, 210, 396, 2580] [4358870383, 13076611149]) (.composite (.composite (.prime (.palette 4 3 [144, 194, 348, 1810] [10975083517, 5013212151]) (.composite (.composite (.prime (.palette 4 3 [140, 185, 309, 1351] [8439717139, 11363132217]) (.prime (.palette 4 3 [139, 178, 282, 1092] []) (.composite (.composite (.prime (.palette 4 3 [136, 169, 258, 843] [4515806603, 13547419809]) (.composite (.prime (.palette 4 3 [134, 164, 237, 680] [9175486231, 13570439493]) (.prime (.palette 4 3 [133, 158, 219, 543] [9306459737, 7340811]) (.composite (.composite (.prime (.palette 4 3 [130, 152, 199, 408] [10366224719, 3186635757]) (.composite (.prime (.palette 4 3 [129, 146, 179, 319] [8521489147, 11608448241]) (.composite (.composite (.prime (.palette 4 3 [126, 138, 162, 257] [10612763209, 3926251227]) (.composite (.composite (.composite (.prime (.palette 4 3 [124, 133, 151, 214] [1536524033, 4609572099]) (.composite (.prime (.palette 4 3 [123, 130, 144, 190] [13773549901, 13408611303]) (.palette 4 3 [118, 122, 128, 138, 170] [9482639201, 535879203])))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 4 3 [59, 67, 78, 106, 243] []) .size))) (.cut 2)) (.exponent 5 (.palette 4 3 [95, 119, 160, 253, 615, 8066] []) (.exponent 5 (.prime (.palette 4 3 [61, 69, 82, 114, 278] [9256936391, 4103199573]) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [58, 64, 74, 92, 162] []) .size) (.composite (.prime (.palette 4 3 [57, 62, 68, 77, 102] [9885440881, 5988713043]) (.palette 4 3 [54, 57, 60, 62, 64, 68] [2953712921, 8861138763]))))))) .size))) (.cut 3)))) (.exponent 4 (.palette 4 3 [83, 99, 125, 170, 273, 691, 10171] []) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 3 [67, 77, 96, 144, 442] [2079333839, 6238001517]) (.composite (.composite (.prime (.palette 4 3 [64, 72, 86, 117, 258] [4359301757, 5629073271]) (.composite (.prime (.palette 4 3 [63, 69, 79, 97, 162] [2843931049, 1082961147]) (.prime (.palette 4 3 [62, 67, 73, 81, 109] [6695914163, 5190078489]) .size))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [63, 71, 84, 113, 241] []) .size) (.composite (.prime (.palette 4 3 [62, 68, 77, 94, 151] [4486616891, 5514429873]) (.prime (.palette 4 3 [61, 66, 71, 78, 101] [1506278617, 4518835851]) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [56, 60, 65, 73, 86, 127] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [55, 58, 61, 65, 68, 77] []) .size) .size))))))))) .size))) (.cut 4))) (.cut 5)) (.composite (.prime (.cut 6) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [183, 263, 467, 1388, 32692] []) (.exponent 6 (.palette 4 3 [87, 104, 135, 216, 797] [18645708031, 55937124093]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 3 [254, 429, 1157, 21973] [44908326851, 59528318793]) (.palette 4 3 [97, 118, 168, 467] [1388810413, 1033236999])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [246, 397, 1016, 15414] [41952572729, 41261473707]) (.palette 4 3 [91, 105, 139, 290] [1441843573, 1192336479])) .ratio))))) (.exponent 6 (.palette 4 3 [85, 99, 122, 176, 511] [17861544679, 53584634037]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [241, 386, 972, 14102] [63908280541, 7151217303]) (.palette 4 3 [89, 102, 133, 266] [270695177, 812085531])) .ratio))) (.exponent 6 (.palette 4 3 [82, 92, 107, 141, 300] []) .size)) .ratio))))) (.exponent 5 (.palette 4 3 [78, 88, 106, 140, 228, 883] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 3 [140, 177, 247, 414, 1099, 19830] []) (.exponent 5 (.prime (.exponent 6 (.palette 4 3 [84, 98, 120, 171, 483] [64475443729, 51360708147]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [83, 93, 108, 144, 310] [46485297941, 61965553983]) .size) .ratio))) .size)) (.prime (.exponent 5 .ratio (.exponent 5 (.composite (.prime (.exponent 6 .ratio .size) .ratio)) .size)) .ratio)))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [92, 111, 148, 249, 1054] []) .size) (.prime (.exponent 6 (.palette 4 3 [91, 107, 136, 207, 708] [30436372627, 42695651001]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [89, 102, 122, 174, 454] [39411722783, 12169422429]) .size) .ratio))))) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [79, 89, 105, 132, 197, 639] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [87, 98, 116, 161, 391] [32289619697, 35462374611]) .size) .ratio)) .size) .ratio)))))) .size)) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 3 [136, 171, 237, 391, 1006, 16614] []) (.exponent 5 (.prime (.exponent 6 (.palette 4 3 [81, 93, 113, 157, 405] [82457088547, 78668338281]) .size) .ratio) .size)) .ratio)) (.exponent 4 (.palette 4 3 [68, 74, 83, 96, 117, 165, 449] []) .size)) .ratio)))) (.exponent 3 (.palette 4 3 [65, 72, 81, 93, 113, 152, 257, 1127] []) .size)) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 3 [134, 169, 233, 382, 973, 15542] []) (.exponent 5 (.prime (.exponent 6 (.palette 4 3 [80, 92, 110, 152, 379] [49382923817, 58173876859, 66964829901]) .size) .ratio) .size)) .ratio)) (.exponent 4 (.palette 4 3 [67, 73, 82, 94, 114, 160, 420] []) .size)) .ratio))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 3 [76, 85, 98, 121, 174, 501] []) .size) .ratio)) .size) .ratio))) .size)) .ratio))))))) _ (by decide) (by decide) (by decide)
end RankTwelveCertificate


theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
  apply (RankTwelveExport.closed_iff ([(3,1,true),(7,1,true),(13,2,true)],19,9)).mpr
  exact RankTwelveCertificate.node3536
