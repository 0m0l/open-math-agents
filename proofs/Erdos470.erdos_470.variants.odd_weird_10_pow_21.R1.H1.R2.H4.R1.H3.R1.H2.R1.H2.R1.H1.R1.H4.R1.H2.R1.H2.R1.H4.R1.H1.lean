import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
theorem node3541 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],33,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [662, 1675, 10454, 2325620] []) (.exponent 7 (.palette 5 6 [268, 502, 1718, 62854] []) (.exponent 7 (.palette 5 6 [108, 150, 282, 1698] []) .size))) (.composite (.prime (.exponent 7 (.palette 5 6 [645, 1593, 9276, 1623546] []) (.exponent 7 (.palette 5 6 [255, 462, 1448, 39598] [29742990007]) (.exponent 7 (.palette 5 6 [100, 133, 226, 965] []) .size))) (.prime (.exponent 7 (.composite (.prime (.exponent 8 (.palette 5 6 [1522, 8158, 1128226] [62812265627]) (.palette 5 6 [421, 1190, 24004] [756646741])) (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1462, 7281, 869289] [31683364673]) (.palette 5 6 [389, 1000, 16401] [1736270941])) (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1411, 6787, 687646] [81311557391]) (.palette 5 6 [362, 883, 11655] [1708063549])) (.prime (.exponent 8 (.palette 5 6 [1395, 6369, 571424] []) (.palette 5 6 [354, 815, 9367] [1409582989])) (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1352, 5903, 477492] []) (.palette 5 6 [333, 721, 7126] [758241421])) (.composite (.prime (.exponent 8 (.palette 5 6 [1326, 5656, 404961] [129744515939]) (.palette 5 6 [320, 671, 5703] [1608072709])) (.prime (.exponent 8 (.palette 5 6 [1314, 5362, 346412] [20869928653]) (.palette 5 6 [314, 627, 4745] [712501861])) (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1280, 5028, 284136] [79944162811]) (.palette 5 6 [298, 565, 3596] [568463509])) (.composite (.prime (.exponent 8 (.palette 5 6 [1259, 4737, 231410] []) (.palette 5 6 [288, 520, 2788] [403106221])) (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1230, 4382, 190168] [168063933821]) (.palette 5 6 [275, 464, 2136] [882344389])) (.composite (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1195, 4114, 164320] []) (.palette 5 6 [260, 417, 1694] [934364341])) (.composite (.prime (.exponent 8 (.palette 5 6 [1179, 3992, 148963] []) (.palette 5 6 [253, 397, 1474] [1779791869])) (.prime (.palette 5 6 [1172, 3878, 138030] [1695497923]) (.composite (.prime (.exponent 8 (.palette 5 6 [1157, 3770, 125815] [140446366367]) (.palette 5 6 [243, 364, 1175] [403041181])) (.prime (.exponent 8 (.palette 5 6 [1150, 3669, 106001] [179190598441]) (.palette 5 6 [240, 351, 972] [358242349])) .ratio))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 5 6 [249, 434, 1244, 26237] [40838549983]) (.exponent 7 (.palette 5 6 [97, 124, 189, 610] [3258009642781]) .size))) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1419, 6965, 795307] [65784396037]) (.palette 5 6 [377, 956, 15005] [319754129])) (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1369, 6492, 629123] [50672970379]) (.palette 5 6 [351, 845, 10663] [1434692081])) (.prime (.exponent 8 (.palette 5 6 [1354, 6092, 522793] []) (.palette 5 6 [344, 780, 8570] [1794106241])) (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1313, 5647, 436854] []) (.palette 5 6 [323, 689, 6520] [1115371649])) (.composite (.prime (.exponent 8 (.palette 5 6 [1287, 5410, 370496] [97016985391]) (.palette 5 6 [311, 642, 5218] [1456156121])) (.prime (.exponent 8 (.palette 5 6 [1276, 5128, 316931] [115767173057]) (.palette 5 6 [305, 600, 4341] [1382241209])) (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1242, 4809, 259954] [52358520359]) (.palette 5 6 [289, 541, 3290] [2033546921])) (.composite (.prime (.exponent 8 (.palette 5 6 [1222, 4531, 211715] []) (.palette 5 6 [280, 497, 2550] [1114236449])) (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1194, 4191, 173984] [25003296049]) (.palette 5 6 [267, 444, 1954] [1115967641])) (.composite (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1160, 3935, 150335] []) (.palette 5 6 [252, 399, 1549] [628953929])) (.composite (.prime (.exponent 8 (.palette 5 6 [1145, 3818, 136285] []) (.palette 5 6 [245, 379, 1349] [427338161])) (.prime (.palette 5 6 [1137, 3710, 126283] [1690499087]) (.composite (.prime (.exponent 8 (.palette 5 6 [1123, 3606, 115107] [185824376923]) (.palette 5 6 [236, 348, 1075] [466625489])) .ratio)))))))))))))))))))))))))))))) (.exponent 7 (.palette 5 6 [238, 393, 1015, 16921] [70667931463]) (.exponent 7 (.palette 5 6 [91, 109, 148, 360] []) .size))) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1316, 6113, 557902] [73782139921]) (.palette 5 6 [338, 795, 9455] [1412496419])) (.prime (.exponent 8 (.palette 5 6 [1301, 5737, 463608] []) (.palette 5 6 [330, 734, 7600] [1791317459])) (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1261, 5317, 387399] []) (.palette 5 6 [310, 649, 5782] [1910564051])) (.composite (.prime (.exponent 8 (.palette 5 6 [1237, 5094, 328553] [171128840509]) (.palette 5 6 [298, 604, 4627] [2342975579])) (.prime (.exponent 8 (.palette 5 6 [1226, 4829, 281052] [115261431443]) (.palette 5 6 [293, 565, 3850] [2037047291])) (.composite (.composite (.prime (.palette 5 6 [1194, 4529, 230525] [2035755941]) (.composite (.prime (.palette 5 6 [1174, 4267, 187747] [2110330633]) (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1147, 3947, 154287] [151978529251]) (.palette 5 6 [257, 418, 1733] [2351791259])) (.composite (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1115, 3705, 133316] []) (.palette 5 6 [242, 376, 1374] [112044971])) (.composite (.prime (.palette 5 6 [1100, 3596, 120857] [2112653839]) (.prime (.palette 5 6 [1093, 3493, 111986] [2280360413]) .ratio))))))))))))))))))))))))) (.exponent 7 (.palette 5 6 [224, 350, 839, 10526] []) (.exponent 7 (.palette 5 6 [83, 93, 115, 198] [3875126759171]) .size))) (.composite (.composite (.prime (.exponent 7 (.prime (.exponent 8 (.palette 5 6 [1255, 5437, 416462] []) (.palette 5 6 [319, 696, 6827] [412506653])) (.composite (.composite (.prime (.palette 5 6 [1217, 5040, 348002] [1992767639]) (.composite (.prime (.exponent 8 (.palette 5 6 [1193, 4828, 295141] [181581595603]) (.palette 5 6 [288, 573, 4156] [1996739093])) (.prime (.exponent 8 (.palette 5 6 [1182, 4577, 252470] [136829996381]) (.palette 5 6 [283, 535, 3458] [1038126197])) (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1152, 4293, 207082] [61863315947]) (.palette 5 6 [268, 483, 2621] [1287043493])) (.composite (.prime (.palette 5 6 [1133, 4044, 168654] [2440058311]) (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1107, 3741, 138597] [186728104717]) (.palette 5 6 [248, 396, 1557] [1113924053])) (.composite (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1076, 3512, 119759] []) (.palette 5 6 [234, 356, 1234] [1598703557])) .ratio))))))))))))))))))) (.exponent 7 (.palette 5 6 [212, 322, 707, 7058] [111844275007]) (.palette 5 6 [76, 82, 92, 119] [34720973]))) (.prime (.exponent 7 (.palette 5 6 [584, 1203, 4956, 336592] []) (.exponent 7 (.palette 5 6 [209, 305, 634, 5517] [75829527727]) (.palette 5 6 [74, 77, 81, 90] [16079707]))) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [571, 1144, 4531, 259900] []) (.exponent 7 (.palette 5 6 [199, 281, 553, 3879] []) .size)) (.composite (.prime (.exponent 7 (.prime (.exponent 8 (.palette 5 6 [1112, 4172, 209799] [71101892249]) (.palette 5 6 [266, 488, 2873] [3068277713])) (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1083, 3913, 172082] [20304712463]) (.palette 5 6 [252, 440, 2178] [942412097])) (.composite (.prime (.exponent 8 (.palette 5 6 [1065, 3687, 140149] []) (.palette 5 6 [244, 404, 1688] [2232921593])) (.composite (.composite (.prime (.palette 5 6 [1041, 3410, 115172] [2241184393]) .ratio))))))))) (.exponent 7 (.palette 5 6 [193, 268, 495, 2954] [150764022487]) .size)) (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 6 [1073, 3859, 167368] [1248952801]) (.composite (.prime (.palette 5 6 [1055, 3636, 136310] [1504282613]) .ratio))))) (.exponent 7 (.palette 5 6 [191, 256, 451, 2292] [161313087223]) .size)) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.exponent 8 (.palette 5 6 [1028, 3495, 125957] []) (.palette 5 6 [235, 383, 1517] [1800737857])) .ratio)) (.exponent 7 (.palette 5 6 [183, 239, 393, 1594] []) .size)) .ratio)))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3542 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],33,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [359, 617, 1501, 8490, 1360268] []) (.exponent 6 (.palette 5 6 [174, 250, 450, 1395, 36764] []) (.exponent 6 (.palette 5 6 [84, 101, 135, 229, 993] []) .size))) (.composite (.prime (.exponent 6 (.palette 5 6 [351, 595, 1386, 7094, 853049] []) (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [235, 402, 1107, 20806] [89464545019]) (.palette 5 6 [91, 114, 168, 483] [197227633])) (.composite (.prime (.exponent 7 (.palette 5 6 [229, 375, 945, 14666] [77998998311]) (.palette 5 6 [87, 103, 137, 312] [2166335113])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [223, 347, 830, 10288] [123907111589]) (.exponent 7 (.palette 5 6 [82, 92, 114, 194] []) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [217, 331, 738, 7680] [12236528363]) (.palette 5 6 [78, 85, 96, 130] [2266307857])) (.prime (.exponent 7 (.palette 5 6 [215, 318, 673, 6207] [24408507997]) (.palette 5 6 [77, 80, 86, 101] [1649647777])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [210, 302, 615, 4792] []) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [207, 293, 566, 3868] [108798144527]) .size) .ratio))))))))))))))) (.exponent 6 (.palette 5 6 [79, 92, 116, 173, 507] []) .size))) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 6 [1273, 5913, 573361] [2199490129]) (.composite (.composite (.prime (.palette 5 6 [1228, 5512, 453554] [2817062143]) (.prime (.palette 5 6 [1214, 5172, 376897] [2772562217]) (.composite (.composite (.prime (.palette 5 6 [1177, 4794, 314941] [2655002711]) (.composite (.prime (.exponent 8 (.palette 5 6 [1154, 4593, 267102] [189937369747]) (.palette 5 6 [278, 545, 3762] [2592931157])) (.prime (.palette 5 6 [1144, 4354, 228485] [1796864669]) (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1114, 4084, 187409] [181938233003]) (.palette 5 6 [259, 459, 2372] [1120381157])) (.composite (.prime (.exponent 8 (.palette 5 6 [1096, 3847, 152632] []) (.palette 5 6 [251, 422, 1838] [327998333])) .ratio)))))))))))))))))) (.exponent 7 (.palette 5 6 [219, 352, 862, 12199] [101738596171]) (.palette 5 6 [83, 97, 125, 259] [59049893]))) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 6 [1180, 5191, 402208] [2339773357]) (.prime (.exponent 8 (.palette 5 6 [1167, 4871, 334229] [82762251083]) (.palette 5 6 [296, 623, 5479] [2541361703])) (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1131, 4515, 279287] []) (.palette 5 6 [278, 551, 4168] [592694567])) (.composite (.prime (.palette 5 6 [1109, 4325, 236864] [2036842153]) (.prime (.exponent 8 (.palette 5 6 [1099, 4100, 202618] [217728608231]) (.palette 5 6 [263, 479, 2775] [1947715247])) (.composite (.composite (.prime (.palette 5 6 [1070, 3845, 166193] [2703696497]) .ratio))))))))))))) (.exponent 7 (.palette 5 6 [206, 314, 713, 7588] []) (.palette 5 6 [76, 83, 97, 143] [44640407]))) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 5 6 [1126, 4617, 300240] [1775655461]) (.composite (.composite (.prime (.palette 5 6 [1091, 4279, 250885] [3141820763]) (.composite (.prime (.palette 5 6 [1070, 4099, 212776] [1885376551]) (.prime (.palette 5 6 [1060, 3886, 182013] [3633493577]) .ratio))))))) (.exponent 7 (.palette 5 6 [196, 289, 601, 5088] [17792773219]) (.palette 5 6 [70, 74, 78, 86] [29403641]))) (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 6 [1079, 4208, 242659] [2259045997]) (.composite (.prime (.exponent 8 (.palette 5 6 [1058, 4032, 205800] [185114027969]) (.palette 5 6 [255, 478, 2898] [1385587639])) (.prime (.palette 5 6 [1049, 3822, 176045] [2848272463]) .ratio)))))) (.exponent 7 (.palette 5 6 [192, 274, 538, 3978] [138341706259]) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [526, 1026, 3847, 187370] []) (.exponent 7 (.palette 5 6 [183, 252, 470, 2796] []) .size)) (.composite (.prime (.exponent 7 .ratio (.exponent 7 (.palette 5 6 [178, 240, 420, 2130] [30446887579]) .size)) .ratio)))))))))))))) (.exponent 6 (.composite (.prime (.palette 5 6 [224, 363, 901, 13333] [2604618959]) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [217, 336, 791, 9353] [140017062941]) (.palette 5 6 [80, 89, 108, 176] [765575497])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [212, 321, 704, 6982] [90117461747]) (.palette 5 6 [76, 82, 91, 118] [1128229033])) (.prime (.exponent 7 (.palette 5 6 [210, 308, 641, 5643] [137098070293]) (.palette 5 6 [75, 78, 82, 92] [788918713])) (.composite (.composite (.prime (.palette 5 6 [205, 292, 586, 4357] [2334874219]) (.composite (.prime (.exponent 7 (.palette 5 6 [202, 284, 540, 3517] [19600076663]) .size) .ratio)))))))))))))) (.exponent 6 (.palette 5 6 [77, 87, 103, 137, 310] [61257006211]) .size))) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 6 [1145, 4965, 367978] [3227033633]) (.prime (.palette 5 6 [1133, 4659, 305784] [3356191927]) (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1098, 4318, 255518] []) (.palette 5 6 [270, 527, 3813] [1819237123])) (.composite (.prime (.palette 5 6 [1077, 4137, 216705] [2479750157]) (.prime (.palette 5 6 [1067, 3922, 185374] [2657235139]) .ratio)))))))))) (.exponent 7 (.palette 5 6 [202, 305, 682, 6942] []) (.palette 5 6 [74, 81, 93, 130] [14252083]))) (.composite (.composite (.prime (.exponent 7 (.prime (.exponent 8 (.palette 5 6 [1093, 4416, 274687] [72222233209]) (.palette 5 6 [277, 565, 4503] [74425069])) (.composite (.composite (.prime (.palette 5 6 [1059, 4093, 229533] [3657987847]) (.composite (.prime (.palette 5 6 [1039, 3921, 194667] [2106108419]) (.prime (.palette 5 6 [1029, 3717, 166523] [1503021613]) .ratio))))))) (.exponent 7 (.palette 5 6 [191, 280, 574, 4655] [52106302511]) (.palette 5 6 [69, 72, 74, 78] [40784029]))) (.prime (.exponent 7 (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1047, 4025, 222008] []) (.palette 5 6 [258, 491, 3313] [62093579])) (.composite (.prime (.exponent 8 (.palette 5 6 [1027, 3856, 188285] [292255120261]) (.palette 5 6 [248, 457, 2651] [1566734291])) (.prime (.palette 5 6 [1018, 3656, 161063] [1395001547]) .ratio)))))) (.exponent 7 (.palette 5 6 [188, 266, 515, 3639] [87401434271]) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [514, 996, 3680, 171423] []) (.exponent 7 (.palette 5 6 [179, 245, 449, 2558] []) .size)) .ratio)))))))))) (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [208, 317, 724, 7829] [2598025301]) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [202, 302, 644, 5844] [116243063867]) (.palette 5 6 [73, 77, 83, 99] [2604813313])) (.prime (.palette 5 6 [201, 290, 587, 4723] []) (.composite (.composite (.prime (.palette 5 6 [196, 276, 536, 3647] [1682607859]) .ratio)))))))))) (.exponent 6 (.palette 5 6 [73, 79, 87, 105, 166] []) .size))) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.prime (.palette 5 6 [1050, 4158, 243591] [1443756091]) (.composite (.composite (.prime (.palette 5 6 [1018, 3854, 203548] [1581866053]) (.composite (.prime (.palette 5 6 [998, 3692, 172629] [2628261881]) .ratio)))))) (.exponent 7 (.palette 5 6 [186, 269, 541, 4128] [262883964989]) .size)) (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 6 [1006, 3791, 196875] [1030705907]) (.composite (.prime (.palette 5 6 [987, 3631, 166969] [1820068639]) .ratio))))) (.exponent 7 (.palette 5 6 [182, 255, 485, 3227] [106516518029]) .size)) .ratio)))) (.exponent 6 (.palette 5 6 [151, 191, 279, 571, 4596] []) (.exponent 6 (.palette 5 6 [68, 70, 74, 78, 86] [143134462301]) .size))) (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 6 [971, 3593, 176853] [4917884669]) .ratio))) (.exponent 7 (.palette 5 6 [178, 246, 460, 2899] [4742138243]) .size)) .ratio) (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [179, 249, 467, 2997] [25381996597]) .size) .ratio) .size)) .ratio)))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3543 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩],33,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [354, 607, 1468, 8212, 1272509] []) (.exponent 6 (.palette 5 6 [172, 246, 440, 1350, 34392] []) (.exponent 6 (.palette 5 6 [83, 99, 132, 221, 929] []) .size))) (.composite (.prime (.exponent 6 (.palette 5 6 [347, 585, 1356, 6861, 798014] []) (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [231, 393, 1071, 19463] [9542046641]) (.palette 5 6 [90, 112, 163, 452] [1403613587])) (.composite (.prime (.exponent 7 (.palette 5 6 [226, 366, 914, 13720] [106897001269]) (.palette 5 6 [86, 101, 133, 291] [868928987])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [219, 340, 803, 9624] [118955757871]) (.palette 5 6 [81, 90, 110, 181] [2004762707])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [213, 324, 714, 7184] [44332319617]) (.palette 5 6 [77, 83, 92, 121] [2043259763])) (.prime (.exponent 7 (.palette 5 6 [211, 311, 651, 5806] []) (.palette 5 6 [75, 79, 83, 95] [2393522723])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [206, 295, 595, 4483] []) .size) .ratio))))))))))))) (.exponent 6 (.palette 5 6 [78, 91, 114, 167, 474] []) .size))) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1245, 5720, 536370] [134495717171]) (.palette 5 6 [331, 785, 10120] [1891296967])) (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1201, 5331, 424292] [3953858237]) (.palette 5 6 [308, 694, 7191] [2495090023])) (.prime (.palette 5 6 [1188, 5003, 352581] [1884186043]) (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1151, 4637, 294622] []) (.palette 5 6 [283, 566, 4397] [666634327])) (.composite (.prime (.exponent 8 (.palette 5 6 [1129, 4442, 249869] [165929485433]) (.palette 5 6 [272, 527, 3519] [1986131263])) (.prime (.exponent 8 (.palette 5 6 [1119, 4211, 213744] [171622170391]) (.palette 5 6 [267, 492, 2928] [1284457567])) (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1090, 3950, 175318] [144080592577]) (.palette 5 6 [254, 444, 2219] [2454543343])) .ratio)))))))))))))))) (.exponent 7 (.palette 5 6 [216, 345, 834, 11412] [117317296289]) (.exponent 7 (.palette 5 6 [82, 95, 121, 242] []) .size))) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 6 [1154, 5020, 376259] [3043518023]) (.prime (.palette 5 6 [1141, 4711, 312666] [2082200737]) (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1106, 4367, 261269] []) (.palette 5 6 [272, 533, 3899] [2214406453])) (.composite (.prime (.exponent 8 (.palette 5 6 [1085, 4183, 221582] [241807093307]) (.palette 5 6 [262, 496, 3120] [1283862637])) (.prime (.exponent 8 (.palette 5 6 [1075, 3966, 189546] [77186328949]) (.palette 5 6 [257, 464, 2596] [529414093])) .ratio)))))))))) (.exponent 7 (.palette 5 6 [203, 307, 689, 7099] []) (.exponent 7 (.palette 5 6 [75, 81, 94, 133] [6588917979013]) .size))) (.composite (.composite (.prime (.exponent 7 (.prime (.exponent 8 (.palette 5 6 [1101, 4465, 280869] []) (.palette 5 6 [279, 571, 4604] [1154708059])) (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1067, 4139, 234699] []) (.palette 5 6 [262, 505, 3502] [2682005851])) (.composite (.prime (.palette 5 6 [1047, 3965, 199048] [1685254709]) (.prime (.palette 5 6 [1037, 3759, 170270] [3132226843]) .ratio))))))) (.exponent 7 (.palette 5 6 [192, 282, 581, 4760] [186172470761]) (.palette 5 6 [69, 72, 75, 80] [1606699]))) (.prime (.exponent 7 (.palette 5 6 [529, 1055, 4070, 227004] []) (.exponent 7 (.palette 5 6 [189, 268, 521, 3721] [95766928121]) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [517, 1003, 3721, 175281] []) (.exponent 7 (.palette 5 6 [180, 247, 454, 2616] []) .size)) .ratio)))))))))))) (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [220, 355, 872, 12473] [31256060461]) (.palette 5 6 [84, 98, 127, 265] [665022563])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [214, 329, 765, 8750] [89653832599]) (.palette 5 6 [79, 87, 105, 165] [322244123])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [208, 314, 681, 6531] [112329406873]) (.palette 5 6 [75, 80, 88, 110] [768427067])) (.prime (.exponent 7 (.palette 5 6 [206, 301, 620, 5279] []) (.palette 5 6 [74, 76, 79, 86] [2032393067])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [202, 286, 567, 4076] []) .size) .ratio)))))))))))) (.exponent 6 (.palette 5 6 [76, 86, 101, 133, 290] [19311832649]) .size))) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 6 [1120, 4802, 344237] [1693446307]) (.prime (.palette 5 6 [1108, 4506, 286056] [3016371173]) (.composite (.composite (.prime (.palette 5 6 [1074, 4177, 239033] [2461020059]) (.composite (.prime (.palette 5 6 [1053, 4001, 202724] [3614334823]) (.prime (.palette 5 6 [1043, 3793, 173415] [1630460681]) .ratio)))))))))) (.exponent 7 (.palette 5 6 [198, 298, 659, 6495] []) (.palette 5 6 [73, 79, 90, 122] [34737497]))) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 5 6 [1069, 4271, 256966] [1464393131]) (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1036, 3959, 214725] []) (.palette 5 6 [255, 483, 3204] [1843846919])) (.composite (.prime (.exponent 8 (.palette 5 6 [1016, 3792, 182108] [21774046921]) (.palette 5 6 [245, 450, 2564] [4134717551])) .ratio)))))) (.exponent 7 (.palette 5 6 [188, 274, 556, 4355] [183659282509]) (.palette 5 6 [68, 70, 72, 73] [66978071]))) (.prime (.exponent 7 (.palette 5 6 [518, 1024, 3893, 207684] []) (.exponent 7 (.palette 5 6 [185, 260, 498, 3404] [24000644509]) .size)) .ratio))))))) (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [205, 310, 700, 7324] [2309633599]) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [199, 296, 623, 5467] [149807747953]) (.palette 5 6 [72, 76, 81, 92] [2087849027])) (.prime (.palette 5 6 [197, 283, 567, 4418] []) (.composite (.composite (.prime (.exponent 7 .ratio .size) .ratio)))))))))) (.exponent 6 (.palette 5 6 [72, 78, 86, 102, 155] []) .size))) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.prime (.palette 5 6 [1027, 4022, 227875] [1398771569]) (.composite (.composite (.prime (.palette 5 6 [995, 3728, 190416] [1701350927]) .ratio)))) (.exponent 7 (.palette 5 6 [182, 263, 523, 3862] [208973762551]) .size)) (.prime (.exponent 7 (.palette 5 6 [502, 984, 3666, 184173] []) (.exponent 7 (.palette 5 6 [179, 250, 469, 3019] [211996948711]) .size)) .ratio)))) (.exponent 6 (.palette 5 6 [149, 187, 273, 552, 4299] []) (.exponent 6 (.palette 5 6 [67, 69, 72, 75, 81] [56309347159]) .size))) (.composite (.composite (.prime (.exponent 6 .ratio (.exponent 6 (.prime (.palette 5 6 [176, 244, 452, 2804] [3953593823]) .ratio) .size)) .ratio)))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3544 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩],31,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],33,5⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],33,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3541,(List.forall_mem_cons.mpr ⟨node3542,(by simp)⟩)⟩) (.exponent 5 (.prime (.exponent 6 (.cut 0) (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [280, 533, 1877, 75020] []) (.palette 5 6 [113, 160, 308, 2027] [789195553])) (.composite (.prime (.exponent 7 (.palette 5 6 [273, 507, 1666, 52372] []) (.palette 5 6 [108, 147, 260, 1277] [1251093097])) (.prime (.exponent 7 (.palette 5 6 [270, 484, 1465, 36394] [16219045099]) (.palette 5 6 [105, 138, 223, 846] [1079510593])) (.composite (.prime (.exponent 7 (.palette 5 6 [264, 451, 1250, 25655] [16591113431]) (.palette 5 6 [101, 125, 182, 545] [528243673])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [256, 418, 1098, 17996] [55272959669]) (.palette 5 6 [95, 111, 150, 339] [110470273])) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 5 6 [399, 976, 13434] [41890391543]) (.composite (.composite (.prime (.palette 5 6 [387, 905, 11225] [56578578569]) (.composite (.prime (.palette 5 6 [380, 867, 9520] [62671435213]) (.prime (.palette 5 6 [376, 822, 8144] [31619502851]) (.composite (.composite (.prime (.palette 5 6 [366, 771, 6680] [63622982837]) (.composite (.prime (.palette 5 6 [360, 726, 5440] [14909633881]) (.composite (.composite (.prime (.palette 5 6 [352, 671, 4470] [17606215507]) (.composite (.composite (.composite (.prime (.palette 5 6 [342, 630, 3863] [52665763259]) (.composite (.prime (.palette 5 6 [337, 612, 3502] [21222741823]) .ratio))))))))))))))))))))) (.palette 5 6 [90, 102, 127, 227] [383721697])) (.prime (.exponent 7 (.palette 5 6 [247, 383, 890, 10857] []) (.palette 5 6 [88, 97, 113, 177] [1293058417])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [242, 364, 813, 8383] []) (.palette 5 6 [84, 89, 99, 125] [118054513])) (.composite (.prime (.exponent 7 (.palette 5 6 [238, 354, 749, 6767] [73625429567]) (.palette 5 6 [82, 85, 88, 95] [1230319177])) (.prime (.exponent 7 (.palette 5 6 [236, 341, 693, 5398] [50810597809]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [232, 327, 627, 4063] [47403347383]) .size) .ratio)))))))))))))))))))))))) (.exponent 6 (.palette 5 6 [94, 118, 169, 337, 2420] [19890803047]) (.exponent 6 (.palette 5 6 [47, 50, 54, 60, 78] [1092787895737]) .size)))) (.cut 1)) (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [285, 545, 1941, 80193] []) (.palette 5 6 [115, 163, 319, 2167] [599192267])) (.composite (.prime (.exponent 7 (.palette 5 6 [278, 518, 1722, 55984] []) (.palette 5 6 [109, 150, 269, 1365] [479575523])) (.prime (.exponent 7 (.palette 5 6 [274, 495, 1515, 38904] [39865025081]) (.palette 5 6 [107, 141, 231, 904] [240120107])) (.composite (.prime (.exponent 7 (.palette 5 6 [268, 462, 1293, 27424] [10785421789]) (.palette 5 6 [102, 128, 188, 583] [721352627])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [260, 428, 1135, 19238] [58854074791]) (.palette 5 6 [96, 114, 155, 362] [722728427])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [254, 408, 1009, 14360] [60052521097]) (.palette 5 6 [91, 105, 131, 243] [930765323])) (.prime (.exponent 7 (.palette 5 6 [251, 391, 920, 11606] []) (.exponent 7 (.palette 5 6 [90, 99, 117, 190] [3688690865723]) .size)) (.composite (.composite (.prime (.palette 5 6 [246, 372, 841, 8962] []) (.composite (.prime (.exponent 7 (.palette 5 6 [242, 361, 774, 7234] [14954231893]) (.palette 5 6 [83, 87, 91, 101] [807570563])) (.prime (.exponent 7 (.palette 5 6 [240, 349, 716, 5771] [37029304571]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [236, 334, 649, 4343] [97198471037]) .size) .ratio)))))))))))))))))))))))) (.exponent 6 (.palette 5 6 [95, 120, 173, 348, 2586] [11026992653]) (.exponent 6 (.palette 5 6 [48, 51, 55, 62, 83] [1082288056403]) .size))) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [183, 266, 488, 1576, 46905] []) (.exponent 6 (.palette 5 6 [88, 107, 146, 259, 1267] []) .size)) (.composite (.prime (.exponent 6 (.palette 5 6 [179, 256, 451, 1317, 29415] []) (.exponent 6 (.palette 5 6 [85, 101, 130, 205, 717] [33409525373]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [247, 414, 1098, 19771] [54549471433]) (.palette 5 6 [94, 114, 160, 420] [822462599])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [240, 384, 963, 13869] [83760098347]) (.palette 5 6 [89, 102, 132, 261] [580773599])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [234, 366, 857, 10353] [9691713349]) (.palette 5 6 [84, 94, 111, 175] [1451329151])) (.prime (.exponent 7 (.palette 5 6 [232, 351, 781, 8367] [10589865971]) (.palette 5 6 [83, 89, 100, 137] [839461871])) (.composite (.composite (.prime (.palette 5 6 [226, 334, 714, 6461] []) (.composite (.prime (.exponent 7 (.palette 5 6 [223, 324, 657, 5215] [122070664801]) .size) .ratio)))))))))))))) (.exponent 6 (.palette 5 6 [83, 96, 118, 167, 459] [51472564277]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [235, 372, 922, 12688] [32916138263]) (.exponent 7 (.palette 5 6 [87, 99, 126, 239] []) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [228, 355, 820, 9471] [105192518681]) (.palette 5 6 [82, 91, 106, 160] [1652313019])) (.prime (.exponent 7 (.palette 5 6 [227, 341, 747, 7655] [57339046399]) (.palette 5 6 [81, 86, 95, 125] [1666374379])) (.composite (.composite (.prime (.palette 5 6 [221, 324, 683, 5911] []) .ratio)))))))))) (.exponent 6 (.palette 5 6 [80, 89, 103, 134, 269] [71969631917]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [222, 341, 772, 8399] [67657678619]) (.palette 5 6 [80, 87, 100, 142] [1624286881])) (.prime (.exponent 7 (.palette 5 6 [220, 327, 703, 6788] [127190440621]) (.palette 5 6 [78, 83, 90, 111] [1232370481])) (.composite (.composite (.prime (.palette 5 6 [215, 311, 643, 5241] []) .ratio))))))) (.exponent 6 (.palette 5 6 [77, 82, 91, 106, 158] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [214, 316, 667, 6098] [116027231587]) (.palette 5 6 [76, 80, 85, 99] [1033575967])) .ratio) (.exponent 6 (.palette 5 6 [73, 77, 81, 86, 103] [60400369493]) .size)) .ratio))))))))))))))) (.exponent 5 (.prime (.exponent 6 (.palette 5 6 [96, 123, 177, 360, 2765] [17313247087]) (.palette 5 6 [48, 52, 56, 64, 89] [633587377])) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [93, 114, 159, 292, 1617] []) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [91, 110, 146, 244, 1014] []) .size) (.prime (.exponent 6 (.palette 5 6 [90, 106, 134, 203, 681] [39550964179]) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [89, 101, 121, 171, 437] [53025497951]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [86, 95, 111, 143, 289] [34899641549]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [85, 92, 102, 123, 210] [42950876483]) .size) .ratio))))))))))))))) (.exponent 5 (.prime (.palette 5 6 [49, 53, 57, 66, 95] [8881143803]) .size) .size)))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3545 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,1,true⟩],25,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩],31,6⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩],33,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3544,(List.forall_mem_cons.mpr ⟨node3543,(by simp)⟩)⟩) (.composite (.composite (.prime (.cut 0) (.prime (.exponent 5 (.cut 1) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [178, 257, 467, 1474, 41048] []) (.exponent 6 (.palette 5 6 [86, 104, 140, 242, 1109] []) .size)) (.composite (.prime (.exponent 6 (.palette 5 6 [174, 248, 431, 1232, 25742] []) (.exponent 6 (.palette 5 6 [83, 98, 125, 192, 627] [31934743013]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [239, 396, 1027, 17302] [27227870353]) (.palette 5 6 [91, 109, 149, 368] [1650235199])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [232, 367, 901, 12137] [34174119427]) (.palette 5 6 [86, 97, 123, 229] [1138629719])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [226, 350, 802, 9060] [31517765869]) (.palette 5 6 [81, 90, 104, 153] [124709111])) (.prime (.exponent 7 (.palette 5 6 [224, 336, 731, 7322] []) (.palette 5 6 [80, 85, 93, 120] [1482871271])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [219, 319, 668, 5654] []) (.palette 5 6 [76, 78, 81, 84] [1824785639])) .ratio)))))))))))) (.exponent 6 (.palette 5 6 [81, 93, 113, 156, 402] [6184972637]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [227, 356, 862, 11104] [112016856143]) (.palette 5 6 [84, 94, 118, 209] [290134771])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [221, 340, 767, 8289] [112016587361]) (.palette 5 6 [79, 87, 99, 140] [1749680659])) (.prime (.exponent 7 (.palette 5 6 [219, 326, 699, 6699] []) (.palette 5 6 [78, 82, 89, 109] [44307139])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [214, 310, 639, 5173] []) .size) .ratio)))))))))) (.exponent 6 (.palette 5 6 [78, 86, 98, 125, 236] [69953449877]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [214, 327, 722, 7350] [3296641139]) (.palette 5 6 [77, 83, 94, 124] [2401137961])) (.prime (.palette 5 6 [213, 313, 658, 5941] [2256903061]) .ratio)))) (.exponent 6 (.palette 5 6 [75, 79, 87, 99, 138] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [207, 302, 624, 5336] []) (.palette 5 6 [74, 76, 79, 87] [1822162327])) .ratio) (.exponent 6 (.palette 5 6 [71, 74, 77, 81, 90] [117971551613]) .size)) .ratio)))))))))))))) (.exponent 5 (.composite (.composite (.prime (.palette 5 6 [89, 109, 148, 264, 1324] []) (.composite (.prime (.exponent 6 (.palette 5 6 [87, 105, 137, 221, 830] []) .size) (.prime (.exponent 6 (.palette 5 6 [87, 101, 126, 184, 558] [54123145601]) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [85, 96, 113, 154, 358] [36357821509]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [83, 91, 104, 129, 237] [47979458911]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [81, 87, 96, 112, 172] [82626597457]) .size) .ratio)))))))))))))) .size))) (.composite (.composite (.prime (.exponent 5 (.palette 5 6 [236, 335, 559, 1278, 6280, 668606] []) (.exponent 5 (.palette 5 6 [129, 162, 227, 383, 1032, 18070] []) (.exponent 5 (.palette 5 6 [70, 79, 92, 115, 169, 488] []) .size))) (.composite (.prime (.exponent 5 (.palette 5 6 [232, 325, 527, 1134, 4973, 405548] []) (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.palette 5 6 [208, 328, 776, 9891] [1982665153]) (.composite (.composite (.prime (.palette 5 6 [202, 304, 681, 6938] [2219607187]) (.composite (.composite (.prime (.palette 5 6 [196, 290, 606, 5179] [3414935389]) .ratio)))))))) (.exponent 6 (.palette 5 6 [72, 81, 93, 118, 230] [54786230477]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [197, 296, 652, 6348] [2483429663]) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [192, 282, 580, 4738] [42214084241]) (.palette 5 6 [69, 72, 75, 80] [780086179])) .ratio)))))) (.exponent 6 (.palette 5 6 [70, 75, 82, 95, 135] [27413173637]) .size)) .ratio))) (.exponent 5 (.palette 5 6 [67, 73, 82, 95, 121, 241] []) .size))) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1004, 4077, 248171] [57840668599]) (.palette 5 6 [258, 530, 4206] [4988654261])) (.prime (.palette 5 6 [993, 3826, 206226] [3907852721]) .ratio)))) (.exponent 7 (.palette 5 6 [183, 267, 560, 4682] []) (.palette 5 6 [67, 71, 76, 88] [6319829]))) .ratio))) (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [188, 278, 594, 5280] [78462509923]) (.palette 5 6 [70, 74, 81, 99] [2084816951])) (.composite (.composite (.prime (.palette 5 6 [183, 265, 529, 3941] [1531337101]) .ratio)))))) (.exponent 6 (.palette 5 6 [67, 72, 77, 86, 112] []) .size))) .ratio)) (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [193, 286, 621, 5771] [139310225927]) (.palette 5 6 [71, 76, 85, 108] [2944495819])) (.composite (.composite (.prime (.palette 5 6 [188, 273, 553, 4308] [1306848809]) .ratio)))))) (.exponent 6 (.palette 5 6 [69, 73, 79, 90, 122] [153378907133]) .size)) .ratio)) (.exponent 5 (.composite (.prime (.palette 5 6 [70, 75, 81, 94, 134] [1963695577]) .ratio)) .size))) .ratio)))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3546 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩],31,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [338, 573, 1359, 7313, 1009231] []) (.exponent 6 (.palette 5 6 [164, 232, 408, 1202, 27276] []) (.exponent 6 (.palette 5 6 [79, 94, 122, 197, 737] []) .size))) (.composite (.prime (.exponent 6 (.palette 5 6 [331, 552, 1255, 6110, 632907] []) (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [218, 364, 954, 15436] [126103081427]) (.palette 5 6 [85, 103, 145, 358] [1529354489])) (.composite (.prime (.exponent 7 (.palette 5 6 [213, 339, 814, 10881] [25906996063]) (.palette 5 6 [81, 94, 118, 231] [2375627729])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [207, 314, 715, 7633] [26928940237]) (.palette 5 6 [76, 83, 98, 144] [2006127929])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [201, 300, 636, 5698] [16762182979]) (.palette 5 6 [72, 77, 82, 96] [2168073881])) .ratio))))))))) (.exponent 6 (.palette 5 6 [75, 86, 105, 149, 376] []) .size))) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1152, 5094, 425397] [35631428057]) (.palette 5 6 [306, 699, 8026] [1553688469])) (.composite (.composite (.prime (.palette 5 6 [1112, 4748, 336508] [1524988919]) (.prime (.exponent 8 (.palette 5 6 [1099, 4455, 279633] []) (.palette 5 6 [279, 570, 4584] [3008933701])) (.composite (.composite (.prime (.palette 5 6 [1065, 4130, 233666] [2911656463]) .ratio)))))))))) (.exponent 7 (.palette 5 6 [203, 319, 743, 9051] [118292270243]) (.palette 5 6 [77, 88, 108, 192] [75205069]))) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1068, 4471, 298412] [66685928981]) (.palette 5 6 [274, 582, 5057] [3431333359])) (.prime (.palette 5 6 [1056, 4195, 247976] [3977035939]) .ratio)))) (.exponent 7 (.palette 5 6 [191, 284, 614, 5630] []) (.palette 5 6 [71, 75, 84, 106] [8266831]))) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 5 6 [1019, 3976, 222758] [4653019213]) .ratio) (.exponent 7 (.palette 5 6 [181, 261, 517, 3775] [203109077627]) .size)) .ratio)))))))) (.exponent 6 (.composite (.prime (.palette 5 6 [208, 328, 776, 9892] [2241983047]) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [202, 304, 681, 6939] [164662850053]) (.palette 5 6 [74, 81, 93, 130] [736838801])) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 5 6 [291, 606, 5180] [205935353191]) .ratio) (.palette 5 6 [71, 74, 78, 87] [1259151089])) .ratio)))))))) (.exponent 6 (.palette 5 6 [72, 81, 93, 118, 230] [66018263963]) .size))) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 6 [1037, 4276, 273016] [3781288489]) (.prime (.palette 5 6 [1025, 4013, 226872] [2952423791]) .ratio)))) (.exponent 7 (.palette 5 6 [187, 276, 587, 5151] []) (.palette 5 6 [69, 73, 80, 97] [51956939]))) .ratio))) (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [193, 287, 623, 5808] [1860468733]) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [188, 274, 554, 4336] [25856270611]) (.palette 5 6 [67, 70, 72, 73] [2200997129])) .ratio)))))) (.exponent 6 (.palette 5 6 [69, 73, 79, 90, 123] []) .size))) .ratio)))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [170, 243, 432, 1313, 32555] []) (.exponent 6 (.palette 5 6 [82, 98, 129, 215, 879] []) .size)) (.composite (.prime (.exponent 6 (.palette 5 6 [166, 234, 399, 1097, 20416] []) (.exponent 6 (.palette 5 6 [79, 92, 115, 171, 497] [93293131631]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [226, 366, 914, 13722] [34924133491]) (.palette 5 6 [86, 101, 133, 291] [1117888253])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [219, 340, 803, 9626] [129262619209]) (.palette 5 6 [81, 90, 110, 181] [729488453])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [213, 324, 714, 7185] [101017312903]) (.palette 5 6 [77, 83, 92, 121] [1157639717])) .ratio)))))))) (.exponent 6 (.palette 5 6 [77, 88, 104, 139, 319] [9385607639]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [214, 330, 768, 8806] [135873291821]) (.palette 5 6 [79, 87, 105, 166] [1631231257])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [208, 315, 683, 6574] [137690753507]) (.palette 5 6 [75, 80, 88, 111] [100158073])) .ratio)))))) (.exponent 6 (.palette 5 6 [75, 81, 91, 112, 187] [34113175679]) .size)) .ratio)))))))) (.exponent 5 (.composite (.composite (.prime (.palette 5 6 [85, 102, 137, 235, 1050] []) (.composite (.prime (.exponent 6 (.palette 5 6 [83, 99, 127, 197, 658] []) .size) (.prime (.exponent 6 (.palette 5 6 [83, 95, 116, 164, 442] [43463315267]) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [81, 90, 105, 137, 284] [10639239823]) .size) .ratio)))))))) .size))) (.composite (.composite (.prime (.exponent 5 (.palette 5 6 [227, 319, 528, 1183, 5593, 530274] []) (.exponent 5 (.palette 5 6 [124, 155, 214, 355, 919, 14331] []) (.exponent 5 (.palette 5 6 [68, 75, 86, 106, 151, 387] []) .size))) (.composite (.prime (.exponent 5 (.palette 5 6 [223, 310, 497, 1049, 4429, 321641] []) (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.palette 5 6 [196, 304, 691, 7844] [2807200771]) .ratio)) (.exponent 6 (.palette 5 6 [69, 76, 86, 105, 182] [40859832359]) .size)) .ratio) (.exponent 5 (.palette 5 6 [64, 70, 77, 88, 108, 191] []) .size))) .ratio)))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3547 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨29,1,false⟩],31,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [317, 627, 2398, 122401] []) (.exponent 7 (.palette 5 6 [128, 188, 394, 3308] []) (.palette 5 6 [52, 56, 64, 89] [505598401]))) (.composite (.prime (.exponent 7 (.palette 5 6 [309, 597, 2128, 85449] []) (.palette 5 6 [122, 173, 332, 2084] [569044813])) (.prime (.exponent 7 (.palette 5 6 [305, 570, 1871, 59380] [34259213911]) (.palette 5 6 [119, 162, 285, 1380] [326375557])) (.composite (.prime (.exponent 7 (.palette 5 6 [298, 532, 1597, 41858] [22306804979]) (.palette 5 6 [114, 147, 233, 890] [349102717])) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 6 [493, 1402, 29363] [1544773579]) (.prime (.palette 5 6 [487, 1316, 24400] [26112339581]) (.composite (.composite (.prime (.palette 5 6 [472, 1220, 20389] [21736321283]) (.composite (.prime (.palette 5 6 [463, 1168, 17292] [23075480431]) (.prime (.palette 5 6 [459, 1108, 14792] [25560151937]) (.composite (.composite (.prime (.palette 5 6 [447, 1039, 12132] [20738722919]) (.composite (.prime (.palette 5 6 [440, 979, 9881] [13708298227]) (.composite (.composite (.prime (.palette 5 6 [430, 905, 8120] [27612070129]) (.composite (.composite (.composite (.prime (.palette 5 6 [417, 850, 7016] [19235990633]) (.composite (.prime (.palette 5 6 [412, 824, 6360] [10364118421]) (.palette 5 6 [290, 409, 801, 5894] [128848841]))))))))))))))))))))))))) (.palette 5 6 [107, 131, 192, 554] [781541317])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [282, 470, 1247, 21919] [11085272327]) (.palette 5 6 [101, 120, 162, 371] [459267493])) (.prime (.exponent 7 (.palette 5 6 [280, 451, 1137, 17715] []) (.palette 5 6 [100, 114, 145, 290] [335205493])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [273, 428, 1039, 13678] []) (.palette 5 6 [95, 105, 126, 204] [516271477])) (.composite (.prime (.exponent 7 (.palette 5 6 [269, 416, 957, 11042] [39834162683]) (.exponent 7 (.palette 5 6 [92, 100, 113, 155] [247807716013]) .size)) (.prime (.exponent 7 (.palette 5 6 [267, 402, 885, 8808] [8035810741]) (.palette 5 6 [91, 96, 103, 120] [814262797])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [262, 385, 801, 6629] [23853027667]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [259, 370, 723, 5185] []) .size) .ratio)))))))))))))))))))))))))) (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [134, 199, 430, 3948] [11344600519]) (.composite (.prime (.palette 5 6 [131, 190, 382, 2756] [18529393163]) (.prime (.palette 5 6 [129, 181, 336, 1915] [25573488841]) (.composite (.prime (.palette 5 6 [126, 169, 286, 1350] [21171457709]) (.composite (.composite (.prime (.palette 5 6 [122, 157, 251, 947] [10386832151]) (.composite (.composite (.prime (.palette 5 6 [119, 149, 224, 707] [13762811417]) (.palette 5 6 [103, 118, 143, 204, 571] [1344187843]))))))))))))))) (.exponent 6 (.palette 5 6 [52, 56, 63, 77, 127] [234543848413]) .size))) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [199, 295, 562, 1947, 71593] []) (.exponent 6 (.palette 5 6 [96, 119, 168, 320, 1934] []) .size)) (.composite (.prime (.exponent 6 (.palette 5 6 [195, 285, 519, 1627, 44897] []) (.exponent 6 (.palette 5 6 [92, 112, 150, 254, 1095] [28200611923]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [275, 477, 1356, 30176] [52181039303]) (.palette 5 6 [105, 132, 197, 642] [543197929])) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 6 [442, 1190, 21168] [19104574783]) (.prime (.palette 5 6 [437, 1117, 17591] [49250963177]) (.composite (.composite (.prime (.palette 5 6 [423, 1035, 14699] [5616632471]) (.composite (.prime (.palette 5 6 [415, 992, 12466] [893773267]) (.prime (.palette 5 6 [411, 940, 10664] [54012029789]) (.composite (.composite (.prime (.palette 5 6 [401, 882, 8747] [3971431403]) (.composite (.prime (.palette 5 6 [394, 831, 7123] [45996814279]) .ratio))))))))))))))) (.palette 5 6 [99, 117, 163, 399] [257219089])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [260, 422, 1059, 15802] [53115944459]) (.palette 5 6 [93, 108, 137, 267] [507481201])) (.prime (.exponent 7 (.palette 5 6 [258, 404, 965, 12771] [61100152381]) (.palette 5 6 [92, 102, 123, 209] [1096619521])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [252, 384, 882, 9861] []) (.palette 5 6 [88, 94, 107, 147] [465285889])) (.composite (.prime (.exponent 7 (.palette 5 6 [248, 373, 812, 7960] [68227081391]) (.palette 5 6 [85, 90, 96, 112] [1026225241])) .ratio)))))))))))))) (.exponent 6 (.palette 5 6 [91, 107, 136, 206, 701] [34608931867]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [261, 429, 1139, 19367] [25258736473]) (.palette 5 6 [96, 114, 156, 365] [452729621])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [254, 409, 1013, 14457] [6235761271]) (.palette 5 6 [91, 105, 131, 245] [105690869])) (.prime (.exponent 7 (.palette 5 6 [252, 392, 923, 11684] [8932446449]) (.palette 5 6 [90, 99, 118, 191] [1099664069])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [246, 373, 844, 9022] []) (.palette 5 6 [86, 91, 103, 134] [1066685381])) (.composite (.prime (.exponent 7 (.palette 5 6 [242, 362, 777, 7283] [65002444459]) (.palette 5 6 [83, 87, 92, 102] [149965949])) .ratio)))))))))))) (.exponent 6 (.palette 5 6 [87, 99, 118, 166, 412] [28677124387]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [246, 393, 954, 12820] [13758183829]) (.palette 5 6 [89, 101, 124, 217] [1149102191])) (.prime (.exponent 7 (.palette 5 6 [244, 377, 869, 10361] [41562091811]) (.palette 5 6 [87, 95, 111, 169] [867847391])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [239, 358, 795, 8000] []) (.palette 5 6 [83, 88, 97, 119] [81354719])) .ratio))))))) (.exponent 6 (.palette 5 6 [83, 91, 104, 131, 241] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [238, 364, 824, 9308] [85155719117]) (.palette 5 6 [85, 92, 105, 152] [618905297])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [232, 346, 753, 7187] []) (.palette 5 6 [81, 85, 92, 107] [1230023633])) .ratio)))) (.exponent 6 (.palette 5 6 [80, 86, 93, 107, 157] [81785849083]) .size)) (.prime (.exponent 6 .ratio (.exponent 6 (.palette 5 6 [79, 82, 86, 94, 113] [11629102123]) .size)) .ratio)))))))))))))))) (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [136, 204, 445, 4220] [4800183341]) (.composite (.prime (.palette 5 6 [133, 194, 395, 2946] [24024591001]) (.prime (.palette 5 6 [131, 185, 347, 2047] [18355222019]) (.composite (.prime (.palette 5 6 [128, 173, 296, 1443] [1176026191]) (.composite (.composite (.prime (.palette 5 6 [125, 160, 260, 1012] [3351071389]) (.composite (.composite (.prime (.palette 5 6 [121, 153, 231, 755] [20012574835]) (.prime (.palette 5 6 [120, 146, 211, 610] [12938926997]) (.composite (.composite (.prime (.palette 5 6 [117, 139, 193, 471] []) (.composite (.prime (.palette 5 6 [116, 135, 177, 380] [4569113335]) (.prime (.palette 5 6 [115, 130, 164, 303] [10141659257]) (.composite (.composite (.prime (.palette 5 6 [113, 125, 148, 228] [13707279407]) (.palette 5 6 [105, 111, 120, 134, 178] [6339809921]))))))))))))))))))))))))) (.exponent 6 (.palette 5 6 [52, 57, 65, 79, 136] [199119853151]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [101, 127, 183, 361, 2468] []) (.palette 5 6 [49, 51, 54, 59, 66] [529482935])) (.composite (.prime (.exponent 6 (.palette 5 6 [99, 122, 169, 302, 1548] []) .size) (.prime (.exponent 6 (.palette 5 6 [98, 118, 155, 251, 1040] [9335879261]) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [96, 112, 139, 211, 667] [36456811921]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [94, 106, 128, 177, 442] [10603879171]) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 5 6 [102, 118, 153, 320] [30124732273]) (.composite (.composite (.prime (.palette 5 6 [100, 112, 139, 247] []) .ratio)))) .size) (.prime (.exponent 6 (.palette 5 6 [91, 99, 111, 137, 239] [44810264843]) .size) .ratio)))))))))))))))) (.exponent 5 (.palette 5 6 [48, 53, 58, 66, 82, 145] [4089201643]) .size))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3548 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,false⟩],25,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨29,1,false⟩],31,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3547,(by simp)⟩) (.exponent 4 (.composite (.composite (.prime (.cut 0) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [196, 291, 550, 1884, 66974] []) (.exponent 6 (.palette 5 6 [95, 118, 165, 309, 1810] []) .size)) (.composite (.prime (.exponent 6 (.palette 5 6 [192, 280, 508, 1574, 42000] []) (.exponent 6 (.palette 5 6 [91, 110, 147, 245, 1024] [27064277945]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [270, 466, 1312, 28230] [39126062101]) (.exponent 7 (.palette 5 6 [103, 129, 191, 600] [2080165182203]) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [262, 432, 1151, 19803] [39314117071]) (.exponent 7 (.palette 5 6 [97, 115, 158, 373] []) .size)) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 5 6 [412, 1024, 14782] [18243898741]) (.composite (.composite (.prime (.palette 5 6 [400, 949, 12352] [36533315083]) (.composite (.prime (.palette 5 6 [392, 909, 10476] [50142403991]) (.prime (.palette 5 6 [388, 862, 8961] [33530576857]) .ratio))))))) (.palette 5 6 [92, 106, 133, 250] [993053075])) (.prime (.exponent 7 (.palette 5 6 [253, 395, 933, 11947] []) (.palette 5 6 [90, 100, 119, 195] [868880963])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [247, 376, 853, 9225] []) (.palette 5 6 [86, 92, 104, 137] [828985667])) (.composite (.prime (.exponent 7 (.palette 5 6 [244, 365, 786, 7446] [81049260493]) (.palette 5 6 [84, 88, 93, 104] [950049611])) .ratio)))))))))))))) (.exponent 6 (.palette 5 6 [89, 105, 133, 200, 656] [25729214225]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [257, 419, 1101, 18117] [30675292235]) (.palette 5 6 [95, 111, 151, 341] [1138466431])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [250, 400, 979, 13524] [39759369509]) (.palette 5 6 [90, 102, 127, 229] [925272607])) (.prime (.exponent 7 (.palette 5 6 [248, 384, 893, 10930] []) (.palette 5 6 [88, 97, 114, 179] [794933647])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [242, 365, 816, 8440] []) (.palette 5 6 [84, 89, 99, 125] [598258831])) .ratio)))))))))) (.exponent 6 (.palette 5 6 [86, 98, 116, 160, 385] [53158422569]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [242, 384, 922, 11993] [44798433791]) (.palette 5 6 [87, 98, 120, 203] [836424973])) (.prime (.exponent 7 (.palette 5 6 [240, 368, 841, 9693] []) (.palette 5 6 [86, 93, 107, 158] [701761117])) (.composite (.composite (.prime (.exponent 7 .ratio (.palette 5 6 [82, 86, 93, 111] [1122019165])) .ratio))))))) (.exponent 6 (.palette 5 6 [82, 90, 102, 126, 226] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [234, 356, 797, 8707] []) (.palette 5 6 [83, 90, 102, 142] [1421686963])) .ratio) (.exponent 6 (.palette 5 6 [79, 84, 91, 103, 147] [59864497073]) .size)) .ratio)))))))))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [98, 123, 175, 338, 2160] []) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [96, 118, 161, 282, 1354] []) .size) (.prime (.exponent 6 (.palette 5 6 [96, 114, 148, 235, 910] [21624130757]) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [108, 133, 197, 584] [35563784789]) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [106, 127, 175, 436] [1087890485819]) .size) (.prime (.palette 5 6 [105, 122, 160, 352] [15123716749]) (.palette 5 6 [94, 102, 116, 146, 272] [2053452697])))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [92, 102, 122, 165, 386] [34484287387]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [90, 99, 113, 143, 280] [33016253653]) .size) .ratio)))))))))))))) (.exponent 5 (.palette 5 6 [47, 49, 52, 55, 60, 69] [19015165961]) .size))) (.composite (.composite (.prime (.exponent 5 (.palette 5 6 [144, 185, 268, 479, 1440, 35189] []) (.exponent 5 (.palette 5 6 [79, 90, 108, 143, 236, 951] []) .size)) (.composite (.prime (.exponent 5 (.palette 5 6 [142, 180, 252, 425, 1141, 21344] []) (.exponent 5 (.prime (.exponent 6 (.palette 5 6 [85, 99, 123, 178, 520] [57921686453]) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [84, 94, 110, 149, 334] [52348568137]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [82, 89, 101, 125, 221] [81181064875]) .size) .ratio)))))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [236, 376, 935, 13061] [13860096959]) (.palette 5 6 [87, 100, 128, 246] [1800651427])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [230, 359, 832, 9750] [5851739633]) (.palette 5 6 [83, 92, 108, 165] [1733184451])) .ratio)))))) (.exponent 6 (.palette 5 6 [81, 90, 104, 136, 277] [62835708005]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 .ratio (.palette 5 6 [80, 88, 102, 146] [1436406073])) .ratio))) (.exponent 6 (.palette 5 6 [77, 82, 91, 107, 163] []) .size)) .ratio))))) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [82, 92, 107, 142, 303] [565259041]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [80, 87, 98, 119, 201] [43392476851]) .size) .ratio))))) .size)) .ratio)))))))))) (.exponent 4 (.palette 5 6 [76, 89, 110, 144, 220, 500, 5321] []) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 5 6 [58, 66, 77, 104, 231] [2435603917]) (.composite (.composite (.prime (.palette 5 6 [56, 61, 69, 84, 135] [3926776471]) (.composite (.prime (.palette 5 6 [55, 59, 64, 70, 84] [13075560347]) .size)))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 6 [56, 60, 68, 81, 126] [12798274949]) (.palette 5 6 [52, 54, 58, 62, 68, 79] [12011426873])))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 5 6 [50, 53, 55, 59, 62, 66] []) .size) .size))))))) .size))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3549 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,1,true⟩,⟨19,3,false⟩],21,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [152, 235, 550, 6442] [9570740131]) (.composite (.prime (.palette 5 6 [148, 223, 488, 4497] [12152216567]) (.prime (.palette 5 6 [146, 213, 429, 3125] [7118051629]) (.composite (.prime (.palette 5 6 [143, 199, 366, 2203] [6512260001]) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [138, 184, 321, 1545] [496459624499]) .size) (.composite (.composite (.prime (.palette 5 6 [135, 176, 286, 1153] [4916313533]) (.prime (.palette 5 6 [134, 169, 260, 932] [15780964027]) (.composite (.composite (.prime (.palette 5 6 [131, 160, 238, 719] [3373247941]) (.composite (.prime (.palette 5 6 [129, 156, 219, 581] [927752057]) (.prime (.palette 5 6 [128, 150, 203, 463] [1999164439]) (.composite (.composite (.prime (.palette 5 6 [125, 144, 183, 348] [7523078593]) (.composite (.prime (.palette 5 6 [124, 138, 166, 272] [11983930709]) .ratio)))))))))))))))))))))))))) (.exponent 6 (.palette 5 6 [57, 64, 74, 98, 207] [366049589137]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [110, 141, 210, 446, 3768] []) (.palette 5 6 [53, 57, 63, 73, 101] [187693753])) (.composite (.prime (.exponent 6 (.palette 5 6 [108, 136, 194, 373, 2363] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 5 6 [131, 178, 311, 1588] [8698315517]) (.composite (.composite (.prime (.palette 5 6 [128, 165, 273, 1114] [3143646983]) (.composite (.composite (.prime (.palette 5 6 [124, 158, 243, 831] [13273585961]) (.prime (.exponent 7 (.palette 5 6 [123, 151, 221, 672] [44242344559]) .size) (.composite (.composite (.prime (.palette 5 6 [120, 144, 202, 519] [1500846097]) (.composite (.prime (.palette 5 6 [119, 140, 186, 418] [5137790069]) .ratio)))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [105, 125, 160, 261, 1019] [17722261631]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [102, 118, 147, 218, 674] [14073050669]) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 5 6 [114, 136, 189, 489] [21760861343]) (.composite (.composite (.prime (.palette 5 6 [111, 129, 172, 378] [13986239969]) .ratio)))) .size) (.prime (.exponent 6 .ratio .size) .ratio)))))))))))))))) (.exponent 5 (.prime (.palette 5 6 [58, 65, 76, 102, 222] [2900667803]) (.composite (.composite (.prime (.palette 5 6 [56, 61, 68, 82, 129] [13032617249]) (.composite (.prime (.palette 5 6 [55, 58, 63, 69, 81] [6445612093]) .size)))))) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [109, 139, 206, 432, 3524] []) (.palette 5 6 [53, 56, 61, 71, 95] [129308267])) (.composite (.prime (.exponent 6 (.palette 5 6 [106, 134, 190, 361, 2210] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 5 6 [129, 174, 301, 1485] [6527152183]) (.composite (.composite (.prime (.palette 5 6 [125, 162, 264, 1042] [9333405397]) (.composite (.composite (.prime (.palette 5 6 [122, 154, 235, 778] [18336275899]) (.palette 5 6 [105, 121, 148, 214, 628] [1447860761]))))))))) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [104, 123, 157, 252, 953] [22312835389]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [101, 116, 144, 211, 631] [13804369351]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [99, 112, 133, 182, 458] [30477041257]) .size) .ratio)))))))))))))) (.exponent 5 (.composite (.composite (.prime (.palette 5 6 [54, 59, 65, 77, 113] [3074041769]) (.palette 5 6 [51, 53, 56, 60, 64, 71] [14354385773])))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 5 6 [88, 103, 128, 179, 330, 1852] []) .size) (.composite (.prime (.exponent 5 (.palette 5 6 [86, 100, 120, 159, 261, 1123] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [97, 113, 141, 214, 687] [14447384233]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [95, 107, 129, 179, 455] [33916707787]) .size) .ratio))))) .size) .ratio)))))))))) (.exponent 4 (.palette 5 6 [49, 54, 61, 69, 82, 114, 280] []) .size)) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [104, 131, 190, 384, 2795] []) (.palette 5 6 [50, 53, 57, 63, 75] [521304449])) (.composite (.prime (.exponent 6 (.palette 5 6 [102, 126, 176, 321, 1753] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 5 6 [122, 161, 268, 1178] [8821209061]) (.composite (.composite (.prime (.palette 5 6 [118, 150, 235, 826] [20563058239]) (.composite (.composite (.prime (.palette 5 6 [115, 143, 209, 617] [11505478513]) (.prime (.palette 5 6 [114, 137, 190, 498] [5834095847]) .ratio))))))))) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [99, 116, 145, 225, 756] [21672207223]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [96, 109, 133, 188, 500] [32815305877]) .size) .ratio))))))))))) (.exponent 5 (.composite (.composite (.prime (.palette 5 6 [52, 55, 60, 69, 90] [16574715323]) .size))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 5 6 [85, 98, 121, 166, 294, 1468] []) .size) (.composite (.prime (.exponent 5 (.palette 5 6 [83, 95, 114, 147, 233, 890] []) .size) (.prime (.exponent 5 .ratio .size) .ratio))))))) (.exponent 4 (.prime (.exponent 5 (.palette 5 6 [50, 53, 56, 62, 71, 96] [18284972269]) .size) .size) .size)) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 5 6 [84, 97, 119, 162, 284, 1374] []) .size) (.composite (.prime (.exponent 5 (.palette 5 6 [82, 94, 112, 144, 225, 833] []) .size) .ratio))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 5 6 [72, 80, 91, 107, 135, 206, 698] []) .size) .ratio))))))))) (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 5 6 [63, 72, 88, 126, 339] [257477362453]) .size) (.composite (.composite (.prime (.palette 5 6 [61, 67, 79, 102, 198] [2174877679]) (.composite (.prime (.palette 5 6 [60, 65, 72, 85, 124] [6137033363]) (.palette 5 6 [56, 59, 63, 67, 71, 83] [4404743563]))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 6 [60, 66, 77, 99, 185] [5817401741]) (.composite (.prime (.palette 5 6 [59, 64, 71, 82, 116] [2776168057]) (.palette 5 6 [55, 58, 62, 65, 69, 78] [2259818849])))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 5 6 [54, 57, 61, 67, 75, 97] []) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 6 [57, 63, 71, 88, 147] [7236757607]) (.palette 5 6 [53, 56, 60, 66, 73, 92] [1529974499])))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 5 6 [52, 54, 58, 62, 67, 77] []) .size) .size)))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 5 6 [51, 53, 57, 60, 65, 72] []) .size) .size))) .size) .size)))))) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3550 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩],21,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,1,true⟩],25,7⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩],31,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3545,(List.forall_mem_cons.mpr ⟨node3546,(by simp)⟩)⟩) (.composite (.prime (.exponent 4 (.cut 0) (.exponent 4 (.palette 5 6 [115, 145, 198, 302, 589, 2179, 101113] []) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 5 6 [106, 138, 207, 454, 4396] [17445831223]) (.palette 5 6 [53, 58, 65, 81, 141] [704576233])) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [102, 128, 185, 369, 2571] []) (.palette 5 6 [49, 52, 55, 60, 69] [40218577])) (.composite (.prime (.exponent 6 (.palette 5 6 [100, 124, 171, 308, 1612] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 5 6 [119, 157, 257, 1083] [763540853]) (.composite (.composite (.prime (.palette 5 6 [116, 145, 225, 760] []) (.composite (.composite (.prime (.palette 5 6 [113, 139, 200, 567] [14268230849]) (.prime (.palette 5 6 [112, 133, 182, 458] [9572542231]) (.composite (.composite (.prime (.palette 5 6 [109, 126, 167, 354] [1497933673]) (.composite (.prime (.palette 5 6 [108, 123, 154, 285] [11402648621]) .ratio)))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [97, 113, 141, 215, 695] [26970880679]) .size) (.composite (.composite (.prime (.palette 5 6 [95, 107, 129, 180, 460] []) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [93, 103, 120, 156, 334] [15673574507]) .size) .ratio))))))))))))))) (.exponent 5 (.palette 5 6 [49, 54, 59, 67, 84, 151] [210079997]) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [101, 126, 181, 357, 2405] []) (.palette 5 6 [49, 51, 54, 58, 65] [461470643])) (.composite (.prime (.exponent 6 (.palette 5 6 [99, 122, 167, 298, 1508] []) .size) (.prime (.exponent 6 (.palette 5 6 [98, 117, 153, 248, 1013] [11802142769]) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [96, 111, 138, 208, 650] [15852622261]) .size) (.composite (.composite (.prime (.palette 5 6 [94, 105, 127, 174, 430] []) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [92, 102, 117, 151, 312] [7382925313]) .size) .ratio)))))))))))))) (.exponent 5 (.palette 5 6 [48, 50, 53, 57, 64, 77] [1969376357]) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 5 6 [83, 95, 116, 158, 273, 1263] []) .size) (.composite (.prime (.exponent 5 (.palette 5 6 [81, 92, 109, 140, 216, 766] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [90, 103, 124, 177, 469] [9247657537]) .size) .ratio)) .size) .ratio)))))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 5 6 [56, 63, 72, 94, 191] [2662482401]) (.composite (.composite (.prime (.palette 5 6 [54, 58, 65, 76, 111] [14527778963]) (.palette 5 6 [51, 53, 56, 60, 64, 70] [15130900031]))))) .size) (.prime (.exponent 5 (.palette 5 6 [50, 54, 57, 63, 74, 104] [8682500989]) .size) .size)))) .size)))) (.composite (.composite (.prime (.exponent 4 (.cut 1) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [172, 247, 442, 1358, 34801] []) (.exponent 6 (.palette 5 6 [83, 100, 132, 223, 940] []) .size)) (.composite (.prime (.exponent 6 (.palette 5 6 [169, 237, 408, 1134, 21824] []) (.exponent 6 (.palette 5 6 [80, 94, 118, 177, 532] [67915874149]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [229, 375, 945, 14668] [76019453969]) (.palette 5 6 [87, 103, 137, 312] [515269567])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [223, 347, 830, 10290] [57017579651]) (.palette 5 6 [82, 92, 114, 194] [1342364887])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [217, 331, 738, 7681] [59600055917]) (.palette 5 6 [78, 85, 96, 130] [1209715063])) .ratio)))))))) (.exponent 6 (.palette 5 6 [78, 89, 107, 144, 341] [79854041821]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [218, 337, 794, 9414] [89301625039]) (.palette 5 6 [80, 89, 109, 177] [2266525043])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [212, 322, 706, 7027] [50702011873]) (.palette 5 6 [76, 82, 91, 119] [728745107])) .ratio)))))) (.exponent 6 (.palette 5 6 [76, 83, 93, 115, 200] [68981551381]) .size)) .ratio)))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [86, 104, 140, 243, 1122] []) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [85, 100, 130, 203, 704] []) .size) (.prime (.exponent 6 (.palette 5 6 [84, 97, 119, 169, 473] [28915037953]) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [82, 92, 107, 142, 303] [50338756037]) .size) (.composite (.composite (.prime (.exponent 6 .ratio .size) .ratio))))))))))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 5 6 [129, 163, 227, 385, 1038, 18285] []) (.exponent 5 (.palette 5 6 [70, 79, 92, 115, 170, 494] []) .size)) (.composite (.prime (.exponent 5 (.palette 5 6 [127, 158, 214, 341, 822, 11091] []) (.exponent 5 (.prime (.exponent 6 (.palette 5 6 [75, 84, 99, 128, 270] [35292674353]) .size) .ratio) .size)) .ratio)))))) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [87, 106, 144, 252, 1200] []) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [86, 102, 133, 210, 752] []) .size) (.prime (.exponent 6 (.palette 5 6 [85, 99, 122, 175, 505] [32648467307]) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [83, 94, 109, 147, 324] [61569776983]) .size) .ratio)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 5 6 [73, 83, 98, 125, 192, 630] []) .size) (.composite (.prime (.exponent 5 (.palette 5 6 [72, 80, 92, 111, 152, 382] []) .size) .ratio)))))) .size))) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 5 6 [224, 315, 519, 1157, 5409, 496062] []) (.exponent 5 (.palette 5 6 [123, 153, 210, 347, 889, 13407] []) (.exponent 5 (.palette 5 6 [67, 74, 85, 104, 146, 362] []) .size))) (.composite (.prime (.exponent 5 (.palette 5 6 [220, 306, 489, 1026, 4284, 300890] []) (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.palette 6 6 [193, 297, 669, 7338] [1696391369]) .ratio)) (.exponent 6 (.palette 5 6 [68, 75, 85, 102, 170] [89130533941, 178855472711]) .size)) .ratio) (.exponent 5 (.palette 5 6 [64, 69, 76, 86, 104, 178] []) .size))) .ratio))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 5 6 [126, 158, 220, 368, 971, 16002] []) (.exponent 5 (.palette 5 6 [69, 77, 89, 110, 159, 432] []) .size)) (.composite (.prime (.exponent 5 (.palette 5 6 [124, 154, 207, 326, 769, 9706] []) (.exponent 5 (.prime (.exponent 6 (.palette 5 6 [73, 81, 94, 120, 236] [69947001913, 46716387443]) .size) .ratio) .size)) .ratio))))) (.exponent 4 (.composite (.composite (.prime (.palette 5 6 [71, 79, 93, 117, 174, 516] []) (.composite (.prime (.exponent 5 (.palette 5 6 [70, 77, 87, 104, 138, 313] []) .size) .ratio))))) .size))) (.composite (.composite (.prime (.exponent 4 (.palette 5 6 [169, 214, 295, 468, 968, 3921, 252097] []) (.exponent 4 (.palette 5 6 [101, 117, 143, 189, 290, 644, 6813] []) (.exponent 4 (.palette 5 6 [60, 64, 69, 76, 87, 105, 184] []) .size))) .ratio))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3551 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],31,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [546, 1275, 6647, 833712] []) (.exponent 7 (.palette 5 6 [216, 370, 1038, 20334] [106119434929, 8769686939]) (.palette 7 6 [85, 107, 162, 495] [79081289]))) (.prime (.exponent 7 (.composite (.prime (.exponent 8 (.palette 5 6 [1219, 5846, 579359] [168104486189, 74015037679]) (.palette 5 6 [337, 852, 12326] [3655376227, 3227173697])) (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [1171, 5218, 446391] [45245179031, 98291749501]) (.palette 5 6 [311, 716, 8422] [644350747, 3389661737])) (.composite (.composite (.prime (.palette 7 6 [1130, 4864, 353116] [2094977177]) (.prime (.exponent 8 (.palette 5 6 [1117, 4564, 293434] []) (.palette 5 6 [283, 584, 4810] [3275227243, 2743731353])) .ratio))))))))) (.exponent 7 (.palette 5 6 [210, 347, 891, 13473] [3091469641, 34006166051]) (.palette 5 6 [82, 99, 135, 313] [60166747, 73484777]))) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 6 [1136, 4991, 408401] [2338137139, 1513131569]) (.composite (.composite (.prime (.palette 7 6 [1097, 4652, 323063] [1895221693]) (.prime (.palette 7 6 [1084, 4365, 268461] [1502395067]) .ratio))))))) (.exponent 7 (.palette 5 6 [201, 315, 728, 8689] []) (.palette 5 6 [77, 87, 106, 184] [35932463, 59057413]))) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 6 [1053, 4381, 286490] [3973803847, 2863581197]) .ratio))) (.exponent 7 (.palette 5 6 [190, 280, 601, 5405] []) (.exponent 7 (.palette 5 6 [70, 74, 82, 101] [2969590956677, 7158030801847]) .size))) .ratio)))))))) (.exponent 6 (.palette 5 6 [158, 221, 382, 1092, 22532] []) (.exponent 6 (.palette 5 6 [76, 89, 114, 179, 608] [74631891241, 14912070851]) .size))) (.composite (.prime (.exponent 6 (.palette 5 6 [319, 526, 1178, 5554, 522836] []) (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [208, 341, 867, 12752] [8179088191, 89969970101]) (.palette 5 6 [81, 97, 132, 296] [2671792957, 2712720287])) (.composite (.prime (.palette 5 6 [203, 318, 740, 8989] [3671995259, 2281944649]) (.composite (.composite (.prime (.palette 5 6 [197, 295, 649, 6305] [3687731681, 2455045291]) .ratio)))))) (.exponent 6 (.palette 5 6 [72, 82, 99, 135, 311] []) .size))) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 6 [1081, 4629, 351414] [2421744541, 3282159551]) (.composite (.composite (.prime (.palette 5 6 [1043, 4315, 277984] [1462878067, 2077440497]) .ratio)))))) (.exponent 7 (.palette 5 6 [194, 299, 675, 7476] [167754121039, 88068077669]) (.palette 5 6 [74, 83, 98, 159] [34622177, 88881067]))) .ratio)) (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [198, 308, 706, 8172] [38958718211, 26592640801]) (.palette 5 6 [75, 85, 102, 173] [3323299693, 3060191663])) .ratio)) (.exponent 6 (.palette 5 6 [70, 77, 88, 107, 190] [147168044839, 178498285229]) .size))) .ratio)))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [231, 406, 1193, 26893] []) (.palette 5 6 [91, 117, 186, 655] [679553839, 2258744069])) (.prime (.exponent 7 (.palette 5 6 [228, 388, 1050, 18689] [114273249373, 109409147903]) (.palette 5 6 [89, 110, 160, 434] [1808344471, 1634570621])) (.composite (.prime (.exponent 7 (.palette 5 6 [223, 361, 896, 13174] [103438005137, 11086853947]) (.palette 5 6 [85, 100, 130, 280] [2311794751, 1956175541])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [217, 335, 786, 9241] [31789249283, 67998941473]) (.palette 5 6 [80, 89, 108, 174] [156899671, 1725896381])) .ratio)))))))) (.exponent 6 (.palette 5 6 [79, 93, 121, 196, 726] []) .size)) (.composite (.prime (.exponent 6 (.palette 5 6 [160, 223, 375, 997, 16865] []) (.exponent 6 (.palette 5 6 [76, 88, 108, 155, 411] [107918701003, 4504674233]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [215, 344, 831, 11335] [104481451103, 134578972693]) (.palette 5 6 [82, 95, 121, 241] [2608540369, 1514024699])) .ratio)) (.exponent 6 (.palette 5 6 [74, 84, 98, 126, 263] [11519364307, 126713007377]) .size)) .ratio)))))) (.exponent 5 (.composite (.composite (.prime (.palette 5 6 [82, 98, 129, 214, 867] []) (.composite (.prime (.exponent 6 (.palette 5 6 [80, 94, 119, 179, 544] []) .size) (.prime (.exponent 6 (.palette 5 6 [80, 91, 109, 149, 365] [31155497071, 61842177221]) .size) .ratio)))))) .size))) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [307, 503, 1110, 5083, 438052] []) (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [199, 322, 793, 10684] [196063765453, 165453752783]) (.palette 5 6 [77, 91, 121, 248] [770779111, 3953007341])) (.composite (.prime (.palette 6 6 [194, 300, 677, 7531] [4132286657]) .ratio))) (.exponent 6 (.palette 5 6 [69, 78, 93, 123, 260] []) .size))) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 6 [1019, 4237, 294428] [4230587143, 2158100813]) .ratio))) (.exponent 7 (.palette 5 6 [185, 282, 618, 6264] []) (.palette 5 6 [71, 78, 90, 133] [72572051, 104880721]))) .ratio)) (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [190, 291, 646, 6847] [223772579033, 74900890963]) (.palette 5 6 [72, 80, 94, 145] [3491651959, 3603624989])) .ratio)) (.exponent 6 (.palette 5 6 [67, 74, 83, 98, 159] []) .size))) .ratio))) (.exponent 5 (.palette 5 6 [120, 149, 204, 333, 835, 11839] []) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [72, 82, 100, 137, 319] []) .size) (.prime (.exponent 6 (.palette 5 6 [71, 80, 91, 114, 215] [15979479397, 17445236567]) .size) .ratio))) .size))) .ratio)))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3552 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,1,true⟩,⟨23,1,false⟩],25,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],31,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3551,(by simp)⟩) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.cut 0) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [235, 415, 1234, 28748] []) (.palette 5 6 [93, 120, 192, 701] [1582678181, 327714583])) (.prime (.exponent 7 (.palette 5 6 [232, 396, 1085, 19977] [106306912991, 95666331541]) (.palette 5 6 [90, 113, 165, 464] [2358753821, 1543798591])) (.composite (.prime (.exponent 7 (.palette 5 6 [227, 370, 926, 14082] [67353481627, 38096486825]) (.palette 5 6 [86, 102, 135, 299] [1588813397, 395201959])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [220, 343, 813, 9878] [79895148097, 88205841611]) (.palette 5 6 [81, 91, 111, 186] [1967880029, 2124685567])) .ratio)))))))) (.exponent 6 (.palette 5 6 [80, 95, 124, 202, 776] []) .size)) (.composite (.prime (.exponent 6 (.palette 5 6 [162, 226, 383, 1031, 18028] []) (.exponent 6 (.palette 5 6 [77, 89, 111, 161, 439] [71338293209, 10198926931]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [219, 351, 859, 12117] [27417855925, 30343435463]) (.palette 5 6 [83, 97, 125, 257] [1244658011, 2389030633])) .ratio)) (.exponent 6 (.palette 5 6 [75, 85, 100, 131, 281] [10470254129, 115172795419]) .size)) .ratio)))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [83, 99, 132, 221, 927] [69645509099, 8860725529]) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [81, 96, 122, 185, 581] []) .size) (.prime (.exponent 6 (.palette 5 6 [81, 92, 112, 154, 390] [24521700965, 6697491031]) .size) .ratio)))))) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [157, 217, 361, 944, 15105] []) (.exponent 6 (.palette 5 6 [74, 85, 104, 147, 368] [99393166331, 42187424713]) .size)) (.prime (.exponent 6 (.composite (.prime (.palette 5 6 [209, 331, 786, 10152] [2653517263, 2345947109]) .ratio)) (.exponent 6 (.palette 5 6 [73, 81, 94, 120, 236] [75714133379, 111075465889]) .size)) .ratio))) (.exponent 5 (.palette 5 6 [68, 76, 88, 108, 155, 408] []) .size)) (.composite (.prime (.exponent 5 .ratio (.exponent 5 (.prime (.exponent 6 .ratio .size) .ratio) .size)) .ratio)))))) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [84, 101, 135, 229, 991] [21172156729, 20583626099]) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [82, 97, 124, 191, 621] []) .size) (.prime (.exponent 6 (.palette 5 6 [82, 94, 114, 159, 417] [80412374071, 65093631581]) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [80, 93, 117, 175, 520] []) .size) (.prime (.exponent 6 (.palette 5 6 [79, 90, 108, 146, 350] [90765397813, 25331427143]) .size) .ratio))) .size) (.composite (.prime (.exponent 5 .ratio .size) .ratio)))))) .size))) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [303, 495, 1086, 4917, 409791] []) (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [195, 314, 767, 9994] [68650108583, 117951940909]) (.palette 5 6 [76, 89, 117, 232] [137107829, 1508186119])) (.composite (.prime (.palette 5 6 [191, 293, 655, 7045] [1490983555, 1919017889]) .ratio))) (.exponent 6 (.palette 5 6 [68, 77, 91, 119, 243] []) .size))) .ratio)) (.exponent 5 (.palette 5 6 [119, 147, 200, 325, 808, 11075] []) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [71, 81, 97, 132, 299] []) .size) .ratio)) .size))) .ratio))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [152, 209, 345, 883, 13219] []) (.exponent 6 (.palette 5 6 [72, 82, 100, 137, 322] [120382580819, 125839338385]) .size)) .ratio)) (.exponent 5 (.palette 5 6 [67, 74, 85, 103, 145, 357] []) .size)) .ratio))) (.exponent 4 (.composite (.composite (.prime (.palette 5 6 [69, 76, 88, 110, 158, 426] []) .ratio))) .size))) .ratio)))) (.exponent 3 (.composite (.composite (.prime (.palette 5 6 [108, 134, 173, 249, 448, 1386, 36248] []) (.prime (.palette 5 6 [107, 129, 162, 226, 381, 1025, 17817] []) .ratio)))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 5 6 [113, 157, 289, 1576] [16430985161, 2555006371]) (.prime (.palette 5 6 [112, 150, 254, 1095] [33278143507, 9687917777]) (.composite (.prime (.palette 5 6 [110, 140, 217, 772] [39923930783, 38245120213]) (.composite (.composite (.prime (.palette 5 6 [106, 130, 190, 541] []) .ratio)))))))) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [91, 109, 145, 241, 988] []) .size) (.prime (.exponent 6 (.palette 7 6 [90, 106, 133, 201, 664] [33226055359]) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [87, 105, 137, 221, 828] []) .size) (.prime (.exponent 6 (.palette 5 6 [87, 101, 126, 184, 556] [34895459917, 16341783887]) .size) .ratio))) .size) (.composite (.prime (.exponent 5 (.palette 5 6 [76, 85, 98, 121, 175, 502] []) .size) .ratio)))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [86, 103, 134, 213, 774] []) .size) (.prime (.exponent 6 (.palette 5 6 [85, 99, 123, 178, 520] [41469607463, 64156855213]) .size) .ratio))) .size) .ratio))) .size) .ratio)))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 5 6 [47, 49, 52, 55, 60, 68] [20254441139, 7099478449]) .size) .size) .size) .size))) .size)))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3553 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],31,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [326, 651, 2535, 136801] []) (.palette 4 6 [132, 195, 416, 3697] [754417679, 753762469])) (.composite (.prime (.exponent 7 (.palette 4 6 [318, 619, 2249, 95502] []) (.palette 4 6 [125, 179, 351, 2329] [727948871, 462605581])) (.prime (.exponent 7 (.palette 4 6 [314, 592, 1978, 66366] [13631249957, 17154706327]) (.exponent 7 (.palette 4 6 [122, 168, 301, 1543] [547808617199, 312947998789]) .size)) (.composite (.prime (.exponent 7 (.palette 4 6 [307, 552, 1689, 46782] [18250163833, 19675834163]) (.palette 4 6 [117, 153, 246, 995] [709358039, 258106429])) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 6 [511, 1482, 32817] [20085824513, 17233605643]) (.prime (.palette 4 6 [506, 1391, 27271] [16755660247, 21343891517]) (.composite (.composite (.prime (.palette 4 6 [490, 1289, 22788] [1269061801, 13959679811]) (.composite (.prime (.palette 4 6 [481, 1235, 19326] [8083552877, 7434896047]) (.prime (.palette 4 6 [476, 1171, 16532] [16233748579, 15602863169]) (.composite (.composite (.prime (.palette 4 6 [464, 1098, 13560] [21189477973, 29373793703]) (.composite (.prime (.palette 4 6 [456, 1035, 11043] [6423977849, 29921663539]) (.composite (.composite (.prime (.palette 4 6 [446, 957, 9075] [10110887603, 29735578033]) (.composite (.composite (.composite (.prime (.palette 4 6 [433, 898, 7842] [1716611611, 18882727721]) (.composite (.prime (.palette 4 6 [427, 872, 7109] [5682497567, 21765380437]) (.prime (.palette 4 6 [425, 847, 6587] [13483243789, 26089403279]) (.composite (.prime (.palette 4 6 [419, 823, 6004] [33159860081, 38821718491]) (.prime (.palette 4 6 [417, 801, 5058] [26944712263, 11197185293]) .ratio)))))))))))))))))))))))))))) (.palette 4 6 [110, 136, 203, 619] [479678639, 749565829])) (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [290, 488, 1318, 24497] [18834983989, 26108855879]) (.palette 4 6 [104, 125, 171, 415] [383176271, 442522981])) (.prime (.exponent 7 (.palette 4 6 [287, 468, 1202, 19799] []) (.palette 5 6 [103, 118, 153, 324] [210647231])) (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [281, 445, 1098, 15288] []) (.exponent 7 (.palette 4 6 [98, 109, 134, 228] []) .size)) (.composite (.prime (.exponent 7 (.palette 4 6 [277, 432, 1012, 12341] [21007374481, 13789957691]) (.exponent 7 (.palette 4 6 [95, 104, 120, 173] [1051822302311, 3854700122221]) .size)) (.prime (.exponent 7 (.palette 4 6 [275, 417, 936, 9845] [44037852287, 37762320757]) (.palette 4 6 [94, 99, 109, 134] [551581319, 31528909])) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 6 [399, 847, 7409] [35692438243, 30464884673]) (.composite (.composite (.prime (.palette 4 6 [390, 784, 6088] [29895270721, 27054697931]) (.composite (.composite (.composite (.prime (.palette 4 6 [379, 736, 5261] [53564357177, 45980024947]) .ratio))))))))) .size) (.composite (.prime (.exponent 7 (.palette 4 6 [266, 384, 765, 5795] []) .size) .ratio)))))))))))))))))))))))))) (.exponent 6 (.composite (.composite (.prime (.palette 4 6 [138, 207, 455, 4412] [11483734133, 9258291463]) (.composite (.prime (.palette 4 6 [134, 197, 404, 3080] [13218559681, 4928815691]) (.prime (.palette 4 6 [133, 188, 355, 2140] [14237177147, 16133607817]) (.composite (.prime (.palette 4 6 [130, 175, 303, 1509] [1070154343, 11771697773]) (.composite (.composite (.prime (.palette 4 6 [126, 162, 266, 1058] [20827590757, 18390487127]) (.composite (.composite (.prime (.palette 4 6 [123, 155, 236, 790] [2439787819, 3425109209]) (.prime (.palette 4 6 [122, 149, 215, 638] [7349356061, 10605246271]) (.composite (.composite (.prime (.palette 4 6 [119, 141, 197, 493] [2847352163, 7908316993]) (.composite (.prime (.palette 4 6 [117, 137, 181, 398] [1038166351, 11419829861]) (.palette 4 6 [106, 116, 132, 168, 317] [3472140521, 14780988931]))))))))))))))))))))) (.exponent 6 (.palette 4 6 [53, 58, 66, 81, 142] [102692057591, 403799795101]) .size))) (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [203, 304, 584, 2059, 80015] []) (.exponent 6 (.palette 4 6 [98, 123, 175, 338, 2162] []) .size)) (.composite (.prime (.exponent 6 (.palette 4 6 [199, 293, 539, 1720, 50179] []) (.exponent 6 (.palette 4 6 [94, 115, 156, 268, 1223] [23179432601, 11228529811]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [283, 495, 1434, 33727] [18526207861]) (.palette 4 6 [108, 137, 209, 717] [548683163, 848442793])) (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [274, 458, 1259, 23659] [32518611439, 21582460229]) (.palette 4 6 [101, 122, 172, 446] [633132563, 739971793])) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 6 [437, 1119, 17661] [33749355733, 60018593063]) (.composite (.composite (.prime (.palette 4 6 [424, 1037, 14757] [20507719339, 38850320729]) (.composite (.prime (.palette 4 6 [416, 994, 12516] [41269560503, 18251117533]) (.prime (.palette 4 6 [412, 942, 10706] [49518250681, 46741845491]) (.composite (.composite (.prime (.palette 4 6 [401, 884, 8781] [14240984047, 32161096517]) .ratio)))))))))) (.palette 4 6 [96, 112, 145, 299] [254310707, 722588977])) (.prime (.exponent 7 (.palette 4 6 [265, 419, 1020, 14274] [34648429847, 59534264317]) (.palette 4 6 [94, 106, 130, 234] [619027427, 584815297])) (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [259, 399, 933, 11021] []) (.palette 4 6 [90, 98, 113, 164] [577829603, 131639233])) (.composite (.prime (.exponent 7 (.palette 4 6 [255, 387, 859, 8897] [57150264877, 31102219247]) (.palette 4 6 [88, 93, 101, 125] [74359787, 817957657])) .ratio)))))))))))))) (.exponent 6 (.palette 4 6 [93, 110, 141, 218, 784] [21756349169, 16157856859]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [268, 445, 1204, 21645] [29209286891, 15736459801]) (.palette 4 6 [99, 118, 165, 408] [252172447, 510447317])) (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [261, 425, 1071, 16158] [54320971397, 54302781367]) (.palette 4 6 [94, 109, 139, 273] [959057983, 364114613])) (.prime (.exponent 7 (.palette 4 6 [259, 407, 976, 13059] [31575217843, 66659645873]) (.palette 4 6 [92, 103, 125, 214] [387756463, 870146693])) (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [253, 387, 892, 10083] []) (.palette 4 6 [88, 95, 109, 150] [430329007, 206719877])) (.composite (.prime (.exponent 7 (.prime (.palette 4 6 [376, 821, 8139] [78159081881, 44908044691]) .ratio) (.palette 4 6 [86, 90, 97, 114] [72044503, 792489533])) .ratio)))))))))))) (.exponent 6 (.palette 4 6 [89, 102, 123, 175, 460] [29063379209, 409312099]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [253, 408, 1008, 14328] [67549545503, 55522184533]) (.palette 4 6 [91, 104, 131, 242] [303307117, 789997487])) (.prime (.exponent 7 (.palette 4 6 [251, 391, 919, 11580] [35613115657, 75993053027]) (.palette 4 6 [90, 99, 117, 189] [688181437, 1204043807])) (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [245, 372, 840, 8942] []) (.palette 4 6 [85, 91, 102, 133] [1062248893, 226024223])) .ratio))))))) (.exponent 6 (.palette 4 6 [85, 94, 108, 138, 270] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 6 [245, 377, 871, 10403] [56371480519, 6125581709]) (.palette 4 6 [87, 95, 111, 170] [1248797779, 1004871569])) (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [239, 359, 796, 8032] []) (.palette 4 6 [83, 88, 97, 119] [894280531, 1349149841])) .ratio)))) (.exponent 6 (.palette 4 6 [82, 88, 97, 113, 176] [8436134801, 9309201211]) .size)) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [237, 355, 783, 7769] []) (.palette 4 6 [83, 87, 95, 115] [147582389, 161595079])) .ratio))) (.exponent 6 (.palette 4 6 [81, 84, 90, 100, 127] [56773929761, 154801771]) .size)) .ratio)))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3554 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩],25,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],31,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3553,(by simp)⟩) (.composite (.composite (.prime (.exponent 5 (.cut 0) (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 6 [140, 212, 470, 4717] [7956678887, 21807981037]) (.composite (.prime (.palette 4 6 [137, 201, 417, 3293] [14125956779, 2049388889]) (.prime (.palette 4 6 [135, 192, 367, 2288] [4808755113, 9085981763]) (.composite (.prime (.palette 4 6 [132, 179, 313, 1613] [3933432077, 21362590607]) (.composite (.composite (.prime (.palette 4 6 [128, 166, 275, 1131] [6794577463, 9024865373]) (.composite (.composite (.prime (.palette 4 6 [125, 158, 244, 844] [2390864121, 4394343091]) (.prime (.palette 4 6 [124, 152, 223, 682] [8417192479, 4968468309]) (.composite (.composite (.prime (.palette 4 6 [121, 144, 204, 527] []) (.composite (.prime (.palette 4 6 [119, 140, 187, 425] [11859523589, 20928948279]) (.prime (.palette 4 6 [118, 135, 173, 339] [20536726603, 6852370233]) (.composite (.composite (.prime (.palette 4 6 [116, 130, 157, 255] [953740461, 10491145071]) (.composite (.prime (.palette 4 6 [114, 125, 142, 199] [18062422193, 1540183963]) .ratio)))))))))))))))))))))))))) (.palette 4 6 [54, 59, 67, 84, 152] [619790909, 656873119])) (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [103, 131, 190, 382, 2759] []) (.palette 4 6 [50, 53, 57, 62, 74] [117059141, 603114231])) (.composite (.prime (.exponent 6 (.palette 4 6 [101, 126, 175, 319, 1730] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 4 6 [122, 161, 266, 1163] [4045608249, 14382092659]) (.composite (.composite (.prime (.palette 4 6 [118, 149, 233, 815] [21773032571, 28666171721]) (.composite (.composite (.prime (.palette 4 6 [115, 142, 207, 609] [17006317557, 6351904647]) (.prime (.palette 4 6 [114, 136, 189, 492] [14473677763, 8612464993]) (.composite (.composite (.prime (.palette 4 6 [111, 129, 173, 380] []) (.composite (.prime (.palette 4 6 [110, 126, 159, 306] [13707790673, 187707003]) (.prime (.palette 4 6 [109, 121, 147, 244] [541720511, 5958925621]) .ratio))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 6 [99, 115, 145, 223, 746] [23363164307, 26990603857]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [96, 109, 132, 187, 494] [16223586473, 30599606083]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [94, 105, 122, 161, 358] [30306463271]) .size) (.prime (.exponent 6 (.palette 4 6 [94, 102, 115, 145, 267] [25452472769, 25329689419]) .size) .ratio)))))))))))))))) (.exponent 5 (.palette 5 6 [49, 54, 60, 69, 87, 162] [15777593441]) .size))) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [201, 299, 571, 1991, 74853] []) (.exponent 6 (.palette 4 6 [97, 121, 171, 327, 2023] []) .size)) (.composite (.prime (.exponent 6 (.palette 4 6 [196, 288, 527, 1664, 46942] []) (.exponent 6 (.palette 4 6 [93, 113, 152, 259, 1144] [11025591819, 34616539769]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 6 [278, 484, 1387, 31551] [12083659679, 26689021909]) (.palette 4 6 [106, 134, 202, 671] [845703057, 450130747])) (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [270, 448, 1217, 22132] [9337698701, 42959616271]) (.palette 4 6 [100, 119, 167, 417] [322334457, 225952947])) (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [263, 428, 1083, 16521] [57339995267, 33189253537]) (.palette 4 6 [94, 110, 141, 280] [465465433, 693818323])) (.prime (.exponent 7 (.palette 4 6 [260, 410, 987, 13353] []) (.palette 4 6 [93, 104, 126, 218] [1098912873, 1022288003])) (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [254, 390, 902, 10310] []) (.palette 4 6 [89, 96, 110, 153] [292909417, 1008852867])) (.composite (.prime (.exponent 7 (.palette 4 6 [251, 379, 831, 8323] [31938475463, 32629526413]) (.palette 4 6 [86, 91, 98, 117] [948575873, 475156363])) .ratio)))))))))))))) (.exponent 6 (.palette 4 6 [91, 108, 138, 211, 733] [33022555411, 29992880081]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 6 [435, 1164, 20249] [24355953011, 7166089201]) (.prime (.palette 4 6 [430, 1093, 16826] [54548103829, 13343005799]) (.composite (.composite (.prime (.palette 4 6 [417, 1013, 14060] [54527926507, 13121055257]) (.composite (.prime (.palette 4 6 [409, 970, 11924] [35847692279, 3200524189]) (.prime (.palette 4 6 [405, 920, 10200] [62547862393, 36153001523]) (.composite (.composite (.prime (.palette 4 6 [395, 862, 8367] [61098017071, 20204702981]) .ratio))))))))))))) (.palette 4 6 [97, 116, 159, 382] [600975773, 574867903])) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 6 [415, 1035, 15115] [58208091643, 60845910473]) (.composite (.composite (.prime (.palette 4 6 [403, 960, 12630] [1105000069, 12155000759]) (.composite (.prime (.palette 4 6 [395, 919, 10712] [23485965113, 41054454643]) (.prime (.palette 4 6 [391, 872, 9163] [66499185751, 7187171261]) .ratio))))))) (.palette 4 6 [92, 106, 134, 256] [804698237, 401468767])) (.prime (.exponent 7 (.palette 4 6 [255, 398, 944, 12216] []) (.palette 4 6 [91, 101, 120, 200] [136394957, 293171407])) (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [249, 378, 863, 9433] []) (.palette 4 6 [87, 93, 105, 140] [955042253, 848079823])) .ratio)))))))))) (.exponent 6 (.palette 4 6 [88, 100, 120, 169, 430] [54196184411, 28535167721]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [249, 399, 975, 13404] [52841704477, 10869450047]) (.palette 4 6 [90, 102, 127, 227] [642422663, 276300493])) (.prime (.exponent 7 (.palette 4 6 [247, 382, 889, 10833] []) (.palette 4 6 [88, 97, 113, 177] [975085943, 1219457053])) (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [241, 364, 812, 8365] []) (.palette 4 6 [84, 89, 99, 124] [1319543927, 934285597])) .ratio))))))) (.exponent 6 (.palette 4 6 [84, 92, 106, 134, 252] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 6 [241, 369, 842, 9731] []) (.palette 4 6 [86, 93, 107, 159] [1484626361, 1241225971])) .ratio) (.exponent 6 (.palette 4 6 [81, 86, 94, 109, 164] [87968800499, 77115135089]) .size)) .ratio)))))))))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [101, 126, 181, 357, 2414] []) (.palette 4 6 [49, 51, 54, 58, 65] [57589741, 633487151])) (.composite (.prime (.exponent 6 (.palette 4 6 [99, 122, 167, 298, 1514] []) .size) (.prime (.exponent 6 (.palette 4 6 [98, 118, 154, 249, 1017] [21108020143, 26157721733]) .size) (.composite (.prime (.exponent 6 (.palette 4 6 [96, 112, 138, 209, 653] [35716987307, 18285951577]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [94, 105, 127, 175, 432] [28051234673, 13565365723]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [92, 102, 117, 151, 313] [516176351]) .size) .ratio)))))))))))))) (.exponent 5 (.palette 4 6 [48, 50, 53, 57, 64, 77] [2237032699, 413598409]) .size))) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [147, 190, 275, 497, 1523, 39329] []) (.exponent 5 (.palette 4 6 [80, 92, 111, 149, 250, 1062] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 6 [144, 184, 259, 441, 1206, 23855] []) (.exponent 5 (.prime (.exponent 6 (.palette 4 6 [87, 102, 127, 188, 581] [22434833023, 8454495093]) .size) (.composite (.prime (.exponent 6 (.palette 4 6 [86, 97, 115, 158, 373] [64434200507, 58788928777]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [84, 92, 105, 132, 247] [5324739233, 58572131563]) .size) .ratio)))))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [243, 390, 988, 14598] [89434589533, 87454443263]) (.palette 4 6 [90, 104, 135, 275] [1436899721, 867129571])) (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [237, 372, 879, 10897] [33582048691, 70627188401]) (.palette 4 6 [85, 95, 114, 184] [766120169, 128006659])) .ratio)))))) (.exponent 6 (.palette 4 6 [83, 93, 108, 144, 310] [62007591567, 57698360357]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [230, 358, 828, 9663] [54913139209, 43840755299]) (.palette 4 6 [83, 92, 107, 163] [107832971, 1186162681])) .ratio))) (.exponent 6 (.palette 4 6 [79, 85, 95, 113, 182] []) .size)) .ratio))))) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 6 [84, 95, 111, 150, 339] [9625628483, 34470078433]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [82, 89, 102, 126, 224] [25715196857, 41852222707]) .size) .ratio))))) .size)) .ratio)))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3555 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩],25,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [191, 282, 528, 1773, 59366] []) (.exponent 6 (.palette 4 6 [93, 114, 158, 291, 1604] []) .size)) (.composite (.prime (.exponent 6 (.palette 4 6 [188, 271, 488, 1482, 37229] []) (.exponent 6 (.palette 4 6 [89, 107, 141, 231, 908] [23313115233, 39781841963]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 6 [262, 448, 1235, 25023] [29273002013, 56424935743]) (.palette 4 6 [100, 124, 180, 532] [975992179, 1053379569])) (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [255, 415, 1084, 17553] [33162256487, 66009474157]) (.palette 4 6 [94, 110, 148, 331] [703998379, 827886169])) (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [248, 396, 964, 13103] [32884483529, 29756710819]) (.palette 4 6 [89, 101, 125, 222] [1237251531, 1160794041])) (.prime (.exponent 7 (.palette 4 6 [246, 380, 879, 10590] []) (.palette 4 6 [88, 96, 112, 173] [671223291, 467360201])) .ratio))))))))) (.exponent 6 (.palette 4 6 [87, 102, 127, 188, 581] [43017229177, 56620484147]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [249, 403, 1037, 16059] [62413499203, 34675006433]) (.palette 4 6 [92, 107, 142, 303] [892902551, 768129661])) (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [242, 384, 922, 11988] [38112221101, 57082496111]) (.palette 4 6 [87, 98, 120, 203] [492515639, 890772829])) .ratio)))))) (.exponent 6 (.palette 4 6 [84, 95, 111, 151, 341] [44451170897, 63245734267]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [235, 369, 868, 10631] [95295128599, 29694094589]) (.palette 4 6 [85, 94, 113, 180] [895855061, 1366469671])) .ratio))) (.exponent 6 (.palette 4 6 [80, 87, 98, 119, 200] []) .size)) .ratio))))))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [96, 119, 168, 318, 1915] []) .size) (.composite (.prime (.exponent 6 (.palette 4 6 [94, 115, 155, 266, 1200] []) .size) (.prime (.exponent 6 (.palette 4 6 [93, 111, 142, 221, 807] [34798114381, 39395091791]) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 6 [105, 128, 186, 518] [6207109213, 21453087743]) (.palette 4 6 [92, 102, 122, 165, 386] [1200993089, 13210923979])))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [89, 99, 117, 156, 342] [40049147411, 19114599121]) .size) .ratio))))))))))) (.exponent 5 (.palette 4 6 [46, 48, 50, 53, 57, 61] [3025599793, 3039396123]) .size))) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [141, 181, 260, 460, 1356, 31192] []) (.exponent 5 (.palette 4 6 [77, 88, 105, 138, 223, 843] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 6 [139, 176, 245, 408, 1074, 18920] []) (.exponent 5 (.prime (.exponent 6 (.palette 4 6 [83, 96, 118, 167, 461] [17279504061, 41119127071]) .size) (.composite (.prime (.exponent 6 (.palette 4 6 [82, 91, 106, 140, 296] [51102986609, 74642395099]) .size) .ratio))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 .ratio (.exponent 6 (.palette 4 6 [79, 87, 100, 128, 246] [87529677549, 84784840239]) .size)) .ratio)) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 6 [80, 89, 103, 134, 269] [35336986121, 31647672931]) .size) .ratio)) .size)) .ratio))))))) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [97, 121, 172, 329, 2047] []) .size) (.composite (.prime (.exponent 6 (.palette 4 6 [95, 117, 158, 275, 1283] []) .size) (.prime (.exponent 6 (.palette 4 6 [94, 113, 145, 229, 862] [14961960293, 44885880879, 104733722051, 13396540341, 11831120389, 100037462195]) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 6 [107, 131, 192, 553] [18239159007, 25389451157]) (.composite (.composite (.prime (.palette 4 6 [104, 125, 171, 413] [43116052689, 36173334779]) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [91, 101, 120, 161, 366] [30320598769, 37806896219]) .size) .ratio))))))))))) (.exponent 5 (.palette 4 6 [46, 49, 51, 54, 59, 66] [21870657467, 13995710217]) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [80, 92, 112, 149, 251, 1075] []) .size) (.composite (.prime (.exponent 5 (.palette 4 6 [79, 89, 105, 132, 199, 652] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 6 [99, 117, 163, 399] [2323935619, 25563291809]) .ratio))) .size) .ratio)) .size) .ratio))))))) (.exponent 4 (.prime (.exponent 5 (.palette 4 6 [47, 49, 52, 56, 61, 70] [605723753, 6662961283]) .size) .size) .size))) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [140, 179, 255, 450, 1312, 29180] []) (.exponent 5 (.palette 4 6 [76, 86, 103, 135, 215, 788] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 6 [137, 173, 241, 399, 1039, 17699] []) (.exponent 5 (.prime (.exponent 6 (.palette 4 6 [82, 95, 115, 162, 431] [158668162173, 237675818359, 157362462571, 75743407181, 231147320349, 146916865755]) .size) .ratio) .size)) .ratio))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [79, 90, 108, 143, 235, 941] []) .size) (.composite (.prime (.exponent 5 (.palette 4 6 [77, 87, 102, 127, 186, 570] []) .size) .ratio))))) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [112, 133, 167, 230, 376, 951, 14829] []) (.exponent 4 (.palette 4 6 [67, 73, 81, 93, 112, 156, 400] []) .size)) .ratio))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3556 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,2,true⟩,⟨23,1,false⟩],25,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 6 [156, 244, 581, 7200] [3782215817, 12858564067]) (.composite (.prime (.palette 4 6 [152, 232, 516, 5026] [959308549, 10552394039]) (.prime (.palette 4 6 [150, 221, 453, 3492] [580435943, 6384795373]) (.composite (.prime (.palette 4 6 [147, 206, 387, 2462] [5118134467, 13180764257]) (.composite (.composite (.prime (.palette 4 6 [142, 191, 340, 1727] [12403142713, 7078425203]) (.composite (.composite (.prime (.palette 4 6 [139, 183, 302, 1289] [13821500311, 8307453821]) (.prime (.palette 4 6 [137, 175, 275, 1042] [9362772689, 2380164859]) (.composite (.composite (.prime (.palette 4 6 [134, 166, 252, 804] [11527609007, 11820459397]) (.composite (.prime (.palette 4 6 [132, 162, 232, 649] [6019719499, 8725294649]) (.prime (.palette 4 6 [131, 156, 214, 518] [538789733, 5926687063]) (.composite (.composite (.prime (.palette 4 6 [129, 149, 194, 389] [5410127651, 2019784321]) (.composite (.prime (.palette 4 6 [127, 144, 175, 305] [2551885663, 13697837333]) (.composite (.composite (.prime (.palette 4 6 [125, 136, 159, 245] [10293020821, 12612894311]) .ratio))))))))))))))))))))))))))))) (.exponent 6 (.palette 4 6 [58, 66, 77, 104, 232] [102458650259, 235026738769]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [113, 145, 218, 472, 4211] []) (.exponent 6 (.palette 4 6 [54, 59, 65, 77, 113] []) .size)) (.composite (.prime (.exponent 6 (.palette 4 6 [110, 140, 202, 394, 2641] []) (.palette 4 6 [52, 55, 58, 61, 64] [24213539, 266348929])) (.prime (.exponent 6 (.composite (.prime (.palette 4 6 [135, 185, 329, 1775] [18731230039, 8416087229]) (.composite (.composite (.prime (.palette 4 6 [131, 172, 288, 1245] [14373421621, 5683271]) (.composite (.composite (.prime (.palette 4 6 [128, 164, 256, 929] [2192941147, 4359608297]) (.prime (.palette 4 6 [127, 157, 234, 751] [5036856173, 15879929263]) (.composite (.composite (.prime (.palette 4 6 [124, 149, 214, 580] [15204582419, 9148452049]) (.composite (.prime (.palette 4 6 [122, 145, 197, 468] [6554227903, 12808273973]) (.prime (.palette 4 6 [121, 140, 182, 373] [3396712241, 17601090331]) .ratio))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [107, 128, 166, 276, 1139] [14933118877]) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 6 [121, 153, 231, 754] [5846981957, 15808247287]) (.prime (.palette 4 6 [120, 146, 210, 609] [20764499443, 10120999793]) (.composite (.composite (.prime (.palette 4 6 [117, 139, 192, 470] [15284950669, 22608794639]) (.composite (.prime (.palette 4 6 [116, 135, 177, 379] [2809102433, 6645849643]) .ratio))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 6 [117, 141, 199, 547] [11618658301, 20008454111]) (.composite (.composite (.prime (.palette 4 6 [114, 134, 182, 422] [25058346883, 6149847713]) .ratio)))) .size) (.prime (.exponent 6 (.palette 4 6 [102, 113, 133, 179, 408] [22550598479, 25276556389]) .size) .ratio)))))))))))))))) (.exponent 5 (.prime (.palette 4 6 [59, 67, 79, 108, 248] [12653759473, 8787185243]) (.composite (.composite (.prime (.palette 4 6 [57, 62, 71, 87, 145] [5315142979, 6304905185]) (.palette 4 6 [53, 56, 60, 65, 73, 91] [1054036783, 11594404613]))))) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [111, 143, 214, 456, 3939] []) (.palette 5 6 [54, 58, 64, 75, 106] [25115617])) (.composite (.prime (.exponent 6 (.palette 4 6 [109, 138, 197, 381, 2470] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 4 6 [133, 181, 318, 1660] [9022658501, 14928201079]) (.composite (.composite (.prime (.palette 4 6 [129, 168, 279, 1164] [20331189215, 12840475285]) (.composite (.composite (.prime (.palette 4 6 [126, 160, 248, 869] [4686493649, 9390908923]) (.prime (.palette 4 6 [124, 153, 226, 702] [2459369863, 5972807885]) (.composite (.composite (.prime (.palette 4 6 [122, 146, 207, 542] [665974009, 7325714099]) (.palette 5 6 [108, 120, 142, 190, 438] [2459737387]))))))))))))) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 6 [126, 163, 267, 1065] [17010681499, 3144313001]) (.composite (.composite (.prime (.palette 4 6 [123, 155, 237, 795] [21127387093, 2434778663]) (.prime (.palette 4 6 [122, 149, 216, 642] [18926708963, 1223967169]) (.composite (.composite (.prime (.palette 4 6 [119, 141, 198, 496] [15858845597, 13470766015]) (.composite (.prime (.palette 4 6 [117, 137, 182, 400] [11726425009, 14007435419]) .ratio)))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [103, 119, 149, 223, 705] [368514677]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [101, 115, 138, 193, 512] [27127980059, 10949681449]) .size) (.prime (.exponent 6 (.palette 4 6 [100, 111, 130, 173, 382] []) .size) .ratio))))))))))))))) (.exponent 5 (.composite (.composite (.prime (.palette 4 6 [56, 60, 68, 82, 127] [11194091995, 4199223401]) (.palette 4 6 [52, 55, 58, 62, 68, 79] [12773117479, 6701530157])))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [90, 105, 132, 186, 349, 2069] []) .size) (.composite (.prime (.exponent 5 (.palette 4 6 [88, 102, 124, 165, 276, 1255] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 6 [116, 146, 226, 768] [1299996367, 14299960037]) (.composite (.composite (.prime (.palette 4 6 [113, 139, 201, 573] [12958447585, 16061359787]) (.prime (.palette 4 6 [112, 133, 183, 463] [28084592375, 24346997917]) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [97, 110, 134, 190, 508] [33431987201, 12022461451]) .size) .ratio))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 6 [107, 130, 181, 465] [36221974271, 10373283061]) .ratio))) .size) .ratio))) .size) .ratio)))))))))))) (.exponent 4 (.palette 4 6 [50, 55, 62, 71, 85, 121, 313] []) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3557 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,2,true⟩],21,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 6 [269, 496, 1612, 49041] []) (.palette 7 6 [106, 143, 251, 1196] [1179273377])) (.prime (.exponent 7 (.palette 4 6 [266, 474, 1417, 34079] [23598461459, 7283893969]) (.exponent 7 (.palette 4 6 [103, 135, 216, 792] [2369620785593, 1642981112563]) .size)) (.composite (.prime (.exponent 7 (.palette 4 6 [260, 442, 1210, 24023] [58800551071, 27526251221]) (.palette 4 6 [99, 122, 176, 511] [458065553, 738166843])) (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [252, 409, 1062, 16852] [18226306189, 45669415439]) (.palette 4 6 [93, 109, 145, 317] [154559993, 266641843])) (.composite (.composite (.prime (.exponent 7 .ratio (.palette 4 6 [88, 100, 123, 213] [953288537, 451547347])) .ratio))))))))))) (.exponent 6 (.palette 4 6 [89, 109, 148, 265, 1325] []) .size)) (.composite (.prime (.exponent 6 (.palette 4 6 [181, 259, 458, 1347, 30755] []) (.exponent 6 (.palette 4 6 [86, 102, 132, 210, 750] [64004161349, 54058498039]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 6 [250, 420, 1122, 20671] [9748453489, 27559562459]) (.palette 4 6 [95, 116, 163, 439] [878422367, 1363330837])) (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [243, 389, 985, 14500] [39086116771, 71416867841]) (.palette 4 6 [90, 103, 135, 273] [1050655607, 1598033437])) .ratio))))) (.exponent 6 (.palette 4 6 [84, 97, 120, 171, 480] [53647669181, 18829681951]) .size)) (.composite (.prime (.exponent 6 .ratio (.exponent 6 (.palette 4 6 [81, 90, 104, 137, 282] [52145066741, 62735159431]) .size)) .ratio)))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 6 [114, 157, 289, 1581] [2295229207, 25247521277]) (.prime (.palette 4 6 [112, 150, 254, 1099] [43568807309, 34418301199]) (.composite (.prime (.palette 4 6 [110, 140, 217, 774] [1055756161, 11613317771]) (.composite (.composite (.prime (.palette 4 6 [107, 130, 190, 543] [14365325779, 24567009809]) (.composite (.composite (.prime (.palette 4 6 [104, 124, 169, 405] [40801101853, 3973541183]) .ratio))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 6 [91, 109, 145, 241, 992] []) .size) (.prime (.exponent 6 (.palette 4 6 [90, 106, 133, 201, 666] [41063309153, 39635401003]) .size) (.composite (.prime (.exponent 6 (.palette 4 6 [88, 100, 120, 169, 427] [34380466597, 41044314647]) .size) .ratio)))))))) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 6 [174, 248, 431, 1233, 25767] []) (.exponent 6 (.palette 4 6 [83, 98, 125, 192, 628] [6632784767, 72960632437]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 6 [239, 396, 1027, 17319] [61193518147, 10843346657]) (.palette 4 6 [91, 109, 149, 368] [1176175661, 1111408111])) .ratio)) (.exponent 6 (.palette 4 6 [81, 93, 113, 156, 402] [20098658663, 51482137453]) .size)) .ratio))) (.exponent 5 (.palette 4 6 [75, 84, 100, 129, 202, 696] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 6 [134, 169, 233, 383, 976, 15629] []) (.exponent 5 (.prime (.exponent 6 (.palette 4 6 [80, 92, 111, 152, 381] [48598882193, 87721451323]) .size) .ratio) .size)) .ratio)))))) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 7 6 [94, 116, 161, 299, 1691] [30698506533]) .size) (.composite (.prime (.exponent 6 (.palette 4 6 [92, 111, 149, 250, 1060] []) .size) (.prime (.exponent 6 (.palette 4 6 [91, 107, 136, 208, 712] [47556022667, 41202680057]) .size) (.composite (.prime (.exponent 6 (.palette 4 6 [89, 102, 123, 175, 457] [48449014775, 7215268765]) .size) .ratio)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 6 [89, 106, 140, 228, 888] []) .size) (.prime (.exponent 6 (.palette 4 6 [88, 103, 129, 190, 597] [38948787697, 27846010203]) .size) .ratio))) .size) (.composite (.prime (.exponent 5 (.palette 4 6 [76, 86, 100, 124, 181, 538] []) .size) .ratio)))))) .size)) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 6 [172, 243, 422, 1192, 24105] []) (.exponent 6 (.palette 4 6 [82, 96, 122, 186, 587] [13508483645, 66261598367]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 6 [235, 387, 994, 16201] [43816721801, 78305248483]) (.palette 4 6 [90, 107, 145, 344] [1469077447, 1442399629])) .ratio)) (.exponent 6 (.palette 4 6 [80, 92, 110, 151, 376] [63664728565, 67127078279]) .size)) .ratio))) (.exponent 5 (.palette 4 6 [74, 83, 98, 126, 196, 651] []) .size)) (.composite (.prime (.exponent 5 .ratio (.exponent 5 (.prime (.exponent 6 .ratio .size) .ratio) .size)) .ratio))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 6 [86, 103, 134, 214, 777] []) .size) (.prime (.exponent 6 (.palette 4 6 [85, 99, 123, 178, 522] [56500067065, 34313813171]) .size) .ratio))) .size) (.composite (.prime (.exponent 5 (.palette 4 6 [75, 84, 97, 119, 169, 471] []) .size) .ratio))))) .size)) .ratio)))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [72, 83, 98, 122, 174, 336, 2132] []) (.exponent 4 (.prime (.exponent 5 (.palette 4 6 [47, 50, 52, 56, 62, 73] [4990516003]) .size) .size) .size)) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 6 [92, 111, 148, 248, 1048] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 4 6 [107, 136, 207, 704] [4966989107]) .ratio)) .size) .ratio))) .size) (.composite (.prime (.exponent 5 (.palette 4 6 [79, 89, 104, 131, 196, 635] []) .size) .ratio))))) .size) .ratio)))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 4 6 [49, 52, 56, 61, 70, 92] [18379640261, 2237994871]) .size) .size) .size) .size))) .size))) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [164, 230, 391, 1062, 19118] []) (.exponent 6 (.palette 5 6 [78, 90, 113, 165, 466] [54718510711, 87330357021]) .size)) .ratio)) (.exponent 5 (.palette 5 6 [71, 79, 93, 117, 174, 516] []) .size)) .ratio))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [82, 97, 124, 190, 616] []) .size) .ratio)) .size) .ratio))) .size)) .ratio) (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [83, 99, 127, 197, 659] []) .size) .ratio)) .size) .ratio))) .size) .ratio) .size)) .ratio))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3558 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,3,true⟩],19,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.palette 4 6 [95, 119, 160, 253, 614, 8047] []) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [114, 147, 222, 483, 4403] []) (.exponent 6 (.palette 4 6 [55, 59, 66, 79, 119] []) .size)) (.composite (.prime (.exponent 6 (.palette 4 6 [111, 141, 205, 403, 2761] []) (.palette 4 6 [53, 56, 59, 63, 67] [264104027, 339409897])) (.prime (.exponent 6 (.composite (.prime (.palette 4 6 [137, 188, 336, 1855] [15727491247, 3663933317]) (.composite (.composite (.prime (.palette 4 6 [133, 174, 295, 1301] [5071838653, 18159453983]) (.composite (.composite (.prime (.palette 4 6 [129, 166, 262, 971] [4556058451, 12485871761]) (.prime (.palette 4 6 [128, 159, 239, 785] [13351698869, 15160988359]) (.composite (.composite (.prime (.palette 4 6 [125, 151, 218, 606] [5977838027, 9310061497]) (.composite (.prime (.palette 4 6 [123, 147, 201, 489] [2725998679, 11170599869]) .ratio)))))))))))))) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 6 [130, 169, 282, 1191] [818886257, 9007748827]) (.composite (.composite (.prime (.palette 4 6 [126, 161, 251, 889] [20217796319, 17137007509]) (.prime (.palette 4 6 [125, 155, 229, 718] [13161612361, 1096609571]) (.composite (.composite (.prime (.palette 4 6 [122, 147, 209, 554] [15659236663, 8044601693]) .ratio)))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 6 [122, 155, 236, 788] [21656565581, 7306125391]) (.prime (.palette 4 6 [121, 148, 215, 637] [9589984939, 13123395929]) (.composite (.composite (.prime (.palette 4 6 [119, 141, 197, 492] [1493511637, 16428628007]) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [103, 118, 143, 204, 572] [16309105393, 25456095323]) .size) .ratio)))))))))))))) (.exponent 5 (.composite (.composite (.prime (.palette 4 6 [57, 62, 70, 86, 142] [2071977521, 9522095131]) (.palette 5 6 [53, 56, 60, 65, 72, 89] [10314880277])))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [91, 107, 135, 193, 369, 2313] []) (.exponent 5 (.palette 4 6 [50, 52, 55, 58, 60, 62] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 6 [90, 104, 127, 171, 292, 1403] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [101, 119, 151, 239, 858] [26575281457]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [99, 113, 139, 200, 568] [26695260643]) .size) .ratio))))) .size) .ratio)))))))))) (.exponent 4 (.palette 4 6 [51, 56, 63, 73, 89, 128, 349] []) .size)) (.composite (.composite (.prime (.palette 4 6 [78, 90, 108, 139, 205, 430, 3492] []) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [87, 101, 126, 175, 318, 1716] []) .size) (.composite (.prime (.exponent 5 (.palette 4 6 [85, 98, 118, 155, 252, 1041] []) .size) .ratio))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [75, 83, 95, 113, 146, 230, 872] []) .size) .ratio))))))))) (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.palette 4 6 [58, 66, 76, 94, 141, 423] []) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 6 [63, 70, 83, 110, 231] [7000052789, 3684720199]) (.composite (.prime (.palette 4 6 [62, 67, 76, 92, 145] [4131553153, 4716051083]) (.prime (.palette 4 6 [61, 65, 70, 77, 97] [2044921211, 6201719881]) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [56, 59, 65, 72, 84, 121] []) .size) (.composite (.prime (.exponent 5 (.palette 4 6 [55, 58, 61, 64, 67, 73] []) .size) .size))))))))) .size) (.composite (.composite (.prime (.palette 4 6 [51, 55, 60, 66, 77, 98, 183] []) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [53, 56, 60, 65, 73, 90] []) .size) .size))) .size) .size)))))) .size)) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.palette 4 6 [75, 88, 104, 132, 192, 391, 2884] []) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 6 [97, 120, 164, 289, 1417] []) .size) (.prime (.exponent 6 (.palette 4 6 [96, 116, 150, 241, 953] [10803568823, 11591559133]) .size) .ratio))) .size) (.composite (.prime (.exponent 5 .ratio .size) .ratio))))) .size) .ratio)))) (.exponent 3 (.palette 4 6 [45, 48, 52, 56, 60, 67, 81, 125] []) .size)) (.composite (.composite (.prime (.exponent 3 (.prime (.palette 5 6 [72, 81, 93, 113, 152, 257, 1124] []) .ratio) .size) .ratio)))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3559 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,2,true⟩],19,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩],25,7⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩],25,8⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,2,true⟩,⟨23,1,false⟩],25,7⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,2,true⟩],21,9⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3554,(List.forall_mem_cons.mpr ⟨node3555,(List.forall_mem_cons.mpr ⟨node3556,(List.forall_mem_cons.mpr ⟨node3557,(by simp)⟩)⟩)⟩)⟩) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.cut 0) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [90, 112, 148, 229, 528, 5947] []) (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 6 [64, 74, 98, 205] [111086992541]) (.composite (.prime (.palette 4 6 [62, 70, 87, 143] [5282344777]) (.palette 4 6 [57, 61, 67, 76, 99] [262658737])))))) .size) (.composite (.composite (.prime (.palette 4 6 [55, 59, 66, 79, 119] [2960523331]) (.palette 4 6 [51, 54, 57, 61, 66, 75] [1382624687]))))) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [107, 136, 200, 415, 3254] []) (.exponent 6 (.palette 4 6 [52, 55, 60, 68, 87] []) .size)) (.composite (.prime (.exponent 6 (.palette 4 6 [105, 131, 185, 347, 2040] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 4 6 [127, 170, 289, 1371] [7544584197]) (.composite (.composite (.prime (.palette 4 6 [123, 157, 253, 962] [7927548063]) (.composite (.composite (.prime (.palette 4 6 [120, 150, 225, 718] [7306567441]) (.prime (.palette 4 6 [119, 144, 205, 580] [3125966919]) (.composite (.composite (.prime (.palette 4 6 [116, 137, 188, 448] [5781757497]) (.composite (.prime (.palette 4 6 [114, 133, 173, 361] [1608337469]) .ratio)))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 6 [102, 120, 153, 242, 880] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [99, 114, 140, 203, 582] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [97, 110, 129, 175, 423] []) .size) (.prime (.exponent 6 (.palette 4 6 [97, 106, 122, 158, 316] []) .size) .ratio))))))))))))))) (.exponent 5 (.palette 4 6 [50, 54, 57, 63, 74, 104] []) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [87, 101, 125, 174, 317, 1709] []) .size) (.composite (.prime (.exponent 5 (.palette 4 6 [85, 98, 118, 155, 251, 1037] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 6 [95, 111, 137, 206, 634] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [93, 105, 125, 172, 420] []) .size) .ratio))))) .size) (.composite (.prime (.exponent 5 (.palette 4 6 [83, 91, 102, 122, 165, 384] []) .size) .ratio)))))))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 6 [60, 68, 80, 110, 258] [8070411719, 1301632909]) (.composite (.composite (.prime (.palette 4 6 [58, 63, 72, 89, 151] [10139028197, 11560286167]) (.palette 4 6 [53, 56, 61, 66, 74, 94] [260203289, 2862236179]))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 6 [57, 62, 70, 86, 141] [12494717423, 4149859653]) (.composite (.prime (.palette 4 6 [56, 60, 65, 72, 88] [5748977811, 9921943121]) .size))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [51, 54, 57, 61, 66, 74] []) .size) .size))))))) .size))) (.cut 1))) (.exponent 3 (.composite (.prime (.cut 2) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [106, 135, 198, 406, 3124] []) (.palette 4 6 [51, 54, 59, 66, 84] [441194083, 62166593])) (.composite (.prime (.exponent 6 (.palette 4 6 [104, 130, 182, 340, 1959] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 4 6 [125, 167, 283, 1317] [6247269647, 16019314597]) (.composite (.composite (.prime (.palette 4 6 [122, 155, 248, 923] [14489198813, 1279232383]) (.composite (.composite (.prime (.palette 4 6 [118, 148, 221, 689] [14802183731, 4722066481]) (.prime (.palette 4 6 [117, 142, 201, 557] [3949524949, 17094448679]) .ratio))))))))) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 6 [119, 151, 237, 845] [27170270737, 11414878907]) (.composite (.composite (.prime (.palette 4 6 [116, 144, 211, 630] [2482422079, 27306642869]) (.prime (.palette 4 6 [115, 138, 192, 509] [26905656041, 8504117251]) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 6 [112, 138, 199, 559] [13726835821, 21639049391]) .ratio))) .size) .ratio))))))))))) (.exponent 5 (.composite (.composite (.prime (.palette 4 6 [53, 57, 63, 73, 100] [5930310961, 9482269691]) (.palette 5 6 [50, 52, 55, 58, 61, 63] [15000618997])))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [86, 100, 124, 172, 311, 1641] []) .size) (.composite (.prime (.exponent 5 (.palette 4 6 [85, 97, 117, 153, 246, 995] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 6 [95, 110, 135, 202, 609] [35563404497, 35468051707]) .size) .ratio)) .size) .ratio))))))) (.exponent 4 (.prime (.exponent 5 (.palette 4 6 [50, 54, 58, 64, 75, 107] [8494101799, 6499007149]) .size) .size) .size)) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [85, 99, 122, 168, 301, 1535] []) .size) (.composite (.prime (.exponent 5 (.palette 4 6 [84, 96, 115, 149, 238, 931] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 6 6 [93, 108, 132, 195, 570] [38879060659]) .size) .ratio)) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [74, 81, 93, 110, 141, 218, 780] []) .size) .ratio))))))))) (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 6 [65, 74, 91, 133, 378] [2788831391, 5071871701]) (.composite (.composite (.prime (.palette 4 6 [62, 69, 82, 108, 221] [6719473133, 5633474863]) (.composite (.prime (.palette 4 6 [61, 67, 75, 90, 139] [2733147481, 4459348691]) (.prime (.palette 4 6 [60, 64, 69, 75, 93] [8163758147, 4450427617]) .size))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 6 [61, 68, 80, 104, 207] [5753662727, 8665706317]) (.composite (.prime (.palette 4 6 [60, 66, 74, 87, 130] [3860022859, 6043862329]) (.prime (.palette 4 6 [60, 63, 68, 73, 87] [7068057993, 4915859683]) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [55, 58, 63, 69, 80, 108] []) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 6 [59, 64, 74, 93, 164] [9115298389, 9227309479]) (.composite (.prime (.palette 5 6 [57, 62, 68, 78, 103] [2119594273]) (.palette 4 6 [54, 57, 60, 62, 65, 69] [7242513993, 6802723])))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [53, 55, 59, 64, 71, 86] []) .size) .size)))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [52, 55, 58, 63, 69, 80] []) .size) .size))) .size) .size)))))) .size))) (.cut 3)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3560 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,1,true⟩],19,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩],21,8⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,false⟩],25,7⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,1,true⟩,⟨19,3,false⟩],21,8⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,1,true⟩,⟨23,1,false⟩],25,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3550,(List.forall_mem_cons.mpr ⟨node3548,(List.forall_mem_cons.mpr ⟨node3549,(List.forall_mem_cons.mpr ⟨node3552,(by simp)⟩)⟩)⟩)⟩) (.prime (.exponent 3 (.cut 0) (.exponent 3 (.composite (.prime (.cut 1) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [187, 274, 509, 1677, 53117] []) (.exponent 6 (.palette 5 6 [91, 111, 152, 275, 1435] []) .size)) (.composite (.prime (.exponent 6 (.palette 5 6 [183, 264, 470, 1401, 33310] []) (.exponent 6 (.palette 5 6 [87, 104, 136, 218, 812] [44830146539]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [255, 431, 1168, 22389] [70411773439]) (.palette 5 6 [97, 119, 170, 476] [216126257])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [248, 400, 1025, 15705] [12768378541]) (.palette 5 6 [91, 106, 140, 296] [153461657])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [241, 382, 912, 11724] [79029614947]) (.palette 5 6 [87, 98, 118, 198] [1522786553])) (.prime (.exponent 7 .ratio (.palette 5 6 [85, 93, 106, 155] [1498889993])) .ratio))))))))) (.exponent 6 (.palette 5 6 [85, 99, 123, 178, 520] [58912011251]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [242, 388, 981, 14369] [83330076449]) (.palette 5 6 [89, 103, 134, 271] [77646013])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [236, 370, 872, 10726] [79654999343]) (.palette 5 6 [85, 95, 113, 181] [350258077])) .ratio)))))) (.exponent 6 (.palette 5 6 [82, 92, 107, 143, 305] [71127351611]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 .ratio (.palette 5 6 [82, 91, 106, 161] [88003303])) .ratio))) (.exponent 6 (.palette 5 6 [78, 84, 94, 112, 179] []) .size)) .ratio))))))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [94, 116, 162, 301, 1713] []) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [92, 112, 149, 251, 1074] []) .size) (.prime (.exponent 6 (.palette 5 6 [91, 108, 137, 209, 722] [34673931023]) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [90, 102, 123, 176, 463] [42387118987]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [87, 97, 113, 147, 306] [42769312273]) .size) .ratio))))))))))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 5 6 [139, 177, 253, 443, 1283, 27909] []) (.exponent 5 (.palette 5 6 [76, 86, 102, 133, 210, 754] []) .size)) (.composite (.prime (.exponent 5 (.palette 5 6 [136, 172, 238, 393, 1016, 16928] []) (.exponent 5 (.prime (.exponent 6 (.palette 5 6 [81, 94, 114, 158, 412] [25284567263]) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [80, 89, 102, 133, 264] [8973201307]) .size) .ratio))) .size)) .ratio)))))) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [95, 118, 165, 311, 1831] []) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [93, 113, 153, 260, 1148] []) .size) (.prime (.exponent 6 (.palette 5 6 [92, 110, 140, 217, 772] [34780523077]) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [91, 104, 126, 182, 495] [27048602393]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [89, 98, 115, 152, 328] [46491253787]) .size) .ratio))))))))))) (.palette 5 6 [46, 48, 50, 52, 55, 59] [21676297])) (.composite (.composite (.prime (.exponent 5 (.palette 5 6 [79, 90, 109, 144, 238, 962] []) .size) (.composite (.prime (.exponent 5 (.palette 5 6 [77, 87, 102, 128, 188, 583] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [96, 113, 154, 357] [24193178593]) .ratio))) .size) .ratio)) .size) .ratio))))))) (.exponent 4 (.prime (.palette 5 6 [46, 48, 51, 53, 57, 63] [232390979]) .size) .size))) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 5 6 [137, 175, 248, 433, 1241, 26108] []) (.exponent 5 (.palette 5 6 [75, 85, 100, 130, 204, 705] []) .size)) (.composite (.prime (.exponent 5 (.palette 5 6 [135, 169, 234, 384, 982, 15836] []) (.exponent 5 (.prime (.exponent 6 (.palette 5 6 [80, 92, 111, 153, 386] [7910390365, 87014294015]) .size) .ratio) .size)) .ratio))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 5 6 [77, 88, 105, 138, 222, 842] []) .size) (.composite (.prime (.exponent 5 (.palette 5 6 [76, 85, 99, 122, 176, 510] []) .size) .ratio))))) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 5 6 [111, 131, 164, 224, 362, 899, 13268] []) (.exponent 4 (.palette 5 6 [66, 71, 79, 90, 108, 147, 358] []) .size)) .ratio))))))))) (.cut 2))) (.composite (.prime (.cut 3) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 .ratio (.exponent 5 (.palette 5 6 [114, 140, 189, 301, 719, 8783] []) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [68, 76, 90, 118, 237] []) .size) .ratio)) .size))) .ratio))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [145, 198, 320, 786, 10484] []) (.exponent 6 (.palette 5 6 [69, 78, 92, 122, 255] [15412390457, 169536295027]) .size)) .ratio)) (.exponent 5 (.palette 5 6 [64, 70, 80, 96, 129, 283] []) .size)) .ratio))) (.exponent 4 (.composite (.composite (.prime (.palette 5 6 [66, 73, 83, 101, 141, 338] []) .ratio))) .size))) .ratio) (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [147, 201, 327, 813, 11207] []) (.exponent 6 (.palette 5 6 [70, 79, 94, 126, 273] [90697146067, 121720769297]) .size)) .ratio)) (.exponent 5 (.palette 5 6 [65, 71, 81, 98, 133, 302] []) .size)) .ratio))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [74, 85, 104, 146, 361] []) .size) .ratio)) .size) .ratio))) .size)) .ratio) (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [75, 86, 106, 150, 386] []) .size) .ratio)) .size) .ratio))) .size) .ratio) .size))) .ratio)))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3561 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨19,1,true⟩],21,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 8 [318, 531, 1229, 6287, 745953] []) (.exponent 6 (.palette 5 8 [154, 215, 368, 1033, 20160] []) (.exponent 6 (.palette 5 8 [75, 87, 110, 169, 544] []) .size))) (.composite (.prime (.exponent 6 (.palette 5 8 [311, 512, 1135, 5253, 467801] []) (.exponent 6 (.prime (.exponent 7 (.palette 5 8 [202, 329, 820, 11409] [74980102133, 38624735199]) (.palette 5 8 [79, 93, 125, 265] [2925428831, 307396893])) (.composite (.prime (.exponent 7 (.palette 5 8 [197, 307, 700, 8042] [107519671177, 119305663131]) (.palette 5 8 [75, 85, 102, 171] [3458881991, 1907756373])) .ratio))) (.exponent 6 (.palette 5 8 [70, 79, 95, 128, 278] []) .size))) (.prime (.exponent 6 .ratio (.exponent 6 (.composite (.prime (.exponent 7 .ratio (.palette 5 8 [73, 82, 97, 155] [133165679, 399497037])) .ratio)) (.exponent 6 (.palette 5 8 [68, 75, 84, 101, 170] [172739287277, 118120581831]) .size))) .ratio)))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 8 [160, 225, 391, 1129, 24063] []) (.exponent 6 (.palette 5 8 [77, 91, 117, 185, 650] []) .size)) (.composite (.prime (.exponent 6 (.palette 5 8 [156, 217, 361, 943, 15090] []) (.exponent 6 (.palette 5 8 [74, 85, 104, 147, 368] [23251405049, 69754215147]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 8 [209, 331, 786, 10142] [74833634389, 63434714367]) (.palette 5 8 [80, 91, 114, 215] [1592204987, 1421069361])) .ratio)) (.exponent 6 (.palette 5 8 [73, 81, 94, 119, 235] [41459187281, 124377561843]) .size)) .ratio)))))) (.exponent 5 (.composite (.composite (.prime (.palette 5 8 [80, 95, 124, 202, 776] []) (.composite (.prime (.exponent 6 (.palette 5 8 [78, 91, 115, 169, 486] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 5 8 [88, 105, 141, 327] [64219774219, 88634029857]) .ratio)) .size) .ratio)))))) .size))) (.composite (.composite (.prime (.exponent 5 (.palette 5 8 [215, 301, 489, 1070, 4808, 391941] []) (.exponent 5 (.palette 5 8 [118, 146, 198, 321, 790, 10593] []) (.exponent 5 (.palette 5 8 [64, 71, 80, 96, 129, 286] []) .size))) .ratio)))) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 8 [162, 229, 400, 1167, 25722] []) (.exponent 6 (.palette 5 8 [78, 92, 120, 191, 695] []) .size)) (.composite (.prime (.exponent 6 (.palette 5 8 [159, 220, 369, 975, 16131] []) (.exponent 6 (.palette 5 8 [75, 87, 107, 152, 393] [51534994451, 31664935993]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 8 [213, 339, 813, 10842] [108604326791, 24420780693]) (.exponent 7 (.palette 5 8 [81, 93, 118, 230] [467825411113, 1403476233339]) .size)) .ratio)) (.exponent 6 (.palette 5 8 [74, 83, 96, 124, 252] [107471553499, 52274776977]) .size)) .ratio)))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 8 [81, 97, 127, 209, 829] []) .size) (.composite (.prime (.exponent 6 (.palette 5 8 [80, 93, 117, 175, 520] []) .size) (.prime (.exponent 6 (.palette 5 8 [79, 90, 107, 146, 349] [88085337367, 69410664261]) .size) .ratio)))))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 5 8 [123, 153, 211, 348, 892, 13515] []) (.exponent 5 (.palette 5 8 [67, 74, 85, 104, 146, 365] []) .size)) .ratio)))) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 8 [82, 98, 130, 216, 886] []) .size) (.composite (.prime (.exponent 6 (.palette 5 8 [81, 95, 120, 181, 556] []) .size) (.prime (.exponent 6 (.palette 5 8 [80, 91, 110, 151, 373] [36007453853, 16973196759]) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 5 8 [70, 78, 90, 113, 165, 466] []) .size) .ratio)))) .size))) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 5 8 [213, 297, 481, 1046, 4651, 366655] []) (.exponent 5 (.palette 5 8 [117, 144, 195, 314, 764, 9909] []) (.exponent 5 (.palette 5 8 [64, 70, 79, 94, 125, 267] []) .size))) .ratio))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 5 8 [120, 149, 204, 333, 835, 11827] []) (.exponent 5 (.palette 5 8 [66, 72, 82, 99, 137, 319] []) .size)) .ratio))) (.exponent 4 (.composite (.composite (.prime (.palette 5 8 [67, 75, 86, 106, 150, 381] []) .ratio))) .size))) .ratio)))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 5 8 [107, 131, 170, 242, 432, 1311, 32432] []) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 8 [86, 104, 140, 243, 1118] []) .size) (.composite (.prime (.exponent 6 (.palette 5 8 [84, 100, 129, 203, 701] []) .size) (.prime (.exponent 6 (.palette 5 8 [84, 97, 119, 169, 471] [7828184051]) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 5 8 [73, 82, 96, 122, 186, 587] []) .size) .ratio)))) .size)) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 5 8 [126, 158, 220, 368, 969, 15941] []) (.exponent 5 (.palette 5 8 [69, 77, 89, 110, 159, 430] []) .size)) .ratio))) (.exponent 4 (.palette 5 8 [65, 71, 79, 93, 117, 174, 514] []) .size)) .ratio)))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 8 [90, 110, 152, 273, 1410] []) .size) (.composite (.prime (.exponent 6 (.palette 5 8 [89, 106, 140, 228, 884] []) .size) (.prime (.exponent 6 (.palette 5 8 [88, 103, 128, 190, 594] [42095736437, 11664745311]) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 5 8 [75, 85, 102, 132, 209, 740] []) .size) .ratio)))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 5 8 [75, 84, 100, 129, 202, 693] []) .size) .ratio))) .size) .ratio)))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 5 8 [46, 48, 50, 53, 57, 61] [2197221617, 6591664851]) .size) .size) .size) .size))) .size)))) .ratio)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3562 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩],15,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,1,true⟩],19,9⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,2,true⟩],19,9⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨17,3,true⟩],19,9⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨19,1,true⟩],21,9⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3560,(List.forall_mem_cons.mpr ⟨node3559,(List.forall_mem_cons.mpr ⟨node3558,(List.forall_mem_cons.mpr ⟨node3561,(by simp)⟩)⟩)⟩)⟩) (.composite (.prime (.exponent 2 (.cut 0) (.exponent 2 (.cut 1) (.exponent 2 (.cut 2) (.exponent 2 (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 6 [67, 79, 98, 149, 473] [4850166359, 5644668349]) (.composite (.composite (.prime (.palette 5 6 [65, 73, 88, 121, 276] [6274023317]) (.composite (.prime (.palette 4 6 [64, 71, 81, 101, 173] [5994377569, 4600374059]) (.prime (.palette 4 6 [63, 68, 74, 84, 116] [5398578203, 4861889833]) (.palette 4 6 [59, 62, 65, 67, 70, 74] [418363529, 4601998819])))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 6 [64, 72, 86, 117, 259] [7202996223, 6536331253]) (.composite (.prime (.palette 5 6 [63, 69, 79, 97, 162] [6677573731]) (.prime (.palette 4 6 [62, 67, 73, 81, 109] [2309502737, 3595541947]) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [57, 61, 66, 75, 89, 136] []) .size) (.composite (.prime (.exponent 5 (.palette 4 6 [56, 59, 62, 66, 70, 82] []) .size) .size))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 6 [61, 68, 79, 104, 205] [5900729661, 1298477471]) (.composite (.prime (.palette 4 6 [60, 65, 73, 87, 128] [5546684777, 6491062147]) (.prime (.palette 4 6 [59, 63, 67, 72, 86] [8035955699, 6611807089]) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [55, 58, 63, 69, 79, 107] []) .size) .size)))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [54, 57, 62, 68, 77, 100] []) .size) .size))) .size) .size)))))) .size) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 6 [59, 65, 75, 94, 169] [10484798993, 6287848123]) (.composite (.prime (.palette 7 6 [58, 62, 69, 79, 106] [6004369261]) (.palette 4 6 [54, 57, 60, 63, 66, 71] [6280269941, 3656004871])))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [53, 56, 60, 65, 72, 89] [12887625743, 12273015973]) .size) .size)))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 6 6 [52, 55, 59, 63, 70, 83] [1641201645]) .size) .size))) .size) .size)))) .size) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 5 6 [50, 52, 55, 59, 62, 66] [7612461959, 14675285709]) .size) .size))) .size) .size) .size) .size)))))) .size)))) (.prime (.exponent 2 (.cut 3) (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 8 [176, 254, 460, 1442, 39260] []) (.exponent 6 (.palette 5 8 [85, 103, 138, 237, 1061] []) .size)) (.composite (.prime (.exponent 6 (.palette 5 8 [173, 245, 425, 1205, 24621] []) (.exponent 6 (.palette 5 8 [82, 96, 123, 188, 600] [78729249821, 74855402583]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 8 [237, 390, 1004, 16548] [91809675241, 77672835003]) (.palette 5 8 [90, 108, 146, 352] [1032989543, 1039008309])) .ratio)) (.exponent 6 (.palette 5 8 [80, 92, 111, 153, 384] [74369786069, 45859136127]) .size)) .ratio)))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 8 [88, 107, 146, 259, 1266] []) .size) (.composite (.prime (.exponent 6 (.palette 5 8 [87, 103, 135, 216, 794] []) .size) (.prime (.exponent 6 (.palette 5 8 [86, 100, 124, 180, 533] [54116045657, 34501849611]) .size) .ratio)))))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 5 8 [132, 167, 234, 401, 1103, 20628] []) (.exponent 5 (.palette 5 8 [72, 81, 95, 120, 181, 557] []) .size)) .ratio)))) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 8 [90, 109, 149, 267, 1353] []) .size) (.composite (.prime (.exponent 6 (.palette 5 8 [88, 105, 138, 223, 849] []) .size) (.prime (.exponent 6 (.palette 5 8 [87, 102, 127, 186, 570] [51060528691, 33566556825]) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 5 8 [75, 85, 101, 130, 204, 711] []) .size) .ratio)))) .size)) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 5 8 [130, 164, 230, 392, 1067, 19297] []) (.exponent 5 (.palette 5 8 [71, 80, 93, 117, 175, 521] []) .size)) .ratio))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 5 8 [73, 82, 97, 124, 191, 622] []) .size) .ratio))) .size)) .ratio)))) (.exponent 3 (.composite (.composite (.prime (.palette 5 8 [70, 80, 94, 116, 162, 300, 1706] []) (.prime (.palette 5 8 [69, 77, 88, 105, 137, 222, 839] []) .ratio)))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 5 8 [47, 50, 53, 56, 62, 74] [21244575389, 14107409367]) .size) .size) .size) .size))) .size))) .ratio)) (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 8 [98, 121, 172, 330, 2066] []) .size) (.composite (.prime (.exponent 6 (.palette 5 8 [96, 117, 159, 276, 1295] []) .size) (.prime (.exponent 6 (.palette 5 8 [95, 113, 146, 230, 870] [21365943293, 24953177079]) .size) .ratio)))))) (.exponent 5 (.palette 5 8 [47, 49, 51, 54, 59, 66] [11270535329, 6204617187]) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 5 8 [80, 92, 112, 150, 253, 1085] []) .size) .ratio)))) (.exponent 4 (.prime (.exponent 5 (.palette 5 8 [47, 50, 52, 56, 61, 71] [20253120331, 9100281313]) .size) .size) .size)) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 5 8 [80, 91, 110, 146, 244, 1015] []) .size) .ratio))) .size) .ratio)))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 5 8 [46, 49, 52, 55, 60, 69, 89] []) .size) .size))) .size)) .ratio)) (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 8 [54, 58, 64, 75, 108] [8656113473, 9064844739]) (.composite (.prime (.palette 5 8 [53, 56, 59, 63, 68] [1627408861, 4882226583]) .size))))) .size) .size) .size) .size))) .size) .size)) .size)))) .ratio))) _ (by decide) (by decide) (by decide)
end RankTwelveCertificate


theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
  apply (RankTwelveExport.closed_iff ([(3,1,true),(7,1,true)],15,10)).mpr
  exact RankTwelveCertificate.node3562
