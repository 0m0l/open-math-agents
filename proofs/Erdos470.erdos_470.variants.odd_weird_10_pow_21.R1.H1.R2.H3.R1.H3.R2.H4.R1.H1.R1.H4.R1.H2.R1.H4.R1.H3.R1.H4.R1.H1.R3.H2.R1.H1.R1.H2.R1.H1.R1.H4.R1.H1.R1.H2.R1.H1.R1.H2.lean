import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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

def fastTwoPow (n : ℕ) : ℕ := (2 ^ 16) ^ (n / 16) * 2 ^ (n % 16)

theorem fastTwoPow_eq (n : ℕ) : fastTwoPow n = 2 ^ n := by
  change (2 ^ 16) ^ (n / 16) * 2 ^ (n % 16) = 2 ^ n
  rw [← pow_mul, ← pow_add, Nat.div_add_mod]

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := fastTwoPow (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

theorem cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, fastTwoPow_eq, decide_eq_true_eq] at h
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
  let mask := fastTwoPow (total / 2 + 1) - 1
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
  | cr (k : Nat) (skipped : Tree)
  | cut (index : Nat)

def checkComposites (f : Box → Bool) : Nat → Box → Bool
  | 0, b => f b
  | _ + 1, ⟨_, _, 0⟩ => false
  | k + 1, ⟨ss, p, r + 1⟩ => decide (¬ Nat.Prime p) && checkComposites f k ⟨ss, p + 2, r + 1⟩

theorem checkComposites_sound {f : Box → Bool}
    (hf : ∀ b, 1 < b.next → Odd b.next → f b = true → b.ClosedBelow (10^21))
    (k : Nat) (b : Box) (hp : 1 < b.next) (ho : Odd b.next)
    (ok : checkComposites f k b = true) : b.ClosedBelow (10^21) := by
  induction k generalizing b with
  | zero => exact hf b hp ho ok
  | succ k ih =>
    obtain ⟨ss, p, _ | r⟩ := b
    · contradiction
    · have hp' : 1 < p + 2 := by omega
      have ho' : Odd (p + 2) := by rcases ho with ⟨j, hj⟩; exact ⟨j + 1, by dsimp at hj; omega⟩
      obtain ⟨hn, h⟩ := Bool.and_eq_true_iff.mp ok
      exact closeBelow_split_next ho (ih _ hp' ho' h) (fun hprime => (of_decide_eq_true hn hprime).elim)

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
  | .cr k skipped, b => checkComposites (check cuts skipped) k b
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
  | cr k s ih => exact checkComposites_sound ih k b hp ho ok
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
private abbrev S := Tree.size
private abbrev R := Tree.ratio
private abbrev V := Tree.primitive
private abbrev U := Tree.cut
private abbrev C := Tree.composite
private abbrev K := Tree.cr
private abbrev P := Tree.prime
private abbrev E := Tree.exponent
private abbrev Z := Tree.palette
private abbrev Q (t : Tree) : Tree := .prime .primitive t
private abbrev L (cs rs : List Nat) : Tree := .palette 2 2 cs rs
private abbrev F (cs rs : List Nat) (t : Tree) : Tree := .exponent 5 (.palette 2 2 cs rs) t
private abbrev G (cs rs : List Nat) (t : Tree) : Tree := .exponent 4 (.palette 2 2 cs rs) t

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_1 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨137,2,true⟩],1249,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (Q (K 4 (Q (K 8 (Q (Q (C (Q (K 2 (Q (Q (K 2 (Q (C (Q (Q (C (Q (K 5 (Q (Q (K 2 (Q (K 16 (Q (K 2 (Q (K 2 (Q (K 3 (Q (K 8 (Q (K 4 (Q (K 6 (Q (C (Q (Q (C (Q (K 2 (Q (K 3 (Q (C (Q (Q (K 2 (Q (K 5 (Q (K 4 (Q (Q (C (Q (Q (C (Q (K 2 (Q (K 5 (Q (K 5 (Q (K 3 (Q (K 5 (Q (K 2 (Q (C (Q (K 2 (Q (K 3 (Q (C (Q (K 3 (Q (C (Q (K 6 (Q (C (Q (K 2 (Q (Q (C (Q (K 2 (Q (Q (K 2 (Q (K 4 (Q (K 9 (Q (K 2 (Q (C (Q (Q (K 11 (Q (C (Q (Q (K 4 (Q (K 5 (P (L [2992,5196] [28833614945,57740313387]) (P (L [2990,5160] [45099181307,42089455113]) (K 4 (P (L [2981,5107] [63102297989,45551650359]) (K 3 (P (L [2975,5066] [58453745533,59274936095]) (K 2 (P (L [2969,5031] [28627244131,55470234433]) (K 2 (P (L [2964,4997] [13434108097,18060463563]) (K 2 (P (L [2959,4929] [64566237063,61654980173]) (K 8 (P (L [2944,4863] [30698824361,13400254211]) (K 2 (P (L [2939,4836] [55658179375,28523708357]) (C (P (L [2936,4820] [11327513147,59745281865]) (P (L [2934,4782] [47133225485,64463941071]) (K 5 (P (L [2925,4724] [20998673681,36413322235]) (K 4 (P (L [2916,4667] [1866014179,20526155969]) (K 5 (P (L [2907,4616] [59453330759,5413010829]) (K 3 (P (L [2901,4556] [14774598079,32805853365]) (K 7 (P (L [2888,4483] [51552451183,48218060997]) (K 6 (P (L [2877,4435] [15721353797,43220166263]) (K 2 (P (L [2872,4411] [58573263211,60589630553]) (C (P (L [2869,4397] [22258255319,50268720253]) (P (L [2868,4383] [730792009,8038712099]) (C (P (L [2865,4369] [50244738549,33833222023]) (P (L [2863,4341] [43633036367,25961860773]) (K 4 (P (L [2856,4291] [50577905849,37498062323]) (K 5 (P (L [2847,4250] [61790348637,31120207487]) (K 2 (P (L [2842,4223] [47651774531,5310617825]) (K 2 (P (L [2838,4171] [53333716897,2954621099]) (K 8 (P (L [2824,4128] [23951356011,4035465113]) (P (L [2823,4090] [56707559165,40066886047]) (K 7 (P (L [2811,4052] [13347650733,17109432559]) (P (L [2810,4003] [20315026887,28893207501]) (K 10 (P (L [2794,3946] [9503571541,39681924199]) (K 2 (P (L [2790,3918] [57290267259,46476675081]) (K 3 (P (L [2784,3891] [25757034739,23897931121]) (K 2 (P (L [2780,3871] [50997619793,42114915707]) (C (P (L [2777,3860] [47063138429,63692983455]) (P (L [2776,3848] [58371768087,58373184189]) (C (P (L [2773,3825] [10138354147,46664532865]) (K 3 (P (L [2768,3798] [62183870811,35448951401]) (K 2 (P (L [2764,3769] [42544898233,13992341299]) (K 4 (P (L [2757,3746] [44382797707,34209235513]) (P (L [2755,3724] [27173744285,39481736127]) (K 4 (P (L [2749,3681] [30921101231,15845299781]) (K 6 (P (L [2739,3638] [51592227077,48655595831]) (K 4 (P (L [2733,3610] [13836165015,22483089661]) (K 2 (P (L [2729,3578] [12573499893,8593773319]) (K 5 (P (L [2721,3554] [43792101625,27711578611]) (P (L [2719,3544] [3552812371,39080936081]) (C (P (L [2717,3534] [33100076735,39814030325]) (P (L [2715,3514] [43127642737,20402530843]) (K 4 (P (L [2709,3477] [16317987779,49783140065]) (K 5 (P (L [2701,3454] [63078604711,45291024301]) (P (L [2700,3425] [37972232153,28550377171]) (L [2488,2690,3396] [6768815065,9599602963]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_2 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨137,2,true⟩],401,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨137,2,true⟩],1249,3⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_1,(by simp)⟩) (Q (K 3 (Q (K 4 (Q (Q (K 4 (Q (Q (K 2 (Q (C (Q (K 2 (Q (K 3 (Q (C (Q (Q (C (Q (K 5 (Q (K 3 (Q (C (Q (K 3 (Q (C (Q (K 2 (Q (K 5 (Q (Q (K 8 (Q (K 2 (Q (K 4 (Q (K 2 (Q (K 2 (Q (Q (K 2 (Q (K 4 (Q (K 2 (Q (K 2 (Q (Q (K 2 (Q (K 2 (Q (C (Q (Q (K 5 (Q (K 4 (Q (Q (C (Q (K 2 (Q (K 2 (Q (Q (K 5 (Q (C (Q (K 2 (Q (K 3 (Q (K 4 (Q (K 3 (Q (K 4 (Q (K 3 (Q (K 2 (Q (K 2 (Q (C (Q (K 3 (Q (K 2 (Q (C (Q (K 3 (Q (C (Q (K 6 (Q (K 4 (Q (K 5 (Q (Q (K 4 (Q (Q (C (Q (Q (K 4 (Q (K 6 (Q (C (Q (Q (C (Q (K 6 (Q (C (Q (Q (C (Q (K 9 (Q (C (Q (K 3 (Q (K 4 (Q (K 3 (Q (C (Q (K 2 (Q (K 2 (Q (K 6 (Q (C (Q (K 2 (Q (K 2 (Q (K 3 (Q (K 2 (Q (K 5 (Q (C (Q (K 2 (Q (Q (K 4 (Q (Q (K 2 (Q (K 4 (Q (Q (K 4 (Q (Q (K 2 (Q (K 8 (Q (C (Q (Q (C (Q (K 2 (Q (K 2 (Q (K 3 (Q (K 2 (Q (K 2 (Q (K 10 (Q (Q (K 4 (Q (K 3 (Q (K 4 (Q (K 2 (Q (K 2 (Q (K 3 (Q (K 5 (Q (C (Q (K 2 (Q (K 2 (Q (Q (K 2 (Q (K 5 (U 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_3 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨151,1,true⟩],1665,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (C (P (F [33896,688429] [] S) (P (F [33876,677857] [] S) (K 11 (P (F [33635,666672] [] S) (C (P (F [33595,664318] [] S) (P (F [33576,659653] [] S) (K 4 (P (F [33477,651221] [] S) (K 5 (P (F [33360,645929] [] S) (P (F [33341,641457] [243716120717,883051951631] S) (K 4 (P (F [33245,634825] [] S) (K 3 (P (F [33168,629737] [905584285435,878446265545] S) (K 2 (P (F [33111,625426] [133569152421,557834122775] S) (K 2 (P (F [33054,621160] [395006683031,686853432189] S) (K 2 (P (F [32998,612770] [] S) (K 8 (P (F [32830,604522] [] S) (K 2 (P (F [32775,601139] [518217267257,119205825139] S) (C (P (F [32738,599123] [] S) (P (F [32720,594466] [] S) (K 5 (P (F [32611,587244] [736980118983,590119294861] S) (K 4 (P (F [32521,580158] [] S) (K 5 (P (F [32413,573820] [] S) (K 3 (P (F [32343,566364] [47225596521,519481561731] S) (K 7 (P (F [32202,557234] [] S) (K 6 (P (F [32081,551265] [710288120179,46229993457] S) (K 2 (P (F [32029,548319] [427343312029,804792902335] S) (C (P (F [31995,546562] [] S) (P (F [31978,544815] [621401338703,972668632165] S) (C (P (F [31944,543075] [] S) (P (F [31927,539625] [] S) (K 4 (P (F [31842,533380] [] S) (K 5 (P (F [31742,528346] [] S) (K 2 (P (F [31692,525032] [] S) (K 2 (P (F [31642,518506] [] S) (K 8 (P (F [31494,513141] [] S) (P (F [31478,508402] [12823683515,141060518665] S) (K 7 (P (F [31348,503712] [] S) (P (F [31332,497584] [164039657121,786641815787] S) (K 10 (P (F [31157,490544] [] S) (K 2 (P (F [31110,487088] [] S) (K 3 (P (F [31047,483666] [750511427093,999669220071] S) (K 2 (P (F [31000,481244] [281768809095,1020069544909] S) (C (P (F [30969,479800] [] S) (P (F [30954,478363] [] S) (C (P (F [30923,475508] [] S) (K 3 (P (F [30861,472208] [338112541357,572000724335] S) (K 2 (P (F [30815,468480] [252409120991,672085244309] S) (K 4 (P (F [30739,465710] [] S) (P (F [30724,462969] [] S) (K 4 (P (F [30649,457557] [] S) (K 6 (P (F [30544,452234] [961048880179,932732604977] S) (K 4 (P (F [30470,448736] [] S) (K 2 (P (F [30426,444855] [] S) (K 5 (P (F [30338,441865] [] S) (P (F [30323,440595] [919277150069,332462584327] S) (C (P (F [30294,439329] [] S) (P (F [30280,436818] [] S) (K 4 (P (F [30207,432265] [] S) (K 5 (P (F [30121,429401] [] S) (P (F [30107,425771] [] S) (K 7 (P (F [29994,422174] [] S) (P (F [29980,420594] [710402784037,32891785879] S) (K 2 (P (F [29938,418629] [930977290519,207758348285] S) (C (P (F [29910,417457] [] S) (P (F [29896,415131] [40636139361,446997532971] S) (K 4 (P (F [29826,411673] [] S) (K 3 (P (F [29771,406761] [55670722671,612377949381] S) (K 8 (P (F [29648,399006] [] S) (K 11 (P (F [29486,393944] [320660607341,79696672687] S) (C (P (F [29459,392163] [] S) (K 2 (P (F [29419,389691] [] S) (K 3 (P (F [29366,385511] [11411010665] S) (K 7 (P (F [29261,382411] [] S) (P (F [29248,381388] [] S) (C (P (F [29222,379355] [] S) (K 3 (P (F [29170,375339] [994826977821,375137148735] S) (K 7 (P (F [29066,372362] [] S) (P (F [29054,371379] [] S) (C (P (F [29028,369425] [] S) (K 3 (P (F [28977,367163] [1119937623463,420713195053] S) (K 2 (P (F [28939,365242] [6166713947] S) R))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_4 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨151,1,true⟩],1065,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨151,1,true⟩],1665,3⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_3,(by simp)⟩) (K 2 (P (F [42328,1648330] [] (L [1294,1541] [239435943,26740013])) (K 8 (P (F [41976,1615091] [304465006401,512638838731] (L [1273,1485] [293047935,95060853])) (C (P (F [41899,1606225] [] (L [1268,1472] [457829959,343429901])) (P (F [41861,1597440] [395542807155,358004889329] (L [1266,1461] [210663767,231657149])) (C (P (F [41785,1582957] [] (L [1261,1442] [201167055,127193317])) (K 2 (P (F [41671,1565829] [] (L [1254,1419] [51033951,39962389])) (K 2 (P (F [41558,1546203] [] (L [1247,1394] [327542519,474501277])) (K 3 (P (F [41409,1526927] [561352267019,345499152249] (L [1239,1366] [500219527,288304077])) (K 2 (P (F [41298,1510698] [345183680949,280624220871] (L [1232,1345] [29259527,321854797])) (K 2 (P (F [41188,1473948] [] (L [1225,1305] [388348175,100541349])) (K 10 (P (F [40793,1443267] [] (L [1202,1253] [167801343,281581557])) (P (F [40757,1428375] [60303054207,61625219189] (L [1200,1238] [293787135,103192053])) (K 4 (P (F [40582,1406419] [] (L [1189,1209] [274294327,410182237])) (K 3 (P (F [40443,1384983] [558382087525,31265198935] S) (K 4 (P (F [40271,1366314] [] S) (K 2 (P (F [40169,1352571] [] S) (K 2 (P (F [40068,1336804] [] S) (K 3 (P (F [39935,1314763] [101496972463,489730588549] S) (K 5 (P (F [39737,1297478] [388081391211,470937054873] S) (C (P (F [39671,1286869] [] S) (K 2 (P (F [39574,1274304] [] S) (K 2 (P (F [39477,1266022] [] S) (P (F [39445,1257835] [35549257979] S) (K 2 (P (F [39349,1239707] [606167378051,212772087201] S) (K 5 (P (F [39160,1218044] [] S) (K 4 (P (F [39004,1191337] [] S) (K 8 (P (F [38728,1172708] [] S) (P (F [38698,1167224] [] S) (C (P (F [38637,1158168] [] S) (K 2 (P (F [38547,1150991] [] S) (P (F [38517,1143892] [446597093469,196926292991] S) (K 2 (P (F [38428,1135100] [49655172005] S) (C (P (F [38369,1129873] [] S) (P (F [38340,1124686] [196030783577,116578505683] S) (C (P (F [38281,1111043] [] S) (K 5 (P (F [38106,1099268] [] S) (P (F [38078,1092641] [295381768679,491977706733] S) (K 2 (P (F [37991,1060528] [607086954801,446051370267] S) (K 16 (P (F [37514,1029496] [] S) (K 2 (P (F [37431,1020498] [] S) (K 2 (P (F [37349,1010153] [] S) (K 3 (P (F [37241,991379] [116027582611,555713307217] S) (K 8 (P (F [37001,971678] [] S) (K 4 (P (F [36869,955290] [] S) (K 6 (P (F [36687,943240] [380495450513,473003123003] S) (C (P (F [36636,939280] [] S) (P (F [36610,935347] [] S) (C (P (F [36559,928847] [] S) (K 2 (P (F [36483,919860] [] S) (K 3 (P (F [36382,912253] [711975313641,281696127491] S) (C (P (F [36332,908486] [] S) (P (F [36307,903504] [127239578331,641503662953] S) (K 2 (P (F [36232,892449] [] S) (K 5 (P (F [36084,879191] [496212693185,85719939147] S) (K 4 (P (F [35962,872077] [] S) (P (F [35938,868558] [235875600157,273309509183] S) (C (P (F [35889,865059] [] S) (P (F [35865,861582] [] S) (C (P (F [35817,855834] [] S) (K 2 (P (F [35745,845639] [] S) (K 5 (P (F [35603,832313] [] S) (K 5 (P (F [35463,821440] [] S) (K 3 (P (F [35370,810793] [666823993805,145848071119] S) (K 5 (P (F [35232,801371] [769914497865,418472524835] S) (K 2 (P (F [35164,796211] [] S) (C (P (F [35118,791104] [] S) (K 2 (P (F [35051,784036] [] S) (K 3 (P (F [34961,778047] [724757587233,614180411499] S) (C (P (F [34917,772134] [] S) (K 3 (P (F [34828,766281] [] S) (C (P (F [34784,757644] [] S) (K 6 (P (F [34631,749126] [70206212075,772268332825] S) (C (P (F [34588,744464] [] S) (K 2 (P (F [34523,740763] [] S) (P (F [34502,738007] [] S) (C (P (F [34459,733449] [] S) (K 2 (P (F [34395,729829] [] S) (P (F [34374,726241] [471053432323,107215202849] S) (K 2 (P (F [34310,719142] [71245289711] S) (K 4 (P (F [34205,706122] [] S) (K 9 (P (F [33998,695083] [13207582007,145283402077] S) (K 2 (P (F [33937,690913] [359741211009,486641225867] S) (U 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_5 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨151,1,true⟩],359,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨151,1,true⟩],1065,3⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_4,(by simp)⟩) (Q (K 3 (Q (K 2 (Q (K 2 (Q (C (Q (K 2 (Q (K 3 (Q (C (Q (K 3 (Q (K 4 (Q (Q (K 4 (Q (Q (K 2 (Q (C (Q (K 2 (Q (K 3 (Q (C (Q (Q (C (Q (K 5 (Q (K 3 (Q (C (Q (K 3 (Q (C (Q (K 2 (Q (K 5 (Q (Q (K 8 (Q (K 2 (Q (K 4 (Q (K 2 (Q (K 2 (Q (Q (K 2 (Q (K 4 (Q (K 2 (Q (K 2 (Q (Q (K 2 (Q (K 2 (Q (C (Q (Q (K 5 (Q (K 4 (Q (Q (C (Q (K 2 (Q (K 2 (Q (Q (K 5 (Q (C (Q (K 2 (Q (K 3 (Q (K 4 (Q (K 3 (Q (K 4 (Q (K 3 (Q (K 2 (Q (K 2 (Q (C (Q (K 3 (Q (K 2 (Q (C (Q (K 3 (P (F [49907,3222148] [] (L [1799,4190] [177485055,388102389])) (C (P (F [49777,3148453] [] (L [1790,4073] [216677079,297803581])) (K 6 (P (F [49333,3053643] [239972702181,174468175575] (L [1758,3880] [228067367,423096749])) (K 4 (P (F [49022,2970602] [] (L [1736,3727] [407758343,314053197])) (K 5 (P (F [48657,2919322] [] (L [1710,3608] [42277007,465047077])) (P (F [48597,2876652] [29864170365,328505874015] (L [1706,3547] [346713079,163966365])) (K 4 (P (F [48300,2834708] [] (L [1685,3452] [413844919,381005533])) (P (F [48242,2814142] [169024979065,140703876403] (L [1681,3419] [364397519,358495205])) (C (P (F [48125,2793774] [] (L [1673,3378] [452642903,286372285])) (P (F [48067,2753816] [] (L [1669,3321] [51960135,50150413])) (K 4 (P (F [47779,2676334] [] (L [1649,3189] [254723503,194903173])) (K 6 (P (F [47386,2620122] [93526702851,138223620385] (L [1622,3071] [46683895,513522845])) (C (P (F [47275,2601821] [] (L [1614,3035] [446306031,216666693])) (P (F [47220,2583732] [] (L [1611,3007] [267774743,338466813])) (C (P (F [47110,2530702] [] (L [1603,2932] [132288063,412346549])) (K 6 (P (F [46733,2478996] [335154101915,24303751337] (L [1578,2826] [407130407,307145901])) (C (P (F [46627,2462151] [] (L [1570,2794] [450774239,265816981])) (P (F [46574,2445496] [427849123141,97066478071] (L [1567,2769] [202281575,139453037])) (C (P (F [46469,2380786] [] (L [1560,2684] [45204815,497252965])) (K 9 (P (F [45953,2318065] [245509634781,333399715711] (L [1525,2555] [137312311,467613277])) (C (P (F [45852,2287797] [] (L [1519,2511] [103061727,90856853])) (K 3 (P (F [45652,2243469] [] (L [1505,2441] [206431503,185102245])) (K 4 (P (F [45406,2200372] [] (L [1489,2368] [482627647,94793397])) (K 3 (P (F [45212,2172312] [299413809255,359050388589] (L [1477,2318] [12930959,142240549])) (C (P (F [45116,2149373] [] (L [1470,2284] [393279911,154790445])) (K 2 (P (F [44972,2122308] [] (L [1461,2241] [49345511,21389549])) (K 2 (P (F [44831,2078414] [] (L [1452,2180] [188670383,511140997])) (K 6 (P (F [44505,2039885] [] (L [1431,2109] [19116719,210283909])) (C (P (F [44413,2019006] [] (L [1425,2079] [355257271,257952477])) (K 2 (P (F [44277,1994359] [] (L [1416,2041] [497356191,256807381])) (K 2 (P (F [44141,1966184] [] (L [1407,2000] [274405519,411405349])) (K 3 (P (F [43963,1938575] [500625433313,334481932203] (L [1396,1956] [51107647,40773045])) (K 2 (P (F [43830,1903991] [51232466707,43188883921] (L [1388,1909] [416949655,415157629])) (K 5 (P (F [43569,1873919] [] (L [1371,1857] [310003679,281574037])) (C (P (F [43483,1855529] [] (L [1366,1831] [456667447,330642269])) (K 2 (P (F [43354,1840990] [] (L [1358,1806] [267494615,335385405])) (P (F [43312,1819562] [18888548267,207774030937] (L [1355,1782] [312655559,310744717])) (K 4 (P (F [43101,1798425] [] (L [1342,1744] [217505839,306919941])) (P (F [43060,1784578] [4751899277] (L [1339,1727] [138353743,479069029])) (K 2 (P (F [42935,1757358] [] (L [1332,1691] [213388255,261626517])) (K 4 (P (F [42730,1737293] [] (L [1319,1656] [124239471,323812037])) (P (F [42689,1717644] [286873610477,412987476527] (L [1316,1634] [486280087,134970237])) (K 4 (P (F [42488,1698254] [] (L [1304,1600] [401766935,248147709])) (P (F [42448,1685545] [293774952297,457617572227] (L [1301,1585] [266553839,325036869])) (U 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_6 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨157,1,true⟩, ⟨1297,1,true⟩],1645,2⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (K 6 (P (L [857168] [41878178663]) (K 2 (P (L [854075] [57110171857]) (C (P (L [852026] [23480107877]) (P (L [851005] [55180486819]) (K 11 (P (L [838941] [14846517691]) (C (P (L [836964] [52498726479]) (P (L [835979] [22247369605]) (K 4 (P (L [831087] [30237891147]) (K 5 (P (L [825292] [44705899943]) (P (L [824334] [44505532829]) (K 4 (P (L [819577] [37126187235]) (K 3 (P (L [815811] [61531132011]) (K 2 (P (L [813009] [30934686773]) (K 2 (P (L [810227] [51222958279]) (K 2 (P (L [807463] [44685439793]) (K 8 (P (L [799284] [44268792223]) (K 2 (P (L [796594] [54486086409]) (C (P (L [794811] [44987371997]) (P (L [793923] [55304324891]) (K 5 (P (L [788633] [57492621047]) (K 4 (P (L [784278] [47957983093]) (K 5 (P (L [779115] [21400674417]) (K 3 (P (L [775711] [2655030585]) (K 7 (P (L [768992] [17486808393]) (K 6 (P (L [763207] [52924100451]) (K 2 (P (L [760754] [55254675629]) (C (P (L [759127] [59135882401]) (P (L [758317] [23492756991]) (C (P (L [756701] [47873095923]) (P (L [755895] [34309522537]) (K 4 (P (L [751894] [41982633999]) (K 5 (P (L [747148] [58774578699]) (K 2 (P (L [744797] [30384983765]) (K 2 (P (L [742461] [29353590631]) (K 8 (P (L [735540] [21661034477]) (P (L [734779] [44401771563]) (K 7 (P (L [728747] [30288046267]) (P (L [728000] [46549015281]) (K 10 (P (L [719882] [10827064659]) (K 2 (P (L [717700] [30766095261]) (K 3 (P (L [714810] [20181513637]) (K 2 (P (L [712658] [63217501367]) (C (P (L [711231] [49544034667]) (P (L [710519] [27994774049]) (C (P (L [709100] [54280868917]) (K 3 (P (L [706279] [50693849277]) (K 2 (P (L [704178] [30788919695]) (K 4 (P (L [700704] [32530124365]) (P (L [700013] [8227240075]) (K 4 (P (L [696580] [32056383241]) (K 6 (P (L [691830] [62397954851]) (K 4 (P (L [688477] [34535551329]) (K 2 (P (L [686480] [57958790579]) (K 5 (P (L [682522] [13891643599]) (P (L [681866] [29045785605]) (C (P (L [680559] [5363164473]) (P (L [679908] [33248490775]) (K 4 (P (L [676669] [51067010965]) (K 5 (P (L [672822] [52715674001]) (P (L [672185] [49185017327]) (K 7 (P (L [667134] [47163178239]) (P (L [666507] [25960582581]) (K 2 (P (L [664636] [7931160903]) (C (P (L [663394] [39968614523]) (P (L [662775] [18175209649]) (K 4 (P (L [659697] [475638615]) (K 3 (P (L [657255] [34241978399]) (K 8 (P (L [651825] [24713644901]) (K 11 (P (L [644724] [45230569341]) (C (P (L [643556] [11388833009]) (K 2 (P (L [641811] [10346463171]) (K 3 (P (L [639499] [14139019595]) (K 7 (P (L [634925] [4774824667]) (P (L [634358] [63384243473]) (C (P (L [633227] [56313979557]) (K 3 (P (L [630976] [35259507245]) (K 7 (P (L [626523] [54279021501]) (P (L [625971] [59727546363]) (C (P (L [624869] [63505331343]) (K 3 (P (L [622677] [8131420631]) (K 2 (P (L [621044] [57383823937]) (K 2 (P (L [619419] [48392067987]) (C (P (L [618340] [35416526567]) (K 5 (P (L [615127] [23294533155]) (P (L [614594] [52692097817]) (K 10 (P (L [608799] [40297851707]) (K 2 (P (L [607237] [32265021189]) (P (L [606718] [6720949315]) (K 2 (P (L [605167] [28857821581]) (C (P (L [604137] [36588894081]) (K 2 (P (L [602600] [23932643027]) (K 6 (P (L [599041] [47959968293]) (K 2 (P (L [597529] [50152810551]) (C (P (L [596525] [3116156395]) (P (L [596025] [55045258145]) (K 2 (P (L [594528] [30224432883]) (C (P (L [593534] [30975689799]) (K 2 (P (L [592050] [29618581425]) (K 5 (P (L [589103] [28012211405]) (K 2 (P (L [587641] [13071836191]) (K 2 (P (L [586185] [28454170761]) (K 6 (P (L [582818] [58575600547]) (C (P (L [581863] [43099977591]) (K 2 (P (L [580436] [54546480097]) (K 5 (P (L [577604] [8713197949]) (K 3 (P (L [575730] [35723960709]) (K 2 (P (L [574334] [11586206871]) (C (P (L [573406] [52465765707]) (K 12 (P (L [567450] [24861830361]) (K 8 (P (L [563398] [20041793991]) R)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_7 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨157,1,true⟩],1299,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (C (P (F [37629,1086693] [] S) (P (F [37600,1081704] [128308229323,704631535801] S) (C (P (F [37542,1068583] [] S) (K 5 (P (F [37371,1057258] [] S) (P (F [37343,1050884] [12807814645,140885961095] S) (K 2 (P (F [37258,1019998] [247534611795,563580267153] S) (K 16 (P (F [36790,990152] [] S) (K 2 (P (F [36709,981498] [] S) (K 2 (P (F [36629,971548] [] S) (K 3 (P (F [36523,953492] [66179079929,727969879219] S) (K 8 (P (F [36287,934544] [] S) (K 4 (P (F [36158,918782] [] S) (K 6 (P (F [35980,907193] [380950865523,331468734193] S) (C (P (F [35929,903384] [] S) (P (F [35904,899601] [] S) (C (P (F [35854,893350] [] S) (K 2 (P (F [35779,884706] [] S) (K 3 (P (F [35680,877390] [73651314299,25358465865] S) (C (P (F [35631,873767] [] S) (P (F [35606,868976] [530606567633,320266594299] S) (K 2 (P (F [35533,858342] [] S) (K 5 (P (F [35388,845592] [504458313731,762158497825] S) (K 4 (P (F [35268,838749] [] S) (P (F [35244,835365] [178873248791,358970251517] S) (C (P (F [35197,831999] [] S) (P (F [35173,828655] [] S) (C (P (F [35126,823127] [] S) (K 2 (P (F [35056,813322] [] S) (K 5 (P (F [34916,800505] [] S) (K 5 (P (F [34778,790048] [] S) (K 3 (P (F [34687,779807] [374760604711,801033008557] S) (K 5 (P (F [34552,770746] [326019377563,238863841705] S) (K 2 (P (F [34485,765783] [] S) (C (P (F [34441,760871] [] S) (K 2 (P (F [34374,754073] [] S) (K 3 (P (F [34287,748313] [727002789155,348424222849] S) (C (P (F [34243,742626] [] S) (K 3 (P (F [34156,736996] [] S) (C (P (F [34113,728690] [] S) (K 6 (P (F [33963,720497] [394957351937,14006098187] S) (C (P (F [33921,716014] [] S) (K 2 (P (F [33857,712453] [] S) (P (F [33836,709803] [] S) (C (P (F [33794,705419] [] S) (K 2 (P (F [33731,701938] [] S) (P (F [33711,698486] [672918186313,369197739555] S) (K 2 (P (F [33648,691659] [54423640333] S) (K 4 (P (F [33545,679137] [] S) (K 9 (P (F [33342,668519] [531315625445,452724640471] S) (K 2 (P (F [33282,664509] [686151025219,332649289953] S) (C (P (F [33242,662120] [] S) (P (F [33222,651951] [] S) (K 11 (P (F [32986,641194] [] S) (C (P (F [32947,638930] [] S) (P (F [32928,634444] [] S) (K 4 (P (F [32831,626333] [] S) (K 5 (P (F [32717,621244] [] S) (P (F [32698,616942] [3873061991,42603681901] S) (K 4 (P (F [32603,610564] [] S) (K 3 (P (F [32528,605671] [683561462321,910112370459] S) (K 2 (P (F [32472,601525] [936924089775,832125809285] S) (K 2 (P (F [32417,597421] [763990269957,798645958711] S) (K 2 (P (F [32361,589352] [] S) (K 8 (P (F [32197,581420] [] S) (K 2 (P (F [32143,578166] [412814671979,673298715801] S) (C (P (F [32107,576227] [] S) (P (F [32089,571748] [] S) (K 5 (P (F [31982,564802] [382103168661,296448676967] S) (K 4 (P (F [31893,557986] [] S) (K 5 (P (F [31788,551891] [] S) (K 3 (P (F [31719,544720] [493092492027,459360726217] S) (K 7 (P (F [31581,535939] [] S) (K 6 (P (F [31462,530197] [475495543193,184495325843] S) (K 2 (P (F [31411,527364] [868051860119,436582665853] S) (C (P (F [31378,525674] [] S) (P (F [31361,523994] [874117797933,474040355055] S) (C (P (F [31327,522321] [] S) (P (F [31311,519003] [] S) (K 4 (P (F [31228,512996] [] S) (K 5 (P (F [31129,508154] [] S) (K 2 (P (F [31080,504967] [] S) R)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_8 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨157,1,true⟩],949,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨157,1,true⟩, ⟨1297,1,true⟩],1645,2⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨157,1,true⟩],1299,3⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_6,(List.forall_mem_cons.mpr ⟨node_7,(by simp)⟩)⟩) (K 2 (P (F [43966,1998984] [] (L [1424,2097] [391038285,507469519])) (K 6 (P (F [43646,1961927] [] (L [1403,2028] [426137293,351565519])) (C (P (F [43556,1941846] [] (L [1397,1999] [291820517,500060247])) (K 2 (P (F [43422,1918141] [] (L [1389,1963] [50671261,15390783])) (K 2 (P (F [43290,1891043] [] (L [1380,1923] [168437357,226831663])) (K 3 (P (F [43114,1864489] [522978205283,376188825153] (L [1369,1881] [188640253,449063519])) (K 2 (P (F [42984,1831227] [127818220409,324182220851] (L [1361,1836] [18390789,202298679])) (K 5 (P (F [42728,1802304] [] (L [1345,1786] [304885981,101787263])) (C (P (F [42644,1784617] [] (L [1339,1761] [480947301,412482519])) (K 2 (P (F [42518,1770634] [] (L [1331,1737] [43804485,481849335])) (P (F [42476,1750025] [157952229441,75723716043] (L [1329,1714] [456754453,146361191])) (K 4 (P (F [42270,1729695] [] (L [1316,1677] [335482317,438346959])) (P (F [42229,1716377] [37780757351] (L [1313,1661] [496856749,45493359])) (K 2 (P (F [42107,1690198] [] (L [1306,1626] [182510045,381631231])) (K 4 (P (F [41906,1670900] [] (L [1293,1592] [78108941,317205263])) (P (F [41866,1652002] [154547185031,559665578189] (L [1291,1571] [388907653,484032567])) (K 4 (P (F [41668,1633353] [] (L [1279,1539] [235827589,426131127])) (P (F [41629,1621129] [205319265787,528469986761] (L [1276,1525] [184482957,403333263])) (K 2 (P (F [41512,1585336] [] (L [1269,1483] [460533173,187927111])) (K 8 (P (F [41167,1553368] [296252570499,310335876769] (L [1248,1429] [397693501,38683807])) (C (P (F [41091,1544841] [] (L [1244,1415] [528910229,398081639])) (P (F [41053,1536391] [113476637849,62362139795] (L [1241,1405] [464323525,229620983])) (C (P (F [40978,1522462] [] (L [1237,1387] [399692589,60673775])) (K 2 (P (F [40867,1505988] [] (L [1230,1365] [400419933,68674559])) (K 2 (P (F [40756,1487113] [] (L [1223,1340] [183754533,395320599])) (K 3 (P (F [40610,1468573] [494561896033,592594677291] (L [1215,1314] [374827989,329156263])) (K 2 (P (F [40501,1452964] [260035297247,423587346069] (L [1208,1293] [373447253,313968167])) (K 2 (P (F [40394,1417618] [] (L [1202,1255] [484675949,453497647])) (K 10 (P (F [40006,1388110] [] (L [1179,1206] [432319549,419570335])) (P (F [39971,1373787] [601916225725,366478247455] (L [1177,1191] [251752125,59307935])) (K 4 (P (F [39799,1352670] [] S) (K 3 (P (F [39663,1332054] [563776717039,484600795205] S) (K 4 (P (F [39494,1314099] [] S) (K 2 (P (F [39394,1300881] [] S) (K 2 (P (F [39295,1285716] [] S) (K 3 (P (F [39164,1264517] [247263696717,113997896783] S) (K 5 (P (F [38970,1247893] [241261763201,21960959883] S) (C (P (F [38906,1237689] [] S) (K 2 (P (F [38810,1225604] [] S) (K 2 (P (F [38715,1217639] [] S) (P (F [38684,1209764] [9974001201] S) (K 2 (P (F [38590,1192330] [389273935305,256088630691] S) (K 5 (P (F [38404,1171495] [] S) (K 4 (P (F [38251,1145808] [] S) (K 8 (P (F [37981,1127891] [] S) (P (F [37951,1122616] [] S) (C (P (F [37892,1113907] [] S) (K 2 (P (F [37804,1107004] [] S) (P (F [37774,1100176] [228085675991,408177226813] S) (K 2 (P (E 5 (C (P (L [1091720] [1671977907]) (P (L [1090044] [24149437993]) (C (P (L [1086708] [2691891453]) (K 5 (P (L [1076822] [44027349817]) (P (L [1075191] [29436426263]) (K 2 (P (L [1070330] [42557042049]) (K 16 (P (L [1043591] [25281892863]) (K 2 (P (L [1039011] [16702829417]) (K 2 (P (L [1034470] [63722839931]) (K 3 (P (L [1028478] [61918065539]) (K 8 (P (L [1015245] [50744118409]) (K 4 (P (L [1008040] [39581041711]) (K 6 (P (L [998122] [37663535841]) (C (P (L [995324] [42308662261]) (P (L [993931] [16425696051]) (C (P (L [991157] [9863826055]) (K 2 (P (L [987024] [5111614449]) (K 3 (P (L [981567] [50342586041]) (C (P (L [978861] [33454687757]) (P (L [977514] [6867017035]) (K 2 (P (L [973494] [54005177621]) (K 5 (P (L [965552] [19565329681]) (K 4 (P (L [959033] [60716918455]) (P (L [957739] [44376703789]) (C (P (L [955163] [61332118305]) (P (L [953880] [34920303487]) (C (P (L [951325] [62456413811]) (K 2 (P (L [947517] [39679178429]) (K 5 (P (L [939992] [32253221369]) (K 5 (P (L [932585] [3821857365]) (K 3 (P (L [927712] [63078442461]) (K 5 (P (L [920497] [58981849881]) (K 2 (P (L [916932] [21428991403]) (C (P (L [914570] [22691612095]) (K 2 (P (L [911050] [56612521769]) (K 3 (P (L [906399] [531068529]) (C (P (L [904091] [18157084165]) (K 3 (P (L [899511] [7372140941]) (C (P (L [897238] [43472233345]) (K 6 (P (L [889372] [9932155739]) (C (P (L [887150] [49015476719]) (K 2 (P (L [883838] [1154615641]) (P (L [882739] [19636188983]) (C (P (L [880550] [7375344875]) (K 2 (P (L [877287] [19198879925]) (P (L [876205] [48923624691]) (K 2 (P (L [872973] [33923842109]) (K 4 (P (L [867641] [41178699651]) (K 3 (U 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) S) (U 1)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_9 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨157,1,true⟩],251,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨157,1,true⟩],949,3⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_8,(by simp)⟩) (Q (K 2 (Q (K 2 (Q (K 2 (Q (Q (K 2 (Q (C (Q (Q (K 4 (Q (K 6 (Q (C (Q (Q (C (Q (K 6 (Q (K 2 (Q (K 4 (Q (Q (C (Q (K 2 (Q (K 3 (Q (K 2 (Q (K 2 (Q (C (Q (K 2 (Q (K 3 (Q (C (Q (K 3 (Q (K 4 (Q (Q (K 4 (Q (Q (K 2 (Q (C (Q (K 2 (Q (K 3 (Q (C (Q (Q (C (Q (K 5 (Q (K 3 (Q (C (Q (K 3 (Q (C (Q (K 2 (Q (K 5 (Q (Q (K 8 (Q (K 2 (Q (K 4 (Q (K 2 (Q (K 2 (Q (Q (K 2 (Q (K 4 (Q (K 2 (Q (K 2 (Q (Q (K 2 (Q (K 2 (Q (C (Q (Q (K 5 (Q (K 4 (P (F [53608,4469508] [] V) (P (F [53525,4428059] [58690764607,296554862005] (L [2110,6886] [123307157,272392551])) (C (P (F [53359,4360248] [] (L [2097,6739] [54430541,56742863])) (K 2 (P (F [53113,4280851] [] (L [2078,6555] [506490357,151463047])) (K 2 (P (F [52871,4229040] [] (L [2059,6417] [274248885,306772295])) (P (F [52791,4141066] [203291269641,83407420515] (L [2053,6264] [302631333,76986135])) (K 5 (P (F [52318,4043197] [318048061213,210798601535] (L [2016,6007] [523318909,336577119])) (C (P (F [52163,3984000] [] (L [2004,5884] [246050821,538586679])) (K 2 (P (F [51934,3903282] [] (L [1987,5714] [195217957,521418263])) (K 3 (P (F [51632,3803055] [160144833103,261356296549] (L [1964,5503] [518049653,278615303])) (K 4 (P (F [51263,3706504] [] (L [1936,5287] [340375701,492174183])) (K 3 (P (F [50973,3613712] [] (L [1914,5096] [123779525,277588599])) (K 4 (P (F [50617,3524239] [] (L [1887,4901] [326948701,344477183])) (K 3 (P (F [50338,3456928] [160144041483,183300584057] (L [1866,4755] [476739565,366197423])) (K 2 (P (F [50131,3400793] [367730473953,66805947563] (L [1851,4639] [174116693,289304359])) (K 2 (P (F [49927,3355022] [] (L [1836,4539] [296890325,13835047])) (C (P (F [49793,3301413] [] (L [1826,4443] [518773389,286576399])) (K 3 (P (F [49527,3240357] [389490589331,208608460881] (L [1807,4314] [207578653,115392831])) (K 2 (P (F [49330,3197777] [391171871273,194582976963] (L [1792,4224] [134408933,394512087])) (C (P (F [49200,3147876] [] (L [1783,4136] [112168653,149869007])) (K 3 (P (F [48944,3099009] [] (L [1764,4029] [317835197,244228639])) (C (P (F [48817,3028129] [] (L [1755,3917] [458308421,163454839])) (K 6 (P (F [48381,2936944] [33905553519,372961088709] (L [1724,3731] [410838453,183278279])) (K 4 (P (F [48076,2857076] [] (L [1702,3584] [332614101,406796583])) (K 5 (P (F [47718,2807755] [] (L [1677,3470] [105422573,75662127])) (P (F [47659,2766716] [305101671223,275429671261] (L [1673,3411] [294003109,524068759])) (K 4 (P (F [47368,2726375] [] (L [1653,3320] [509984869,189902679])) (P (F [47311,2706595] [277321657643,370924407001] (L [1649,3288] [515433517,249837807])) (C (P (F [47196,2687006] [] (L [1641,3249] [541357125,534997495])) (P (F [47139,2648574] [] (L [1637,3194] [166736917,208126823])) (K 4 (P (F [46857,2574054] [] (L [1617,3068] [491667149,530400847])) (K 6 (P (F [46471,2519990] [240682096969,333192580899] (L [1591,2954] [502642085,109132055])) (C (P (F [46363,2502388] [] (L [1583,2919] [151108493,36214159])) (P (F [46309,2484990] [] (L [1580,2892] [189546373,459030839])) (C (P (F [46201,2433987] [] (L [1572,2820] [395497853,14531679])) (K 6 (P (F [45831,2384257] [279604464913,220429526459] (L [1547,2718] [309549109,153081671])) (C (P (F [45727,2368056] [] (L [1540,2687] [30122205,331344255])) (P (F [45675,2352038] [368619438223,221838702117] (L [1537,2663] [257258485,119877895])) (C (P (F [45572,2289801] [] (L [1530,2581] [283644461,410123631])) (K 9 (P (F [45067,2229477] [225493321559,19777917629] (L [1496,2458] [263553637,189124567])) (C (P (F [44968,2200365] [] (L [1489,2415] [356376413,126188927])) (K 3 (P (F [44772,2157732] [] (L [1476,2347] [89252333,439782575])) (K 4 (P (F [44530,2116281] [] (L [1460,2278] [322556285,296160607])) (K 3 (P (F [44339,2089293] [93026428277,6511677959] (L [1448,2229] [37388653,411275183])) (C (P (F [44245,2067231] [] (L [1442,2196] [286789045,444714055])) (K 2 (P (F [44105,2041201] [] (L [1433,2155] [31640821,348049031])) (U 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_10 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨163,1,true⟩, ⟨1033,1,true⟩],1551,2⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (C (P (L [1106035] [50124685641]) (K 2 (P (L [1101778] [8413082511]) (K 3 (P (L [1096153] [51026751239]) (C (P (L [1093362] [20668892115]) (K 3 (P (L [1087823] [10717861899]) (C (P (L [1085074] [32371421815]) (K 6 (P (L [1075562] [7947989453]) (C (P (L [1072875] [8985112473]) (K 2 (P (L [1068869] [5167223519]) (P (L [1067540] [32571389713]) (C (P (L [1064893] [49964974525]) (K 2 (P (L [1060946] [2450524579]) (P (L [1059637] [32623876981]) (K 2 (P (L [1055730] [14432009435]) (K 4 (P (L [1049280] [26910201957]) (K 9 (P (L [1036616] [8649537121]) (K 2 (P (L [1032876] [41244303271]) (C (P (L [1030397] [7201843059]) (P (L [1029162] [4246519365]) (K 11 (P (L [1014573] [25770197357]) (C (P (L [1012182] [10440032313]) (P (L [1010990] [51357647699]) (K 4 (P (L [1005074] [42609620317]) (K 5 (P (L [998066] [46798734369]) (P (L [996908] [29464899707]) (K 4 (P (L [991155] [34421355013]) (K 3 (P (L [986601] [52427156797]) (K 2 (P (L [983212] [52398448931]) (K 2 (P (L [979847] [45642784513]) (K 2 (P (L [976505] [16656001095]) (K 8 (P (L [966613] [29343250281]) (K 2 (P (L [963361] [32655295919]) (C (P (L [961204] [20893105211]) (P (L [960130] [39521832717]) (K 5 (P (L [953732] [51502708305]) (K 4 (P (L [948466] [4439159523]) (K 5 (P (L [942223] [9979524615]) (K 3 (P (L [938106] [41965525759]) (K 7 (P (L [929979] [45581745519]) (K 6 (P (L [922983] [14833788293]) (K 2 (P (L [920017] [44300367595]) (C (P (L [918050] [42848983127]) (P (L [917070] [43734946825]) (C (P (L [915116] [21891638389]) (P (L [914142] [3856352847]) (K 4 (P (L [909302] [588548473]) (K 5 (P (L [903562] [8763331741]) (K 2 (P (L [900719] [14475972739]) (K 2 (P (L [897894] [15840389473]) (K 8 (P (L [889525] [27632958635]) (P (L [888604] [31872138877]) (K 7 (P (L [881309] [8384710765]) (P (L [880406] [48871142279]) (K 10 (P (L [870589] [7961082901]) (K 2 (P (L [867949] [25466320251]) (K 3 (P (L [864455] [4099185715]) (K 2 (P (L [861852] [39828006289]) (C (P (L [860126] [18034014781]) (P (L [859266] [26507788247]) (C (P (L [857550] [1030277155]) (K 3 (P (L [854138] [47255249243]) (K 2 (P (L [851597] [42369188601]) (K 4 (P (L [847396] [25645934667]) (P (L [846561] [39564421661]) (K 4 (P (L [842409] [42975388847]) (K 6 (P (L [836664] [48168873157]) (K 4 (P (L [832609] [17790302615]) (K 2 (P (L [830194] [48665387445]) (K 5 (P (L [825407] [47063344313]) (P (L [824614] [43184651219]) (C (P (L [823034] [2661169663]) (P (L [822246] [23543111729]) (K 4 (P (L [818329] [23657693635]) (K 5 (P (L [813677] [2706066919]) (P (L [812907] [25653268377]) (K 7 (P (L [806797] [15177164553]) (P (L [806040] [43949025187]) (K 2 (P (L [803777] [10765063553]) (C (P (L [802275] [7583389613]) (P (L [801527] [40346902727]) (K 4 (P (L [797804] [25140209]) (K 3 (P (L [794850] [15197132777]) (K 8 (P (L [788284] [39049324915]) (K 11 (P (L [779697] [21364629147]) (C (P (L [778284] [16461812359]) (K 2 (P (L [776173] [37613017125]) (K 3 (P (L [773378] [8572168541]) (K 7 (P (L [767846] [22174616397]) (P (L [767160] [25485032295]) (C (P (L [765792] [19521886003]) (K 3 (P (L [763071] [4299716459]) (K 7 (P (L [757685] [38676532827]) (P (L [757017] [51950355245]) (C (P (L [755685] [814833657]) (K 3 (P (L [753035] [20842707825]) (K 2 (P (L [751059] [42407932855]) (K 2 (P (L [749094] [2468218581]) (C (P (L [747789] [49912734177]) (K 5 (P (L [743903] [5726184389]) (P (L [743259] [46955963423]) (K 10 (P (L [736250] [7616638189]) (K 2 (P (L [734362] [24892857043]) (P (L [733734] [339374501]) (K 2 (P (L [731858] [3673208587]) (C (P (L [730613] [22089080183]) (K 2 (P (L [728753] [51805651605]) (K 6 (P (L [724450] [29575223987]) (K 2 (P (L [722622] [43516429841]) (C (P (L [721408] [20877942461]) (P (L [720802] [4105927767]) (K 2 (P (L [718992] [2280492661]) (C (P (L [717790] [21325713537]) (K 2 (P (L [715995] [10118428615]) (K 5 (P (L [712431] [25487431883]) (K 2 (P (L [710663] [10283745513]) R)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_11 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨163,1,true⟩],1065,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (K 2 (P (F [40740,1526980] [] (L [1246,1428] [297234059,456699129])) (K 8 (P (F [40402,1496189] [545823460797,495322650399] (L [1225,1376] [124327171,242448673])) (C (P (F [40328,1487975] [] (L [1220,1363] [414023083,53653081])) (P (F [40291,1479837] [24666165543,271327820973] (L [1218,1353] [514112891,29490761])) (C (P (F [40217,1466420] [] (L [1214,1336] [92159763,451182289])) (K 2 (P (F [40108,1450553] [] (L [1207,1315] [255454051,559694145])) (K 2 (P (F [39999,1432372] [] (L [1201,1291] [425826715,183493033])) (K 3 (P (F [39856,1414515] [559176839007,490314532629] (L [1192,1266] [413474795,47621913])) (K 2 (P (F [39749,1399481] [106123156577,535020305451] (L [1186,1246] [560890987,544049817])) (K 2 (P (F [39643,1365436] [] (L [1179,1209] [77418323,289026449])) (K 10 (P (F [39262,1337014] [] S) (P (F [39228,1323219] [309603036163,159575047713] S) (K 4 (P (F [39059,1302879] [] S) (K 3 (P (F [38926,1283021] [615341238609,175373405819] S) (K 4 (P (F [38761,1265727] [] S) (K 2 (P (F [38662,1252995] [] S) (K 2 (P (F [38565,1238389] [] S) (K 3 (P (F [38436,1217971] [295988844147,551016185585] S) (K 5 (P (F [38246,1201958] [229723903807,478064413109] S) (C (P (F [38183,1192130] [] S) (K 2 (P (F [38089,1180490] [] S) (K 2 (P (F [37996,1172818] [] S) (P (F [37965,1165233] [34176652175] S) (K 2 (P (F [37873,1148440] [464830159095,237855898781] S) (K 5 (P (F [37691,1128372] [] S) (K 4 (P (F [37541,1103631] [] S) (K 8 (P (F [37275,1086373] [] S) (P (F [37246,1081293] [] S) (C (P (F [37188,1072904] [] S) (K 2 (P (F [37101,1066256] [] S) (P (F [37072,1059679] [457440537705,670763708547] S) (K 2 (P (F [36987,1051534] [3137633425] S) (C (P (F [36930,1046692] [] S) (P (F [36901,1041887] [] S) (C (P (F [36845,1029248] [] S) (K 5 (P (F [36677,1018340] [] S) (P (F [36649,1012201] [355431076043,191120399033] S) (K 2 (P (F [36566,982452] [531427309549,616002238255] S) (K 16 (P (F [36106,953705] [] S) (K 2 (P (F [36027,945369] [] S) (K 2 (P (F [35948,935786] [] S) (K 3 (P (F [35844,918394] [204626897607,695938286221] S) (K 8 (P (F [35613,900144] [] S) (K 4 (P (F [35486,884962] [] S) (K 6 (P (F [35311,873799] [482545020621,501353538255] S) (C (P (F [35262,870130] [] S) (P (F [35237,866487] [] S) (C (P (F [35188,860466] [] S) (K 2 (P (F [35114,852140] [] S) (K 3 (P (F [35017,845093] [673821396165,80556602487] S) (C (P (F [34969,841603] [] S) (P (F [34945,836989] [645773767663,559637834565] S) (K 2 (P (F [34873,826747] [] S) (K 5 (P (F [34730,814466] [396362156349,219430954399] S) (K 4 (P (F [34613,807875] [] S) (P (F [34589,804616] [792907198505,373364640195] S) (C (P (F [34543,801373] [] S) (P (F [34520,798153] [] S) (C (P (F [34473,792828] [] S) (K 2 (P (F [34404,783383] [] S) (K 5 (P (F [34267,771039] [] S) (K 5 (P (F [34132,760966] [] S) (K 3 (P (F [34043,751103] [763848639513,645549500691] S) (K 5 (P (F [33910,742375] [658254691749,291873924631] S) (K 2 (P (F [33845,737594] [] S) (C (P (F [33801,732863] [] S) (K 2 (P (F [33736,726316] [] S) (K 3 (P (F [33650,720768] [814878981149,142491161919] S) (C (P (F [33607,715290] [] S) (K 3 (P (F [33521,709868] [] S) (C (P (F [33479,701867] [] S) (K 6 (P (F [33332,693976] [472363245247,701020616757] S) (C (P (F [33290,689657] [] S) (K 2 (P (F [33228,686228] [] S) (P (F [33207,683676] [] S) (C (P (F [33166,679453] [] S) (K 2 (P (F [33105,676099] [] S) (P (F [33084,672775] [62391592567,686307518237] S) (K 2 (P (F [33023,666199] [41656048051] S) (K 4 (P (F [32922,654138] [] S) (K 9 (P (F [32723,643911] [110074151643,278066145641] S) (K 2 (P (F [32664,640048] [388727117565,531498400991] S) R))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_12 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨163,1,true⟩],831,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨163,1,true⟩, ⟨1033,1,true⟩],1551,2⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨163,1,true⟩],1065,3⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_10,(List.forall_mem_cons.mpr ⟨node_11,(by simp)⟩)⟩) (K 4 (P (F [45987,2479304] [] (L [1587,2955] [340690803,372148209])) (K 6 (P (F [45608,2427230] [135382545783,47890587165] (L [1561,2845] [81548955,334463401])) (C (P (F [45501,2410276] [] (L [1554,2812] [21422771,235650481])) (P (F [45448,2393518] [] (L [1550,2786] [323570747,183827593])) (C (P (F [45343,2344392] [] (L [1543,2716] [433004995,262454113])) (K 6 (P (F [44980,2296493] [408263191727,45426637189] (L [1518,2618] [221761291,189073785])) (C (P (F [44877,2280889] [] (L [1511,2588] [203350243,549127361])) (P (F [44827,2265460] [245660366257,215682069147] (L [1508,2565] [348931147,462791993])) (C (P (F [44725,2205514] [] (L [1501,2486] [240289171,392880465])) (K 9 (P (F [44229,2147410] [418906138857,10603777539] (L [1468,2367] [92184539,451454825])) (C (P (F [44132,2119370] [] (L [1462,2326] [7674595,84420545])) (K 3 (P (F [43940,2078306] [] (L [1449,2261] [24052563,264578193])) (K 4 (P (F [43703,2038381] [] (L [1433,2194] [384382659,290183521])) (K 3 (P (F [43516,2012387] [241680764747,20011174457] (L [1421,2147] [95822291,491470097])) (C (P (F [43423,1991137] [] (L [1415,2115] [509368971,539882745])) (K 2 (P (F [43285,1966065] [] (L [1406,2076] [437991627,317307065])) (K 2 (P (F [43149,1925401] [] (L [1397,2020] [532040563,226695153])) (K 6 (P (F [42835,1889709] [] (L [1377,1954] [257201523,16341233])) (C (P (F [42747,1870367] [] (L [1371,1926] [320601179,151162345])) (K 2 (P (F [42616,1847535] [] (L [1363,1891] [528337571,185962241])) (K 2 (P (F [42485,1821434] [] (L [1355,1852] [464485587,46165521])) (K 3 (P (F [42313,1795857] [185024594653,361047031679] (L [1344,1812] [411507907,25986145])) (K 2 (P (F [42186,1763820] [299495744839,487203424269] (L [1336,1769] [304346811,534939401])) (K 5 (P (F [41934,1735961] [] (L [1320,1720] [413198819,44586177])) (C (P (F [41851,1718925] [] (L [1314,1696] [221857499,190132073])) (K 2 (P (F [41728,1705457] [] (L [1307,1673] [52588283,15896009])) (P (F [41687,1685607] [81763873151,324450848373] (L [1304,1650] [163283755,108395993])) (K 4 (P (F [41484,1666026] [] (L [1291,1615] [461525235,13601649])) (P (E 5 (K 2 (Q (K 4 (Q (Q (K 4 (Q (Q (K 2 (Q (K 8 (Q (C (Q (Q (C (Q (K 2 (Q (K 2 (Q (K 3 (Q (K 2 (Q (K 2 (Q (K 10 (Q (Q (K 4 (Q (K 3 (Q (K 4 (Q (K 2 (Q (K 2 (Q (K 3 (Q (K 5 (P (L [1416053] [27204987725]) (C (P (L [1411399] [16078559513]) (K 2 (P (L [1404474] [17210388063]) (K 2 (P (L [1397618] [49311704893]) (P (L [1395347] [6874390231]) (K 2 (P (L [1388579] [43349760245]) (K 5 (P (L [1375238] [12956889593]) (K 4 (P (L [1364315] [42424245579]) (K 8 (P (L [1345084] [40252628749]) (P (L [1342981] [31465592103]) (C (P (L [1338794] [21928683251]) (K 2 (P (L [1332562] [34626612305]) (P (L [1330497] [37522239787]) (K 2 (P (L [1324343] [41018193481]) (C (P (L [1320271] [19999399093]) (P (L [1318244] [35877962895]) (C (P (L [1314210] [31722096155]) (K 5 (P (L [1302253] [32997103871]) (P (L [1300282] [21738231089]) (K 2 (P (L [1294403] [28215330167]) (K 16 (P (L [1262066] [30074914825]) (K 2 (P (L [1256527] [3018321487]) (K 2 (P (L [1251036] [49570615981]) (K 3 (P (L [1243789] [18534512485]) (K 8 (P (L [1227786] [25251222831]) (K 4 (P (L [1219072] [37232255577]) (K 6 (P (L [1207078] [28095630359]) (C (P (L [1203695] [33464432227]) (P (L [1202010] [13101115445]) (C (P (L [1198655] [13691897409]) (K 2 (P (L [1193657] [20800896903]) (K 3 (P (L [1187057] [2632172159]) (C (P (L [1183785] [20956877451]) (P (L [1182156] [3567575133]) (K 2 (P (L [1177294] [38420992579]) (K 5 (P (L [1167690] [21462837863]) (K 4 (P (L [1159806] [48776595857]) (P (L [1158242] [45786789995]) (C (P (L [1155126] [30122629079]) (P (L [1153574] [41269441417]) (C (P (L [1150484] [18738013685]) (K 2 (P (L [1145879] [49496180571]) (K 5 (P (L [1136778] [22364580415]) (K 5 (P (L [1127821] [21632808963]) (K 3 (P (L [1121928] [12711850299]) (K 5 (P (L [1113203] [44314807583]) (K 2 (P (L [1108891] [4097541629]) (U 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (L [1289,1600] [497381779,408023633])) (K 2 (P (F [41324,1627982] [] (L [1282,1566] [227815139,255666113])) (K 4 (P (F [41127,1609394] [] (L [1269,1534] [19464499,214109489])) (P (F [41088,1591192] [343861695161,231504590323] (L [1267,1513] [371603643,149614345])) (K 4 (P (F [40894,1573229] [] (L [1255,1482] [406029371,528297353])) (P (F [40855,1561456] [421456447813,445961551351] (L [1253,1468] [478509491,200428465])) (U 1))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_13 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨181,1,true⟩, ⟨787,1,true⟩],903,2⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (K 2 (P (L [2238555] [200149775061,233787254567]) (C (P (L [2228726] [57243724649,137715903363]) (K 3 (P (L [2209324] [149356898673,167030682075]) (K 4 (P (L [2185543] [113857078087,268497723405]) (K 3 (P (L [2166883] [473064313807,284056774117]) (C (P (L [2157672] [114496371747,275529953665]) (K 2 (P (L [2144001] [453003458365,63387364255]) (K 2 (P (L [2130503] [48009955167,36144439061]) (K 6 (P (L [2099658] [181625920545,30024854891]) (C (P (L [2091008] [51679889685,76513718759]) (K 2 (P (L [2078167] [307667750647,432554850461]) (K 2 (P (L [2065482] [379359366577,237232490139]) (K 3 (P (L [2048808] [241763596345,199574220915]) (K 2 (P (L [2036478] [104117718427,161364767145]) (K 5 (P (L [2012259] [306686584343,421762021117]) (C (P (L [2004313] [159294450347,276343750489]) (K 2 (P (L [1992511] [22209155141,244300706551]) (P (L [1988608] [212976783475,374884347121]) (K 4 (P (L [1969320] [339270513249,288220171307]) (P (L [1965507] [471963328303,271945933573]) (K 2 (P (L [1954157] [347548696553,379280187651]) (K 4 (P (L [1935528] [407079518399,50189092405]) (P (L [1931845] [211110353509,354353617495]) (K 4 (P (L [1913637] [187327637467,92743741033]) (P (L [1910037] [466974119809,217064640139]) (K 2 (P (L [1899316] [366328278691,93890523393]) (K 8 (P (L [1867865] [392848587673,385613922195]) (C (P (L [1861016] [76207912397,346321968591]) (P (L [1857611] [213800679931,383947208137]) (C (P (L [1850838] [479857209199,358778623429]) (K 2 (P (L [1840770] [152095035433,197150186435]) (K 2 (P (L [1830811] [2662332171,29285653881]) (K 3 (P (L [1817698] [488001818323,448369323793]) (K 2 (P (L [1807987] [410920720877,92442319663]) (K 2 (P (L [1798378] [438803861135,399156862501]) (K 10 (P (L [1764004] [158574957529,268429329491]) (P (L [1760944] [150619605287,180920454829]) (K 4 (P (L [1745803] [51185304533,71073282087]) (K 3 (P (L [1733876] [31509919773,346609117503]) (K 4 (P (L [1719195] [14580451603,160384967633]) (K 2 (P (L [1710505] [416533807149,154186268655]) (K 2 (P (L [1701902] [90723429071,14027584229]) (K 3 (P (L [1690565] [124527990487,385877759805]) (K 5 (P (L [1673841] [392599275827,382871491889]) (C (P (L [1668339] [411925341031,103493141357]) (K 2 (P (L [1660154] [218428264737,434850641003]) (K 2 (P (L [1652050] [484760319811,412712840161]) (P (L [1649365] [369673780393,130691042115]) (K 2 (P (L [1641365] [12727257995,139999837945]) (K 5 (P (L [1625596] [173704828551,434857910733]) (K 4 (P (L [1612684] [418503036981,175847796807]) (K 8 (P (L [1589952] [169510858099,388724235761]) (P (L [1587466] [477733659225,335419573715]) (C (P (L [1582517] [454004190349,74395416079]) (K 2 (P (L [1575150] [396549605423,426325117445]) (P (L [1572710] [210733864021,350212233127]) (K 2 (P (L [1565435] [249965856311,289799080541]) (C (P (L [1560622] [226130550731,27610719161]) (P (L [1558226] [434576000753,352650398299]) (C (P (L [1553457] [198367503205,214182264151]) (K 5 (P (L [1539324] [38790828673,426699115403]) (P (L [1536994] [141892071759,84917586021]) (K 2 (P (L [1530044] [385935472137,309569651299]) (K 16 (P (L [1491821] [467023955575,217612833565]) (K 2 (P (L [1485273] [207655142705,316346298651]) (K 2 (P (L [1478783] [398445660115,447181719057]) (K 3 (P (L [1470216] [136796033307,28861163049]) (K 8 (P (L [1451300] [448360398417,12313704827]) (K 4 (P (L [1441000] [184705647143,63901847469]) (K 6 (P (L [1426823] [462579055977,168718937987]) (C (P (L [1422823] [157898203933,260985039935]) (P (L [1420832] [148726133835,160092268857]) (C (P (L [1416866] [90634692159,13051478197]) (K 2 (P (L [1410958] [440341725689,416073372595]) (K 3 (P (L [1403157] [42499218689,467491405579]) (C (P (L [1399289] [467553800437,223441127047]) (P (L [1397363] [64331795491,215684682625]) (K 2 (P (L [1391617] [412725139773,112290927519]) (K 5 (P (L [1380264] [426414818073,262877388819]) (K 4 (P (L [1370944] [364074578159,69099817541]) (P (L [1369096] [394435065109,403065173991]) (C (P (L [1365413] [107855647657,202481988675]) (P (L [1363579] [300003369719,348246660253]) (C (P (L [1359925] [42178342027,463961762297]) (K 2 (P (L [1354482] [120448242725,341000534423]) (K 5 (P (L [1343725] [472755800385,280663126475]) (K 5 (P (L [1333138] [455463874941,90451946591]) (K 3 (P (L [1326172] [203084688965,266071307511]) (K 5 (P (L [1315858] [212664573025,371450032171]) (K 2 (P (L [1310761] [101950627971,137526772129]) (C (P (L [1307385] [366202417463,92506049885]) (K 2 (P (L [1302353] [4733939697,52073336667]) (K 3 (P (L [1295704] [156663244921,247400490803]) (C (P (L [1292405] [392069383085,377042671727]) (K 3 (P (L [1285857] [156718913909,248012849671]) (C (P (L [1282608] [74276934409,325081210723]) (K 6 (P (L [1271364] [304975675059,402942018993]) (C (P (L [1268188] [401008837863,475376674285]) (K 2 (P (L [1263453] [235727341729,133175420139]) (P (L [1261882] [320435131759,81030974917]) (C (P (L [1258753] [268400493251,615019105]) (K 2 (P (L [1254088] [311770781661,477688191615]) (P (L [1252541] [329899299595,185136821113]) (K 2 (P (L [1247922] [436026037925,368600807191]) (K 4 (P (L [1240299] [223293085723,488363671849]) (K 9 (P (L [1225328] [424568969759,242573057365]) (K 2 (P (L [1220907] [291984520665,260039320659]) (C (P (L [1217978] [131328848909,460687202447]) (P (L [1216518] [201325870139,246724300425]) (K 11 (P (L [1199273] [423967968019,235962038225]) (C (P (L [1196446] [406734075463,46389220109]) (P (L [1195037] [149993314349,174031254511]) (K 4 (P (L [1188045] [3742704419,41169748609]) (K 5 (P (L [1179761] [437652094559,386487430165]) (P (L [1178392] [285955333,3145508663]) (K 4 (P (L [1171592] [398568777339,448536008521]) (K 3 (P (L [1166208] [217584054083,425564323809]) (K 2 (P (L [1162203] [240491645021,185582756351]) (K 2 (P (L [1158225] [482423666559,387009654389]) (K 2 (P (L [1154274] [301220644665,361636684659]) R)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_14 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨181,1,true⟩],731,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨181,1,true⟩, ⟨787,1,true⟩],903,2⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_13,(by simp)⟩) (C (P (F [46689,2949859] [375393101865,5058590403] (L [1724,4024] [431217725,373146911])) (K 2 (P (F [46499,2910157] [] (L [1710,3937] [569816893,24774303])) (C (P (F [46374,2863657] [] (L [1701,3854] [478527669,269235143])) (K 3 (P (F [46126,2810696] [134241303275,68185817113] (L [1683,3742] [394061893,588753911])) (K 2 (P (F [45943,2773762] [142493461681,147721778843] (L [1669,3664] [390293453,547301071])) (C (P (F [45822,2730478] [] (L [1661,3588] [451700341,598455687])) (K 3 (P (F [45583,2688091] [] (L [1643,3495] [250181733,254714455])) (C (P (F [45465,2626609] [] (L [1635,3397] [190770477,225511791])) (K 6 (P (E 5 (K 4 (Q (K 5 (Q (Q (K 4 (Q (Q (C (Q (Q (K 4 (Q (K 6 (Q (C (Q (Q (C (Q (K 6 (Q (C (Q (Q (C (P (L [2289029] [460351456849,144215347579]) (K 7 (U 0))))))))))))))))))))))))))))) (L [1606,3236] [146107677,358542143])) (K 4 (P (F [44776,2478237] [] (L [1586,3109] [576545085,98784415])) (K 5 (P (F [44442,2435456] [] (L [1562,3010] [304655381,229603431])) (P (F [44387,2399859] [282035919791,60702465157] (L [1558,2959] [534828557,264223759])) (K 4 (P (F [44116,2364867] [] (L [1539,2880] [274143437,518293199])) (P (F [44063,2347710] [420077667395,505329307361] (L [1535,2852] [62853205,67064103])) (C (P (F [43956,2330718] [] (L [1528,2818] [463889325,108213359])) (P (F [43903,2297382] [] (L [1524,2771] [609220733,458216543])) (K 4 (P (F [43640,2232743] [] (L [1506,2661] [296424181,139060231])) (K 6 (P (F [43281,2185848] [134705333969,415418146043] (L [1481,2562] [89851661,364047119])) (C (P (F [43180,2170580] [] (L [1475,2532] [517164853,69923015])) (P (F [43129,2155489] [] (L [1471,2509] [90765165,374095663])) (C (P (F [43029,2111248] [] (L [1464,2446] [590078245,247649175])) (K 6 (P (F [42684,2068113] [177134748121,304020314963] (L [1441,2358] [416254749,208554175])) (C (P (F [42587,2054060] [] (L [1434,2331] [163417349,548948535])) (P (F [42539,2040165] [5107514311,56182657421] (L [1431,2310] [602530653,384625663])) (C (P (F [42443,1986181] [] (L [1425,2239] [518641621,86167463])) (K 9 (P (F [41973,1933856] [346271599311,407685956325] (L [1393,2132] [580017741,136983631])) (C (P (F [41880,1908604] [] (L [1387,2095] [506224261,573897655])) (K 3 (P (F [41698,1871623] [] (L [1375,2036] [124798101,124136807])) (K 4 (P (F [41473,1835669] [] (L [1360,1975] [272660389,501979671])) (K 3 (P (F [41295,1812260] [161257251165,16990041087] (L [1349,1934] [492588821,423907815])) (C (P (F [41207,1793123] [] (L [1343,1905] [436956445,436272831])) (K 2 (P (F [41077,1770544] [] (L [1334,1869] [343604829,33726207])) (K 2 (P (F [40947,1733925] [] (L [1326,1819] [172863989,28540423])) (K 6 (P (F [40650,1701782] [] (L [1307,1759] [392564981,572287879])) (C (P (F [40566,1684364] [] (L [1301,1734] [489989837,395318991])) (K 2 (P (F [40441,1663802] [] (L [1293,1702] [622712645,606627575])) (K 2 (P (F [40317,1640297] [] (L [1285,1668] [43647893,480126823])) (K 3 (P (F [40154,1617264] [22311601467,245427616137] (L [1275,1631] [343179685,29049623])) (K 2 (P (F [40033,1588413] [418037016193,236899610251] (L [1267,1593] [96802029,440501167])) (K 5 (P (F [39795,1563324] [] (L [1252,1549] [312256389,313214519])) (C (P (F [39716,1547982] [] (L [1247,1528] [548930509,419345231])) (K 2 (P (F [39599,1535853] [] (L [1240,1507] [424695469,301402095])) (P (F [39560,1517977] [398297170057,552931566563] (L [1238,1486] [383378685,471238623])) (K 4 (P (F [39368,1500343] [] (L [1226,1455] [100491637,481086855])) (P (F [39330,1488791] [41618085471] (L [1223,1441] [368925909,312258087])) (K 2 (P (F [39216,1466083] [] (L [1216,1411] [123286277,107506743])) (K 4 (P (F [39028,1449344] [] (L [1205,1381] [47548981,523038791])) (P (F [38991,1432952] [191794156159,139378162037] (L [1202,1363] [536526701,282903343])) (K 4 (P (F [38807,1416775] [] (L [1191,1335] [533377133,248258095])) (P (F [38771,1406173] [75656060819,167938963281] (L [1189,1322] [578029365,115111495])) (K 2 (P (F [38662,1375126] [] (L [1182,1286] [369182493,315080511])) (K 8 (P (F [38340,1347396] [462509826907,332778202345] (L [1162,1239] [65947365,101099863])) (C (P (F [38270,1340000] [] (L [1158,1228] [544404221,369556063])) (P (F [38235,1332671] [5335999393,58695993323] (L [1156,1219] [19733165,217064815])) (C (P (F [38165,1320589] [] (L [1152,1203] [214105557,482197671])) (K 2 (P (F [38061,1306299] [] (L [1146,1184] [332997765,541369655])) (K 2 (P (F [37958,1289926] [] (L [1139,1163] [212265741,461959695])) (K 3 (P (F [37822,1273845] [167349224617,444859374915] (L [1131,1140] [578517053,120476063])) (K 2 (P (F [37721,1260306] [313405739415,640515234173] S) (K 2 (P (F [37620,1229647] [] S) (K 10 (P (F [37259,1204051] [] S) (P (F [37227,1191628] [135122884069,45418505943] S) (K 4 (P (F [37066,1173311] [] S) (K 3 (P (F [36939,1155428] [35232688423,387559572653] S) (K 4 (P (F [36783,1139853] [] S) (K 2 (P (F [36690,1128388] [] S) (K 2 (P (F [36597,1115234] [] S) (K 3 (P (F [36475,1096846] [99982741237,349376128903] S) (K 5 (P (F [36294,1082426] [531013572553,535668148387] S) (C (P (F [36235,1073575] [] S) (K 2 (P (F [36146,1063093] [] S) (K 2 (P (F [36057,1056184] [] S) (P (F [36028,1049354] [3183564025] S) (K 2 (P (F [35940,1034231] [120861782865,556570025339] S) R)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_15 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨193,1,true⟩, ⟨541,1,true⟩],1353,2⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (K 4 (P (L [2035240] [300268985325,56722111023]) (K 2 (P (L [2026307] [265968886475,40113993401]) (K 2 (P (L [2017452] [339677322785,129520853355]) (K 3 (P (L [2005765] [39961606585,78884702707]) (K 8 (P (L [1979958] [72964306475,81221431769]) (K 4 (P (L [1965906] [324598750845,324349531743]) (K 6 (P (L [1946565] [341936592051,154372815281]) (C (P (L [1941108] [128151569711,327588357637]) (P (L [1938391] [135039673289,42664527267]) (C (P (L [1932981] [148003084805,185262053943]) (K 2 (P (L [1924921] [109035716579,117313973185]) (K 3 (P (L [1914279] [163022913979,350480174857]) (C (P (L [1909002] [32067779063,352745569693]) (P (L [1906374] [191145589137,299136631867]) (K 2 (P (L [1898534] [94438429583,317436785957]) (K 5 (P (L [1883046] [47569945923,162576435425]) (K 4 (P (L [1870332] [126645036181,311016488807]) (P (L [1867809] [43779965527,120886651069]) (C (P (L [1862785] [106001198451,83934273777]) (P (L [1860283] [13565991021,149225901231]) (C (P (L [1855299] [158000104841,295229274339]) (K 2 (P (L [1847873] [188889216519,274316533069]) (K 5 (P (L [1833197] [290273729659,307467268425]) (K 5 (P (L [1818753] [290591745359,310965441125]) (K 3 (P (L [1809250] [349149533287,233715168877]) (K 5 (P (L [1795179] [327967071195,708085865]) (K 2 (P (L [1788225] [34230355633,15840942235]) (C (P (L [1783620] [275688029229,147024563695]) (K 2 (P (L [1776755] [184858651147,229980313977]) (K 3 (P (L [1767684] [254580331107,275532854081]) (C (P (L [1763183] [279417121887,188044582933]) (K 3 (P (L [1754250] [88403504503,251052610077]) (C (P (L [1749818] [169296166035,58792977745]) (K 6 (P (L [1734478] [114961600449,182498695755]) (C (P (L [1730144] [51592532413,206824886815]) (K 2 (P (L [1723685] [14141015195,155551167145]) (P (L [1721542] [57612832533,273048188135]) (C (P (L [1717273] [210423458673,150500227035]) (K 2 (P (L [1710909] [123424866927,275594627013]) (P (L [1708798] [340444909321,137964305251]) (K 2 (P (L [1702496] [327218056327,353161892045]) (K 4 (P (L [1692096] [76237459897,117226119411]) (K 9 (P (L [1671672] [78582448037,143020988951]) (K 2 (P (L [1665641] [278491116931,177858528417]) (C (P (L [1661644] [237577585535,88502652789]) (P (L [1659653] [136151902489,54899048467]) (K 11 (P (L [1636126] [211345765089,160645597611]) (C (P (L [1632269] [329023966685,12333936255]) (P (L [1630348] [94897417183,322485649557]) (K 4 (P (L [1620808] [16251792273,178769715003]) (K 5 (P (L [1609507] [171439746405,82372361815]) (P (L [1607639] [282190991015,218557143341]) (K 4 (P (L [1598362] [165257456601,14367173971]) (K 3 (P (L [1591017] [202204073969,60086995291]) (K 2 (P (L [1585553] [86302584815,227942493509]) (K 2 (P (L [1580126] [245263533509,173048080503]) (K 2 (P (L [1574736] [317426760355,245457636353]) (K 8 (P (L [1558785] [217999551949,233837253071]) (K 2 (P (L [1553540] [162848454827,348561124185]) (C (P (L [1550062] [47433577063,161076377965]) (P (L [1548329] [32662501633,359287517963]) (K 5 (P (L [1538013] [295203993173,1007197351]) (K 4 (P (L [1529520] [140613026479,103971412357]) (K 5 (P (L [1519452] [43529022307,118126275649]) (K 3 (P (L [1512813] [26200502075,288205522825]) (K 7 (P (L [1499708] [278673428331,179863953817]) (K 6 (P (L [1488426] [93032552281,301972135635]) (K 2 (P (L [1483643] [161896980695,338094908733]) (C (P (L [1480471] [202227621363,60346016625]) (P (L [1478890] [152712482285,237065426223]) (C (P (L [1475738] [356273692169,312080916579]) (P (L [1474168] [144738399947,149350520505]) (K 4 (P (L [1466364] [223213888797,291194958399]) (K 5 (P (L [1457107] [123520293329,276644317435]) (K 2 (P (L [1452523] [1513632975,16649962725]) (K 2 (P (L [1447967] [357488146853,325439918103]) (K 8 (P (L [1434470] [226764484503,330251511165]) (P (L [1432986] [324306950705,321139730203]) (K 7 (P (L [1421222] [282780816865,225045227691]) (P (L [1419765] [104455398371,66930472897]) (K 10 (P (L [1403934] [191041615657,297992923587]) (K 2 (P (L [1399677] [47934919335,166591142957]) (K 3 (P (L [1394042] [25958756415,285546320565]) (K 2 (P (L [1389845] [287758542997,279800215143]) (C (P (L [1387061] [42264952049,104221502811]) (P (L [1385673] [45650963315,141467626737]) (C (P (L [1382906] [262011595247,357276759621]) (K 3 (P (L [1377405] [145282078471,155330984269]) (K 2 (P (L [1373307] [109978746013,127687296959]) (K 4 (P (L [1366532] [207661396151,120117539293]) (P (L [1365185] [346649701969,206217024379]) (K 4 (P (L [1358490] [69167192491,39453177945]) (K 6 (P (L [1349226] [320460268441,278826225299]) (K 4 (P (L [1342686] [98434850355,704444721]) (K 2 (P (L [1338792] [215823514185,209900837667]) (K 5 (P (L [1331072] [19759708253,217356790783]) (P (L [1329794] [321732353375,292819159573]) (C (P (L [1327245] [322671168571,303146126729]) (P (L [1325975] [191656367029,304755188679]) (K 4 (P (L [1319657] [237655708175,89362001829]) (K 5 (P (L [1312156] [194272316867,333530636897]) (P (L [1310914] [221742130621,275005618463]) (K 7 (P (L [1301062] [89284241133,260740713007]) (P (L [1299841] [214960594031,200408715973]) (K 2 (P (L [1296191] [312083413829,186680824567]) (C (P (L [1293770] [219684533793,252372053355]) (P (L [1292562] [322149929251,297412494209]) (K 4 (P (L [1286559] [353824666229,285141631239]) (K 3 (P (L [1281796] [173587062861,105992842831]) (K 8 (P (L [1271207] [161890169215,338019982453]) (K 11 (P (L [1257359] [267532122951,57309594637]) (C (P (L [1255080] [165066086883,12262107073]) (K 2 (P (L [1251677] [96000503161,334619595315]) (K 3 (P (L [1247168] [141939040913,118557571131]) R))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_16 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨193,1,true⟩, ⟨541,1,false⟩],543,2⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨193,1,true⟩, ⟨541,1,true⟩],1353,2⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_15,(by simp)⟩) (E 5 (K 2 (Q (K 4 (Q (K 2 (Q (K 2 (Q (Q (K 2 (Q (K 4 (Q (K 2 (Q (K 2 (Q (Q (K 2 (Q (K 2 (Q (C (Q (Q (K 5 (Q (K 4 (Q (Q (C (Q (K 2 (Q (K 2 (Q (Q (K 5 (Q (C (Q (K 2 (Q (K 3 (Q (K 4 (Q (K 3 (Q (K 4 (Q (K 3 (Q (K 2 (Q (K 2 (Q (C (Q (K 3 (Q (K 2 (Q (C (Q (K 3 (Q (C (Q (K 6 (Q (K 4 (Q (K 5 (Q (Q (K 4 (Q (Q (C (Q (Q (K 4 (Q (K 6 (Q (C (Q (Q (C (Q (K 6 (Q (C (Q (Q (C (Q (K 9 (Q (C (Q (K 3 (Q (K 4 (Q (K 3 (Q (C (Q (K 2 (Q (K 2 (Q (K 6 (Q (C (Q (K 2 (Q (K 2 (Q (K 3 (Q (K 2 (Q (K 5 (Q (C (Q (K 2 (Q (Q (K 4 (Q (Q (K 2 (Q (K 4 (Q (Q (K 4 (Q (Q (K 2 (Q (K 8 (Q (C (Q (Q (C (Q (K 2 (Q (K 2 (Q (K 3 (Q (K 2 (P (L [2466573] [6103402271,67137424981]) (K 2 (P (L [2453465] [63257894005,335143864327]) (K 10 (P (L [2406569] [108428081539,110629987745]) (P (L [2402395] [40355895421,83221879903]) (K 4 (P (L [2381738] [184844337303,229822861693]) (K 3 (P (L [2365467] [262126961199,358545785093]) (K 4 (P (L [2345437] [220814539745,264802118827]) (K 2 (P (L [2333582] [41023172063,90561922965]) (K 2 (P (L [2321845] [254874373685,278767322439]) (K 3 (P (L [2306379] [245968773133,180805716367]) (K 5 (P (L [2283563] [151652406337,225404590795]) (C (P (L [2276057] [24600222525,270602447775]) (K 2 (P (L [2264891] [161324618779,331798927657]) (K 2 (P (L [2253834] [105948833521,83358259547]) (P (L [2250172] [94935399283,322903452657]) (K 2 (P (L [2239257] [8165204105,89817245155]) (K 5 (P (L [2217743] [342500253341,160573089471]) (K 4 (P (L [2200128] [19768680887,217455489757]) (K 8 (P (L [2169116] [353067475713,276812535563]) (P (L [2165724] [33842150659,11570687521]) (C (P (L [2158972] [2812068607,30932754677]) (K 2 (P (L [2148923] [195037978453,341952914343]) (P (L [2145594] [321579056919,291132898557]) (K 2 (P (L [2135668] [130706746413,355695301359]) (C (P (L [2129102] [161910567753,338244366371]) (P (L [2125834] [85814102027,222569182841]) (C (P (L [2119328] [223812511687,297779810189]) (K 5 (P (L [2100047] [255685277499,287687264393]) (P (L [2096867] [64985526965,354147826887]) (K 2 (P (L [2087386] [149496674963,201691545681]) (K 12 (U 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (L [2262,9360] [76800225,179317291])) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_17 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨193,1,true⟩],507,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨193,1,true⟩, ⟨541,1,false⟩],543,2⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_16,(by simp)⟩) (C (P (F [54259,5650873] [] (L [2405,11101] [220434849,428327787])) (K 5 (P (F [53631,5499607] [] (L [2349,10555] [425718233,24504275])) (P (F [53528,5296294] [239783104411,196614493609] (L [2340,10126] [203988657,247419675])) (K 8 (P (U 0) (K 2 (P (F [52340,4918453] [137569060803,54516145505] (L [2237,8991] [470487009,516960811])) (K 4 (P (F [51869,4778674] [] (L [2197,8579] [474558017,561741899])) (K 2 (P (F [51591,4677894] [] (L [2174,8308] [651315073,509613963])) (K 2 (P (F [51319,4612354] [] (L [2151,8106] [598363001,592626355])) (P (F [51229,4548405] [7964739481] (L [2143,7965] [13452561,147978171])) (K 2 (P (F [50962,4424428] [147982002793,89200285315] (L [2121,7667] [593247273,536353347])) (K 4 (P (F [50526,4305050] [] (L [2085,7333] [588008497,478726811])) (K 2 (P (F [50269,4218806] [] (L [2064,7114] [115610633,606231779])) (K 2 (P (F [50017,4162648] [] (L [2043,6949] [409743001,514261907])) (P (F [49934,4107787] [247061994705,313949457147] (L [2036,6834] [132046137,121537139])) (K 2 (P (F [49686,4027373] [328861300471,380554370205] (L [2016,6634] [585635433,452623107])) (K 2 (P (F [49443,3962100] [126737267445,168286232967] (L [1996,6463] [207834833,289727611])) (C (P (F [49282,3923695] [] (L [1984,6359] [68959001,93063827])) (P (F [49202,3836640] [] (L [1977,6198] [662223089,629602139])) (K 5 (P (F [48732,3704961] [89552379615,143902903189] (L [1940,5871] [542688985,645697363])) (K 4 (P (F [48351,3635817] [] (L [1909,5672] [256284073,157184067])) (P (F [48275,3602100] [300981261155,310786663233] (L [1903,5602] [268340001,289799275])) (C (P (F [48126,3546938] [] (L [1892,5482] [231079929,545423667])) (K 2 (P (F [47904,3482350] [] (L [1874,5332] [226386305,493793803])) (K 2 (P (F [47686,3440204] [] (L [1857,5220] [81969985,236184651])) (P (F [47614,3368639] [276891984581,402504679543] (L [1851,5096] [547767153,36072027])) (K 5 (P (F [47187,3289026] [259058460681,158420983395] (L [1818,4887] [65537513,55427459])) (C (P (F [47048,3240870] [] (L [1808,4787] [397479633,379364859])) (K 2 (P (F [46840,3175209] [] (L [1792,4648] [15014513,165159643])) (K 3 (P (F [46568,3093677] [9861710387,108478814257] (L [1771,4477] [145249921,266778763])) (K 4 (P (F [46235,3015135] [] (L [1746,4301] [430202401,73830123])) (K 3 (P (F [45974,2939652] [] (L [1726,4146] [584457361,439664315])) (K 4 (P (F [45653,2866868] [] (L [1702,3987] [525033801,451490339])) (K 3 (P (F [45401,2812112] [99425326463,124732163189] (L [1683,3868] [322584345,221001875])) (K 2 (P (F [45215,2766449] [458924947261,163513169311] (L [1670,3774] [472657505,540836267])) (K 2 (P (F [45031,2729215] [] (L [1656,3693] [541426273,631807531])) (C (P (F [44909,2685606] [] (L [1647,3614] [80111289,215738995])) (K 3 (P (F [44669,2635938] [258885087975,345511675885] (L [1630,3509] [76222473,172962019])) (K 2 (P (F [44492,2601300] [375465343077,94616618071] (L [1617,3436] [251599025,105648539])) (C (P (F [44375,2560708] [] (L [1608,3364] [55876217,614638387])) (K 3 (P (F [44144,2520955] [] (L [1591,3278] [559992873,170554947])) (C (P (F [44029,2463297] [] (L [1583,3186] [642093329,408174779])) (K 6 (P (F [43636,2389120] [119766878163,268631009809] (L [1555,3035] [472662977,540896459])) (K 4 (P (F [43361,2324150] [] (L [1535,2916] [462635361,430592683])) (K 5 (P (F [43038,2284029] [] (L [1513,2823] [336759321,376926611])) (P (F [42985,2250645] [12800792187,140808714057] (L [1509,2775] [83891569,257322075])) (K 4 (P (F [42723,2217829] [] (L [1491,2701] [368077617,55942683])) (P (F [42671,2201738] [56026744863,67934401877] (L [1487,2675] [102846425,465825491])) (C (P (F [42567,2185803] [] (L [1480,2643] [663865873,647672763])) (P (F [42516,2154540] [] (L [1476,2598] [367512225,49723371])) (K 4 (P (F [42262,2093920] [] (L [1459,2495] [121762297,8414899])) (K 6 (P (F [41914,2049940] [385705078277,264485431095] (L [1435,2403] [183016049,16720987])) (C (P (F [41816,2035621] [] (L [1428,2375] [283988281,461930355])) (P (F [41767,2021469] [] (L [1425,2353] [569101265,270747259])) (C (P (F [41670,1979979] [] (L [1418,2294] [420441705,631947651])) (K 6 (P (F [41336,1939525] [72301747885,211023235183] (L [1395,2211] [492963777,98720075])) (C (P (F [41242,1926346] [] (L [1389,2186] [585763401,454030755])) (P (F [41196,1913316] [347845872499,296571181553] (L [1386,2166] [656211457,563474187])) (C (P (F [41103,1862688] [] (L [1380,2099] [521337689,410833107])) (K 9 (P (F [40647,1813616] [107968411675,583391981353] (L [1349,1999] [434539185,121534747])) (C (P (F [40557,1789934] [] (L [1343,1964] [79247433,206236579])) (K 3 (P (F [40381,1755253] [] (L [1332,1909] [186285209,52681747])) (K 4 (P (F [40163,1721534] [] (L [1317,1853] [219200105,414745603])) (K 3 (P (F [39991,1699580] [22424656129,246671217419] (L [1306,1813] [501916953,197205011])) (C (P (F [39906,1681633] [] (L [1300,1787] [259422145,191702859])) (K 2 (P (F [39779,1660459] [] (L [1292,1753] [23143937,254583307])) (K 2 (P (F [39654,1626116] [] (L [1284,1706] [152269305,343991987])) (K 6 (P (F [39366,1595972] [] (L [1265,1650] [332858105,334013235])) (C (P (F [39284,1579636] [] (L [1260,1626] [369340081,69829787])) (K 2 (P (F [39164,1560353] [] (L [1252,1597] [591104265,512780259])) (K 2 (P (F [39044,1538310] [] (L [1245,1564] [489366041,59144979])) (K 3 (P (F [38886,1516709] [505263622519,276609427485] (L [1235,1530] [620654569,172348419])) (K 2 (P (F [38769,1489651] [350785991285,537874835975] (L [1227,1494] [402570577,435365243])) (K 5 (P (F [38538,1466123] [] (L [1213,1453] [219684681,420075939])) (C (P (F [38461,1451735] [] (L [1208,1433] [387255601,266900507])) (K 2 (P (F [38348,1440360] [] (L [1201,1413] [590992657,511552571])) (P (F [38310,1423595] [600374406941,482985753919] (L [1198,1394] [612142369,78714219])) (K 4 (P (F [38124,1407058] [] (L [1187,1364] [333122809,336924979])) (P (F [38087,1396224] [21193680619] (L [1185,1351] [228574041,517858899])) (K 2 (P (F [37977,1374928] [] (L [1178,1323] [513539785,325056163])) (K 4 (P (F [37796,1359229] [] (L [1166,1295] [381263161,200983667])) (P (F [37760,1343856] [543246009739,374982798585] (L [1164,1278] [381381713,202287739])) (K 4 (P (F [37581,1328686] [] (L [1153,1252] [74176721,150458747])) (P (F [37546,1318742] [501145909167,556071350405] (L [1151,1240] [664266553,652080243])) (K 2 (P (F [37440,1289626] [] (L [1145,1206] [250783041,96672715])) (K 8 (P (F [37129,1263620] [398673874455,41125337853] (L [1126,1162] [53919913,593119043])) (C (P (F [37061,1256684] [] (L [1122,1151] [389515937,291764203])) R))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_18 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨211,1,true⟩, ⟨571,1,false⟩],573,2⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (E 5 (K 2 (Q (K 4 (Q (K 2 (Q (K 2 (Q (Q (K 2 (Q (K 2 (Q (C (Q (Q (K 5 (Q (K 4 (Q (Q (C (Q (K 2 (Q (K 2 (Q (Q (K 5 (Q (C (Q (K 2 (Q (K 3 (Q (K 4 (P (L [3424457] [11655385311]) (K 3 (P (L [3385817] [28431741511]) (K 4 (P (L [3338727] [31086834669]) (K 3 (P (L [3301987] [23514452245]) (K 2 (P (L [3274958] [26417419135]) (K 2 (P (L [3248369] [12181837121]) (C (P (L [3230881] [2140561125]) (K 3 (P (L [3196464] [3124843405]) (K 2 (P (L [3171129] [18236476471]) (C (P (L [3154461] [27482818939]) (K 3 (P (L [3121644] [35360058787]) (C (P (L [3105491] [35519530887]) (K 6 (P (L [3050247] [9180463153]) (K 4 (P (L [3011975] [21591536831]) (K 5 (P (L [2967298] [5144532203]) (P (L [2959981] [37678805609]) (K 4 (P (L [2923927] [21282785655]) (P (L [2916822] [6757131765]) (C (P (L [2902714] [6815902649]) (P (L [2895711] [2100966239]) (K 4 (P (L [2861197] [28758983621]) (K 6 (P (L [2814237] [35601912343]) (C (P (L [2801102] [4326877787]) (P (L [2794580] [33372188761]) (C (P (L [2781627] [4778807101]) (K 6 (P (L [2737223] [29970696271]) (C (P (L [2724795] [1848187219]) (P (L [2718623] [15591389201]) (C (P (L [2706363] [14668406069]) (K 9 (P (L [2646686] [12802296905]) (C (P (L [2635065] [33750374829]) (K 3 (P (L [2612127] [20494607061]) (K 4 (P (L [2584009] [14412310467]) (K 3 (P (L [2561947] [21069507435]) (C (P (L [2551057] [163047823]) (K 2 (P (L [2534894] [2038839633]) (K 2 (P (L [2518934] [11351045947]) (K 6 (P (L [2482466] [29332142661]) (C (P (L [2472239] [22317966729]) (K 2 (P (L [2457057] [7356405811]) (K 2 (P (L [2442059] [36971885077]) (K 3 (P (L [2422345] [21295161789]) (K 2 (P (L [2407768] [21546304487]) (K 5 (P (L [2379132] [77102035]) (C (P (L [2369738] [10417408311]) (K 2 (P (L [2355784] [27241536377]) (P (L [2351170] [27373365023]) (K 4 (P (L [2328365] [3963428229]) (P (L [2323857] [8348709963]) (K 2 (P (L [2310437] [27845449773]) (K 4 (P (L [2288412] [37529690139]) (P (L [2284057] [36270900249]) (K 4 (P (L [2262530] [18500170023]) (P (L [2258273] [32197239589]) (K 2 (P (L [2245598] [23738742799]) (K 8 (P (L [2208412] [26476686493]) (C (P (L [2200316] [10677817889]) (P (L [2196289] [2769849799]) (C (P (L [2188281] [17169137547]) (K 2 (P (L [2176377] [32640996205]) (K 2 (P (L [2164603] [28474791703]) (K 3 (P (L [2149100] [29049518847]) (K 2 (P (L [2137617] [12225628353]) (K 2 (P (L [2126257] [22678133035]) (K 10 (P (L [2085616] [19517708253]) (P (L [2081999] [28503286051]) (K 4 (P (L [2064097] [33005527369]) (K 3 (P (L [2049995] [35105193905]) (K 4 (P (L [2032637] [19566261311]) (K 2 (P (L [2022362] [19116915201]) (K 2 (P (L [2012191] [35218580587]) (K 3 (P (L [1998788] [33818962323]) (K 5 (P (L [1979014] [9915630303]) (C (P (L [1972510] [16035523683]) (K 2 (P (L [1962833] [11906241349]) (K 2 (P (L [1953250] [30709972271]) (P (L [1950077] [24884763117]) (K 2 (P (L [1940618] [31061636503]) (K 5 (P (L [1921973] [8388472835]) (K 4 (P (L [1906707] [27635350313]) (K 8 (P (L [1879831] [15134026783]) (P (L [1876891] [32111310429]) (C (P (L [1871040] [13530568161]) (K 2 (P (L [1862331] [295053643]) (P (L [1859446] [29117964233]) (K 2 (P (L [1850844] [37788535923]) (C (P (L [1845153] [36509677271]) (P (L [1842321] [23045346901]) (C (P (L [1836683] [34750733593]) (K 5 (P (L [1819973] [35208674341]) (P (L [1817217] [12368422635]) (K 2 (P (L [1809001] [2936860877]) (K 16 (P (L [1763809] [23258027955]) (K 2 (P (L [1756067] [7443068309]) (K 2 (P (L [1748393] [26442495999]) (K 3 (P (L [1738265] [27603704679]) R)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (L [2050,7286] [52330955,575640505])) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_19 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨211,1,true⟩],361,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨211,1,true⟩, ⟨571,1,false⟩],573,2⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_18,(by simp)⟩) (K 3 (P (F [61113,10013157] [24136624989,265502874879] (L [3190,27283] [697883891,404410481])) (K 2 (P (F [60620,9696118] [22064610861] (L [3138,25994] [563341099,378902233])) (K 2 (P (F [60138,9442955] [] (L [3089,24915] [713569867,576956217])) (C (P (F [59823,9200206] [] (L [3056,24021] [482659155,218632081])) (K 2 (P (F [59360,8875765] [] (L [3009,22816] [509643083,515455289])) (K 3 (P (F [58759,8610156] [265757475167,28951923477] (L [2949,21688] [347014555,181003945])) (C (P (F [58465,8357535] [] (L [2919,20841] [473518835,118088561])) (K 3 (P (F [57891,7998501] [] (L [2862,19556] [96209923,331077921])) (K 4 (P (F [57196,7770515] [] (L [2794,18545] [459237691,688227209])) (P (F [57060,7554166] [] (L [2780,17943] [81378699,167934457])) (K 4 (P (F [56394,7344813] [] (L [2716,17041] [267670387,35449329])) (P (F [56263,7210967] [75253550915,196552350689] (L [2703,16653] [298080051,369955633])) (K 2 (P (F [55877,7048191] [] (L [2666,16055] [356842723,289113793])) (C (P (F [55625,6891216] [] (L [2642,15555] [561924299,363317433])) (K 2 (P (F [55252,6680106] [] (L [2607,14877] [527419091,710991377])) (K 3 (P (F [54766,6506220] [246654936379,48629066121] (L [2561,14236] [17774819,195523009])) (C (P (F [54528,6421907] [] (L [2539,13930] [449222427,578059305])) (P (F [54410,6339398] [196381709373,135587053215] (L [2528,13692] [256086323,635255857])) (C (P (F [54176,6127644] [] (L [2507,13121] [123661019,633039977])) (K 5 (P (F [53494,5875995] [] (L [2444,12267] [517505427,601941073])) (K 3 (P (F [53052,5732386] [224382402229,338873377223] (L [2404,11770] [625005827,329983009])) (C (P (F [52836,5594533] [] (L [2384,11394] [277541995,144037017])) (K 3 (P (F [52411,5461065] [] (L [2346,10944] [170167451,417379497])) (C (P (F [52202,5353775] [] (L [2327,10643] [10550627,116056897])) (K 2 (P (F [51893,5168808] [] (L [2300,10154] [715822715,601737545])) (K 5 (P (F [51292,5030446] [] (L [2247,9655] [369046627,423356737])) (P (F [51194,4844477] [146320369113,85247397971] (L [2238,9262] [196341291,705291737])) (K 8 (P (F [50335,4631923] [60262922543,268732820229] (L [2164,8561] [263290299,714499593])) (K 2 (P (F [50058,4498869] [245233325585,306430290619] (L [2140,8224] [76066875,109504393])) (K 4 (P (F [49607,4371015] [] (L [2101,7847] [570605019,458805353])) (K 2 (P (F [49342,4278832] [] (L [2079,7600] [138331163,67180329])) (K 2 (P (F [49081,4218883] [] (L [2057,7414] [111096131,494826209])) (P (U 0) (K 2 (P (F [48739,4046988] [253175583123,262893501777] (L [2029,7013] [82095571,175820049])) (K 4 (P (F [48323,3937795] [] (L [1994,6708] [667516587,70370137])) (K 2 (P (F [48077,3858907] [] (L [1974,6507] [204203635,64546289])) (K 2 (P (F [47836,3807541] [] (L [1954,6356] [107450019,454718977])) (P (F [47756,3757359] [388978730123,338627216377] (L [1948,6251] [333820035,35864225])) (K 2 (P (F [47520,3683806] [78522569869,421591679503] (L [1928,6068] [503160979,444152145])) (K 2 (P (F [47287,3624101] [19957502039,219532522429] (L [1909,5912] [384902411,597770361])) (C (P (F [47133,3588972] [] (L [1897,5816] [437844515,452902273])) (P (F [47057,3509343] [] (L [1891,5669] [556664939,305464473])) (K 5 (P (F [46607,3388898] [392724042245,183473217079] (L [1855,5370] [112975971,515504449])) (K 4 (P (F [46242,3325653] [] (L [1826,5188] [685534547,268567697])) (P (F [46170,3294812] [85780078577,6907037531] (L [1820,5124] [128882043,690471241])) (C (P (F [46027,3244355] [] (L [1809,5014] [130729667,710795105])) (K 2 (P (F [45815,3185277] [] (L [1792,4877] [601838747,75145129])) (K 2 (P (F [45606,3146726] [] (L [1776,4775] [237812571,434244585])) (P (F [45537,3081267] [129480868679,461435404301] (L [1771,4661] [122173035,616672153])) (K 5 (P (F [45130,3008445] [208907317363,337365089521] (L [1739,4470] [282316947,196561489])) (C (P (F [44996,2964398] [] (L [1729,4378] [33413771,367551481])) (K 2 (P (F [44798,2904338] [] (L [1714,4252] [268488939,44453401])) (K 3 (P (F [44538,2829761] [237669521889,98144678059] (L [1694,4095] [217658139,212545833])) (K 4 (P (F [44219,2757920] [] (L [1670,3934] [168953851,404029897])) (K 3 (P (F [43969,2688876] [] (L [1651,3792] [604960971,109489593])) (K 4 (P (F [43662,2622301] [] (L [1628,3647] [297314611,361535793])) (K 3 (P (F [43421,2572216] [251148495077,115511761367] (L [1610,3538] [17354403,190898433])) (K 2 (P (F [43243,2530448] [219634387695,280827367493] (L [1597,3452] [195463995,695641481])) (K 2 (P (F [43067,2496391] [] (L [1584,3378] [586670523,635525897])) (C (P (F [42951,2456502] [] (L [1575,3306] [59945987,659405857])) (K 3 (P (F [42722,2411071] [235724246749,405455168383] (L [1558,3210] [722524403,675456113])) (K 2 (P (F [42552,2379388] [319897816871,211428342445] (L [1546,3143] [394726699,705837529])) (C (P (F [42440,2342259] [] (L [1538,3077] [353466819,251978849])) (K 3 (P (F [42219,2305898] [] (L [1522,2998] [603230547,90454929])) (C (P (F [42109,2253158] [] (L [1514,2914] [389561163,649016633])) (K 6 (P (F [41733,2185309] [158154440641,20524214603] (L [1487,2776] [84527707,202573545])) (K 4 (P (F [41470,2125881] [] (L [1468,2667] [7301563,80317193])) (K 5 (P (F [41162,2089183] [] (L [1447,2582] [553356963,269076737])) (P (F [41111,2058647] [472849727865,477252923443] (L [1443,2538] [507721707,494320153])) (K 4 (P (F [40860,2028630] [] (L [1426,2470] [154658475,246780761])) (P (F [40810,2013912] [156916387781,527603195255] (L [1422,2447] [593601251,711763905])) (C (P (F [40711,1999336] [] (L [1415,2417] [535342027,70912441])) (P (F [40662,1970740] [] (L [1412,2377] [427105019,334767817])) (K 4 (P (F [40419,1915291] [] (L [1395,2282] [209342787,121076961])) (K 6 (P (F [40086,1875063] [578581620999,153843109709] (L [1372,2198] [54218475,596403225])) (C (P (F [39992,1861966] [] (L [1366,2172] [473840771,121629857])) (P (F [39946,1849021] [] (L [1362,2152] [586297739,631425273])) (C (P (F [39853,1811071] [] (L [1356,2098] [258026131,656593745])) (K 6 (P (F [39534,1774068] [4897939135,53877330485] (L [1334,2022] [144065627,130259433])) (C (P (F [39444,1762013] [] (L [1328,2000] [283443891,208957873])) (P (F [39399,1750094] [70203460001,129365650923] (L [1325,1981] [169277083,407585449])) (C (P (F [39310,1703785] [] (L [1319,1920] [341828451,123956801])) (K 9 (P (F [38874,1658900] [351185044825,561405699795] (L [1290,1828] [457752363,671888601])) (C (P (F [38789,1637238] [] (L [1285,1797] [507180467,488366513])) (K 3 (P (F [38620,1605516] [] (L [1273,1747] [39260451,431864961])) (K 4 (P (F [38411,1574673] [] (L [1260,1695] [470050195,79933521])) (K 3 (P (F [38247,1554593] [114052395419,572433453993] (L [1249,1659] [389484707,648175617])) R)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_20 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨223,1,true⟩],295,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (K 6 (P (F [64996,13583908] [19076392879] (L [3709,44247] [727626463,319938453])) (C (P (F [64577,13323514] [] (L [3661,42840] [705796359,79807309])) (P (F [64370,13071334] [106356274799,204814571205] (L [3638,41761] [344706279,718188013])) (C (P (F [63963,12360506] [] (L [3592,38992] [762686527,705599157])) (K 6 (P (F [62596,11626945] [66651729349,222954567543] (L [3440,35126] [589044527,332327685])) (K 2 (P (F [62036,11090832] [83208825991,136144288205] (L [3379,32910] [531923543,472392125])) (K 4 (P (F [61136,10709485] [] (L [3281,30863] [11776655,129543205])) (P (F [60960,10527455] [] (L [3263,30164] [554548607,721267829])) (C (P (F [60614,10234211] [] (L [3226,28992] [340341367,670173981])) (K 2 (P (F [60105,9843805] [] (L [3172,27420] [11127719,122404909])) (K 3 (P (F [59446,9474332] [75347592249,263284600435] (L [3103,25815] [209494231,767646013])) (K 2 (P (F [58966,9174353] [10678565577] (L [3053,24596] [609940143,562179461])) (K 2 (P (F [58498,8934814] [] (L [3004,23574] [657573711,317753445])) (C (P (F [58191,8705127] [] (L [2973,22728] [156416695,183793117])) (K 2 (P (F [57741,8398145] [] (L [2927,21589] [406474063,629238373])) (K 3 (P (F [57156,8146829] [191776407891,274612596369] (L [2868,20520] [200480351,668493333])) (C (P (F [56870,7907803] [] (L [2839,19720] [587405015,314293053])) (K 3 (P (F [56311,7568088] [] (L [2784,18503] [539345319,554031661])) (K 4 (P (F [55635,7352370] [] (L [2717,17547] [62633855,688972405])) (P (F [55503,7147664] [34750126891,57988594393] (L [2705,16977] [423848079,51957285])) (K 4 (P (F [54855,6949576] [] (L [2642,16124] [156294231,182446013])) (P (F [54729,6822933] [159889078247,91362137837] (L [2630,15757] [129689879,658193405])) (K 2 (P (F [54353,6668916] [] (L [2594,15191] [184121351,488544333])) (C (P (F [54107,6520388] [] (L [2570,14718] [58822863,647051493])) (K 2 (P (F [53745,6320638] [] (L [2536,14077] [98657591,316838237])) (K 3 (P (F [53272,6156110] [27829400447,306123404917] (L [2491,13470] [141602567,20837709])) (C (P (F [53040,6076333] [] (L [2470,13180] [603795679,494590357])) (P (F [52926,5998265] [40207857561,85751030675] (L [2459,12955] [110076439,442445565])) (C (P (F [52699,5797905] [] (L [2438,12415] [358699167,103714517])) (K 5 (P (F [52034,5559798] [] (L [2377,11607] [627732471,757895069])) (K 3 (P (F [51605,5423917] [129373502385,298177859739] (L [2338,11137] [664840871,397692205])) (C (P (F [51395,5293482] [] (L [2319,10781] [349857519,6456389])) (K 3 (P (F [50981,5167196] [] (L [2282,10355] [722416479,262628629])) (C (P (F [50778,5065680] [] (L [2264,10070] [27334535,300679885])) (K 2 (P (F [50478,4890666] [] (L [2237,9608] [282768319,36870453])) (K 5 (P (F [49893,4759749] [] (L [2185,9135] [299409287,219921101])) (P (F [49797,4583788] [348471548549,209434969015] (L [2177,8764] [442974127,262343813])) (K 8 (P (F [48962,4382671] [221066925795,349385018305] (L [2105,8101] [608892159,550651637])) (K 2 (P (F [48693,4256778] [65162480989,295706686207] (L [2081,7782] [121936511,572906357])) (K 4 (P (F [48254,4135803] [] (L [2044,7425] [283009183,39519957])) (K 2 (P (F [47996,4048581] [] (L [2022,7191] [607873247,539443605])) (K 2 (P (F [47742,3991858] [] (L [2001,7015] [61738727,679125997])) (P (F [47658,3936512] [35566428615] (L [1994,6894] [195773391,616716773])) (K 2 (P (F [47410,3829213] [365984432631,28636595613] (L [1973,6636] [712859191,157498461])) (K 4 (P (F [47004,3725896] [] (L [1940,6347] [118122799,530955525])) (K 2 (P (F [46766,3651253] [] (L [1920,6157] [527019095,418443197])) (K 2 (P (F [46531,3602651] [] (L [1901,6014] [742633159,485012109])) (P (F [46454,3555169] [339599285903,35000553509] (L [1894,5915] [386063143,404718253])) (K 2 (P (F [46223,3485574] [233778783145,235645012035] (L [1876,5742] [628188919,762915997])) (K 2 (P (F [45997,3429082] [393924067307,87012511513] (L [1857,5593] [285369359,65481893])) (C (P (F [45847,3395843] [] (L [1845,5503] [461846599,469941005])) (P (F [45773,3320500] [] (L [1839,5364] [63568367,699252037])) (K 5 (P (F [45336,3206536] [88723988161,4712256075] (L [1804,5081] [337882759,643129293])) (K 4 (P (F [44981,3146694] [] (L [1776,4909] [664273591,391452125])) (P (F [44911,3117513] [445721145789,449313653535] (L [1771,4848] [288079551,95294005])) (C (P (F [44772,3069771] [] (L [1760,4744] [316532071,408271725])) (K 2 (P (F [44566,3013872] [] (L [1744,4615] [237248607,304548885])) (K 2 (P (F [44362,2977396] [] (L [1728,4518] [567249183,92578901])) (P (F [44295,2915459] [140028614683,14281767209] (L [1722,4410] [51422191,565644101])) (K 5 (P (F [43898,2846556] [472622942551,19868288701] (L [1692,4229] [735373559,405156509])) (C (P (F [43769,2804879] [] (L [1682,4143] [48229007,530519077])) (K 2 (P (F [43576,2748050] [] (L [1667,4023] [334523247,606174661])) (K 3 (P (F [43323,2677487] [4149361389,45642975279] (L [1648,3874] [28244959,310694549])) (K 4 (P (F [43013,2609511] [] (L [1624,3722] [490158911,12981173])) (K 3 (P (F [42769,2544183] [] (L [1606,3588] [614247887,609564645])) (K 4 (P (F [42471,2481191] [] (L [1583,3450] [567371799,93927677])) (K 3 (P (F [42237,2433801] [440417767457,369461424491] (L [1566,3347] [280264135,9324429])) (K 2 (P (F [42063,2394280] [91925886883,447182631937] (L [1553,3266] [625443967,732721525])) (K 2 (P (F [41892,2362056] [] (L [1541,3196] [406504191,629569781])) (C (P (F [41779,2324313] [] (L [1532,3128] [687102119,642565933])) (K 3 (P (F [41556,2281327] [201754837433,485803496179] (L [1516,3037] [754650583,617203773])) (K 2 (P (F [41391,2251349] [93455362683,445565379401] (L [1504,2974] [733501871,384567941])) (C (P (F [41282,2216218] [] (L [1496,2912] [746086503,522998893])) (K 3 (P (F [41067,2181813] [] (L [1480,2837] [222444471,141703389])) (C (P (F [40961,2131912] [] (L [1473,2757] [706155599,83758949])) (K 6 (P (F [40595,2067714] [348485729101,200370211919] (L [1447,2627] [255341599,503571797])) (K 4 (P (F [40339,2011484] [] (L [1428,2523] [92374783,247727349])) (K 5 (P (F [40039,1976760] [] (L [1407,2443] [315113927,392672141])) (P (F [39989,1947867] [511157586341,7300860439] (L [1404,2401] [554483311,720549573])) (K 4 (P (F [39745,1919466] [] (L [1387,2337] [725585967,297492997])) (P (F [39697,1905540] [329425357185,457890441355] (L [1383,2315] [356392199,78337869])) (C (P (F [39601,1891748] [] (L [1377,2287] [132735439,691694565])) (P (F [39553,1864691] [] (L [1373,2249] [216453183,75799221])) (K 4 (P (F [39317,1812226] [] (L [1357,2159] [57541607,632957677])) (K 6 (P (F [38993,1774163] [618963936475,246507746665] (L [1335,2079] [135597935,723182021])) (C (P (F [38901,1761771] [] (L [1328,2055] [289039655,105855149])) (P (F [38856,1749522] [] (L [1325,2036] [471004815,570681381])) (C (P (E 5 R (L [1319,1985] [263585015,594249373])) R))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_21 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩],399,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (C (P (G [8967,41993,4208687] [] (G [1216,2097,10495] [487430671433,384913297891] S)) (K 3 (P (G [8909,41081,4008749] [] (G [1200,2031,9801] [] S)) (K 4 (P (G [8837,40491,3804126] [] (G [1181,1978,9079] [545172030945,563826703851] S)) (P (E 4 (K 4 (P (F [39924,3681129] [] (L [1923,8540] [80392149,884313639])) (P (F [39831,3614047] [71254048261,155535353143] (L [1914,8346] [458759829,703552743])) (K 2 (P (F [39558,3532466] [] (L [1888,8046] [772757733,1262326103])) (C (P (F [39379,3453792] [] (L [1870,7796] [958750141,413039007])) (K 2 (P (F [39115,3347986] [] (L [1845,7456] [821891829,355199367])) (K 3 (P (F [38771,3260837] [622168428621,213836507471] (L [1813,7135] [1329742693,151151703])) (C (P (F [38603,3218580] [] (L [1797,6981] [89055725,979612975])) (P (F [38519,3177228] [488774095995,3017204041] (L [1790,6862] [1018148757,1066423783])) (C (P (F [38354,3071099] [] (L [1774,6576] [119519021,1314709231])) (K 5 (P (F [37870,2944976] [] (L [1730,6148] [1299859125,1270034247])) (K 3 (P (F [37558,2873001] [307644165443,558367121889] (L [1701,5899] [414721221,219128055])) (C (P (F [37405,2803911] [] (L [1688,5710] [339184541,835826367])) (K 3 (P (F [37104,2737018] [] (L [1661,5485] [1169809773,1287093167])) (C (P (F [36956,2683246] [] (L [1647,5334] [1322667237,73321687])) (K 2 (P (F [36737,2590542] [] (L [1628,5089] [1414050189,1078534159])) (K 5 (P (F [36312,2521197] [] (L [1590,4839] [426291045,346396119])) (P (F [36242,2427992] [82120771455,144785146997] (L [1584,4642] [832381661,470587519])) R))))))))))))))))))))))))))))))) (G [1177,1945,8743] [] S)) (K 4 (P (G [8754,39366,3530195] [] (G [1159,1896,8190] [112797708105,602070238307] S)) (P (E 4 (K 2 (P (F [39006,3434569] [] (L [1861,7823] [1200612841,1296614659])) (C (P (F [38830,3358075] [] (L [1844,7580] [963947937,182066539])) (K 2 (P (F [38569,3255202] [] (L [1820,7249] [406392249,4017267])) (K 3 (P (F [38230,3170467] [617044716017,650799149659] (L [1788,6937] [490176233,925641091])) (C (P (F [38064,3129381] [] (L [1772,6788] [1448027025,1040639035])) (P (F [37982,3089175] [426492968311,546698597405] (L [1765,6672] [229823577,1039293523])) (C (P (F [37819,2985988] [] (L [1750,6393] [758036049,894567419])) (K 5 (P (F [37342,2863360] [] (L [1706,5977] [997188089,547708211])) (K 3 (P (F [37034,2793380] [243184074463,495471652757] (L [1678,5735] [1178008393,1047965731])) (C (P (F [36883,2726204] [] (L [1664,5552] [433613569,303451787])) (K 3 (P (F [36586,2661165] [] (L [1637,5332] [262915857,1403308603])) (C (P (F [36440,2608883] [] (L [1624,5186] [380307561,1205851523])) (K 2 (P (F [36225,2518749] [] (L [1605,4948] [1339370033,1334177947])) (K 5 (P (F [35805,2451326] [] (L [1568,4705] [866362345,597390851])) R))))))))))))))))))))))))))) (G [1155,1874,7932] [] S)) (K 2 (P (G [8701,38563,3312179] [] (G [1144,1840,7544] [] S)) (C (P (G [8675,38131,3181721] [] (G [1137,1811,7182] [632227970065,207276882235] S)) (K 2 (P (G [8636,37543,3057489] [] (G [1127,1771,6809] [682920049577,581092353987] S)) (K 3 (P (E 4 (C (P (F [37051,2965038] [] (L [1725,6431] [1514119353,944374003])) (P (F [36971,2926943] [595855464335,722509595429] (L [1718,6321] [401295809,1272066123])) (C (P (F [36812,2829174] [] (L [1703,6058] [249839481,1177140403])) (K 5 (P (F [36348,2712987] [] (L [1660,5663] [397421793,1229451947])) (K 3 (P (F [36048,2646681] [97730705719,308343945565] (L [1633,5434] [3889073,42779803])) (C (P (F [35901,2583034] [] (L [1620,5260] [1502439209,815892419])) (K 3 (P (F [35612,2521411] [] (L [1594,5052] [1517942457,986428147])) (C (P (F [35470,2471874] [] (L [1581,4914] [496392657,747037563])) (K 2 (P (F [35261,2386473] [] (L [1562,4688] [766145369,572129619])) R))))))))))))))))) (G [1114,1733,6488] [] S)) (C (P (G [8560,36810,2901546] [] (G [1108,1714,6294] [431710103681,365191626763] S)) (P (E 4 (C (P (F [36573,2792511] [] (L [1692,5979] [418266799,1417582981])) (K 5 (P (F [36112,2677829] [] (L [1650,5590] [367659143,860898765])) (K 3 (P (F [35814,2612383] [600827511969,395199902443] (L [1622,5364] [831727671,1190624861])) (C (P (F [35668,2549560] [] (L [1609,5192] [1050465279,413386741])) (K 3 (P (F [35381,2488736] [] (L [1583,4987] [1102945647,990670789])) (C (P (F [35240,2439841] [] (L [1571,4850] [937207575,759227901])) (K 2 (P (L [35031,2355547] [1414301331,1232231505]) R)))))))))))))) (G [1104,1699,6031] [] S)) (C (P (G [8523,35957,2654893] [] (G [1098,1663,5684] [178485151809,463888779595] S)) (K 5 (P (G [8452,35211,2525122] [] (G [1080,1608,5271] [282206071593,738147937155] S)) (K 3 (P (E 4 (C (P (F [34778,2423915] [] (L [1569,4936] [609822247,12028845])) (K 3 (P (L [34498,2366088] [1644826837,1353055527]) (C (P (F [34360,2319603] [] (L [1532,4611] [77995903,857954933])) R)))))) (G [1068,1575,4977] [] S)) (C (P (G [8382,34357,2346812] [] (G [1062,1550,4779] [759962162865,72818206235] S)) R))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_22 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩],369,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩],399,4⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_21,(by simp)⟩) (K 2 (P (E 4 (K 2 (P (F [45231,5341725] [] (L [2323,14094] [111505071])) (C (P (F [44994,5204406] [] (L [2299,13588] [23267991])) (K 2 (P (F [44646,5020875] [] (L [2263,12907] [6140207])) (K 3 (P (F [44194,4870624] [20857777203] (L [2218,12268] [101600063])) (C (P (F [43973,4727721] [] (L [2195,11789] [75335223])) (K 3 (P (F [43540,4524621] [] (L [2152,11062] [60445703])) (K 4 (P (F [43018,4395653] [] (L [2101,10490] [49927135])) (P (F [42915,4273268] [46280646411] (L [2091,10150] [29867375])) (K 4 (P (F [42415,4154840] [] (L [2043,9640] [60334263])) (P (F [42317,4079126] [13279142983] (L [2033,9420] [83192311])) (K 2 (P (F [42026,3987046] [] (L [2005,9082] [32568807])) (C (P (F [41836,3898248] [] (L [1987,8799] [56224943])) (K 2 (P (F [41556,3778827] [] (L [1961,8416] [35398551])) (K 3 (P (F [41190,3680462] [50228454111] (L [1926,8053] [30538471])) (C (P (F [41011,3632767] [] (L [1910,7880] [87592511])) (P (F [40923,3586094] [39446481465] (L [1901,7745] [108120823])) (C (P (F [40747,3466308] [] (L [1885,7422] [63643263])) (K 5 (P (F [40233,3323954] [] (L [1838,6939] [91629527])) (K 3 (P (F [39902,3242717] [24644790609] (L [1808,6658] [89402631])) (C (P (F [39739,3164736] [] (L [1793,6445] [77598415])) (K 3 (P (F [39419,3089235] [] (L [1764,6190] [16011455])) (C (P (F [39262,3028543] [] (L [1750,6020] [94032231])) (K 2 (P (F [39030,2923910] [] (L [1729,5744] [37659039])) (K 5 (P (F [38578,2845641] [] (L [1690,5461] [17663719])) (P (F [38504,2740441] [18614973605] (L [1683,5239] [26895503])) (K 8 (P (F [37858,2620203] [49146344131] (L [1627,4843] [59583711])) (K 2 (P (F [37650,2544937] [15044277373] (L [1609,4652] [29848671])) (K 4 (P (F [37310,2472611] [] (L [1580,4439] [29917695])) (K 2 (P (F [37111,2420465] [] (L [1564,4299] [3000511])) (K 2 (P (F [36915,2386553] [] (L [1547,4194] [115994695])) R)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (G [1276,2341,14320] [] S)) (K 2 (P (G [9138,44637,5122014] [] (G [1262,2292,13514] [] S)) (C (P (G [9106,44059,4889782] [] (G [1253,2251,12767] [500634793385,461884661955] S)) (K 2 (P (G [9059,43275,4670290] [] (G [1241,2194,12005] [298494634961,160922755195] S)) (K 3 (P (E 4 (C (P (F [42623,4441914] [] (L [2128,11077] [731276333,1217671023])) (K 3 (P (F [42204,4251092] [] (L [2086,10393] [478154909,1163882815])) (K 4 (P (F [41697,4129921] [] (L [2037,9856] [17226981,189496791])) (P (F [41598,4014934] [260609102217,562118071523] (L [2027,9536] [1303282325,683368295])) (K 4 (P (F [41113,3903666] [] (L [1980,9057] [1332356397,1003183087])) (P (F [41018,3832529] [404500094045,301799448831] (L [1971,8851] [505364589,97915567])) (K 2 (P (F [40736,3746016] [] (L [1944,8533] [1154350397,410390815])) (C (P (F [40552,3662585] [] (L [1926,8267] [33888341,372771751])) (K 2 (P (F [40280,3550384] [] (L [1900,7907] [138505677,158288719])) (K 3 (P (F [39926,3457966] [395290729317,596425817943] (L [1867,7566] [339174077,1000367391])) (C (P (F [39752,3413154] [] (L [1851,7403] [227989253,1142608055])) (P (F [39666,3369302] [498965448739,420723857793] (L [1843,7277] [1086525421,1029589807])) (C (P (F [39496,3256758] [] (L [1827,6973] [1001972549,99508215])) (K 5 (P (F [38998,3123010] [] (L [1781,6519] [672430221,570363791])) (K 3 (P (F [38677,3046684] [640271952555,380455685465] (L [1752,6256] [939066269,772812863])) (C (P (F [38519,2973417] [] (L [1738,6055] [1177785653,668178631])) (K 3 (P (F [38209,2902480] [] (L [1710,5816] [57347973,630827703])) (C (P (F [38057,2845457] [] (L [1696,5656] [368860221,1326914975])) (K 2 (P (F [37832,2747150] [] (L [1676,5397] [695677861,826087831])) (K 5 (P (F [37393,2673612] [] (L [1638,5131] [1139425085,246212383])) (P (F [37322,2574772] [447716388615,632459673933] (L [1631,4923] [127734261,39803143])) (K 8 (P (F [36696,2461802] [129290218737,682214045531] (L [1577,4550] [837079653,1016233815])) (K 2 (P (F [36494,2391086] [271358070223,740428763621] (L [1560,4371] [159133669,385196631])) R)))))))))))))))))))))))))))))))))))))))))) (G [1224,2139,11188] [] S)) (U 0))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_23 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩],333,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩],369,4⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_22,(by simp)⟩) (K 2 (P (E 4 (K 4 (P (F [49731,7086692] [] (L [2669,20422] [903446465,662282571])) (P (F [49589,6966238] [] (L [2654,19960] [977128785,313334523])) (C (P (F [49307,6772193] [] (L [2624,19184] [456906329,388155347])) (K 2 (P (F [48893,6513853] [] (F [2580,18144] [54890746006697,4402451746115] S)) (K 3 (P (F [48357,6269365] [254017378679,234117687325] (L [2524,17082] [809038585,783249459])) (K 2 (P (F [47967,6070863] [22874808039] (L [2483,16275] [1035321377,953453035])) (K 2 (P (F [47586,5912355] [] (L [2444,15599] [226276865,170138379])) (C (P (F [47336,5760366] [] (L [2418,15040] [1059906329,64433939])) (K 2 (P (F [46970,5557230] [] (L [2381,14285] [67325697,740582667])) (K 3 (P (F [46494,5390928] [391976258109,158576158623] (L [2333,13579] [41091441,452005851])) (C (P (F [46262,5232759] [] (L [2310,13049] [249632249,427047603])) (K 3 (P (F [45807,5007963] [] (L [2265,12244] [937508521,1036965187])) (K 4 (P (F [45257,4865218] [] (L [2210,11611] [585434321,642509691])) (P (F [45150,4729760] [125572727269,402721188567] (L [2200,11234] [411188417,1044711883])) (K 4 (P (F [44623,4598681] [] (L [2149,10669] [882241785,429031091])) (P (F [44520,4514878] [99573010793,88897421699] (L [2139,10426] [329036473,141040499])) (K 2 (P (F [44214,4412962] [] (L [2110,10052] [801552457,700902051])) (C (P (F [44014,4314678] [] (L [2091,9739] [96252673,1058779403])) (K 2 (P (F [43719,4182499] [] (L [2063,9315] [1007964569,652528147])) (K 3 (P (F [43335,4073627] [243748392529,26083647099] (L [2027,8913] [685592137,584792099])) (C (P (F [43146,4020837] [] (L [2009,8721] [809413489,787373403])) (P (F [43053,3969178] [296548952087,34119739645] (L [2000,8572] [783235001,499410035])) (C (P (F [42868,3836596] [] (L [1983,8215] [281434033,776867227])) (K 5 (P (F [42328,3679035] [] (L [1934,7680] [650682457,200785619])) (K 3 (P (F [41979,3589120] [52139027583,7715962229] (L [1902,7369] [859397033,177738819])) (C (P (F [41807,3502808] [] (L [1886,7134] [254146273,476701867])) (K 3 (P (F [41471,3419242] [] (L [1856,6852] [1008630769,659856347])) (C (P (F [41306,3352067] [] (L [1841,6664] [682860489,554743971])) (K 2 (P (F [41062,3236256] [] (L [1820,6358] [272841617,682350651])) (K 5 (P (F [40586,3149626] [] (L [1778,6045] [135789001,334225443])) (P (F [40508,3033189] [270402569579,544213586841] (L [1771,5799] [472683553,561704811])) (K 8 (P (F [39829,2900106] [187706570413,179500772975] (L [1712,5360] [507699793,946883451])) (K 2 (P (F [39610,2816799] [293063480083,46795504593] (L [1693,5149] [24927185,274199035])) (K 4 (P (F [39252,2736748] [] (L [1663,4913] [1156765489,1129884699])) (K 2 (P (F [39043,2679031] [] (L [1645,4758] [143287793,416712155])) (K 2 (P (F [38836,2641496] [] (L [1628,4642] [596731113,766774403])) (P (F [38768,2604873] [19617102473] (L [1622,4561] [654012161,237412363])) (K 2 (P (F [38566,2533871] [70193596761,101965402067] (L [1605,4391] [945527833,1125177619])) (K 4 (P (F [38236,2465503] [] (L [1578,4200] [238667425,306434539])) (K 2 (P (F [38042,2416111] [] (L [1562,4074] [424858489,35629107])) (K 2 (P (F [37851,2383950] [] (L [1546,3979] [609553929,907825379])) (P (E 5 R (L [1541,3914] [535593257,94257987])) R))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (G [1365,2709,21028] [] S)) (K 4 (P (G [9410,48869,6765482] [] (G [1339,2623,19497] [198014702289,106976303419] S)) (P (G [9392,48452,6539338] [] (G [1334,2593,18737] [] S)) (C (P (G [9357,47772,6218607] [] (G [1324,2542,17616] [293053545321,222933455555] S)) (K 2 (P (G [9304,46852,5885170] [] (G [1309,2472,16393] [260950438265,210414491059] S)) (K 3 (P (E 4 (K 2 (P (F [45964,5574607] [22627603161] (L [2379,14945] [281185823,568316757])) (K 2 (P (F [45599,5429056] [] (L [2342,14324] [1025134783,1177573429])) (C (P (F [45360,5289491] [] (L [2317,13810] [830686887,301010221])) (K 2 (P (F [45009,5102960] [] (L [2282,13118] [159198911,488824373])) (K 3 (P (F [44553,4950253] [317830601987,481612230433] (L [2236,12469] [1156713679,100213989])) (C (P (F [44331,4805013] [] (L [2213,11982] [599197895,279358605])) (K 3 (P (F [43895,4598593] [] (L [2170,11243] [163215511,533006973])) (K 4 (P (F [43368,4467516] [] (L [2118,10662] [50321391,553535301])) (P (F [43265,4343131] [4390862939,48299492329] (L [2108,10316] [993933823,834362869])) (K 4 (P (F [42760,4222767] [] (L [2059,9797] [616155719,465894669])) (P (F [42661,4145814] [400715500247,24943916861] (L [2050,9574] [1012901639,1043008845])) (K 2 (P (F [42369,4052229] [] (L [2022,9230] [802206967,1250094749])) (C (P (F [42177,3961979] [] (L [2003,8943] [177068607,685391029])) (K 2 (P (F [41894,3840606] [] (L [1977,8553] [444294439,1100147885])) (K 3 (P (F [41526,3740633] [313011930095,552318477125] (L [1942,8185] [1063360503,335692701])) (C (P (F [41345,3692159] [] (L [1925,8009] [808060751,52122725])) (P (F [41256,3644722] [529326687401,550962967363] (L [1917,7871] [467085319,88483917])) (C (P (F [41079,3522978] [] (L [1900,7543] [1031366415,1246121381])) (K 5 (P (F [40561,3378297] [] (L [1853,7052] [810790887,82154221])) (K 3 (P (F [40226,3295731] [100943363649,494343539915] (L [1822,6767] [435382679,1002118525])) (C (P (F [40062,3216475] [] (L [1808,6550] [1056203359,256964117])) (K 3 (P (F [39740,3139740] [] (L [1779,6292] [323059151,1028923365])) (C (P (F [39581,3078056] [] (L [1764,6119] [1105044599,794217757])) (K 2 (P (F [39347,2971712] [] (L [1744,5838] [1168429103,229083653])) (K 5 (P (F [38892,2892163] [] (L [1703,5551] [789557367,1110949149])) (P (F [38817,2785244] [594084163669,581618836391] (L [1697,5325] [899373855,1056566869])) (K 8 (P (F [38166,2663040] [434804611987,677644148561] (L [1640,4922] [470030703,120883141])) (K 2 (P (F [37956,2586543] [101142234285,420789298031] (L [1622,4728] [907243247,1143130181])) (K 4 (P (F [37614,2513036] [] (L [1593,4511] [325254927,1053076901])) (K 2 (P (F [37413,2460037] [] (L [1576,4369] [498723663,436505701])) (K 2 (P (F [37215,2425570] [] (L [1560,4262] [355311063,121330749])) (P (F [37150,2391940] [21891168951] (L [1554,4189] [1135010111,1123838389])) R))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (G [1290,2399,15189] [] S)) (U 0)))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_24 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨313,1,false⟩],315,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (E 4 (C (P (F [53989,8806367] [] (L [3032,27780] [879622377,1058842115])) (K 6 (P (F [52835,8283734] [34074936435,17218633457] (L [2904,25026] [382802809,979454387])) (K 2 (P (F [52363,7901775] [275882227553,122157140267] (L [2852,23447] [371171089,851505467])) (K 4 (P (F [51603,7630081] [] (L [2770,21988] [1019276441,440785811])) (P (F [51455,7500391] [] (L [2754,21491] [638242089,557909955])) (C (P (F [51162,7291466] [] (L [2723,20655] [811893489,313824347])) (K 2 (P (F [50733,7013318] [] (L [2677,19535] [1055857345,843175755])) (K 3 (P (F [50177,6750083] [75331888607,35886403733] (L [2619,18392] [939000721,634878395])) (K 2 (P (F [49772,6536360] [14661830607] (L [2577,17523] [1006667897,302091827])) (K 2 (P (F [49376,6365698] [] (L [2536,16796] [577673945,968785875])) (C (P (F [49118,6202055] [] (L [2509,16193] [700494001,165555483])) (K 2 (P (F [48737,5983343] [] (L [2471,15381] [374971353,893308371])) (K 3 (P (F [48244,5804290] [91583360693,150025066439] (L [2421,14620] [417896777,288362531])) (C (P (F [48003,5633993] [] (L [2397,14049] [761667729,838466491])) (K 3 (P (F [47531,5391960] [] (L [2350,13183] [6530497,71835467])) (K 4 (P (F [46960,5238270] [] (L [2294,12501] [712761513,300498115])) (P (F [46849,5092425] [89340542237,73652039231] (L [2283,12096] [961848729,886206483])) (K 4 (P (F [46302,4951295] [] (L [2230,11487] [112230161,157406267])) (P (F [46195,4861067] [346514028033,71874558475] (L [2220,11226] [188316753,994358779])) (K 2 (P (F [45878,4751336] [] (L [2189,10823] [655746529,750458795])) (C (P (F [45670,4645516] [] (L [2169,10486] [1004397657,277119187])) (K 2 (P (F [45364,4503202] [] (L [2140,10029] [411240881,215147675])) (K 3 (P (F [44965,4385982] [279494521769,114498854467] (L [2103,9597] [507879649,201048619])) (C (P (F [44770,4329145] [] (L [2085,9390] [334393929,446956707])) (P (F [44673,4273524] [37006605183,407072657013] (L [2076,9230] [566146513,841984123])) (C (P (F [44481,4130776] [] (L [2058,8845] [749680649,706608611])) (K 5 (P (F [43921,3961134] [] (L [2006,8269] [28623729,314861019])) (K 3 (P (F [43558,3864324] [199737568167,94564266029] (L [1973,7934] [115975105,198600651])) (C (P (F [43381,3771394] [] (L [1957,7681] [657787321,772907507])) (K 3 (P (F [43032,3681421] [] (L [1926,7377] [32582729,358410019])) (C (P (F [42860,3609094] [] (L [1911,7175] [848366689,715029547])) (K 2 (P (F [42607,3484404] [] (L [1888,6845] [301455977,84639235])) (K 5 (P (F [42113,3391131] [] (L [1845,6508] [478757217,957827371])) (P (F [42033,3265766] [229263397299,264242313905] (L [1837,6244] [368338681,820348979])) (K 8 (P (F [41327,3122478] [367387812261,538453795863] (L [1776,5771] [466054313,818095427])) (K 2 (P (F [41100,3032784] [245590929691,340441121833] (L [1757,5544] [618324905,338820931])) (K 4 (P (F [40730,2946595] [] (L [1725,5290] [181708297,921665763])) (K 2 (P (F [40512,2884452] [] (L [1707,5123] [810312777,296436515])) (K 2 (P (F [40298,2844039] [] (L [1689,4998] [253817729,637744011])) (P (F [40227,2804607] [33644185633] (L [1683,4911] [726298329,449403091])) (K 2 (P (F [40017,2728161] [507457172337,601400565211] (L [1665,4728] [84231729,926549019])) (K 4 (P (F [39675,2654552] [] (L [1637,4522] [667884793,883979699])) (K 2 (P (F [39474,2601372] [] (L [1621,4386] [1071673873,1017157563])) (K 2 (P (F [39276,2566745] [] (L [1604,4285] [466276385,820538219])) (P (F [39210,2532916] [502293923353,337796729619] (L [1599,4214] [880569153,1069256651])) (K 2 (P (F [39016,2483332] [120047512815,10738028101] (L [1583,4091] [284722673,977698395])) (K 2 (P (F [38825,2443084] [326534562141,285104886271] (L [1568,3985] [441311641,545926035])) (C (P (F [38698,2419403] [] (L [1557,3921] [986729249,82766699])) (P (F [38636,2365723] [] (L [1552,3821] [802484537,210325875])) R)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (G [1434,3051,28135] [] S)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_25 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨307,1,false⟩],309,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (E 4 (C (P (F [55038,9677992] [] (L [3120,31118] [21678497])) (P (F [54862,9494812] [25287101433] (L [3100,30334] [61456833])) (C (P (F [54514,8978478] [] (L [3061,28323] [54815401])) (K 6 (P (F [53349,8445631] [14453862067] (L [2932,25515] [43667257])) (K 2 (P (F [52872,8056207] [7738126881] (L [2880,23905] [37782481])) (K 4 (P (F [52105,7779203] [] (L [2797,22418] [61873113])) (P (F [51955,7646978] [] (L [2781,21911] [23960169])) (C (P (F [51660,7433970] [] (L [2749,21059] [95097521])) (K 2 (P (F [51226,7150386] [] (L [2703,19917] [58252289])) (K 3 (P (F [50665,6882007] [18429467423] (F [2644,18752] [] S)) (K 2 (P (F [50256,6664107] [] (L [2602,17866] [95180985])) (K 2 (P (F [49856,6490109] [] (L [2560,17124] [93150745])) (C (P (F [49595,6323268] [] (L [2534,16509] [29320561])) (K 2 (P (F [49211,6100281] [] (L [2495,15681] [37517593])) (K 3 (P (F [48713,5917729] [28383707253] (L [2444,14906] [48511369])) (C (P (F [48469,5744104] [] (L [2420,14324] [70613841])) (K 3 (P (F [47993,5497341] [] (L [2373,13440] [37952769])) (K 4 (P (F [47417,5340647] [] (L [2316,12746] [45553769])) (P (F [47304,5191951] [17828703965] (L [2305,12332] [53071321])) (K 4 (P (F [46752,5048063] [] (L [2251,11712] [39918033])) (P (F [46644,4956071] [10013999553] (L [2241,11445] [13810449])) (K 2 (P (F [46324,4844196] [] (L [2210,11034] [73918625])) (C (P (F [46115,4736308] [] (L [2190,10691] [67351449])) (K 2 (P (F [45805,4591213] [] (L [2161,10225] [44930545])) (K 3 (P (F [45403,4471702] [38089806441] (L [2123,9784] [118689])) (C (P (F [45205,4413753] [] (L [2105,9574] [29503497])) (P (F [45108,4357045] [16559929535] (L [2096,9410] [59830801])) (C (P (F [44914,4211507] [] (L [2078,9018] [44988745])) (K 5 (P (F [44348,4038550] [] (L [2026,8431] [65895985])) (K 3 (P (F [43982,3939848] [3758761703] (L [1993,8090] [63927809])) (C (P (F [43803,3845102] [] (L [1976,7831] [41294969])) (K 3 (P (F [43450,3753370] [] (L [1945,7521] [89401225])) (C (P (F [43277,3679630] [] (L [1929,7315] [36947745])) (K 2 (P (F [43021,3552503] [] (L [1906,6979] [84662057])) (K 5 (P (F [42523,3457407] [] (L [1862,6636] [15516705])) (P (F [42441,3329592] [40650400755] (L [1855,6366] [6285241])) (K 8 (P (F [41729,3183504] [24016981605] (L [1794,5884] [95880425])) (K 2 (P (F [41500,3092057] [33917219163] (L [1774,5652] [87642473])) (K 4 (P (F [41126,3004183] [] (F [1742,5393] [17517011958601] S)) (K 2 (P (F [40906,2940826] [] (L [1723,5223] [46440969])) (K 2 (P (F [40690,2899623] [] (L [1705,5095] [65307841])) (P (F [40618,2859420] [] (L [1699,5007] [13091737])) (K 2 (P (F [40407,2781481] [9408526641] (L [1682,4820] [84056561])) (K 4 (P (F [40061,2706432] [] (L [1653,4610] [93462329])) (K 2 (P (F [39858,2652213] [] (L [1636,4472] [62106321])) (K 2 (P (F [39658,2616909] [] (L [1620,4368] [9092833])) (P (F [39592,2582419] [49155254489] (L [1614,4296] [33364865])) (K 2 (P (F [39395,2531866] [18801327663] (L [1599,4171] [38569521])) (K 2 (P (F [39202,2490831] [] (L [1583,4063] [43810649])) (C (P (F [39075,2466687] [] (L [1573,3997] [69165665])) (P (F [39012,2411959] [] (L [1568,3896] [31433081])) (K 5 (P (F [38639,2329177] [54832807255] (L [1538,3691] [31338785])) (K 4 (P (F [38336,2285709] [] (L [1514,3565] [45316209])) R))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (G [1453,3141,31524] [] S)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_26 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨283,1,false⟩],285,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (E 4 (K 4 (P (F [59059,11361507] [] (L [3450,38776] [809782723,139671137])) (K 6 (P (F [57696,10703928] [25919790179] (L [3292,34866] [202980051,284349713])) (C (P (F [57324,10498741] [] (L [3250,33758] [370846683,182451817])) (P (F [57141,10300026] [289930240547,130196214657] (L [3229,32907] [232205115,605825417])) (C (P (F [56779,9739904] [] (L [3189,30725] [320353203,601238961])) (K 6 (P (F [55565,9161868] [6804787329,74852660619] (L [3054,27679] [824065251,296778945])) (K 2 (P (F [55068,8739419] [53341903707,257476127465] (L [2999,25932] [140939499,576119065])) (K 4 (P (F [54269,8438923] [] (L [2913,24319] [558182083,294710369])) (P (F [54113,8295485] [] (L [2896,23769] [278768883,143811441])) (C (P (F [53806,8064413] [] (L [2863,22845] [116522123,307527929])) (K 2 (P (F [53354,7756779] [] (L [2815,21606] [268504315,30901193])) (K 3 (P (F [52770,7465640] [50308799077,194885513815] (L [2754,20342] [375989611,239024025])) (K 2 (P (F [52343,7229261] [11899489205] (L [2710,19381] [139190627,556881473])) (K 2 (P (F [51927,7040507] [] (L [2667,18576] [772706691,706050209])) (C (P (F [51656,6859517] [] (L [2639,17909] [330334923,711037881])) (K 2 (P (F [51256,6617620] [] (L [2598,17011] [567522435,397454241])) (K 3 (P (F [50737,6419586] [102025136055,346801019101] (L [2546,16170] [144108883,610982289])) (C (P (F [50483,6231237] [] (L [2521,15539] [849488747,576437401])) (K 3 (P (F [49987,5963546] [] (L [2471,14580] [280364795,161366473])) (K 4 (P (F [49387,5793564] [] (L [2412,13827] [907253747,237636977])) (P (F [49269,5632258] [158577275823,99874398341] (L [2401,13378] [57329091,630620001])) (K 4 (P (F [48694,5476168] [] (L [2345,12705] [814170347,187935001])) (P (F [48582,5376374] [9161671483,100778386313] (L [2334,12416] [635386795,169746777])) (K 2 (P (F [48249,5255011] [] (L [2302,11970] [249279963,793648745])) (C (P (F [48030,5137973] [] (L [2282,11598] [904687107,209403937])) (K 2 (P (F [47708,4980574] [] (L [2251,11092] [949700683,704553273])) (K 3 (P (F [47289,4850928] [111908996595,338617634161] (L [2212,10614] [453790171,120614761])) (C (P (F [47083,4788065] [] (L [2192,10386] [226664915,544883217])) (P (F [46981,4726548] [213460485701,87885559031] (L [2183,10208] [334789547,760038745])) (C (P (F [46780,4568667] [] (L [2164,9783] [18453395,202987345])) (K 5 (P (F [46190,4381042] [] (L [2110,9146] [672003595,572531577])) (K 3 (P (F [45809,4273970] [275756973949,180823951967] (L [2075,8776] [972325883,953430473])) (C (P (F [45622,4171189] [] (L [2058,8495] [106711459,199610625])) (K 3 (P (F [45255,4071677] [] (L [2025,8159] [647169875,299360657])) (C (P (F [45075,3991684] [] (L [2009,7935] [104449115,174724841])) (K 2 (P (F [44808,3853775] [] (L [1986,7571] [156731955,749836081])) (K 5 (P (F [44289,3750615] [] (L [1940,7198] [340270683,820331241])) (P (F [44204,3611960] [474411242049,113634840779] (L [1932,6906] [962978403,850608193])) (K 8 (P (F [43463,3453483] [27166381575,298830197325] (L [1868,6383] [538223219,75162865])) (K 2 (P (F [43224,3354280] [513637714745,311314338675] (L [1848,6132] [559652339,310883185])) (K 4 (P (F [42834,3258955] [] (L [1814,5850] [925559443,438999633])) (K 2 (P (F [42605,3190224] [] (L [1795,5666] [296642259,340418577])) (K 2 (P (F [42380,3145528] [] (L [1776,5528] [957457979,789883529])) (P (F [42306,3101916] [22118586267] (L [1770,5432] [869473539,796270113])) (K 2 (P (F [42085,3017366] [87314688011,397365053049] (L [1752,5229] [701748555,899726137])) (K 4 (P (F [41725,2935953] [] (L [1722,5001] [311844835,507646913])) (K 2 (P (F [41513,2877136] [] (L [1704,4851] [861639403,710094617])) (K 2 (P (F [41305,2838838] [] (L [1687,4739] [764531611,616124329])) (P (F [41236,2801423] [396435972547,255451901281] (L [1682,4661] [800653435,39248969])) (K 2 (P (F [41032,2746583] [299949210389,337826425319] (L [1665,4524] [425136651,779641465])) (K 2 (P (F [40831,2702068] [385426954607,52518608325] (L [1649,4407] [128138819,435311585])) (C (P (F [40698,2675876] [] (L [1638,4336] [212508955,389167657])) (P (F [40632,2616507] [] (L [1633,4226] [903480995,196136705])) (K 5 (P (F [40244,2526705] [259132036941,387635814479] (L [1602,4004] [830615899,368836073])) (K 4 (P (F [39929,2479550] [] (L [1577,3868] [791901387,917191865])) (P (F [39867,2456556] [255362617369,299409858835] (L [1572,3820] [853190451,617156145])) (C (P (F [39743,2418936] [] (L [1562,3738] [202246587,276281609])) (K 2 (P (F [39560,2374889] [] (L [1548,3636] [919270739,369823889])) (K 2 (P (F [39380,2346146] [] (L [1534,3560] [212557843,389705425])) (P (F [39320,2297340] [275834135519,454453047957] (L [1529,3475] [958201507,798062337])) (K 5 (P (F [38968,2243046] [156247939051,405484938009] (L [1502,3332] [132283915,480907641])) (C (P (F [38853,2210205] [] (L [1493,3264] [715925443,81456481])) R))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (G [1534,3510,40146] [] S)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_27 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨277,1,false⟩],279,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (E 4 (C (P (F [60956,13129732] [] (F [3636,46725] [38188770477269,42232614499239] S)) (P (F [60740,12591995] [205274570335,91365170709] (L [3610,44494] [681545357,821565071])) (K 4 (P (F [59695,11607605] [] (L [3487,39616] [106308621,215761423])) (K 6 (P (F [58318,10935782] [16368648685] (L [3328,35621] [361506557,162038495])) (C (P (F [57942,10726150] [] (L [3285,34489] [20638453,227022983])) (P (F [57756,10523132] [55424161069,10783991535] (L [3264,33620] [414720661,747393639])) (C (P (F [57391,9950877] [] (L [3223,31390] [890783773,262287423])) (K 6 (P (F [56164,9360320] [119786807535,51229717061] (L [3087,28278] [298510189,422711855])) (K 2 (P (F [55662,8928720] [140020628341,250914544135] (L [3032,26494] [361725797,164450135])) (K 4 (P (F [54854,8621716] [] (L [2944,24846] [558334605,419880207])) (P (F [54696,8475171] [] (L [2927,24284] [902391517,389972607])) (C (P (F [54385,8239094] [] (L [2894,23340] [487689541,596417911])) (K 2 (P (F [53929,7924796] [] (L [2846,22074] [330914645,779160871])) (K 3 (P (F [53338,7627350] [200229827275,96905535161] (L [2784,20782] [623539045,183495639])) (K 2 (P (F [52907,7385851] [18462915707] (L [2739,19801] [626465005,215681199])) (K 2 (P (F [52487,7193009] [] (L [2696,18978] [930843213,702941263])) (C (P (F [52212,7008099] [] (L [2667,18297] [928696837,679331127])) (K 2 (P (F [51808,6760962] [] (L [2626,17380] [747765581,596354127])) (K 3 (P (F [51283,6558639] [153641217881,171869011155] (L [2573,16520] [535935741,173492703])) (C (P (F [51027,6366209] [] (L [2548,15875] [192571237,211016791])) (K 3 (P (F [50525,6092720] [] (L [2498,14896] [776294613,910173479])) (K 4 (P (F [49919,5919056] [] (L [2438,14126] [619859421,143019775])) (P (F [49800,5754257] [184776615393,20376278443] (L [2427,13668] [221443725,528614159])) (K 4 (P (F [49219,5594785] [] (L [2370,12980] [180983141,83547735])) (P (F [49105,5492830] [22044189077,242486079847] (L [2359,12685] [445137573,128346263])) (K 2 (P (F [48768,5368838] [] (L [2327,12229] [637589237,338047751])) (C (P (F [48548,5249265] [] (L [2306,11849] [609187661,25630415])) (K 2 (P (F [48222,5088456] [] (L [2275,11332] [181715589,91604663])) (K 3 (P (F [47798,4956002] [197481886045,425244343039] (L [2235,10844] [784783221,49914759])) (C (P (F [47590,4891777] [] (L [2216,10611] [578397693,640574175])) (P (F [47487,4828928] [315710798059,375417469465] (L [2206,10429] [642746789,394780823])) (C (P (F [47284,4667627] [] (L [2188,9994] [546109373,285402655])) (K 5 (P (F [46688,4475938] [] (L [2133,9344] [612008645,56661239])) (K 3 (P (F [46303,4366547] [375377578035,406168533553] (L [2098,8966] [616099669,101662503])) (C (P (F [46114,4261540] [] (L [2081,8679] [294855469,382509935])) (K 3 (P (F [45742,4159873] [] (L [2047,8336] [650686461,482117215])) (C (P (F [45560,4078146] [] (L [2031,8107] [59727093,656998023])) (K 2 (P (F [45291,3937251] [] (L [2007,7735] [15408797,169496767])) (K 5 (P (F [44766,3831856] [] (L [1961,7354] [590563445,774397447])) (P (F [44681,3690197] [343054990639,275677556485] (L [1953,7055] [617645677,118668591])) (K 8 (P (F [43931,3528288] [193207234825,57802354531] (L [1888,6521] [630351965,258437759])) (K 2 (P (F [43689,3426936] [482592946359,82611334109] (L [1868,6264] [292988765,361976191])) (K 4 (P (F [43295,3329546] [] (L [1834,5977] [17807037,195877407])) (K 2 (P (F [43064,3259327] [] (L [1814,5789] [174225789,9216863])) (K 2 (P (F [42836,3213662] [] (L [1795,5647] [621442197,160430311])) (P (F [42761,3169105] [13824351029] (L [1789,5550] [456926669,258026319])) (K 2 (P (F [42538,3082724] [132224871109,352073362551] (L [1770,5342] [348156805,15191223])) (K 4 (P (F [42175,2999548] [] (L [1740,5109] [791961197,128872495])) (K 2 (P (F [41961,2939456] [] (L [1723,4956] [598520165,861921367])) (K 2 (P (F [41750,2900329] [] (L [1705,4841] [832707893,577086151])) (P (F [41680,2862104] [26900439693,295904836623] (L [1700,4762] [398603477,570104615])) (K 2 (P (F [41474,2806076] [267383768859,42175897129] (L [1683,4622] [911818437,493668727])) (K 2 (P (F [41270,2760596] [214997239329,22845982571] (L [1666,4503] [227830669,598870543])) (C (P (F [41136,2733838] [] (L [1656,4430] [702510773,98551239])) (P (F [41070,2673182] [] (L [1650,4318] [688871725,902155119])) (K 5 (P (F [40678,2581435] [347988882275,211699821889] (L [1619,4091] [886997621,220639751])) (K 4 (P (F [40359,2533259] [] (L [1594,3952] [831419781,562916919])) (P (F [40296,2509766] [132157910487,225457185853] (L [1589,3903] [622284445,169695039])) (C (P (F [40171,2471332] [] (L [1579,3819] [573512341,586835303])) (K 2 (P (F [39986,2426330] [] (L [1564,3715] [207617149,376521823])) (K 2 (P (F [39804,2396965] [] (L [1550,3637] [553656893,368425375])) (P (F [39744,2347102] [311945213617,274870769307] (L [1545,3550] [415663405,757763823])) (K 5 (P (F [39388,2291632] [642557946085,640648237015] (L [1518,3405] [349712453,32303351])) (C (P (F [39271,2258079] [] (L [1509,3335] [945005325,858724495])) (K 2 (P (F [39098,2212329] [] (L [1496,3239] [314312365,596535791])) R)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (G [1556,3662,47399] [] S)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_28 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨271,1,false⟩],273,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (E 4 (K 2 (P (F [62071,13711122] [159848762539,202006666073] (L [3729,49498] [472650431,533897781])) (C (P (F [61627,13420427] [] (L [3676,47759] [382233847,472366749])) (P (F [61409,12870785] [5377951365,59157465015] (L [3650,45479] [355297503,176066965])) (K 4 (P (F [60352,11864600] [] (L [3525,40493] [513745759,52894997])) (K 6 (P (F [58960,11177902] [11898103167] (L [3365,36410] [27008431,297092741])) (C (P (F [58579,10963630] [] (L [3321,35252] [778452823,165518525])) (P (F [58392,10756116] [195437494335,98965478069] (L [3300,34364] [502180151,858724701])) (C (P (F [58022,10171191] [] (L [3258,32085] [119250191,378700709])) (K 6 (P (F [56782,9567560] [270013133237,182186906311] (L [3121,28905] [384460031,496854773])) (K 2 (P (F [56274,9126404] [23769731799,261467049789] (L [3065,27081] [735020967,620819501])) (K 4 (P (F [55458,8812602] [] (L [2977,25396] [497178207,803703317])) (P (F [55298,8662813] [] (L [2960,24821] [70508111,775589221])) (C (P (F [54984,8421509] [] (L [2926,23856] [327653831,805037965])) (K 2 (P (F [54523,8100253] [] (L [2877,22563] [436290551,133939101])) (K 3 (P (F [53925,7796222] [262340401641,138841120003] (L [2814,21243] [341094951,19838893])) (K 2 (P (F [53490,7549376] [10708349817] (L [2769,20239] [745548927,736627061])) (K 2 (P (F [53065,7352264] [] (L [2725,19399] [726417183,526177877])) (C (P (F [52787,7163260] [] (L [2697,18703] [241925639,795079245])) (K 2 (P (F [52378,6910651] [] (L [2655,17765] [547539231,424623189])) (K 3 (P (F [51848,6703848] [130079971811,316816327873] (L [2602,16886] [703698223,276269317])) (C (P (F [51589,6507159] [] (L [2576,16227] [750296103,788845997])) (K 3 (P (F [51082,6227615] [] (L [2525,15226] [838342135,824300957])) (K 4 (P (F [50468,6050105] [] (L [2465,14439] [840390735,846835557])) (P (F [50348,5881657] [99703886907,309247381129] (L [2453,13970] [440723551,182702101])) (K 4 (P (F [49761,5718655] [] (L [2396,13268] [151294375,731186733])) (P (F [49646,5614443] [61075355703,266884608605] (L [2385,12966] [449195623,275894893])) (K 2 (P (F [49305,5487706] [] (L [2353,12500] [751400535,800994749])) (C (P (F [49082,5365485] [] (L [2331,12111] [867431583,211233493])) (K 2 (P (F [48753,5201116] [] (L [2300,11583] [695453831,185581005])) (K 3 (P (F [48324,5065729] [8058878031,88647658341] (L [2260,11084] [150344023,720732861])) (C (P (F [48114,5000082] [] (L [2240,10846] [381003695,458835077])) (P (F [48010,4935841] [387930050377,370807941155] (L [2231,10660] [503333735,871414125])) (C (P (F [47804,4770970] [] (L [2212,10216] [278355823,262759877])) (K 5 (P (F [47202,4575037] [] (L [2156,9551] [617001799,255660045])) (K 3 (P (F [46812,4463223] [337038786529,64794017451] (L [2121,9164] [184353527,161786013])) (C (P (F [46621,4355891] [] (L [2104,8871] [69766335,767429685])) (K 3 (P (F [46246,4251973] [] (L [2070,8520] [104745519,219149317])) (C (P (F [46062,4168437] [] (L [2053,8287] [246085079,840833085])) (K 2 (P (F [45790,4024422] [] (L [2029,7906] [237544591,746887717])) (K 5 (P (F [45259,3916694] [] (L [1982,7517] [11443671,125880381])) (P (F [45172,3771899] [306488943221,437864798983] (L [1975,7212] [564612479,612428917])) (K 8 (P (F [44415,3606405] [] (L [1909,6666] [496790991,799443941])) (K 2 (P (F [44170,3502809] [271153202637,426124414927] (L [1888,6403] [696989519,202473573])) (K 4 (P (F [43772,3403262] [] (L [1854,6109] [299919215,499957189])) (K 2 (P (F [43538,3331489] [] (L [1834,5917] [168260527,917814405])) (K 2 (P (F [43308,3284813] [] (L [1815,5772] [43309879,476408669])) (P (F [43232,3239270] [27666050071] (L [1809,5672] [618813343,275587029])) (K 2 (P (F [43007,3150976] [286527896903,455288343053] (L [1790,5460] [346194311,75931853])) (K 4 (P (F [42639,3065958] [] (L [1759,5223] [46770943,514480373])) (K 2 (P (F [42423,3004537] [] (L [1742,5066] [881059239,361137709])) (K 2 (P (F [42210,2964543] [] (L [1724,4949] [709525783,340372477])) (P (F [42139,2925471] [164110177887,120121142805] (L [1718,4867] [758993783,884520477])) (K 2 (P (F [41930,2868203] [383604272729,248580275667] (L [1701,4725] [126244423,455637261])) (K 2 (P (F [41725,2821717] [119715462395,171082976969] (L [1685,4603] [458618847,379550357])) (C (P (F [41589,2794365] [] (L [1674,4528] [727583383,539006077])) (P (F [41522,2732367] [] (L [1668,4414] [277521343,253580597])) (K 5 (P (F [41125,2638588] [155183990257,527646933339] (L [1637,4181] [926129367,856909117])) (K 4 (P (F [40803,2589346] [] (L [1611,4039] [885649927,411635277])) (P (F [40740,2565333] [36659145773,403250603503] (L [1606,3989] [83132303,914455333])) (C (P (F [40614,2526048] [] (L [1596,3904] [150899127,726839005])) (K 2 (P (F [40427,2480050] [] (L [1582,3797] [242010927,796017413])) (K 2 (P (F [40242,2450034] [] (L [1567,3717] [754165743,831412037])) (P (F [40181,2399068] [320226010667,434086009817] (L [1562,3629] [909341119,672238389])) (K 5 (P (F [39821,2342369] [302640230055,184659339565] (L [1535,3480] [903043143,602960653])) (C (P (F [39704,2308073] [] (L [1525,3409] [440491615,180150805])) (K 2 (P (F [39529,2261311] [] (L [1512,3310] [130058559,497592757])) (K 3 (P (F [39299,2203246] [296188001885,29710204415] (L [1495,3188] [443489967,213132677])) (K 4 (P (F [39018,2147310] [] (L [1473,3063] [14282767,157110437])) R)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (G [1579,3770,50594] [] S)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_29 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩],253,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩],333,4⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨313,1,false⟩],315,3⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨307,1,false⟩],309,3⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨283,1,false⟩],285,3⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨277,1,false⟩],279,3⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨271,1,false⟩],273,3⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_23,(List.forall_mem_cons.mpr ⟨node_24,(List.forall_mem_cons.mpr ⟨node_25,(List.forall_mem_cons.mpr ⟨node_26,(List.forall_mem_cons.mpr ⟨node_27,(List.forall_mem_cons.mpr ⟨node_28,(by simp)⟩)⟩)⟩)⟩)⟩)⟩) (K 2 (P (G [10401,65413,15906961] [] (G [1636,4080,61894] [112041797097,95183322307] S)) (K 2 (P (G [10321,63938,15085199] [] (G [1611,3942,57358] [111637762297,37122787827] S)) (K 2 (P (G [10244,62987,14322771] [] (G [1586,3840,53244] [167201864961,95179376459] S)) (P (U 5) (K 2 (P (U 4) (C (P (G [10096,60307,12412750] [] (G [1541,3597,44173] [20471761593,225189377523] S)) (P (U 3) (K 4 (P (G [9956,56703,10338606] [] (G [1499,3312,35285] [27643131281,8575010043] S)) (K 6 (P (U 2) (C (P (G [9760,54508,9372693] [] (G [1440,3090,30137] [9394171673,103335888403] S)) (P (U 1) (C (P (G [9698,52501,8179207] [] (G [1422,2948,25801] [278134679521,293066425515] S)) (K 6 (P (E 4 (K 2 (P (F [50919,7472071] [230082240043,221273133017] (L [2773,22172] [1091648955,619422985])) (K 4 (P (F [50180,7215152] [] (L [2693,20792] [161604883,638782161])) (P (F [50036,7092515] [] (L [2678,20322] [192287555,976291553])) (C (P (F [49752,6894951] [] (L [2648,19532] [245460571,422323177])) (K 2 (P (F [49334,6631929] [] (L [2603,18473] [369060555,643051449])) (K 3 (P (F [48794,6383009] [133049157525,206226539367] (L [2547,17392] [551826491,375733641])) (K 2 (P (F [48400,6180909] [7066061285] (L [2506,16570] [632084659,119701937])) (K 2 (P (F [48015,6019527] [] (L [2466,15882] [1030051027,1080717329])) (C (P (F [47764,5864783] [] (L [2440,15312] [954735771,252249513])) (K 2 (P (F [47394,5657965] [] (L [2402,14544] [911745491,918227985])) (K 3 (P (F [46914,5488649] [304617824967,177899930765] (L [2354,13825] [491904675,855465217])) (C (P (F [46679,5327613] [] (L [2331,13285] [19547195,215019145])) (K 3 (P (F [46220,5098742] [] (L [2285,12466] [467166923,583349945])) (K 4 (P (F [45666,4953410] [] (L [2230,11821] [682001731,668789729])) (P (F [45557,4815496] [22379589951,246175489461] (L [2220,11438] [391302931,887717585])) (K 4 (P (F [45025,4682041] [] (L [2168,10863] [381092795,775406089])) (P (F [44921,4596719] [181285553675,17060076153] (L [2158,10615] [794790267,770592073])) (K 2 (P (F [44613,4492955] [] (L [2129,10234] [1117993131,909208921])) (C (P (F [44411,4392890] [] (L [2110,9916] [305102675,1078386321])) (K 2 (P (F [44114,4258315] [] (L [2081,9483] [396608539,946079273])) (K 3 (P (F [43726,4147470] [200977017667,124334511073] (L [2045,9075] [88394155,972335705])) (C (P (F [43536,4093723] [] (L [2027,8880] [755706915,340675201])) (P (F [43441,4041127] [288508220789,2972027911] (L [2018,8728] [340254843,326188617])) (C (P (F [43255,3906141] [] (L [2001,8364] [655001315,371785153])) (K 5 (P (F [42710,3745725] [] (L [1951,7819] [147698907,485816425])) (K 3 (P (F [42358,3654180] [187277563693,392745248495] (L [1919,7503] [319074251,93202105])) (C (P (F [42185,3566303] [] (L [1903,7263] [563939059,508971889])) (K 3 (P (F [41845,3481223] [] (L [1873,6976] [1123315875,967759105])) (C (P (F [41678,3412829] [] (L [1858,6784] [751740715,297047001])) (K 2 (P (F [41432,3294920] [] (L [1836,6473] [924162179,1054811553])) (K 5 (P (F [40952,3206719] [] (L [1794,6154] [689840171,755012569])) (P (F [40874,3088171] [157375351729,537591482523] (L [1787,5904] [882321331,594562225])) (K 8 (P (F [40188,2952676] [389323413527,578947261693] (L [1727,5457] [353345219,470182753])) (K 2 (P (F [39967,2867859] [266231384361,432138785987] (L [1708,5242] [216047683,98781409])) (K 4 (P (F [39607,2786357] [] (L [1678,5002] [547588579,329116609])) (K 2 (P (F [39395,2727594] [] (L [1660,4844] [419565859,59738241])) (K 2 (P (F [39187,2689379] [] (L [1642,4726] [579089675,675628665])) (P (F [39118,2652091] [35798176363] (L [1637,4644] [589550163,790694033])) (K 2 (P (F [38914,2579802] [50716165595,557877821545] (L [1620,4471] [1037284891,21418281])) (K 4 (P (F [38581,2510195] [] (L [1592,4276] [657038387,394192945])) (K 2 (P (F [38385,2459908] [] (L [1576,4148] [776899259,573790985])) (K 2 (P (F [38193,2427163] [] (L [1560,4052] [511433579,1070283161])) (P (F [38129,2395174] [505524298771,75961892049] (L [1555,3985] [877142859,537599033])) (K 2 (P (F [37940,2348287] [483667551557,473305741815] (L [1539,3868] [1025716443,1033036905])) R))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (G [1382,2798,22574] [] S)) (U 0)))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_30 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩],213,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨223,1,true⟩],295,3⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩],253,4⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_20,(List.forall_mem_cons.mpr ⟨node_29,(by simp)⟩)⟩) (K 5 (P (E 4 (C (Q (Q (C (Q (K 2 (Q (Q (K 4 (Q (K 2 (Q (K 2 (Q (K 2 (Q (Q (K 2 (Q (C (Q (Q (K 4 (P (F [66531,14418415] [] (L [3886,49209] [449088399,329600805])) (U 0))))))))))))))))))))))))) (G [1798,5061,111881] [] (G [296,338,501] [] S))) (C (P (G [10840,74590,23878724] [] (G [1777,4950,105192] [152428664673,78820208235] (G [291,328,463] [] S))) (P (G [10809,73623,22679792] [] (G [1766,4865,99038] [] (G [288,321,432] [] S))) (C (P (G [10747,72067,21550508] [] (G [1746,4721,92491] [72447287513,48791323731] (G [283,309,396] [] S))) (K 2 (P (G [10656,70860,20005053] [] (G [1717,4583,83703] [84510716937,142547873123] (G [276,296,350] [] S))) (P (G [10626,69146,18603921] [] (G [1707,4454,77194] [] (G [274,286,320] [] S))) (K 4 (P (G [10483,66959,17047700] [] (E 4 (K 2 (P (L [4226,67919] [109763175825,122499719035]) (K 2 (P (L [4177,64889] [72608427303,147755571309]) (K 2 (P (L [4131,62973] [146003967957,87190346471]) (P (L [4115,61154] [84076236575,56922430293]) (K 2 (P (L [4070,58978] [110454533069,130104648719]) (C (P (L [4041,57728] [135135918585,184620846387]) (P (L [4027,55363] [159482337603,18473369569]) (K 4 (P (L [3958,51035] [111828314301,145216242271]) (K 6 (P (L [3866,48081] [134292764715,175346153817]) (C (P (L [3842,47160] [117914208567,212161079197]) (P (L [3829,46267] [176084784409,201100284435]) (C (P (L [3805,43751] [91725717221,141066717399]) (K 6 (P (L [3724,41155] [193385734995,174431697873]) (K 2 (P (L [3690,39257] [184791827713,79898717771]) (K 4 (P (L [3637,37907] [13136658499,144503243489]) (P (L [3626,37263] [24873989445,56634840887]) (C (P (L [3606,36225] [110031471089,125450966939]) (K 2 (P (L [3575,34843] [69511004295,113683918221]) (K 3 (P (L [3536,33535] [138942604095,9515343989]) (K 2 (P (L [3508,32473] [144851587949,74514166383]) (K 2 (P (L [3480,31625] [115650731619,187262832769]) (C (P (L [3462,30812] [74786146927,171710487173]) (K 2 (P (L [3435,29726] [1120356509,12323921599]) (K 3 (P (L [3400,28836] [149211937877,122478015591]) (C (P (L [3383,27990] [104977044737,69852277067]) (K 3 (P (L [3350,26788] [128918748281,116231973043]) (K 4 (P (L [3310,26024] [6218637499,68405012489]) (P (L [3302,25300] [3096757373,34064331103]) (K 4 (P (L [3263,24598] [150530381567,136980896181]) (P (L [3256,24150] [200446830945,35124710315]) (K 2 (P (L [3233,23605] [155201093623,188358728797]) (C (P (L [3219,23079] [71024428515,130331584641]) (K 2 (P (L [3197,22372] [96654051665,195278396283]) (K 3 (P (L [3169,21790] [138167969609,994364643]) (C (P (L [3155,21507] [150147885717,132773441831]) (P (L [3148,21231] [27653615839,87210731221]) (C (P (L [3135,20522] [65980481163,74848163769]) (K 5 (P (L [3095,19679] [118232548687,215662820517]) (K 3 (P (L [3070,19198] [170200934343,136377933709]) (C (P (L [3057,18736] [202399719539,56606484849]) (K 3 (P (L [3033,18289] [116537563371,197017982041]) (C (P (L [3021,17930] [188943700663,125569320221]) (K 2 (P (L [3003,17311] [72045813093,141566814999]) (K 5 (P (L [2968,16847] [67887609609,95826576675]) (P (L [2962,16224] [44809937363,58951224977]) (K 8 (P (L [2913,15513] [198132177157,9663518647]) (K 2 (P (L [2896,15067] [124954769915,72628211017]) (K 4 (P (L [2870,14639] [121932317877,39381238599]) (K 2 (P (L [2855,14330] [93269607467,158049510105]) (K 2 (P (L [2840,14129] [78558072857,213201672403]) (P (L [2835,13933] [8743219939,96175419329]) (K 2 (P (L [2820,13553] [57914442321,203100779515]) (K 4 (P (L [2796,13188] [166341447955,93923583441]) (K 2 (P (L [2782,12924] [82330767745,37722273163]) (K 2 (P (L [2768,12752] [38400065367,205421676029]) (P (L [2763,12583] [67515709881,91735679667]) (K 2 (P (L [2750,12337] [127259307919,97978129061]) (K 2 (P (L [2736,12137] [120704264701,25872653663]) (C (P (L [2727,12020] [71391582377,134370277123]) (P (L [2723,11753] [51881678451,136740376945]) (K 5 (P (L [2697,11349] [57428463991,197755017885]) (K 4 (P (L [2676,11138] [70072578001,119861228987]) (P (L [2671,11034] [61755871643,28377459049]) (C (P (L [2663,10865] [48294965671,97286536365]) (K 2 (P (L [2651,10667] [172788610965,164842376551]) (K 2 (P (L [2639,10538] [110632502347,132062310777]) (P (L [2635,10319] [57119839757,194360151311]) (K 5 (P (L [2611,10075] [206020013489,96429718299]) (C (P (L [2604,9928] [215379287293,199381730143]) (K 2 (P (L [2592,9727] [155033138483,186511222257]) (K 3 (P (L [2577,9477] [99857013419,13531932569]) (K 4 (P (L [2559,9236] [86979988133,88863697431]) (K 3 (P (L [2544,9005] [29075979805,102856734847]) (K 4 (P (L [2526,8782] [53417456479,153633935253]) (K 3 (P (L [2512,8614] [89241532951,113740690429]) (K 2 (P (L [2502,8474] [132025257541,150403574903]) (K 2 (P (L [2492,8360] [102179387771,39078050441]) (C (P (L [2485,8227] [114478661447,174370060877]) (K 3 (P (L [2472,8075] [161797769215,43943117301]) (K 2 (P (L [2462,7968] [79112386349,2320077807]) R))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (L [263,266,270] [1399395,1672001]))) (U 1))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_31 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨181,1,false⟩],183,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨181,1,true⟩],731,3⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_14,(by simp)⟩) (E 4 (K 4 (Q (Q (C (Q (Q (K 5 (Q (K 5 (Q (C (Q (Q (C (Q (K 2 (Q (Q (K 4 (Q (K 2 (Q (K 2 (Q (K 2 (Q (Q (K 2 (Q (C (Q (Q (K 4 (Q (K 6 (Q (C (Q (Q (C (Q (K 6 (Q (K 2 (Q (K 4 (Q (Q (C (Q (K 2 (Q (K 3 (Q (K 2 (Q (K 2 (Q (C (Q (K 2 (Q (K 3 (Q (C (Q (K 3 (Q (K 4 (P (F [61754,9058445] [] (L [3016,21619] [314903229,342329759])) (P (F [61607,8806238] [258130462657,204799827787] (L [3002,20917] [359552365,209149103])) (K 4 (P (F [60888,8562185] [] (L [2932,19865] [594536133,296685943])) (P (F [60747,8406155] [70552244213,234163926407] (L [2919,19413] [521958917,122657719])) (K 2 (P (F [60331,8216399] [] (L [2879,18716] [118591061,55859367])) (C (P (F [60058,8033406] [] (L [2853,18134] [497530797,478269551])) (K 2 (P (F [59655,7787306] [] (L [2815,17343] [538383717,303330519])) (K 3 (P (F [59131,7584600] [106956653757,32766840863] (L [2766,16596] [8629461,94924071])) (C (P (F [58874,7486311] [] (L [2742,16239] [331315037,522859647])) (P (F [58746,7390127] [235931020427,277761108473] (L [2730,15961] [26833797,295171767])) (C (P (F [58494,7143275] [] (L [2706,15296] [7588253,83470783])) (K 5 (P (F [57757,6849917] [] (L [2639,14300] [460039589,65866263])) (K 3 (P (F [57280,6682506] [259871105747,116563663633] (L [2595,13721] [152870069,432928455])) (C (P (F [57047,6521804] [] (L [2574,13282] [338174477,598313487])) (K 3 (P (F [56588,6366214] [] (L [2533,12757] [168086493,600309119])) (C (P (F [56362,6241141] [] (L [2513,12407] [270616917,479501479])) (K 2 (P (F [56029,6025516] [] (L [2483,11837] [78807933,242566111])) (K 5 (P (F [55380,5864222] [] (L [2426,11255] [465200213,122633127])) (P (F [55274,5647430] [263327133263,279444196709] (L [2416,10798] [114337357,9068623])) (K 8 (P (F [54347,5399645] [37812099817,77551033603] (L [2336,9980] [449563325,574948511])) (K 2 (P (F [54048,5244538] [42042656471,120341229885] (L [2310,9587] [442094013,492786079])) (K 4 (P (F [53560,5095493] [] (L [2269,9148] [446851869,545122495])) (K 2 (P (F [53274,4988031] [] (L [2245,8859] [528437597,193923199])) (K 2 (P (F [52993,4918146] [] (L [2221,8643] [130457461,186389767])) (P (F [52900,4849957] [24737950101] (L [2213,8493] [373601069,363684847])) (K 2 (P (F [52624,4717760] [150628830757,213486634903] (L [2190,8176] [28422501,312647511])) (K 4 (P (F [52174,4590468] [] (L [2153,7820] [186658637,180281551])) (K 2 (P (F [51909,4498505] [] (L [2131,7586] [356917317,180163575])) (K 2 (P (F [51648,4438625] [] (L [2110,7410] [58737429,21790567])) (P (F [51562,4380126] [83131054317,162758930479] (L [2103,7288] [244279221,189786823])) (K 2 (P (F [51307,4294381] [121704303803,199985560585] (L [2082,7074] [497748133,480660247])) (K 2 (P (F [51055,4224780] [83752471041,154610806795] (L [2062,6891] [595956461,312309551])) (C (P (F [50889,4183829] [] (L [2048,6780] [402918933,61860199])) (P (F [50807,4091003] [] (L [2042,6609] [105648013,537806991])) (K 5 (P (F [50322,3950594] [157103088643,149850102817] (L [2003,6260] [268763093,459109415])) (K 4 (P (F [49928,3876866] [] (L [1972,6048] [189052005,206608599])) (P (F [49850,3840913] [305484070391,143822199197] (L [1965,5973] [326536445,470295135])) (C (P (F [49696,3782094] [] (L [1953,5845] [384144245,479659783])) (K 2 (P (F [49467,3713224] [] (L [1935,5686] [83486173,294026751])) (K 2 (P (F [49241,3668283] [] (L [1918,5566] [156276509,470399295])) (P (F [49167,3591974] [201503422609,150034635579] (L [1912,5434] [294456717,117418127])) (K 5 (P (F [48726,3507083] [24514338629,269657724919] (L [1878,5211] [315653797,350586007])) (C (P (F [48582,3455735] [] (L [1867,5104] [590079981,247668271])) (K 2 (P (F [48368,3385720] [] (L [1850,4957] [173615885,36811279])) (K 3 (P (F [48087,3298783] [306229744007,344315523789] (L [1829,4773] [43820253,482022783])) (K 4 (P (F [47743,3215033] [] (L [1803,4586] [308054653,266995423])) (K 3 (P (F [47473,3134546] [] (L [1782,4421] [470224301,177898095])) (K 4 (P (F [47142,3056937] [] (L [1758,4251] [411940229,161094455])) (K 3 (P (F [46882,2998550] [322991081507,371361305985] (L [1738,4124] [527579413,184483175])) (C (U 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (G [2066,6798,239486] [] (G [365,505,1323] [20056836740301,16085108325071] S))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_32 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨163,1,false⟩],165,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨163,1,true⟩],831,3⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_12,(by simp)⟩) (E 4 (C (Q (K 2 (Q (K 2 (Q (Q (K 4 (Q (Q (C (Q (Q (K 5 (Q (K 5 (Q (C (Q (Q (C (Q (K 2 (Q (Q (K 4 (Q (K 2 (Q (K 2 (Q (K 2 (Q (Q (K 2 (Q (C (Q (Q (K 4 (Q (K 6 (Q (C (Q (Q (C (Q (K 6 (Q (K 2 (Q (K 4 (Q (Q (C (Q (K 2 (Q (K 3 (Q (K 2 (Q (K 2 (Q (C (Q (K 2 (Q (K 3 (Q (C (Q (K 3 (Q (K 4 (Q (Q (K 4 (Q (Q (K 2 (Q (C (Q (K 2 (Q (K 3 (Q (C (Q (Q (C (Q (K 5 (Q (K 3 (Q (C (Q (K 3 (Q (C (Q (K 2 (Q (K 5 (Q (Q (K 8 (Q (K 2 (Q (K 4 (Q (K 2 (P (F [56139,5538856] [] (L [2365,9838] [449368779,442455737])) (K 2 (P (F [55842,5461254] [] (L [2341,9597] [140107635,416033777])) (P (F [55744,5385535] [27673295571] (L [2332,9431] [168673147,167679305])) (K 2 (P (F [55453,5238740] [14142086851,155562955361] (L [2308,9079] [329684739,251081505])) (K 4 (P (F [54979,5097391] [] (L [2269,8683] [446637147,412407785])) (K 2 (P (F [54700,4995273] [] (L [2246,8423] [477817763,192819457])) (K 2 (P (F [54426,4928780] [] (L [2223,8228] [484229843,263352337])) (P (F [54335,4863821] [210665844027,285303008649] (L [2216,8092] [540546739,320263089])) (K 2 (P (F [54066,4768607] [116386039645,254109446399] (L [2194,7856] [156520899,34004577])) (K 2 (P (F [53800,4691320] [221778212295,21612538253] (L [2173,7653] [61690299,116018185])) (C (P (F [53626,4645847] [] (L [2158,7529] [415508819,69996177])) (P (F [53539,4542770] [] (L [2151,7338] [488674843,312247337])) (K 5 (P (F [53028,4386856] [234809310293,94070153127] (L [2111,6952] [17281171,190092881])) (K 4 (P (F [52612,4304986] [] (L [2078,6716] [64044931,141919137])) (P (F [52530,4265063] [108113025281,102348177163] (L [2071,6633] [447238699,419024857])) (C (P (F [52368,4199748] [] (L [2058,6491] [59961075,96996721])) (K 2 (P (F [52127,4123273] [] (L [2039,6314] [518109259,73450809])) (K 2 (P (F [51889,4073370] [] (L [2021,6181] [473341195,143577209])) (P (F [51810,3988634] [190792709559,236596210909] (L [2015,6034] [63952923,140907049])) (K 5 (P (F [51346,3894368] [196497287075,265592057345] (L [1979,5786] [53734595,28505441])) (C (P (F [51194,3837350] [] (L [1967,5668] [337967675,342193801])) (K 2 (P (F [50969,3759603] [] (L [1950,5504] [280882587,276832937])) (K 3 (P (F [50673,3663065] [317211515377,374910893403] (L [1927,5301] [184694219,343911097])) (K 4 (P (F [50310,3570068] [] (L [1900,5092] [173165739,217097817])) (K 3 (P (F [50026,3480692] [] (L [1878,4909] [536124795,271621705])) (K 4 (P (F [49677,3394513] [] (L [1852,4721] [66245987,166130753])) (K 3 (P (F [49402,3329679] [345574875445,115331548487] (L [1832,4580] [25747923,283227153])) (K 2 (P (F [49200,3275611] [101171957727,287031282325] (L [1817,4468] [289221355,368559385])) (K 2 (P (F [49000,3231525] [] (L [1802,4372] [375908203,196964505])) (C (P (F [48868,3179889] [] (L [1792,4279] [111944243,106236465])) (K 3 (P (F [48607,3121080] [336095327917,312596781423] (L [1773,4155] [90209059,429724545])) (K 2 (P (F [48414,3080067] [394256424343,72501379453] (L [1759,4068] [520814299,103206249])) (C (P (F [48286,3032004] [] (L [1750,3984] [387517427,324665969])) (K 3 (P (F [48034,2984935] [] (L [1732,3881] [220735107,177785761])) (C (P (F [47910,2916665] [] (L [1723,3773] [539634171,310224841])) (K 6 (P (F [47482,2828835] [325919488465,38640917499] (L [1692,3594] [45274123,498015353])) (K 4 (P (F [47183,2751908] [] (L [1671,3452] [470758251,115164825])) (K 5 (P (F [46832,2704403] [] (L [1646,3342] [154743763,14456081])) (P (F [46774,2664874] [204702907145,424488040803] (L [1642,3285] [284317339,314615209])) (K 4 (P (F [46488,2626018] [] (L [1622,3198] [515792987,47971817])) (P (F [46432,2606966] [287541296661,381582949095] (L [1618,3167] [376040979,198425041])) (C (P (F [46319,2588098] [] (L [1610,3129] [34785147,382636617])) (P (F [46263,2551081] [] (L [1606,3077] [151087019,536807001])) (U 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (G [2216,8073,376782] [] (G [405,632,2311] [] S))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_33 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩],153,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨157,1,true⟩],251,3⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨193,1,true⟩],507,3⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨211,1,true⟩],361,3⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩],213,4⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨181,1,false⟩],183,3⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨163,1,false⟩],165,3⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_9,(List.forall_mem_cons.mpr ⟨node_17,(List.forall_mem_cons.mpr ⟨node_19,(List.forall_mem_cons.mpr ⟨node_30,(List.forall_mem_cons.mpr ⟨node_31,(List.forall_mem_cons.mpr ⟨node_32,(by simp)⟩)⟩)⟩)⟩)⟩)⟩) (K 2 (P (E 4 (K 2 (Q (C (Q (K 2 (Q (K 2 (Q (Q (K 4 (Q (Q (C (Q (Q (K 5 (Q (K 5 (Q (C (Q (Q (C (Q (K 2 (Q (Q (K 4 (U 0))))))))))))))))))))))))))))) (G [2272,8484,431047] [] (G [421,677,2745] [] S))) (K 2 (P (U 5) (C (P (G [12008,100053,55925874] [] (G [2180,7742,334885] [77407942265,81527867699] (G [395,599,2005] [] S))) (K 2 (P (G [11868,96641,51600116] [] (G [2129,7347,298266] [19906631681,12446139275] (G [382,558,1724] [] S))) (K 2 (P (G [11734,94481,46737278] [] (G [2082,7061,261102] [89372577537,98867502859] (G [369,527,1458] [] S))) (P (U 4) (K 4 (P (G [11483,88576,39826440] [] (G [1993,6409,208515] [38596097385,47154934851] (G [346,463,1091] [] S))) (P (E 4 (C (Q (Q (K 5 (Q (K 5 (Q (C (Q (Q (C (Q (K 2 (Q (Q (K 4 (Q (K 2 (Q (K 2 (Q (K 2 (Q (Q (K 2 (Q (C (Q (Q (K 4 (Q (K 6 (Q (C (Q (Q (C (Q (K 6 (Q (K 2 (Q (K 4 (Q (Q (C (Q (K 2 (Q (K 3 (P (F [63900,10947026] [104431870055,169156379757] (L [3335,29828] [366154505,34788451])) (K 2 (P (F [63384,10600419] [14843906775] (L [3281,28419] [298974513,626778907])) (K 2 (P (F [62880,10323645] [] (L [3229,27239] [369937553,76401979])) (C (P (F [62551,10058256] [] (L [3196,26261] [558209321,150935875])) (K 2 (P (F [62066,9703557] [] (L [3146,24944] [591868945,521191739])) (K 3 (P (F [61438,9413176] [177119317645,94270771471] (L [3083,23710] [293602433,567686027])) (C (P (F [61131,9136995] [] (L [3052,22785] [456859401,367057123])) (K 3 (P (F [60530,8744475] [] (L [2993,21380] [592006201,522701555])) (K 4 (P (F [59803,8495226] [] (L [2921,20275] [209760865,310913963])) (P (F [59661,8258700] [122537494197,224573445575] (L [2907,19616] [300547281,644079355])) (K 4 (P (F [58965,8029821] [] (L [2840,18630] [417584009,600512995])) (P (F [58829,7883492] [14637308281,161010391091] (L [2827,18206] [141388617,224304419])) (K 2 (P (F [58425,7705535] [] (L [2788,17552] [18936153,208297683])) (C (P (F [58161,7533920] [] (L [2763,17006] [453372561,328701883])) (K 2 (P (F [57771,7303121] [] (L [2726,16265] [105852585,498893251])) (K 3 (P (F [57263,7113018] [168636872673,26252313771] (L [2678,15564] [204457433,252576211])) (C (P (F [57014,7020841] [] (L [2655,15229] [570923009,290786443])) (P (F [56891,6930637] [7416365319,81580018509] (L [2643,14968] [63450057,32465443])) (C (P (F [56647,6699134] [] (L [2621,14345] [638262721,366038091])) (K 5 (P (F [55932,6424015] [] (L [2555,13411] [318252777,173354627])) (K 3 (P (F [55471,6267013] [319312376815,264868447045] (L [2513,12868] [349576377,517914227])) (C (P (F [55245,6116303] [] (L [2493,12456] [573054705,314235099])) (K 3 (P (F [54800,5970387] [] (L [2453,11964] [463557505,440736267])) (C (P (F [54582,5853091] [] (L [2433,11636] [396798681,371874387])) (C (U 1)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (G [1980,6278,198058] [] (G [342,451,1026] [] S))) (C (P (G [11365,85892,34964444] [] (G [1953,6119,177484] [126517134033,53617310843] (G [335,436,900] [] S))) (P (G [11327,82993,30887872] [] (G [1940,5883,155215] [] (G [332,417,779] [] S))) (K 5 (P (E 4 (K 5 (Q (C (Q (Q (C (Q (K 2 (Q (Q (K 4 (Q (K 2 (Q (K 2 (Q (K 2 (Q (Q (K 2 (Q (C (Q (Q (K 4 (Q (K 6 (Q (C (Q (Q (C (P (F [65757,13063473] [] (L [3693,41209] [369840379,432088009])) (K 6 (P (F [64351,12288193] [13790236185,151692598035] (L [3537,37124] [568959915,440709209])) (K 2 (P (F [63776,11721590] [150057020515,175802287169] (L [3474,34782] [652436851,631724273])) (K 4 (P (F [62850,11318556] [] (L [3373,32618] [472729227,109402873])) (P (F [62670,11126172] [] (L [3354,31880] [202474555,45526409])) (C (P (F [62313,10816251] [] (L [3316,30640] [111607571,500452049])) (K 2 (P (F [61791,10403642] [] (L [3261,28979] [558598403,326732577])) (U 2))))))))))))))))))))))))))))))))))))))))))))) (G [1865,5397,128331] [] (G [313,371,608] [23823989257435,3041570542953] S))) (U 3)))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem box_0 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,false⟩, ⟨127,1,false⟩],129,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨137,2,true⟩],401,3⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩, ⟨151,1,true⟩],359,3⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨127,1,true⟩],153,4⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_2,(List.forall_mem_cons.mpr ⟨node_5,(List.forall_mem_cons.mpr ⟨node_33,(by simp)⟩)⟩)⟩) (E 2 (E 3 (C (P (G [13021,126945,115936911] [] (G [2563,11091,885014] [20398842337,46424864363] (G [504,969,6755] [] S))) (K 2 (P (G [12828,123238,101931110] [] (E 4 (Q (K 4 (Q (Q (K 2 (Q (K 2 (Q (C (Q (K 2 (Q (K 2 (Q (Q (K 4 (Q (Q (C (Q (Q (K 5 (Q (K 5 (Q (C (Q (Q (C (Q (K 2 (Q (Q (K 4 (Q (K 2 (Q (K 2 (Q (K 2 (Q (Q (K 2 (Q (C (Q (Q (K 4 (Q (K 6 (Q (C (Q (Q (C (Q (K 6 (Q (K 2 (Q (K 4 (Q (Q (C (Q (K 2 (Q (K 3 (Q (K 2 (Q (K 2 (Q (C (Q (K 2 (Q (K 3 (Q (C (U 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (G [482,899,5430] [] S))) (P (G [12766,118171,92480543] [] (G [2464,10023,665327] [] (G [475,850,4786] [] S))) (K 4 (P (G [12474,113378,81877678] [] (G [2352,9288,549514] [39840870705,54892378075] (G [443,760,3688] [] S))) (P (E 4 (K 2 (Q (K 2 (Q (C (Q (K 2 (Q (K 2 (Q (Q (K 4 (Q (Q (C (Q (Q (K 5 (Q (K 5 (Q (C (Q (Q (C (Q (K 2 (Q (Q (K 4 (Q (K 2 (Q (K 2 (Q (K 2 (Q (Q (K 2 (Q (C (Q (Q (K 4 (Q (K 6 (Q (C (Q (Q (C (Q (K 6 (Q (K 2 (Q (K 4 (Q (Q (C (Q (K 2 (U 1))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (G [2332,8988,495663] [] (G [437,731,3282] [1176360606991,1050751413157] S))) (U 2))))))))) (E 3 (Z 3 2 [1228,2590,11264,912889] []) (E 3 (L [365,515,999,7188] []) S))) (E 2 (L [2264,5854,38275,10539719] []) (E 2 (L [1243,2632,11540,958156] []) (E 2 (L [682,1183,3479,87105] []) (E 2 (E 3 (L [374,532,1049,7918] [48258079481,28225785651]) S) (E 2 (L [205,239,316,719] []) S)))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_35 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨131,2,true⟩, ⟨151,1,true⟩],529,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (K 6 (Q (K 2 (Q (K 4 (Q (K 2 (Q (K 2 (Q (Q (K 2 (Q (K 4 (Q (K 2 (Q (K 2 (Q (Q (K 2 (Q (K 2 (Q (C (Q (Q (K 5 (Q (K 4 (Q (Q (C (Q (K 2 (Q (K 2 (Q (Q (K 5 (P (L [4589,31110] [22612970525,37412324179]) (C (P (L [4575,30655] [44122255353,62684105691]) (K 2 (P (L [4555,30034] [19909706883,7676424117]) (K 3 (P (L [4529,29262] [45674977839,9320602505]) (K 4 (P (L [4496,28519] [47435167617,28682690063]) (K 3 (P (L [4471,27805] [25538378893,69591816227]) (K 4 (P (L [4440,27117] [33315044547,14248237357]) (K 3 (P (L [4415,26599] [17445068699,51008854625]) (K 2 (P (L [4397,26167] [17206168477,48380952183]) (K 2 (P (L [4379,25815] [19735504883,5760202117]) (C (P (L [4367,25402] [32333728775,3453763865]) (K 3 (P (L [4344,24933] [20076754011,9513942525]) (K 2 (P (L [4327,24605] [12287026841,64713844719]) (C (P (L [4315,24221] [12129876305,62985188823]) (K 3 (P (L [4293,23845] [24278619297,55734460671]) (C (P (L [4282,23300] [13855301849,11521419275]) (K 6 (P (L [4243,22598] [9670440287,35931392625]) (K 4 (P (L [4217,21983] [28375271605,30354185527]) (K 5 (P (L [4185,21604] [27693153421,22850885503]) (P (L [4180,21288] [29014619391,37387011173]) (K 4 (P (L [4155,20978] [51656152337,4670071451]) (P (L [4150,20826] [8391496963,21863016061]) (C (P (L [4140,20675] [22320348111,34193477625]) (P (L [4135,20379] [31273743841,62237380123]) (K 4 (P (L [4110,19806] [68851458027,52931532977]) (K 6 (P (L [4076,19390] [22135508313,32160239847]) (C (P (L [4066,19254] [3373308425,37106392675]) (P (L [4062,19120] [18454621907,62113939913]) (C (P (L [4052,18728] [38122636439,67131748169]) (K 6 (P (L [4020,18345] [68358175885,47505429415]) (C (P (L [4011,18221] [48378015233,39054013839]) (P (L [4006,18097] [7422406283,11203018581]) (C (P (L [3997,17619] [37091133311,55785213761]) (K 9 (P (L [3953,17154] [26797942979,13003570641]) (C (P (L [3944,16930] [61554040035,43103385597]) (K 3 (P (L [3927,16602] [44844572807,186147153]) (K 4 (P (L [3906,16283] [5083374633,55917120963]) (K 3 (P (L [3889,16076] [9325220613,32133976211]) (C (P (L [3881,15906] [24631922501,59620795915]) (K 2 (P (L [3868,15706] [25368490475,67723043629]) (K 2 (P (L [3856,15381] [36813832333,52734903003]) (K 6 (P (L [3828,15096] [65346968951,14382153141]) (C (P (L [3820,14941] [34535351495,27671613785]) (K 2 (P (L [3808,14759] [46292158741,16109592427]) (K 2 (P (L [3797,14550] [17058275763,46754132329]) (K 3 (P (L [3781,14346] [67105308931,33723892921]) (K 2 (P (L [3770,14090] [43738455093,58462302831]) (K 5 (P (L [3748,13867] [21296329297,22929270671]) (C (P (L [3740,13731] [50071103881,57677988967]) (K 2 (P (L [3729,13624] [46319779887,16413425033]) (P (L [3726,13465] [53680458729,26937441763]) (K 4 (P (L [3707,13309] [31910606447,69242868789]) (P (L [3704,13206] [54488926257,35830584571]) (K 2 (P (L [3693,13005] [36953247727,54268472337]) (K 4 (P (L [3675,12856] [60305969901,29374614123]) (P (L [3672,12711] [48930982623,45136655129]) (K 4 (P (L [3655,12567] [58827182865,13107956727]) (P (L [3651,12473] [50764277475,65302898501]) (K 2 (P (L [3641,12198] [43033037461,50702708879]) (K 8 (P (L [3611,11952] [32016383083,70406411785]) (C (P (L [3604,11886] [28218635867,28631192409]) (P (L [3601,11821] [66514533209,27225359979]) (C (P (L [3594,11714] [64987708101,10430283791]) (K 2 (P (L [3584,11587] [23441060919,46521318513]) (K 2 (P (L [3575,11442] [68603850697,50207852347]) (K 3 (P (L [3562,11300] [27877125321,24874576403]) (K 2 (P (L [3552,11179] [13614401259,8871512785]) (K 2 (P (L [3543,10907] [20530238329,14502270023]) (K 10 (P (L [3509,10680] [23871146443,51252259277]) (P (L [3506,10570] [33666162265,18110532255]) (K 4 (P (L [3491,10408] [28652189123,33400278225]) (K 3 (P (L [3479,10249] [60339474579,29743165581]) (K 4 (P (L [3464,10111] [60484676281,31340384303]) (K 2 (P (L [3455,10009] [32227074547,2280567357]) (K 2 (P (L [3446,9893] [54502974593,35985116267]) (K 3 (P (L [3435,9729] [3404216469,37446381159]) (K 5 (P (L [3418,9601] [32523558241,5541887991]) (C (P (L [3412,9523] [8337387613,21267813211]) (K 2 (P (L [3404,9430] [2709391679,29803308469]) (K 2 (P (L [3396,9369] [42990505897,50234861675]) (P (L [3393,9308] [63521506043,64745511685]) (K 2 (P (L [3385,9174] [27108994585,16425138307]) (K 5 (P (L [3368,9014] [41174109477,30254501055]) (K 4 (P (L [3355,8816] [9458051619,33595117277]) (K 8 (P (L [3331,8678] [57371912609,67543434443]) (P (L [3329,8638] [28807403031,35107631213]) (C (P (L [3323,8571] [17462011783,51195228549]) (K 2 (P (L [3316,8517] [32682643341,7291824091]) (P (L [3313,8465] [21009660963,19775918997]) (K 2 (P (L [3305,8400] [50512839509,62537080875]) (C (P (L [3300,8361] [32976791101,10527449451]) (P (L [3298,8323] [66823368155,30622544385]) (C (P (L [3293,8222] [52174448327,10371327341]) (K 5 (P (L [3278,8135] [60405069295,30464707457]) (P (L [3275,8086] [59033795297,15380693479]) (K 2 (P (L [3268,7848] [58076773723,4853456165]) (K 16 (P (L [3227,7618] [22517005753,36356711687]) (K 2 (P (L [3220,7552] [10359822535,43514597353]) (K 2 (P (L [3213,7475] [66033113389,21929741959]) (K 3 (P (L [3203,7336] [38870856737,4918720915]) (L [2420,3183,7190] [2743848413,30182332543])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_36 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨131,2,true⟩, ⟨157,1,true⟩],533,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (K 4 (Q (K 2 (Q (K 4 (Q (K 2 (Q (K 2 (Q (Q (K 2 (P (L [4860,40250] [65360819751,59951999784,4908946670,72724239756]) (K 4 (P (L [4819,39164] [58633914666,59180156902,30272881246,30819123482]) (K 2 (P (L [4794,38380] [32850571410,68459833298,5517380956,41126642844]) (K 2 (P (L [4770,37869] [41689811895,19243252527,18175483580,68953037265]) (P (L [4762,37370] [29001853046,26123931294,9464563457,6586641705]) (K 2 (P (L [4739,36638] [23889866818,43116195839,63897037459,9899253427]) (K 2 (P (L [4715,36044] [35362336440,22865135575,50729151496,38231950631]) (C (P (L [4700,35695] [5938379946,65322179406,33666725975,19826412382]) (P (L [4692,34903] [31470741270,53281701758,53904551489,2491398924]) (K 5 (P (L [4648,33705] [32496872312,64569143220,72374910245,31223068100]) (K 4 (P (L [4611,33076] [18053330166,52138405720,32063490776,66148566330]) (P (L [4604,32769] [9684019259,33300098796,27864120556,51480200093]) (C (P (L [4590,32268] [22978778553,33094224924,47497448689,57612895060]) (K 2 (P (L [4569,31680] [5723130995,62954440945,29792244857,13799441754]) (K 2 (P (L [4548,31297] [65450345011,60936777644,6520401350,2006833983]) (P (L [4541,30645] [36893198821,39704621766,5060561301,7871984246]) (K 5 (P (L [4500,29921] [62130376415,24417123088,19985079675,55495939401]) (C (P (L [4487,29483] [20013642081,477723732,67349105246,47813186897]) (K 2 (P (L [4467,28886] [68403746562,20200081652,59681629268,11477964358]) (K 3 (P (L [4441,28144] [62207422773,25264633026,21371914119,57653237425]) (K 4 (P (L [4409,27429] [60275446513,4012894166,59820454492,3557902145]) (K 3 (P (L [4385,26743] [43690514239,41250978311,54188125772,51748589844]) (K 4 (P (L [4354,26081] [66608268026,449817756,27363015620,34428678403]) (K 3 (P (L [4330,25583] [23874676159,42949098590,63623605597,9473914975]) (K 2 (P (L [4312,25167] [53748086762,5436049958,15552092027,40464168276]) (K 2 (P (L [4295,24828] [25865045035,64843156226,26226132312,65204243503]) (C (P (L [4283,24432] [59134916024,64691171840,39290905690,44847161506]) (K 3 (P (L [4260,23980] [38809549626,60784480621,39554875791,61529806786]) (K 2 (P (L [4243,23665] [40533260427,6521186379,70581670209,36569596161]) (C (P (L [4232,23295] [29832128542,35256961750,24409522385,29834355593]) (K 3 (P (L [4210,22934] [54469398492,13370478988,28535703167,60660896716]) (C (P (L [4199,22409] [59776442575,71747963901,50838383608,62809904934]) (K 6 (P (L [4162,21734] [59736537934,71309012850,50120100070,61692574986]) (K 4 (P (L [4135,21143] [17827167762,49650619276,27992567504,59816019018]) (K 5 (P (L [4105,20778] [32225660100,61585808888,67493090429,23629126164]) (P (L [4100,20475] [10838062072,45994569739,48636891190,10569285804]) (K 4 (P (L [4074,20176] [48076214019,16269562838,59906608759,28099957578]) (P (L [4070,20030] [27139889739,5642334917,49173336984,27675782162]) (C (P (L [4060,19885] [49144084061,28016133300,5904156462,58000318754]) (P (L [4055,19600] [52028681981,59746710420,57826919022,65544947461]) (K 4 (P (L [4031,19049] [32557054759,65231150137,234081238,32908176616]) (K 6 (P (L [3997,18649] [4381247995,48193727945,5638350857,49450830807]) (C (P (F [3988,18518] [] S) (P (L [3983,18390] [9891469020,35582046167,31598216254,57288793401]) (C (P (L [3974,18012] [30124374169,38471663647,29669943671,38017233149]) (K 6 (P (L [3942,17644] [27389149208,8384189076,53660007426,34655047294]) (C (P (L [3933,17524] [41144961107,13249893859,8368169396,53697215201]) (P (L [3929,17406] [17251857632,43322207846,17636985164,43707335378]) (C (P (L [3920,16945] [73144688770,72350445940,71794475959,71000233129]) (K 9 (P (L [3876,16499] [54820228817,17229612563,34850649017,70484145816]) (C (P (L [3868,16283] [565689973,6222589703,10182419514,15839319244]) (K 3 (P (L [3851,15968] [17691542842,48158745156,25551318944,56018521258]) (K 4 (P (L [3830,15661] [71571872364,55049465474,43483780651,26961373761]) (K 3 (P (L [3814,15461] [18367600151,55595375555,37720350506,1724012857]) (C (P (L [3806,15298] [22102468524,23454814605,31723868167,33076214248]) (K 2 (P (L [3794,15105] [29694650672,33744705180,21934920725,25984975233]) (K 2 (P (L [3782,14793] [20287450808,3489619729,72277662332,55479831253]) (K 6 (P (L [3754,14519] [65276070554,59019758617,3383461124,70351262240]) (C (P (L [3747,14370] [45701943650,63376701832,17169742117,34844500299]) (K 2 (P (L [3735,14195] [13268621069,72730718706,19162840083,5400824667]) (K 2 (P (L [3724,13994] [14900912904,17461815838,48544093113,51104996047]) (K 3 (P (L [3709,13798] [15150068567,20202528131,53028895047,58081354611]) (K 2 (P (L [3697,13552] [35696784070,26544059505,56749208836,47596484271]) (K 5 (P (L [3675,13337] [70977162874,48507661084,32779009831,10309508041]) (C (P (L [3668,13207] [71347457411,52580900991,39444311497,20677755077]) (K 2 (P (L [3657,13103] [24075419673,45157277244,67236988849,15094733367]) (P (L [3654,12951] [52213446696,61779122285,61152683892,70718359481]) (K 4 (P (L [3636,12800] [7389022824,8055138011,59778297779,60444412966]) (P (L [3632,12702] [56285305458,33345455614,61222028555,38282178711]) (K 2 (P (L [3622,12508] [65756373679,64303092992,12028917374,10575636687]) (K 4 (P (L [3605,12365] [65687955345,63550491318,10797387362,8659923335]) (P (L [3601,12225] [20694896623,7971523694,6387573949,66888314073]) (K 4 (P (L [3584,12087] [55835138769,28393622035,53119028153,25677511419]) (P (L [3581,11997] [69989156760,37639593830,14994899779,55869449902]) (K 2 (P (L [3571,11732] [70623793575,44620598795,26418362449,415167669]) (K 8 (P (L [3541,11495] [33886387893,6629701558,24162077650,70129504368]) (C (P (L [3534,11432] [8324990644,18350784031,3401605486,13427398873]) (P (L [3531,11370] [42878506064,32318888386,39571978622,29012360944]) (C (P (L [3525,11266] [47461366595,9506241174,48839355127,10884229706]) (K 2 (P (L [3515,11145] [55700639733,26914132639,50698045505,21911538411]) (K 2 (P (L [3506,11005] [55597365162,25778112358,48839103227,19019850423]) (K 3 (P (L [3493,10868] [55592500128,25724596984,48751532615,18883629471]) (K 2 (P (L [3484,10752] [21258980970,14176451511,16541092195,9458562736]) (K 2 (P (L [3474,10491] [22054006388,22921731109,30851549719,31719274440]) (K 10 (P (L [3441,10272] [25131450417,56773615428,13021429188,44663594199]) (P (L [3438,10166] [14863154578,17046474252,47864443245,50047762919]) (K 4 (P (L [3423,10010] [72785769100,68402329570,65333921899,60950482369]) (K 3 (P (L [3412,9857] [35457597673,23913009138,52443853690,40899265155]) (K 4 (P (L [3397,9724] [64732217444,53037374407,66818218197,55123375160]) (K 2 (P (L [3388,9627] [9995856014,36730303101,33477182146,60211629233]) (K 2 (P (L [3380,9514] [53524058136,2971735072,11519576759,34191366748]) (K 3 (P (L [3369,9358] [34693834389,15511613014,38696114578,19513893203]) (K 5 (P (L [3352,9235] [50709834904,45239392573,34087671636,28617229305]) (C (P (L [3346,9159] [50242324711,40096780450,25672488162,15526943901]) (K 2 (P (L [3338,9070] [36404771472,34331920927,69492982072,67420131527]) (K 2 (P (L [3330,9011] [34499215811,13370808656,35192980174,14064573019]) (P (L [3327,8952] [11779974946,56355611353,65591322922,36942846276]) (K 2 (P (L [3319,8823] [46529448370,72479253752,32064827077,58014632459]) (K 5 (P (L [3303,8669] [27497905361,9580506759,55617618180,37700219578]) (K 4 (P (L [3290,8479] [73051835400,71329058870,70123115299,68400338769]) (K 8 (P (L [3267,8346] [19727384232,70553000446,62196463964,39797967125]) (P (L [3264,8307] [42825966644,31740954766,38626269062,27541257184]) (C (P (L [3259,8243] [5595275022,61548025242,27490837343,10219474510]) (K 2 (P (L [3252,8192] [50673920572,44844334921,33441213660,27611628009]) (P (L [3249,8141] [64945301487,55381298880,70653730971,61089728364]) (K 2 (P (L [3242,8079] [16826183858,38639796332,9974857232,31788469706]) (C (P (L [3237,8042] [62982749639,33793228552,35327797707,6138276620]) (P (L [3234,8005] [14613234204,14297350138,43365876513,43049992447]) (C (P (L [3229,7908] [30255390836,39912846984,32028243677,41685699825]) (K 5 (P (L [3214,7824] [61290519776,15178700059,4867660173,31979953509]) (P (L [3212,7777] [29047850124,26629899152,10292510861,7874559889]) (K 2 (P (L [3205,7548] [53802776941,6037641927,16536515249,41995493288]) (K 16 (P (L [3164,7327] [24212803562,46668500023,69709898851,18941482259]) (K 2 (P (L [3157,7263] [20785464988,8967775709,8017804519,69424228293]) (K 2 (P (L [3151,7189] [41653901725,18848240657,17529100520,67947552505]) (K 3 (P (L [3141,7056] [13681821826,4051813980,26600453709,16970445863]) (Z 3 2 [2388,3121,6916] [2774774032,30522514352])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_37 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨131,2,true⟩, ⟨211,1,false⟩],213,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (E 4 (K 5 (Q (C (Q (Q (C (Q (K 2 (Q (Q (K 4 (Q (K 2 (Q (K 2 (Q (K 2 (Q (Q (K 2 (Q (C (Q (Q (K 4 (Q (K 6 (P (L [5748,106244] [80353092415,97883410629]) (C (P (L [5711,104208] [15820367033,75773961621]) (P (L [5692,102235] [40831118871,56142004613]) (C (P (L [5656,96676] [30397910987,39626793631]) (K 6 (P (L [5535,90938] [35345587231,94051232315]) (K 2 (P (L [5486,86745] [38506351211,30569560353]) (K 4 (P (L [5406,83762] [53252578097,94527980357]) (P (L [5391,82339] [48443104263,41623768183]) (C (P (L [5360,80045] [40657624415,54233565597]) (K 2 (P (L [5315,76992] [87324246579,76316030691]) (K 3 (P (L [5257,74102] [54633912293,11472580771]) (K 2 (P (L [5214,71756] [63764473699,13658680495]) (K 2 (P (L [5173,69882] [15574234577,73066504605]) (C (P (L [5146,68086] [91343752805,22280523435]) (K 2 (P (L [5106,65685] [61899483077,91393859395]) (K 3 (P (L [5054,63719] [68571539901,66536408717]) (C (P (L [5029,61849] [59802116811,68322830469]) (K 3 (P (L [4980,59192] [26442881887,94371549273]) (K 4 (P (L [4920,57505] [41991393599,68905026621]) (P (L [4908,55904] [33390477889,72545029553]) (K 4 (P (L [4851,54355] [52676097115,88186689555]) (P (L [4840,53364] [22027454289,45801845695]) (K 2 (P (L [4806,52160] [21950199961,44952048087]) (C (P (L [4785,50998] [64556213095,22367813851]) (K 2 (P (L [4753,49436] [14896738331,65614045899]) (K 3 (P (L [4711,48149] [89452214155,1473598285]) (C (P (L [4690,47525] [75675503793,46429935787]) (P (L [4680,46914] [21661205369,41773107575]) (C (P (L [4660,45347] [17057572795,89383225003]) (K 5 (P (L [4601,43485] [84933531769,50018167781]) (K 3 (P (L [4563,42422] [14137855569,57266335517]) (C (P (L [4545,41402] [15423393467,71407252395]) (K 3 (P (L [4508,40414] [4937639787,54314037657]) (C (P (L [4490,39620] [13492814287,50170881415]) (K 2 (P (L [4464,38251] [39778282835,44560808217]) (K 5 (P (L [4412,37227] [26981556989,2046899653]) (P (L [4404,35851] [5838207855,64220286405]) (K 8 (P (L [4330,34278] [12545075021,39745749489]) (K 2 (P (L [4306,33293] [15460944925,71820318433]) (K 4 (P (L [4267,32347] [14654195057,62946069885]) (K 2 (P (L [4244,31665] [76798692161,58785007835]) (K 2 (P (L [4222,31221] [37655794151,21213432693]) (P (L [4214,30788] [12402164297,38173731525]) (K 2 (P (L [4192,29949] [92473867397,34711783947]) (K 4 (P (L [4157,29141] [97760944793,92869635303]) (K 2 (P (L [4135,28557] [10285219319,14887336767]) (K 2 (P (L [4115,28177] [40034472189,47378891111]) (P (L [4108,27806] [28621287213,20083932117]) (K 2 (P (L [4087,27262] [2440496699,26845463689]) (K 2 (P (L [4067,26820] [81112836355,7990518227]) (C (P (L [4054,26560] [77879930953,70678634547]) (P (L [4048,25970] [17789400393,97433328581]) (K 5 (P (L [4009,25079] [64941223367,26602926843]) (K 4 (P (L [3978,24611] [69446044729,76155961825]) (P (L [3971,24383] [82981992983,28551241135]) (C (P (L [3959,24009] [25523405077,84257304363]) (K 2 (P (L [3941,23572] [65160663333,29016766469]) (K 2 (P (L [3923,23287] [40265782717,49923306919]) (P (L [3917,22802] [45049021649,4288859429]) (K 5 (P (L [3882,22264] [49647334491,54870300691]) (C (P (L [3870,21938] [72428978073,10718152867]) (K 2 (P (L [3853,21493] [12526188799,39538001047]) (K 3 (P (L [3831,20941] [15651430813,73915663201]) (K 4 (P (L [3804,20409] [96438919359,78327355529]) (K 3 (P (L [3782,19899] [75673020755,46402622369]) (K 4 (P (L [3756,19406] [95664371877,69807333227]) (K 3 (P (L [3735,19035] [21498476483,39983089829]) (K 2 (P (L [3720,18726] [33117870489,69546348153]) (K 2 (P (L [3704,18474] [63560441901,11414330717]) (C (P (L [3694,18179] [50656001843,65965641563]) (K 3 (P (L [3675,17843] [44098409967,92082206669]) (K 2 (P (L [3660,17608] [33884940725,77984120749]) (C (P (L [3650,17333] [2592157523,28513732753]) (K 3 (P (L [3631,17064] [34761574723,87627094727]) (C (P (L [3622,16674] [73347896589,20826256543]) (K 6 (P (L [3590,16172] [41456995561,63026648203]) (K 4 (P (L [3567,15732] [44141979267,92561468969]) (K 5 (P (L [3541,15461] [33892956109,78072289973]) (P (L [3536,15235] [74514706463,33661165157]) (K 4 (P (L [3515,15012] [39620469465,42824861147]) (P (L [3510,14903] [43344359483,83787651345]) (C (P (L [3502,14796] [77349975415,64849123629]) (P (L [3498,14584] [47771303841,34233963541]) (K 4 (P (L [3477,14174] [90530320511,13332768201]) (K 6 (P (L [3448,13876] [51264846501,72662932801]) (C (P (L [3440,13779] [39217218511,38389100653]) (P (L [3436,13683] [93455113203,45505487813]) (C (P (L [3428,13402] [7408905311,81497958421]) (K 6 (P (L [3400,13128] [51318318187,73251121347]) (C (P (L [3393,13039] [74727787863,36005060557]) (P (L [3389,12951] [62207726727,94784539545]) R)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (Z 3 2 [363,464,949] [888372211,792083971,503219251])) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_38 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨131,2,true⟩],159,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨131,2,true⟩, ⟨211,1,false⟩],213,3⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_37,(by simp)⟩) (K 2 (P (G [2359,8867,454505] [71267997055,23900211865] (Z 3 2 [431,694,2788] [681743312,532326578,84076376])) (C (P (G [2340,8607,413879] [] (G [424,666,2478] [2193440084863,20679881688970,25066761858696,24127840933493,13476238743635,12537317818432,9404956808366,8466035883163] S)) (K 2 (P (G [2312,8313,381866] [17209281952] (L [415,632,2207] [883003742,309850576,222083046,444166092,136979737,359062783,625029594,847112640])) (K 2 (P (G [2286,8127,345879] [] (G [405,607,1932] [1488166072431,20141202435032,23117534579894,16369826796741,26786989303758,20039281520605,11803407665021,5055699881868] S)) (P (E 4 (Z 3 2 [2278,7868,320789] [19254692934,43108096000]) (L [402,584,1772] [321458388,198216851,841133627,755379747,224925942,139172062,658847301,573093421])) (K 4 (P (G [2237,7619,294735] [] (G [388,551,1543] [21502275220592,7274472183650,16287277080623,32574554161246,13131752984335,29419030064958,24204031924989,6499563461401] S)) (P (G [2230,7502,282886] [81393222090,86152649379,26548586756,31308014045] (G [385,540,1465] [9445486245746] S)) (C (P (G [2214,7388,258754] [] (L [380,526,1313] [114663849,864767225,167207416,334414832,210174268,377381684,429925251,597132667])) (P (G [2207,7139,228585] [] (L [378,506,1148] [475251969,273050631,296667062,593334124,212547879,509214941,330630034,627297096])) (K 5 (P (U 0) (K 5 (P (G [2125,6502,184638] [20661704897,19655952299] (L [350,435,827] [221503218,775261263,291380192,582760384,279507896,570888088,640765062,5257747])) (C (P (G [2112,6416,176714] [] (L [346,425,778] [696986930,585679241,125878087,251756174,496227149,622105236,50996393,176874480])) (P (G [2106,6333,167841] [] (Z 3 2 [344,418,732] [498572590,818116558,849860955])) (C (P (E 4 (Z 3 2 [2094,6199,159484] []) (L [340,406,684] [385205812,421332835,264856952,529713904,445492067,710349019,590000159,854857111])) (K 2 (P (G [2076,6095,148047] [] (G [334,394,619] [45815139183498,851404275162,39314488353131,25461782417235,27164590967559,13311885031663,6811234201296,46125722554427] S)) (P (G [2070,5948,137678] [] (L [332,383,571] [156888371,85665545,399442287,798884574,43328157,442770444,685324360,157879140])) (K 4 (P (G [2043,5760,126161] [] (L [323,363,502] [95806318,335322113,526934749,126981991,797626217,397673459,828801890,428849132])) (K 2 (P (G [2026,5627,117719] [8886746780] (L [318,351,458] [835839289,608218744,426122308,852244616,214907090,641029398,231312417,657434725])) (K 2 (P (G [2011,5500,111638] [] (Z 3 2 [313,339,424] [790056760,911423646,348636797])) (K 2 (P (G [1996,5418,105995] [] (L [309,330,394] [836159880,145897059,891329312,855771117,220677728,185119533,240288965,204730770])) (P (G [1991,5339,101469] [120539847985,65371318315] (L [307,324,374] [311406772,163036195,785849739,644811971,43996854,829846593,377402053,236364285])) (K 2 (P (G [1976,5243,97166] [125819131933,95636816533,74509195753,44326880353] (L [303,315,350] [725260000,684634986,281379972,562759944,78254902,359634874,842642353,197134818])) (C (P (E 4 (Z 3 2 [1967,5187,91860] []) (L [300,309,326] [373133263,842522667,661901686,396915865,228186185,890087871,251968787,913870473])) (P (G [1962,5080,84080] [108753717543,11728659027] S) (K 4 (P (G [1940,4877,76510] [18790972344] S) (K 6 (P (G [1910,4734,71621] [11614861829] S) (C (P (G [1902,4689,69362] [] S) (P (G [1898,4644,65171] [87074129874,84687397020,112120951742,109734218888] S) (C (P (G [1890,4516,60530] [7426931776] S) (K 6 (P (G [1863,4380,55297] [13158449517,144742944687] S) (K 2 (P (G [1851,4278,52445] [103555619943,42603898592,140917283461,79965562110] S) (K 4 (P (G [1833,4204,50067] [] S) (P (G [1830,4168,48394] [] S) (C (P (G [1823,4109,46020] [49177674855] S) (K 2 (P (G [1813,4030,43553] [] S) (K 3 (P (G [1800,3954,41254] [76987232345,164670350643] S) (K 2 (P (G [1790,3891,39531] [8630312745] S) (K 2 (P (G [1780,3839,37905] [] S) (C (P (G [1774,3790,36186] [] S) (K 2 (P (G [1765,3722,34562] [] S) (K 3 (P (G [1753,3666,32872] [92569685541,96013471486,6198814701,9642600646] S) (C (P (G [1747,3612,31146] [21535795531] S) (K 3 (P (G [1736,3534,29666] [] S) (K 4 (P (G [1722,3483,28152] [] S) (P (G [1719,3434,27242] [67781681883,158878708782,46630690032,137727716931] S) (K 4 (P (G [1706,3386,26125] [] S) (P (G [1703,3355,25417] [157022883564,118175007052,10527657886,172814370393] S) (K 2 (P (G [1695,3317,24511] [] S) (C (P (G [1690,3280,23546] [] S) (K 2 (P (G [1682,3229,22626] [] S) (K 3 (P (G [1673,3187,21942] [116994707546,13398348388,195589583901,91993224743] S) (C (P (G [1668,3166,21472] [] S) (P (G [1665,3146,20665] [204874174889,103236907539] S) (C (P (G [1661,3093,19647] [] S) (K 5 (P (G [1647,3029,18687] [] S) (K 3 (P (E 4 R S) R)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_39 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨131,1,false⟩],133,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨131,2,true⟩, ⟨151,1,true⟩],529,3⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨131,2,true⟩, ⟨157,1,true⟩],533,3⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨131,2,true⟩],159,4⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_35,(List.forall_mem_cons.mpr ⟨node_36,(List.forall_mem_cons.mpr ⟨node_38,(by simp)⟩)⟩)⟩) (E 3 (L [4092,12696,121342,98818709] []) (E 3 (K 2 (P (E 4 (Z 3 2 [2499,10601,754341] []) (L [484,905,5506] [306131283,608015737,293390796,586781592,875925559,242428848,229688361,523079157])) (P (G [2487,10165,684402] [] (G [480,862,4923] [4687760409811] S)) (K 4 (P (G [2430,9753,605935] [] (Z 3 2 [458,799,4066] [459373255,217475132,418668270])) (P (E 4 (K 2 (Q (K 2 (Q (C (Q (K 2 (Q (K 2 (Q (Q (K 4 (Q (Q (C (Q (Q (K 5 (Q (K 5 (Q (C (Q (Q (C (Q (K 2 (Q (Q (K 4 (Q (K 2 (Q (K 2 (Q (K 2 (Q (Q (K 2 (Q (C (Q (Q (K 4 (Q (K 6 (Q (C (Q (Q (C (Q (K 6 (Q (K 2 (Q (K 4 (Q (Q (C (Q (K 2 (Q (K 3 (Q (K 2 (Q (K 2 (Q (C (Q (K 2 (Q (K 3 (Q (C (Q (K 3 (Q (K 4 (Q (Q (K 4 (Q (Q (K 2 (Q (C (Q (K 2 (Q (K 3 (Q (C (Q (Q (C (Q (K 5 (Q (K 3 (Q (C (Q (K 3 (Q (C (Q (K 2 (Q (K 5 (Q (Q (K 2 (U 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (Z 3 2 [454,773,3668] [527652394,919895872,242851292])) (K 2 (P (E 4 (K 2 (Q (C (Q (K 2 (Q (K 2 (Q (Q (K 4 (Q (Q (C (Q (Q (K 5 (Q (K 5 (Q (C (Q (Q (C (Q (K 2 (Q (Q (K 4 (Q (K 2 (Q (K 2 (Q (K 2 (Q (Q (K 2 (Q (C (Q (Q (K 4 (Q (K 6 (Q (C (Q (Q (C (Q (K 6 (Q (K 2 (Q (K 4 (Q (Q (C (Q (K 2 (Q (K 3 (Q (K 2 (Q (K 2 (Q (C (Q (K 2 (Q (K 3 (Q (C (Q (K 3 (Q (K 4 (Q (Q (K 4 (Q (Q (K 2 (Q (C (Q (K 2 (Q (K 3 (Q (C (Q (Q (C (Q (K 5 (Q (K 3 (Q (C (Q (K 3 (Q (C (Q (K 2 (Q (K 5 (Q (Q (K 4 (U 1))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (Z 3 2 [442,729,3189] [377801987,858863201,448271829])) (U 2))))))))) (E 3 (L [357,492,926,5758] []) S))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem box_1 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,false⟩, ⟨131,1,false⟩],133,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨131,1,false⟩],133,4⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_39,(by simp)⟩) (E 2 (U 0) (E 2 (L [2246,5708,36586,8983519] []) (E 2 (L [1233,2566,11031,816683] []) (E 2 (L [677,1154,3326,74243] []) (E 2 (E 3 (L [372,518,1002,6749] []) S) (E 2 (L [204,233,302,613] []) S)))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_41 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨137,2,true⟩, ⟨157,1,true⟩],579,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (K 4 (P (L [4608,35809] [9473700764,24152401257,10409999458,25088699951]) (K 2 (P (L [4584,35092] [33948860454,53204236406,50671338143,69926714095]) (K 2 (P (L [4561,34625] [10219483303,32356009186,23834085160,45970611043]) (P (L [4554,34168] [73859136963,11867435123,48531550982,66598156289]) (K 2 (P (L [4531,33499] [65215556649,76904665963,53063719624,64752828938]) (K 2 (P (L [4509,32956] [70062466209,50162363976,60249784557,40349682324]) (C (P (L [4494,32637] [79339813326,72154875116,67125418369,59940480159]) (P (L [4487,31913] [78307455540,60798939470,48542978221,31034462151]) (K 5 (P (L [4444,30817] [6783089436,74613983796,42037302701,29809889914]) (K 4 (P (L [4409,30242] [46519078649,31360022257,36760344212,21601287820]) (P (L [4402,29962] [23340501698,16570597237,19837494829,13067590368]) (C (P (L [4389,29503] [18370430623,41958122559,10434522626,34022214562]) (K 2 (P (L [4369,28966] [9374380549,23059878892,8622235588,22307733931]) (K 2 (P (L [4349,28615] [13298019172,66219903745,79247730802,52111308228]) (P (L [4342,28020] [33968782385,53423377647,51029932901,70484528163]) (K 5 (P (L [4303,27358] [29556462597,4887859979,51666483864,26997881246]) (C (P (L [4290,26957] [52796224731,20350322012,69690666541,37244763822]) (K 2 (P (L [4272,26411] [1578033892,17358372812,28404610056,44184948976]) (K 3 (P (L [4247,25733] [9322291935,22486904138,7684640536,20849252739]) (K 4 (P (L [4216,25079] [51788091716,9260858847,51544272271,9017039402]) (K 3 (P (L [4192,24452] [33588654976,49241976148,44187639539,59840960711]) (K 4 (P (L [4163,23846] [3391917065,37311087715,61054507170,14915370673]) (K 3 (P (L [4140,23391] [40575648123,46040593618,9836901891,15301847386]) (K 2 (P (L [4123,23011] [22986744415,12679267124,13469863735,3162386444]) (K 2 (P (L [4106,22701] [72850096831,767993671,30368828606,38345032593]) (C (P (L [4095,22338] [4683104122,51514145342,4237567049,51068608269]) (K 3 (P (L [4074,21925] [4100206161,45102267771,73803710898,34747465361]) (K 2 (P (L [4057,21637] [32304917880,35120868092,21080371811,23896322023]) (C (P (L [4047,21300] [32661122695,39039121057,27492058481,33870056843]) (K 3 (P (L [4026,20969] [54496142774,39049420485,20230884168,4784161879]) (C (P (L [4015,20489] [63535292932,58421765076,22818972718,17705444862]) (K 6 (P (L [3979,19872] [29852761308,8147145800,56999860662,35294245154]) (K 4 (P (L [3954,19332] [26766058791,54251725260,1439215356,28924881825]) (K 5 (P (L [3925,18998] [72088364349,72447243516,16657643930,17016523097]) (P (L [3920,18720] [37261431504,9584210809,30239309896,2562089201]) (K 4 (P (L [3896,18447] [78445698053,62319607113,51031343455,34905252515]) (P (L [3891,18314] [31757044089,29094256391,11218643573,8555855875]) (C (P (L [3882,18181] [41187206400,52767734665,20844950877,32425479142]) (P (L [3877,17921] [40894696114,49550121519,15579765729,24235191134]) (K 4 (P (L [3854,17417] [53575386728,28921103979,3657275340,59061299738]) (K 6 (P (L [3822,17051] [2295942001,25255362011,41326956018,64286376028]) (C (P (L [3813,16932] [66742906019,13647201886,497701137,27460304151]) (P (L [3809,16814] [2093506301,23028569311,37683113418,58618176428]) (C (P (L [3800,16469] [31862153542,30250460374,13110613727,11498920559]) (K 6 (P (L [3770,16133] [59104633842,9684515086,23125416245,53763604636]) (C (P (L [3761,16023] [18670819660,45262401966,15841525292,42433107598]) (P (L [3757,15915] [49273725862,61661141600,6285686899,18673102637]) (C (P (L [3748,15493] [5457201335,60029214685,18171316883,72743330233]) (K 9 (P (L [3707,15085] [59179829045,10511662319,24478929899,55869070320]) (C (P (L [3699,14888] [60150297743,21186817997,41947366463,2983886717]) (K 3 (P (L [3682,14600] [73913475099,12465154619,49509637430,68119624097]) (K 4 (P (L [3663,14319] [60105144496,20690132280,41134608017,1719595801]) (K 3 (P (L [3647,14137] [65829173595,3596145222,64108824652,1875796279]) (C (P (L [3639,13987] [5739581014,63135391154,23254151105,591654098]) (K 2 (P (L [3628,13811] [28275093709,70851109358,28601843880,71177859529]) (K 2 (P (L [3616,13526] [63799889066,61332322550,27581703130,25114136614]) (K 6 (P (L [3590,13275] [11380586592,45128145365,44733944362,78481503135]) (C (P (L [3582,13139] [14301880836,77262382049,17258933607,161127673]) (K 2 (P (L [3571,12979] [56988293370,66463077041,65089594896,74564378567]) (K 2 (P (L [3560,12795] [70404289451,53922419638,66402602913,49920733100]) (K 3 (P (L [3546,12616] [13205391746,65201002059,77580437134,49517740300]) (K 2 (P (L [3535,12390] [55925397121,54771218302,45957462414,44803283595]) (K 5 (P (L [3514,12195] [14080633816,74828664829,13276487247,74024518260]) (C (P (L [3507,12075] [76617511136,42209551026,18123978949,63774325986]) (K 2 (P (L [3497,11980] [8207166927,10220529050,67670697539,69684059662]) (P (L [3494,11841] [12660554952,59207797325,67773374842,34262310068]) (K 4 (P (L [3477,11703] [4229086073,46519946803,76123549314,38356102897]) (P (L [3473,11613] [45141310663,16204574411,11960520464,63082091359]) (K 2 (P (L [3463,11436] [35326028709,68353087211,75460366733,28429118088]) (K 4 (P (L [3447,11306] [22091410792,2830597271,77412165668,58151352147]) (P (L [3443,11178] [31571054533,27048371275,7870831565,3348148307]) (K 4 (P (L [3427,11052] [21086999858,71840384144,59332768856,30027845995]) (P (L [3424,10969] [66235457326,8065266263,71421931810,13251740747]) (K 2 (P (L [3414,10727] [15761724655,13262356911,43536122349,41036754605]) (K 8 (P (L [3386,10510] [24265153824,26741770623,36481233097,38957849896]) (C (P (L [3380,10453] [51693938943,8225178344,49849522357,6380761758]) (P (L [3377,10395] [17320036269,30403784665,71585731401,4611172650]) (C (P (L [3370,10301] [61336387565,34233806039,63296983259,36194401733]) (K 2 (P (L [3361,10190] [28631017381,74766269750,35008469976,1085415198]) (K 2 (P (L [3352,10062] [55547229352,50611372843,39150442572,34214586063]) (K 3 (P (L [3340,9937] [30422346809,14412586311,67252399680,51242639182]) (K 2 (P (L [3331,9831] [24485341502,29163835081,40444611301,45123104880]) (K 2 (P (L [3322,9592] [18824172320,46949281226,18601873172,46726982078]) (K 10 (P (L [3290,9392] [48025431005,47929898173,63874686620,63779153788]) (P (L [3287,9295] [41970734321,61386541796,34948453455,54364260930]) (K 4 (P (L [3273,9152] [63224905517,55007503511,17231999248,9014597242]) (K 3 (P (L [3262,9013] [38522515866,23456138791,52938828412,37872451337]) (K 4 (P (L [3248,8891] [36433827344,480565049,15342435016,59447479868]) (K 2 (P (L [3240,8802] [23097708677,13899874006,15467220451,6269385780]) (K 2 (P (L [3232,8699] [25531597545,40672651554,59277220075,74418274084]) (K 3 (P (L [3221,8556] [4830339109,53133730199,6887796815,55191187905]) (K 5 (P (L [3205,8443] [59562763563,14723942017,31371751223,66591236824]) (C (P (L [3200,8374] [58972294461,8228781895,20743307387,50058101968]) (K 2 (P (L [3192,8293] [11616810728,47726610861,48985978810,5037471796]) (K 2 (P (L [3184,8239] [14361160885,77914462588,18325974489,1820969045]) (P (L [3182,8185] [37295247076,9956182101,30847990192,3508925217]) (K 2 (P (L [3174,8067] [2942330620,32365636820,52961951160,2326950213]) (K 5 (P (L [3159,7926] [45923768673,24811612521,26044764644,4932608492]) (K 4 (P (L [3146,7753] [26545951736,51830547655,77535595513,22761884285]) (K 8 (P (L [3124,7631] [50120302714,70973486972,21524070235,42377254493]) (P (L [3121,7596] [40527571446,45511750171,8971521705,13955700430]) (C (P (L [3116,7537] [29294142796,2002342168,46944727446,19652926818]) (K 2 (P (L [3109,7490] [51206426877,2862545618,41074305169,72788731057]) (P (L [3107,7444] [46910239627,35662793015,43801241816,32553795204]) (K 2 (P (L [3100,7387] [48112922454,48892304112,65449532702,66228914360]) (C (P (L [3095,7353] [50672579506,77048531684,31465052491,57841004669]) (P (L [3092,7319] [70809062923,58374927830,73688525409,61254390316]) (C (P (L [3088,7230] [64160739662,65301679106,34077013858,35217953302]) (K 5 (P (L [3074,7153] [8586247508,14390415441,74494147997,240008783]) (P (L [3071,7110] [78268216262,60367307412,47836671217,29935762367]) (K 2 (P (L [3064,6901] [19454268317,53880337193,29943601118,64369669994]) (K 16 (P (L [3026,6699] [33438763861,47593173883,41489599469,55644009491]) (K 2 (P (L [3019,6641] [13848426951,72274389314,9096763677,67522726040]) (K 2 (P (L [3013,6573] [70231056781,52016860268,63284414853,45070218340]) (K 3 (P (L [3004,6451] [17766025447,35309665623,79613536605,17098869634]) (K 8 (P (L [2984,6323] [23488881405,18202774014,22508329555,17222222164]) (K 4 (P (L [2974,6216] [76789078858,44096795968,21212197945,68578222202]) (K 6 (P (L [2959,6138] [59661872615,15814141589,33155714159,69366290280]) (C (P (L [2955,6112] [7094874461,78043619071,47649433151,38539870614]) (P (L [2953,6087] [16272881895,18885086551,52736952669,55349157325]) (C (P (L [2949,6044] [10584828476,36374806089,30410298274,56200275887]) R))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_42 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨137,2,true⟩],189,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (C (P (G [2171,7286,269484] [] (L [377,527,1410] [56176277,703315116,815667670,617939047,1011172986,813444363,559539463,361810840])) (P (E 4 (Z 3 2 [2164,7174,258651] [35113266674,91347612151]) (L [374,516,1340] [402465860,395234217,186769644,373539288,150611429,337381073,121684857,308454501])) (C (P (G [2149,7065,236586] [] (Z 3 2 [369,503,1200] [677963550,346079839,363824999])) (P (G [2142,6826,209002] [] (L [366,483,1050] [606289347,601918275,801100676,588805059,779245316,566949699,761761028,549465411])) (K 5 (P (G [2101,6449,183222] [102387969815,52067597385] (L [352,443,868] [807040386,797848765,385136951,770273902,339178846,724315797,302412362,687549313])) (K 5 (P (G [2062,6217,168820] [89652742265,78177086387] (L [340,416,757] [779213608,700455042,232089672,464179344,851693135,70386514,536658871,768748543])) (C (P (G [2050,6135,161574] [] (L [336,407,711] [117414569,917649138,139081983,278163966,86669656,225751639,247419053,386501036])) (P (G [2044,6056,153462] [] (L [334,400,670] [723224876,504494480,937547939,861699585,857292252,781443898,995766961,919918607])) (C (P (G [2032,5928,145821] [8702872202] (G [330,388,625] [36346934066628,16707457066720,34147919116737,13042432150235,46457346283675,25351859317173,23152844367282,2047357400780] S)) (K 2 (P (G [2015,5828,135363] [] (L [324,377,566] [128575522,450014327,707165371,400934449,287566810,994732181,559925737,253694815])) (P (G [2009,5687,125883] [] (L [322,366,522] [535221686,859879608,916926687,820457081,513423711,416954105,798659106,702189500])) (K 4 (P (G [1982,5507,115352] [] (L [314,347,459] [219795343,262585554,702176240,390956187,916127295,604907242,73891846,776068086])) (K 2 (P (G [1967,5380,107634] [19952328729] (L [309,335,418] [993393124,436687055,396680717,793361434,653339251,36623675,453307561,849988278])) (K 2 (P (G [1952,5259,102073] [] (L [304,324,388] [516086164,792905281,811681316,609966339,168984315,980665631,262864490,61149513])) (K 2 (P (G [1937,5181,96914] [] (L [300,315,360] [704217723,944667591,326310451,652620902,515163498,841473949,463566677,789877128])) (P (G [1932,5105,92775] [20912145857,92211708579] (L [298,310,342] [365105758,264473860,994685376,975974459,491525886,472814969,88998294,70287377])) (K 2 (P (E 4 (Z 3 2 [1918,5014,88842] [86176278478,102766554896]) (L [294,301,320] [139157591,993749715,258668604,517337208,478044052,736712656,856223669,101495980])) (C (P (G [1909,4960,83990] [27877283223] S) (P (G [1905,4858,76877] [82354655135,42487564849] S) (K 4 (P (G [1883,4664,69955] [30526276187] S) (K 6 (P (E 4 (C (P (L [4527,65485] [7583888121]) (P (L [4512,64246] [600301425]) (C (P (L [4484,60752] [13213826217]) (K 6 (P (L [4388,57147] [3739495183]) (K 2 (P (L [4349,54512] [12640120627]) (K 4 (P (L [4286,52637] [5897588321]) (P (L [4273,51743] [2489675229]) (C (P (L [4249,50301] [974383499]) (K 2 (P (L [4213,48382] [11233203013]) (K 3 (P (L [4167,46566] [4841688647]) (K 2 (P (L [4134,45092] [846065091]) (K 2 (P (L [4101,43915] [2854115769]) (C (P (L [4079,42786] [3491085489]) (K 2 (P (L [4048,41277] [1577174265]) (K 3 (P (L [4007,40042] [11337302189]) (C (P (L [3987,38867] [1848400803]) (K 3 (P (L [3947,37197] [13190035451]) (K 4 (P (L [3900,36137] [11554678099]) (P (L [3891,35131] [1827990067]) (K 4 (P (L [3845,34157] [4978598571]) (P (L [3836,33535] [7478561635]) (K 2 (P (L [3810,32778] [13322838357]) (C (P (L [3793,32048] [10063987189]) (K 2 (P (L [3767,31066] [4431431971]) (K 3 (P (L [3734,30257] [13977796207]) (C (P (L [3718,29865] [9270950541]) (P (L [3710,29481] [1355741549]) (C (P (L [3694,28497] [3166940521]) (K 5 (P (L [3648,27326] [11440187449]) (K 3 (P (L [3617,26658] [13291536253]) (C (P (L [3603,26017] [1827437375]) (K 3 (P (L [3574,25397] [8934561773]) (C (P (L [3559,24898] [14109801733]) (K 2 (P (L [3538,24037] [3351595271]) (K 5 (P (L [3497,23394] [9183608313]) (P (L [3491,22529] [10287833559]) (K 8 (P (L [3432,21541] [1579868959]) (K 2 (P (L [3413,20922] [12767330689]) (K 4 (P (L [3382,20327] [10169278121]) (K 2 (P (L [3364,19899] [913335617]) (K 2 (P (L [3347,19620] [10204153593]) (P (L [3341,19348] [9497547453]) R))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) S) (C (P (G [1846,4483,63420] [] S) (P (G [1842,4441,59588] [50932960198,82952908175,121277193559,153297141536] S) (C (P (G [1834,4318,55344] [40014651862] S) (K 6 (P (G [1808,4188,50559] [17029575947,19101550779] S) (K 2 (P (G [1797,4090,47951] [113889131340,53932630121,166100655433,106144154214] S) (K 4 (P (G [1780,4019,45778] [] S) (P (G [1776,3985,44248] [] S) (C (P (E 4 (Z 3 2 [1769,3929,42078] []) S) (K 2 (P (G [1759,3854,39821] [] S) (K 3 (P (G [1747,3781,37720] [70822527465,33188130467] S) (K 2 (P (E 4 (K 2 (P (L [3720,36144] [2647954781]) (C (P (L [3701,35215] [5139237945]) (K 2 (P (L [3672,33973] [14980311611]) (K 3 (P (L [3635,32956] [13333202444]) (C (P (L [3617,31990] [1170860388]) (K 3 (P (L [3581,30615] [15890520682]) (K 4 (P (L [3538,29743] [3258609400]) (P (L [3530,28914] [9258514667]) (K 4 (P (L [3489,28113] [13000883146]) (P (L [3480,27601] [3829627869]) (K 2 (P (L [3457,26978] [9585270935]) (C (P (L [3441,26377] [14904264968]) (K 2 (P (L [3418,25569] [7491703404]) (K 3 (P (L [3388,24903] [9094640546]) (C (P (L [3373,24581] [12042727603]) (P (L [3366,24265] [12809303755]) (C (P (L [3351,23454] [4473067006]) (K 5 (P (L [3309,22491] [9432219637]) (K 3 (P (L [3282,21941] [15963194036]) (C (P (L [3268,21414] [3973727894]) (K 3 (P (L [3242,20903] [5739820553]) (C (P (L [3229,20492] [4598176685]) (K 2 (P (L [3210,19784] [11482453740]) R))))))))))))))))))))))))))))))))))))))))))) S) (K 2 (P (G [1728,3671,34657] [] S) (C (P (G [1722,3624,33086] [] S) (K 2 (P (G [1713,3559,31601] [] S) (K 3 (P (G [1701,3506,30056] [89965789439,182960234601,6057311446,99051756608] S) (C (P (E 4 (Z 3 2 [1696,3454,28477] []) S) (K 3 (P (G [1685,3379,27125] [] S) (K 4 (P (G [1671,3330,25740] [] S) (P (G [1668,3284,24908] [149593362189,148740659318,126761105526,125908402655] S) (K 4 (P (G [1655,3238,23886] [] S) (P (G [1653,3208,23239] [177120317586,189067528798,109467778414,121414989626] S) (K 2 (P (G [1645,3172,22411] [] S) (C (P (G [1640,3136,21529] [] S) (K 2 (P (G [1633,3088,20688] [] S) (K 3 (P (G [1623,3047,20062] [186046422414,189968637778,99887088094,103809303458] S) (C (P (G [1619,3027,19633] [] S) (P (G [1616,3008,18895] [225407955281,128408108331] S) R))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem box_2 : (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,false⟩, ⟨137,1,false⟩],139,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨137,2,true⟩, ⟨157,1,true⟩],579,3⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,true⟩, ⟨11,2,true⟩, ⟨137,2,true⟩],189,4⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_41,(List.forall_mem_cons.mpr ⟨node_42,(by simp)⟩)⟩) (E 2 (E 3 (Z 3 2 [4046,12447,113777,85730139] []) (E 3 (P (G [2414,9720,625767] [] (L [466,824,4501] [414321038,436727340,251973123,503946246,364004633,615977756,453629841,705602964])) (K 4 (P (G [2359,9326,554023] [] (Z 3 2 [445,764,3718] [470444649,126461832,107909674])) (P (G [2348,9085,506438] [64617609045,17630635083] (L [441,739,3353] [421219952,460873539,289917150,579834300,488185085,778102235,646799433,936716583])) (K 2 (P (E 4 (K 2 (Q (C (Q (K 2 (Q (K 2 (Q (Q (K 4 (Q (Q (C (Q (Q (K 5 (Q (K 5 (Q (C (Q (Q (C (Q (K 2 (Q (Q (K 4 (Q (K 2 (Q (K 2 (Q (K 2 (Q (Q (K 2 (Q (C (Q (Q (K 4 (Q (K 6 (Q (C (Q (Q (C (Q (K 6 (Q (K 2 (Q (K 4 (Q (Q (C (Q (K 2 (Q (K 3 (Q (K 2 (Q (K 2 (Q (C (Q (K 2 (Q (K 3 (Q (C (Q (K 3 (Q (K 4 (Q (Q (K 4 (Q (Q (K 2 (Q (C (Q (K 2 (Q (K 3 (Q (C (Q (Q (C (Q (K 5 (Q (K 3 (P (L [5059,52129] [2213135828,24344494108,39836444904,61967803184]) (C (P (L [5038,50875] [43121043263,74039940158,55654014411,6514604159]) (K 3 (P (L [4997,49661] [77084221615,47343366295,26524767571,76842219398]) (C (P (L [4978,48686] [18058902312,38531311138,4827013028,25299421854]) (K 2 (P (L [4948,47004] [66132668285,6934586812,69571729072,10373647599]) (K 5 (P (L [4891,45745] [47706553495,44422245563,58134891440,54850583508]) (P (L [4881,44054] [23032094125,13178113934,14286158515,4432178324]) (K 8 (P (L [4800,42121] [808374660,8892121260,14550743880,22634490480]) (K 2 (P (L [4773,40911] [68417310042,32065646139,30636973551,74343616795]) (K 4 (P (L [4730,39749] [51666016914,7918036025,49346925835,5598944946]) (K 2 (P (L [4705,38910] [11441747295,45800913098,45834837016,135695672]) (K 2 (P (L [4680,38365] [487195214,5359147354,8769513852,13641465992]) (P (L [4672,37833] [7495848396,2396025209,54866963981,49767140794]) (K 2 (P (L [4647,36802] [22541568307,7782329936,5456693791,70755762567]) (U 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (Z 3 2 [429,697,2916] [436015544,512658111,742585812])) (K 2 (P (G [2289,8478,415566] [50460145833,56470628007] (L [419,664,2549] [315788602,91863814,723441018,433485743,617213371,327258096,734910512,444955237])) (C (P (G [2271,8230,378421] [] (Z 3 2 [412,636,2265] [144993749,779975,581534946])) (K 2 (P (G [2244,7949,349150] [23319617822] (Z 3 2 [402,604,2018] [725392370,512080709,885542019])) (K 2 (P (G [2219,7771,316246] [] (G [393,580,1766] [28411948433280,1483893646221,25655148556028,18657655155303,21625442447745,14627949047020,11871149169768,4873655769043] S)) (P (G [2211,7523,293306] [68951684006,20716022762,42282497489,86265898908] (Z 3 2 [390,559,1620] [509722645,263934818,539967630])) (K 3 (U 1))))))))))))))))) (E 3 (L [345,468,830,4567] []) S))) (E 2 (L [2221,5597,34305,7793649] []) (E 2 (L [1220,2516,10343,708513] []) (E 2 (L [669,1131,3118,64410] []) (E 2 (E 3 (Z 3 2 [367,508,940,5855] []) S) (E 2 (L [201,228,283,532] []) S)))))) _ (by decide) (by decide) (by decide)
end RankTwelveCertificate

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  have hb_0 : RankTwelveExport.closed ([(3,2,true), (5,2,true), (11,2,false), (127,1,false)],129,4) :=
    (RankTwelveExport.closed_iff ([(3,2,true), (5,2,true), (11,2,false), (127,1,false)],129,4)).mpr RankTwelveCertificate.box_0
  have hb_1 : RankTwelveExport.closed ([(3,2,true), (5,2,true), (11,2,false), (131,1,false)],133,4) :=
    (RankTwelveExport.closed_iff ([(3,2,true), (5,2,true), (11,2,false), (131,1,false)],133,4)).mpr RankTwelveCertificate.box_1
  have hb_2 : RankTwelveExport.closed ([(3,2,true), (5,2,true), (11,2,false), (137,1,false)],139,4) :=
    (RankTwelveExport.closed_iff ([(3,2,true), (5,2,true), (11,2,false), (137,1,false)],139,4)).mpr RankTwelveCertificate.box_2
  exact ⟨hb_0, hb_1, hb_2⟩
