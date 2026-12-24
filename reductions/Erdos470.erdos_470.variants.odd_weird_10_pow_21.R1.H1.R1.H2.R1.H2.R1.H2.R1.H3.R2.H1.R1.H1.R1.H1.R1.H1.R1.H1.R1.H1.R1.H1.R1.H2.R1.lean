import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
For three-adic valuation four without a factor five, centered divisor
intervals from a finite table of the first three primes bound the positive
excess below 147. Four independent finite checks cover the remaining
prime-count cases.

Research by Maurizio Parton with Codex. Uses the coordinate lemmas from
#15985 and the interval criteria of the direct ancestors.
-/

namespace OddWeirdFourNoFiveCoordinates

open Finset

private abbrev Coordinates := List (ℕ × ℕ)

private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

private def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

private def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

private def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

private def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private structure Slot where
  prime : ℕ
  exponent : ℕ
  fixed : Bool

private def Slot.Fits (s : Slot) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.prime = x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

private def Slot.upper (s : Slot) : ℚ :=
  if s.fixed then index s.prime s.exponent else limitingIndex s.prime

private def Slot.minimum (s : Slot) : ℕ × ℕ := (s.prime, s.exponent)

private def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

private def tailUpper : ℕ → ℕ → ℚ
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

private def PrimeCoordinates (xs : Coordinates) : Prop :=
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


end OddWeirdFourNoFiveCoordinates

namespace OddWeirdFourNoFiveCoordinates

open Finset

private def LastRepeated : Coordinates → Prop
  | [] => True
  | [x] => 2 ≤ x.2
  | _ :: y :: ys => LastRepeated (y :: ys)

private def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, 1 => p * p
  | p, r + 2 => p * tailMinimum (p + 2) (r + 1)

theorem tailMinimum_mono {p q : ℕ} (h : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r using Nat.twoStepInduction generalizing p q with
  | zero => simp [tailMinimum]
  | one => exact Nat.mul_le_mul h h
  | more r ih₁ ih₂ =>
    exact Nat.mul_le_mul h (ih₂ (by omega))

theorem tailMinimum_le_number {p : ℕ} {xs : Coordinates}
    (h : TailFits p xs) (rep : LastRepeated xs) : tailMinimum p xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [tailMinimum,number]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,hq,hprime,hodd,he,ht⟩ := h
    cases xs with
    | nil =>
      have hx : p^2 ≤ q^e :=
        (Nat.pow_le_pow_left hpq 2).trans (Nat.pow_le_pow_right (by omega) rep)
      simpa [tailMinimum, number, pow_two] using hx
    | cons y ys =>
      have first : p ≤ q^e := hpq.trans (Nat.le_self_pow he.ne' q)
      have rest := (tailMinimum_mono (p:=p+2) (q:=q+2) (by omega) (y::ys).length).trans (ih ht rep)
      exact Nat.mul_le_mul first rest

theorem powerSum_ge_pow (p e : ℕ) : p^e ≤ powerSum p e := by
  cases e with
  | zero => simp [powerSum]
  | succ e => rw [powerSum]; omega

theorem index_one_le {p : ℕ} (hp : 0<p) (e : ℕ) : (1:ℚ) ≤ index p e := by
  have pos : (0:ℚ)<(p:ℚ)^e := pow_pos (by exact_mod_cast hp) _
  rw [index,le_div_iff₀ pos,one_mul]
  exact_mod_cast powerSum_ge_pow p e

theorem coordinate_one_le {xs : Coordinates} (h : ∀ x ∈ xs, 0<x.1) :
    (1:ℚ) ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa only [List.map_cons,List.prod_cons,one_mul] using
      mul_le_mul (index_one_le (h x (by simp)) x.2)
        (ih (fun y hy => h y (by simp [hy]))) (by norm_num : (0:ℚ)≤1)
        (index_nonneg x.1 x.2)

theorem tail_primes {p : ℕ} {xs : Coordinates} (h : TailFits p xs) :
    ∀ x ∈ xs, x.1.Prime := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨_,_,hq,_,_,ht⟩ := h
    simpa using And.intro hq (ih ht)

theorem powerSum_succ_mul (p e : ℕ) : powerSum p (e+1)=p*powerSum p e+1 := by
  induction e with
  | zero => simp [powerSum,Nat.add_comm]
  | succ e ih =>
    calc
      powerSum p (e+1+1)=powerSum p (e+1)+p^(e+1+1) := rfl
      _=p*powerSum p e+1+p^(e+1)*p := by rw [ih,pow_succ]
      _=p*(powerSum p e+p^(e+1))+1 := by ring
      _=p*powerSum p (e+1)+1 := rfl

theorem index_mono_exponent {p : ℕ} (hp : 0<p) : Monotone (index p) := by
  apply monotone_nat_of_le_succ
  intro e
  have hpow : (0:ℚ)<(p:ℚ)^e := pow_pos (by exact_mod_cast hp) _
  have hpq : (0:ℚ)<p := by exact_mod_cast hp
  rw [index,index,powerSum_succ_mul]
  push_cast
  rw [pow_succ,div_le_div_iff₀ hpow (mul_pos hpow hpq)]
  nlinarith

theorem index_antitone_base {p q e : ℕ} (hp : 0<p) (hpq : p≤q) :
    index q e ≤ index p e := by
  have hpq' : (p:ℚ)≤q := by exact_mod_cast hpq
  have pp : (0:ℚ)<p := by exact_mod_cast hp
  have qq : (0:ℚ)<q := lt_of_lt_of_le pp hpq'
  have asSum (p e : ℕ) (hp : (0:ℚ)<p) :
      index p e = ∑ j ∈ range (e+1), (1/(p:ℚ))^j := by
    induction e with
    | zero => simp [index,powerSum]
    | succ e ih =>
      rw [sum_range_succ,←ih]
      dsimp [index]
      rw [powerSum_succ_mul]
      push_cast
      have hp0 : (p:ℚ)≠0 := ne_of_gt hp
      rw [one_div_pow,pow_succ]
      field_simp
  rw [asSum p e pp,asSum q e qq]
  apply sum_le_sum
  intro j hj
  exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le pp hpq') _

private def tailNum : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => p*tailNum (p+2) r

private def tailDen : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => (p-1)*tailDen (p+2) r

theorem tailDen_pos {p : ℕ} (hp : 1<p) (r : ℕ) : 0<tailDen p r := by
  induction r generalizing p with
  | zero => simp [tailDen]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

theorem tailUpper_eq {p : ℕ} (hp : 1<p) (r : ℕ) :
    tailUpper p r = (tailNum p r:ℚ)/(tailDen p r:ℚ) := by
  induction r generalizing p with
  | zero => simp [tailUpper,tailNum,tailDen]
  | succ r ih =>
    rw [tailUpper,ih (by omega)]
    simp only [limitingIndex,tailNum,tailDen,Nat.cast_mul,Nat.cast_sub (by omega : 1≤p),Nat.cast_one,
      div_mul_div_comm]

end OddWeirdFourNoFiveCoordinates


/-
Exception classification for the valuation-15 odd primitive-abundant slice.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The sound search calculus is adapted from the verified OddWeirdFourNoFiveCoordinates.Core
module (itself extending H4, PR #149992). Here the rejected predicate excludes
the listed cofactor values, and a new terminal rule recognizes those values.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdFourNoFiveCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdFourNoFiveCoordinates

namespace OddWeirdFourNoFiveCoordinates
open Finset
private def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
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

end OddWeirdFourNoFiveCoordinates

namespace OddWeirdFourNoFiveCoordinates
open Finset

theorem lastRepeated_of_max {xs : Coordinates} {q e : ℕ}
    (ho : xs.Pairwise (fun x y => x.1<y.1)) (mem : (q,e)∈xs)
    (max : ∀ x∈xs, x.1≤q) (rep : 2≤e) : LastRepeated xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    cases xs with
    | nil =>
      have h : (q,e)=x := by simpa using mem
      simpa [LastRepeated,←h] using rep
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp ho
      have rest : (q,e)∈y::ys := by
        rcases List.mem_cons.mp mem with eq|h
        · have a := head y (by simp)
          have b := max y (by simp)
          rw [←eq] at a
          omega
        · exact h
      exact ih tail rest (fun z hz => max z (by simp [hz]))

theorem powerSum_three (a : ℕ) : 2*powerSum 3 a+1=3^(a+1) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [powerSum_succ_mul,pow_succ]
    omega

end OddWeirdFourNoFiveCoordinates




namespace OddWeirdFourNoFiveArithmetic
open OddWeirdFourNoFiveCoordinates
private def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, p => decide (n%p ≠ 0) && trial n fuel (p+1)

private theorem trial_true (n fuel p : ℕ) : trial n fuel p = true ↔
    ∀ d, p ≤ d → d < p+fuel → ¬ d ∣ n := by
  induction fuel generalizing p with
  | zero =>
    simp only [trial,true_iff,Nat.add_zero]
    intro d lo hi
    omega
  | succ fuel ih =>
    have noFactor : n%p ≠ 0 ↔ ¬ p ∣ n := not_congr Nat.dvd_iff_mod_eq_zero.symm
    simp only [trial,Bool.and_eq_true,decide_eq_true_eq,noFactor,ih]
    constructor
    · rintro ⟨first,rest⟩ d lo hi
      by_cases same : d=p
      · exact same ▸ first
      · exact rest d (by omega) (by omega)
    · intro all
      exact ⟨all p (by omega) (by omega),fun d lo hi => all d (by omega) (by omega)⟩

private def primeTest (n : ℕ) : Bool := decide (2 ≤ n) && trial n (Nat.sqrt n-1) 2

theorem primeTest_true (n : ℕ) : primeTest n = true ↔ n.Prime := by
  simp only [primeTest,Bool.and_eq_true,decide_eq_true_eq,trial_true,Nat.prime_def_le_sqrt]
  constructor
  · exact fun ⟨minimum,trialPass⟩ => ⟨minimum,fun d lo hi => trialPass d lo (by omega)⟩
  · exact fun ⟨minimum,noDivisor⟩ => ⟨minimum,fun d lo hi => noDivisor d lo (by omega)⟩


end OddWeirdFourNoFiveArithmetic

namespace OddWeirdFourNoFiveFloors

open OddWeirdFourNoFiveCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdFourNoFiveArithmetic.primeTest p then p else advance fuel (p+1)

private theorem advance_ge (p fuel : ℕ) : p ≤ advance fuel p := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [advance]
    split
    · rfl
    · exact (Nat.le_succ p).trans (ih _)

private theorem advance_le {p q : ℕ} (bound : p ≤ q) (prime : Nat.Prime q) (fuel : ℕ) :
    advance fuel p ≤ q := by
  induction fuel generalizing p with
  | zero => exact bound
  | succ fuel ih =>
    rw [advance]
    split
    · exact bound
    · rename_i composite
      have different : p ≠ q := by
        rintro rfl
        exact composite ((OddWeirdFourNoFiveArithmetic.primeTest_true p).mpr prime)
      exact ih (by omega)

private theorem weaken {p q : ℕ} {xs : Coordinates} (bound : p ≤ q) (fit : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    rcases x with ⟨r,e⟩
    exact ⟨bound.trans fit.1,fit.2⟩

private def minimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, 1 => (advance 32 p)^2
  | p, r+2 => let q := advance 32 p; q*minimum (q+1) (r+1)

private def ceiling : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; limitingIndex q*ceiling (q+1) r

theorem minimum_mono_length {p : ℕ} (positive : 1 ≤ p) : Monotone (minimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero =>
    have qpos := positive.trans (advance_ge p 32)
    simpa only [minimum,one_pow] using Nat.pow_le_pow_left qpos 2
  | one =>
    have near := advance_ge (advance 32 p+1) 32
    have after : advance 32 p ≤ (advance 32 (advance 32 p+1))^2 :=
      (Nat.le_succ _).trans (near.trans (Nat.le_self_pow (by decide) _))
    simpa only [minimum,pow_two] using Nat.mul_le_mul_left (advance 32 p) after
  | more r _ ih =>
    simpa only [minimum] using Nat.mul_le_mul_left (advance 32 p) (ih (p:=advance 32 p+1) (by omega))

theorem minimum_le {p : ℕ} {xs : Coordinates} (fit : TailFits p xs) (rep : LastRepeated xs) :
    minimum p xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [minimum,number]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,_,prime,_,positive,rest⟩ := fit
    have lower := advance_le hpq prime 32
    cases xs with
    | nil =>
      have product := (Nat.pow_le_pow_left lower 2).trans (Nat.pow_le_pow_right prime.pos rep)
      simpa [minimum,number] using product
    | cons y ys =>
      have base := lower.trans (Nat.le_self_pow positive.ne' q)
      have tail := ih (weaken (by omega : advance 32 p+1 ≤ q+2) rest) rep
      exact Nat.mul_le_mul base tail

theorem ceiling_nonneg {p : ℕ} (positive : 1 < p) (r : ℕ) : 0 ≤ ceiling p r := by
  induction r generalizing p with
  | zero => simp [ceiling]
  | succ r ih =>
    have qpos := positive.trans_le (advance_ge p 32)
    exact mul_nonneg (limitingIndex_nonneg qpos) (ih (by omega))

theorem prod_le_ceiling {p : ℕ} {xs : Coordinates} (positive : 1 < p) (fit : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ ceiling p xs.length := by
  induction xs generalizing p with
  | nil => simp [ceiling]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,_,prime,_,_,rest⟩ := fit
    have lower := advance_le hpq prime 32
    have qpos := positive.trans_le (advance_ge p 32)
    have first := (index_le_limitingIndex (e:=e) prime.one_lt).trans (limitingIndex_antitone qpos lower)
    have tail := ih (by omega : 1 < advance 32 p+1) (weaken (by omega : advance 32 p+1 ≤ q+2) rest)
    exact mul_le_mul first tail (coordinate_prod_nonneg xs) (limitingIndex_nonneg qpos)

theorem feasible {m s p : ℕ} {xs : Coordinates} {C : ℚ} (mPos : 0 < m) (pPos : 1 < p)
    (cover : (s:ℚ)/m ≤ C) (fit : TailFits p xs) (rep : LastRepeated xs)
    (size : m*number xs < 10^21) (abundant : 2*(m*number xs) < s*divisorSum xs) :
    m*minimum p xs.length < 10^21 ∧ 2 < C*ceiling p xs.length := by
  refine ⟨(Nat.mul_le_mul_left m (minimum_le fit rep)).trans_lt size,?_⟩
  have positive : 0 < m*number xs := Nat.mul_pos mPos (number_pos (tail_primes fit))
  have ratio : (2:ℚ) < ((s*divisorSum xs:ℕ):ℚ)/((m*number xs:ℕ):ℚ) := by
    rw [lt_div_iff₀ (by exact_mod_cast positive)]
    exact_mod_cast abundant
  have rearranged : ((s*divisorSum xs:ℕ):ℚ)/((m*number xs:ℕ):ℚ) =
      (s:ℚ)/m * (xs.map fun x => index x.1 x.2).prod := by
    rw [coordinate_index_eq]
    push_cast
    rw [div_mul_div_comm]
  rw [rearranged] at ratio
  exact ratio.trans_le (mul_le_mul cover (prod_le_ceiling pPos fit)
    (coordinate_prod_nonneg xs) (le_trans (by positivity) cover))

private def possible (base p r : ℕ) (upper : ℚ) : Prop :=
  base*minimum p r < 10^21 ∧ 2 < upper*ceiling p r

private instance (base p r : ℕ) (upper : ℚ) : Decidable (possible base p r upper) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem firstPrimeBelowNineteen (r : ℕ) (rLo : 5 ≤ r) (rHi : r ≤ 12) :
    ¬ possible (3^8) 19 r (3/2) := by
  interval_cases r <;> decide +kernel

theorem afterFiveBelowOneHundredFive (r : ℕ) (rLo : 4 ≤ r) (rHi : r ≤ 13) :
    ¬ possible (3^5*5) 105 r (15/8) := by
  interval_cases r <;> decide +kernel

theorem boundSecondPrime (p r : ℕ) (pCases : p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17)
    (rLo : 4 ≤ r) (rHi : r ≤ 11) :
    let cutoff := if p=7 then 47 else if p=11 then 31 else 29
    ¬ possible (3^8*p) cutoff r ((3/2)*(p:ℚ)/(p-1)) := by
  rcases pCases with rfl | rfl | rfl | rfl <;> interval_cases r <;> decide +kernel

theorem specialPairLength (r : ℕ) (rLo : 3 ≤ r) (rHi : r ≤ 11) :
    possible (3^8*17*23) 25 r ((3/2)*(17/16)*(23/22)) → r = 7 := by
  interval_cases r <;> decide +kernel

theorem specialPairThirdPrime : ¬ possible (3^8*17*23) 31 7 ((3/2)*(17/16)*(23/22)) := by
  decide +kernel

theorem specialPairImpossible (a b c : ℕ) (ap : 0 < a) (bp : 0 < b) (cp : 0 < c)
    (size : 3^8*17^a*23^b*29^c*minimum 31 6 < 10^21)
    (abundance : 2 < (3/2)*index 17 a*index 23 b*index 29 c*ceiling 31 6) : False := by
  have excludes (a0 b0 c0 : ℕ) (ha : a0 ≤ a) (hb : b0 ≤ b) (hc : c0 ≤ c)
      (large : 10^21 ≤ 3^8*17^a0*23^b0*29^c0*minimum 31 6) : False := by
    exact size.not_ge (large.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ha))
        (Nat.pow_le_pow_right (by decide) hb)) (Nat.pow_le_pow_right (by decide) hc))))
  have aSmall : a ≤ 2 := by
    by_contra! h
    exact excludes 3 1 1 (by omega) bp cp (by decide +kernel)
  have bSmall : b ≤ 2 := by
    by_contra! h
    exact excludes 1 3 1 ap (by omega) cp (by decide +kernel)
  have cSmall : c ≤ 2 := by
    by_contra! h
    exact excludes 1 1 3 ap bp (by omega) (by decide +kernel)
  interval_cases a <;> interval_cases b <;> interval_cases c
  all_goals
    first
    | exact abundance.not_ge (by decide +kernel)
    | exact size.not_ge (by decide +kernel)


end OddWeirdFourNoFiveFloors


namespace OddWeirdFourNoFiveIntervals

open Finset

private def represented (D : Finset ℕ) (u : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = u

private def central (D : Finset ℕ) (L : ℕ) : Prop :=
  ∀ u, L ≤ u → u + L ≤ ∑ d ∈ D, d → represented D u

private def subsetBits : List ℕ → ℕ
  | [] => 1
  | d :: rest => let bits := subsetBits rest; bits ||| (bits <<< d)

theorem represented_of_testBit {D : List ℕ} (distinct : D.Nodup) {u : ℕ}
    (hit : (subsetBits D).testBit u = true) : represented D.toFinset u := by
  induction D generalizing u with
  | nil =>
    change (1 : ℕ).testBit u = true at hit
    have eq := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hit
    subst u
    exact ⟨∅,empty_subset _,sum_empty⟩
  | cons d rest ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp distinct
    simp only [subsetBits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hit
    rcases hit with without | ⟨le,withHead⟩
    · obtain ⟨S,sub,total⟩ := ih nodup without
      rw [List.toFinset_cons]
      exact ⟨S,sub.trans (subset_insert d rest.toFinset),total⟩
    · obtain ⟨S,sub,total⟩ := ih nodup withHead
      have freshS : d ∉ S := fun h => fresh (List.mem_toFinset.mp (sub h))
      rw [List.toFinset_cons]
      refine ⟨insert d S,insert_subset_insert d sub,?_⟩
      rw [sum_insert freshS,total]
      omega

private def centralBits (D : List ℕ) (L : ℕ) : Bool :=
  let total := ∑ d ∈ D.toFinset, d
  let bits := subsetBits D
  (List.range (total+1)).all fun u => !(decide (L ≤ u ∧ u+L ≤ total)) || bits.testBit u

theorem central_of_bits {D : List ℕ} {L : ℕ} (distinct : D.Nodup)
    (verified : centralBits D L = true) : central D.toFinset L := by
  intro u low high
  have listed : u ∈ List.range ((∑ d ∈ D.toFinset, d)+1) := List.mem_range.mpr (by omega)
  change ((List.range ((∑ d ∈ D.toFinset, d)+1)).all fun u =>
    !(decide (L ≤ u ∧ u+L ≤ ∑ d ∈ D.toFinset, d)) || (subsetBits D).testBit u) = true at verified
  have tested := List.all_eq_true.mp verified u listed
  exact represented_of_testBit distinct (by simpa only [low,high,and_self,decide_true,Bool.not_true,
    Bool.false_or] using tested)

private def dense (b lower upper : ℕ) : Prop :=
  ∀ x, lower ≤ x → x < upper → ∃ d, d ∣ b ∧ d ≤ x ∧ x < 2*d

theorem dense_mul {b lower upper p : ℕ} (covered : dense b lower upper)
    (positive : 0 < p) (overlap : lower*p ≤ upper) : dense (b*p) lower (upper*p) := by
  intro x low high
  by_cases first : x < upper
  · obtain ⟨d,dvd,le,lt⟩ := covered x low first
    exact ⟨d,dvd.trans (dvd_mul_right b p),le,lt⟩
  · have dividedLow : lower ≤ x/p :=
      (Nat.le_div_iff_mul_le positive).mpr (overlap.trans (Nat.le_of_not_gt first))
    have dividedHigh : x/p < upper := (Nat.div_lt_iff_lt_mul positive).mpr high
    obtain ⟨d,dvd,le,lt⟩ := covered (x/p) dividedLow dividedHigh
    refine ⟨d*p,mul_dvd_mul_right dvd p,?_,?_⟩
    · exact (Nat.mul_le_mul_right p le).trans (Nat.div_mul_le_self x p)
    · simpa only [Nat.mul_assoc] using (Nat.div_lt_iff_lt_mul positive).mp lt

theorem dense_pow {b lower upper p : ℕ} (covered : dense b lower upper)
    (positive : 0 < p) (overlap : lower*p ≤ upper) (e : ℕ) :
    dense (b*p^e) lower (upper*p^e) := by
  induction e with
  | zero => simpa using covered
  | succ e ih =>
    have wider : upper ≤ upper*p^e := Nat.le_mul_of_pos_right _ (pow_pos positive _)
    simpa only [pow_succ, Nat.mul_assoc] using dense_mul ih positive (overlap.trans wider)

theorem dense_three_five {v : ℕ} (hv : 2 ≤ v) : dense (3^v*5) 3 (3^(v-1)*5) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hv
  have base : dense 45 3 15 := by
    intro x low high
    by_cases small : x < 5
    · exact ⟨3,by decide,low,by omega⟩
    · by_cases middle : x < 9
      · exact ⟨5,by decide,by omega,by omega⟩
      · exact ⟨9,by decide,by omega,by omega⟩
  have full := dense_pow base (p := 3) (by decide) (by decide) e
  have next : 2+e-1 = 1+e := by omega
  rw [next,pow_add,pow_add]
  norm_num [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at full ⊢
  convert full using 1
  ring

theorem dense_thirds_pow {b p : ℕ} (multiple : 3 ∣ b) (covered : dense b 3 (b/3))
    (positive : 0 < p) (fits : 9*p ≤ b) (e : ℕ) : dense (b*p^e) 3 (b*p^e/3) := by
  have overlap : 3*p ≤ b/3 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
    omega
  have factor : (b/3)*p^e = b*p^e/3 := by
    obtain ⟨k,rfl⟩ := multiple
    simp only [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  simpa only [factor] using dense_pow covered positive overlap e

theorem fit_of_cap {b p k N : ℕ} (positive : 0 < b) (power : k ≠ 0)
    (cap : b*p^k < N) (scale : 9^k*N ≤ b^(k+1)) : 9*p ≤ b := by
  by_contra! tooLarge
  have less : b^(k+1) < 9^k*(b*p^k) := by
    calc
      b^(k+1) = b*b^k := pow_succ' b k
      _ < b*(9*p)^k := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left tooLarge power) positive
      _ = 9^k*(b*p^k) := by rw [mul_pow]; ac_rfl
  have final := Nat.mul_lt_mul_of_pos_left cap (pow_pos (by decide : 0 < (9:ℕ)) k)
  exact (not_lt_of_ge scale) (less.trans final)

theorem dense_next {b lower upper previous next : ℕ} (covered : dense b lower upper)
    (low : lower ≤ previous) (order : previous < next) (high : next ≤ upper)
    (adjacent : ∀ d, d ∣ b → d < next → d ≤ previous) : next ≤ 2*previous := by
  obtain ⟨d,dvd,before,after⟩ := covered (next-1) (by omega) (by omega)
  have below := adjacent d dvd (by omega)
  omega

/-- The two translates of the central interval overlap or are adjacent. -/
theorem insert_central {D : Finset ℕ} {d L : ℕ} (fresh : d ∉ D)
    (overlap : d + 2*L ≤ (∑ e ∈ D, e) + 1) (cover : central D L) :
    central (insert d D) L := by
  intro u low high
  rw [sum_insert fresh] at high
  by_cases inside : u + L ≤ ∑ e ∈ D, e
  · obtain ⟨S, sub, total⟩ := cover u low inside
    exact ⟨S, sub.trans (subset_insert d D),total⟩
  · have lower : L ≤ u - d := by omega
    have upper : u - d + L ≤ ∑ e ∈ D, e := by omega
    obtain ⟨S, sub, total⟩ := cover (u-d) lower upper
    have freshS : d ∉ S := fun h => fresh (sub h)
    refine ⟨insert d S, insert_subset_insert d sub, ?_⟩
    rw [sum_insert freshS, total]
    omega

private def appendFits (L : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | S, d :: rest => d + 2*L ≤ S+1 ∧ appendFits L (S+d) rest

theorem append_central {D : Finset ℕ} {L : ℕ} {tail : List ℕ}
    (cover : central D L) (different : tail.Nodup) (new : ∀ d ∈ tail, d ∉ D)
    (fits : appendFits L (∑ e ∈ D,e) tail) : central (D ∪ tail.toFinset) L := by
  induction tail generalizing D with
  | nil => simpa using cover
  | cons d rest ih =>
    have fresh := new d (by simp)
    obtain ⟨notRest, nodupRest⟩ := List.nodup_cons.mp different
    have newRest : ∀ e ∈ rest, e ∉ insert d D := by
      intro e he inside
      rcases mem_insert.mp inside with eq | inside
      · exact notRest (eq ▸ he)
      · exact new e (by simp [he]) inside
    have expanded := insert_central fresh fits.1 cover
    have fitsRest : appendFits L (∑ e ∈ insert d D,e) rest := by
      simpa only [sum_insert fresh,add_comm] using fits.2
    have joined := ih expanded nodupRest newRest fitsRest
    simpa only [List.toFinset_cons, union_insert, insert_union] using joined

/-- Extend a seed by adding the least missing proper divisor at each step. -/
theorem central_of_dense {b lower upper L : ℕ} (covered : dense b lower upper)
    (properUpper : ∀ d ∈ b.properDivisors, d ≤ upper) (upperProper : upper ≤ b)
    {D : Finset ℕ} {top : ℕ} (sub : D ⊆ b.properDivisors) (low : lower ≤ top)
    (coversTop : ∀ d ∈ D, d ≤ top) (width : 2*top+2*L ≤ (∑ e ∈ D, e)+1)
    (cover : central D L) : central b.properDivisors L := by
  generalize sizeEq : (b.properDivisors \ D).card = size
  induction size using Nat.strong_induction_on generalizing D top with
  | h size ih =>
    let missing := b.properDivisors \ D
    by_cases nonempty : missing.Nonempty
    · let d := missing.min' nonempty
      have hd : d ∈ missing := min'_mem missing nonempty
      obtain ⟨proper,fresh⟩ := mem_sdiff.mp hd
      have nextFits : d ≤ 2*top := by
        by_cases small : d ≤ top
        · omega
        · obtain ⟨e,dvd,before,after⟩ := covered (d-1) (by omega)
            (by have := properUpper d proper; omega)
          have eProper : e ∈ b.properDivisors := Nat.mem_properDivisors.mpr
            ⟨dvd,by have := properUpper d proper; omega⟩
          have eIn : e ∈ D := by
            by_contra absent
            have eMissing : e ∈ missing := mem_sdiff.mpr ⟨eProper,absent⟩
            have le := min'_le missing e eMissing
            change d ≤ e at le
            omega
          have le := coversTop e eIn
          omega
      have extended := insert_central fresh (by omega) cover
      have remains : b.properDivisors \ insert d D = missing.erase d := by
        ext e
        simp only [missing,mem_sdiff,mem_insert,not_or,mem_erase]
        tauto
      have decreases : (b.properDivisors \ insert d D).card < size := by
        rw [remains, ← sizeEq]
        exact card_erase_lt_of_mem hd
      apply ih _ decreases (D:=insert d D) (top:=max d top)
      · exact insert_subset proper sub
      · exact low.trans (le_max_right _ _)
      · intro e he
        rcases mem_insert.mp he with rfl | existing
        · exact le_max_left _ _
        · exact (coversTop _ existing).trans (le_max_right _ _)
      · rw [sum_insert fresh]
        rcases le_total d top with smaller | larger
        · rw [max_eq_right smaller]
          omega
        · rw [max_eq_left larger]
          omega
      · exact extended
      · rfl
    · have eq : D = b.properDivisors := by
        refine Subset.antisymm sub ?_
        intro e he
        by_contra absent
        exact nonempty ⟨e,mem_sdiff.mpr ⟨he,absent⟩⟩
      simpa only [eq] using cover

/-- A central interval and zero give the required predecessor at every position below the total. -/
theorem central_gap {D : Finset ℕ} {L k : ℕ} (cover : central D L)
    (wide : 2*L ≤ ∑ d ∈ D, d) (hk : k < ∑ d ∈ D, d) :
    ∃ i, represented D i ∧ i ≤ k ∧ k < i + (L+1) := by
  by_cases low : k < L
  · exact ⟨0,⟨∅,empty_subset _,sum_empty⟩,by omega,by omega⟩
  · let P := ∑ d ∈ D, d
    change 2*L ≤ P at wide
    change k < P at hk
    let i := min k (P-L)
    have lower : L ≤ i := le_min (by omega) (by omega)
    have ile : i ≤ k := min_le_left _ _
    have cap : i ≤ P-L := min_le_right _ _
    refine ⟨i,cover i lower (by change i+L ≤ P; omega),ile,?_⟩
    by_cases inRange : k ≤ P-L
    · rw [show i = k from min_eq_left inRange]
      omega
    · rw [show i = P-L from min_eq_right (by omega)]
      omega

private def representedInt (D : Finset ℕ) (u : ℤ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, (d : ℤ) = u

private theorem cast_represented {D : Finset ℕ} {u : ℕ} (h : represented D u) :
    representedInt D u := by
  obtain ⟨S,sub,sumEq⟩ := h
  exact ⟨S,sub,by rw [← Nat.cast_sum,sumEq]⟩

theorem central_int {D : Finset ℕ} {L : ℕ} (cover : central D L) {y : ℤ}
    (low : (L : ℤ) ≤ y) (high : y ≤ (∑ e ∈ D, (e : ℤ)) - L) : representedInt D y := by
  have yNat : (y.toNat : ℤ) = y := Int.toNat_of_nonneg (by omega)
  have lowNat : L ≤ y.toNat := by exact_mod_cast (show (L : ℤ) ≤ y.toNat by rwa [yNat])
  have highNat : y.toNat + L ≤ ∑ e ∈ D, e := by
    rw [← Nat.cast_sum] at high
    exact_mod_cast (show (y.toNat : ℤ) + L ≤ ((∑ e ∈ D, e : ℕ) : ℤ) by
      rw [yNat]
      omega)
  simpa only [yNat] using cast_represented (cover y.toNat lowNat highNat)

theorem gap_int {D : Finset ℕ} {L : ℕ} (cover : central D L) (width : 2*L ≤ ∑ d ∈ D, d)
    {k : ℤ} (zero : 0 ≤ k) (high : k < ∑ d ∈ D, (d : ℤ)) :
    ∃ i : ℤ, representedInt D i ∧ k-(L+1 : ℤ) < i ∧ i ≤ k := by
  have kNat : (k.toNat : ℤ) = k := Int.toNat_of_nonneg zero
  have smaller : k.toNat < ∑ d ∈ D, d := by
    rw [← Nat.cast_sum] at high
    exact_mod_cast (show (k.toNat : ℤ) < ((∑ d ∈ D, d : ℕ) : ℤ) by rwa [kNat])
  obtain ⟨i,represented,below,above⟩ := central_gap cover width smaller
  refine ⟨i,cast_represented represented,?_,?_⟩
  · have translated : (k.toNat : ℤ) < (i : ℤ) + (L+1 : ℤ) := by exact_mod_cast above
    rw [kNat] at translated
    omega
  · rw [← kNat]
    exact_mod_cast below

theorem excess_small_of_center {D : Finset ℕ} {L : ℕ} {E G : ℤ}
    (size : 2004078 ≤ ∑ d ∈ D, d) (marginLow : 1 ≤ L) (marginHigh : L ≤ 315) (cover : central D L)
    (remaining : ∀ l g : ℤ, 1 ≤ l → 1 ≤ g →
      (2*g+1)*(2*l+8*g+8) ≤ ∑ d ∈ D, (d : ℤ) →
      (∀ y : ℤ, l ≤ y → y ≤ (∑ d ∈ D, (d : ℤ))-l → representedInt D y) →
      (∀ k : ℤ, 0 ≤ k → k < ∑ d ∈ D, (d : ℤ) → ∃ i, representedInt D i ∧ k-g < i ∧ i ≤ k) →
      E < l ∧ G < l) : E < 315 ∧ G < 315 := by
  have left : 2*(L+1)+1 ≤ 633 := by omega
  have right : 2*L+8*(L+1)+8 ≤ 3166 := by omega
  have sizeNat : (2*(L+1)+1)*(2*L+8*(L+1)+8) ≤ ∑ d ∈ D, d :=
    (Nat.mul_le_mul left right).trans size
  have sizeInt : (2*((L:ℤ)+1)+1)*(2*(L:ℤ)+8*((L:ℤ)+1)+8) ≤ ∑ d ∈ D, (d : ℤ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast sizeNat
  have width : 2*L ≤ ∑ d ∈ D, d := by omega
  have bound := remaining L ((L:ℤ)+1) (by exact_mod_cast marginLow) (by omega) sizeInt
    (fun _ lo hi => central_int cover lo hi) (fun _ lo hi => gap_int cover width lo hi)
  have upper : (L:ℤ) ≤ 315 := by exact_mod_cast marginHigh
  exact ⟨bound.1.trans_le upper,bound.2.trans_le upper⟩

end OddWeirdFourNoFiveIntervals

namespace OddWeirdFourNoFiveIntervals
open OddWeirdFourNoFiveCoordinates Finset
private theorem last_repeated_at_end (xs : Coordinates) (q j : ℕ) :
    LastRepeated (xs ++ [(q,j+2)]) := by
  induction xs with
  | nil => simp [LastRepeated]
  | cons x xs ih =>
    cases xs with
    | nil => simp [LastRepeated]
    | cons y ys => simpa [LastRepeated] using ih



private theorem exponentsPositive {p : ℕ} {xs : Coordinates} (fits : TailFits p xs) :
    ∀ x∈xs,0 < x.2 := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    intro y mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact fits.2.2.2.2.1
    · exact ih fits.2.2.2.2.2 y rest


private theorem numberFullAbundant {ys : Coordinates} (valid : PrimeCoordinates ys)
    (abundant : (number ys).Abundant) : 2*number ys < divisorSum ys := by
  rw [divisorSum_eq valid]
  exact Nat.abundant_iff_sum_divisors.mp abundant


end OddWeirdFourNoFiveIntervals

namespace OddWeirdFourNoFiveArithmetic

open OddWeirdFourNoFiveCoordinates OddWeirdFourNoFiveFloors ArithmeticFunction Finset

private theorem noFiveBase {b q e : ℕ} (three : 3 ∣ b) (noFive : ¬ 5 ∣ b)
    (prime : q.Prime) (largest : ∀ p ∈ b.primeFactors, p < q) (repeatPower : 2 ≤ e)
    (odd : Odd (b*q^e)) (many : 5 < (b*q^e).primeFactors.card) :
    ∃ ys : Coordinates, primeCoordinates b = (3,b.factorization 3)::ys ∧
      4 ≤ ys.length ∧ TailFits 7 (ys++[(q,e)]) ∧
      PrimeCoordinates ((3,b.factorization 3)::(ys++[(q,e)])) := by
  have oddB : Odd b := odd.of_dvd_nat (dvd_mul_right _ _)
  have oddQ : Odd q := odd.of_dvd_nat ((dvd_pow_self _ (by omega)).trans (dvd_mul_left _ _))
  obtain ⟨ys,coords,minimum⟩ := primeCoordinates_three oddB three
  have cardinal : (b*q^e).primeFactors.card = b.primeFactors.card+1 := by
    rw [Nat.primeFactors_mul oddB.pos.ne' (pow_ne_zero _ prime.ne_zero),
      Nat.primeFactors_prime_pow (by omega : e ≠ 0) prime, Finset.union_singleton]
    exact Finset.card_insert_of_notMem fun mem => (Nat.lt_irrefl _) (largest q mem)
  have baseCard := primeCoordinates_length b
  rw [coords,List.length_cons] at baseCard
  have slotsLo : 4 ≤ ys.length := by omega
  have inBase (x : ℕ×ℕ) (mem : x∈ys) : x∈primeCoordinates b := by rw [coords]; simp [mem]
  have lower x (mem : x∈ys) : 7≤x.1 := by
    have five := minimum x mem
    have xOdd := primeCoordinates_odd oddB (inBase x mem)
    have neq : x.1 ≠ 5 := by
      intro eq
      have divides := (Nat.mem_primeFactors.mp (mem_primeCoordinates.mp (inBase x mem)).1).2.1
      exact noFive (by simpa only [eq] using divides)
    obtain ⟨k,hk⟩ := xOdd
    omega
  have qLarge : 7≤q := by
    cases ys with
    | nil => simp at slotsLo
    | cons x ys =>
      have mem := inBase x (by simp)
      have below := largest x.1 (mem_primeCoordinates.mp mem).1
      exact (lower x (by simp)).trans below.le
  have sorted := primeCoordinates_pairwise b
  rw [coords] at sorted
  have suffixOrder : (ys++[(q,e)]).Pairwise (fun a z => a.1<z.1) := by
    refine List.pairwise_append.mpr ⟨(List.pairwise_cons.mp sorted).2,by simp,?_⟩
    intro x hx y hy
    rw [List.mem_singleton.mp hy]
    exact largest x.1 (mem_primeCoordinates.mp (inBase x hx)).1
  have factors (x : ℕ×ℕ) (mem : x∈ys++[(q,e)]) : x.1.Prime ∧ Odd x.1 ∧ 0<x.2 := by
    rcases List.mem_append.mp mem with left | right
    · have h := inBase x left
      exact ⟨(primeCoordinates_prime_pos h).1,primeCoordinates_odd oddB h,(primeCoordinates_prime_pos h).2⟩
    · rw [List.mem_singleton.mp right]
      exact ⟨prime,oddQ,by omega⟩
  have fit : TailFits 7 (ys++[(q,e)]) := by
    refine tailFits_of_sorted (by decide) (fun x mem => ?_) factors suffixOrder
    rcases List.mem_append.mp mem with left | right
    · exact lower x left
    · simpa only [List.mem_singleton.mp right] using qLarge
  refine ⟨ys,coords,slotsLo,fit,fun x mem => ?_,List.pairwise_cons.mpr ⟨?_,suffixOrder⟩⟩
  · rcases List.mem_cons.mp mem with rfl | rest
    · exact Nat.prime_three
    · exact (factors x rest).1
  · intro x mem
    rcases List.mem_append.mp mem with left | right
    · have low := lower x left
      omega
    · rw [List.mem_singleton.mp right]
      omega

end OddWeirdFourNoFiveArithmetic

namespace OddWeirdFourNoFiveDensity
open OddWeirdFourNoFiveCoordinates
private theorem lowerForTail {p : ℕ} {xs : Coordinates} (fits : TailFits p xs) :
    ∀ x∈xs,p≤x.1 := by
  induction xs generalizing p with
  | nil => simp
  | cons y ys ih =>
    rcases y with ⟨q,e⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact fits.1
    · exact (fits.1.trans (by omega : q≤q+2)).trans (ih fits.2.2.2.2.2 x later)

end OddWeirdFourNoFiveDensity

namespace OddWeirdFourNoFiveIntervals

open Finset

private theorem liftSummands {A B : Finset ℕ} {p x y : ℕ} (positive : 0 < p)
    (separate : Disjoint A (B.image (p * ·))) (left : represented A x) (right : represented B y) :
    represented (A ∪ B.image (p * ·)) (x+p*y) := by
  obtain ⟨S,hs,totalS⟩ := left
  obtain ⟨T,ht,totalT⟩ := right
  have scaled := Finset.image_subset_image ht (f := (p * ·))
  have disjoint : Disjoint S (T.image (p * ·)) := separate.mono hs scaled
  refine ⟨S ∪ T.image (p * ·), Finset.union_subset_union hs scaled, ?_⟩
  rw [Finset.sum_union disjoint, totalS, Finset.sum_image, ← Finset.mul_sum, totalT]
  intro a _ b _ eq
  exact Nat.eq_of_mul_eq_mul_left positive eq

private theorem coveredDecomposition {p a b L u : ℕ} (positive : 0 < p) (Lpos : 0 < L)
    (firstWidth : p*L+2*L ≤ a+1) (secondWidth : 2*L ≤ b) (lo : L ≤ u) (hi : u+L ≤ a+p*b) :
    ∃ x y, L ≤ x ∧ x+L ≤ a ∧ (y=0 ∨ y=b ∨ L ≤ y ∧ y+L ≤ b) ∧ u=x+p*y := by
  by_cases first : u < p*L+L
  · exact ⟨u,0,lo,by omega,Or.inl rfl,by simp⟩
  have cut : p*(b-L)+p*L = p*b := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (by omega : L ≤ b)]
  by_cases top : a-L+p*(b-L) < u
  · have xlo : L+p*b ≤ u := by omega
    exact ⟨u-p*b,b,by omega,by omega,Or.inr (Or.inl rfl),by omega⟩
  let y := min (b-L) ((u-L)/p)
  have yLow : L ≤ y := le_min (by omega) ((Nat.le_div_iff_mul_le positive).mpr (by rw [Nat.mul_comm L p]; omega))
  have yHigh : y ≤ b-L := min_le_left _ _
  have py : p*y ≤ u-L := by
    exact (Nat.mul_le_mul_left p (min_le_right _ _)).trans (Nat.mul_div_le _ _)
  have residual : u - p*y + L ≤ a := by
    by_cases atCap : b-L ≤ (u-L)/p
    · have eq : y = b-L := min_eq_left atCap
      rw [eq]
      omega
    · have eq : y = (u-L)/p := min_eq_right (by omega)
      have remBound : (u-L)%p < p := Nat.mod_lt _ positive
      have divide := Nat.mod_add_div (u-L) p
      have pSmall : p ≤ p*L := by
        simpa using Nat.mul_le_mul_left p (show 1 ≤ L by omega)
      rw [eq]
      omega
  exact ⟨u-p*y,y,by omega,residual,Or.inr (Or.inr ⟨yLow,by omega⟩),by omega⟩

theorem addScaledCentral {A B : Finset ℕ} {p L : ℕ} (positive : 0 < p) (Lpos : 0 < L)
    (coverA : central A L) (coverB : central B L) (separate : Disjoint A (B.image (p * ·)))
    (firstWidth : p*L+2*L ≤ (∑ d ∈ A, d)+1) (secondWidth : 2*L ≤ ∑ d ∈ B, d) :
    central (A ∪ B.image (p * ·)) L := by
  intro u lo hi
  have total : ∑ d ∈ A ∪ B.image (p * ·), d = (∑ d ∈ A, d)+p*(∑ d ∈ B, d) := by
    rw [Finset.sum_union separate, Finset.sum_image, ← Finset.mul_sum]
    intro a _ b _ eq
    exact Nat.eq_of_mul_eq_mul_left positive eq
  rw [total] at hi
  obtain ⟨x,y,xLo,xHi,yCases,rfl⟩ := coveredDecomposition positive Lpos firstWidth secondWidth lo hi
  apply liftSummands positive separate (coverA x xLo xHi)
  rcases yCases with rfl | rfl | ⟨lo,hi⟩
  · exact ⟨∅,empty_subset _,sum_empty⟩
  · exact ⟨B,Subset.rfl,rfl⟩
  · exact coverB y lo hi

private theorem newPowerNotDivides {m p : ℕ} (prime : p.Prime) (coprime : m.Coprime p)
    (k : ℕ) : ¬ p^(k+1) ∣ m*p^k := by
  intro divides
  have onlyPower := ((coprime.pow_right (k+1)).symm.dvd_mul_left).mp divides
  have tooSmall : p^k < p^(k+1) := by
    rw [pow_succ]
    simpa using Nat.mul_lt_mul_of_pos_left prime.one_lt (pow_pos prime.pos k)
  exact tooSmall.not_ge (Nat.le_of_dvd (pow_pos prime.pos _) onlyPower)

private theorem smallerInOldLayer {m p k d : ℕ} (prime : p.Prime)
    (divides : d ∣ m*p^(k+1)) (notNew : ¬ p^(k+1) ∣ d) : d ∣ m*p^k := by
  obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul divides
  obtain ⟨e,he,rfl⟩ := (Nat.dvd_prime_pow prime).mp hy
  have lower : e ≤ k := by
    by_contra! h
    have eq : e = k+1 := by omega
    subst e
    exact notNew (dvd_mul_left _ _)
  exact mul_dvd_mul hx (pow_dvd_pow _ lower)

private theorem newProperDivisors {m p : ℕ} (mPos : 0 < m) (prime : p.Prime) (k : ℕ) :
    (m*p^(k+1)).properDivisors = insert (m*p^k)
      ((m*p^k).properDivisors ∪ m.properDivisors.image (p^(k+1) * ·)) := by
  have pK := pow_pos prime.pos k
  have pNext := pow_pos prime.pos (k+1)
  have oldSize : m*p^k < m*p^(k+1) := by
    rw [pow_succ,← Nat.mul_assoc]
    simpa using Nat.mul_lt_mul_of_pos_left prime.one_lt (Nat.mul_pos mPos pK)
  have oldDvd : m*p^k ∣ m*p^(k+1) := mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))
  ext d
  simp only [Nat.mem_properDivisors,Finset.mem_insert,Finset.mem_union,Finset.mem_image]
  constructor
  · intro ⟨divides,small⟩
    by_cases new : p^(k+1) ∣ d
    · obtain ⟨z,rfl⟩ := new
      rw [Nat.mul_comm m] at divides small
      have divides' : z ∣ m := Nat.dvd_of_mul_dvd_mul_left pNext divides
      have small' : z < m := Nat.lt_of_mul_lt_mul_left small
      exact Or.inr (Or.inr ⟨z,⟨divides',small'⟩,rfl⟩)
    · have old := smallerInOldLayer prime divides new
      have le := Nat.le_of_dvd (Nat.mul_pos mPos pK) old
      by_cases equals : d = m*p^k
      · exact Or.inl equals
      · exact Or.inr (Or.inl ⟨old,lt_of_le_of_ne le equals⟩)
  · rintro (rfl | ⟨divides,small⟩ | ⟨z,⟨divides,small⟩,rfl⟩)
    · exact ⟨oldDvd,oldSize⟩
    · exact ⟨divides.trans oldDvd,small.trans oldSize⟩
    · rw [Nat.mul_comm m]
      exact ⟨mul_dvd_mul_left _ divides,Nat.mul_lt_mul_of_pos_left small pNext⟩

theorem centralPrimePowers {m p L : ℕ} (mPos : 0 < m) (prime : p.Prime) (coprime : m.Coprime p)
    (Lpos : 0 < L) (cover : central m.properDivisors L)
    (width : p*L+2*L ≤ ∑ d ∈ m.properDivisors, d)
    (lastFits : m+2*L ≤ p*(∑ d ∈ m.properDivisors, d)) (e : ℕ) :
    central (m*p^e).properDivisors L := by
  induction e with
  | zero => simpa using cover
  | succ k ih =>
    let A := (m*p^k).properDivisors
    let B := m.properDivisors
    let P := ∑ d ∈ B, d
    let t := p^k
    let s := p^(k+1)
    have tPos : 0 < t := pow_pos prime.pos _
    have sPos : 0 < s := pow_pos prime.pos _
    have sEq : s = p*t := by simp [s,t,pow_succ']
    have sums (scale : ℕ) (positive : 0 < scale) : ∑ d ∈ B.image (scale * ·), d = scale*P := by
      rw [Finset.sum_image,Finset.mul_sum]
      intro x _ y _ eq
      exact Nat.eq_of_mul_eq_mul_left positive eq
    have projected : B.image (t * ·) ⊆ A := by
      intro d mem
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp mem
      obtain ⟨divides,small⟩ := Nat.mem_properDivisors.mp hx
      apply Nat.mem_properDivisors.mpr
      change t*x ∣ m*t ∧ t*x < m*t
      rw [Nat.mul_comm m]
      exact ⟨mul_dvd_mul_left _ divides,Nat.mul_lt_mul_of_pos_left small tPos⟩
    have oldEnough : t*P ≤ ∑ d ∈ A, d := sums t tPos ▸ Finset.sum_le_sum_of_subset projected
    have layerNeverOld : ∀ d ∈ B.image (s * ·), ¬ d ∣ m*p^k := by
      intro d mem dvd
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp mem
      exact newPowerNotDivides prime coprime k ((dvd_mul_right s x).trans dvd)
    have separate : Disjoint A (B.image (s * ·)) := by
      rw [Finset.disjoint_left]
      intro d old new
      exact layerNeverOld d new (Nat.mem_properDivisors.mp old).1
    have repeatWidth : s*L+2*L ≤ ∑ d ∈ A, d := by
      have longer := (Nat.mul_le_mul_left t width).trans oldEnough
      have second : 2*L ≤ t*(2*L) := Nat.le_mul_of_pos_left _ tPos
      rw [Nat.mul_add] at longer
      have scaled : t*(p*L) = s*L := by rw [sEq]; ac_rfl
      rw [scaled] at longer
      omega
    have firstWidth : s*L+2*L ≤ (∑ d ∈ A, d)+1 := by omega
    have secondWidth : 2*L ≤ ∑ d ∈ B, d := width.trans' (Nat.le_add_left _ _)
    have new := addScaledCentral sPos Lpos (show central A L from ih)
      (show central B L from cover) separate firstWidth secondWidth
    have fresh : m*p^k ∉ A ∪ B.image (s * ·) := by
      intro mem
      rcases Finset.mem_union.mp mem with old | new
      · exact (Nat.mem_properDivisors.mp old).2.false
      · exact layerNeverOld _ new (dvd_refl _)
    have endFits : m*p^k +2*L ≤ (∑ d ∈ A ∪ B.image (s * ·), d) + 1 := by
      have wide := Nat.mul_le_mul_right t lastFits
      rw [Nat.add_mul] at wide
      have right : (p*P)*t = s*P := by rw [sEq]; ac_rfl
      rw [right] at wide
      have scaled : 2*L ≤ (2*L)*t := Nat.le_mul_of_pos_right _ tPos
      have layers : (∑ d ∈ B.image (s * ·), d) ≤ ∑ d ∈ A ∪ B.image (s * ·), d :=
        Finset.sum_le_sum_of_subset Finset.subset_union_right
      rw [sums _ sPos] at layers
      change m*t+2*L ≤ _
      omega
    rw [newProperDivisors mPos prime k]
    exact insert_central fresh endFits new

end OddWeirdFourNoFiveIntervals

namespace OddWeirdFourNoFiveExtension

open OddWeirdFourNoFiveIntervals OddWeirdFourNoFiveCoordinates ArithmeticFunction Finset

private def sumProper (m : ℕ) : ℕ := ∑ d ∈ m.properDivisors,d

private def Robust (m L : ℕ) : Prop :=
  central m.properDivisors L ∧ 2*m ≤ 3*sumProper m

private theorem deltaSum (m p e : ℕ) (mp : m.Coprime p) :
    p^e*sumProper m ≤ sumProper (m*p^e) := by
  have sigma (m : ℕ) : ArithmeticFunction.sigma 1 m = sumProper m+m := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    rfl
  have relativelyPrime := mp.pow_right e
  have equality := (isMultiplicative_sigma (k:=1)).map_mul_of_coprime relativelyPrime
  rw [sigma (m*p^e),sigma m] at equality
  have bottom : p^e ≤ ArithmeticFunction.sigma 1 (p^e) := by
    by_cases zero : p^e=0
    · simp [zero]
    rw [sigma]
    omega
  have grows := Nat.mul_le_mul_left (sumProper m+m) bottom
  rw [← equality,Nat.add_mul] at grows
  rw [Nat.mul_comm (p^e)]
  omega

private theorem fitFromCap {m p k L : ℕ} (mPos : 0 < m) (kPos : k ≠ 0)
    (cap : m*p^k < 10^21) (fit : (9*L)^k*10^21 ≤ m*(5*m)^k) : 9*L*p ≤ 5*m := by
  by_contra! wide
  have powers := Nat.pow_lt_pow_left wide kPos
  have below := Nat.mul_lt_mul_of_pos_left powers mPos
  have bound : m*(9*L*p)^k ≤ (9*L)^k*10^21 := by
    rw [mul_pow,show m*((9*L)^k*p^k) = (9*L)^k*(m*p^k) by ac_rfl]
    exact Nat.mul_le_mul_left _ cap.le
  exact below.not_ge (bound.trans fit)

private theorem robustExtendAtWidth {m p e L : ℕ} (mPos : 0 < m) (prime : p.Prime) (pLo : 13 ≤ p)
    (coprime : m.Coprime p) (Lpos : 0 < L) (cover : Robust m L) (width : p*L+2*L ≤ sumProper m) :
    Robust (m*p^e) L := by
  have last : m+2*L ≤ p*sumProper m := by
    have edge : 4*sumProper m ≤ p*sumProper m := Nat.mul_le_mul_right _ (by omega)
    have abundantMargin := cover.2
    omega
  refine ⟨centralPrimePowers mPos prime coprime Lpos cover.1 width last e,?_⟩
  have lower := Nat.mul_le_mul_right (p^e) cover.2
  have bigger := Nat.mul_le_mul_left 3 (deltaSum m p e coprime)
  calc
    2*(m*p^e) ≤ (3*sumProper m)*p^e := by simpa only [Nat.mul_assoc] using lower
    _ = 3*(p^e*sumProper m) := by ac_rfl
    _ ≤ 3*sumProper (m*p^e) := bigger

private theorem robustExtend {m p e L : ℕ} (mPos : 0 < m) (prime : p.Prime) (pLo : 13 ≤ p)
    (coprime : m.Coprime p) (Lpos : 0 < L) (cover : Robust m L) (fits : 9*L*p ≤ 5*m) :
    Robust (m*p^e) L := by
  have enough : 3*(p*L+2*L) ≤ 2*m := by
    apply Nat.le_of_mul_le_mul_left (c:=5) _ (by decide)
    calc
      5*(3*(p*L+2*L)) = (15*p+30)*L := by ring
      _ ≤ (18*p)*L := Nat.mul_le_mul_right L (by omega)
      _ = 2*(9*L*p) := by ring
      _ ≤ 5*(2*m) := by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_le_mul_left 2 fits
  have width : p*L+2*L ≤ sumProper m := Nat.le_of_mul_le_mul_left (enough.trans cover.2) (by decide)
  exact robustExtendAtWidth mPos prime pLo coprime Lpos cover width

private def Scale (k m L : ℕ) : Prop := (9*L)^k*10^21 ≤ m*(5*m)^k

private theorem scale_mono {k m larger L : ℕ} (h : m ≤ larger) (scale : Scale k m L) :
    Scale k larger L := by
  exact scale.trans (Nat.mul_le_mul h (Nat.pow_le_pow_left (Nat.mul_le_mul_left 5 h) _))

private def Valid (m q : ℕ) (xs : Coordinates) : Prop := PrimeCoordinates xs ∧
  ∀ x ∈ xs, 13 ≤ x.1 ∧ x.1 ≤ q ∧ 0 < x.2 ∧ m.Coprime x.1

private theorem validAfter {m q p a : ℕ} {xs : Coordinates} (valid : Valid m q ((p,a)::xs)) :
    Valid (m*p^a) q xs := by
  have primes : ∀ x ∈ xs, x.1.Prime := fun x hx => valid.1.1 x (by simp [hx])
  have ⟨prior,ordered⟩ := List.pairwise_cons.mp valid.1.2
  refine ⟨⟨primes,ordered⟩,?_⟩
  intro x mem
  obtain ⟨minimum,upper,pos,coprime⟩ := valid.2 x (by simp [mem])
  have separate := Nat.coprime_pow_primes a 1 (valid.1.1 (p,a) (by simp))
    (primes x mem) (prior x mem).ne
  exact ⟨minimum,upper,pos,coprime.mul_left (by simpa only [pow_one] using separate)⟩

private theorem robustLater {m q e L : ℕ} {xs : Coordinates} (mPos : 0 < m) (Lpos : 0 < L) (qRepeat : 2 ≤ e)
    (valid : Valid m q xs) (cover : Robust m L) (scale : Scale 3 m L)
    (cap : m*number xs*q^e < 10^21) : Robust (m*number xs) L := by
  induction xs generalizing m with
  | nil => simpa [number] using cover
  | cons x xs ih =>
    rcases x with ⟨p,a⟩
    have prime := valid.1.1 (p,a) (by simp)
    obtain ⟨min,upper,pos,coprime⟩ := valid.2 (p,a) (by simp)
    have restPos := number_pos (validAfter valid).1.1
    have last : p^2 ≤ q^e := (Nat.pow_le_pow_left upper 2).trans (Nat.pow_le_pow_right (by omega) qRepeat)
    have size : p^3 ≤ number ((p,a)::xs)*q^e := by
      rw [number_cons,show p^3=p*p^2 by ring]
      exact Nat.mul_le_mul ((Nat.le_self_pow pos.ne' _).trans (Nat.le_mul_of_pos_right _ restPos)) last
    have small : m*p^3 < 10^21 := (Nat.mul_le_mul_left m size).trans_lt (by simpa [Nat.mul_assoc] using cap)
    have fits := fitFromCap mPos (by decide : 3 ≠ 0) small scale
    have new := robustExtend mPos prime min coprime Lpos cover fits (e:=a)
    have pa := pow_pos prime.pos a
    have middle := ih (Nat.mul_pos mPos pa) (validAfter valid) new
      (scale_mono (Nat.le_mul_of_pos_right m pa) scale) (by simpa [number_cons,Nat.mul_assoc] using cap)
    simpa [number_cons,Nat.mul_assoc] using middle

theorem excessAtMargin {D : Finset ℕ} {L : ℕ} {E G : ℤ}
    (margin : 1 ≤ L) (cover : central D L)
    (size : (2*L+3)*(10*L+16) ≤ ∑ d∈D,d)
    (remaining : ∀ l g : ℤ, 1 ≤ l → 1 ≤ g →
      (2*g+1)*(2*l+8*g+8) ≤ ∑ d ∈ D, (d : ℤ) →
      (∀ y : ℤ, l ≤ y → y ≤ (∑ d ∈ D, (d : ℤ))-l → representedInt D y) →
      (∀ k : ℤ, 0 ≤ k → k < ∑ d ∈ D, (d : ℤ) → ∃ i, representedInt D i ∧ k-g < i ∧ i ≤ k) →
      E < l ∧ G < l) : E<L ∧ G<L := by
  have sizeInt : (2*((L:ℤ)+1)+1)*(2*(L:ℤ)+8*((L:ℤ)+1)+8) ≤ ∑ d∈D,(d:ℤ) := by
    rw [← Nat.cast_sum]
    have converted : (2*(L:ℤ)+3)*(10*(L:ℤ)+16) ≤ ((∑ d∈D,d : ℕ):ℤ) := by exact_mod_cast size
    convert converted using 1
    ring
  have width : 2*L ≤ ∑ d∈D,d := (show 2*L ≤ 10*L+16 by omega).trans
    ((Nat.le_mul_of_pos_left _ (by omega : 0<2*L+3)).trans size)
  exact remaining L ((L:ℤ)+1) (by exact_mod_cast margin) (by omega) sizeInt
    (fun _ lo hi => central_int cover lo hi) (fun _ lo hi => gap_int cover width lo hi)

end OddWeirdFourNoFiveExtension

namespace OddWeirdFourNoFiveSeeds

open Finset OddWeirdFourNoFiveIntervals OddWeirdFourNoFiveFloors

private def base (p r v a c : ℕ) : ℕ := 3^v*p^a*r^c

private def coordinateTuples (v a c : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (v+1)).product ((List.range (a+1)).product (List.range (c+1)))

private def coordinateValues (p r v a c : ℕ) : List ℕ :=
  (coordinateTuples v a c).map fun (i,j,k) => 3^i*p^j*r^k

private theorem coordinateValues_nodup {p r v a c : ℕ} (pPrime : p.Prime) (rPrime : r.Prime)
    (pLarge : 3 < p) (rLarge : p < r) : (coordinateValues p r v a c).Nodup := by
  have f (i j k : ℕ) : (3^i*p^j*r^k).factorization =
      Finsupp.single 3 i + Finsupp.single p j + Finsupp.single r k := by
    rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ pPrime.ne_zero))
      (pow_ne_zero _ rPrime.ne_zero),Nat.factorization_mul (pow_ne_zero _ (by decide))
      (pow_ne_zero _ pPrime.ne_zero),Nat.prime_three.factorization_pow,pPrime.factorization_pow,rPrime.factorization_pow]
  have injective : Function.Injective (fun t : ℕ × ℕ × ℕ => 3^t.1*p^t.2.1*r^t.2.2) := by
    rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ equal
    have h := congrArg Nat.factorization equal
    change (3^i*p^j*r^k).factorization = (3^i'*p^j'*r^k').factorization at h
    rw [f,f] at h
    have ip := congrArg (fun x : ℕ →₀ ℕ => x 3) h
    have jp := congrArg (fun x : ℕ →₀ ℕ => x p) h
    have kp := congrArg (fun x : ℕ →₀ ℕ => x r) h
    have p3 : p ≠ 3 := by omega
    have r3 : r ≠ 3 := by omega
    have rp : r ≠ p := by omega
    simp [p3,p3.symm,r3,r3.symm,rp,rp.symm] at ip jp kp
    exact Prod.ext ip (Prod.ext jp kp)
  exact ((List.nodup_range).product ((List.nodup_range).product List.nodup_range)).map injective

private def coordinateDivisors (p r v a c : ℕ) : Finset ℕ :=
  (coordinateValues p r v a c).toFinset.erase (base p r v a c)

private theorem coordinateDivisors_eq {p r v a c : ℕ} (pPrime : p.Prime) (rPrime : r.Prime) :
    coordinateDivisors p r v a c = (base p r v a c).properDivisors := by
  have pos : 0 < base p r v a c := Nat.mul_pos
    (Nat.mul_pos (pow_pos (by decide : 0 < 3) _) (pow_pos pPrime.pos _)) (pow_pos rPrime.pos _)
  ext d
  simp only [coordinateDivisors,coordinateValues,coordinateTuples,Finset.mem_erase,List.mem_toFinset,
    List.mem_map,Nat.mem_properDivisors]
  constructor
  · intro ⟨neq,⟨i,j,k⟩,present,equal⟩
    have outer := (List.mem_product (l₁:=List.range (v+1)) (l₂:=(List.range (a+1)).product (List.range (c+1)))).mp present
    have inner := (List.mem_product (l₁:=List.range (a+1)) (l₂:=List.range (c+1))).mp outer.2
    have hi := List.mem_range.mp outer.1
    have hj := List.mem_range.mp inner.1
    have hk := List.mem_range.mp inner.2
    rw [← equal] at neq ⊢
    have divides : 3^i*p^j*r^k ∣ base p r v a c :=
      mul_dvd_mul (mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))) (pow_dvd_pow _ (by omega))
    exact ⟨divides,lt_of_le_of_ne (Nat.le_of_dvd pos divides) neq⟩
  · intro ⟨divides,small⟩
    obtain ⟨m,z,hm,hz,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul divides
    obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hm
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hx
    obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow pPrime).mp hy
    obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow rPrime).mp hz
    exact ⟨small.ne,(i,j,k),by simp [show i<v+1 by omega,show j<a+1 by omega,show k<c+1 by omega],rfl⟩

private def rawRest (p r v a c : ℕ) (seed : List ℕ) : List ℕ :=
  (coordinateValues p r v a c).filter fun d => decide (d ≠ base p r v a c ∧ (243 < d ∨ d ∉ seed))

private def mergeFuel : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs++ys
  | _+1, [], ys => ys
  | _+1, x::xs, [] => x::xs
  | fuel+1, x::xs, y::ys =>
      if x ≤ y then x::mergeFuel fuel xs (y::ys) else y::mergeFuel fuel (x::xs) ys

private theorem mergeFuel_perm (fuel : ℕ) (xs ys : List ℕ) : List.Perm (mergeFuel fuel xs ys) (xs++ys) := by
  induction fuel generalizing xs ys with
  | zero => rfl
  | succ fuel ih =>
    cases xs with
    | nil => simp [mergeFuel]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeFuel]
      | cons y ys =>
        simp only [mergeFuel]
        split
        · exact List.Perm.cons x (ih xs (y::ys))
        · exact (List.Perm.cons y (ih (x::xs) ys)).trans List.perm_middle.symm

private def sortFuel : ℕ → List ℕ → List ℕ
  | 0, values => values
  | fuel+1, values =>
      if values.length ≤ 1 then values
      else
        let half := values.length/2
        mergeFuel values.length (sortFuel fuel (values.take half)) (sortFuel fuel (values.drop half))

private theorem sortFuel_perm (fuel : ℕ) (values : List ℕ) : List.Perm (sortFuel fuel values) values := by
  induction fuel generalizing values with
  | zero => rfl
  | succ fuel ih =>
    rw [sortFuel]
    split
    · rfl
    · exact (mergeFuel_perm _ _ _).trans (by
        simpa only [List.take_append_drop] using
          (ih (values.take (values.length/2))).append (ih (values.drop (values.length/2))))

private def rest (p r v a c : ℕ) (seed : List ℕ) : List ℕ :=
  sortFuel 13 (rawRest p r v a c seed)

private def fits : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | L, total, d::ds => decide (d+2*L ≤ total+1) && fits L (total+d) ds

private theorem fits_sound {L total : ℕ} {ds : List ℕ} (checked : fits L total ds = true) :
    appendFits L total ds := by
  induction ds generalizing total with
  | nil => trivial
  | cons d ds ih =>
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at checked
    exact ⟨checked.1, ih checked.2⟩

private def checkGiven (p r v a c L : ℕ) (seed : List ℕ) : Bool :=
  let tail := rest p r v a c seed
  fits L seed.sum tail &&
    decide (2*base p r v a c ≤ 3*(seed.sum+tail.sum))

private theorem checkGiven_sound {p r v a c L : ℕ} {seed : List ℕ}
    (pPrime : p.Prime) (rPrime : r.Prime) (pLarge : 3<p) (rLarge : p<r) (distinct : seed.Nodup)
    (located : ∀ d ∈ seed, d≤243 ∧ d∈(base p r v a c).properDivisors)
    (centralSeed : centralBits seed L = true) (verified : checkGiven p r v a c L seed = true) :
    central (base p r v a c).properDivisors L ∧ 2*base p r v a c ≤ 3*(∑ d ∈ (base p r v a c).properDivisors,d) := by
  simp only [checkGiven,Bool.and_eq_true,decide_eq_true_eq] at verified
  let ds := coordinateDivisors p r v a c
  let tail := rest p r v a c seed
  let extra := ds.filter fun d => d ∉ seed.toFinset
  have all : ds = (base p r v a c).properDivisors := coordinateDivisors_eq pPrime rPrime
  have tailSet : tail.toFinset = extra := by
    ext d
    change d ∈ (sortFuel 13 (rawRest p r v a c seed)).toFinset ↔ d∈extra
    rw [List.mem_toFinset,(sortFuel_perm _ _).mem_iff]
    simp only [rawRest,extra,ds,List.mem_toFinset,
      List.mem_filter,decide_eq_true_eq,Finset.mem_filter,coordinateDivisors,Finset.mem_erase]
    by_cases inSeed : d∈seed
    · have small : ¬ 243<d := by have := (located d inSeed).1; omega
      simp [inSeed,small]
    · simp [inSeed,and_comm]
  have seedInside : seed.toFinset ⊆ ds := by
    intro d mem
    rw [all]
    exact (located d (List.mem_toFinset.mp mem)).2
  have coverSet : seed.toFinset ∪ tail.toFinset = ds := by
    rw [tailSet]
    ext d
    constructor
    · intro h
      rcases Finset.mem_union.mp h with old | new
      · exact seedInside old
      · exact (Finset.mem_filter.mp new).1
    · intro mem
      by_cases existsAlready : d ∈ seed.toFinset
      · exact Finset.mem_union_left _ existsAlready
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem,existsAlready⟩)
  have tailNodup : tail.Nodup := (sortFuel_perm _ _).nodup_iff.mpr
    ((coordinateValues_nodup pPrime rPrime pLarge rLarge).filter _)
  have fresh : ∀ d ∈ tail, d ∉ seed.toFinset := by
    intro d mem
    have inExtra : d ∈ extra := tailSet ▸ List.mem_toFinset.mpr mem
    exact (Finset.mem_filter.mp inExtra).2
  have disjoint : Disjoint seed.toFinset tail.toFinset := Finset.disjoint_left.mpr fun d s t =>
    fresh d (List.mem_toFinset.mp t) s
  have seedSum : (∑ d ∈ seed.toFinset,d) = seed.sum := by
    simpa using List.sum_toFinset id distinct
  have covers := append_central (central_of_bits distinct centralSeed) tailNodup fresh
    (fits_sound (by simpa only [seedSum] using verified.1))
  rw [coverSet,all] at covers
  have sumAll := Finset.sum_union (f:=id) disjoint
  rw [coverSet,all,List.sum_toFinset _ tailNodup] at sumAll
  simp only [id_eq,seedSum] at sumAll
  exact ⟨covers,by simpa [sumAll] using verified.2⟩

end OddWeirdFourNoFiveSeeds

namespace OddWeirdFourNoFiveDensity

open OddWeirdFourNoFiveCoordinates OddWeirdFourNoFiveFloors

private theorem possibleFromPrefix {pre tail : Coordinates} {m p : ℕ} {indexBound : ℚ}
    (mPositive : 0 < m) (mFloor : m ≤ number pre) (pPositive : 1 < p)
    (ratio : ((divisorSum pre : ℕ):ℚ)/number pre ≤ indexBound)
    (fits : TailFits p tail) (repeatTail : LastRepeated tail)
    (cap : number (pre++tail) < 10^21)
    (rich : 2*number (pre++tail) < divisorSum (pre++tail)) : possible m p tail.length indexBound := by
  rw [number_append] at cap rich
  rw [divisorSum_append] at rich
  obtain ⟨minimumSize,upperIndex⟩ := feasible (mPositive.trans_le mFloor) pPositive ratio fits repeatTail cap rich
  exact ⟨(Nat.mul_le_mul_right _ mFloor).trans_lt minimumSize,upperIndex⟩

end OddWeirdFourNoFiveDensity

namespace OddWeirdFourNoFiveIntervals

open Finset

private theorem appendFits_mono {L total larger : ℕ} {ds : List ℕ}
    (le : total ≤ larger) (fits : appendFits L total ds) : appendFits L larger ds := by
  induction ds generalizing total larger with
  | nil => trivial
  | cons d ds ih => exact ⟨by have := fits.1; omega, ih (Nat.add_le_add_right le d) fits.2⟩

private theorem appendFits_scale {L s total : ℕ} {ds : List ℕ}
    (margin : 0 < L) (positive : 0 < s) (fits : appendFits L total ds) :
    appendFits L (s*total) (ds.map (s*·)) := by
  induction ds generalizing total with
  | nil => trivial
  | cons d ds ih =>
    have width : d+(2*L-1) ≤ total := by have := fits.1; omega
    have scaled := Nat.mul_le_mul_left s width
    rw [Nat.mul_add] at scaled
    have spare : 2*L-1 ≤ s*(2*L-1) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (2*L-1) (show 1 ≤ s from positive)
    constructor
    · change s*d+2*L ≤ s*total+1
      omega
    · change appendFits L (s*total+s*d) (ds.map (s*·))
      rw [← Nat.mul_add]
      exact ih fits.2

private theorem scaledProper {m s : ℕ} (positive : 0 < s) :
    m.properDivisors.image (s*·) ⊆ (s*m).properDivisors := by
  intro d mem
  obtain ⟨z, proper, rfl⟩ := Finset.mem_image.mp mem
  obtain ⟨dvd, strict⟩ := Nat.mem_properDivisors.mp proper
  exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left s dvd, Nat.mul_lt_mul_of_pos_left strict positive⟩

private theorem properSum_scale_bound {m s : ℕ} (positive : 0 < s) :
    s*(∑ d ∈ m.properDivisors,d) ≤ ∑ d ∈ (s*m).properDivisors,d := by
  have image : ∑ d ∈ m.properDivisors.image (s*·), d = s*(∑ d ∈ m.properDivisors,d) := by
    rw [Finset.mul_sum,Finset.sum_image]
    intro a _ b _ eq
    exact Nat.eq_of_mul_eq_mul_left positive eq
  rw [← image]
  exact sum_le_sum_of_subset (scaledProper positive)

private theorem properDensity_mul {m s : ℕ} (positive : 0 < s)
    (enough : 2*m ≤ 3*(∑ d ∈ m.properDivisors,d)) :
    2*(s*m) ≤ 3*(∑ d ∈ (s*m).properDivisors,d) := by
  calc
    _ = s*(2*m) := by ac_rfl
    _ ≤ s*(3*(∑ d ∈ m.properDivisors,d)) := Nat.mul_le_mul_left s enough
    _ = 3*(s*(∑ d ∈ m.properDivisors,d)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left 3 (properSum_scale_bound positive)

private theorem appendFits_of_initial_bound {L total : ℕ} {ds : List ℕ}
    (bounds : ∀ d ∈ ds, d+2*L ≤ total+1) : appendFits L total ds := by
  induction ds generalizing total with
  | nil => trivial
  | cons d ds ih =>
    refine ⟨bounds d (by simp),ih ?_⟩
    intro x member
    have old := bounds x (by simp [member])
    omega

private theorem central_add_remaining {A D : Finset ℕ} {L : ℕ} (inside : A ⊆ D)
    (cover : central A L) (bounds : ∀ d∈D, d+2*L ≤ (∑ e∈A,e)+1) : central D L := by
  let rest := (D \ A).toList
  have remaining : rest.toFinset = D \ A := Finset.toList_toFinset _
  have fresh (d : ℕ) (member : d∈rest) : d∉A := by
    have lookup : d ∈ D \ A := remaining ▸ List.mem_toFinset.mpr member
    exact (Finset.mem_sdiff.mp lookup).2
  have fits := appendFits_of_initial_bound (ds:=rest) (L:=L) (total:=∑ e∈A,e) fun d member => by
    have lookup : d ∈ D \ A := remaining ▸ List.mem_toFinset.mpr member
    exact bounds d (Finset.mem_sdiff.mp lookup).1
  have result := append_central cover (Finset.nodup_toList _) fresh fits
  rw [remaining,Finset.union_sdiff_of_subset inside] at result
  exact result

private theorem twiceProper_le {d M : ℕ} (member : d∈M.properDivisors) : 2*d ≤ M := by
  obtain ⟨dvd,small⟩ := Nat.mem_properDivisors.mp member
  obtain ⟨k,eq⟩ := dvd
  have large : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all
  rw [eq,Nat.mul_comm 2 d]
  exact Nat.mul_le_mul_left d large

private theorem central_scaled_growth {m M s L : ℕ} {ds : List ℕ}
    (mDvd : m∣M) (mLe : m ≤ M) (sPos : 0 < s) (margin : 0 < L)
    (cover : central (s*m).properDivisors L) (nodup : ds.Nodup)
    (layer : ds.toFinset = M.properDivisors \ m.properDivisors)
    (firstFits : appendFits L (∑ e∈m.properDivisors,e) ds)
    (density : 2*M ≤ 3*(∑ d∈M.properDivisors,d)) (room : 12*L ≤ M) :
    central (s*M).properDivisors L := by
  let A := (s*m).properDivisors
  let next := ds.map (s*·)
  let enlarged := A ∪ next.toFinset
  have mapSet : next.toFinset = ds.toFinset.image (s*·) := by
    ext d
    simp only [next,List.mem_toFinset,List.mem_map,Finset.mem_image]
  have fresh (d : ℕ) (member : d∈next) : d∉A := by
    obtain ⟨x,present,rfl⟩ := List.mem_map.mp member
    have lookup : x ∈ M.properDivisors \ m.properDivisors := layer ▸ List.mem_toFinset.mpr present
    intro old
    obtain ⟨dvd,strict⟩ := Nat.mem_properDivisors.mp old
    exact (Finset.mem_sdiff.mp lookup).2 (Nat.mem_properDivisors.mpr
      ⟨Nat.dvd_of_mul_dvd_mul_left sPos dvd,Nat.lt_of_mul_lt_mul_left strict⟩)
  have newDistinct : next.Nodup := nodup.map fun _ _ h => Nat.eq_of_mul_eq_mul_left sPos h
  have propagated : central enlarged L := append_central cover newDistinct fresh
    (appendFits_mono (properSum_scale_bound sPos) (appendFits_scale margin sPos firstFits))
  have subOld : A ⊆ (s*M).properDivisors := by
    intro d member
    obtain ⟨dvd,strict⟩ := Nat.mem_properDivisors.mp member
    exact Nat.mem_properDivisors.mpr ⟨dvd.trans (mul_dvd_mul_left s mDvd),strict.trans_le (Nat.mul_le_mul_left s mLe)⟩
  have subNext : next.toFinset ⊆ (s*M).properDivisors := by
    rw [mapSet,layer]
    exact (Finset.image_subset_image Finset.sdiff_subset).trans (scaledProper sPos)
  have previousScaled : M.properDivisors.image (s*·) ⊆ enlarged := by
    intro d mem
    obtain ⟨x,prior,rfl⟩ := Finset.mem_image.mp mem
    by_cases old : x∈m.properDivisors
    · exact Finset.mem_union_left _ (scaledProper sPos (Finset.mem_image.mpr ⟨x,old,rfl⟩))
    · apply Finset.mem_union_right A
      rw [mapSet,layer]
      exact Finset.mem_image.mpr ⟨x,Finset.mem_sdiff.mpr ⟨prior,old⟩,rfl⟩
  have scaleSum : ∑ d∈M.properDivisors.image (s*·),d = s*(∑ d∈M.properDivisors,d) := by
    rw [Finset.mul_sum,Finset.sum_image]
    intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left sPos h
  have oldEnough : s*(∑ d∈M.properDivisors,d) ≤ ∑ d∈enlarged,d :=
    scaleSum ▸ sum_le_sum_of_subset previousScaled
  have large : 2*(s*M) ≤ 3*(∑ d∈enlarged,d) := by
    calc
      _ = s*(2*M) := by ac_rfl
      _ ≤ s*(3*(∑ d∈M.properDivisors,d)) := Nat.mul_le_mul_left s density
      _ = 3*(s*(∑ d∈M.properDivisors,d)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left 3 oldEnough
  have moreRoom : 12*L ≤ s*M := room.trans
    (by simpa only [one_mul] using Nat.mul_le_mul_right M (show 1 ≤ s from sPos))
  apply central_add_remaining (Finset.union_subset subOld subNext) propagated
  intro d member
  change d+2*L ≤ (∑ e∈enlarged,e)+1
  have half := twiceProper_le member
  omega

private theorem central_power_of_first_lift {w p L : ℕ} {ds : List ℕ}
    (wPos : 0 < w) (prime : p.Prime) (coprime : w.Coprime p) (margin : 0 < L)
    (initial : central (w*p).properDivisors L) (nodup : ds.Nodup)
    (newDivisors : ds.toFinset = insert (w*p) (w.properDivisors.image (p^2*·)))
    (firstFits : appendFits L (∑ e ∈ (w*p).properDivisors,e) ds) (k : ℕ) :
    central (w*p^(k+1)).properDivisors L := by
  induction k with
  | zero => simpa using initial
  | succ k ih =>
    let s := p^k
    let D := (w*p^(k+1)).properDivisors
    let next := ds.map (s*·)
    have sPos : 0 < s := pow_pos prime.pos _
    have one : s*(w*p)=w*p^(k+1) := by simp [s,pow_succ,Nat.mul_left_comm]
    have two : s*p^2=p^(k+2) := (pow_add p k 2).symm
    have nextSet : next.toFinset = insert (w*p^(k+1)) (w.properDivisors.image (p^(k+2)*·)) := by
      have mapped : next.toFinset = ds.toFinset.image (s*·) := by
        ext d
        simp only [next,List.mem_toFinset,List.mem_map,Finset.mem_image]
      have linear : ((s*·) ∘ (p^2*·)) = (p^(k+2)*·) := by
        funext x
        change s*(p^2*x) = p^(k+2)*x
        rw [← Nat.mul_assoc,two]
      rw [mapped,newDivisors,Finset.image_insert,one,Finset.image_image,linear]
    have fresh : ∀ d ∈ next, d ∉ D := by
      intro d listed old
      have member := List.mem_toFinset.mpr listed
      rw [nextSet,Finset.mem_insert] at member
      rcases member with rfl | other
      · exact (Nat.lt_irrefl _) (Nat.mem_properDivisors.mp old).2
      · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp other
        exact newPowerNotDivides prime coprime (k+1)
          ((dvd_mul_right _ z).trans (Nat.mem_properDivisors.mp old).1)
    have numbered : next.Nodup := nodup.map fun _ _ eq => Nat.eq_of_mul_eq_mul_left sPos eq
    have floor : s*(∑ e ∈ (w*p).properDivisors,e) ≤ ∑ e ∈ D,e := by
      simpa only [D,one] using properSum_scale_bound (m:=w*p) sPos
    have enlarged := append_central ih numbered fresh (appendFits_mono floor (appendFits_scale margin sPos firstFits))
    rw [nextSet,Finset.union_insert,← newProperDivisors wPos prime] at enlarged
    exact enlarged

end OddWeirdFourNoFiveIntervals

namespace OddWeirdFourNoFiveSeeds

open OddWeirdFourNoFiveIntervals OddWeirdFourNoFiveCoordinates ArithmeticFunction Finset

private def liftTail (w q : ℕ) (proper : List ℕ) : List ℕ :=
  sortFuel 13 (w*q :: proper.map (q^2*·))

private theorem liftTail_cert {w q : ℕ} {proper : List ℕ}
    (prime : q.Prime) (coprime : w.Coprime q)
    (properSet : proper.toFinset = w.properDivisors) (nodup : proper.Nodup) :
    (liftTail w q proper).toFinset = insert (w*q) (w.properDivisors.image (q^2*·)) ∧
      (liftTail w q proper).Nodup := by
  have perm := sortFuel_perm 13 (w*q :: proper.map (q^2*·))
  have expPos : 0 < q^2 := pow_pos prime.pos _
  have lowerMap : (proper.map (q^2*·)).toFinset = w.properDivisors.image (q^2*·) := by
    rw [← properSet]
    ext d
    simp only [List.mem_toFinset,List.mem_map,Finset.mem_image]
  constructor
  · rw [← lowerMap,← List.toFinset_cons]
    ext d
    simpa only [List.mem_toFinset,liftTail] using perm.mem_iff (a:=d)
  · apply perm.nodup_iff.mpr
    refine List.nodup_cons.mpr ⟨?_,nodup.map fun _ _ eq => Nat.eq_of_mul_eq_mul_left expPos eq⟩
    intro listed
    obtain ⟨d,_,eq⟩ := List.mem_map.mp listed
    have divides : q^2 ∣ w*q := eq ▸ dvd_mul_right (q^2) d
    exact newPowerNotDivides prime coprime 1 (by simpa only [pow_one] using divides)

private theorem liftWithCoordinates {w q L k : ℕ} {proper : List ℕ}
    (wPos : 0 < w) (prime : q.Prime) (coprime : w.Coprime q) (margin : 0 < L)
    (properSet : proper.toFinset = w.properDivisors) (nodup : proper.Nodup)
    (firstCover : central (w*q).properDivisors L)
    (firstWidth : appendFits L (∑ e ∈ (w*q).properDivisors,e) (liftTail w q proper)) :
    central (w*q^(k+1)).properDivisors L := by
  obtain ⟨exactSet,separate⟩ := liftTail_cert prime coprime properSet nodup
  exact central_power_of_first_lift wPos prime coprime margin firstCover separate exactSet
    firstWidth k

private def pairProper (p r v a c : ℕ) : List ℕ :=
  (coordinateValues p r v a c).filter fun d => decide (d ≠ base p r v a c)

private theorem pairProper_cert {p r v a c : ℕ}
    (pPrime : p.Prime) (rPrime : r.Prime) (pLo : 3 < p) (order : p < r) :
    (pairProper p r v a c).toFinset = (base p r v a c).properDivisors ∧
      (pairProper p r v a c).Nodup := by
  refine ⟨?_, (coordinateValues_nodup pPrime rPrime pLo order).filter _⟩
  rw [← coordinateDivisors_eq pPrime rPrime]
  ext d
  simp [pairProper,coordinateDivisors,and_comm]

private def firstLiftCheck (p r v a c q L : ℕ) : Bool :=
  let w := base p r v a c
  let s := powerSum 3 v * powerSum p a * powerSum r c
  fits L (s*(q+1)-w*q) (liftTail w q (pairProper p r v a c))

private theorem pairSigma {p r v a c : ℕ} (pPrime : p.Prime) (rPrime : r.Prime)
    (pLo : 3 < p) (order : p < r) :
    sigma 1 (base p r v a c) = powerSum 3 v * powerSum p a * powerSum r c := by
  let coords : Coordinates := [(3,v),(p,a),(r,c)]
  have pairwise : PrimeCoordinates coords := by
    refine ⟨?_,?_⟩
    · intro x member
      simp only [coords,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl
      · exact Nat.prime_three
      · exact pPrime
      · exact rPrime
    · simp [coords,pLo,pLo.trans order,order]
  have eq : number coords = base p r v a c := by simp [coords,number,base,Nat.mul_assoc]
  calc
    _ = divisorSum coords := by rw [divisorSum_eq pairwise,eq,sigma_one_apply]
    _ = _ := by simp [coords,divisorSum,Nat.mul_assoc]

private theorem firstLiftFits {p r v a c q L : ℕ}
    (pPrime : p.Prime) (rPrime : r.Prime) (pLo : 3 < p) (order : p < r)
    (prime : q.Prime) (coprime : (base p r v a c).Coprime q) (checked : firstLiftCheck p r v a c q L = true) :
    appendFits L (∑ e ∈ (base p r v a c*q).properDivisors,e) (liftTail (base p r v a c) q (pairProper p r v a c)) := by
  let w := base p r v a c
  let s := powerSum 3 v * powerSum p a * powerSum r c
  have qSum : sigma 1 q = q+1 := by
    simpa only [pow_one] using (show sigma 1 (q^1) = q+1 by
      rw [sigma_one_apply_prime_pow prime]
      simp [Finset.sum_range_succ, Nat.add_comm])
  have product : sigma 1 (w*q) = s*(q+1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime coprime,qSum,pairSigma pPrime rPrime pLo order]
  have total : (∑ e ∈ (w*q).properDivisors,e) = s*(q+1)-w*q := by
    rw [← product,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  change fits L (s*(q+1)-w*q) (liftTail w q (pairProper p r v a c)) = true at checked
  rw [← total] at checked
  exact fits_sound checked

private theorem firstLiftCheck_sound {p r v a c q L k : ℕ}
    (pPrime : p.Prime) (rPrime : r.Prime) (pLo : 3 < p) (order : p < r)
    (prime : q.Prime) (coprime : (base p r v a c).Coprime q) (margin : 0 < L)
    (cover : central (base p r v a c*q).properDivisors L) (checked : firstLiftCheck p r v a c q L = true) :
    central (base p r v a c*q^(k+1)).properDivisors L := by
  have wPos : 0 < base p r v a c := by simp [base,pow_pos pPrime.pos a,pow_pos rPrime.pos c]
  obtain ⟨equal,nodup⟩ := pairProper_cert pPrime rPrime pLo order (v:=v) (a:=a) (c:=c)
  exact liftWithCoordinates wPos prime coprime margin equal nodup cover
    (firstLiftFits pPrime rPrime pLo order prime coprime checked)

private theorem pairCoprime {p r q v a c : ℕ} (pPrime : p.Prime) (rPrime : r.Prime) (qPrime : q.Prime)
    (qLo : 3 < q) (neP : p ≠ q) (neR : r ≠ q) : (base p r v a c).Coprime q := by
  have three := Nat.coprime_pow_primes v 1 Nat.prime_three qPrime qLo.ne
  have first := Nat.coprime_pow_primes a 1 pPrime qPrime neP
  have second := Nat.coprime_pow_primes c 1 rPrime qPrime neR
  simpa only [base,pow_one] using (three.mul_left first).mul_left second

private theorem liftScaledFromInitial {w0 w q L k : ℕ} {proper : List ℕ}
    (w0Pos : 0 < w0) (wPos : 0 < w) (divides : w0∣w) (prime : q.Prime) (coprime : w0.Coprime q)
    (margin : 0 < L) (room : 12*L ≤ w0*q^2)
    (properSet : proper.toFinset = w0.properDivisors) (nodup : proper.Nodup)
    (initial : central (w*q).properDivisors L)
    (density : 2*(w0*q) ≤ 3*(∑ d∈(w0*q).properDivisors,d))
    (firstFits : appendFits L (∑ e∈(w0*q).properDivisors,e) (liftTail w0 q proper)) :
    central (w*q^(k+1)).properDivisors L := by
  obtain ⟨_,newDistinct⟩ := liftTail_cert prime coprime properSet nodup
  let baseDivisors := (w0*q).properDivisors
  let larger := (w0*q^2).properDivisors
  let added := (liftTail w0 q proper).toFinset
  have addedEq : added = insert (w0*q) (w0.properDivisors.image (q^2*·)) :=
    (liftTail_cert prime coprime properSet nodup).1
  have union : baseDivisors ∪ added = larger := by
    rw [addedEq,Finset.union_insert]
    simpa only [baseDivisors,larger,pow_one] using (newProperDivisors w0Pos prime 1).symm
  have fresh (x : ℕ) (member : x∈added) : x∉baseDivisors := by
    rw [addedEq,Finset.mem_insert] at member
    rcases member with rfl | other
    · exact fun old => (Nat.lt_irrefl _) (Nat.mem_properDivisors.mp old).2
    · obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp other
      intro old
      apply newPowerNotDivides prime coprime 1
      simpa only [pow_one] using (dvd_mul_right (q^2) d).trans (Nat.mem_properDivisors.mp old).1
  have layer : added = larger \ baseDivisors := by
    rw [← union]
    ext d
    simp only [Finset.mem_sdiff,Finset.mem_union]
    exact ⟨fun h => ⟨Or.inr h,fresh d h⟩,fun h => h.1.resolve_left h.2⟩
  have mDvd : w0*q ∣ w0*q^2 := by
    simpa only [pow_one] using mul_dvd_mul_left w0 (pow_dvd_pow q (show 1 ≤ 2 by decide))
  have mLe := Nat.le_of_dvd (Nat.mul_pos w0Pos (pow_pos prime.pos _)) mDvd
  have bigEq : q*(w0*q)=w0*q^2 := by rw [pow_two]; ac_rfl
  have largeDensity : 2*(w0*q^2) ≤ 3*(∑ d∈larger,d) := by
    simpa only [larger,bigEq] using properDensity_mul prime.pos density
  obtain ⟨b,wEq⟩ := divides
  have bPos : 0 < b := Nat.pos_of_mul_pos_left (wEq ▸ wPos)
  induction k with
  | zero => simpa using initial
  | succ k ih =>
    have scalePos : 0 < b*q^k := Nat.mul_pos bPos (pow_pos prime.pos _)
    have smallEq : (b*q^k)*(w0*q)=w*q^(k+1) := by rw [wEq,pow_succ]; ac_rfl
    have largeEq : (b*q^k)*(w0*q^2)=w*q^(k+2) := by rw [wEq,pow_add]; ac_rfl
    have earlier : central ((b*q^k)*(w0*q)).properDivisors L := by simpa only [smallEq] using ih
    have result := central_scaled_growth mDvd mLe scalePos margin earlier newDistinct layer firstFits largeDensity room
    simpa only [largeEq] using result

private theorem firstLiftCheck_scale {p r v a c q L w k : ℕ}
    (pPrime : p.Prime) (rPrime : r.Prime) (pLo : 3 < p) (order : p < r)
    (prime : q.Prime) (coprime : (base p r v a c).Coprime q) (margin : 0 < L)
    (wPos : 0 < w) (divides : base p r v a c ∣ w) (room : 12*L ≤ base p r v a c*q^2)
    (cover : central (w*q).properDivisors L)
    (density : 2*(base p r v a c*q) ≤ 3*(∑ d∈(base p r v a c*q).properDivisors,d))
    (checked : firstLiftCheck p r v a c q L = true) : central (w*q^(k+1)).properDivisors L := by
  have w0Pos : 0 < base p r v a c := by simp [base,pow_pos pPrime.pos a,pow_pos rPrime.pos c]
  obtain ⟨equal,nodup⟩ := pairProper_cert pPrime rPrime pLo order (v:=v) (a:=a) (c:=c)
  exact liftScaledFromInitial w0Pos wPos divides prime coprime margin room equal nodup cover density
    (firstLiftFits pPrime rPrime pLo order prime coprime checked)

private theorem preserveOrLift {p r v a c q L e : ℕ}
    (pPrime : p.Prime) (rPrime : r.Prime) (pLo : 3 < p) (order : p < r)
    (prime : q.Prime) (qLo : 3 < q) (neP : p ≠ q) (neR : r ≠ q)
    (margin : 0 < L) (positive : 0 < e)
    (cover : central (base p r v a c*q).properDivisors L)
    (checked : 1 < e → firstLiftCheck p r v a c q L = true) :
    central (base p r v a c*q^e).properDivisors L := by
  by_cases large : 1 < e
  · have step := firstLiftCheck_sound pPrime rPrime pLo order prime
      (pairCoprime pPrime rPrime prime qLo neP neR) margin cover (checked large) (k:=e-1)
    simpa only [show e-1+1=e by omega] using step
  · simpa only [show e=1 by omega,pow_one] using cover

private theorem tripleCenterWithFirstLifts {v p r t a c d L : ℕ}
    (pPrime : p.Prime) (rPrime : r.Prime) (tPrime : t.Prime)
    (pLo : 3 < p) (orderPR : p < r) (orderRT : r < t)
    (aPos : 0 < a) (cPos : 0 < c) (dPos : 0 < d) (margin : 0 < L)
    (cover : central (3^v*p*r*t).properDivisors L)
    (pStep : 1 < a → firstLiftCheck r t v 1 1 p L = true)
    (rStep : 1 < c → firstLiftCheck p t v a 1 r L = true)
    (tStep : 1 < d → firstLiftCheck p r v a c t L = true) :
    central (3^v*p^a*r^c*t^d).properDivisors L := by
  have rLo := pLo.trans orderPR
  have orderPT := orderPR.trans orderRT
  have tLo := rLo.trans orderRT
  have eqP : base r t v 1 1*p = 3^v*p*r*t := by simp only [base,pow_one]; ac_rfl
  have eqR : base p t v a 1*r = base r t v 1 1*p^a := by simp only [base,pow_one]; ac_rfl
  have eqT : base p r v a c*t = base p t v a 1*r^c := by simp only [base,pow_one]; ac_rfl
  have first := preserveOrLift rPrime tPrime rLo orderRT pPrime pLo orderPR.ne.symm orderPT.ne.symm
    margin aPos (by simpa only [eqP] using cover) pStep
  have second := preserveOrLift pPrime tPrime pLo orderPT rPrime rLo orderPR.ne orderRT.ne.symm
    margin cPos (by simpa only [eqR] using first) rStep
  have third := preserveOrLift pPrime rPrime pLo orderPR tPrime tLo orderPT.ne orderRT.ne
    margin dPos (by simpa only [eqT] using second) tStep
  exact third

private theorem tripleCenterWithScaledLifts {v p r t a c d L : ℕ}
    (pPrime : p.Prime) (rPrime : r.Prime) (tPrime : t.Prime)
    (pLo : 3 < p) (orderPR : p < r) (orderRT : r < t)
    (aPos : 0 < a) (cPos : 0 < c) (dPos : 0 < d) (margin : 0 < L)
    (cover : central (3^v*p*r*t).properDivisors L)
    (density : 2*(3^v*p*r*t) ≤ 3*(∑ e∈(3^v*p*r*t).properDivisors,e))
    (room : 12*L ≤ 3^v*p*r*t)
    (pStep : firstLiftCheck r t v 1 1 p L = true)
    (rStep : firstLiftCheck p t v 1 1 r L = true)
    (tStep : firstLiftCheck p r v 1 1 t L = true) :
    central (3^v*p^a*r^c*t^d).properDivisors L := by
  let m := 3^v*p*r*t
  have roomAt {w0 q : ℕ} (same : w0*q=m) (positive : 0 < q) : 12*L ≤ w0*q^2 := by
    rw [pow_two,← Nat.mul_assoc,same]
    exact room.trans (Nat.le_mul_of_pos_right _ positive)
  have rLo := pLo.trans orderPR
  have orderPT := orderPR.trans orderRT
  have tLo := rLo.trans orderRT
  have eqP : base r t v 1 1*p = m := by simp only [base,pow_one,m]; ac_rfl
  have eqR : base p t v 1 1*r = m := by simp only [base,pow_one,m]; ac_rfl
  have eqT : base p r v 1 1*t = m := by simp only [base,pow_one,m]
  have copP := pairCoprime rPrime tPrime pPrime pLo orderPR.ne.symm orderPT.ne.symm (v:=v) (a:=1) (c:=1)
  have copR := pairCoprime pPrime tPrime rPrime rLo orderPR.ne orderRT.ne.symm (v:=v) (a:=1) (c:=1)
  have copT := pairCoprime pPrime rPrime tPrime tLo orderPT.ne orderRT.ne (v:=v) (a:=1) (c:=1)
  have first := firstLiftCheck_scale rPrime tPrime rLo orderRT pPrime copP margin
    (w:=base r t v 1 1) (by simp [base,rPrime.pos,tPrime.pos]) (dvd_refl _)
    (roomAt eqP pPrime.pos) (by simpa only [eqP] using cover) (by simpa only [eqP] using density)
    pStep (k:=a-1)
  rw [show a-1+1=a by omega] at first
  have eqRactual : base p t v a 1*r = base r t v 1 1*p^a := by simp only [base,pow_one]; ac_rfl
  have divR : base p t v 1 1 ∣ base p t v a 1 :=
    mul_dvd_mul_right (mul_dvd_mul_left _ (pow_dvd_pow p aPos)) _
  have second := firstLiftCheck_scale pPrime tPrime pLo orderPT rPrime copR margin
    (w:=base p t v a 1) (by simp [base,pow_pos pPrime.pos a,tPrime.pos]) divR
    (roomAt eqR rPrime.pos) (by simpa only [eqRactual] using first) (by simpa only [eqR] using density)
    rStep (k:=c-1)
  rw [show c-1+1=c by omega] at second
  have eqTactual : base p r v a c*t = base p t v a 1*r^c := by simp only [base,pow_one]; ac_rfl
  have divT : base p r v 1 1 ∣ base p r v a c :=
    mul_dvd_mul (mul_dvd_mul_left _ (pow_dvd_pow p aPos)) (pow_dvd_pow r cPos)
  have third := firstLiftCheck_scale pPrime rPrime pLo orderPR tPrime copT margin
    (w:=base p r v a c) (by simp [base,pow_pos pPrime.pos a,pow_pos rPrime.pos c]) divT
    (roomAt eqT tPrime.pos) (by simpa only [eqTactual] using second) (by simpa only [eqT] using density)
    tStep (k:=d-1)
  simpa only [show d-1+1=d by omega,base] using third

end OddWeirdFourNoFiveSeeds

namespace OddWeirdFourNoFiveDensity

open OddWeirdFourNoFiveCoordinates OddWeirdFourNoFiveFloors OddWeirdFourNoFiveExtension

private instance (k m L : ℕ) : Decidable (Scale k m L) :=
  inferInstanceAs (Decidable ((9*L)^k*10^21 ≤ m*(5*m)^k))

private theorem primeBeyondDeficit {m s p : ℕ} (deficient : s < 2*m)
    (firstDeficient : s*(p+1) < 2*(m*p)) : s/(2*m-s)+1 ≤ p := by
  have rise : s < (2*m-s)*p := by
    rw [Nat.sub_mul]
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc] at firstDeficient
    omega
  rw [Nat.mul_comm] at rise
  exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (by omega : 0 < 2*m-s)).mpr rise)

private theorem certifiedNextWidth {pre tail : Coordinates} {m s u L : ℕ}
    (exactM : number pre = m) (exactS : divisorSum pre = s)
    (mPos : 0 < m) (margin : 0 < L) (properEnough : 2*L ≤ s-m)
    (fits : TailFits u tail) (repeatTail : LastRepeated tail)
    (cap : number (pre++tail) < 10^21)
    (rich : 2*number (pre++tail) < divisorSum (pre++tail))
    (cutoffPos : 1 < (s-m-2*L)/L+1)
    (impossible : ¬ possible m ((s-m-2*L)/L+1) tail.length ((s:ℚ)/m)) :
    u*L+2*L ≤ s-m := by
  have uBound : u < (s-m-2*L)/L+1 := by
    by_contra! h
    have ratio : ((divisorSum pre:ℕ):ℚ)/number pre ≤ (s:ℚ)/m := by simp [exactM,exactS]
    have larger := weaken h fits
    exact impossible (possibleFromPrefix mPos (le_of_eq exactM.symm) cutoffPos ratio larger repeatTail cap rich)
  have product := (Nat.le_div_iff_mul_le margin).mp (Nat.le_of_lt_succ uBound)
  omega

private def impossibleLengths (m start : ℕ) (upper : ℚ) : Bool :=
  (List.range 8).all fun i => decide (¬ possible m start (i+2) upper)

private theorem impossibleLengths_sound {m start count : ℕ} {upper : ℚ}
    (check : impossibleLengths m start upper = true) (low : 2 ≤ count) (high : count ≤ 9) :
    ¬ possible m start count upper := by
  unfold impossibleLengths at check
  have hit := List.all_eq_true.mp check (count-2) (List.mem_range.mpr (by omega))
  simpa only [show count-2+2=count by omega,decide_eq_true_eq] using hit

private theorem cube_le_minimum_two (start : ℕ) : start^3 ≤ minimum start 2 := by
  have primary := advance_ge start 32
  have secondary : start ≤ advance 32 (advance 32 start+1) := primary.trans ((Nat.le_succ _).trans (advance_ge _ _))
  simpa only [minimum,show start^3=start*start^2 by ring] using
    Nat.mul_le_mul primary (Nat.pow_le_pow_left secondary 2)

private theorem impossibleLengths_of_cube {m start : ℕ} {upper : ℚ}
    (positive : 0 < start) (large : 10^21 ≤ m*start^3) : impossibleLengths m start upper = true := by
  unfold impossibleLengths
  apply List.all_eq_true.mpr
  intro span _
  apply decide_eq_true
  intro possibleCase
  have minimumBound : start^3 ≤ minimum start (span+2) :=
    (cube_le_minimum_two start).trans (minimum_mono_length (by omega : 1 ≤ start) (by omega : 2 ≤ span+2))
  exact possibleCase.1.not_ge (large.trans (Nat.mul_le_mul_left m minimumBound))

private def exactFuture (m s t L : ℕ) : Bool :=
  let start := max (t+2) (s/(2*m-s)+1)
  let first := advance 32 start
  let cutoff := (s-m-2*L)/L+1
  (decide (10^21 ≤ m*start^3) || impossibleLengths m first ((s:ℚ)/m)) ||
    (decide (1 < cutoff ∧ 2*L ≤ s-m ∧ Scale 3 (m*first) L ∧ 3*((2*L+3)*(10*L+16)) ≤ 2*m*first) &&
       impossibleLengths m cutoff ((s:ℚ)/m))

private theorem exactFuture_sound {pre tail : Coordinates} {m s t u L : ℕ}
    (exactM : number pre = m) (exactS : divisorSum pre = s)
    (mPos : 0 < m) (tPos : 0 < t) (margin : 0 < L) (deficient : s < 2*m)
    (nextDeficient : s*(u+1) < 2*(m*u)) (after : t+2 ≤ u) (prime : u.Prime)
    (countLo : 2 ≤ tail.length) (countHi : tail.length ≤ 9)
    (fits : TailFits u tail) (repeatTail : LastRepeated tail)
    (cap : number (pre++tail) < 10^21)
    (rich : 2*number (pre++tail) < divisorSum (pre++tail))
    (checked : exactFuture m s t L = true) :
    u*L+2*L ≤ s-m ∧ Scale 3 (m*u) L ∧ 3*((2*L+3)*(10*L+16)) ≤ 2*m*u := by
  let start := max (t+2) (s/(2*m-s)+1)
  let first := advance 32 start
  have startLe : start ≤ u := max_le after (primeBeyondDeficit deficient nextDeficient)
  have startLarge : 1 < start := (by omega : 1 < t+2).trans_le (le_max_left _ _)
  simp only [exactFuture,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at checked
  rcases checked with (tooLarge | none) | ⟨⟨cutoffPos,properEnough,scaled,proper⟩,limits⟩
  · have minimumBound := (minimum_mono_length (p:=start) (by omega : 0 < start) countLo).trans
      (minimum_le (weaken startLe fits) repeatTail)
    have exactProduct : number (pre++tail) = m*number tail := by rw [number_append,exactM]
    have huge := tooLarge.trans (Nat.mul_le_mul_left m ((cube_le_minimum_two start).trans minimumBound))
    exact (cap.not_ge (by simpa only [exactProduct] using huge)).elim
  · have firstPos : 1 < first := startLarge.trans_le (advance_ge start 32)
    have ratio : ((divisorSum pre : ℕ):ℚ)/number pre ≤ (s:ℚ)/m := by simp [exactM,exactS]
    have hit := possibleFromPrefix mPos (le_of_eq exactM.symm) firstPos ratio
      (weaken (advance_le startLe prime 32) fits) repeatTail cap rich
    exact (impossibleLengths_sound none countLo countHi hit).elim
  · have width := certifiedNextWidth exactM exactS mPos margin properEnough fits repeatTail cap rich cutoffPos
      (impossibleLengths_sound limits countLo countHi)
    have size := Nat.mul_le_mul_left m (advance_le startLe prime 32)
    exact ⟨width,scale_mono size scaled,proper.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 size)⟩

private theorem finishWithExactWidth {m u d q e L : ℕ} {xs : Coordinates}
    (mPos : 0 < m) (margin : 1 ≤ L) (repeatPrime : 2 ≤ e) (dPos : 0 < d)
    (valid : Valid m q ((u,d)::xs)) (initial : Robust m L) (width : u*L+2*L ≤ sumProper m)
    (scale : Scale 3 (m*u) L) (properGoal : 3*((2*L+3)*(10*L+16)) ≤ 2*m*u)
    (bound : m*u^d*number xs*q^e < 10^21) :
    (2*L+3)*(10*L+16) ≤ sumProper (m*u^d*number xs) ∧
      OddWeirdFourNoFiveIntervals.central (m*u^d*number xs).properDivisors L := by
  have prime := valid.1.1 (u,d) (by simp)
  obtain ⟨lo,_,_,coprime⟩ := valid.2 (u,d) (by simp)
  have head := robustExtendAtWidth mPos prime lo coprime (by omega) initial width (e:=d)
  have headPos := Nat.mul_pos mPos (pow_pos prime.pos d)
  have first := Nat.mul_le_mul_left m (Nat.le_self_pow dPos.ne' u)
  have later := validAfter valid
  have resolved := robustLater headPos (by omega : 0 < L) repeatPrime later head (scale_mono first scale) bound
  have grows := first.trans (Nat.le_mul_of_pos_right _ (number_pos later.1.1))
  have enough : 3*((2*L+3)*(10*L+16)) ≤ 3*sumProper (m*u^d*number xs) := by
    calc
      _ ≤ 2*(m*u) := by simpa only [Nat.mul_assoc] using properGoal
      _ ≤ 2*(m*u^d*number xs) := Nat.mul_le_mul_left 2 grows
      _ ≤ _ := resolved.2
  exact ⟨Nat.le_of_mul_le_mul_left enough (by decide),resolved.1⟩

end OddWeirdFourNoFiveDensity

namespace OddWeirdFourNoFiveDensity

open OddWeirdFourNoFiveCoordinates OddWeirdFourNoFiveFloors

private theorem indexThreeBound (v : ℕ) : index 3 v ≤ (3/2:ℚ) := by
  have limit := index_le_limitingIndex (p:=3) (e:=v) (by decide : 1 < 3)
  norm_num [limitingIndex] at limit
  exact limit

private theorem lowFirstPrime {v p a : ℕ} {xs : Coordinates}
    (valuation : 3 ≤ v) (count : 5 ≤ ((p,a)::xs).length) (limit : ((p,a)::xs).length ≤ 12)
    (fit : TailFits 7 ((p,a)::xs)) (repeatTail : LastRepeated ((p,a)::xs))
    (cap : number ((3,v)::(p,a)::xs) < 10^21)
    (rich : 2*number ((3,v)::(p,a)::xs) < divisorSum ((3,v)::(p,a)::xs)) : p < 20 := by
  by_contra! h
  have floor : 27 ≤ number [(3,v)] := by
    simpa [number] using Nat.pow_le_pow_right (by decide : 0 < 3) valuation
  have ratio : ((divisorSum [(3,v)] : ℕ):ℚ)/number [(3,v)] ≤ 3/2 := by
    rw [← coordinate_index_eq]
    simpa using indexThreeBound v
  have large := possibleFromPrefix (by decide) floor (by decide) ratio
    (show TailFits 20 ((p,a)::xs) from ⟨h,fit.2⟩) repeatTail cap rich
  have impossible (k : ℕ) (lo : 5 ≤ k) (hi : k ≤ 12) : ¬ possible 27 20 k (3/2) := by
    interval_cases k <;> decide +kernel
  exact impossible _ count limit large

private theorem lowSecondPrime {v p a r c : ℕ} {xs : Coordinates}
    (valuation : 3 ≤ v) (pPrime : p.Prime) (pLo : 7 ≤ p) (aPos : 0 < a)
    (count : 4 ≤ ((r,c)::xs).length) (limit : ((r,c)::xs).length ≤ 11)
    (fit : TailFits (p+2) ((r,c)::xs)) (repeatTail : LastRepeated ((r,c)::xs))
    (cap : number ((3,v)::(p,a)::(r,c)::xs) < 10^21)
    (rich : 2*number ((3,v)::(p,a)::(r,c)::xs) < divisorSum ((3,v)::(p,a)::(r,c)::xs)) : r < 48 := by
  by_contra! h
  let pre : Coordinates := [(3,v),(p,a)]
  have threeLo : 27 ≤ 3^v := Nat.pow_le_pow_right (by decide : 0 < 3) valuation
  have floor : 27*7 ≤ number pre := by
    simpa [pre,number] using Nat.mul_le_mul threeLo (pLo.trans (Nat.le_self_pow aPos.ne' p))
  have pLim := (index_le_limitingIndex (p:=p) (e:=a) pPrime.one_lt).trans
    (limitingIndex_antitone (by decide : 1 < 7) pLo)
  have pBound : index p a ≤ (7/6:ℚ) := by
    norm_num [limitingIndex] at pLim
    exact pLim
  have ratio : ((divisorSum pre:ℕ):ℚ)/number pre ≤ (3/2)*(7/6) := by
    rw [← coordinate_index_eq]
    simp only [pre,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    exact mul_le_mul (indexThreeBound v) pBound (index_nonneg _ _) (by norm_num)
  have large := possibleFromPrefix (by decide) floor (by decide) ratio
    (show TailFits 48 ((r,c)::xs) from ⟨h,fit.2⟩) repeatTail cap rich
  have impossible (k : ℕ) (lo : 4 ≤ k) (hi : k ≤ 11) : ¬ possible (27*7) 48 k ((3/2)*(7/6)) := by
    interval_cases k <;> decide +kernel
  exact impossible _ count limit large

private theorem lowThirdPrimeScope {v p a r c t d : ℕ} {xs : Coordinates}
    (valuation : 3 ≤ v) (pPrime : p.Prime) (rPrime : r.Prime) (pLo : 7 ≤ p) (rLo : 11 ≤ r)
    (aPos : 0 < a) (cPos : 0 < c) (count : 3 ≤ ((t,d)::xs).length) (limit : ((t,d)::xs).length ≤ 10)
    (fit : TailFits (r+2) ((t,d)::xs)) (repeatTail : LastRepeated ((t,d)::xs))
    (cap : number ((3,v)::(p,a)::(r,c)::(t,d)::xs) < 10^21)
    (rich : 2*number ((3,v)::(p,a)::(r,c)::(t,d)::xs) < divisorSum ((3,v)::(p,a)::(r,c)::(t,d)::xs)) :
    t < 140 ∧ possible (3^v*p*r) t ((t,d)::xs).length (index 3 v*limitingIndex p*limitingIndex r) := by
  let pre : Coordinates := [(3,v),(p,a),(r,c)]
  have floor : 3^v*p*r ≤ number pre := by
    simpa [pre,number,Nat.mul_assoc] using Nat.mul_le_mul_left (3^v)
      (Nat.mul_le_mul (Nat.le_self_pow aPos.ne' p) (Nat.le_self_pow cPos.ne' r))
  have threeLo : 27 ≤ 3^v := Nat.pow_le_pow_right (by decide : 0 < 3) valuation
  have uniformFloor : 27*7*11 ≤ number pre := (Nat.mul_le_mul (Nat.mul_le_mul threeLo pLo) rLo).trans floor
  have pLim := index_le_limitingIndex (p:=p) (e:=a) pPrime.one_lt
  have rLim := index_le_limitingIndex (p:=r) (e:=c) rPrime.one_lt
  have ratio : ((divisorSum pre:ℕ):ℚ)/number pre ≤ index 3 v*limitingIndex p*limitingIndex r := by
    rw [← coordinate_index_eq]
    simp only [pre,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left pLim (index_nonneg _ _)) rLim (index_nonneg _ _)
      (mul_nonneg (index_nonneg _ _) (limitingIndex_nonneg pPrime.one_lt))
  have pBound : limitingIndex p ≤ (7/6:ℚ) := by
    have limit := limitingIndex_antitone (by decide : 1 < 7) pLo
    norm_num [limitingIndex] at limit
    exact limit
  have rBound : limitingIndex r ≤ (11/10:ℚ) := by
    have limit := limitingIndex_antitone (by decide : 1 < 11) rLo
    norm_num [limitingIndex] at limit
    exact limit
  have firstBound := mul_le_mul (indexThreeBound v) pBound (limitingIndex_nonneg pPrime.one_lt) (by norm_num)
  have uniformRatio := ratio.trans (mul_le_mul firstBound rBound (limitingIndex_nonneg rPrime.one_lt)
    (by norm_num : 0 ≤ (3/2:ℚ)*(7/6)))
  have tLo := fit.1
  have tHi : t < 140 := by
    by_contra! h
    have large := possibleFromPrefix (by decide) uniformFloor (by decide) uniformRatio
      (show TailFits 140 ((t,d)::xs) from ⟨h,fit.2⟩) repeatTail cap rich
    have impossible (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) : ¬ possible (27*7*11) 140 k ((3/2)*(7/6)*(11/10)) := by
      interval_cases k <;> decide +kernel
    exact impossible _ count limit large
  exact ⟨tHi,possibleFromPrefix (by positivity) floor (by omega) ratio
    (show TailFits t ((t,d)::xs) from ⟨le_rfl,fit.2⟩) repeatTail cap rich⟩

end OddWeirdFourNoFiveDensity

namespace OddWeirdFourNoFiveSeeds

open OddWeirdFourNoFiveCoordinates OddWeirdFourNoFiveIntervals OddWeirdFourNoFiveExtension OddWeirdFourNoFiveFloors OddWeirdFourNoFiveDensity Finset

private def initialTripleDivisors (v p r t : ℕ) : List ℕ :=
  let w := base p r v 1 1
  let proper := pairProper p r v 1 1
  w :: (proper ++ proper.map (t*·))

private theorem initialTripleDivisors_cert {v p r t : ℕ}
    (pPrime : p.Prime) (rPrime : r.Prime) (tPrime : t.Prime)
    (pLo : 3 < p) (orderPR : p < r) (orderRT : r < t) :
    (initialTripleDivisors v p r t).toFinset = (base p r v 1 1*t).properDivisors ∧
      (initialTripleDivisors v p r t).Nodup := by
  let w := base p r v 1 1
  let proper := pairProper p r v 1 1
  obtain ⟨eqProper,nodupProper⟩ := pairProper_cert pPrime rPrime pLo orderPR (v:=v) (a:=1) (c:=1)
  have wPos : 0 < w := by simp [w,base,pPrime.pos,rPrime.pos]
  have coprime := pairCoprime pPrime rPrime tPrime (pLo.trans (orderPR.trans orderRT))
    (orderPR.trans orderRT).ne orderRT.ne (v:=v) (a:=1) (c:=1)
  have notDvd : ¬ t ∣ w := by
    simpa only [Nat.zero_add,pow_zero,pow_one,Nat.mul_one] using newPowerNotDivides tPrime coprime 0
  have mapSet : (proper.map (t*·)).toFinset = w.properDivisors.image (t*·) := by
    have properSet : proper.toFinset = w.properDivisors := eqProper
    rw [← properSet]
    ext d
    simp only [List.mem_toFinset,List.mem_map,Finset.mem_image]
  constructor
  · rw [show initialTripleDivisors v p r t = w :: (proper ++ proper.map (t*·)) from rfl]
    rw [List.toFinset_cons,List.toFinset_append,mapSet,eqProper]
    simpa only [Nat.zero_add,pow_zero,pow_one,Nat.mul_one] using (newProperDivisors wPos tPrime 0).symm
  · change (w :: (proper ++ proper.map (t*·))).Nodup
    have disjoint : List.Disjoint proper (proper.map (t*·)) := by
      intro d left right
      have properDvd := (Nat.mem_properDivisors.mp ((eqProper ▸ List.mem_toFinset.mpr left) : d∈w.properDivisors)).1
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp right
      exact notDvd ((dvd_mul_right _ z).trans properDvd)
    apply List.nodup_cons.mpr
    refine ⟨?_,nodupProper.append (nodupProper.map fun _ _ h => Nat.eq_of_mul_eq_mul_left tPrime.pos h) disjoint⟩
    intro listed
    rcases List.mem_append.mp listed with old | new
    · exact (Nat.lt_irrefl _) (Nat.mem_properDivisors.mp (eqProper ▸ List.mem_toFinset.mpr old)).2
    · obtain ⟨z,_,eq⟩ := List.mem_map.mp new
      exact notDvd (eq ▸ dvd_mul_right _ z)

private def fillInitial (all seed : List ℕ) : List ℕ :=
  sortFuel 13 (all.filter fun d => decide (d ∉ seed))

private def initialCheck (m L : ℕ) (all seed : List ℕ) : Bool :=
  let tail := fillInitial all seed
  fits L seed.sum tail && decide (2*m ≤ 3*(seed.sum+tail.sum))

private theorem initialCheck_sound {m L : ℕ} {all seed : List ℕ}
    (allSet : all.toFinset = m.properDivisors) (allDistinct : all.Nodup)
    (seedInside : ∀ d ∈ seed, d∈all) (seedDistinct : seed.Nodup)
    (seedBits : centralBits seed L = true) (verified : initialCheck m L all seed = true) : Robust m L := by
  simp only [initialCheck,Bool.and_eq_true,decide_eq_true_eq] at verified
  let tail := fillInitial all seed
  have tailMembers (d : ℕ) : d∈tail ↔ d∈all ∧ d∉seed := by
    change d∈sortFuel 13 (all.filter fun x => decide (x∉seed)) ↔ d∈all ∧ d∉seed
    rw [(sortFuel_perm _ _).mem_iff]
    simp
  have distinct : tail.Nodup := (sortFuel_perm _ _).nodup_iff.mpr (allDistinct.filter _)
  have fresh (d : ℕ) (mem : d∈tail) : d∉seed.toFinset := by
    simpa only [List.mem_toFinset] using ((tailMembers d).mp mem).2
  have coverSet : seed.toFinset ∪ tail.toFinset = m.properDivisors := by
    rw [← allSet]
    ext d
    simp only [Finset.mem_union,List.mem_toFinset,tailMembers]
    by_cases inSeed : d∈seed
    · simp [inSeed,seedInside d inSeed]
    · simp [inSeed]
  have seedSum : (∑ d∈seed.toFinset,d) = seed.sum := by simpa using List.sum_toFinset id seedDistinct
  have covers := append_central (central_of_bits seedDistinct seedBits) distinct fresh
    (fits_sound (by simpa only [seedSum] using verified.1))
  rw [coverSet] at covers
  have disjoint : Disjoint seed.toFinset tail.toFinset :=
    Finset.disjoint_left.mpr fun d old new => fresh d (List.mem_toFinset.mp new) old
  have total := Finset.sum_union (f:=id) disjoint
  rw [coverSet,List.sum_toFinset _ distinct] at total
  have mapIdentity : List.map (fun d : ℕ => d) tail = tail := List.map_id tail
  simp only [id_eq,seedSum,mapIdentity] at total
  refine ⟨covers,?_⟩
  change 2*m ≤ 3*(∑ d∈m.properDivisors,d)
  rw [total]
  exact verified.2

private structure LowTripleSeed where
  valuation : ℕ
  first : ℕ
  second : ℕ
  third : ℕ
  margin : ℕ
  seed : List ℕ

private def LowTripleSeed.initialSize (row : LowTripleSeed) : ℕ :=
  base row.first row.second row.valuation 1 1 * row.third

private def LowTripleSeed.initialSigma (row : LowTripleSeed) : ℕ :=
  powerSum 3 row.valuation * (row.first+1) * (row.second+1) * (row.third+1)

private def LowTripleSeed.minNext (row : LowTripleSeed) : ℕ := advance 32 (row.third+2)

private def LowTripleSeed.maxIndex (row : LowTripleSeed) : ℚ :=
  index 3 row.valuation * limitingIndex row.first * limitingIndex row.second * limitingIndex row.third

private def LowTripleSeed.targetSum (row : LowTripleSeed) : ℕ := (2*row.margin+3)*(10*row.margin+16)

private def LowTripleSeed.uniformFuture (row : LowTripleSeed) : Bool :=
  let m := row.initialSize
  let cutoff := 5*m/(9*row.margin)+1
  decide (1 < cutoff ∧ Scale 3 (m*row.minNext) row.margin ∧ 3*row.targetSum ≤ 2*m*row.minNext) &&
    impossibleLengths m (max (row.third+2) cutoff) row.maxIndex

private def LowTripleSeed.raisedFuture (row : LowTripleSeed) : Bool :=
  decide (Scale 3 (row.initialSize*7) row.margin ∧ 3*row.targetSum ≤ 2*(row.initialSize*7)*row.minNext)

private def LowTripleSeed.baseFuture (row : LowTripleSeed) : Bool :=
  decide (2*row.initialSize ≤ row.initialSigma) ||
    exactFuture row.initialSize row.initialSigma row.third row.margin

private def LowTripleSeed.futureOk (row : LowTripleSeed) : Bool :=
  row.uniformFuture || (row.raisedFuture && row.baseFuture)

private def LowTripleSeed.size (row : LowTripleSeed) (a c d : ℕ) : ℕ :=
  base row.first row.second row.valuation a c * row.third^d

private theorem LowTripleSeed.sizeMono {row : LowTripleSeed} {a c d A C D : ℕ}
    (first : 0 < row.first) (second : 0 < row.second) (third : 0 < row.third)
    (aLe : a ≤ A) (cLe : c ≤ C) (dLe : d ≤ D) : row.size a c d ≤ row.size A C D := by
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right first aLe))
    (Nat.pow_le_pow_right second cLe)) (Nat.pow_le_pow_right third dLe)

private def LowTripleSeed.sizeFloor (row : LowTripleSeed) (a c d : ℕ) : ℕ :=
  row.size a c d * minimum (row.third+2) 2

private def LowTripleSeed.checkFirst (row : LowTripleSeed) : Bool :=
  decide (10^21 ≤ row.sizeFloor 2 1 1) || firstLiftCheck row.second row.third row.valuation 1 1 row.first row.margin

private def LowTripleSeed.checkSecond (row : LowTripleSeed) (a : ℕ) : Bool :=
  decide (10^21 ≤ row.sizeFloor a 2 1) || firstLiftCheck row.first row.third row.valuation a 1 row.second row.margin

private def LowTripleSeed.checkThird (row : LowTripleSeed) (a c : ℕ) : Bool :=
  decide (10^21 ≤ row.sizeFloor a c 2) || firstLiftCheck row.first row.second row.valuation a c row.third row.margin

private def LowTripleSeed.baseLiftsOk (row : LowTripleSeed) : Bool :=
  firstLiftCheck row.second row.third row.valuation 1 1 row.first row.margin &&
    firstLiftCheck row.first row.third row.valuation 1 1 row.second row.margin &&
      firstLiftCheck row.first row.second row.valuation 1 1 row.third row.margin

private theorem LowTripleSeed.checkedLifts {row : LowTripleSeed} {a c d : ℕ}
    (first : 0 < row.first) (second : 0 < row.second) (third : 0 < row.third)
    (aPos : 0 < a) (cPos : 0 < c) (dPos : 0 < d)
    (size : row.sizeFloor a c d < 10^21)
    (pProof : row.checkFirst = true) (rProof : row.checkSecond a = true) (tProof : row.checkThird a c = true) :
    (1 < a → firstLiftCheck row.second row.third row.valuation 1 1 row.first row.margin = true) ∧
    (1 < c → firstLiftCheck row.first row.third row.valuation a 1 row.second row.margin = true) ∧
    (1 < d → firstLiftCheck row.first row.second row.valuation a c row.third row.margin = true) := by
  have enough (A C D : ℕ) (aa : A ≤ a) (cc : C ≤ c) (dd : D ≤ d) : row.sizeFloor A C D < 10^21 :=
    (Nat.mul_le_mul_right _ (LowTripleSeed.sizeMono first second third aa cc dd)).trans_lt size
  simp only [LowTripleSeed.checkFirst,LowTripleSeed.checkSecond,LowTripleSeed.checkThird,
    Bool.or_eq_true,decide_eq_true_eq] at pProof rProof tProof
  exact ⟨fun h => pProof.resolve_left (enough 2 1 1 (by omega) cPos dPos).not_ge,
    fun h => rProof.resolve_left (enough a 2 1 (le_refl _) (by omega) dPos).not_ge,
    fun h => tProof.resolve_left (enough a c 2 (le_refl _) (le_refl _) (by omega)).not_ge⟩

private def LowTripleSeed.anchor (row : LowTripleSeed) : Bool :=
  let all := initialTripleDivisors row.valuation row.first row.second row.third
  decide (row.seed.Nodup ∧ 1 ≤ row.margin ∧ row.margin ≤ 147) &&
    (row.seed.all fun d => all.contains d) && centralBits row.seed row.margin &&
      initialCheck row.initialSize row.margin all row.seed

private theorem LowTripleSeed.anchor_sound {row : LowTripleSeed}
    (pPrime : row.first.Prime) (rPrime : row.second.Prime) (tPrime : row.third.Prime)
    (pLo : 3 < row.first) (orderPR : row.first < row.second) (orderRT : row.second < row.third)
    (check : row.anchor = true) :
    1 ≤ row.margin ∧ row.margin ≤ 147 ∧ Robust row.initialSize row.margin := by
  simp only [LowTripleSeed.anchor,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨⟨⟨nodup,positive,small⟩,inside⟩,bits⟩,cert⟩ := check
  obtain ⟨allSet,allDistinct⟩ := initialTripleDivisors_cert pPrime rPrime tPrime pLo orderPR orderRT
  have seedInside d (mem : d∈row.seed) : d∈initialTripleDivisors row.valuation row.first row.second row.third := by
    simpa using List.all_eq_true.mp inside d mem
  exact ⟨positive,small,initialCheck_sound allSet allDistinct seedInside nodup bits cert⟩

private theorem LowTripleSeed.raiseSize {row : LowTripleSeed} {a c d : ℕ}
    (pLo : 7 ≤ row.first) (rLo : 7 ≤ row.second) (tLo : 7 ≤ row.third)
    (aPos : 0 < a) (cPos : 0 < c) (dPos : 0 < d)
    (raised : 1 < a ∨ 1 < c ∨ 1 < d) :
    row.initialSize * 7 ≤ base row.first row.second row.valuation a c * row.third^d := by
  let x := row.first^(a-1)
  let y := row.second^(c-1)
  let z := row.third^(d-1)
  have xPos : 0 < x := pow_pos (by omega) _
  have yPos : 0 < y := pow_pos (by omega) _
  have zPos : 0 < z := pow_pos (by omega) _
  have muls : 7 ≤ x*(y*z) := by
    rcases raised with big | big | big
    · have large : 7 ≤ x := pLo.trans (Nat.le_self_pow (by omega : a-1 ≠ 0) _)
      exact large.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos yPos zPos))
    · have large : 7 ≤ y := rLo.trans (Nat.le_self_pow (by omega : c-1 ≠ 0) _)
      have tail : y ≤ y*z := Nat.le_mul_of_pos_right _ zPos
      exact large.trans (tail.trans (Nat.le_mul_of_pos_left _ xPos))
    · have large : 7 ≤ z := tLo.trans (Nat.le_self_pow (by omega : d-1 ≠ 0) _)
      have tail : z ≤ y*z := Nat.le_mul_of_pos_left _ yPos
      exact large.trans (tail.trans (Nat.le_mul_of_pos_left _ xPos))
  have split (p k : ℕ) (positive : 0 < k) : p^k = p*(p^(k-1)) := by
    calc
      p^k = p^((k-1)+1) := congrArg (p^·) (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm
      _ = p*(p^(k-1)) := by rw [pow_add,pow_one,Nat.mul_comm]
  calc
    _ ≤ row.initialSize*(x*(y*z)) := Nat.mul_le_mul_left _ muls
    _ = _ := by
      simp only [LowTripleSeed.initialSize,base,pow_one,split row.first a aPos,
        split row.second c cPos,split row.third d dPos,x,y,z]
      ac_rfl

private theorem LowTripleSeed.properDensity {row : LowTripleSeed} {a c d : ℕ}
    (pPrime : row.first.Prime) (rPrime : row.second.Prime) (tPrime : row.third.Prime)
    (aPos : 0 < a) (cPos : 0 < c) (dPos : 0 < d)
    (initial : 2*row.initialSize ≤ 3*sumProper row.initialSize) :
    2*row.size a c d ≤ 3*sumProper (row.size a c d) := by
  let m := base row.first row.second row.valuation a c*row.third^d
  have positive : 0 < m := by simp [m,base,pow_pos pPrime.pos a,pow_pos rPrime.pos c,pow_pos tPrime.pos d]
  have divides : row.initialSize ∣ m := by
    simpa only [m,LowTripleSeed.initialSize,base,pow_one] using
      mul_dvd_mul (mul_dvd_mul (mul_dvd_mul_left (3^row.valuation) (pow_dvd_pow row.first aPos))
        (pow_dvd_pow row.second cPos)) (pow_dvd_pow row.third dPos)
  obtain ⟨k,eq⟩ := divides
  have kPos : 0 < k := by
    by_contra! h
    simp [show k=0 by omega] at eq
    omega
  change 2*m ≤ 3*(∑ e ∈ m.properDivisors,e)
  rw [eq,Nat.mul_comm row.initialSize k]
  exact properDensity_mul kPos initial

private theorem LowTripleSeed.extendAnchor {row : LowTripleSeed} {a c d : ℕ}
    (pPrime : row.first.Prime) (rPrime : row.second.Prime) (tPrime : row.third.Prime)
    (pLo : 3 < row.first) (orderPR : row.first < row.second) (orderRT : row.second < row.third)
    (aPos : 0 < a) (cPos : 0 < c) (dPos : 0 < d) (check : row.anchor = true)
    (pStep : 1 < a → firstLiftCheck row.second row.third row.valuation 1 1 row.first row.margin = true)
    (rStep : 1 < c → firstLiftCheck row.first row.third row.valuation a 1 row.second row.margin = true)
    (tStep : 1 < d → firstLiftCheck row.first row.second row.valuation a c row.third row.margin = true) :
    Robust (row.size a c d) row.margin := by
  obtain ⟨margin,_,initial⟩ := LowTripleSeed.anchor_sound pPrime rPrime tPrime pLo orderPR orderRT check
  have cover := tripleCenterWithFirstLifts pPrime rPrime tPrime pLo orderPR orderRT aPos cPos dPos
    (by omega) (by simpa only [LowTripleSeed.initialSize,base,pow_one] using initial.1) pStep rStep tStep
  exact ⟨cover,LowTripleSeed.properDensity pPrime rPrime tPrime aPos cPos dPos initial.2⟩

private theorem LowTripleSeed.extendScaled {row : LowTripleSeed} {a c d : ℕ}
    (pPrime : row.first.Prime) (rPrime : row.second.Prime) (tPrime : row.third.Prime)
    (valuation : 3 ≤ row.valuation) (pLo : 7 ≤ row.first) (orderPR : row.first < row.second)
    (orderRT : row.second < row.third) (aPos : 0 < a) (cPos : 0 < c) (dPos : 0 < d)
    (check : row.anchor = true) (lifts : row.baseLiftsOk = true) : Robust (row.size a c d) row.margin := by
  obtain ⟨margin,small,initial⟩ := LowTripleSeed.anchor_sound pPrime rPrime tPrime (by omega) orderPR orderRT check
  simp only [LowTripleSeed.baseLiftsOk,Bool.and_eq_true] at lifts
  obtain ⟨⟨pStep,rStep⟩,tStep⟩ := lifts
  have threeLo := Nat.pow_le_pow_right (by decide : 0 < 3) valuation
  have rLo := pLo.trans orderPR.le
  have tLo := rLo.trans orderRT.le
  have mFloor : 27*7*7*7 ≤ row.initialSize := by
    simpa only [LowTripleSeed.initialSize,base,pow_one] using
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul threeLo pLo) rLo) tLo
  have room : 12*row.margin ≤ row.initialSize := (by omega : 12*row.margin ≤ 27*7*7*7).trans mFloor
  have cover := tripleCenterWithScaledLifts pPrime rPrime tPrime (by omega) orderPR orderRT aPos cPos dPos
    (by omega) (by simpa only [LowTripleSeed.initialSize,base,pow_one] using initial.1)
    (by simpa only [LowTripleSeed.initialSize,base,pow_one,sumProper] using initial.2)
    (by simpa only [LowTripleSeed.initialSize,base,pow_one] using room) pStep rStep tStep
  exact ⟨cover,LowTripleSeed.properDensity pPrime rPrime tPrime aPos cPos dPos initial.2⟩

private theorem boundedLowExponents {v p r t a c d : ℕ}
    (valuation : 5 ≤ v) (pPrime : p.Prime) (rPrime : r.Prime) (tPrime : t.Prime)
    (pLo : 7 ≤ p) (rLo : 11 ≤ r) (tLo : 13 ≤ t) (cPos : 0 < c) (dPos : 0 < d)
    (size : base p r v a c*t^d < 10^21) : a ≤ 19 ∧ c ≤ 19 ∧ d ≤ 19 := by
  have threeLo := Nat.pow_le_pow_right (by decide : 0 < 3) valuation
  have pPos : 1 ≤ p^a := pow_pos pPrime.pos _
  have rPos : 1 ≤ r^c := pow_pos rPrime.pos _
  have tPos : 1 ≤ t^d := pow_pos tPrime.pos _
  have rFloor := rLo.trans (Nat.le_self_pow cPos.ne' r)
  have tFloor := tLo.trans (Nat.le_self_pow dPos.ne' t)
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    have lower := (Nat.pow_le_pow_left pLo 20).trans (Nat.pow_le_pow_right pPrime.pos (show 20 ≤ a by omega))
    have huge : 10^21 ≤ 3^5*7^20*11*13 := by decide
    exact size.not_ge (huge.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul threeLo lower) rFloor) tFloor))
  · by_contra! h
    have lower := (Nat.pow_le_pow_left rLo 20).trans (Nat.pow_le_pow_right rPrime.pos (show 20 ≤ c by omega))
    have huge : 10^21 ≤ (3^5*1)*11^20*1 := by decide
    exact size.not_ge (huge.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul threeLo pPos) lower) tPos))
  · by_contra! h
    have lower := (Nat.pow_le_pow_left tLo 20).trans (Nat.pow_le_pow_right tPrime.pos (show 20 ≤ d by omega))
    have huge : 10^21 ≤ (3^5*1)*1*13^20 := by decide
    exact size.not_ge (huge.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul threeLo pPos) rPos) lower))

end OddWeirdFourNoFiveSeeds

namespace OddWeirdFourNoFiveSeeds

open OddWeirdFourNoFiveCoordinates OddWeirdFourNoFiveFloors OddWeirdFourNoFiveDensity OddWeirdFourNoFiveExtension ArithmeticFunction Finset

private theorem properPrefixSigma {m n : ℕ} (dvd : m∣n) (strict : m<n)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient) : sigma 1 m < 2*m := by
  have least := primitive m (Nat.mem_properDivisors.mpr ⟨dvd,strict⟩)
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  change (∑ d∈m.properDivisors,d) < m at least
  omega

private theorem properNextSigma {m u n : ℕ} (prime : u.Prime) (coprime : m.Coprime u)
    (dvd : m*u∣n) (strict : m*u<n)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient) : sigma 1 m*(u+1) < 2*(m*u) := by
  have prior := properPrefixSigma dvd strict primitive
  have uSum : sigma 1 u = u+1 := by
    simpa only [pow_one] using (show sigma 1 (u^1) = u+1 by
      rw [sigma_one_apply_prime_pow prime]
      simp [Finset.sum_range_succ, Nat.add_comm])
  rw [isMultiplicative_sigma.map_mul_of_coprime coprime,uSum] at prior
  exact prior

private theorem widthFromRobust {m u L : ℕ} (uMin : 13 ≤ u) (robust : 2*m ≤ 3*sumProper m)
    (width : 9*L*u ≤ 5*m) : u*L+2*L ≤ sumProper m := by
  apply Nat.le_of_mul_le_mul_left (c:=15) _ (by decide)
  calc
    15*(u*L+2*L) = (15*u+30)*L := by ring
    _ ≤ (18*u)*L := Nat.mul_le_mul_right L (by omega)
    _ = 2*(9*L*u) := by ring
    _ ≤ 5*(2*m) := by simpa only [Nat.mul_left_comm 2 5] using Nat.mul_le_mul_left 2 width
    _ ≤ 5*(3*sumProper m) := Nat.mul_le_mul_left 5 robust
    _ = _ := by ring

private theorem LowTripleSeed.futureOk_sound {row : LowTripleSeed} {a c d u s : ℕ}
    {pre tail : Coordinates}
    (first : 0 < row.first) (second : 0 < row.second) (third : 0 < row.third)
    (pFloor : 7 ≤ row.first) (rFloor : 7 ≤ row.second) (tFloor : 7 ≤ row.third)
    (aPos : 0 < a) (cPos : 0 < c) (dPos : 0 < d) (margin : 0 < row.margin)
    (uMin : 13 ≤ u) (uAfter : row.third+2 ≤ u) (prime : u.Prime)
    (mExact : number pre = row.size a c d) (sExact : divisorSum pre = s)
    (ratio : ((divisorSum pre : ℕ):ℚ)/number pre ≤ row.maxIndex)
    (sumExact : sumProper (row.size a c d) = s-row.size a c d)
    (sigmaAtBase : a=1 → c=1 → d=1 → s=row.initialSigma)
    (deficient : s < 2*row.size a c d) (nextDeficient : s*(u+1) < 2*(row.size a c d*u))
    (countLo : 2 ≤ tail.length) (countHi : tail.length ≤ 9)
    (fits : TailFits u tail) (repeatTail : LastRepeated tail)
    (cap : number (pre++tail) < 10^21) (rich : 2*number (pre++tail) < divisorSum (pre++tail))
    (size : row.size a c d*u^3 < 10^21)
    (robust : 2*row.size a c d ≤ 3*sumProper (row.size a c d)) (check : row.futureOk = true) :
    u*row.margin+2*row.margin ≤ sumProper (row.size a c d) ∧ Scale 3 (row.size a c d*u) row.margin ∧
      3*row.targetSum ≤ 2*(row.size a c d*u) := by
  let m := row.size a c d
  let m₀ := row.initialSize
  let L := row.margin
  have m₀Pos : 0 < m₀ := by simp [m₀,LowTripleSeed.initialSize,base,first,second,third]
  have m₀Le : m₀ ≤ m := by
    simpa only [m₀,m,LowTripleSeed.initialSize,LowTripleSeed.size,pow_one] using
      (LowTripleSeed.sizeMono first second third aPos cPos dPos)
  have mPos : 0 < m := m₀Pos.trans_le m₀Le
  have nextLower : row.minNext ≤ u := advance_le uAfter prime 32
  simp only [LowTripleSeed.futureOk,Bool.or_eq_true,Bool.and_eq_true] at check
  rcases check with uniform | ⟨raised,baseCheck⟩
  · let cutoff := 5*m₀/(9*L)+1
    simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true,decide_eq_true_eq] at uniform
    obtain ⟨⟨cutoffPos,scaled,proper⟩,none⟩ := uniform
    have uSmall : u < cutoff := by
      by_contra! h
      have lower : max (row.third+2) cutoff ≤ u := max_le uAfter h
      have lowerProduct : m₀ ≤ number pre := by rw [mExact]; exact m₀Le
      have large := possibleFromPrefix m₀Pos lowerProduct
        (cutoffPos.trans_le (le_max_right _ _)) ratio (weaken lower fits) repeatTail cap rich
      exact (impossibleLengths_sound none countLo countHi) large
    have width : 9*L*u ≤ 5*m := by
      have upper : u ≤ 5*m₀/(9*L) := Nat.le_of_lt_succ uSmall
      rw [Nat.mul_comm (9*L) u]
      exact ((Nat.le_div_iff_mul_le (by omega : 0 < 9*L)).mp upper).trans (Nat.mul_le_mul_left 5 m₀Le)
    have grow := Nat.mul_le_mul m₀Le nextLower
    exact ⟨widthFromRobust uMin robust width,scale_mono grow scaled,
      proper.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 grow)⟩
  · by_cases larger : 1 < a ∨ 1 < c ∨ 1 < d
    · have floor : row.initialSize*7 ≤ m := LowTripleSeed.raiseSize pFloor rFloor tFloor aPos cPos dPos larger
      simp only [LowTripleSeed.raisedFuture,decide_eq_true_eq] at raised
      obtain ⟨scaled,proper⟩ := raised
      have mScaled := scale_mono floor scaled
      have width := fitFromCap mPos (by decide : 3 ≠ 0) size mScaled
      have grow := Nat.mul_le_mul floor nextLower
      have advanced := scale_mono (Nat.le_mul_of_pos_right _ prime.pos) mScaled
      exact ⟨widthFromRobust uMin robust width,advanced,
        proper.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 grow)⟩
    · push_neg at larger
      have aa : a=1 := by omega
      have cc : c=1 := by omega
      have dd : d=1 := by omega
      have mEq : row.size a c d = row.initialSize := by simp [aa,cc,dd,LowTripleSeed.size,LowTripleSeed.initialSize]
      have sEq := sigmaAtBase aa cc dd
      simp only [LowTripleSeed.baseFuture,Bool.or_eq_true,decide_eq_true_eq] at baseCheck
      have exactCheck : exactFuture (row.size a c d) s row.third L = true := by
        rw [mEq,sEq]
        exact baseCheck.resolve_left (by simpa only [mEq,sEq] using deficient.not_ge)
      obtain ⟨width,scaled,proper⟩ := exactFuture_sound mExact sExact mPos (by omega) margin deficient nextDeficient
        uAfter prime countLo countHi fits repeatTail cap rich exactCheck
      exact ⟨sumExact.symm ▸ width,scaled,by simpa only [LowTripleSeed.targetSum,Nat.mul_assoc] using proper⟩

end OddWeirdFourNoFiveSeeds

namespace OddWeirdFourNoFiveDensity

open OddWeirdFourNoFiveCoordinates OddWeirdFourNoFiveFloors OddWeirdFourNoFiveExtension

private theorem startPower_le_minimum (start r : ℕ) (positive : 0 < r) :
    start^(r+1) ≤ minimum start r := by
  induction r generalizing start with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => exact Nat.pow_le_pow_left (advance_ge start 32) 2
    | succ r =>
      let next := advance 32 start
      have first : start ≤ next := advance_ge start 32
      have later : start ≤ next+1 := first.trans (Nat.le_succ _)
      have rest := (Nat.pow_le_pow_left later (r+2)).trans (ih (next+1) (by omega : 0 < r+1))
      change start^(r+2+1) ≤ next*minimum (next+1) (r+1)
      rw [pow_succ']
      exact Nat.mul_le_mul first rest

private theorem ceiling_le_startPower {start : ℕ} (positive : 1 < start) (r : ℕ) :
    ceiling start r ≤ limitingIndex start^r := by
  induction r generalizing start with
  | zero => simp [ceiling]
  | succ r ih =>
    let next := advance 32 start
    have first : start ≤ next := advance_ge start 32
    have later : start ≤ next+1 := first.trans (Nat.le_succ _)
    have nextPos : 1 < next := positive.trans_le first
    have laterPos : 1 < next+1 := positive.trans_le later
    have indexBound := limitingIndex_antitone positive first
    have restBound := (ih laterPos).trans
      (pow_le_pow_left₀ (limitingIndex_nonneg laterPos) (limitingIndex_antitone positive later) r)
    change limitingIndex next * ceiling (next+1) r ≤ limitingIndex start^(r+1)
    rw [pow_succ']
    exact mul_le_mul indexBound restBound (ceiling_nonneg laterPos _) (limitingIndex_nonneg positive)

private def coarseLengths (m start : ℕ) (upper : ℚ) : Bool :=
  (List.range 8).all (fun i => decide
    (10^21 ≤ m*start^(i+2+1) ∨ upper*limitingIndex start^(i+2) ≤ 2))

private theorem impossibleLengths_of_bounds {m start : ℕ} {upper : ℚ}
    (positive : 1 < start) (indexNonneg : 0 ≤ upper) (checked : coarseLengths m start upper = true) :
    impossibleLengths m start upper = true := by
  unfold coarseLengths at checked
  unfold impossibleLengths
  apply List.all_eq_true.mpr
  intro span member
  apply decide_eq_true
  intro hypothesis
  have certified := decide_eq_true_eq.mp (List.all_eq_true.mp checked span member)
  rcases certified with size | excess
  · have lower := startPower_le_minimum start (span+2) (by omega)
    exact hypothesis.1.not_ge (size.trans (Nat.mul_le_mul_left m lower))
  · have bound := mul_le_mul_of_nonneg_left (ceiling_le_startPower positive (span+2)) indexNonneg
    exact hypothesis.2.not_ge (bound.trans excess)

end OddWeirdFourNoFiveDensity

namespace OddWeirdFourNoFiveDensity

open OddWeirdFourNoFiveCoordinates OddWeirdFourNoFiveFloors OddWeirdFourNoFiveExtension

private def fourthPrimeStart (m s t : ℕ) : ℕ := advance 32 (max (t+2) (s/(2*m-s)+1))

private def fourthOverlap (m s t L : ℕ) : Bool :=
  let first := fourthPrimeStart m s t
  let cutoff := (s-m-2*L)/L+1
  let index := (s:ℚ)/m
  (decide (1 < cutoff ∧ 2*L ≤ s-m ∧ 3*((2*L+3)*(10*L+16)) ≤ 2*m*first) &&
    (coarseLengths m cutoff index || impossibleLengths m cutoff index)) ||
      impossibleLengths m first index

private def coarseExactFuture (m s t L : ℕ) : Bool :=
  let first := fourthPrimeStart m s t
  let cutoff := (s-m-2*L)/L+1
  decide (1 < cutoff ∧ 2*L ≤ s-m ∧ Scale 3 (m*first) L ∧ 3*((2*L+3)*(10*L+16)) ≤ 2*m*first) &&
    coarseLengths m cutoff ((s:ℚ)/m)

private theorem coarseExactFuture_sound {m s t L : ℕ} (check : coarseExactFuture m s t L = true) :
    exactFuture m s t L = true := by
  simp only [coarseExactFuture,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨width,limits⟩ := check
  have indexNonneg : 0 ≤ (s:ℚ)/m := by positivity
  have none := impossibleLengths_of_bounds width.1 indexNonneg limits
  simp only [exactFuture,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  exact Or.inr ⟨width,none⟩

private def fourthPrimeAudit (m s t L limit : ℕ) : Bool :=
  let first := fourthPrimeStart m s t
  fourthOverlap m s t L &&
    decide (Scale 3 (m*(limit+1)) L ∧ Scale 3 (m*first^2) L) &&
    (List.range (limit+1-first)).all fun i =>
      let u := i+first
      decide (¬u.Prime ∨ 2*(m*u) ≤ s*(u+1) ∨ Scale 3 (m*u) L) ||
        coarseExactFuture (m*u) (s*(u+1)) u L ||
        impossibleLengths m u ((s:ℚ)/m) || exactFuture (m*u) (s*(u+1)) u L

private theorem fourthPrimeAudit_sound {pre tail : Coordinates} {m s t u f L top : ℕ}
    (exactM : number pre = m) (exactS : divisorSum pre = s)
    (mPos : 0 < m) (tPos : 0 < t) (margin : 0 < L) (deficient : s < 2*m)
    (nextDeficient : s*(u+1) < 2*(m*u)) (after : t+2 ≤ u) (exponent : 0 < f) (prime : u.Prime)
    (countLo : 2 ≤ tail.length) (countHi : tail.length ≤ 9)
    (fits : TailFits u tail) (repeatTail : LastRepeated tail)
    (cap : number (pre++tail) < 10^21) (rich : 2*number (pre++tail) < divisorSum (pre++tail))
    (check : fourthPrimeAudit m s t L top = true) :
    u*L+2*L ≤ s-m ∧ 3*((2*L+3)*(10*L+16)) ≤ 2*(m*u) ∧
      (Scale 3 (m*u^f) L ∨ (f=1 ∧ exactFuture (m*u) (s*(u+1)) u L = true)) := by
  let first := fourthPrimeStart m s t
  have firstLe : first ≤ u := advance_le (max_le after (primeBeyondDeficit deficient nextDeficient)) prime 32
  have ratio : ((divisorSum pre : ℕ):ℚ)/number pre ≤ (s:ℚ)/m := by simp [exactM,exactS]
  have firstPos : 1 < first := by
    have startLarge : 1 < max (t+2) (s/(2*m-s)+1) := (by omega : 1 < t+2).trans_le (le_max_left _ _)
    exact startLarge.trans_le (advance_ge _ _)
  have possibleAt (p : ℕ) (pPos : 1 < p) (leU : p ≤ u) : possible m p tail.length ((s:ℚ)/m) :=
    possibleFromPrefix mPos (le_of_eq exactM.symm) pPos ratio (weaken leU fits) repeatTail cap rich
  simp only [fourthPrimeAudit,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨overlap,afterTop,afterSquare⟩,small⟩ := check
  simp only [fourthOverlap,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at overlap
  have avoidFirst (none : impossibleLengths m first ((s:ℚ)/m) = true) : False :=
    impossibleLengths_sound none countLo countHi (possibleAt first firstPos firstLe)
  obtain ⟨⟨cutoffPos,spare,proper⟩,avoid⟩ := overlap.resolve_right avoidFirst
  have indexNonneg : 0 ≤ (s:ℚ)/m := by positivity
  have cutoffCheck := avoid.elim (impossibleLengths_of_bounds cutoffPos indexNonneg) id
  have width := certifiedNextWidth exactM exactS mPos margin spare fits repeatTail cap rich cutoffPos
    (impossibleLengths_sound cutoffCheck countLo countHi)
  have properU := proper.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2*m) firstLe)
  refine ⟨width,properU,?_⟩
  by_cases raised : 2 ≤ f
  · have lower : first^2 ≤ u^f := (Nat.pow_le_pow_left firstLe _).trans (Nat.pow_le_pow_right prime.pos raised)
    exact Or.inl (scale_mono (Nat.mul_le_mul_left m lower) afterSquare)
  · have stepOne : f=1 := by omega
    by_cases large : top < u
    · have powerBound : top+1 ≤ u^f := by rw [stepOne,pow_one]; omega
      exact Or.inl (scale_mono (Nat.mul_le_mul_left m powerBound) afterTop)
    · have step : u-first < top+1-first := by omega
      have selected := List.all_eq_true.mp small (u-first) (List.mem_range.mpr step)
      have atU : u-first+fourthPrimeStart m s t=u := by change u-first+first=u; omega
      simp only [atU,Bool.or_eq_true,decide_eq_true_eq] at selected
      rcases selected with ((invalid | coarse) | nope) | derived
      · rcases invalid with notPrime | nondeficient | already
        · exact (notPrime prime).elim
        · exact (nextDeficient.not_ge nondeficient).elim
        · exact Or.inl (by simpa only [stepOne,pow_one] using already)
      · exact Or.inr ⟨stepOne,coarseExactFuture_sound coarse⟩
      · exact (impossibleLengths_sound nope countLo countHi (possibleAt u prime.one_lt le_rfl)).elim
      · exact Or.inr ⟨stepOne,derived⟩

end OddWeirdFourNoFiveDensity

namespace OddWeirdFourNoFiveSeeds

open OddWeirdFourNoFiveCoordinates OddWeirdFourNoFiveFloors OddWeirdFourNoFiveExtension OddWeirdFourNoFiveDensity

private def LowTripleSeed.sigmaValue (row : LowTripleSeed) (a c d : ℕ) : ℕ :=
  powerSum 3 row.valuation * powerSum row.first a * powerSum row.second c * powerSum row.third d

private def LowTripleSeed.fourthCell (row : LowTripleSeed) (a c d : ℕ) : Bool :=
  let m := row.size a c d
  let s := row.sigmaValue a c d
  decide (2*m ≤ s ∨ (Scale 3 m row.margin ∧ 3*row.targetSum ≤ 2*(m*row.minNext))) ||
    fourthPrimeAudit m s row.third row.margin (11666549/m)

private def LowTripleSeed.fourthCells (row : LowTripleSeed) : Bool :=
  (List.range 4).all fun a => (List.range 4).all fun c => (List.range 4).all fun d =>
    row.fourthCell (a+1) (c+1) (d+1)

private def LowTripleSeed.lowFuture (row : LowTripleSeed) : Bool :=
  row.uniformFuture || row.fourthCells

private theorem LowTripleSeed.largeSize {row : LowTripleSeed} {a c d : ℕ}
    (valuation : 3 ≤ row.valuation) (pLo : 7 ≤ row.first) (rLo : 11 ≤ row.second) (tLo : 13 ≤ row.third)
    (aPos : 0 < a) (cPos : 0 < c) (dPos : 0 < d)
    (large : 5 ≤ a ∨ 5 ≤ c ∨ 5 ≤ d) : 64891827 ≤ row.size a c d := by
  have pushPower {p e : ℕ} (pMin : 7 ≤ p) (eMin : 5 ≤ e) : 7^4*p ≤ p^e := by
    calc
      _ ≤ p^4*p := Nat.mul_le_mul_right p (Nat.pow_le_pow_left pMin _)
      _ = p^5 := (pow_succ p 4).symm
      _ ≤ p^e := Nat.pow_le_pow_right (by omega) eMin
  have left := Nat.le_self_pow aPos.ne' row.first
  have middle := Nat.le_self_pow cPos.ne' row.second
  have right := Nat.le_self_pow dPos.ne' row.third
  have baseLower : 27*7*11*13 ≤ 3^row.valuation*row.first*row.second*row.third :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) valuation) pLo) rLo) tLo
  have lifted : 7^4*(3^row.valuation*row.first*row.second*row.third) ≤ row.size a c d := by
    change 7^4*(3^row.valuation*row.first*row.second*row.third) ≤
      3^row.valuation*row.first^a*row.second^c*row.third^d
    rcases large with hp | hr | ht
    · convert Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (3^row.valuation) (pushPower pLo hp)) middle) right using 1 <;> ac_rfl
    · convert Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (3^row.valuation) left)
        (pushPower (p:=row.second) (by omega) hr)) right using 1 <;> ac_rfl
    · convert Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (3^row.valuation) left) middle)
        (pushPower (p:=row.third) (by omega) ht) using 1 <;> ac_rfl
  exact (by decide : 64891827 ≤ 7^4*(27*7*11*13)).trans ((Nat.mul_le_mul_left _ baseLower).trans lifted)

private theorem LowTripleSeed.fourthCells_sound {row : LowTripleSeed} {a c d u f s : ℕ}
    {pre tail : Coordinates}
    (valuation : 3 ≤ row.valuation) (pLo : 7 ≤ row.first) (rLo : 11 ≤ row.second) (tLo : 13 ≤ row.third)
    (aPos : 0 < a) (cPos : 0 < c) (dPos : 0 < d) (fPos : 0 < f)
    (margin : 0 < row.margin) (marginCap : row.margin ≤ 147) (mPos : 0 < row.size a c d)
    (uMin : 13 ≤ u) (uAfter : row.third+2 ≤ u) (prime : u.Prime)
    (mExact : number pre = row.size a c d) (sExact : divisorSum pre = s)
    (sigmaExact : s = row.sigmaValue a c d) (sumExact : sumProper (row.size a c d) = s-row.size a c d)
    (deficient : s < 2*row.size a c d) (nextDeficient : s*(u+1) < 2*(row.size a c d*u))
    (countLo : 2 ≤ tail.length) (countHi : tail.length ≤ 9)
    (fits : TailFits u tail) (repeatTail : LastRepeated tail)
    (cap : number (pre++tail) < 10^21) (rich : 2*number (pre++tail) < divisorSum (pre++tail))
    (size : row.size a c d*u^3 < 10^21) (robust : 2*row.size a c d ≤ 3*sumProper (row.size a c d))
    (check : row.fourthCells = true) :
    u*row.margin+2*row.margin ≤ sumProper (row.size a c d) ∧ 3*row.targetSum ≤ 2*(row.size a c d*u) ∧
      (Scale 3 (row.size a c d*u^f) row.margin ∨
        (f=1 ∧ exactFuture (row.size a c d*u) (s*(u+1)) u row.margin = true)) := by
  let m := row.size a c d
  have mGrow : m ≤ m*u^f := Nat.le_mul_of_pos_right _ (pow_pos prime.pos _)
  have direct (scale : Scale 3 m row.margin) (goal : 3*row.targetSum ≤ 2*(m*u)) :
      u*row.margin+2*row.margin ≤ sumProper m ∧ 3*row.targetSum ≤ 2*(m*u) ∧
        (Scale 3 (m*u^f) row.margin ∨ (f=1 ∧ exactFuture (m*u) (s*(u+1)) u row.margin = true)) :=
    ⟨widthFromRobust uMin robust (fitFromCap mPos (by decide : 3 ≠ 0) size scale),goal,
      Or.inl (scale_mono mGrow scale)⟩
  by_cases large : 5 ≤ a ∨ 5 ≤ c ∨ 5 ≤ d
  · have lower : 64891827 ≤ m := LowTripleSeed.largeSize valuation pLo rLo tLo aPos cPos dPos large
    have maxScale := scale_mono lower (by decide +kernel : Scale 3 64891827 147)
    have scale : Scale 3 m row.margin := by
      exact (Nat.mul_le_mul_right (10^21) (Nat.pow_le_pow_left (Nat.mul_le_mul_left 9 marginCap) 3)).trans maxScale
    apply direct scale
    calc
      3*row.targetSum ≤ 3*((2*147+3)*(10*147+16)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
      _ ≤ 2*64891827 := by decide
      _ ≤ 2*(m*u) := Nat.mul_le_mul_left _ (lower.trans (Nat.le_mul_of_pos_right _ prime.pos))
  · push Not at large
    have boundA : a-1 < 4 := by omega
    have boundC : c-1 < 4 := by omega
    have boundD : d-1 < 4 := by omega
    unfold LowTripleSeed.fourthCells at check
    have stageA := List.all_eq_true.mp check (a-1) (List.mem_range.mpr boundA)
    have stageC := List.all_eq_true.mp stageA (c-1) (List.mem_range.mpr boundC)
    have stageD := List.all_eq_true.mp stageC (d-1) (List.mem_range.mpr boundD)
    simp only [show a-1+1=a by omega,show c-1+1=c by omega,show d-1+1=d by omega,
      LowTripleSeed.fourthCell,← sigmaExact,Bool.or_eq_true,decide_eq_true_eq] at stageD
    rcases stageD with (nondeficient | ⟨scale,goal⟩) | actual
    · exact (deficient.not_ge nondeficient).elim
    · have floor : row.minNext ≤ u := advance_le uAfter prime 32
      exact direct scale (goal.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left m floor)))
    · obtain ⟨width,goal,result⟩ := fourthPrimeAudit_sound mExact sExact mPos (by omega) margin deficient nextDeficient
        uAfter fPos prime countLo countHi fits repeatTail cap rich actual
      exact ⟨sumExact.symm ▸ width,goal,result⟩

end OddWeirdFourNoFiveSeeds

namespace OddWeirdFourNoFiveSeeds

open OddWeirdFourNoFiveCoordinates OddWeirdFourNoFiveFloors Finset

open OddWeirdFourNoFiveDensity

private def initial4_7_11_13 : LowTripleSeed := ⟨4,7,11,13,7,[1, 3, 7, 9, 11]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_11_13_sound : (initial4_7_11_13.anchor && initial4_7_11_13.baseLiftsOk && initial4_7_11_13.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  exact ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inr (by decide +kernel)⟩

private def initial4_7_11_17 : LowTripleSeed := ⟨4,7,11,17,7,[1, 3, 7, 9, 11]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_11_17_sound : (initial4_7_11_17.anchor && initial4_7_11_17.baseLiftsOk && initial4_7_11_17.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  exact ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inr (by decide +kernel)⟩

private def initial4_7_11_19 : LowTripleSeed := ⟨4,7,11,19,7,[1, 3, 7, 9, 11, 19, 21]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_11_19_sound : (initial4_7_11_19.anchor && initial4_7_11_19.baseLiftsOk && initial4_7_11_19.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  exact ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inr (by decide +kernel)⟩

private def initial4_7_11_23 : LowTripleSeed := ⟨4,7,11,23,7,[1, 3, 7, 9, 11, 21, 23]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_11_23_sound : (initial4_7_11_23.anchor && initial4_7_11_23.baseLiftsOk && initial4_7_11_23.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  exact ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inr (by decide +kernel)⟩

private def initial4_7_11_29 : LowTripleSeed := ⟨4,7,11,29,27,[1, 3, 7, 9, 11, 21, 27, 29]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_11_29_sound : (initial4_7_11_29.anchor && initial4_7_11_29.baseLiftsOk && initial4_7_11_29.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_11_31 : LowTripleSeed := ⟨4,7,11,31,27,[1, 3, 7, 9, 11, 21, 27, 31]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_11_31_sound : (initial4_7_11_31.anchor && initial4_7_11_31.baseLiftsOk && initial4_7_11_31.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_11_37 : LowTripleSeed := ⟨4,7,11,37,27,[1, 3, 7, 9, 11, 21, 27, 33]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_11_37_sound : (initial4_7_11_37.anchor && initial4_7_11_37.baseLiftsOk && initial4_7_11_37.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_11_41 : LowTripleSeed := ⟨4,7,11,41,27,[1, 3, 7, 9, 11, 21, 27, 33]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_11_41_sound : (initial4_7_11_41.anchor && initial4_7_11_41.baseLiftsOk && initial4_7_11_41.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_11_43 : LowTripleSeed := ⟨4,7,11,43,27,[1, 3, 7, 9, 11, 21, 27, 33]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_11_43_sound : (initial4_7_11_43.anchor && initial4_7_11_43.baseLiftsOk && initial4_7_11_43.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_11_47 : LowTripleSeed := ⟨4,7,11,47,27,[1, 3, 7, 9, 11, 21, 27, 33]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_11_47_sound : (initial4_7_11_47.anchor && initial4_7_11_47.baseLiftsOk && initial4_7_11_47.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_11_53 : LowTripleSeed := ⟨4,7,11,53,27,[1, 3, 7, 9, 11, 21, 27, 33]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_11_53_sound : (initial4_7_11_53.anchor && initial4_7_11_53.baseLiftsOk && initial4_7_11_53.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_11_59 : LowTripleSeed := ⟨4,7,11,59,27,[1, 3, 7, 9, 11, 21, 27, 33]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_11_59_sound : (initial4_7_11_59.anchor && initial4_7_11_59.baseLiftsOk && initial4_7_11_59.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_11_61 : LowTripleSeed := ⟨4,7,11,61,27,[1, 3, 7, 9, 11, 21, 27, 33, 61]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_11_61_sound : (initial4_7_11_61.anchor && initial4_7_11_61.baseLiftsOk && initial4_7_11_61.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_11_67 : LowTripleSeed := ⟨4,7,11,67,27,[1, 3, 7, 9, 11, 21, 27, 33, 63]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_11_67_sound : (initial4_7_11_67.anchor && initial4_7_11_67.baseLiftsOk && initial4_7_11_67.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_11_71 : LowTripleSeed := ⟨4,7,11,71,27,[1, 3, 7, 9, 11, 21, 27, 33, 63]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_11_71_sound : (initial4_7_11_71.anchor && initial4_7_11_71.baseLiftsOk && initial4_7_11_71.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_11_73 : LowTripleSeed := ⟨4,7,11,73,27,[1, 3, 7, 9, 11, 21, 27, 33, 63]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_11_73_sound : (initial4_7_11_73.anchor && initial4_7_11_73.baseLiftsOk && initial4_7_11_73.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_11_79 : LowTripleSeed := ⟨4,7,11,79,27,[1, 3, 7, 9, 11, 21, 27, 33, 63]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_11_79_sound : (initial4_7_11_79.anchor && initial4_7_11_79.baseLiftsOk && initial4_7_11_79.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_11_83 : LowTripleSeed := ⟨4,7,11,83,27,[1, 3, 7, 9, 11, 21, 27, 33, 63]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_11_83_sound : (initial4_7_11_83.anchor && initial4_7_11_83.baseLiftsOk && initial4_7_11_83.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_11_89 : LowTripleSeed := ⟨4,7,11,89,27,[1, 3, 7, 9, 11, 21, 27, 33, 63]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_11_89_sound : (initial4_7_11_89.anchor && initial4_7_11_89.baseLiftsOk && initial4_7_11_89.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_11_97 : LowTripleSeed := ⟨4,7,11,97,27,[1, 3, 7, 9, 11, 21, 27, 33, 63]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_11_97_sound : (initial4_7_11_97.anchor && initial4_7_11_97.baseLiftsOk && initial4_7_11_97.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_11_101 : LowTripleSeed := ⟨4,7,11,101,27,[1, 3, 7, 9, 11, 21, 27, 33, 63]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_11_101_sound : (initial4_7_11_101.anchor && initial4_7_11_101.baseLiftsOk && initial4_7_11_101.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_11_103 : LowTripleSeed := ⟨4,7,11,103,27,[1, 3, 7, 9, 11, 21, 27, 33, 63]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_11_103_sound : (initial4_7_11_103.anchor && initial4_7_11_103.baseLiftsOk && initial4_7_11_103.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_11_107 : LowTripleSeed := ⟨4,7,11,107,27,[1, 3, 7, 9, 11, 21, 27, 33, 63]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_11_107_sound : (initial4_7_11_107.anchor && initial4_7_11_107.baseLiftsOk && initial4_7_11_107.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_11_109 : LowTripleSeed := ⟨4,7,11,109,27,[1, 3, 7, 9, 11, 21, 27, 33, 63]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_11_109_sound : (initial4_7_11_109.anchor && initial4_7_11_109.baseLiftsOk && initial4_7_11_109.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_11_113 : LowTripleSeed := ⟨4,7,11,113,27,[1, 3, 7, 9, 11, 21, 27, 33, 63]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_11_113_sound : (initial4_7_11_113.anchor && initial4_7_11_113.baseLiftsOk && initial4_7_11_113.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_11_127 : LowTripleSeed := ⟨4,7,11,127,27,[1, 3, 7, 9, 11, 21, 27, 33, 63]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_11_127_sound : (initial4_7_11_127.anchor && initial4_7_11_127.baseLiftsOk && initial4_7_11_127.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_13_17 : LowTripleSeed := ⟨4,7,13,17,16,[1, 3, 7, 9, 13, 17, 21]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_13_17_sound : (initial4_7_13_17.anchor && initial4_7_13_17.baseLiftsOk && initial4_7_13_17.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  exact ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inr (by decide +kernel)⟩

private def initial4_7_13_19 : LowTripleSeed := ⟨4,7,13,19,19,[1, 3, 7, 9, 13, 19, 21]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_13_19_sound : (initial4_7_13_19.anchor && initial4_7_13_19.baseLiftsOk && initial4_7_13_19.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_13_23 : LowTripleSeed := ⟨4,7,13,23,19,[1, 3, 7, 9, 13, 21, 23]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_13_23_sound : (initial4_7_13_23.anchor && initial4_7_13_23.baseLiftsOk && initial4_7_13_23.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_13_29 : LowTripleSeed := ⟨4,7,13,29,19,[1, 3, 7, 9, 13, 21, 27]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_13_29_sound : (initial4_7_13_29.anchor && initial4_7_13_29.baseLiftsOk && initial4_7_13_29.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_13_31 : LowTripleSeed := ⟨4,7,13,31,19,[1, 3, 7, 9, 13, 21, 27]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_13_31_sound : (initial4_7_13_31.anchor && initial4_7_13_31.baseLiftsOk && initial4_7_13_31.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_13_37 : LowTripleSeed := ⟨4,7,13,37,19,[1, 3, 7, 9, 13, 21, 27]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_13_37_sound : (initial4_7_13_37.anchor && initial4_7_13_37.baseLiftsOk && initial4_7_13_37.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_13_41 : LowTripleSeed := ⟨4,7,13,41,19,[1, 3, 7, 9, 13, 21, 27]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_13_41_sound : (initial4_7_13_41.anchor && initial4_7_13_41.baseLiftsOk && initial4_7_13_41.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_13_43 : LowTripleSeed := ⟨4,7,13,43,19,[1, 3, 7, 9, 13, 21, 27]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_13_43_sound : (initial4_7_13_43.anchor && initial4_7_13_43.baseLiftsOk && initial4_7_13_43.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_13_47 : LowTripleSeed := ⟨4,7,13,47,19,[1, 3, 7, 9, 13, 21, 27]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_13_47_sound : (initial4_7_13_47.anchor && initial4_7_13_47.baseLiftsOk && initial4_7_13_47.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_13_53 : LowTripleSeed := ⟨4,7,13,53,19,[1, 3, 7, 9, 13, 21, 27]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_13_53_sound : (initial4_7_13_53.anchor && initial4_7_13_53.baseLiftsOk && initial4_7_13_53.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_13_59 : LowTripleSeed := ⟨4,7,13,59,19,[1, 3, 7, 9, 13, 21, 27]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_13_59_sound : (initial4_7_13_59.anchor && initial4_7_13_59.baseLiftsOk && initial4_7_13_59.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_13_61 : LowTripleSeed := ⟨4,7,13,61,19,[1, 3, 7, 9, 13, 21, 27]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_13_61_sound : (initial4_7_13_61.anchor && initial4_7_13_61.baseLiftsOk && initial4_7_13_61.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_13_67 : LowTripleSeed := ⟨4,7,13,67,19,[1, 3, 7, 9, 13, 21, 27]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_13_67_sound : (initial4_7_13_67.anchor && initial4_7_13_67.baseLiftsOk && initial4_7_13_67.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_13_71 : LowTripleSeed := ⟨4,7,13,71,19,[1, 3, 7, 9, 13, 21, 27]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_13_71_sound : (initial4_7_13_71.anchor && initial4_7_13_71.baseLiftsOk && initial4_7_13_71.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_13_73 : LowTripleSeed := ⟨4,7,13,73,19,[1, 3, 7, 9, 13, 21, 27]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_13_73_sound : (initial4_7_13_73.anchor && initial4_7_13_73.baseLiftsOk && initial4_7_13_73.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_13_79 : LowTripleSeed := ⟨4,7,13,79,19,[1, 3, 7, 9, 13, 21, 27]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_13_79_sound : (initial4_7_13_79.anchor && initial4_7_13_79.baseLiftsOk && initial4_7_13_79.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_13_83 : LowTripleSeed := ⟨4,7,13,83,19,[1, 3, 7, 9, 13, 21, 27]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_13_83_sound : (initial4_7_13_83.anchor && initial4_7_13_83.baseLiftsOk && initial4_7_13_83.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_13_89 : LowTripleSeed := ⟨4,7,13,89,19,[1, 3, 7, 9, 13, 21, 27]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_13_89_sound : (initial4_7_13_89.anchor && initial4_7_13_89.baseLiftsOk && initial4_7_13_89.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_13_97 : LowTripleSeed := ⟨4,7,13,97,19,[1, 3, 7, 9, 13, 21, 27]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_13_97_sound : (initial4_7_13_97.anchor && initial4_7_13_97.baseLiftsOk && initial4_7_13_97.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_13_101 : LowTripleSeed := ⟨4,7,13,101,19,[1, 3, 7, 9, 13, 21, 27]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_13_101_sound : (initial4_7_13_101.anchor && initial4_7_13_101.baseLiftsOk && initial4_7_13_101.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_13_103 : LowTripleSeed := ⟨4,7,13,103,19,[1, 3, 7, 9, 13, 21, 27]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_13_103_sound : (initial4_7_13_103.anchor && initial4_7_13_103.baseLiftsOk && initial4_7_13_103.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_17_19 : LowTripleSeed := ⟨4,7,17,19,16,[1, 3, 7, 9, 17, 19]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_17_19_sound : (initial4_7_17_19.anchor && initial4_7_17_19.baseLiftsOk && initial4_7_17_19.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_17_23 : LowTripleSeed := ⟨4,7,17,23,16,[1, 3, 7, 9, 17, 21, 23]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_17_23_sound : (initial4_7_17_23.anchor && initial4_7_17_23.baseLiftsOk && initial4_7_17_23.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_17_29 : LowTripleSeed := ⟨4,7,17,29,24,[1, 3, 7, 9, 17, 21, 27]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_17_29_sound : (initial4_7_17_29.anchor && initial4_7_17_29.baseLiftsOk && initial4_7_17_29.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_17_31 : LowTripleSeed := ⟨4,7,17,31,24,[1, 3, 7, 9, 17, 21, 27]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_17_31_sound : (initial4_7_17_31.anchor && initial4_7_17_31.baseLiftsOk && initial4_7_17_31.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_17_37 : LowTripleSeed := ⟨4,7,17,37,24,[1, 3, 7, 9, 17, 21, 27]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_17_37_sound : (initial4_7_17_37.anchor && initial4_7_17_37.baseLiftsOk && initial4_7_17_37.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_17_41 : LowTripleSeed := ⟨4,7,17,41,24,[1, 3, 7, 9, 17, 21, 27, 41]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_17_41_sound : (initial4_7_17_41.anchor && initial4_7_17_41.baseLiftsOk && initial4_7_17_41.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_17_43 : LowTripleSeed := ⟨4,7,17,43,24,[1, 3, 7, 9, 17, 21, 27, 43]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_17_43_sound : (initial4_7_17_43.anchor && initial4_7_17_43.baseLiftsOk && initial4_7_17_43.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_17_47 : LowTripleSeed := ⟨4,7,17,47,24,[1, 3, 7, 9, 17, 21, 27, 47, 51]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_17_47_sound : (initial4_7_17_47.anchor && initial4_7_17_47.baseLiftsOk && initial4_7_17_47.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_17_53 : LowTripleSeed := ⟨4,7,17,53,24,[1, 3, 7, 9, 17, 21, 27, 51]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_17_53_sound : (initial4_7_17_53.anchor && initial4_7_17_53.baseLiftsOk && initial4_7_17_53.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_17_59 : LowTripleSeed := ⟨4,7,17,59,24,[1, 3, 7, 9, 17, 21, 27, 51]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_17_59_sound : (initial4_7_17_59.anchor && initial4_7_17_59.baseLiftsOk && initial4_7_17_59.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_17_61 : LowTripleSeed := ⟨4,7,17,61,24,[1, 3, 7, 9, 17, 21, 27, 51]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_17_61_sound : (initial4_7_17_61.anchor && initial4_7_17_61.baseLiftsOk && initial4_7_17_61.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_17_67 : LowTripleSeed := ⟨4,7,17,67,24,[1, 3, 7, 9, 17, 21, 27, 51]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_17_67_sound : (initial4_7_17_67.anchor && initial4_7_17_67.baseLiftsOk && initial4_7_17_67.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_17_71 : LowTripleSeed := ⟨4,7,17,71,24,[1, 3, 7, 9, 17, 21, 27, 51]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_17_71_sound : (initial4_7_17_71.anchor && initial4_7_17_71.baseLiftsOk && initial4_7_17_71.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_17_73 : LowTripleSeed := ⟨4,7,17,73,24,[1, 3, 7, 9, 17, 21, 27, 51]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_17_73_sound : (initial4_7_17_73.anchor && initial4_7_17_73.baseLiftsOk && initial4_7_17_73.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_19_23 : LowTripleSeed := ⟨4,7,19,23,19,[1, 3, 7, 9, 19, 21]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_19_23_sound : (initial4_7_19_23.anchor && initial4_7_19_23.baseLiftsOk && initial4_7_19_23.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_19_29 : LowTripleSeed := ⟨4,7,19,29,19,[1, 3, 7, 9, 19, 21, 27, 29]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_19_29_sound : (initial4_7_19_29.anchor && initial4_7_19_29.baseLiftsOk && initial4_7_19_29.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_19_31 : LowTripleSeed := ⟨4,7,19,31,46,[1, 3, 7, 9, 19, 21, 27, 31, 57]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_19_31_sound : (initial4_7_19_31.anchor && initial4_7_19_31.baseLiftsOk && initial4_7_19_31.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_19_37 : LowTripleSeed := ⟨4,7,19,37,43,[1, 3, 7, 9, 19, 21, 27, 37, 57]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_19_37_sound : (initial4_7_19_37.anchor && initial4_7_19_37.baseLiftsOk && initial4_7_19_37.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_19_41 : LowTripleSeed := ⟨4,7,19,41,19,[1, 3, 7, 9, 19, 21, 27, 41]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_19_41_sound : (initial4_7_19_41.anchor && initial4_7_19_41.baseLiftsOk && initial4_7_19_41.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_19_43 : LowTripleSeed := ⟨4,7,19,43,46,[1, 3, 7, 9, 19, 21, 27, 43, 57]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_19_43_sound : (initial4_7_19_43.anchor && initial4_7_19_43.baseLiftsOk && initial4_7_19_43.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_19_47 : LowTripleSeed := ⟨4,7,19,47,46,[1, 3, 7, 9, 19, 21, 27, 47, 57]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_19_47_sound : (initial4_7_19_47.anchor && initial4_7_19_47.baseLiftsOk && initial4_7_19_47.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_19_53 : LowTripleSeed := ⟨4,7,19,53,46,[1, 3, 7, 9, 19, 21, 27, 53, 57]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_19_53_sound : (initial4_7_19_53.anchor && initial4_7_19_53.baseLiftsOk && initial4_7_19_53.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_19_59 : LowTripleSeed := ⟨4,7,19,59,46,[1, 3, 7, 9, 19, 21, 27, 57, 59]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_19_59_sound : (initial4_7_19_59.anchor && initial4_7_19_59.baseLiftsOk && initial4_7_19_59.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_19_61 : LowTripleSeed := ⟨4,7,19,61,46,[1, 3, 7, 9, 19, 21, 27, 57, 61]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_19_61_sound : (initial4_7_19_61.anchor && initial4_7_19_61.baseLiftsOk && initial4_7_19_61.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_19_67 : LowTripleSeed := ⟨4,7,19,67,46,[1, 3, 7, 9, 19, 21, 27, 57, 63]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_19_67_sound : (initial4_7_19_67.anchor && initial4_7_19_67.baseLiftsOk && initial4_7_19_67.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_19_71 : LowTripleSeed := ⟨4,7,19,71,46,[1, 3, 7, 9, 19, 21, 27, 57, 63]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_19_71_sound : (initial4_7_19_71.anchor && initial4_7_19_71.baseLiftsOk && initial4_7_19_71.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_23_29 : LowTripleSeed := ⟨4,7,23,29,19,[1, 3, 7, 9, 21, 23]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_23_29_sound : (initial4_7_23_29.anchor && initial4_7_23_29.baseLiftsOk && initial4_7_23_29.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_23_31 : LowTripleSeed := ⟨4,7,23,31,19,[1, 3, 7, 9, 21, 23]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_23_31_sound : (initial4_7_23_31.anchor && initial4_7_23_31.baseLiftsOk && initial4_7_23_31.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_23_37 : LowTripleSeed := ⟨4,7,23,37,19,[1, 3, 7, 9, 21, 23]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_23_37_sound : (initial4_7_23_37.anchor && initial4_7_23_37.baseLiftsOk && initial4_7_23_37.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_23_41 : LowTripleSeed := ⟨4,7,23,41,19,[1, 3, 7, 9, 21, 23]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_23_41_sound : (initial4_7_23_41.anchor && initial4_7_23_41.baseLiftsOk && initial4_7_23_41.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_23_43 : LowTripleSeed := ⟨4,7,23,43,19,[1, 3, 7, 9, 21, 23]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_23_43_sound : (initial4_7_23_43.anchor && initial4_7_23_43.baseLiftsOk && initial4_7_23_43.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_23_47 : LowTripleSeed := ⟨4,7,23,47,19,[1, 3, 7, 9, 21, 23]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_23_47_sound : (initial4_7_23_47.anchor && initial4_7_23_47.baseLiftsOk && initial4_7_23_47.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_23_53 : LowTripleSeed := ⟨4,7,23,53,19,[1, 3, 7, 9, 21, 23]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_23_53_sound : (initial4_7_23_53.anchor && initial4_7_23_53.baseLiftsOk && initial4_7_23_53.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_23_59 : LowTripleSeed := ⟨4,7,23,59,19,[1, 3, 7, 9, 21, 23, 27, 59, 63, 69]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_23_59_sound : (initial4_7_23_59.anchor && initial4_7_23_59.baseLiftsOk && initial4_7_23_59.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_23_61 : LowTripleSeed := ⟨4,7,23,61,19,[1, 3, 7, 9, 21, 23, 27, 61, 63]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_23_61_sound : (initial4_7_23_61.anchor && initial4_7_23_61.baseLiftsOk && initial4_7_23_61.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_29_31 : LowTripleSeed := ⟨4,7,29,31,27,[1, 3, 7, 9, 21, 27, 29]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_29_31_sound : (initial4_7_29_31.anchor && initial4_7_29_31.baseLiftsOk && initial4_7_29_31.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_29_37 : LowTripleSeed := ⟨4,7,29,37,27,[1, 3, 7, 9, 21, 27, 29]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_29_37_sound : (initial4_7_29_37.anchor && initial4_7_29_37.baseLiftsOk && initial4_7_29_37.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_29_41 : LowTripleSeed := ⟨4,7,29,41,27,[1, 3, 7, 9, 21, 27, 29]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_29_41_sound : (initial4_7_29_41.anchor && initial4_7_29_41.baseLiftsOk && initial4_7_29_41.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_29_43 : LowTripleSeed := ⟨4,7,29,43,27,[1, 3, 7, 9, 21, 27, 29]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_29_43_sound : (initial4_7_29_43.anchor && initial4_7_29_43.baseLiftsOk && initial4_7_29_43.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_29_47 : LowTripleSeed := ⟨4,7,29,47,27,[1, 3, 7, 9, 21, 27, 29, 47]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_29_47_sound : (initial4_7_29_47.anchor && initial4_7_29_47.baseLiftsOk && initial4_7_29_47.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_29_53 : LowTripleSeed := ⟨4,7,29,53,27,[1, 3, 7, 9, 21, 27, 29, 53, 63]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_29_53_sound : (initial4_7_29_53.anchor && initial4_7_29_53.baseLiftsOk && initial4_7_29_53.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_31_37 : LowTripleSeed := ⟨4,7,31,37,27,[1, 3, 7, 9, 21, 27, 31, 37]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_31_37_sound : (initial4_7_31_37.anchor && initial4_7_31_37.baseLiftsOk && initial4_7_31_37.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_31_41 : LowTripleSeed := ⟨4,7,31,41,27,[1, 3, 7, 9, 21, 27, 31, 41]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_31_41_sound : (initial4_7_31_41.anchor && initial4_7_31_41.baseLiftsOk && initial4_7_31_41.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_31_43 : LowTripleSeed := ⟨4,7,31,43,46,[1, 3, 7, 9, 21, 27, 31, 43, 63]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_31_43_sound : (initial4_7_31_43.anchor && initial4_7_31_43.baseLiftsOk && initial4_7_31_43.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_31_47 : LowTripleSeed := ⟨4,7,31,47,46,[1, 3, 7, 9, 21, 27, 31, 47, 63]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_31_47_sound : (initial4_7_31_47.anchor && initial4_7_31_47.baseLiftsOk && initial4_7_31_47.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_31_53 : LowTripleSeed := ⟨4,7,31,53,46,[1, 3, 7, 9, 21, 27, 31, 53, 63]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_31_53_sound : (initial4_7_31_53.anchor && initial4_7_31_53.baseLiftsOk && initial4_7_31_53.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_37_41 : LowTripleSeed := ⟨4,7,37,41,27,[1, 3, 7, 9, 21, 27, 37, 41]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_37_41_sound : (initial4_7_37_41.anchor && initial4_7_37_41.baseLiftsOk && initial4_7_37_41.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_37_43 : LowTripleSeed := ⟨4,7,37,43,43,[1, 3, 7, 9, 21, 27, 37, 43]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_37_43_sound : (initial4_7_37_43.anchor && initial4_7_37_43.baseLiftsOk && initial4_7_37_43.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_37_47 : LowTripleSeed := ⟨4,7,37,47,43,[1, 3, 7, 9, 21, 27, 37, 47]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_37_47_sound : (initial4_7_37_47.anchor && initial4_7_37_47.baseLiftsOk && initial4_7_37_47.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_37_53 : LowTripleSeed := ⟨4,7,37,53,43,[1, 3, 7, 9, 21, 27, 37, 53, 63]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_37_53_sound : (initial4_7_37_53.anchor && initial4_7_37_53.baseLiftsOk && initial4_7_37_53.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_41_43 : LowTripleSeed := ⟨4,7,41,43,27,[1, 3, 7, 9, 21, 27, 41]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_41_43_sound : (initial4_7_41_43.anchor && initial4_7_41_43.baseLiftsOk && initial4_7_41_43.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_41_47 : LowTripleSeed := ⟨4,7,41,47,27,[1, 3, 7, 9, 21, 27, 41]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_41_47_sound : (initial4_7_41_47.anchor && initial4_7_41_47.baseLiftsOk && initial4_7_41_47.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_41_53 : LowTripleSeed := ⟨4,7,41,53,27,[1, 3, 7, 9, 21, 27, 41]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_41_53_sound : (initial4_7_41_53.anchor && initial4_7_41_53.baseLiftsOk && initial4_7_41_53.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_43_47 : LowTripleSeed := ⟨4,7,43,47,46,[1, 3, 7, 9, 21, 27, 43, 47]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_43_47_sound : (initial4_7_43_47.anchor && initial4_7_43_47.baseLiftsOk && initial4_7_43_47.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_43_53 : LowTripleSeed := ⟨4,7,43,53,46,[1, 3, 7, 9, 21, 27, 43, 53]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_43_53_sound : (initial4_7_43_53.anchor && initial4_7_43_53.baseLiftsOk && initial4_7_43_53.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_7_47_53 : LowTripleSeed := ⟨4,7,47,53,46,[1, 3, 7, 9, 21, 27, 47, 53]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_7_47_53_sound : (initial4_7_47_53.anchor && initial4_7_47_53.baseLiftsOk && initial4_7_47_53.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_11_13_17 : LowTripleSeed := ⟨4,11,13,17,36,[1, 3, 9, 11, 13, 17, 27, 33]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_11_13_17_sound : (initial4_11_13_17.anchor && initial4_11_13_17.baseLiftsOk && initial4_11_13_17.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  exact ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inr (by decide +kernel)⟩

private def initial4_11_13_19 : LowTripleSeed := ⟨4,11,13,19,19,[1, 3, 9, 11, 13, 19, 27]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_11_13_19_sound : (initial4_11_13_19.anchor && initial4_11_13_19.baseLiftsOk && initial4_11_13_19.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_11_13_23 : LowTripleSeed := ⟨4,11,13,23,30,[1, 3, 9, 11, 13, 23, 27, 33]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_11_13_23_sound : (initial4_11_13_23.anchor && initial4_11_13_23.baseLiftsOk && initial4_11_13_23.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_11_13_29 : LowTripleSeed := ⟨4,11,13,29,36,[1, 3, 9, 11, 13, 27, 29, 33]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_11_13_29_sound : (initial4_11_13_29.anchor && initial4_11_13_29.baseLiftsOk && initial4_11_13_29.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_11_13_31 : LowTripleSeed := ⟨4,11,13,31,30,[1, 3, 9, 11, 13, 27, 31]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_11_13_31_sound : (initial4_11_13_31.anchor && initial4_11_13_31.baseLiftsOk && initial4_11_13_31.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_11_13_37 : LowTripleSeed := ⟨4,11,13,37,36,[1, 3, 9, 11, 13, 27, 33, 37]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_11_13_37_sound : (initial4_11_13_37.anchor && initial4_11_13_37.baseLiftsOk && initial4_11_13_37.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_11_13_41 : LowTripleSeed := ⟨4,11,13,41,36,[1, 3, 9, 11, 13, 27, 33, 39, 41]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_11_13_41_sound : (initial4_11_13_41.anchor && initial4_11_13_41.baseLiftsOk && initial4_11_13_41.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_11_13_43 : LowTripleSeed := ⟨4,11,13,43,36,[1, 3, 9, 11, 13, 27, 33, 39, 43]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_11_13_43_sound : (initial4_11_13_43.anchor && initial4_11_13_43.baseLiftsOk && initial4_11_13_43.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_11_13_47 : LowTripleSeed := ⟨4,11,13,47,36,[1, 3, 9, 11, 13, 27, 33, 39, 47]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_11_13_47_sound : (initial4_11_13_47.anchor && initial4_11_13_47.baseLiftsOk && initial4_11_13_47.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_11_13_53 : LowTripleSeed := ⟨4,11,13,53,36,[1, 3, 9, 11, 13, 27, 33, 39, 53]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_11_13_53_sound : (initial4_11_13_53.anchor && initial4_11_13_53.baseLiftsOk && initial4_11_13_53.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_11_17_19 : LowTripleSeed := ⟨4,11,17,19,36,[1, 3, 9, 11, 17, 19, 27, 33, 51]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_11_17_19_sound : (initial4_11_17_19.anchor && initial4_11_17_19.baseLiftsOk && initial4_11_17_19.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_11_17_23 : LowTripleSeed := ⟨4,11,17,23,26,[1, 3, 9, 11, 17, 23, 27]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_11_17_23_sound : (initial4_11_17_23.anchor && initial4_11_17_23.baseLiftsOk && initial4_11_17_23.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_11_17_29 : LowTripleSeed := ⟨4,11,17,29,36,[1, 3, 9, 11, 17, 27, 29, 33]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_11_17_29_sound : (initial4_11_17_29.anchor && initial4_11_17_29.baseLiftsOk && initial4_11_17_29.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_11_17_31 : LowTripleSeed := ⟨4,11,17,31,26,[1, 3, 9, 11, 17, 27, 31, 33, 51]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_11_17_31_sound : (initial4_11_17_31.anchor && initial4_11_17_31.baseLiftsOk && initial4_11_17_31.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_11_17_37 : LowTripleSeed := ⟨4,11,17,37,36,[1, 3, 9, 11, 17, 27, 33, 37]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_11_17_37_sound : (initial4_11_17_37.anchor && initial4_11_17_37.baseLiftsOk && initial4_11_17_37.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_11_17_41 : LowTripleSeed := ⟨4,11,17,41,77,[1, 3, 9, 11, 17, 27, 33, 41, 51, 81]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_11_17_41_sound : (initial4_11_17_41.anchor && initial4_11_17_41.baseLiftsOk && initial4_11_17_41.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_11_17_43 : LowTripleSeed := ⟨4,11,17,43,50,[1, 3, 9, 11, 17, 27, 33, 43, 51]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_11_17_43_sound : (initial4_11_17_43.anchor && initial4_11_17_43.baseLiftsOk && initial4_11_17_43.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_11_19_23 : LowTripleSeed := ⟨4,11,19,23,26,[1, 3, 9, 11, 19, 23, 27]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_11_19_23_sound : (initial4_11_19_23.anchor && initial4_11_19_23.baseLiftsOk && initial4_11_19_23.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_11_19_29 : LowTripleSeed := ⟨4,11,19,29,36,[1, 3, 9, 11, 19, 27, 29, 33]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_11_19_29_sound : (initial4_11_19_29.anchor && initial4_11_19_29.baseLiftsOk && initial4_11_19_29.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_11_19_31 : LowTripleSeed := ⟨4,11,19,31,27,[1, 3, 9, 11, 19, 27, 31]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_11_19_31_sound : (initial4_11_19_31.anchor && initial4_11_19_31.baseLiftsOk && initial4_11_19_31.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_11_19_37 : LowTripleSeed := ⟨4,11,19,37,36,[1, 3, 9, 11, 19, 27, 33, 37]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_11_19_37_sound : (initial4_11_19_37.anchor && initial4_11_19_37.baseLiftsOk && initial4_11_19_37.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_11_19_41 : LowTripleSeed := ⟨4,11,19,41,36,[1, 3, 9, 11, 19, 27, 33, 41]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_11_19_41_sound : (initial4_11_19_41.anchor && initial4_11_19_41.baseLiftsOk && initial4_11_19_41.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_11_23_29 : LowTripleSeed := ⟨4,11,23,29,59,[1, 3, 9, 11, 23, 27, 29, 33, 69]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_11_23_29_sound : (initial4_11_23_29.anchor && initial4_11_23_29.baseLiftsOk && initial4_11_23_29.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_11_23_31 : LowTripleSeed := ⟨4,11,23,31,50,[1, 3, 9, 11, 23, 27, 31, 33, 69]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_11_23_31_sound : (initial4_11_23_31.anchor && initial4_11_23_31.baseLiftsOk && initial4_11_23_31.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_11_23_37 : LowTripleSeed := ⟨4,11,23,37,56,[1, 3, 9, 11, 23, 27, 33, 37, 69]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_11_23_37_sound : (initial4_11_23_37.anchor && initial4_11_23_37.baseLiftsOk && initial4_11_23_37.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_11_29_31 : LowTripleSeed := ⟨4,11,29,31,27,[1, 3, 9, 11, 27, 29, 31]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_11_29_31_sound : (initial4_11_29_31.anchor && initial4_11_29_31.baseLiftsOk && initial4_11_29_31.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_11_29_37 : LowTripleSeed := ⟨4,11,29,37,56,[1, 3, 9, 11, 27, 29, 33, 37, 81]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_11_29_37_sound : (initial4_11_29_37.anchor && initial4_11_29_37.baseLiftsOk && initial4_11_29_37.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_11_31_37 : LowTripleSeed := ⟨4,11,31,37,87,[1, 3, 9, 11, 27, 31, 33, 37, 81, 93]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_11_31_37_sound : (initial4_11_31_37.anchor && initial4_11_31_37.baseLiftsOk && initial4_11_31_37.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_13_17_19 : LowTripleSeed := ⟨4,13,17,19,39,[1, 3, 9, 13, 17, 19, 27, 39]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_13_17_19_sound : (initial4_13_17_19.anchor && initial4_13_17_19.baseLiftsOk && initial4_13_17_19.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_13_17_23 : LowTripleSeed := ⟨4,13,17,23,39,[1, 3, 9, 13, 17, 23, 27, 39]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_13_17_23_sound : (initial4_13_17_23.anchor && initial4_13_17_23.baseLiftsOk && initial4_13_17_23.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_13_17_29 : LowTripleSeed := ⟨4,13,17,29,36,[1, 3, 9, 13, 17, 27, 29, 39]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_13_17_29_sound : (initial4_13_17_29.anchor && initial4_13_17_29.baseLiftsOk && initial4_13_17_29.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_13_17_31 : LowTripleSeed := ⟨4,13,17,31,47,[1, 3, 9, 13, 17, 27, 31, 39, 51]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_13_17_31_sound : (initial4_13_17_31.anchor && initial4_13_17_31.baseLiftsOk && initial4_13_17_31.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_13_17_37 : LowTripleSeed := ⟨4,13,17,37,36,[1, 3, 9, 13, 17, 27, 37, 39]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_13_17_37_sound : (initial4_13_17_37.anchor && initial4_13_17_37.baseLiftsOk && initial4_13_17_37.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_13_17_41 : LowTripleSeed := ⟨4,13,17,41,47,[1, 3, 9, 13, 17, 27, 39, 41]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_13_17_41_sound : (initial4_13_17_41.anchor && initial4_13_17_41.baseLiftsOk && initial4_13_17_41.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_13_19_23 : LowTripleSeed := ⟨4,13,19,23,39,[1, 3, 9, 13, 19, 23, 27, 39, 57]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_13_19_23_sound : (initial4_13_19_23.anchor && initial4_13_19_23.baseLiftsOk && initial4_13_19_23.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_13_19_29 : LowTripleSeed := ⟨4,13,19,29,35,[1, 3, 9, 13, 19, 27, 29, 39]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_13_19_29_sound : (initial4_13_19_29.anchor && initial4_13_19_29.baseLiftsOk && initial4_13_19_29.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_13_19_31 : LowTripleSeed := ⟨4,13,19,31,39,[1, 3, 9, 13, 19, 27, 31, 39]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_13_19_31_sound : (initial4_13_19_31.anchor && initial4_13_19_31.baseLiftsOk && initial4_13_19_31.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_13_19_37 : LowTripleSeed := ⟨4,13,19,37,35,[1, 3, 9, 13, 19, 27, 37, 39]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_13_19_37_sound : (initial4_13_19_37.anchor && initial4_13_19_37.baseLiftsOk && initial4_13_19_37.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_13_23_29 : LowTripleSeed := ⟨4,13,23,29,59,[1, 3, 9, 13, 23, 27, 29, 39, 69]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_13_23_29_sound : (initial4_13_23_29.anchor && initial4_13_23_29.baseLiftsOk && initial4_13_23_29.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_13_23_31 : LowTripleSeed := ⟨4,13,23,31,39,[1, 3, 9, 13, 23, 27, 31, 39]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_13_23_31_sound : (initial4_13_23_31.anchor && initial4_13_23_31.baseLiftsOk && initial4_13_23_31.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_13_29_31 : LowTripleSeed := ⟨4,13,29,31,25,[1, 3, 9, 13, 27, 29, 31]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_13_29_31_sound : (initial4_13_29_31.anchor && initial4_13_29_31.baseLiftsOk && initial4_13_29_31.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_17_19_23 : LowTripleSeed := ⟨4,17,19,23,66,[1, 3, 9, 17, 19, 23, 27, 51, 57]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_17_19_23_sound : (initial4_17_19_23.anchor && initial4_17_19_23.baseLiftsOk && initial4_17_19_23.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_17_19_29 : LowTripleSeed := ⟨4,17,19,29,63,[1, 3, 9, 17, 19, 27, 29, 51, 57]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_17_19_29_sound : (initial4_17_19_29.anchor && initial4_17_19_29.baseLiftsOk && initial4_17_19_29.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_17_19_31 : LowTripleSeed := ⟨4,17,19,31,66,[1, 3, 9, 17, 19, 27, 31, 51, 57]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_17_19_31_sound : (initial4_17_19_31.anchor && initial4_17_19_31.baseLiftsOk && initial4_17_19_31.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_17_23_29 : LowTripleSeed := ⟨4,17,23,29,35,[1, 3, 9, 17, 23, 27, 29, 51]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_17_23_29_sound : (initial4_17_23_29.anchor && initial4_17_23_29.baseLiftsOk && initial4_17_23_29.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def initial4_19_23_29 : LowTripleSeed := ⟨4,19,23,29,45,[1, 3, 9, 19, 23, 27, 29, 57]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initial4_19_23_29_sound : (initial4_19_23_29.anchor && initial4_19_23_29.baseLiftsOk && initial4_19_23_29.lowFuture) = true := by
  simp only [Bool.and_eq_true,LowTripleSeed.lowFuture,Bool.or_eq_true]
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inl ?_⟩
  simp only [LowTripleSeed.uniformFuture,Bool.and_eq_true]
  constructor
  · first | rfl | decide +kernel
  · exact impossibleLengths_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def lowRows4 : List LowTripleSeed := [
  initial4_7_11_13,initial4_7_11_17,initial4_7_11_19,initial4_7_11_23,initial4_7_11_29,initial4_7_11_31,initial4_7_11_37,initial4_7_11_41,
  initial4_7_11_43,initial4_7_11_47,initial4_7_11_53,initial4_7_11_59,initial4_7_11_61,initial4_7_11_67,initial4_7_11_71,initial4_7_11_73,
  initial4_7_11_79,initial4_7_11_83,initial4_7_11_89,initial4_7_11_97,initial4_7_11_101,initial4_7_11_103,initial4_7_11_107,initial4_7_11_109,
  initial4_7_11_113,initial4_7_11_127,initial4_7_13_17,initial4_7_13_19,initial4_7_13_23,initial4_7_13_29,initial4_7_13_31,initial4_7_13_37,
  initial4_7_13_41,initial4_7_13_43,initial4_7_13_47,initial4_7_13_53,initial4_7_13_59,initial4_7_13_61,initial4_7_13_67,initial4_7_13_71,
  initial4_7_13_73,initial4_7_13_79,initial4_7_13_83,initial4_7_13_89,initial4_7_13_97,initial4_7_13_101,initial4_7_13_103,initial4_7_17_19,
  initial4_7_17_23,initial4_7_17_29,initial4_7_17_31,initial4_7_17_37,initial4_7_17_41,initial4_7_17_43,initial4_7_17_47,initial4_7_17_53,
  initial4_7_17_59,initial4_7_17_61,initial4_7_17_67,initial4_7_17_71,initial4_7_17_73,initial4_7_19_23,initial4_7_19_29,initial4_7_19_31,
  initial4_7_19_37,initial4_7_19_41,initial4_7_19_43,initial4_7_19_47,initial4_7_19_53,initial4_7_19_59,initial4_7_19_61,initial4_7_19_67,
  initial4_7_19_71,initial4_7_23_29,initial4_7_23_31,initial4_7_23_37,initial4_7_23_41,initial4_7_23_43,initial4_7_23_47,initial4_7_23_53,
  initial4_7_23_59,initial4_7_23_61,initial4_7_29_31,initial4_7_29_37,initial4_7_29_41,initial4_7_29_43,initial4_7_29_47,initial4_7_29_53,
  initial4_7_31_37,initial4_7_31_41,initial4_7_31_43,initial4_7_31_47,initial4_7_31_53,initial4_7_37_41,initial4_7_37_43,initial4_7_37_47,
  initial4_7_37_53,initial4_7_41_43,initial4_7_41_47,initial4_7_41_53,initial4_7_43_47,initial4_7_43_53,initial4_7_47_53,initial4_11_13_17,
  initial4_11_13_19,initial4_11_13_23,initial4_11_13_29,initial4_11_13_31,initial4_11_13_37,initial4_11_13_41,initial4_11_13_43,initial4_11_13_47,
  initial4_11_13_53,initial4_11_17_19,initial4_11_17_23,initial4_11_17_29,initial4_11_17_31,initial4_11_17_37,initial4_11_17_41,initial4_11_17_43,
  initial4_11_19_23,initial4_11_19_29,initial4_11_19_31,initial4_11_19_37,initial4_11_19_41,initial4_11_23_29,initial4_11_23_31,initial4_11_23_37,
  initial4_11_29_31,initial4_11_29_37,initial4_11_31_37,initial4_13_17_19,initial4_13_17_23,initial4_13_17_29,initial4_13_17_31,initial4_13_17_37,
  initial4_13_17_41,initial4_13_19_23,initial4_13_19_29,initial4_13_19_31,initial4_13_19_37,initial4_13_23_29,initial4_13_23_31,initial4_13_29_31,
  initial4_17_19_23,initial4_17_19_29,initial4_17_19_31,initial4_17_23_29,initial4_19_23_29]
set_option maxHeartbeats 0 in
private theorem lowRows4_anchors : (lowRows4.all (fun row => row.anchor && row.baseLiftsOk && row.lowFuture)) = true := by
  simp only [lowRows4,List.all_cons,List.all_nil,Bool.and_self,
    initial4_7_11_13_sound,initial4_7_11_17_sound,initial4_7_11_19_sound,initial4_7_11_23_sound,initial4_7_11_29_sound,initial4_7_11_31_sound,
    initial4_7_11_37_sound,initial4_7_11_41_sound,initial4_7_11_43_sound,initial4_7_11_47_sound,initial4_7_11_53_sound,initial4_7_11_59_sound,
    initial4_7_11_61_sound,initial4_7_11_67_sound,initial4_7_11_71_sound,initial4_7_11_73_sound,initial4_7_11_79_sound,initial4_7_11_83_sound,
    initial4_7_11_89_sound,initial4_7_11_97_sound,initial4_7_11_101_sound,initial4_7_11_103_sound,initial4_7_11_107_sound,initial4_7_11_109_sound,
    initial4_7_11_113_sound,initial4_7_11_127_sound,initial4_7_13_17_sound,initial4_7_13_19_sound,initial4_7_13_23_sound,initial4_7_13_29_sound,
    initial4_7_13_31_sound,initial4_7_13_37_sound,initial4_7_13_41_sound,initial4_7_13_43_sound,initial4_7_13_47_sound,initial4_7_13_53_sound,
    initial4_7_13_59_sound,initial4_7_13_61_sound,initial4_7_13_67_sound,initial4_7_13_71_sound,initial4_7_13_73_sound,initial4_7_13_79_sound,
    initial4_7_13_83_sound,initial4_7_13_89_sound,initial4_7_13_97_sound,initial4_7_13_101_sound,initial4_7_13_103_sound,initial4_7_17_19_sound,
    initial4_7_17_23_sound,initial4_7_17_29_sound,initial4_7_17_31_sound,initial4_7_17_37_sound,initial4_7_17_41_sound,initial4_7_17_43_sound,
    initial4_7_17_47_sound,initial4_7_17_53_sound,initial4_7_17_59_sound,initial4_7_17_61_sound,initial4_7_17_67_sound,initial4_7_17_71_sound,
    initial4_7_17_73_sound,initial4_7_19_23_sound,initial4_7_19_29_sound,initial4_7_19_31_sound,initial4_7_19_37_sound,initial4_7_19_41_sound,
    initial4_7_19_43_sound,initial4_7_19_47_sound,initial4_7_19_53_sound,initial4_7_19_59_sound,initial4_7_19_61_sound,initial4_7_19_67_sound,
    initial4_7_19_71_sound,initial4_7_23_29_sound,initial4_7_23_31_sound,initial4_7_23_37_sound,initial4_7_23_41_sound,initial4_7_23_43_sound,
    initial4_7_23_47_sound,initial4_7_23_53_sound,initial4_7_23_59_sound,initial4_7_23_61_sound,initial4_7_29_31_sound,initial4_7_29_37_sound,
    initial4_7_29_41_sound,initial4_7_29_43_sound,initial4_7_29_47_sound,initial4_7_29_53_sound,initial4_7_31_37_sound,initial4_7_31_41_sound,
    initial4_7_31_43_sound,initial4_7_31_47_sound,initial4_7_31_53_sound,initial4_7_37_41_sound,initial4_7_37_43_sound,initial4_7_37_47_sound,
    initial4_7_37_53_sound,initial4_7_41_43_sound,initial4_7_41_47_sound,initial4_7_41_53_sound,initial4_7_43_47_sound,initial4_7_43_53_sound,
    initial4_7_47_53_sound,initial4_11_13_17_sound,initial4_11_13_19_sound,initial4_11_13_23_sound,initial4_11_13_29_sound,initial4_11_13_31_sound,
    initial4_11_13_37_sound,initial4_11_13_41_sound,initial4_11_13_43_sound,initial4_11_13_47_sound,initial4_11_13_53_sound,initial4_11_17_19_sound,
    initial4_11_17_23_sound,initial4_11_17_29_sound,initial4_11_17_31_sound,initial4_11_17_37_sound,initial4_11_17_41_sound,initial4_11_17_43_sound,
    initial4_11_19_23_sound,initial4_11_19_29_sound,initial4_11_19_31_sound,initial4_11_19_37_sound,initial4_11_19_41_sound,initial4_11_23_29_sound,
    initial4_11_23_31_sound,initial4_11_23_37_sound,initial4_11_29_31_sound,initial4_11_29_37_sound,initial4_11_31_37_sound,initial4_13_17_19_sound,
    initial4_13_17_23_sound,initial4_13_17_29_sound,initial4_13_17_31_sound,initial4_13_17_37_sound,initial4_13_17_41_sound,initial4_13_19_23_sound,
    initial4_13_19_29_sound,initial4_13_19_31_sound,initial4_13_19_37_sound,initial4_13_23_29_sound,initial4_13_23_31_sound,initial4_13_29_31_sound,
    initial4_17_19_23_sound,initial4_17_19_29_sound,initial4_17_19_31_sound,initial4_17_23_29_sound,initial4_19_23_29_sound]

private def lowFirstPrimes : List ℕ := [7, 11, 13, 17, 19]
private def lowSecondPrimes : List ℕ := [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
private def lowThirdPrimes : List ℕ := [13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]

private def lowPossibleTriples (v : ℕ) : List (ℕ×ℕ×ℕ×ℕ) :=
  lowFirstPrimes.flatMap fun p => lowSecondPrimes.flatMap fun r =>
    (lowThirdPrimes.filter fun t => decide (p < r ∧ r < t) && (List.range 8).any fun i =>
      decide (possible (3^v*p*r) t (i+3) (index 3 v*limitingIndex p*limitingIndex r))).map fun t => (v,p,r,t)

private def coveredLowTriples (rows : List LowTripleSeed) : Finset (ℕ×ℕ×ℕ×ℕ) :=
  (rows.map fun row => (row.valuation,row.first,row.second,row.third)).toFinset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lowCovered4 : (lowPossibleTriples 4).toFinset ⊆ coveredLowTriples lowRows4 := by decide +kernel

private theorem lowRowFor {v p r t slots : ℕ} (valuation : v=4)
    (pPrime : p.Prime) (rPrime : r.Prime) (tPrime : t.Prime)
    (pLo : 7≤p) (pHi : p<20) (rLo : 11≤r) (rHi : r<48) (tLo : 13≤t) (tHi : t<140)
    (afterP : p < r) (afterR : r < t) (enough : 3 ≤ slots) (few : slots ≤ 10)
    (feasible : possible (3^v*p*r) t slots (index 3 v*limitingIndex p*limitingIndex r)) :
    ∃ row : LowTripleSeed, row.valuation=v ∧ row.first=p ∧ row.second=r ∧ row.third=t ∧
      row.anchor=true ∧ row.baseLiftsOk=true ∧ row.lowFuture=true := by
  have pListed : p∈lowFirstPrimes := by
    interval_cases p <;> first | decide | exact ((by decide : ¬ Nat.Prime _) pPrime).elim
  have rListed : r∈lowSecondPrimes := by
    interval_cases r <;> first | decide | exact ((by decide : ¬ Nat.Prime _) rPrime).elim
  have tListed : t∈lowThirdPrimes := by
    interval_cases t <;> first | decide | exact ((by decide : ¬ Nat.Prime _) tPrime).elim
  have projected : (v,p,r,t)∈lowPossibleTriples v := by
    unfold lowPossibleTriples
    refine List.mem_flatMap.mpr ⟨p,pListed,List.mem_flatMap.mpr ⟨r,rListed,List.mem_map.mpr ⟨t,?_,rfl⟩⟩⟩
    apply List.mem_filter.mpr
    refine ⟨tListed,?_⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨afterP,afterR⟩,?_⟩
    apply List.any_eq_true.mpr
    exact ⟨slots-3,List.mem_range.mpr (by omega),by simpa only [show slots-3+3=slots by omega,decide_eq_true_eq] using feasible⟩
  have included := List.mem_toFinset.mpr projected
  have obtainRow (rows : List LowTripleSeed)
      (accepted : rows.all (fun row => row.anchor && row.baseLiftsOk && row.lowFuture) = true)
      (mem : (v,p,r,t)∈coveredLowTriples rows) :
      ∃ row : LowTripleSeed, row.valuation=v ∧ row.first=p ∧ row.second=r ∧ row.third=t ∧
        row.anchor=true ∧ row.baseLiftsOk=true ∧ row.lowFuture=true := by
    unfold coveredLowTriples at mem
    obtain ⟨row,present,hit⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    have checked := List.all_eq_true.mp accepted row present
    cases hit
    exact ⟨row,rfl,rfl,rfl,rfl,by simpa only [Bool.and_eq_true,and_assoc] using checked⟩
  subst v
  exact obtainRow lowRows4 lowRows4_anchors (lowCovered4 included)

end OddWeirdFourNoFiveSeeds

namespace OddWeirdFourNoFiveDensity

open OddWeirdFourNoFiveCoordinates OddWeirdFourNoFiveFloors OddWeirdFourNoFiveIntervals OddWeirdFourNoFiveExtension OddWeirdFourNoFiveSeeds Finset

private theorem remainingValid {pre xs : Coordinates} {q e : ℕ}
    (valid : PrimeCoordinates (pre++(xs++[(q,e)])))
    (lo : ∀ x∈xs,13 ≤ x.1) (positive : ∀ x∈xs,0 < x.2) : Valid (number pre) q xs := by
  have outer := List.pairwise_append.mp valid.2
  have inner := List.pairwise_append.mp outer.2.1
  refine ⟨⟨fun x hx => valid.1 x (by simp [hx]),inner.1⟩,?_⟩
  intro x mem
  have upper := inner.2.2 x mem (q,e) (by simp)
  refine ⟨lo x mem,upper.le,positive x mem,?_⟩
  change ((pre.map fun y : ℕ×ℕ => y.1^y.2).prod).Coprime x.1
  apply Nat.coprime_list_prod_left_iff.mpr
  intro v hv
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
  have ordered := outer.2.2 y hy x (by simp [mem])
  simpa only [pow_one] using Nat.coprime_pow_primes y.2 1 (valid.1 y (by simp [hy]))
    (valid.1 x (by simp [mem])) ordered.ne

end OddWeirdFourNoFiveDensity

namespace OddWeirdFourNoFiveDensity

open OddWeirdFourNoFiveCoordinates OddWeirdFourNoFiveIntervals OddWeirdFourNoFiveExtension OddWeirdFourNoFiveFloors
  OddWeirdFourNoFiveSeeds ArithmeticFunction

private theorem finishFromFourthPrefix {m q e L : ℕ} {xs : Coordinates}
    (mPos : 0 < m) (margin : 0 < L) (repeatPrime : 2 ≤ e)
    (valid : Valid m q xs) (interval : Robust m L) (scale : Scale 3 m L)
    (proper : 3*((2*L+3)*(10*L+16)) ≤ 2*m) (bound : m*number xs*q^e < 10^21) :
    (2*L+3)*(10*L+16) ≤ sumProper (m*number xs) ∧
      OddWeirdFourNoFiveIntervals.central (m*number xs).properDivisors L := by
  have resolved := robustLater mPos margin repeatPrime valid interval scale bound
  have growth := Nat.le_mul_of_pos_right m (number_pos valid.1.1)
  have enough := proper.trans ((Nat.mul_le_mul_left 2 growth).trans resolved.2)
  exact ⟨Nat.le_of_mul_le_mul_left enough (by decide),resolved.1⟩

private theorem finishAfterFourthWidth {m u f q e L : ℕ} {xs : Coordinates}
    (mPos : 0 < m) (margin : 0 < L) (fPos : 0 < f) (repeatPrime : 2 ≤ e)
    (valid : Valid m q ((u,f)::xs)) (interval : Robust m L)
    (width : u*L+2*L ≤ sumProper m) (scale : Scale 3 (m*u^f) L)
    (proper : 3*((2*L+3)*(10*L+16)) ≤ 2*(m*u)) (bound : m*u^f*number xs*q^e < 10^21) :
    (2*L+3)*(10*L+16) ≤ sumProper (m*u^f*number xs) ∧
      OddWeirdFourNoFiveIntervals.central (m*u^f*number xs).properDivisors L := by
  have prime := valid.1.1 (u,f) (by simp)
  obtain ⟨uMin,_,_,coprime⟩ := valid.2 (u,f) (by simp)
  have fourth := robustExtendAtWidth mPos prime uMin coprime margin interval width (e:=f)
  have headPos := Nat.mul_pos mPos (pow_pos prime.pos f)
  have grows := Nat.mul_le_mul_left m (Nat.le_self_pow fPos.ne' u)
  exact finishFromFourthPrefix headPos margin repeatPrime (validAfter valid) fourth scale
    (proper.trans (Nat.mul_le_mul_left 2 grows)) bound

private theorem finishAfterExceptionalFourth {m s u q j L : ℕ} {pre xs : Coordinates}
    (mPos : 0 < m) (margin : 0 < L) (qPrime : q.Prime)
    (mExact : number pre = m) (sExact : divisorSum pre = s)
    (valid : Valid m q ((u,1)::xs)) (interval : Robust m L)
    (width : u*L+2*L ≤ sumProper m) (proper : 3*((2*L+3)*(10*L+16)) ≤ 2*(m*u))
    (checked : exactFuture (m*u) (s*(u+1)) u L = true)
    (fits : TailFits u ((u,1)::(xs++[(q,j+2)])))
    (preValid : PrimeCoordinates (pre++[(u,1)]))
    (wholeValid : PrimeCoordinates (pre++((u,1)::(xs++[(q,j+2)]))))
    (restLen : xs.length ≤ 7)
    (bound : m*u*number xs*q^(j+2) < 10^21)
    (abundant : (m*u*number xs*q^(j+2)).Abundant)
    (primitive : ∀ d ∈ (m*u*number xs*q^(j+2)).properDivisors, d.Deficient) :
    (2*L+3)*(10*L+16) ≤ sumProper (m*u*number xs) ∧
      OddWeirdFourNoFiveIntervals.central (m*u*number xs).properDivisors L := by
  have uPrime := fits.2.2.1
  obtain ⟨uMin,_,_,uCoprime⟩ := valid.2 (u,1) (by simp)
  have headPos := Nat.mul_pos mPos uPrime.pos
  have extension := robustExtendAtWidth mPos uPrime uMin uCoprime margin interval width (e:=1)
  have fourth : Robust (m*u) L := by simpa only [pow_one] using extension
  cases xs with
  | nil =>
    simp only [number,List.map_nil,List.prod_nil,Nat.mul_one]
    exact ⟨Nat.le_of_mul_le_mul_left (proper.trans fourth.2) (by decide),fourth.1⟩
  | cons x xs =>
    rcases x with ⟨w,g⟩
    let tail : Coordinates := (w,g)::(xs++[(q,j+2)])
    have tailFits : TailFits (u+2) tail := fits.2.2.2.2.2
    have wPrime := tailFits.2.2.1
    have gPos := tailFits.2.2.2.2.1
    have tailPrime : TailFits w tail := ⟨le_rfl,tailFits.2⟩
    have repeated : LastRepeated tail := last_repeated_at_end ((w,g)::xs) q j
    have two : 2 ≤ tail.length := by simp [tail]
    have few : tail.length ≤ 9 := by
      simp [tail] at restLen ⊢ <;> omega
    let head : Coordinates := pre++[(u,1)]
    have mHead : number head = m*u := by
      change number (pre++[(u,1)]) = m*u
      rw [number_append,mExact]
      simp [number]
    have sHead : divisorSum head = s*(u+1) := by
      change divisorSum (pre++[(u,1)]) = s*(u+1)
      rw [divisorSum_append,sExact]
      simp [divisorSum,powerSum,Finset.sum_range_succ,Nat.add_comm]
    have eq : number (head++tail) = m*u*w^g*number xs*q^(j+2) := by
      rw [number_append,mHead]
      simp [tail,number_append,number_cons,number,Nat.mul_assoc]
    have exactProduct : number (head++tail) = m*u*number ((w,g)::xs)*q^(j+2) := by
      simpa only [number_cons,Nat.mul_assoc] using eq
    have cap : number (head++tail) < 10^21 := exactProduct.symm ▸ bound
    have whole : PrimeCoordinates (head++tail) := by
      simpa only [head,tail,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using wholeValid
    have rich := numberFullAbundant whole (exactProduct.symm ▸ abundant)
    have past := validAfter valid
    have post : Valid (m*u) q ((w,g)::xs) := by simpa only [pow_one] using past
    have wholeHeadPos := Nat.mul_pos headPos (pow_pos wPrime.pos g)
    have basePos := Nat.mul_pos wholeHeadPos (number_pos (validAfter post).1.1)
    have wDvd : m*u*w ∣ m*u*w^g := by
      simpa only [pow_one] using mul_dvd_mul_left (m*u) (pow_dvd_pow w gPos)
    have baseDvd := wDvd.trans (dvd_mul_right (m*u*w^g) (number xs))
    have lastPower : 1 < q^(j+2) := qPrime.one_lt.trans_le (Nat.le_self_pow (by omega) q)
    have wStrict := (Nat.le_of_dvd basePos baseDvd).trans_lt (lt_mul_of_one_lt_right basePos lastPower)
    have baseEq : m*u*number ((w,g)::xs)*q^(j+2) = m*u*w^g*number xs*q^(j+2) := by
      simp only [number_cons,Nat.mul_assoc]
    rw [baseEq] at primitive bound
    have sigmaEq : sigma 1 (m*u) = s*(u+1) := by
      rw [← sHead,← mHead,divisorSum_eq preValid,sigma_one_apply]
    have fullDvd := baseDvd.trans (dvd_mul_right _ (q^(j+2)))
    have deficient : s*(u+1) < 2*(m*u) := by
      simpa only [sigmaEq] using properPrefixSigma ((dvd_mul_right (m*u) w).trans fullDvd)
        ((Nat.le_mul_of_pos_right _ wPrime.pos).trans_lt wStrict) primitive
    have nextDeficient : s*(u+1)*(w+1) < 2*(m*u*w) := by
      simpa only [sigmaEq] using properNextSigma wPrime (post.2 (w,g) (by simp)).2.2.2
        fullDvd wStrict primitive
    obtain ⟨overlap,scale,enough⟩ := exactFuture_sound mHead sHead headPos uPrime.pos margin deficient
      nextDeficient tailFits.1 wPrime two few tailPrime repeated cap rich checked
    have sumEq : sumProper (m*u) = s*(u+1)-m*u := by
      rw [sumProper,← sigmaEq,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
      omega
    simpa only [number_cons,Nat.mul_assoc] using
      finishWithExactWidth headPos (by omega) (by omega : 2 ≤ j+2) gPos post fourth
        (sumEq.symm ▸ overlap) scale enough bound

end OddWeirdFourNoFiveDensity

namespace OddWeirdFourNoFiveDensity

open OddWeirdFourNoFiveCoordinates OddWeirdFourNoFiveFloors OddWeirdFourNoFiveIntervals OddWeirdFourNoFiveExtension
  OddWeirdFourNoFiveSeeds ArithmeticFunction Finset

private theorem sizeBeforeLast {m q j : ℕ} (mPos : 0 < m) (prime : q.Prime) : m < m*q^(j+2) :=
  lt_mul_of_one_lt_right mPos (prime.one_lt.trans_le (Nat.le_self_pow (by omega) q))

private theorem cubeBeforeEnd {u f : ℕ} {tail : Coordinates}
    (fits : TailFits u ((u,f)::tail)) (repeated : LastRepeated ((u,f)::tail))
    (slots : 2 ≤ ((u,f)::tail).length) (positive : 0 < u) :
    u^3 ≤ number ((u,f)::tail) := by
  have first := advance_ge u 32
  have second : u ≤ advance 32 (advance 32 u+1) := first.trans ((Nat.le_succ _).trans (advance_ge _ _))
  have powers : u^3 ≤ minimum u 2 := by
    simpa only [minimum,show u^3 = u*u^2 by ring] using Nat.mul_le_mul first (Nat.pow_le_pow_left second 2)
  exact powers.trans ((minimum_mono_length positive slots).trans (minimum_le fits repeated))

private theorem factorizedFourNoFiveCenter {v p a r c t d u f q j : ℕ} {zs : Coordinates}
    (valuation : v=4)
    (fits : TailFits 7 ((p,a)::(r,c)::(t,d)::(u,f)::(zs++[(q,j+2)])))
    (valid : PrimeCoordinates ((3,v)::(p,a)::(r,c)::(t,d)::(u,f)::(zs++[(q,j+2)])))
    (prime : q.Prime)
    (cap : (base p r v a c*t^d)*u^f*number zs*q^(j+2) < 10^21)
    (abundant : ((base p r v a c*t^d)*u^f*number zs*q^(j+2)).Abundant)
    (primitive : ∀ e ∈ ((base p r v a c*t^d)*u^f*number zs*q^(j+2)).properDivisors, e.Deficient) :
    ∃ L, 1 ≤ L ∧ L ≤ 147 ∧ (2*L+3)*(10*L+16) ≤ sumProper ((base p r v a c*t^d)*u^f*number zs) ∧
      central ((base p r v a c*t^d)*u^f*number zs).properDivisors L := by
  let suffix : Coordinates := zs++[(q,j+2)]
  let fourth : Coordinates := (u,f)::suffix
  let third : Coordinates := (t,d)::fourth
  let second : Coordinates := (r,c)::third
  let tail : Coordinates := (p,a)::second
  let whole : Coordinates := (3,v)::tail
  let pre : Coordinates := [(3,v),(p,a),(r,c),(t,d)]
  let m := base p r v a c*t^d
  have mEq : number pre = m := by simp [pre,m,base,number,Nat.mul_assoc]
  have wholeEq : number whole = m*u^f*number zs*q^(j+2) := by
    change number (pre++fourth) = _
    rw [number_append,mEq]
    simp [fourth,suffix,number_cons,number_append,number,Nat.mul_assoc]
  have wholeValid : PrimeCoordinates whole := valid
  have concatenation : PrimeCoordinates (pre++fourth) := valid
  have preValid : PrimeCoordinates pre :=
    ⟨fun x hx => concatenation.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp concatenation.2).1⟩
  have size : number whole < 10^21 := by simpa only [wholeEq] using cap
  have rich := numberFullAbundant wholeValid (by simpa only [wholeEq] using abundant)
  have vLo : 3 ≤ v := by omega
  have pf : TailFits 7 tail := fits
  have rf : TailFits (p+2) second := pf.2.2.2.2.2
  have tf : TailFits (r+2) third := rf.2.2.2.2.2
  have uf : TailFits (t+2) fourth := tf.2.2.2.2.2
  have pPrime := pf.2.2.1
  have rPrime := rf.2.2.1
  have tPrime := tf.2.2.1
  have uPrime := uf.2.2.1
  have pLo : 7 ≤ p := pf.1
  have pBefore : p < r := by have := rf.1; omega
  have rBefore : r < t := by have := tf.1; omega
  have rLo : 11 ≤ r := by
    have lower : 9 ≤ r := by have := rf.1; omega
    by_contra! h
    interval_cases r <;> exact ((by decide : ¬ Nat.Prime _) rPrime).elim
  have tLo : 13 ≤ t := by have := tf.1; omega
  have uLo : 13 ≤ u := by have := uf.1; omega
  have ap := pf.2.2.2.2.1
  have cp := rf.2.2.2.2.1
  have dp := tf.2.2.2.2.1
  have fp := uf.2.2.2.2.1
  have repTail : LastRepeated tail := last_repeated_at_end ([(p,a),(r,c),(t,d),(u,f)]++zs) q j
  have repSecond : LastRepeated second := last_repeated_at_end ([(r,c),(t,d),(u,f)]++zs) q j
  have repThird : LastRepeated third := last_repeated_at_end ([(t,d),(u,f)]++zs) q j
  have repFourth : LastRepeated fourth := last_repeated_at_end ([(u,f)]++zs) q j
  have len : tail.length ≤ 12 := by
    by_contra! h
    have min := (minimum_mono_length (p:=7) (by decide) (show 13 ≤ tail.length by omega)).trans (minimum_le pf repTail)
    have floor : 10^21 ≤ 27*minimum 7 13 := by decide +kernel
    have power : 27 ≤ 3^v := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) vLo
    exact size.not_ge (floor.trans (Nat.mul_le_mul power min))
  have enoughP : 5 ≤ tail.length := by simp [tail,second,third,fourth,suffix]
  have enoughR : 4 ≤ second.length := by simp [second,third,fourth,suffix]
  have enoughT : 3 ≤ third.length := by simp [third,fourth,suffix]
  have enoughU : 2 ≤ fourth.length := by simp [fourth,suffix]
  have fewR : second.length ≤ 11 := by change second.length+1 ≤ 12 at len; omega
  have fewT : third.length ≤ 10 := by change third.length+1 ≤ 11 at fewR; omega
  have fewU : fourth.length ≤ 9 := by change fourth.length+1 ≤ 10 at fewT; omega
  have pHi := lowFirstPrime vLo enoughP len pf repTail size rich
  have rHi := lowSecondPrime vLo pPrime pLo ap enoughR fewR rf repSecond size rich
  obtain ⟨tHi,possible⟩ := lowThirdPrimeScope vLo pPrime rPrime pLo rLo ap cp enoughT fewT tf repThird size rich
  obtain ⟨row,vEq,pEq,rEq,tEq,anchor,lifts,future⟩ :=
    lowRowFor valuation pPrime rPrime tPrime pLo pHi rLo rHi tLo tHi pBefore rBefore enoughT fewT possible
  have pRow : row.first.Prime := pEq.symm ▸ pPrime
  have rRow : row.second.Prime := rEq.symm ▸ rPrime
  have tRow : row.third.Prime := tEq.symm ▸ tPrime
  have pFloor : 7 ≤ row.first := pEq.symm ▸ pLo
  have firstOrder : row.first < row.second := by simpa only [pEq,rEq] using pBefore
  have secondOrder : row.second < row.third := by simpa only [rEq,tEq] using rBefore
  obtain ⟨margin,limit,_⟩ := LowTripleSeed.anchor_sound (row:=row) pRow rRow tRow (by omega) firstOrder secondOrder anchor
  have initial := LowTripleSeed.extendScaled (row:=row) pRow rRow tRow (vEq.symm ▸ vLo) pFloor
    firstOrder secondOrder ap cp dp anchor lifts
  have rowSize : row.size a c d = m := by simp only [LowTripleSeed.size,vEq,pEq,rEq,tEq,m]
  have mPos : 0 < m := mEq ▸ number_pos preValid.1
  have tailValid : Valid m q ((u,f)::zs) := by
    have member (x : ℕ×ℕ) (hx : x∈(u,f)::zs) : x∈fourth := List.mem_append_left _ hx
    have result := remainingValid (pre:=pre) (xs:=(u,f)::zs) valid
      (fun x hx => (show 13 ≤ t+2 by omega).trans (lowerForTail uf x (member x hx)))
      (fun x hx => exponentsPositive uf x (member x hx))
    simpa only [mEq] using result
  have uFits : TailFits u fourth := ⟨le_rfl,uf.2⟩
  have cube : m*u^3 < 10^21 := by
    have le := Nat.mul_le_mul_left m (cubeBeforeEnd uFits repFourth enoughU uPrime.pos)
    rw [← mEq,← number_append] at le
    simpa only [mEq] using le.trans_lt size
  have remainingPos : 0 < number zs := number_pos (validAfter tailValid).1.1
  have mulPos : 0 < m*u^f*number zs := Nat.mul_pos (Nat.mul_pos mPos (pow_pos uPrime.pos _)) remainingPos
  have pDvd : m*u ∣ m*u^f := by
    simpa only [pow_one] using mul_dvd_mul_left m (pow_dvd_pow u fp)
  have bDvd := pDvd.trans (dvd_mul_right (m*u^f) (number zs))
  have prefixSmall := (Nat.le_of_dvd mulPos bDvd).trans_lt (sizeBeforeLast mulPos prime (j:=j))
  have sig : sigma 1 m = divisorSum pre := by rw [← mEq,divisorSum_eq preValid,sigma_one_apply]
  have mSmall : m < m*u^f*number zs*q^(j+2) :=
    (Nat.le_mul_of_pos_right m uPrime.pos).trans_lt prefixSmall
  have mDvd : m ∣ m*u^f*number zs*q^(j+2) :=
    (dvd_mul_right m (u^f)).trans ((dvd_mul_right (m*u^f) (number zs)).trans (dvd_mul_right _ _))
  have deficient : divisorSum pre < 2*m := by
    simpa only [sig] using properPrefixSigma mDvd mSmall primitive
  have nextDeficient : divisorSum pre*(u+1) < 2*(m*u) := by
    simpa only [sig] using properNextSigma uPrime (tailValid.2 (u,f) (by simp)).2.2.2
      (bDvd.trans (dvd_mul_right _ _)) prefixSmall primitive
  have sumExact : sumProper (row.size a c d) = divisorSum pre-row.size a c d := by
    rw [rowSize,← sig,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,sumProper]
    omega
  have atBase (aa : a=1) (cc : c=1) (dd : d=1) : divisorSum pre = row.initialSigma := by
    simp [pre,aa,cc,dd,LowTripleSeed.initialSigma,vEq,pEq,rEq,tEq,divisorSum,powerSum,Finset.sum_range_succ,
      Nat.add_comm,Nat.mul_assoc]
  have ratio : ((divisorSum pre : ℕ):ℚ)/number pre ≤ row.maxIndex := by
    rw [← coordinate_index_eq]
    simp only [pre,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,← mul_assoc,
      LowTripleSeed.maxIndex,vEq,pEq,rEq,tEq]
    have iP := index_le_limitingIndex (p:=p) (e:=a) pPrime.one_lt
    have iR := index_le_limitingIndex (p:=r) (e:=c) rPrime.one_lt
    have iT := index_le_limitingIndex (p:=t) (e:=d) tPrime.one_lt
    have pBound := mul_le_mul_of_nonneg_left iP (index_nonneg 3 v)
    have rBound := mul_le_mul pBound iR (index_nonneg r c)
      (mul_nonneg (index_nonneg 3 v) (limitingIndex_nonneg pPrime.one_lt))
    exact mul_le_mul rBound iT (index_nonneg t d)
      (mul_nonneg (mul_nonneg (index_nonneg 3 v) (limitingIndex_nonneg pPrime.one_lt))
        (limitingIndex_nonneg rPrime.one_lt))
  have finished : (2*row.margin+3)*(10*row.margin+16) ≤ sumProper (m*u^f*number zs) ∧
      central (m*u^f*number zs).properDivisors row.margin := by
    simp only [LowTripleSeed.lowFuture,Bool.or_eq_true] at future
    rcases future with uniform | audit
    · have uniformFuture : row.futureOk = true := by
        simp only [LowTripleSeed.futureOk,Bool.or_eq_true]
        exact Or.inl uniform
      obtain ⟨width,scale,proper⟩ := LowTripleSeed.futureOk_sound (row:=row) pRow.pos rRow.pos tRow.pos pFloor
        (rEq.symm ▸ pLo.trans pBefore.le) (tEq.symm ▸ pLo.trans (pBefore.trans rBefore).le)
        ap cp dp (by omega) uLo (tEq.symm ▸ uf.1) uPrime (mEq.trans rowSize.symm) rfl ratio sumExact atBase
        (rowSize.symm ▸ deficient) (rowSize.symm ▸ nextDeficient)
        enoughU fewU uFits repFourth size rich (rowSize.symm ▸ cube) initial.2 uniformFuture
      rw [rowSize] at initial width scale proper
      have finished := finishWithExactWidth mPos margin (show 2 ≤ j+2 by omega) fp tailValid initial width scale
        (by simpa only [LowTripleSeed.targetSum,Nat.mul_assoc] using proper) cap
      exact finished
    · have sigmaVal : divisorSum pre = row.sigmaValue a c d := by
        simp [pre,LowTripleSeed.sigmaValue,vEq,pEq,rEq,tEq,divisorSum,Nat.mul_assoc]
      obtain ⟨width,proper,next⟩ := LowTripleSeed.fourthCells_sound (row:=row) (vEq.symm ▸ vLo)
        pFloor (rEq.symm ▸ rLo) (tEq.symm ▸ tLo) ap cp dp fp (by omega) limit (rowSize.symm ▸ mPos)
        uLo (tEq.symm ▸ uf.1) uPrime (mEq.trans rowSize.symm) rfl sigmaVal sumExact
        (rowSize.symm ▸ deficient) (rowSize.symm ▸ nextDeficient) enoughU fewU uFits repFourth size rich
        (rowSize.symm ▸ cube) initial.2 audit
      rw [rowSize] at initial width proper next
      rcases next with scale | ⟨rfl,extra⟩
      · exact finishAfterFourthWidth mPos (by omega) fp (by omega : 2 ≤ j+2) tailValid initial width scale
          (by simpa only [LowTripleSeed.targetSum] using proper) cap
      · have bulk : PrimeCoordinates ((pre++[(u,1)])++suffix) := by
          simpa only [List.append_assoc,List.singleton_append,fourth] using concatenation
        have front : PrimeCoordinates (pre++[(u,1)]) :=
          ⟨fun x hx => bulk.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp bulk.2).1⟩
        have zsLen : zs.length≤7 := by
          simp only [fourth,suffix,List.length_cons,List.length_append,List.length_singleton] at fewU
          omega
        have workDone := finishAfterExceptionalFourth mPos (by omega) prime mEq rfl tailValid initial width
          (by simpa only [LowTripleSeed.targetSum] using proper) extra uFits front concatenation zsLen
          (by simpa only [pow_one] using cap) (by simpa only [pow_one] using abundant)
          (by simpa only [pow_one] using primitive)
        simpa only [pow_one] using workDone
  exact ⟨row.margin,margin,limit,finished⟩

theorem canonicalFourNoFiveCenter {b q j : ℕ} (valuation : b.factorization 3=4)
    (noFive : ¬5∣b) (prime : q.Prime) (largest : ∀ p∈b.primeFactors,p<q) (cap : b*q^(j+2) < 10^21)
    (odd : Odd (b*q^(j+2))) (abundant : (b*q^(j+2)).Abundant)
    (primitive : ∀ e ∈ (b*q^(j+2)).properDivisors, e.Deficient) (count : 5 < (b*q^(j+2)).primeFactors.card) :
    ∃ L, 1 ≤ L ∧ L ≤ 147 ∧ (2*L+3)*(10*L+16) ≤ sumProper b ∧ central b.properDivisors L := by
  have oddB : Odd b := odd.of_dvd_nat (dvd_mul_right _ _)
  have positiveVal : 1 ≤ b.factorization 3 := by omega
  have three := (Nat.prime_three.dvd_iff_one_le_factorization oddB.pos.ne').mpr positiveVal
  obtain ⟨ys,coords,enough,fits,valid⟩ := OddWeirdFourNoFiveArithmetic.noFiveBase three noFive prime largest
    (show 2 ≤ j+2 by omega) odd count
  cases ys with
  | nil => simp at enough
  | cons p ys =>
    cases ys with
    | nil => simp at enough
    | cons r ys =>
      cases ys with
      | nil => simp at enough
      | cons t ys =>
        cases ys with
        | nil => simp at enough
        | cons u zs =>
          rcases p with ⟨p,a⟩
          rcases r with ⟨r,c⟩
          rcases t with ⟨t,d⟩
          rcases u with ⟨u,f⟩
          have eq : (base p r (b.factorization 3) a c*t^d)*u^f*number zs = b := by
            simpa [coords,base,number,Nat.mul_assoc] using primeCoordinates_prod oddB.pos.ne'
          have result := factorizedFourNoFiveCenter (j:=j) (q:=q) (zs:=zs) valuation
            (by simpa only [List.cons_append] using fits) (by simpa only [List.cons_append] using valid) prime
            (by simpa only [eq] using cap) (by simpa only [eq] using abundant) (by simpa only [eq] using primitive)
          simpa only [eq] using result

end OddWeirdFourNoFiveDensity



namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Finset ArithmeticFunction OddWeirdFourNoFiveExtension

private def TinyFour (allowed : ℕ → Prop) : Prop :=
  ∀ b q j : ℕ, b.factorization 3=4 → ¬5∣b → 1<b → q.Prime → b.Coprime q →
    (∀ p∈b.primeFactors,p<q) →
    let n := b*q^(j+2)
    n<10^21 → Odd n → 5<n.primeFactors.card → allowed n.primeFactors.card →
    let P := ∑ d∈b.properDivisors,(d:ℤ)
    let E := (sigma 1 n:ℤ)-2*(n:ℤ)
    0<(b:ℤ)-P → (q:ℤ)=2*P/((b:ℤ)-P)+2 → 0<E → E<147 →
    (¬ ∃ S⊆b.divisors,∑ d∈S,(d:ℤ)=E) → False

def H1 : Prop := TinyFour (fun count => count≤7)
def H2 : Prop := TinyFour (fun count => count=8)
def H3 : Prop := TinyFour (fun count => count=9)
def H4 : Prop := TinyFour (fun count => 10≤count)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro low eight nine high b q j value noFive base prime qLower coprime largest
  dsimp only
  intro bound odd abundant primitive three count deficiency rem primeEq stepLo stepHi noSubset gcdDivides excessPositive interval
  obtain ⟨L,lo,hi,wide,cover⟩ := OddWeirdFourNoFiveDensity.canonicalFourNoFiveCenter
    value noFive prime largest bound odd abundant primitive count
  have small : (sigma 1 (b*q^(j+2)):ℤ)-2*((b*q^(j+2):ℕ):ℤ)<147 :=
    (excessAtMargin lo cover wide interval).1.trans_le (by exact_mod_cast hi)
  by_cases near : (b*q^(j+2)).primeFactors.card≤7
  · exact (low b q j value noFive base prime coprime largest bound odd count near deficiency primeEq excessPositive small noSubset).elim
  by_cases atEight : (b*q^(j+2)).primeFactors.card=8
  · exact (eight b q j value noFive base prime coprime largest bound odd count atEight deficiency primeEq excessPositive small noSubset).elim
  by_cases atNine : (b*q^(j+2)).primeFactors.card=9
  · exact (nine b q j value noFive base prime coprime largest bound odd count atNine deficiency primeEq excessPositive small noSubset).elim
  exact (high b q j value noFive base prime coprime largest bound odd count (by omega) deficiency primeEq excessPositive small noSubset).elim

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
