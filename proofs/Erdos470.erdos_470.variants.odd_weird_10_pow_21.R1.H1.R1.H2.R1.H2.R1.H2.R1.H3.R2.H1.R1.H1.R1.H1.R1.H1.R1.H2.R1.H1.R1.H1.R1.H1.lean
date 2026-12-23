import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
For three-adic valuation 8, exact prime floors and final-prime arithmetic
rule out a positive excess smaller than 147 in the selected count range.

Research by Maurizio Parton with Codex. Uses the coordinate lemmas from #15985
and the arithmetic criterion of the direct ancestors.
-/

namespace OddWeirdNoFiveCertificateCoordinates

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


end OddWeirdNoFiveCertificateCoordinates

namespace OddWeirdNoFiveCertificateCoordinates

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

end OddWeirdNoFiveCertificateCoordinates


/-
Exception classification for the valuation-15 odd primitive-abundant slice.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The sound search calculus is adapted from the verified OddWeirdNoFiveCertificateCoordinates.Core
module (itself extending H4, PR #149992). Here the rejected predicate excludes
the listed cofactor values, and a new terminal rule recognizes those values.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdNoFiveCertificateCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdNoFiveCertificateCoordinates

namespace OddWeirdNoFiveCertificateCoordinates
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

end OddWeirdNoFiveCertificateCoordinates

namespace OddWeirdNoFiveCertificateCoordinates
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

end OddWeirdNoFiveCertificateCoordinates






namespace OddWeirdNoFiveCertificateTerminal

private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => powerSum p e + p^(e+1)

theorem powerSum_succ_mul (p e : ℕ) : powerSum p (e+1) = p*powerSum p e+1 := by
  induction e with
  | zero => simp [powerSum,Nat.add_comm]
  | succ e ih =>
    calc
      powerSum p (e+1+1) = powerSum p (e+1)+p^(e+1+1) := rfl
      _ = p*powerSum p e+1+p^(e+1)*p := by rw [ih,pow_succ]
      _ = p*(powerSum p e+p^(e+1))+1 := by ring
      _ = p*powerSum p (e+1)+1 := rfl

private def Tiny (cap b s q e : ℕ) : Prop :=
  b*q^e < cap ∧ 2*(b*q^e) < s*powerSum q e ∧ s*powerSum q e < 2*(b*q^e)+147

private theorem large_excess_mono {b s q e d : ℕ} (positive : 0 < q) (order : e ≤ d)
    (large : 2*(b*q^e)+147 ≤ s*powerSum q e) : 2*(b*q^d)+147 ≤ s*powerSum q d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le order
  clear order
  induction k with
  | zero => simpa using large
  | succ k ih =>
    have exp : e+(k+1) = e+k+1 := by omega
    rw [exp,pow_succ,powerSum_succ_mul]
    have scaled := Nat.mul_le_mul_right q ih
    have bound : 147 ≤ 147*q := Nat.le_mul_of_pos_right _ positive
    calc
      2*(b*(q^(e+k)*q))+147 ≤ (2*(b*q^(e+k))+147)*q := by
        simp only [add_mul,Nat.mul_assoc]
        exact Nat.add_le_add_left bound _
      _ ≤ s*powerSum q (e+k)*q := scaled
      _ ≤ s*(q*powerSum q (e+k)+1) := by
        rw [mul_add,mul_one]
        simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
          (Nat.le_add_right (s*powerSum q (e+k)*q) s)

/-- Start at exponent two. Stop as soon as the size cap fails or the excess is positive. -/
private def checkPowers (cap b s q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, e =>
      if cap ≤ b*q^e then true
      else if 2*(b*q^e) < s*powerSum q e then decide (2*(b*q^e)+147 ≤ s*powerSum q e)
      else checkPowers cap b s q fuel (e+1)

theorem checkPowers_sound {cap b s q fuel e : ℕ} (positive : 0 < q)
    (check : checkPowers cap b s q fuel e = true) : ∀ d ≥ e, ¬ Tiny cap b s q d := by
  induction fuel generalizing e with
  | zero => simp [checkPowers] at check
  | succ fuel ih =>
    intro d later tiny
    by_cases capEx : cap ≤ b*q^e
    · have large := capEx.trans (Nat.mul_le_mul_left b (Nat.pow_le_pow_right positive later))
      exact (not_lt_of_ge large) tiny.1
    · by_cases goes : 2*(b*q^e) < s*powerSum q e
      · have large : 2*(b*q^e)+147 ≤ s*powerSum q e := by simpa [checkPowers,capEx,goes] using check
        exact (not_lt_of_ge (large_excess_mono positive later large)) tiny.2.2
      · have step : checkPowers cap b s q fuel (e+1) = true := by simpa [checkPowers,capEx,goes] using check
        by_cases same : d=e
        · subst d
          exact goes tiny.2.1
        · exact ih step d (by omega) tiny

private def lastPrime (b s : ℕ) : ℕ := 2*(s-b)/(2*b-s)+2

theorem lastPrime_eq {b s q : ℕ} (low : b ≤ s) (high : s ≤ 2*b)
    (given : (q:ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2) : q = lastPrime b s := by
  have converted : (lastPrime b s : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 := by
    unfold lastPrime
    push_cast [Nat.cast_sub low,Nat.cast_sub high]
    rfl
  exact_mod_cast given.trans converted.symm

/-- Advance the current number and its divisor sum by one exponent. -/
private def checkPowersRec (cap q s : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, n, t =>
      if cap ≤ n then true
      else if 2*n < t then decide (2*n+147 ≤ t)
      else checkPowersRec cap q s fuel (n*q) (t*q+s)

private theorem checkPowersRec_eq (cap b s q fuel e : ℕ) :
    checkPowersRec cap q s fuel (b*q^e) (s*powerSum q e) = checkPowers cap b s q fuel e := by
  induction fuel generalizing e with
  | zero => rfl
  | succ fuel ih =>
    have nextN : b*q^e*q = b*q^(e+1) := by rw [pow_succ,Nat.mul_assoc]
    have nextSum : s*powerSum q e*q+s = s*powerSum q (e+1) := by
      rw [powerSum_succ_mul]
      ring
    simp only [checkPowersRec,checkPowers,nextN,nextSum,ih]

private def checkTerminal (cap b s p : ℕ) : Bool :=
  let q := lastPrime b s
  decide (q < p) || checkPowersRec cap q s 44 (b*q^2) (s*powerSum q 2)

theorem checkTerminal_sound {cap b s p q e : ℕ} (check : checkTerminal cap b s p = true)
    (low : b ≤ s) (high : s ≤ 2*b) (qEq : (q:ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2)
    (lowerPrime : p ≤ q) (exponent : 2 ≤ e) : ¬ Tiny cap b s q e := by
  have eq := lastPrime_eq low high qEq
  unfold checkTerminal at check
  rw [← eq] at check
  simp only [checkPowersRec_eq,Bool.or_eq_true,decide_eq_true_eq] at check
  rcases check with tooSmall | powers
  · exact (not_lt_of_ge lowerPrime tooSmall).elim
  · have positive : 0 < q := by
      rw [eq,lastPrime]
      exact Nat.zero_lt_succ _
    exact checkPowers_sound positive powers e exponent

end OddWeirdNoFiveCertificateTerminal

namespace OddWeirdNoFiveCertificateArithmetic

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

end OddWeirdNoFiveCertificateArithmetic

namespace OddWeirdNoFiveCertificateFloors

open OddWeirdNoFiveCertificateCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdNoFiveCertificateArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdNoFiveCertificateArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdNoFiveCertificateFloors

namespace OddWeirdNoFiveCertificateFloors

open OddWeirdNoFiveCertificateCoordinates

private def numerator : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; q * numerator (q+1) r

private def denominator : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; (q-1) * denominator (q+1) r

theorem denominator_pos {p : ℕ} (pPos : 1<p) (r : ℕ) : 0<denominator p r := by
  induction r generalizing p with
  | zero => simp [denominator]
  | succ r ih =>
    have lower := advance_ge p 32
    exact Nat.mul_pos (by omega) (ih (by omega))

theorem ceiling_eq {p : ℕ} (pPos : 1<p) (r : ℕ) :
    ceiling p r = (numerator p r : ℚ) / denominator p r := by
  induction r generalizing p with
  | zero => simp [ceiling,numerator,denominator]
  | succ r ih =>
    have lower := advance_ge p 32
    simp only [ceiling,numerator,denominator]
    rw [ih (by omega), limitingIndex, div_mul_div_comm]
    push_cast [Nat.cast_sub (show 1 ≤ advance 32 p by omega)] <;> rfl

end OddWeirdNoFiveCertificateFloors

namespace OddWeirdNoFiveCertificateFloors

private def encodedAdvances : ℕ := 3191625899939981136322454631748419334970917974506736574612983370178193977180316812787976688361892203146826282547449566601237215519168548374386683986351410594246259041121277553776543614676147861983572849396882957225696403213078033900601724017588416118087027517633111768191950734066320479457603099103851293676033297127083704932050177099802495045704163485761763530689597527492571039449919010766292961213442506238901305382749968191918150216368681407441160353745903501121333304440922561516675446816816340987786730079781180766964051102891873232044308343197117818737724411904283879287784282348372704147310924898002130280660216044620948028370320944927170764284921758026975504426010964334919836093549803816800716531037651880919521199481947762079018442382984163559382449317971546686795680806606428611315329915833458761406074432668596550864685543662426377033924760229771272852677240689761123636706199990503145825684750324642252531871762161692943033346688180245916746927623476475798360689874775086762598150635357794252980780728464747741668622827104147474666806212222535700624144631309950898997052824903437944370757470172802943932193612781031804565991559021350898103088121474206549514838227124359365079418430352575673032762014869985921921435158173540578157847318414599326319831566840541138818358987531435208764160557243893568432748560648733536231330542902921304017647770750550935048655787982039293862675053401083272952212467721132966399142165839252874688241656038780232145835483835555884030312328496915496788277591286968855450297186788870957225188263908663855268119592359019536436894758291327802631678557987586903350854065089027466882006639617364450450038471548389601535327409089085956217628639482327957473119021120226339051702972138093564257192972813700722784176915414096961320971856797608432835468445089428283676195502871178353955178391364100130591232549176684680747986529006278912770429618405340817970907196346367770820679272711332359516871679731404343398543020420372881850172609919125705991267982040246152488447235809729234441984568282197709326325245057792603681629111078023457221366579960091297371520731497362572140565008431817190879448281923218454861994318379920707062658787611324717625453955606795881526006623170764896070833153499092386555780282576003788358354130478817295290077791903899733564144501186777822775874311737682711752467251979011724055525121318046672217823458788119585782085484285733663049957682401471491878177901719302236821414108704703136061888870929746091154493018935504335702359275662892903556217272445469456011320285679791990695068251062492956821815628917585976830916156630569826988996034376833897290139013583779254605085550299226133625675010192011094047968016689340279763218129277334974264078249733827801751985163962075761622913979256079766459183446695020730676708174822123921655997166937905205707997100022919895533306833391941382717557095952686906663386539523901990743705227517833372735952518943312076177625014010432364590603918333941628919719170855935655385045358218291038988959118784896024102902242133346570130982742449637442067858455281772728083564501966378679617505148086494935408403269004230805247236301980564419246719060268749797349868210980116197477524876738336554782402778529049099351234365311139526068582580985116312358916565990947915065959096133117532227666375531650156660741940002698049355997566684093244777297777735898213442696576979619575130536800323461138970841090

private def tableAdvance (p : ℕ) : ℕ := (encodedAdvances >>> (11*p)) % 2048

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tableChecked :
    (List.range 1024).all (fun p => decide (tableAdvance p = advance 32 p)) = true := by decide +kernel

private def cachedAdvance (p : ℕ) : ℕ :=
  if p < 1024 then tableAdvance p else advance 32 p

private theorem cachedAdvance_eq (p : ℕ) : cachedAdvance p = advance 32 p := by
  unfold cachedAdvance
  split
  · rename_i small
    exact decide_eq_true_eq.mp (List.all_eq_true.mp tableChecked p (List.mem_range.mpr small))
  · rfl

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdNoFiveCertificateArithmetic.primeTest p = true := by
  change (if OddWeirdNoFiveCertificateArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdNoFiveCertificateArithmetic.primeTest p = true
  by_cases test : OddWeirdNoFiveCertificateArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdNoFiveCertificateArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdNoFiveCertificateArithmetic.primeTest_true]
  · exact OddWeirdNoFiveCertificateArithmetic.primeTest_true p

private def cachedMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, 1 => (cachedAdvance p)^2
  | p, r+2 => let q := cachedAdvance p; q*cachedMinimum (q+1) (r+1)

private def cachedNumerator : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := cachedAdvance p; q*cachedNumerator (q+1) r

private def cachedDenominator : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := cachedAdvance p; (q-1)*cachedDenominator (q+1) r

theorem cachedMinimum_eq (p r : ℕ) : cachedMinimum p r = minimum p r := by
  induction r using Nat.twoStepInduction generalizing p with
  | zero => rfl
  | one => simp [cachedMinimum,minimum,cachedAdvance_eq]
  | more r _ ih => simp only [cachedMinimum,minimum,cachedAdvance_eq,ih]

theorem cachedNumerator_eq (p r : ℕ) : cachedNumerator p r = numerator p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [cachedNumerator,numerator,cachedAdvance_eq,ih]

theorem cachedDenominator_eq (p r : ℕ) : cachedDenominator p r = denominator p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [cachedDenominator,denominator,cachedAdvance_eq,ih]

end OddWeirdNoFiveCertificateFloors

namespace OddWeirdNoFiveCertificateArithmetic

open OddWeirdNoFiveCertificateCoordinates OddWeirdNoFiveCertificateFloors

private def Candidate (b s q e : ℕ) : Prop :=
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdNoFiveCertificateTerminal.Tiny (10^21) b s q e

/-- The first `r` remaining factors belong to the base. The last factor is repeated. -/
private def Search (n s p r : ℕ) : Prop :=
  ∀ xs : Coordinates, xs.length = r → ∀ q e : ℕ, 2 ≤ e →
    TailFits p (xs ++ [(q,e)]) → ¬ Candidate (n*number xs) (s*divisorSum xs) q e

private def Power (n s p e r : ℕ) : Prop :=
  ∀ a, e ≤ a → Search (n*p^a) (s*powerSum p a) (p+2) r

private theorem last_repeated (xs : Coordinates) {q e : ℕ} (rep : 2 ≤ e) :
    LastRepeated (xs ++ [(q,e)]) := by
  induction xs with
  | nil => simpa [LastRepeated] using rep
  | cons x xs ih =>
    cases xs with
    | nil => simpa [LastRepeated] using rep
    | cons y ys => simpa [LastRepeated] using ih

private theorem samePowerSum (q e : ℕ) : OddWeirdNoFiveCertificateTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdNoFiveCertificateTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdNoFiveCertificateTerminal.powerSum q e := by
  rw [divisorSum_append,samePowerSum]
  simp [divisorSum]

theorem close_size {n s p r : ℕ} (bound : 10^21 ≤ n*minimum p (r+1)) :
    Search n s p r := by
  intro xs count q e repeated fits candidate
  have size := minimum_le fits (last_repeated xs repeated)
  simp only [List.length_append,List.length_singleton,count,totalNumber] at size
  have total := bound.trans (Nat.mul_le_mul_left n size)
  have actual := candidate.2.2.2.1
  simp only [Nat.mul_assoc] at actual
  exact (not_lt_of_ge total) actual

private theorem number_le_sigma (xs : Coordinates) : number xs ≤ divisorSum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [number_cons,divisorSum,List.map_cons,List.prod_cons] at ⊢ ih
    exact Nat.mul_le_mul (powerSum_ge_pow x.1 x.2) ih

theorem close_high {n s p r : ℕ} (bound : 2*n ≤ s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  have le := Nat.mul_le_mul bound (number_le_sigma xs)
  simp only [Nat.mul_assoc] at le
  exact (not_le_of_gt candidate.2.1) le

private theorem close_common {n s p r g : ℕ} (tooLarge : 147 ≤ g) (base : g ∣ n) (sigma : g ∣ s) :
    Search n s p r := by
  intro xs _ q e _ _ candidate
  let twice := 2*((n*number xs)*q^e)
  let total := (s*divisorSum xs)*OddWeirdNoFiveCertificateTerminal.powerSum q e
  have lt : twice<total := candidate.2.2.2.2.1
  have small : total<twice+147 := candidate.2.2.2.2.2
  have dividesBase : g ∣ twice := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left base _) _) _
  have dividesSigma : g ∣ total := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left sigma _) _
  have diffPos : 0<total-twice := by omega
  have min := Nat.le_of_dvd diffPos (Nat.dvd_sub dividesSigma dividesBase)
  omega

private theorem close_gcd {n s p r : ℕ} (tooLarge : 147 ≤ n.gcd s) : Search n s p r :=
  close_common tooLarge (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

private theorem close_power_gcd {n s p e r : ℕ} (tooLarge : 147 ≤ n.gcd s) : Power n s p e r := by
  intro a _
  exact close_common tooLarge (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)

private theorem prefix_index (n s : ℕ) (xs : Coordinates) :
    ((s*divisorSum xs:ℕ):ℚ)/((n*number xs:ℕ):ℚ) =
      (s:ℚ)/n * (xs.map fun x => index x.1 x.2).prod := by
  rw [coordinate_index_eq]
  push_cast
  rw [div_mul_div_comm]

theorem close_low {n s p r : ℕ} (positive : 1 < p)
    (bound : s*numerator p (r+1) ≤ 2*n*denominator p (r+1)) : Search n s p r := by
  intro xs count q e repeated fits candidate
  let tail := xs ++ [(q,e)]
  have length : tail.length = r+1 := by simp [tail,count]
  have hn : 0<n := by
    by_contra! h
    have zero : n=0 := by omega
    have absurd := candidate.2.1
    simp [zero] at absurd
  have denom : 0<n*denominator p (r+1) := Nat.mul_pos hn (denominator_pos positive _)
  have upper : (s:ℚ)/n * ceiling p (r+1) ≤ 2 := by
    rw [ceiling_eq positive _, div_mul_div_comm]
    have pos : (0:ℚ) < n*denominator p (r+1) := by exact_mod_cast denom
    rw [div_le_iff₀ pos]
    exact_mod_cast (show s*numerator p (r+1) ≤ 2*(n*denominator p (r+1)) by
      simpa only [Nat.mul_assoc] using bound)
  have ratio := prod_le_ceiling positive fits
  change (tail.map fun x => index x.1 x.2).prod ≤ ceiling p tail.length at ratio
  rw [length] at ratio
  have limit := (mul_le_mul_of_nonneg_left ratio (show 0≤(s:ℚ)/n by positivity)).trans upper
  have actual := candidate.2.2.2.2.1
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdNoFiveCertificateTerminal.powerSum q e at actual
  have full : 2*(n*number tail) < s*divisorSum tail := by
    simpa only [tail,totalNumber,totalSigma,Nat.mul_assoc] using actual
  have nTail : 0<n*number tail := Nat.mul_pos hn (number_pos (tail_primes fits))
  have excessive : (2:ℚ) < ((s*divisorSum tail:ℕ):ℚ)/((n*number tail:ℕ):ℚ) := by
    rw [lt_div_iff₀ (by exact_mod_cast nTail)]
    exact_mod_cast full
  rw [prefix_index] at excessive
  exact (not_lt_of_ge limit) excessive

private theorem prefix_high_mono (n s p : ℕ) {e a : ℕ} (order : e≤a)
    (bound : 2*(n*p^e) ≤ s*powerSum p e) : 2*(n*p^a) ≤ s*powerSum p a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le order
  clear order
  induction k with
  | zero => simpa using bound
  | succ k ih =>
    have exp : e+(k+1)=e+k+1 := by omega
    rw [exp,pow_succ,powerSum_succ_mul]
    calc
      2*(n*(p^(e+k)*p)) = (2*(n*p^(e+k)))*p := by ac_rfl
      _ ≤ (s*powerSum p (e+k))*p := Nat.mul_le_mul_right p ih
      _ = s*(p*powerSum p (e+k)) := by ac_rfl
      _ ≤ s*(p*powerSum p (e+k)+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem close_power_high {n s p e r : ℕ} (bound : 2*(n*p^e) ≤ s*powerSum p e) :
    Power n s p e r := by
  intro a order
  exact close_high (prefix_high_mono n s p order bound)

theorem close_power_size {n s p e r : ℕ} (positive : 0 < p)
    (bound : 10^21 ≤ (n*p^e)*minimum (p+2) (r+1)) : Power n s p e r := by
  intro a order
  have advanced := Nat.mul_le_mul_left n (Nat.pow_le_pow_right positive order)
  exact close_size (bound.trans (Nat.mul_le_mul_right _ advanced))

theorem close_power_low {n s p e r : ℕ} (positive : 1 < p)
    (bound : s*p*numerator (p+2) (r+1) ≤ 2*n*(p-1)*denominator (p+2) (r+1)) :
    Power n s p e r := by
  intro a _
  apply close_low (by omega : 1 < p+2)
  have hp : (1:ℚ) < p := by exact_mod_cast positive
  have hp0 : 0<p := by omega
  have h := index_le_limitingIndex (p:=p) (e:=a) positive
  unfold index limitingIndex at h
  rw [div_le_div_iff₀ (pow_pos (by exact_mod_cast hp0) _) (sub_pos.mpr hp)] at h
  have geom : powerSum p a*(p-1) ≤ p*p^a := by
    exact_mod_cast (show (powerSum p a : ℚ)*((p-1:ℕ):ℚ) ≤ (p:ℚ)*(p:ℚ)^a by
      rwa [Nat.cast_sub (by omega : 1≤p),Nat.cast_one])
  have le : (s*powerSum p a*numerator (p+2) (r+1))*(p-1) ≤
      (2*(n*p^a)*denominator (p+2) (r+1))*(p-1) := by
    calc
      _ = (s*numerator (p+2) (r+1))*(powerSum p a*(p-1)) := by ac_rfl
      _ ≤ (s*numerator (p+2) (r+1))*(p*p^a) := Nat.mul_le_mul_left _ geom
      _ = (s*p*numerator (p+2) (r+1))*p^a := by ac_rfl
      _ ≤ (2*n*(p-1)*denominator (p+2) (r+1))*p^a := Nat.mul_le_mul_right _ bound
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_right le (by omega : 0 < p-1)

theorem close_terminal {n s p : ℕ} (check : OddWeirdNoFiveCertificateTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdNoFiveCertificateTerminal.checkTerminal_sound check current.1 current.2.1.le
    current.2.2.1 lower repeated current.2.2.2

theorem split_power {n s p e r : ℕ}
    (fixed : Search (n*p^e) (s*powerSum p e) (p+2) r)
    (higher : Power n s p (e+1) r) : Power n s p e r := by
  intro a order
  by_cases equal : a=e
  · subst a
    exact fixed
  · exact higher a (by omega)

theorem split_prime {n s p r : ℕ} (odd : Odd p)
    (skip : Search n s (p+2) (r+1)) (take : p.Prime → Power n s p 1 r) :
    Search n s p (r+1) := by
  intro xs length q e repeated fits candidate
  cases xs with
  | nil => simp at length
  | cons x xs =>
    rcases x with ⟨p',a⟩
    obtain ⟨ordered,primeBound,prime,odd',positive,rest⟩ := fits
    by_cases same : p'=p
    · subst p'
      have size : xs.length = r := by simpa using length
      apply take prime a positive xs size q e repeated rest
      simpa only [number_cons,divisorSum,List.map_cons,List.prod_cons,Nat.mul_assoc] using candidate
    · have separated : p+2 ≤ p' := by
        obtain ⟨u,hu⟩ := odd
        obtain ⟨v,hv⟩ := odd'
        omega
      exact skip ((p',a)::xs) length q e repeated ⟨separated,primeBound,prime,odd',positive,rest⟩ candidate

theorem split_jump {n s p r B : ℕ} (oddB : Odd B) (bound : 2*n*B ≤ s*(1+B))
    (after : Search n s (B+2) (r+1)) : Search n s p (r+1) := by
  by_cases high : 2*n ≤ s
  · exact close_high high
  · intro xs length q e repeated fits candidate
    cases xs with
    | nil => simp at length
    | cons x xs =>
      rcases x with ⟨p',a⟩
      obtain ⟨ordered,primeBound,prime,odd',positive,rest⟩ := fits
      by_cases inside : p' ≤ B
      · let k := 2*n-s
        have eq : 2*n = s+k := by dsimp [k]; omega
        have boundary := bound
        rw [eq,Nat.add_mul,Nat.mul_add,Nat.mul_one] at boundary
        have gap : k*B ≤ s := by omega
        have step := (Nat.mul_le_mul_left k inside).trans gap
        have initial : 2*(n*p'^1) ≤ s*powerSum p' 1 := by
          calc
            2*(n*p'^1) = s*p' + k*p' := by rw [pow_one,← Nat.mul_assoc,eq,Nat.add_mul]
            _ ≤ s*p'+s := Nat.add_le_add_left step _
            _ = s*powerSum p' 1 := by simp [powerSum,Nat.mul_add,Nat.add_comm]
        have size : xs.length = r := by simpa using length
        apply close_power_high initial a positive xs size q e repeated rest
        simpa only [number_cons,divisorSum,List.map_cons,List.prod_cons,Nat.mul_assoc] using candidate
      · have separated : B+2 ≤ p' := by
          obtain ⟨u,hu⟩ := oddB
          obtain ⟨v,hv⟩ := odd'
          omega
        exact after ((p',a)::xs) length q e repeated ⟨separated,primeBound,prime,odd',positive,rest⟩ candidate

private def terminal (n s p : ℕ) : Bool :=
  decide (147 ≤ n.gcd s) || OddWeirdNoFiveCertificateTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdNoFiveCertificateTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdNoFiveCertificateTerminal.lastPrime_eq current.1 current.2.1.le current.2.2.1
    have prime : q.Prime := fits.2.2.1
    have result := (primeFast_true q).mpr prime
    simp [←eq,result] at composite

private inductive State where
  | scan (n s p r : ℕ)
  | power (n s p e r : ℕ)
  deriving DecidableEq

private def State.Closed : State → Prop
  | .scan n s p r => Search n s p r
  | .power n s p e r => Power n s p e r

private def simpleBounds : State → Bool
  | .scan n s p r =>
      decide (147 ≤ n.gcd s) || decide (10^21 ≤ n*cachedMinimum p (r+1)) || decide (2*n ≤ s) ||
      decide (1<p ∧ s*cachedNumerator p (r+1) ≤ 2*n*cachedDenominator p (r+1))
  | .power n s p e r =>
      decide (147 ≤ n.gcd s) || decide (0<p ∧ 10^21 ≤ (n*p^e)*cachedMinimum (p+2) (r+1)) ||
      decide (2*(n*p^e) ≤ s*powerSum p e) ||
      decide (1<p ∧ s*p*cachedNumerator (p+2) (r+1) ≤ 2*n*(p-1)*cachedDenominator (p+2) (r+1))

theorem simpleBounds_sound {st : State} (verified : simpleBounds st = true) : st.Closed := by
  cases st with
  | scan n s p r =>
    simp only [simpleBounds,Bool.or_eq_true,decide_eq_true_eq,cachedMinimum_eq,cachedNumerator_eq,cachedDenominator_eq] at verified
    rcases verified with (((common | size) | high) | ⟨positive,low⟩)
    · exact close_gcd common
    · exact close_size size
    · exact close_high high
    · exact close_low positive low
  | power n s p e r =>
    simp only [simpleBounds,Bool.or_eq_true,decide_eq_true_eq,cachedMinimum_eq,cachedNumerator_eq,cachedDenominator_eq] at verified
    rcases verified with (((common | ⟨positive,size⟩) | high) | ⟨positive,low⟩)
    · exact close_power_gcd common
    · exact close_power_size positive size
    · exact close_power_high high
    · exact close_power_low positive low

private def bisectOdd (test : ℕ → Bool) (start : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => start+2*lo
  | fuel+1, lo, hi =>
      if lo+1 < hi then
        let mid := (lo+hi)/2
        if test (start+2*mid) then bisectOdd test start fuel mid hi
        else bisectOdd test start fuel lo mid
      else start+2*lo

private def prefixHigh (n s p : ℕ) : Bool := decide (2*n*p ≤ s*(1+p))

private def automatic : ℕ → State → Bool
  | _, .scan n s p 0 => terminal n s p
  | 0, st => simpleBounds st
  | fuel+1, .power n s p e r => simpleBounds (.power n s p e r) ||
      (automatic fuel (.scan (n*p^e) (s*powerSum p e) (p+2) r) &&
        automatic fuel (.power n s p (e+1) r))
  | fuel+1, .scan n s p (r+1) => simpleBounds (.scan n s p (r+1)) ||
      if prefixHigh n s p then
        let high := bisectOdd (prefixHigh n s) p 64 0 ((Nat.sqrt ((10^21)/n)+2-p)/2+1)
        decide (Odd high) && prefixHigh n s high && automatic fuel (.scan n s (high+2) (r+1))
      else
        decide (Odd p) && automatic fuel (.scan n s (p+2) (r+1)) &&
          (if primeFast p then automatic fuel (.power n s p 1 r) else true)

theorem automatic_sound {fuel : ℕ} {st : State} (verified : automatic fuel st = true) :
    st.Closed := by
  induction fuel generalizing st with
  | zero =>
    cases st with
    | power n s p e r => exact simpleBounds_sound verified
    | scan n s p r =>
      cases r with
      | zero => exact terminal_sound verified
      | succ r => exact simpleBounds_sound verified
  | succ fuel ih =>
    cases st with
    | power n s p e r =>
      simp only [automatic,Bool.or_eq_true,Bool.and_eq_true] at verified
      rcases verified with simple | branch
      · exact simpleBounds_sound simple
      · exact split_power (ih branch.1) (ih branch.2)
    | scan n s p r =>
      cases r with
      | zero => exact terminal_sound verified
      | succ r =>
        simp only [automatic,Bool.or_eq_true] at verified
        rcases verified with simple | branch
        · exact simpleBounds_sound simple
        · by_cases upper : prefixHigh n s p = true
          · rw [if_pos upper] at branch
            simp only [Bool.and_eq_true,prefixHigh,decide_eq_true_eq] at branch
            exact split_jump branch.1.1 branch.1.2 (ih branch.2)
          · simp only [if_neg upper,Bool.and_eq_true,decide_eq_true_eq] at branch
            apply split_prime branch.1.1 (ih branch.1.2)
            intro prime
            exact ih (by simpa only [if_pos ((primeFast_true p).mpr prime)] using branch.2)

private inductive Certificate where
  | done
  | prime (skip take : Certificate)
  | exponent (fixed higher : Certificate)
  | jump (bound : ℕ) (rest : Certificate)
  | automatic
  | solved (index : ℕ)

private def KnownClosed : List State → Prop
  | [] => True
  | head :: tail => head.Closed ∧ KnownClosed tail

private theorem closed_at {states : List State} (known : KnownClosed states)
    {index : ℕ} {st : State} (matchState : states[index]? = some st) : st.Closed := by
  induction states generalizing index with
  | nil => simp at matchState
  | cons head tail ih =>
    cases index with
    | zero =>
      have equal : head = st := by simpa using matchState
      exact equal ▸ known.1
    | succ next => exact ih (index:=next) known.2 (by simpa using matchState)

private def checkCertificate (available : List State) : State → Certificate → Bool
  | st, .done => automatic 0 st
  | st, .automatic => automatic 16 st
  | st, .solved index => decide (available[index]? = some st)
  | .power n s p e r, .exponent fixed higher =>
      checkCertificate available (.scan (n*p^e) (s*powerSum p e) (p+2) r) fixed &&
      checkCertificate available (.power n s p (e+1) r) higher
  | .scan n s p (r+1), .prime skip take =>
      decide (Odd p) && checkCertificate available (.scan n s (p+2) (r+1)) skip &&
      (if primeFast p then checkCertificate available (.power n s p 1 r) take else true)
  | .scan n s _ (r+1), .jump B rest =>
      decide (Odd B) && prefixHigh n s B && checkCertificate available (.scan n s (B+2) (r+1)) rest
  | _, _ => false

theorem checkCertificate_sound (cert : Certificate) (st : State) (available : List State)
    (known : KnownClosed available) (verified : checkCertificate available st cert = true) : st.Closed := by
  induction cert generalizing st with
  | done => exact automatic_sound verified
  | automatic => exact automatic_sound verified
  | solved index =>
    simp only [checkCertificate,decide_eq_true_eq] at verified
    exact closed_at known verified
  | exponent fixed higher ihFirst ihSecond =>
    cases st with
    | scan n s p r => simp [checkCertificate] at verified
    | power n s p e r =>
      simp only [checkCertificate,Bool.and_eq_true] at verified
      exact split_power (ihFirst _ verified.1) (ihSecond _ verified.2)
  | prime skip take ihFirst ihSecond =>
    cases st with
    | power n s p e r => simp [checkCertificate] at verified
    | scan n s p r =>
      cases r with
      | zero => simp [checkCertificate] at verified
      | succ r =>
        simp only [checkCertificate,Bool.and_eq_true,decide_eq_true_eq] at verified
        apply split_prime verified.1.1 (ihFirst _ verified.1.2)
        intro prime
        exact ihSecond _ (by simpa only [if_pos ((primeFast_true p).mpr prime)] using verified.2)
  | jump B rest ih =>
    cases st with
    | power n s p e r => simp [checkCertificate] at verified
    | scan n s p r =>
      cases r with
      | zero => simp [checkCertificate] at verified
      | succ r =>
        simp only [checkCertificate,Bool.and_eq_true,prefixHigh,decide_eq_true_eq] at verified
        exact split_jump verified.1.1 verified.1.2 (ih _ verified.2)

end OddWeirdNoFiveCertificateArithmetic


namespace OddWeirdNoFiveCertificateArithmetic

open OddWeirdNoFiveCertificateCoordinates OddWeirdNoFiveCertificateFloors ArithmeticFunction Finset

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

theorem noFiveTinyImpossible {b q e : ℕ} {allowed : ℕ → Prop}
    (branches : ∀ r : ℕ, 4 ≤ r → r ≤ 11 → allowed (r+2) → Search (3^b.factorization 3) (powerSum 3 (b.factorization 3)) 7 r)
    (vLo : 8 ≤ b.factorization 3) (noFive : ¬ 5 ∣ b)
    (base : 1 < b) (prime : q.Prime) (coprime : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q) (repeatPower : 2 ≤ e)
    (odd : Odd (b*q^e)) (many : 5 < (b*q^e).primeFactors.card)
    (count : allowed (b*q^e).primeFactors.card)
    (smallDeficiency : 0 < (b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ))
    (primeEq : (q : ℤ) = 2*(∑ d ∈ b.properDivisors, (d : ℤ))/
      ((b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ))+2)
    (bound : b*q^e < 10^21)
    (excessPositive : 0 < (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ))
    (excessSmall : (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ) < 147) : False := by
  have bPos : 0 < b := by omega
  have three : 3 ∣ b := (Nat.prime_three.dvd_iff_one_le_factorization bPos.ne').mpr (by omega)
  obtain ⟨ys,coords,slotsLo,fits,_⟩ := noFiveBase three noFive prime largest repeatPower odd many
  have numCoordinates : number (primeCoordinates b) = b := primeCoordinates_prod bPos.ne'
  have num : 3^b.factorization 3*number ys = b := by
    simpa only [coords,number_cons] using numCoordinates
  have slotsHi : ys.length ≤ 11 := by
    by_contra! above
    have right := minimum_le fits (last_repeated ys repeatPower)
    simp only [List.length_append,List.length_singleton,totalNumber] at right
    have minTail := (minimum_mono_length (p:=7) (by decide)) (show 13≤ys.length+1 by omega)
    have minThree := Nat.pow_le_pow_right (by decide : 0<3) vLo
    have huge : 10^21 ≤ 3^8*minimum 7 13 := by decide +kernel
    have final : 3^8*minimum 7 13 ≤ b*q^e := by
      simpa only [← Nat.mul_assoc,num] using Nat.mul_le_mul minThree (minTail.trans right)
    exact bound.not_ge (huge.trans final)
  have isCoordinates : PrimeCoordinates (primeCoordinates b) :=
    ⟨fun _ mem => (primeCoordinates_prime_pos mem).1, primeCoordinates_pairwise b⟩
  have sumB : divisorSum (primeCoordinates b) = sigma 1 b := by
    rw [divisorSum_eq isCoordinates,numCoordinates,sigma_one_apply]
  rw [coords,divisorSum,List.map_cons,List.prod_cons] at sumB
  change powerSum 3 (b.factorization 3)*divisorSum ys = _ at sumB
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdNoFiveCertificateTerminal.powerSum q e := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (coprime.pow_right _),sigma_one_apply_prime_pow prime,
      samePowerSum,powerSum_eq_sum]
  have partNat : sigma 1 b = (∑ d ∈ b.properDivisors,d)+b := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have part := congrArg (fun x : ℕ => (x:ℤ)) partNat
  push_cast at part
  have candidate : Candidate b (sigma 1 b) q e := by
    refine ⟨?_,?_,?_,bound,?_,?_⟩
    · omega
    · exact_mod_cast (show (sigma 1 b : ℤ) < 2*(b:ℤ) by linarith)
    · convert primeEq using 2 <;> congr 1 <;> linarith
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdNoFiveCertificateTerminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdNoFiveCertificateTerminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  have card : (b*q^e).primeFactors.card = ys.length+2 := by
    rw [Nat.primeFactors_mul bPos.ne' (pow_ne_zero _ prime.ne_zero),
      Nat.primeFactors_prime_pow (by omega : e ≠ 0) prime, Finset.union_singleton]
    rw [Finset.card_insert_of_notMem fun mem => (Nat.lt_irrefl _) (largest q mem)]
    have baseCard := primeCoordinates_length b
    rw [coords,List.length_cons] at baseCard
    omega
  have fitsCount : allowed (ys.length+2) := card ▸ count
  apply branches _ slotsLo slotsHi fitsCount ys rfl q e repeatPower fits
  simpa only [num,sumB] using candidate

end OddWeirdNoFiveCertificateArithmetic

namespace OddWeirdNoFiveCertificateArithmetic
open OddWeirdNoFiveCertificateCoordinates
private def readPositive : ℕ → ℕ → ℕ × ℕ
  | 0, code => (1, code)
  | fuel+1, code =>
      if code % 2 = 0 then (1, code / 2)
      else
        let result := readPositive fuel (code / 2)
        (2 * result.1 + result.2 % 2, result.2 / 2)

/-- Prefix decoding is untrusted data preparation: the existing logical
certificate checker verifies the resulting tree independently. -/
private def decodeAux : ℕ → ℕ → Certificate × ℕ
  | 0, code => (.done, code)
  | fuel+1, code =>
      if code % 2 = 0 then (.done, code / 2)
      else if code / 2 % 2 = 0 then
        let left := decodeAux fuel (code / 4)
        let right := decodeAux fuel left.2
        (.prime left.1 right.1, right.2)
      else if code / 4 % 2 = 0 then
        let left := decodeAux fuel (code / 8)
        let right := decodeAux fuel left.2
        (.exponent left.1 right.1, right.2)
      else if code / 8 % 2 = 0 then
        let bound := readPositive fuel (code / 16)
        let rest := decodeAux fuel bound.2
        (.jump bound.1 rest.1, rest.2)
      else if code / 16 % 2 = 0 then (.automatic, code / 32)
      else
        let index := readPositive fuel (code / 32)
        (.solved (index.1 - 1), index.2)

private def decode (fuel code : ℕ) : Certificate × ℕ :=
  decodeAux fuel code


private def dictionary : Array (Array (ℕ × ℕ)) := #[
  #[(0x5555,2), (0xaaaa,2), (0x55555555,4), (0xaaaaaaaa,4), (0x5555555555555555,8), (0xaaaaaaaaaaaaaaaa,8), (0xc18,2), (0x1830,2), (0x55555555555555555555555555555555,16), (0x630,2), (0xc60,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16), (0x1860,2), (0x555555,3), (0x3060,2), (0x618,2)],
  #[(0xaaaaaa,3), (0x6183,2), (0x3180,2), (0xc183,2), (0x618c,2), (0x3186,2), (0x1863,2), (0x18c,2), (0xc18c,2), (0xc618,2), (0xc603,2), (0xc306,2), (0x8630,2), (0x30c,2), (0xc063,2), (0x1bd5,2)],
  #[(0x60c,2), (0xc060,2), (0x5555555555,5), (0x180c,2), (0x183,2), (0xaaaaaaaaaa,5), (0x3183,2), (0x3063,2), (0xc3,2), (0xc030,2), (0x60c18,3), (0x555555555555,6), (0xc3186,3), (0xc186,2), (0x603,2), (0xdea,2)],
  #[(0x55555555555555,7), (0x618c3,3), (0x180,2), (0xaaaaaaaaaaaa,6), (0xaaaaaaaaaaaaaa,7), (0xfdd8,2), (0xc181,2), (0x61830,3), (0x5555555555555555555555555555555555555555555555555555555555555555,32), (0xfbb0,2), (0x63018,3), (0xc180,2), (0x6180,2), (0x18630c,3), (0xc0c3,2), (0xc60c,2)],
  #[(0x18630,3), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,32), (0x3030,2), (0x618c30,3), (0xf555,2), (0x186,2), (0xc31860,4), (0xfeec,2), (0x60,2), (0x7aaa,2), (0xf55555,3), (0x30c618,3), (0x180c60,3), (0x60c60,3), (0xc0c,2), (0x30c18,3)],
  #[(0xf760,2), (0x7aaaaa,3), (0x63060,3), (0x30c0,2), (0xaaaaaaaaaaaaaaaaab,9), (0x6181,2), (0xc318,2), (0xc1831830,4), (0xd555,2), (0x180c18,3), (0x7eec,2), (0x181,2), (0x7f76,2), (0xaaab,2), (0x6f55,2), (0x6f5,2)],
  #[(0xbd55,2), (0x30c6180,4), (0x1860c0,3), (0xf3de,2), (0x183060,3), (0xc18630,3), (0xc6031830,4), (0x60c3060,4), (0x5555555555555555555555,11), (0x79ef,2), (0xbd5555,3), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,24), (0xc1830c18,4), (0x183063,3), (0x618303,3), (0x7aaaaaaa,4)],
  #[(0xd55555,3), (0xc60c18,3), (0x19ea,2), (0x318630,3), (0xe7bc,2), (0x630c6,3), (0xc3060c60,4), (0x7aaaaaaaaa,5), (0x618c06,3), (0x55555555555555555555555555,13), (0xc018630c,4), (0x618c03,3), (0xc3060,3), (0x7bcf,2), (0x18630c18,4), (0xdeaa,2)],
  #[(0xf555555555,5), (0xc6030,3), (0x30c6183,4), (0x318060,3), (0x3180c618,4), (0xdeaaaa,3), (0x618c30,4), (0x6f5555,3), (0x30603,3), (0x7aaaaaaaaaaa,6), (0xc030,3), (0xc3180c,3), (0xc18c1863,4), (0xc0c18,3), (0x8dea,2), (0xc6031863,4)],
  #[(0xc300,2), (0xf79e,2), (0x555555555555555556,9), (0x18c063,3), (0x3c78,2), (0xc1830630,4), (0x3fbb,2), (0xc180,3), (0xc0600c3186,5), (0xc18c063,4), (0xc3063,3), (0xc79e,2), (0x63018c,3), (0x555555555555555555555555555555555555555555555555,24), (0x60c183183,5), (0x30630618,4)],
  #[(0x860c,2), (0xf5555555,4), (0x18630c0,4), (0x183060c60,5), (0x18030c618,5), (0xc18183,3), (0xfbb3,2), (0xff76,2), (0x6018630,4), (0x6183180,4), (0x618c3063,4), (0x3d55,2), (0xc603060,4), (0x3f76,2), (0x79e3,2), (0xaaaaaaaaaaaaaaaaac,9)],
  #[(0xc60300618c3,6), (0xc6183180,4), (0xdd80,2), (0xc0630c18,4), (0xeaaaaa,3), (0xc0c3030,4), (0x1bd555,3), (0xc183180c,4), (0x30c18c,3), (0x6f55555555,5), (0x37aaaa,3), (0x618c30630,5), (0xc060c1831830,6), (0x183060c60c,5), (0xd555555555,5), (0xc60300618c30,6)],
  #[(0x60c186,3), (0xc31860c603,6), (0xc6018,3), (0xeec0,2), (0xcf1e,2), (0xc030c6183,5), (0x60c0c3,3), (0xc18c0630c6,5), (0x18c3060,4), (0x37aa,2), (0xe78f,2), (0x3180c018630c,6), (0x31bd,2), (0x180c1830630618,7), (0x18306183,4), (0x183018,3)],
  #[(0x1bd,2), (0xc0300c3186,5), (0x63018c318,5), (0x3d5555,3), (0x78f0,2), (0xc1818630,4), (0x61bd,2), (0xf55555555555,6), (0xdeaaaaaaaa,5), (0x18030c6180,5), (0xeaaa,2), (0xc180c,3), (0x618c0600c31860,7), (0xc78f,2), (0x6300,2), (0x7aaaaaaaaaaaaaaa,8)],
  #[(0xbf76,2), (0xf1ef,2), (0xc18c060c183183,7), (0x3de0,2), (0xc18186,3), (0x18c1830,4), (0x180618c3063,6), (0x1860c0c3,4), (0x1860c60,4), (0xdeaaaaaa,4), (0xd5555555,4), (0xaaaaaaaaaaaaaaaab0,9), (0x60c0630,4), (0x600,2), (0x186060,3), (0xfdd9,2)],
  #[(0xc030c6183180,7), (0xc1bd,2), (0x3018,2), (0x618180,3), (0x37aaaaaaaa,5), (0x30c0c,3), (0xf5555555555555,7), (0x1bd55555,4), (0x7aaaaaaaaaaaaa,7), (0xfbb1,2), (0x3de3,2), (0xc61830,3), (0xc7bc,2), (0xc603060c18c1863,8), (0x5603,2), (0xf78f,2)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .scan 505197 944736 19 2
private def z0 : Certificate := (decode 4096 (inflate 108 0x1b0e0df768ce637310c185d50355a8dee674f0f0799179b05d525747bf940f1edd1e1895d6b75cc367da4780f95b47f3ca078f6e8f01ecad23f9ba6bbd2b73eb62e4e97b99d1e7a55a9dba9971b1ebaa76ea7879495d1f5b2e363d80ae4f5d86f89d371bb98ebd46baee4c61e95862ea5ba3cf4ab3db6db758)).1
private def s1 : State := .scan 5557167 10470824 23 2
private def z1 : Certificate := (decode 4096 (inflate 105 0x3c30e3961ad79cfe1db940bed6e9e78f281e3d81205f6b74f3c7940f1ec0903a6679e1e6c743a7b007efcaf2d21e3ced156376ea3c36cfd5b8ddcc679b1d54af0f9d86e9e1ef69e2f731ebafeaf0f9dafbab343ed6e8c7baad0edd463dd7a5707aec32efd5b0ddcc6bed25c2f7378f5cf60387e5df87)).1
private def s2 : State := .scan 61128837 115257792 23 2
private def z2 : Certificate := (decode 4096 (inflate 88 0x1e7fc78188b4be06b8d69ef363c1e645ef255c6b4f79b1e0f1eebd811c2b463679e1e6c7882b9be76035c9647d6db3c7a5627aef5cd52c8f9dbcaa4b25ee6f3cb9d54bc3eb63985a1f3b1eebd2d0f9d9915591dba9eb1aa9a2f7318f5cf60387e5df87)).1
private def s3 : State := .scan 61128837 115257792 17 2
private def z3 : Certificate := (decode 4096 (inflate 136 0x3c7843c0f0f7eb36f01e079e7dd3c07ba8f03c1e0799479b0f361e3c03c0e817781d78f741b02d23c03a79e6c0078f0781e0f1e1e2e01e3c5c6c09dc46991e8b861eb389c16486fe76b80c17ede6ffd93647c8a10d2a38f305cdcc65ff6317540e16ba2fb75780f01b3f5cde07878787bcdbc0f00f1eb9d00f170644798084289fced71b781e7878f283cf0be9e03c074f3de07af03bdcced5)).1
private def s4 : State := .scan 672417207 1267914440 19 2
private def z4 : Certificate := (decode 4096 (inflate 130 0x1fa8f16c291b30c602106c5faec06c0b19e1ee80caf73b76ebbc2d5e177b98dbc0f3c3c7941e785f4f01e03a79ef0382ae03edd4f0625a0c96600b81f5dfeb881e3db0eeeae07b753cf1e503c7ae75ebaa06ae07b7519690f1e342db7731d18336a991f6b74f6ad26ee6f1e1ea5627aeefa7a5787cec0c379591ebb1eb9d54d17b99d78f52d0f9d8675e3d4ae0f5d879ed4a)).1
private def s5 : State := .power 45927 78728 11 6 2
private def z5 : Certificate := (decode 4096 (inflate 177 0x3d778f0f6deaeb75b6c697b82b878b2986d45737aec3cf15e9e1f6b7463dd56876ed80aebb5baf32767c7e2bd35440fbdc28c0c61d83f947fe987515737cec3c30a7956276eaf5ceab63b75071f51bb98c7b6f2ad0edd47c00bcee61c92a55697432314f918300d2a30181871d99303092197c0682fe0fbdcdff0ca9871caaaa3166af741b7a0c60e3ccbad682b80f4cdf41bde29e70c1be44c1fca3ff4cf1ec35b7c36f325ee6f1e3d4b23e76bbc7a5e1f3b036d647aec7aef2b23d7619779e95c1f3b74cf6bb)).1
private def s6 : State := .power 45927 78728 11 2 2
private def z6 : Certificate := (decode 4096 (inflate 188 0xbf0de3cffe52d23d7540d71ad31b78f0f52b13d76314f3dd56476ea619e79752b83e76a2179dd3babdef90c6a2d380d2e01c828555430024393d861a5003ada1a0d4f1843a1966c9fb460c6b92aa83416f07dee77779dccefd6ea0d82ef03af35cc3679e5c0783cb8794036f001e2e078b8dbc3c0f0f0f7ddf19e07bca0f3c078f170b81e0f03c1e1e2e743a3c783d754960b41588bdee6f0db05c7c2ddef797d3842328e6f03af1ee81705a4787b60b8fba78b183c03747854616c6ae1879478fd66c787b60bbfc679754420af6f7bd4f6bb)).1
private def s7 : State := .power 45927 78728 13 4 2
private def z7 : Certificate := (decode 4096 (inflate 129 0x74f0c1836069bb9bcab1ef28f4ab53b750cf6af165c737a5f615e0f6ea35c6cf3c3cee0667dadd0cf545bb98e830c6e95e9f3b1e1e6d52b93d761e6f37dde76a2265c11b98c7e1a5623bbb363c1e645ef035623dba8cd730d9f691ec08ae8777319e374b4c34cdf94342b0ac57b99d1e7879d60ac2f5d87bf4cf8015d9ebbca510e9396f37c0edd4f305ee675f3dccf5d)).1
private def s8 : State := .power 45927 78728 13 2 2
private def z8 : Certificate := (decode 4096 (inflate 108 0x3b3f5cde1ef69585f3b1e3ffd33169b28f780ba5ee675f03d76336c0f9d8c780b3c312d064b30068ad319e3ca078f5cebd7540d69ad379e1e6c743a7ac7775590dee6678182febe3eb651e1e7bd75cedd47879e7583e7e5c6dea4abd3e7619f7692ab13b753cff3dacc7af75d8797cf7330c5de555baec3d5d)).1
private def s9 : State := .power 45927 78728 17 2 2
private def z9 : Certificate := (decode 4096 (inflate 21 0xf75e9bcf4cd779bcde5b6f379bcde5baf57abf4f3b5daeb)).1
private def s10 : State := .scan 45927 78728 13 3
private def z10 : Certificate := (decode 4096 (inflate 73 0xf678f0f79ba518b4c3c3de6de7702c2f9d9c478dd2dec57b99860c67a9a34cde3d2b43e7633af1eeaa5a1f5b2ef1e51146ee6658e92c17bf5936f577335de7a75b7533da67af5daed7a3dcdea75d9e9bc55)).1
private def s11 : State := .scan 3536379 6731244 29 2
private def z11 : Certificate := (decode 4096 (inflate 108 0x1e49a0d1697c0d71ad3de6c783cc8bde4ab8d69ef363c1e645ef255c6b4f79b1e0f322f3df15c0eee67feb894a2bbbd767bcdbc5ce9e883b5ee6f0f1ef375155addbabcb4878f1a16dbb99e78b18f1e7ea75bbb363ca234dddc4d59747cece20f7b4ba3eb60de3ca4b37954959865d63d7533cf4b3679553d4a)).1
private def s12 : State := .scan 38900169 74604621 31 2
private def z12 : Certificate := (decode 4096 (inflate 100 0x78a7807c4781efba3c0c0c6c1046afe53c03e23c0f7ddca64555055d782fa79700f3c2075e1e2c7af17b751ffae207afa7bdf1703ebb19b3cf0f363a1d3d803f4e58c308a7dd36ee66bbc3c7bcdc0556376ea63181e80aacaedd4c7fff5e96abdccc18f0d255878c8c07ba79ed2b0f1a1)).1
private def s13 : State := .scan 427901859 821211768 31 2
private def z13 : Certificate := (decode 4096 (inflate 110 0x79a9b89838fd382169bebb03a7bc7ff0f1e3c2075e3ded50456e99bc78078f0f6c17787878f1754d156cba81bcf07e76b8e37318fc09c3a6fd7103d7d8115c0eee679e2c63c79dc0babe7633ccebcd701a945e5f3b3fffa67c34f5f977878f79b882d4fad9e51e374b13eb65c6de1e52916eeee9e2c710cdacc7b0d)).1
private def s14 : State := .scan 4706920449 9033890385 31 2
private def z14 : Certificate := (decode 4096 (inflate 123 0x3fd1260f4956be0a7c7acf8f0f4060aad37b757ae7403cff81e78b8f8905654d5e283834f7725743bb9bc3c78b86e8f75ec08bc1f5dfeb881ebe9ef7c5c0faee412697c05767d6c66de2e7b515cdebb3de6de2e788336a13f935455e5f3b1ef37e186badddfcb487a945657aec070930da8b0be767843c7bb822dddc478b9e02ac2f9d83ccf2cbac7b0d)).1
private def s15 : State := .power 321489 560937 11 4 2
private def z15 : Certificate := (decode 4096 (inflate 147 0x1e322aa79b751e1b6f03ddcde8a80237a12c97d770f9683259802e07d760c8555a945a5f3b20cc1b522ddcc7882bc7ad878a32a576b9f163f02821781eee6f456513a89831eb302c97d76030f2bc1edd4f3c5c2838ef5a045703bba267a5737cedfff1e1558df3b3c06eac2f9d8f1ffa4aac2edd479eedebc7b99878375709dee6383613a3fd0f4d35e277b98cf1facd8f0f6c177f8cf01ebe879e7be8215d06fb5bb55cebb)).1
private def s16 : State := .power 321489 560937 11 1 2
private def z16 : Certificate := (decode 4096 (inflate 195 0xfd1f0ce3f9b47567acc20861cb0f1e2e36f03ed203603cf639530e3a675478bf5b6de079e1e3ca0f3c2fa780f01d3cf363af5d50382abc0ef73bba9e6dd47c2a5b99e16eee503aa047deef0f0f1e2e3c7fc19f792c23dddfc3c3cfba781edd01e0367eb9bc0f0f496a8e1f7f28f1facd8f0f6c177f8cf0f5b43774cf53cbb99e18d478b61488f0323f0d841685eee6f01d0374f081d1e1efd33cf03c03a79e6c0ea5f43da18415917a66f01d0374f081d1e1efd33cf03c03a79e6c0ea5f47b028420a8e7beee51ee836f1ed80f01e647c7e195c10f9960f9558ebb)).1
private def s17 : State := .power 321489 560937 13 2 2
private def z17 : Certificate := (decode 4096 (inflate 114 0x7ae74679e2d775e6b419e12a9d272c31e9589ebbbeeadc6ee63c0560f7333ce7f2ca9860cf335613dba9bcd8f0799179ef8f15a3c44e92b63eb653c3ca234ddcde79b1d54b23eb6dbc787bd758edd43accf75161b7536cf1e0627b3c1bccdf1ef4ca0cf0f755365ee66330c578f36a9787cec66bbc78f52ba3d761e7b5290ebb)).1
private def s18 : State := .power 321489 560937 17 2 2
private def z18 : Certificate := (decode 4096 (inflate 90 0x3cf17b3debc8c378f1ea5747aec3cdf379d9ea595e181bcab33b7530de3c511c6ee679fd7ad977af5b6cf2d9ed6eaa6f06dfaee679f5dccd73ab57adb6a9bc7879752ad4edd4f0f288d377335de3c3cf69787d6cbbdeebb1ebdd763d7baecf0f536bb9bcab)).1
private def s19 : State := .scan 24754653 47236800 31 2
private def z19 : Certificate := (decode 4096 (inflate 110 0x1bcf170a0e3bd6811683ebb3de6c783cc8bde4ad07eb6dbc3c78b86e8f75ec08ac8777378f79b1e0f1ef035603dba8762bdcce8f3c0c30aac2f9d8f1ff1ebbe1a8b77711e374a51585ebb0f7eab05f1f3b066c7b034dddc4a4ba5ee674787954ae4f9d8f1e18034ddcde3cba966c7552cd8f6033a3f56597799d594a)).1
private def s20 : State := .scan 24754653 47236800 23 2
private def z20 : Certificate := (decode 4096 (inflate 147 0x1d0c18a649a0d3d0180e5f10d7a2e6bf3b375653538dc5e91218c5664d0f94862ed6290980610e61dbe0b41590bdee6f0f078f078f1fff29691e03c1e3c1e3c5c07860482553babdef90c6a2d380d2e01d460b41559f34f91f1bc5c7fcb481d01633c03c3c0fd730fbb943cb85c2ea9a42d875c1ebe75a0c9654c306799ae75a3c1e645e6c0d7356445713bb98e874f58cf00f1e7e1c9efe503c7b74780f6445723bb9be55)).1
private def s21 : State := .scan 272301183 523541200 37 2
private def z21 : Certificate := (decode 4096 (inflate 89 0xde624d7ab198efd913a6d730d9f691e01e66d89a8618eaa5c6b4cebcd730d9e7bf515c0eee6603392b73eb62c63cdd2aceedd47fe99fd32b3bd7618b18f1e3b455addba8f33af2d206a51797cecfffe99f0d3d7e5de1e3de6e20b53eb63c27a558c5df0d)).1
private def s22 : State := .scan 2995313013 5762889600 37 2
private def z22 : Certificate := (decode 4096 (inflate 116 0x3a325953863187b2b2ba9ddcde0f5f4f2e0cd07a66ab69bdcc61e0f5f4f2e01e3c5d533627bdc707eaf615a0f6ea35c7c40f5f6eeb4d69ef363c1e3dd7b0238568613f876e502fb5ba79e3ca07dbd580f6ea3ff4cfe9959debb84c53ee9b77379e3743ddc136ee679e2c63ca515d5ebb0031a5eaa58bbc3d4955879e2e780ac5df0d)).1
private def s23 : State := .scan 32948443143 63395722000 29 2
private def z23 : Certificate := (decode 4096 (inflate 116 0x1b0c1863ac220febbe2f373197fdc39bd2585af8bedd5e06309d1fefe20af2ae7eb363cc9f0b777292c15f15c1e18229150046c62ea99af75a3170dd32203e24cd584f6ea7a4d068b4be06d0f7bbc3dd4b1e0182fb5ba324d068fc34c15ab18f1e7707dbb99e78b2e1cac6f5dfe99e7879dc0bcbe7600e0f8558bbc3d495583cdfb9)).1
private def s24 : State := .power 2250423 3936400 11 3 2
private def z24 : Certificate := (decode 4096 (inflate 169 0x3679e2c7442b179d8f741c1cc36a2bb0ff2e3034c6180c19b56445613bb99f0a8d81a3f0d2e07d76780c594df0d75f0e4d4956684caee679e24d37ce60efcc033c96a8e19abc0c75f2b21ddccd704fc63602b1bd763171fa8caee63bb17ad971c3f3197fdc3a370fa649a0d3d01c75eb688416c0ff9705a4787b60b8fba78b183c0374787b26c8f81420accb7dadd06061bd759335dbdef832a968c5d53382ab44ef730bbc3c3c78b8dbc0fb480d81633c3dd06cf95c1161473e9552ebb)).1
private def s25 : State := .scan 380321487 720361200 19 2
private def z25 : Certificate := (decode 4096 (inflate 118 0x2e0ea5f43c1e1e6b986cf0781d781e78f281e3d73a05c2e743a78780f3c00d8e83eef50f1e1a8d0556f8d3862339088d325af582315f6b75e646513a89cbe68ab45bdccc3c1e645e6c0d7356445713bba301896d2996ee6f7e99f5172bdccc3cbec01e6ee6343afead4f9d8de1e1ebbe00b377713565d1f3b2be675eba9663d73aa96770)).1
private def s26 : State := .power 2250423 3936400 13 4 2
private def z26 : Certificate := (decode 4096 (inflate 109 0xf7431e9583d6db3c313d88fa8bc9f5dc3e4d495585dbabc18578e9398fda8c2ee66b82370fa649a0d3d01c76f81860482553babdef90c6a2d380c06e9c12706b4fbb99e0c9e6e2a4c31ec11cafb5ba1d3d633c03c787b63cd1e9353d8cff879755742edd4618d8f602d8f9d8f173aa95c9f3b0f1eebd2b5290ebb)).1
private def s27 : State := .power 2250423 3936400 13 1 2
private def z27 : Certificate := (decode 4096 (inflate 142 0x7f0c8dc3e9926834f4071dbe0618120954eeaf7be431a8b4e0301a95049c238febb1e5f43dab2e8f9d9692b19d78f52b5290ebb3f079d86f0c613a3fd9972616eaae1e1ee836f1ed80f01e647c6f17063265c985ac93edd4c078f0f741b7879aefe07ac7d38215c6eee678f3ff943dfa8bebe763318ebde5154bc3e76379e6c7b01787cec630cdbcf52e0f9d8675eba9707d6caf1eebd2b83d761e7b528f6bb)).1
private def s28 : State := .power 2250423 3936400 17 2 2
private def z28 : Certificate := (decode 4096 (inflate 127 0x79e0c1b034ddccf3faf5b6d5333c57acb777106061b51617cec78b9d54ae4f9dabe837733cf4c17b99d7cf7af230de727dadd1f07c2ae4fad971b7878f7b51585ebbca510e9f9763dd581f3b1e5d4c17b98daede76ba96e9e8530ea2b13eb65c6de1e3ded45617aec787bcdbde20c57b99d1e1e552b93e76b49607cec79b5506ee678f5d4b03eb61eeab779d8f4ab)).1
private def s29 : State := .power 2250423 3936400 19 1 2
private def z29 : Certificate := (decode 4096 (inflate 24 0x3acc7aed76ba99e7b3d9ecf4b36f37d5e767b3d4cebd5ea796eab)).1
private def s30 : State := .scan 2250423 3936400 11 3
private def z30 : Certificate := (decode 4096 (inflate 155 0x2fd1f06de6ffd9a59bd4e3c0fce95936fb5ba7bc6f0306334988b15b3dc37b5b8eb830be9e03c074f3cff81eca7ffc6f00f5f40f0185ae53edd5e70333c2ddc1cdf2b821ab2c7878f283cf0be9e03c074f3cff806bbc155a477b9bc3cf03df7728f741b78f6c0780f1eebd81410c19613d11cebb07bb87add7c3f0c29e5727cec6747eace9a6cdaa9747d6cb8d8f5d53b753cf367954b43e763c57ab75d865d66f3b0c5d4db6ea35dcbd6db54df60)).1
private def s31 : State := .scan 173282571 330775692 31 2
private def z31 : Certificate := (decode 4096 (inflate 100 0x8546e631f81385f6b747e52d23d77c08ae877737878f170dd3230355b0dee63fd7103d7d91207f2e384986d4727dadd1e78b1d28e4fb5ba3cf163a51cb4dfcb4c00ac2f5d81a5eb63eb6f36aa6cbdcde1e3d2accedd4f0f292ba3eb60615e2cb8d9e552b1e1e7584f0f5d4ab1ebb5d94a)).1
private def s32 : State := .scan 173282571 330775692 23 2
private def z32 : Certificate := (decode 4096 (inflate 134 0x2e1460c36b3bef41edb2ea6d941909898626ff291c186f10a0ac8def73181a62009f53e13249254a1d71ef6ce256eada018113c698279f29d62fa10d844e0ce5f777743dfa679e078074f3cd81d4be8783c3cd730d9e0f03af03cf1e503fa79d2d3bddcc7434c6180c181be565a4faec783cc8bcd810c6f4cd6bad3c5a47ae7403cd8ebd754cda935e207afa79700f6445663bb9be55)).1
private def s33 : State := .scan 1906108281 3666097253 31 2
private def z33 : Certificate := (decode 4096 (inflate 122 0x72dccf083d34559c66a30dbdef832a968de695438bf5b6de079e1e3ca0f3c2fa780f01d3cf363af5d50382abc0ef731b0e3b43878de66ad27b7532e361b3ed23c03a7a66f8f7dd35cc367da644c1d31e22962ec3f5ee674f3c7940f1ec08fdf9ba1e5cf106ed40c70f60da8aeaf5dfe99e7879dc0bcbe761ef36f173c415a5f3b030f79b80b30f7ea)).1
private def s34 : State := .scan 20967191091 40354634424 31 2
private def z34 : Certificate := (decode 4096 (inflate 109 0x3c5def832ab28623a614f2aa16ab74bf5b7ddca3dd06de3c74758de99c15a95c1e4b2a70c8d77d99357858efa01e51edab2b39569e283834f7725743bb9bcf1e503c7ae75ebaa06b4d6bc6396e97c4156037b99d3cf1e503c7b023f6998cf08a7dd36ee6f3c6e879da2ccfad8f081b6c56fd33e006176bbcb7ea)).1
private def s35 : State := .power 15752961 27564641 11 4 2
private def z35 : Certificate := (decode 4096 (inflate 123 0xd9e7879b18f07bb7b2dba9e875da2a3799bd2b83c7be8342657733c1911e6e632ffb8746e1e187acc2107e5faecf03088f4b51189047ef27acb07a63b62b19ddccf078f2870f1bccd5a4f6ea0e6e30f4abc1edd5eb8f881e0c30eeeb4d6c5a6ff4607bee9ae61f61fb509fc9aa2b33eb6dbc3cffd45667d6c424c36a31b7878f780ab07abd5ec092ebb)).1
private def s36 : State := .power 15752961 27564641 13 3 2
private def z36 : Certificate := (decode 4096 (inflate 101 0x1911eb85daeaae83ced11066d8be57d34640751754d4f063064f3715f98267f3ca3c58e02ac2f9da1d7f5f1f5b79b55366a0cf3db54cf6a2b079d90a8dcc4013ea7c264924a943ae3ded9c4add5b40302278d304f3e55f9841270592be998ebd71b3caa6c9c861bcab19b79ea5977c350ebb)).1
private def s37 : State := .power 15752961 27564641 13 1 2
private def z37 : Certificate := (decode 4096 (inflate 173 0x1fea182370fa649a0d3d01c76f81860482553babdef90c6a28307b049c158b347784669f1e900cdab302f17d763361b3ed23c03a787aef959594eee63a30f12ddd2ad2edd4cb8dbc3c7bc0556176eaf18c3c3db7aba676ea7879495d1f5b1635633cf2ea56baaba0f3b0dd0119e8ff43d2582b5ab8038b7c32bdce9c20d796183cff81e78b8f89e3c8bc07bb4aa36dee674649a0d1f86982b4cc60a35ce9e553c5ee661ba787bda78bdccc314f3d4e1f94f3dd54e17b99ac67b6a95c1ebb0f528f6bb)).1
private def s38 : State := .power 15752961 27564641 17 2 2
private def z38 : Certificate := (decode 4096 (inflate 105 0x1e78a0e0ec6a51c9f6b7479e95a9f3b1e0de581f3b1eede76ba96e8c0c4b774ab4bb75787bcdbde02ab4bb757879752b53e763c1bcb03e763cdaa837733cfaee6f2ac31180c61cb8be76b8dbc3c7bc055c5f3b7843c7bc2ab8be7678b8daa5667aec78375607cec7b6b03d763c7a983f2eb779d8f4ab)).1
private def s39 : State := .scan 15752961 27564641 17 3
private def z39 : Certificate := (decode 4096 (inflate 58 0x1ebcf0954e9a6cdaa9747d6cb8d8f5d53b757ae74f2a9e2f730a35dabd6c379b6dd463d56ebb0db74f6b755378f6db6aa79ecf67a99d7abd5eaf4b2ef379bcacf5)).1
private def s40 : State := .scan 1212977997 2315547936 23 2
private def z40 : Certificate := (decode 4096 (inflate 140 0x7cc4013ea7c264924a943ae3ded9c4add5b40302278d304f3e53ac5d1695089c1c1beeee20f0f79b781e01e3d73a01e2e0c88f328f363a1d3c1e079e078608d81bef9d7751cf0608a454011bfb2a74cc367da478074f0f5df2b2b29ddcc6ea58efa036ac8962fb5ba33cf16bbaf35af1e503c7b74c01783ebb0cbbc3dd4b1e00c15a3db1d1818c39717cece23c5cf6a2c2f9d9ffd5acddccd73af57b0d)).1
private def s41 : State := .power 110270727 192962328 11 3 2
private def z41 : Certificate := (decode 4096 (inflate 122 0x3c788d8deba8d7eb6ed984e8cbe03055e87dba8f064b2a70c6f4cd6bad3c4fe1d14fa2ac86f737fea1ec1b51657cec3c49a5f5d07ee4caee6783223cdcc65ff70e8dc3c30f598420fcbf5d9e06111e96a231208fde4f5960f1e2d23d70a0061f1959aab526834f7725743bb99ae09fc9aa2b33eb6dbc3cffd45667d6c424c36a33079bcf55ec092ebb)).1
private def s42 : State := .power 110270727 192962328 11 2 2
private def z42 : Certificate := (decode 4096 (inflate 99 0x5e771936c291b3e74765f1085acdbedd4f3c0780f064479b98cbb1a3f0d841817ebb3c0c36f7be0caa5a379a550e3356f03cf0f1e5079e17d3c07a80c1c740e0aaf03bdcc7c40f5f4f2e01e75caec77730cf6c7d04b30068ad3787a9e78dd3ee7ad337879ff1ec35d6eeeec092ebb)).1
private def s43 : State := .scan 110270727 192962328 17 3
private def z43 : Certificate := (decode 4096 (inflate 59 0x1e18d2f5b1f5b2ef7baecf4ad73a79f6dd5e959e28383b1a9472d31e1e6d52d8f9d963581f5b2e75581dba8f2f9ed6eaa6f06ddaee633d9bcec6f37956794f1bcacf5)).1
private def s44 : State := .scan 8490845979 16208953644 23 2
private def z44 : Certificate := (decode 4096 (inflate 117 0xf9656d0d3785622406f95e491b4778b8f19a4c458ad9ee894fe1c61b5674bcef7766c3d7d86030606f959693ebb1ba33cf16bbaf35af1e503c7ae1c740de135679e1e6c743a79ef035580ea0609fee95c5f3b7843c7bac15c5ebb1e1ef3701589f5b030af2cddcde1e3d4accf5d8f0f2ea55a9dba83035113c3ca219d1e5533af57b0d)).1
private def s45 : State := .power 771895089 1350746137 11 2 2
private def z45 : Certificate := (decode 4096 (inflate 166 0xe9e780623e5653bba3018af1590eeeb2986d47e9c98e1ec1b51657cec01c1f0ab07b684ac5e763dd0737ce60efd21f8de4aea3fcb85031c8cc763f222b29ddccf0c4b4192cc01a0fced73c72dd6f55bddba9e7ba0e15855637cec3c3dcb6948f3ddbd562f3b1ed870618da8be8f7731be56cc2744186fbc9e32c1eea58efa0177cade339630c2231deb408b41f5d8dd0c18968325f1057b7cec3cff8f2945b5f3b215561bc41eaf733af2d21ea8aadafb23181a885947c092ebb)).1
private def s46 : State := .power 771895089 1350746137 13 1 2
private def z46 : Certificate := (decode 4096 (inflate 130 0x2efca181bcab33ec9bcad755741e7679b1d1ae36f2accedd418f5d4cfa8ab07adb8dc1ea71e8bf9e18188644400c60043a1d3f9544e152388c26f86019d620938471fd763c7858efa0173a0ff0d49abc518181bd74cedd4f0f288d37766deeaac2ac1ee633c062ac1e883dab863e23c0f7ddca3dd06de3db01ef1082acfc0787ba31eeab43b7536cf3cba95c1f3b74cf6bb)).1
private def s47 : State := .scan 771895089 1350746137 17 3
private def z47 : Certificate := (decode 4096 (inflate 96 0x19e3e25667aec7afe7bd79786f393ed6e8f3d2b53e76afa0ddcdf779d9ea5b6f37a14c3a8b95ee6f0f1e956676ea057a60d3379607d6cbbd7adb6a98c18f53a6998f6069bbb894974bdcdf692ab8ddcc76db757cde761bcdaee6f379563d4f3d9ea675eaf57a59779bcacf5)).1
private def s48 : State := .power 5403265623 9455232800 11 1 2
private def z48 : Certificate := (decode 4096 (inflate 179 0x3c7aef2b179d9ff064b060c1754415653a84fe1d14fa2ac875061c1e6cbd813eddd8c03528cd398530ea2c36dfa8b27b59d5b51e2d8522ff0b55815fadb637cad984e8830df793c65a6f4bc81be56f1d337878f741cbe02dd7b98db2ef0f1e1836a2babd761eb7ac9ee674341a4db0a46cf9df59d4b69dbab5aadbb35784fa7b4597c9556537b98f29691eb9d02ea92b61fadb9fc3a29cc811783ebb0cbbc3dd4b1e00c15a3dc6031872e2f9d9e10f5458af733af0f6d53669b36aa5d1f5b6cf035113dab4f6858ebb)).1
private def s49 : State := .scan 5403265623 9455232800 17 3
private def z49 : Certificate := (decode 4096 (inflate 68 0x3af0c0de5599dba9e7f9ed6eaa6f49c0db62b8bd76787baa9b2f733a19ea837733cfaee6f2acf060bfba5ee67479e956a76eaf5ceab63b753cfb3dac57ab75d9ecf4ad7799d7abd2cbbcacf5)).1
private def s50 : State := .scan 264760015527 463306485928 11 3
private def z50 : Certificate := (decode 4096 (inflate 103 0xd87d46354596dd4f0f2231da1e25b0fd6dc665b4efa2b01edd41c19836a45bb99e7973aa99f0d38bb9bcf3601bcb0be7606392ba3eb625f85583dcc678dc54aed73e9e48eeee6783ccc374f3d4e0fb5bc05ee763db1a5eb63eb61fe7b5baa9bd7274bdcde7b6ba3d761f379d9ecf52cbb1eb60)).1
private def s51 : State := .power 6561 9841 7 8 3
private def z51 : Certificate := (decode 4096 (inflate 150 0x2d2063d2dd54ac79b1d1aed47b750c1860d80b01f5dc9031ba589f5b018e4ae8fad819b54cf105c3dcde1be2060de5707aee92af3b99d78633d3c5ee67559edb7584f966e87a558bcec78637c9bd5d60cd5e71919fa92ebb1e43b19a4c458ad9ee8931bed082baeff2e140c730aad27b7518f1704522a0f9116c3ebb3c4b69c37882ad86f731feb88068fc34ac077731d075f2d8f9d913a4b31ef10570f5b6cfb4bdd767a56bb5d4ab)).1
private def s52 : State := .power 6561 9841 7 5 3
private def z52 : Certificate := (decode 4096 (inflate 154 0x13ee87f86dbcc36eaf1e2e30c725b3501baaea2c36eaf1e13e9ed165f255594dee63e278600629cc4e92b63eb65c77f74d419e7b6ae1cb07b58af35cde079e1e2e141f483d01aa0edee674186d9fab71bb998306f2b83e76378f5de5561bb98f01579dcc0ff2a9b5f8bf5c3dce6f83f954d6f17da3cecf1434c6199ae84c0cd5a0cb827fba5585dbabd71b7956676ea0c7aeac2ac1ee6679ff1e2e7552b93e76019e9663d77956d46177331f4ab)).1
private def s53 : State := .power 6561 9841 7 2 3
private def z53 : Certificate := (decode 4096 (inflate 111 0x33de47f4f5861dcc959943eee8cb0e13bde5c9391c0a70c06f3485ab5aef738bf964f733a1a0d26d852367cefacea5b4edd5ad56dd9ab3cf01e03a79e7fc0f653ffe37807afa0171b05de3d7544216af73bdcc2fe593dcdafd63aecbed37d2ac1eeb2fa7d339137b5d767e5eb657c5e763d4acf759b35d4cc799e96f5d)).1
private def s54 : State := .power 6561 9841 11 4 3
private def z54 : Certificate := (decode 4096 (inflate 12 0x1ebb5de667b3d57aed76bb5daeb)).1
private def s55 : State := .power 6561 9841 11 2 3
private def z55 : Certificate := (decode 4096 (inflate 13 0x3e7badd6eb75badd5aef3799d5aeb)).1
private def s56 : State := .scan 6561 9841 7 4
private def z56 : Certificate := (decode 4096 (inflate 95 0x11fc1f67d9f1ff089e260aaf23bdccc3cd77f03d6303a06e9e103a3c3d89aa3466af1e5079e17d3c0780e9e79ff03c3c3cbaa4b055791dee6f3c3c7941e785f4f01e03a79e7fc0f0f5d52582b92b99179b035cde079e1e3ca3d55116f73bbacbad97d2cdde7b3d8f4ca95)).1
private def s57 : State := .scan 6561 9841 7 4
private def z57 : Certificate := (decode 4096 (inflate 1 0x1f)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s57.Closed := by
  have h0 : s0.Closed :=
    checkCertificate_sound z0 s0 [] True.intro (by decide +kernel)
  have h1 : s1.Closed :=
    checkCertificate_sound z1 s1 [] True.intro (by decide +kernel)
  have h2 : s2.Closed :=
    checkCertificate_sound z2 s2 [] True.intro (by decide +kernel)
  have h3 : s3.Closed :=
    checkCertificate_sound z3 s3 [s2] ⟨h2,True.intro⟩ (by decide +kernel)
  have h4 : s4.Closed :=
    checkCertificate_sound z4 s4 [] True.intro (by decide +kernel)
  have h5 : s5.Closed :=
    checkCertificate_sound z5 s5 [] True.intro (by decide +kernel)
  have h6 : s6.Closed :=
    checkCertificate_sound z6 s6 [s1,s3,s4,s5] ⟨h1,⟨h3,⟨h4,⟨h5,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h7 : s7.Closed :=
    checkCertificate_sound z7 s7 [] True.intro (by decide +kernel)
  have h8 : s8.Closed :=
    checkCertificate_sound z8 s8 [s7] ⟨h7,True.intro⟩ (by decide +kernel)
  have h9 : s9.Closed :=
    checkCertificate_sound z9 s9 [] True.intro (by decide +kernel)
  have h10 : s10.Closed :=
    checkCertificate_sound z10 s10 [s9,s8] ⟨h9,⟨h8,True.intro⟩⟩ (by decide +kernel)
  have h11 : s11.Closed :=
    checkCertificate_sound z11 s11 [] True.intro (by decide +kernel)
  have h12 : s12.Closed :=
    checkCertificate_sound z12 s12 [] True.intro (by decide +kernel)
  have h13 : s13.Closed :=
    checkCertificate_sound z13 s13 [] True.intro (by decide +kernel)
  have h14 : s14.Closed :=
    checkCertificate_sound z14 s14 [] True.intro (by decide +kernel)
  have h15 : s15.Closed :=
    checkCertificate_sound z15 s15 [s14] ⟨h14,True.intro⟩ (by decide +kernel)
  have h16 : s16.Closed :=
    checkCertificate_sound z16 s16 [s11,s12,s13,s15] ⟨h11,⟨h12,⟨h13,⟨h15,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h17 : s17.Closed :=
    checkCertificate_sound z17 s17 [] True.intro (by decide +kernel)
  have h18 : s18.Closed :=
    checkCertificate_sound z18 s18 [] True.intro (by decide +kernel)
  have h19 : s19.Closed :=
    checkCertificate_sound z19 s19 [] True.intro (by decide +kernel)
  have h20 : s20.Closed :=
    checkCertificate_sound z20 s20 [s19] ⟨h19,True.intro⟩ (by decide +kernel)
  have h21 : s21.Closed :=
    checkCertificate_sound z21 s21 [] True.intro (by decide +kernel)
  have h22 : s22.Closed :=
    checkCertificate_sound z22 s22 [] True.intro (by decide +kernel)
  have h23 : s23.Closed :=
    checkCertificate_sound z23 s23 [] True.intro (by decide +kernel)
  have h24 : s24.Closed :=
    checkCertificate_sound z24 s24 [s22,s23] ⟨h22,⟨h23,True.intro⟩⟩ (by decide +kernel)
  have h25 : s25.Closed :=
    checkCertificate_sound z25 s25 [] True.intro (by decide +kernel)
  have h26 : s26.Closed :=
    checkCertificate_sound z26 s26 [] True.intro (by decide +kernel)
  have h27 : s27.Closed :=
    checkCertificate_sound z27 s27 [s25,s26] ⟨h25,⟨h26,True.intro⟩⟩ (by decide +kernel)
  have h28 : s28.Closed :=
    checkCertificate_sound z28 s28 [] True.intro (by decide +kernel)
  have h29 : s29.Closed :=
    checkCertificate_sound z29 s29 [] True.intro (by decide +kernel)
  have h30 : s30.Closed :=
    checkCertificate_sound z30 s30 [s29,s28,s27,s20,s21,s24] ⟨h29,⟨h28,⟨h27,⟨h20,⟨h21,⟨h24,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h31 : s31.Closed :=
    checkCertificate_sound z31 s31 [] True.intro (by decide +kernel)
  have h32 : s32.Closed :=
    checkCertificate_sound z32 s32 [s31] ⟨h31,True.intro⟩ (by decide +kernel)
  have h33 : s33.Closed :=
    checkCertificate_sound z33 s33 [] True.intro (by decide +kernel)
  have h34 : s34.Closed :=
    checkCertificate_sound z34 s34 [] True.intro (by decide +kernel)
  have h35 : s35.Closed :=
    checkCertificate_sound z35 s35 [] True.intro (by decide +kernel)
  have h36 : s36.Closed :=
    checkCertificate_sound z36 s36 [] True.intro (by decide +kernel)
  have h37 : s37.Closed :=
    checkCertificate_sound z37 s37 [s36] ⟨h36,True.intro⟩ (by decide +kernel)
  have h38 : s38.Closed :=
    checkCertificate_sound z38 s38 [] True.intro (by decide +kernel)
  have h39 : s39.Closed :=
    checkCertificate_sound z39 s39 [s38] ⟨h38,True.intro⟩ (by decide +kernel)
  have h40 : s40.Closed :=
    checkCertificate_sound z40 s40 [] True.intro (by decide +kernel)
  have h41 : s41.Closed :=
    checkCertificate_sound z41 s41 [] True.intro (by decide +kernel)
  have h42 : s42.Closed :=
    checkCertificate_sound z42 s42 [s41] ⟨h41,True.intro⟩ (by decide +kernel)
  have h43 : s43.Closed :=
    checkCertificate_sound z43 s43 [] True.intro (by decide +kernel)
  have h44 : s44.Closed :=
    checkCertificate_sound z44 s44 [] True.intro (by decide +kernel)
  have h45 : s45.Closed :=
    checkCertificate_sound z45 s45 [] True.intro (by decide +kernel)
  have h46 : s46.Closed :=
    checkCertificate_sound z46 s46 [] True.intro (by decide +kernel)
  have h47 : s47.Closed :=
    checkCertificate_sound z47 s47 [] True.intro (by decide +kernel)
  have h48 : s48.Closed :=
    checkCertificate_sound z48 s48 [] True.intro (by decide +kernel)
  have h49 : s49.Closed :=
    checkCertificate_sound z49 s49 [] True.intro (by decide +kernel)
  have h50 : s50.Closed :=
    checkCertificate_sound z50 s50 [] True.intro (by decide +kernel)
  have h51 : s51.Closed :=
    checkCertificate_sound z51 s51 [s50] ⟨h50,True.intro⟩ (by decide +kernel)
  have h52 : s52.Closed :=
    checkCertificate_sound z52 s52 [s43,s40,s42,s47,s46,s44,s45,s49,s48,s51] ⟨h43,⟨h40,⟨h42,⟨h47,⟨h46,⟨h44,⟨h45,⟨h49,⟨h48,⟨h51,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h53 : s53.Closed :=
    checkCertificate_sound z53 s53 [s18,s17,s16,s30,s39,s37,s32,s33,s34,s35,s52] ⟨h18,⟨h17,⟨h16,⟨h30,⟨h39,⟨h37,⟨h32,⟨h33,⟨h34,⟨h35,⟨h52,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h54 : s54.Closed :=
    checkCertificate_sound z54 s54 [] True.intro (by decide +kernel)
  have h55 : s55.Closed :=
    checkCertificate_sound z55 s55 [s54] ⟨h54,True.intro⟩ (by decide +kernel)
  have h56 : s56.Closed :=
    checkCertificate_sound z56 s56 [s55,s10,s0,s6,s53] ⟨h55,⟨h10,⟨h0,⟨h6,⟨h53,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h57 : s57.Closed :=
    checkCertificate_sound z57 s57 [s56] ⟨h56,True.intro⟩ (by decide +kernel)
  exact h57

private theorem close0 : (State.scan 6561 9841 7 4).Closed := allRoots

private theorem allBranches (r : ℕ) (lo : 4 ≤ r) (hi : r ≤ 11) (count : (fun n => n ≤ 6) (r+2)) :
    Search (3^8) (powerSum 3 8) 7 r := by
  interval_cases r <;> first | exact close0 | omega

end OddWeirdNoFiveCertificateArithmetic

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro b q j value noFive base prime coprime largest
  dsimp only
  intro bound odd many count deficiency primeEq positive small
  have branches (r : ℕ) (lo : 4 ≤ r) (hi : r ≤ 11) (kept : (fun n => n ≤ 6) (r+2)) :
      OddWeirdNoFiveCertificateArithmetic.Search (3^b.factorization 3)
        (OddWeirdNoFiveCertificateCoordinates.powerSum 3 (b.factorization 3)) 7 r := by
    rw [value]
    exact OddWeirdNoFiveCertificateArithmetic.allBranches r lo hi kept
  exact OddWeirdNoFiveCertificateArithmetic.noFiveTinyImpossible (allowed:=fun n => n ≤ 6)
    branches (by omega) noFive base prime coprime largest
    (by omega) odd many count deficiency primeEq bound positive small
