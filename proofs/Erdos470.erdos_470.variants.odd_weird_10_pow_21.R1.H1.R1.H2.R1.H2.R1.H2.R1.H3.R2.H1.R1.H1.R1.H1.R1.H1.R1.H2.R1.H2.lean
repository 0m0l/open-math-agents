import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
For three-adic valuation 11 without a factor five, successive
prime floors bound the remaining size and abundancy. A large common
divisor of a prefix and its divisor sum excludes a small positive excess.
The final prime is unique and the remaining prime powers are checked by
the excess recurrence. Lean checks the supplied finite certificate.

Research by Maurizio Parton with Codex. Uses the coordinate lemmas from
#15985 and the arithmetic criterion of the direct ancestors.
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

theorem noFiveTinyImpossible {b q e : ℕ}
    (branches : ∀ r : ℕ, 4 ≤ r → r ≤ 11 → Search (3^b.factorization 3) (powerSum 3 (b.factorization 3)) 7 r)
    (vLo : 8 ≤ b.factorization 3) (noFive : ¬ 5 ∣ b)
    (base : 1 < b) (prime : q.Prime) (coprime : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q) (repeatPower : 2 ≤ e)
    (odd : Odd (b*q^e)) (many : 5 < (b*q^e).primeFactors.card)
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
  apply branches _ slotsLo slotsHi ys rfl q e repeatPower fits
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
  #[(0xaaaa,2), (0x5555,2), (0xaaaaaaaa,4), (0x55555555,4), (0xaaaaaaaaaaaaaaaa,8), (0x5555555555555555,8), (0xc18,2), (0x1830,2), (0x555555,3), (0xc60,2), (0x630,2), (0xaaaaaa,3), (0x1860,2), (0x618c,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16), (0x3060,2)],
  #[(0x8630,2), (0x618,2), (0x6183,2), (0x3180,2), (0x1863,2), (0xc618,2), (0xc183,2), (0x55555555555555555555555555555555,16), (0xc306,2), (0x1bd5,2), (0xc603,2), (0x18c,2), (0xc063,2), (0x5555555555,5), (0xc18c,2), (0x3186,2)],
  #[(0x30c,2), (0xdea,2), (0xaaaaaaaaaa,5), (0x60c,2), (0x3063,2), (0xf555,2), (0x3183,2), (0xf55555,3), (0xc186,2), (0xfbb0,2), (0x7aaaaa,3), (0xc318,2), (0xaaaaaaaaaaaaaa,7), (0xfdd8,2), (0x55555555555555,7), (0xc181,2)],
  #[(0x61830,3), (0x30c618,3), (0xaaab,2), (0xc060,2), (0x183,2), (0xc31860,3), (0x555555555555,6), (0x6f55,2), (0xdeaaaa,3), (0xc60c,2), (0x18630c,3), (0xc0c,2), (0x63018,3), (0xc180,2), (0x3030,2), (0x180,2)],
  #[(0x603,2), (0x7aaa,2), (0x6180,2), (0x60c18,3), (0xc300,2), (0xd555,2), (0x180c,2), (0xfeec,2), (0xaaaaaaaaaaaa,6), (0x318630,3), (0x618c30,3), (0xf760,2), (0xc18c063,4), (0xc3186,3), (0xc18c0630,4), (0xfbb3,2)],
  #[(0x7eec,2), (0xdeaa,2), (0xbd55,2), (0x79ef,2), (0xc030,2), (0x18630,3), (0x180c60,3), (0x60c60,3), (0x6f5555,3), (0xbd5555,3), (0xf3de,2), (0xeaaa,2), (0x1860c0,3), (0xaaaaaaaaaaaaaaaaab,9), (0xf5555555,4), (0xd55555,3)],
  #[(0x186,2), (0xeaaaaa,3), (0x7f76,2), (0xc31860,4), (0xc60c18,3), (0xc6031830,4), (0xc0c3,2), (0x7bcf,2), (0x3c78,2), (0x3f76,2), (0xe7bc,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,32), (0xbd555555,4), (0x7aaaaaaa,4), (0xe3cf,2), (0x618318,3)],
  #[(0xaaaaaaaaab,5), (0xc3,2), (0x33d5,2), (0x37aaaa,3), (0xbd55555555,5), (0xc1830c18,4), (0x37aa,2), (0x6f555555,4), (0xc1860c0c,4), (0xc79e,2), (0xf555555555,5), (0x7aaaaaaaaaaa,6), (0x60c3060,4), (0xf55555555555,6), (0x7dd8,2), (0x63018c,3)],
  #[(0x19ea,2), (0x618c03,3), (0xc3060c60,4), (0xc18630,3), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,24), (0x555555555555555556,9), (0xfdd9,2), (0x555555555555555555555555555555555555555555555555,24), (0x6183030c,4), (0xc3060618,4), (0xc1818630,4), (0xf79e,2), (0xdd83,2), (0x318060,3), (0x1bd555,3), (0x618c3063,4)],
  #[(0xdd86,2), (0xc183180c,4), (0x6181,2), (0xf1ef,2), (0xc030c,3), (0x78f0,2), (0x3180c618,4), (0x60c3,2), (0x6183030,4), (0x303018,3), (0xc6031863,4), (0xf767,2), (0xc61830,3), (0xc18c0630c6,5), (0x60618,3), (0xadea,2)],
  #[(0x3d5555,3), (0xfbb1,2), (0x30c18c063,5), (0x3fbb,2), (0x3d55,2), (0x1bd,2), (0x7aaaaaaaaaaaaaaa,8), (0x1fbb,2), (0x7bd5,2), (0xf763,2), (0xde3c,2), (0x619e,2), (0xdeaaaaaa,4), (0x618303,3), (0x3eec,2), (0x79e3,2)],
  #[(0xc3060,3), (0xc1830,3), (0xeecf,2), (0xc60c1860,4), (0xc0,2), (0xc18186,3), (0xbf76,2), (0x8dea,2), (0x8f78,2), (0x18c1830,4), (0xeede,2), (0x300618,3), (0xc30630,3), (0xf3c7,2), (0x180618c3063,6), (0xc180,3)],
  #[(0xc183063,4), (0xbeec,2), (0x60c60c,3), (0xc3063,3), (0x60c3060c60,5), (0xf1e7,2), (0x6f55555555,5), (0xc1bd,2), (0x618030,3), (0xdd9e,2), (0x7aaaaaaaaa,5), (0xdeaaaaa,4), (0xf766,2), (0x1bd55555,4), (0x6f5,2), (0xdd80,2)],
  #[(0xc01860,3), (0x6183063018,5), (0x181,2), (0x7aab,2), (0xf78f,2), (0x3180c183,4), (0x303018c063,5), (0xc603183,4), (0xd555555555,5), (0xcf1e,2), (0x30c18,3), (0xfbb7,2), (0xdeab,2), (0xc63,2), (0xdeaaaaaaaa,5), (0xf5555555555555,7)],
  #[(0xc19e,2), (0xf76f,2), (0xc1831830,4), (0x18630c18,4), (0xc030c618318,6), (0xc18183,3), (0x30603,3), (0xaaaaaaaaaaaaaaaaac,9), (0xc6018,3), (0xc31860c60,5), (0x603180,3), (0x7dd9,2), (0x18c3060,4), (0x630618c,4), (0x1bd5555555,5), (0x1eaaaa,3)],
  #[(0x860c,2), (0x180c60c186,5), (0x5603,2), (0x63018c318060,6), (0x3de0,2), (0xc3180c,3), (0xc0600c3186,5), (0xeec0,2), (0x1bd555555555,6), (0x555555555555555557,9), (0xbd56,2), (0x3180c618c030,6), (0x3180c0,3), (0xc18063,3), (0x1f76,2), (0x31ea,2)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .scan 13640319 25509120 19 2
private def z0 : Certificate := (decode 4096 (inflate 85 0x78379774fb086c7c3d225d5a75ec367d4c781e912b91fc9cad6ace07912ad479b4f0f0798b79b02fa5dd3878f7791ed8556776ea3da6ee6671554ae4f9d8f0f1adba7368f0f2a95c9f3b0dd3c3c9297b5c786f2c53cac31b54de1e559edb745)).1
private def s1 : State := .scan 150043509 282726080 19 2
private def z1 : Certificate := (decode 4096 (inflate 119 0x3c50115aa7a61f1e8a4fe6341872b8cef7f9f8e67e28d00295258b9719eee660f326075e1e37bb81eda81f6d823db0ce33d80fc3098c01abc58d3d4c3d9579b561058d3d4c3d9579b561058d386ef3c5b626ddcc746b9d3caa78ea75ed52ba3d761becc94f14f6f1e5d4ab23b7578675e9735c675eba9717e679e5d4aeff56b505707aec3d27)).1
private def s2 : State := .scan 1650478599 3112112640 19 2
private def z2 : Certificate := (decode 4096 (inflate 108 0xf7938111fb6ff39ff81439b362df4d2aff5aab020e188c01af5172f0bddcc6fa7503c78c981d78f740b82a7ca82302c51403638e150ea41a2921812e2d27bbc8f0798b7bc89716918dab5f5f2b9bd77207a9647ced73a7956276eaf1e2ea5627ced8b7a97b5c675eba9a39b5e3d4b5ae33af1ea5707aec3d27)).1
private def s3 : State := .scan 18155264589 34235364800 17 2
private def z3 : Certificate := (decode 4096 (inflate 127 0xe146095d02191eed0627606a19832f209fb032df6b1d828003d8cc0c060aa53bd539004361ec08b005d502b5dadf21ff0efa6957fad5581070c4600c3d8ec5d25473db05de1e1e3c5c6de07d4c06c0ad42eba81c3385195c959be3ac1a7ea9e2e170a306f22704b6f3c54f42ddba963601647d6df6554c9f09e5d4f1a5b19ea68a7b78f4adff0cdbcf52e6b8f75f)).1
private def s4 : State := .power 1240029 2125760 11 2 2
private def z4 : Certificate := (decode 4096 (inflate 134 0x3cfe77319e739934a9dba9630dd5ffe0c1bcae0f5dd055e77379e227b3cecfcc36cfc80e9f399372d777e0db647ced779e9e34b633d4d1a14f3d4e1a1754c9bad86f45330c6fc1c2a0c15e5c8c94f3c33f5070edc01ee773fb75b0cf6f7ddee83d53c5c36a780f078f0dea05de00ca9e3261e078787ae3bcbc0781edeee03d95781e0f03cb43cd87790f1e07b36c3c5ccc5f7737cf6bb)).1
private def s5 : State := .power 1240029 2125760 13 1 2
private def z5 : Certificate := (decode 4096 (inflate 113 0xcf86545d2f79ba79e6c1a934ddcc759d0598f147da0f06306718ae8777335c2830c5cd63eb4f0f24ad3d91f3fd372cb8e0cc1aca2f641ec9c04c54fb4494e9296f335e1eb4f2a958c3834a24e62a78f0f7797bc2d8bcc3c7507ae785ac7d6bc18af4b5ae679e5d4b4f5bbc7aea56ff8ce9e7baa961eb733d8de7b579d8cf32)).1
private def s6 : State := .scan 1240029 2125760 17 3
private def z6 : Certificate := (decode 4096 (inflate 18 0xe9b6f3796e9b6db59eeb75badd5aef333d9eabd)).1
private def s7 : State := .power 8680203 15146040 11 3 2
private def z7 : Certificate := (decode 4096 (inflate 142 0x787b8e01a4ac194b1aaf3862ea6be574f3b18e863d2e13edd4642b8949ca44bf1053268cf1c3dcce204d67eb6dbc78d148ee52e32d42a61ecad6b5103385424d0961ca95cdf3b70a4d2a5797cec60e15cd5617e48f6dd012c707510873aec3c30c8e06c71aa1ca3ff2c8230ac46fb3805cfb81eb8ef23d82a5652309bb869e3db70783d67d440cb9a706dbb2b3855addba9b618f0f6c7aca2ddcccd4421cebb)).1
private def s8 : State := .scan 8680203 15146040 11 3
private def z8 : Certificate := (decode 4096 (inflate 87 0x1d98f0f270222c785c11e362331818c30c4186e85ad38cf54f170da9eebd8eb069e7bbcf153d0b76f30f779e2db0f5a173a3f4874a7da24a7494ead54cd73a3e82b31ea6532e6af31d7678b926d9e7b6d9ed6eaa66b857abf6f3b1bc7a6db77f537)).1
private def s9 : State := .scan 668375631 1275456000 23 2
private def z9 : Certificate := (decode 4096 (inflate 131 0x5c1ea9cc3cc2bd97188beee66b9f7168c9878f6c1700f3160363a0dbd9578db83c1e3c1e07aefc39c57ebb033f13ebbcf4d419728e9713ebb0f07ace79700f1e2ea912ad279b4f0f0798b79b05d522744b58cf170a0e4061ba16b4e7bbc8f0798b7bc89a0fd6db3cf1bd43a7af4819499f70f39c2b0be7631b1d7953843cddcc774f30f0f36a95c9ebb1ba66dc552b19d7b6c)).1
private def s10 : State := .power 60761421 106288000 11 3 2
private def z10 : Certificate := (decode 4096 (inflate 129 0x1afb1c6a87830c0f61105312fd7678934c3e7e36019e455d70cb64d20a501b01225584f36bc784e6e6af6f9daa61e0c306b25757aec3d6d5966d0d558f50e4d09ddd10c11c8341cdf1d8b97c5fbaa60338ce4a3862ebfbf48de450457a1f52c61e0f316f3601e5cf485613f212683452430268619190dae6b15603e64265773558df92f1b51e6c2af2f9d8783d5edd12ebb)).1
private def s11 : State := .power 60761421 106288000 17 1 2
private def z11 : Certificate := (decode 4096 (inflate 69 0x1e7bacd8f5269fddbcb03eb6dfbba559e6dc552e8f9daeb3c70ae6ab0bf247b6e3dd7cc54fbcaa975eb73af4c14f679581ebb0f2f9ef375e3c26e74a7de554baf5a79e75168bdcc2be6f3b199dc)).1
private def s12 : State := .scan 60761421 106288000 11 3
private def z12 : Certificate := (decode 4096 (inflate 109 0x1771ef20fc2fe4ea69ec305e332c36ae1d4d476f0c5de075e1e37bb81eda81e0367db6ba0196c1c60c6e69613ebb18a78783cc5bcd817d3654067aa78b80c37460d3cf0675e54c3d272f7058e8f819e5dcc7770f5b6cd73a3c32e3a8ba696cf3d2de00ac1eb65329f0cbbcde563db6db6d54f1bcde563db6dab52)).1
private def s13 : State := .power 425329947 744281720 11 2 2
private def z13 : Certificate := (decode 4096 (inflate 121 0x15a060c2634437c74d55078436b9de7ed2e7326952cefc307b578ac5e763c22bd5f681ac706061857b177d3f9dae3be66b6931eadeeba51968c2cd3ab048644ab29e6d36cf3dde5e1582b1bd761e1ebb5d50b562f5b0633d8f70cbc3781d7907c8e06c6c6bd7e507a173a3c1e3db53c03d7d2fe9fbb98637e1434f3c43628069397b82c747c0d2ebb)).1
private def s14 : State := .scan 425329947 744281720 17 3
private def z14 : Certificate := (decode 4096 (inflate 75 0x35c7ce2deb9eefb6efeba87a56a7cecf55e70863592e2f9dae36f032e6ae2f9db8aaa5b7adc2bd3053dbcb0f5bbd7adb6a98c19192eebb26553a53ece7a57ff87cde76333b81b6cbbcde563caf57a59779bcacf5)).1
private def s15 : State := .scan 425329947 744281720 11 3
private def z15 : Certificate := (decode 4096 (inflate 115 0x1fb5ec7dc5681e0170a3061238579730c08e46eb8c3956117adf6ea3e7749e84e204b5b49e2a63d73a0061c79b1aaa0674783c7b6a780f63a5bd3862f11f1bdc187e10f656b47bef2bc1edd46752d153e52c2d3099cdcd5c5f3b19f70f3a29585ebb06db8aa6ca7866dc552b19d7b6c38eeb7a8c30770cfcf6f67e640f3b198ced5)).1
private def s16 : State := .scan 20841167403 36471930040 11 3
private def z16 : Certificate := (decode 4096 (inflate 112 0xda8f0631e4a9562f3b1e2cbd161c665c90a3d71873ad2c74aec7d91e0c0cf84158bcec781823d149fcc7cd5cbac33d53987c34675fc3975deee63af0c18961fe1c34fd53c5c2e7ba30742e7dc3ce8a5617aec0d215b7ad060692a65df082e1ed6e9e1badd5aefe716f5c7b3faf5b6d5379ec6ebc7a9e3b6ac7b3db5152)).1
private def s17 : State := .power 177147 265720 7 7 3
private def z17 : Certificate := (decode 4096 (inflate 77 0x3cc58c57ae3dd2cdb7454f3cd9aea558f1ee877c4b4c60cc042d97c93daf65af1434ee92c1755c0c7e184c600dee2e69c0c787ba0cf5320bf25e75f2e1ed6e9e78a0cf4ad4f9d8f6fddd2acf6de7ab8f74b75ea796f32)).1
private def s18 : State := .power 177147 265720 7 1 3
private def z18 : Certificate := (decode 4096 (inflate 124 0x87dc0ff2cda8f0633d4c85e763c45a42aa5e87f193ba4f4271025ada4f6c30f42d96dd4cb8d8720a54446f485693dba9b66752d153e53825a7b19b1d7879754c82f90c995566ee66b9ed871dd035d6374f1edde767a966a46d7e995fa697e985f8f1b755e93e4830de91047a588c678e2a3c3cf0b39e03c074f6f5781e1ec760a72d18edeaae763f1f4ab)).1
private def s19 : State := .power 177147 265720 11 3 3
private def z19 : Certificate := (decode 4096 (inflate 9 0x36f379eabd76bb5daeb)).1
private def s20 : State := .scan 177147 265720 7 4
private def z20 : Certificate := (decode 4096 (inflate 9 0x3f1f3dd6ead779bcca95)).1
private def s21 : State := .scan 3942052191 7831299840 337 2
private def z21 : Certificate := (decode 4096 (inflate 95 0x62314330598071b856228460d5c2e1caced41f100c9e5e23fa58b9621e60bc75a6131e745d00c0bac33d53987d2bbf85064d20d0cf54e61e61b661419230675a6173824cf2480b2f1e0a60067583d48607583d22aa062381e812b0006300a36c2ac0183caa607a96ebf05)).1
private def s22 : State := .scan 3942052191 7831299840 283 2
private def z22 : Certificate := (decode 4096 (inflate 113 0x160dfe721f89ab49a0d3a01c8360186048e873d67c062f172bac68f63830335b7cc9202cb8a604f981188d800c13360a36b76b6d0ff9e30a143e3e0cd8ed68156c4d12cdda8501e05845581b7f9c87e26ad26834e80720d8061815ec3983cd5cbac33d53987d2a773efefbf08b0004720d07c403279788ff490dca8731dab36)).1
private def s23 : State := .scan 3942052191 7831299840 239 2
private def z23 : Certificate := (decode 4096 (inflate 118 0x32480b2e29813e604623600304ce3c188349a23540c60ab933300c21ec3b6c12d6af05cb66660605d619ea9cc3e953b9f7f401078398e8157c183215160c07a596b55bd1fe7683302470af2e61811c8dd726a188644800c60043e1f39a1b051f038bc5cbec7949820c0cd6df32480b2e29813e604623600304ce3d4692c5e2e5738bf9db7d)).1
private def s24 : State := .scan 3942052191 7831299840 211 2
private def z24 : Certificate := (decode 4096 (inflate 153 0x10784f9aaf338f41d8d3fce18c0118a000fa48388c1d8144300c213490c48285310064900c08c0300359c3c5e2eaf3faec00189d00e41b00c30247439ef8b03ec635827606a000e473ec921801330c47212300349e2f178b95ceb470c5e23fd2434c213e6abcce3d07634ff3863004628003e920e230760510c03084c7e4b178bc5cda5ffbc9a0d3a01c8360186048e873df1607d8c6b04ec0d4001c8e7d924300267199761e2e564ad1c635e)).1
private def s25 : State := .scan 3942052191 7831299840 185 2
private def z25 : Certificate := (decode 4096 (inflate 119 0x57266601843d860388c3018068dc2a3400a5446880cccc327a308b00c0d60ebc6c0d76875ad56323fe32af5c99980610f6180e230c0601a370a8d0029511a2033330c9e8c22c0303583af1b0357a2f178b95c08ff5dec2c863004720d13d6f4900c08b0320c60e406279f5aab02740018302671203002300c8344626c690e12d6c90fd2cfb08)).1
private def s26 : State := .scan 259166061 510182400 127 2
private def z26 : Certificate := (decode 4096 (inflate 93 0x14ee25279704ecbc0f6c747da1ee836f1ed80f3afc17d5b3ce81e01046603215c48f8de08de079e38a8f0f3c2ce79754b1580383f4587199720f55af63af03d5a7acb8c107890186f025ba3c3c78c98f606603046019c64c018335bbce90ac0c78ba9587b1e98dab1d)).1
private def s27 : State := .scan 259166061 510182400 97 2
private def z27 : Certificate := (decode 4096 (inflate 145 0x1e01c536931eafb40d63d045cd7a30db05dff43c07ace1e781e1e2e3d53dd06c0a98f3df0e58a7f9218fdfa61f1e8a4d1ab2ec294f428f0f3c2ce780f01d3dbd5e07ad1d4fa3c34917523f9dae141cf25606aac7a8726eeb566df909f6d3c3c3db05dff43c07ace1e781e1e2e3d562e59045827f2107c8e06c71aa1f1e5d053368c628c83e4703638d01a4322822b48fcc0c49a61f3f1b00df1d8297c1eee6601dab08)).1
private def s28 : State := .scan 259166061 510182400 71 2
private def z28 : Certificate := (decode 4096 (inflate 138 0xc723c6c7e0d5497a018133304a2473e6051807468681ac7cbb5bd43fcc78b820e188c50cc16601c6e1588a118325f0018637fe28398c0c3d81c5e2e7f0feeace0171b05df683c7151e0f1e0f03cf03dde4783c7ba1ba48698427cd57a8dad56187f9d8f1930f1ed82e01e62c06c741b7b2af1b70783c783c7d3a968d7830076dc22c01f4b61832dfc088fdb7f9c87c600d80a4439765f6ea60fb08)).1
private def s29 : State := .scan 4924155159 9718974720 97 2
private def z29 : Certificate := (decode 4096 (inflate 123 0xe8dadbe6490165c53027cc08c46c006099c78310693446a8189c40ad6be27e6d18639fcc7cd5cbac33d53987d2a773efe87a918455b41fe76b3805c11ca0ae53edd4c41aa2b24fb7531d9fa3de21e4e04458f2c822b84f4b8319e00ccb11bc0c3c78b8dbc038a6d2631367c0e0a60ecfd293e4e5f9de2e060524180f8e98248009c2c1814161b563b05)).1
private def s30 : State := .scan 93558948021 184686028800 127 2
private def z30 : Certificate := (decode 4096 (inflate 98 0x1981b1c6a87830c482850f18db22e5679ca5819ddf4d2aff5d2c5cae5394c92378df1ccfc51a03c3956c996df335b498f5614615ecba0a5d47bb98d60a67a223bcc042fcf438e7a223bce6c14b14cf44477925c2c6e14c69fd28df052c44f02036ac20c0c600d6684379903e0305)).1
private def s31 : State := .power 13640319 25509120 19 1 2
private def z31 : Certificate := (decode 4096 (inflate 145 0x7973a0c1e3d70a30617b5d5a75ec3f2e61811c8dcaa08c31fe321906066b6f9924046a3336c2ac68fbba2182390683e20193ca8c395c239698c180bbe95c8fb2b40fe025dd387a0e60305529dea9c8021b0f60458013c0c41a7db09c80e7e0c8941e2b0a30000072306000c1bbc4cf4c1499e9803018be6490d718547a8c0018434000cfe7f22c06000c3033f301800c00c1c6801de875aed76b57875fe763e959debb)).1
private def s32 : State := .scan 313727337 612218880 59 2
private def z32 : Certificate := (decode 4096 (inflate 122 0x187b60bbc3c3c781833400aa31bf1056051e51d7985fc6281b0c11dd8643a7be9d40f1e326075e3dd02ef84414bcdf5dc6f7713b219e08bcdb1bc7ae7406f5781e78db83d04568bf215ab3805cfb8fa31e08bfb49bc01669d582f6ab49f3062e1b562c07d9a42b09f901e0f316f3606a23a981856ace0f81a621551598f5cebdadb0cf6374db6dab1d)).1
private def s33 : State := .scan 7215728751 14106543360 61 2
private def z33 : Certificate := (decode 4096 (inflate 128 0xb850d4cf44477907e10c57b2e829fb463cd7b1d781ead01d018f9a01afb053368c3c1889ecf3bd27542e08fe7eb6fb2f03db1d1f687ba0dbc7b605ceba7ba5c4627b3cec9e0acda7e56634489518df2e37542a63d73a037abc0f3de58ae67f3e6344895ed5630065280d5e2cbbc7ae7403cdab082c4c7405b679e5c12a560618607802b3160f809606eac6799b5136)).1
private def s34 : State := .power 13640319 25509120 23 2 2
private def z34 : Certificate := (decode 4096 (inflate 155 0x31e063d565aa2b0db480c28dadab99f8c0031a32561eaf5d54855a9f93688c41fe7e399c5830379679d8f4b8ac4f679de93aa17045bed8f7838ae8a4637ae82f36830045689c6f844a8a567acb9a7b2a1c5a13468942b6060ccc1f24839d8c28000cd4fe6320a1444313b87f43cb719e4f6cb558b00c0d5e8bc5e2f173423e526383c68014a0f4b15c83c323e1349f270223337acba0a7dd187be98b780f2416fe044666f58b9e7467d2a95c9ebb)).1
private def s35 : State := .scan 395569251 765273600 31 2
private def z35 : Certificate := (decode 4096 (inflate 153 0x74341c6018a36c581288880e7f7ffe4eaaac0900300d30306c1813d8955a391b0c58fca06004267d0730182191e0c50000188c0de4504b5dad56723fe3299e888ef20fc2fe4662e5927bb99878deee07b6a0780d9faf6f03c3c3cbefe5474f606f5781e78db83df47ba1ae704571bdba9bec87ace79700f3272a812b89edd4c3dd79af61b3ea7ca5683dba9818da8f2e785b7799119449cb28f1edba54ac037fd5633d5494b06f1e9657b1d)).1
private def s36 : State := .scan 11471508279 22218443520 37 2
private def z36 : Certificate := (decode 4096 (inflate 127 0xd8131eafb40d6383032252a87396c41ead01d018f9a55feb55605061cab6ccb61b0ae25272912e5574838673ee07ae3bc8f0f6c177fd39b053bd40c10cb2f45878efc8dddccc7830e7560848c57b2e5cca6b56700b9f703d77cb8ac67774a20f316183e3a5dd38c5c7098c01abc58d38f3a9683cbaa16ab7bb7578f09cc3f8c7ed0da8f2e785ac5c0c1a926d9f1d)).1
private def s37 : State := .scan 422849889 816291840 37 2
private def z37 : Certificate := (decode 4096 (inflate 136 0x30a1baf30bfc4eef056ed3fb2f03db1d1f687ba0dbc78600de1704774b41e3c3db05de1e1e3c5c6de07d4e550458ed8f131a244a8c6f971753ebb0f59cf2e01e64c0ebc7acb8ed5030dab1603ecbc3be5753bbb543cc5bcd81af6ac74ae27773324d069d718ae87776a9e2e1b562ee0c3f09e37a874f568f57021ea58c3cea0f24e5737aee7d0d956aba92a5ba3c7b6e84232a7a42b18dab08)).1
private def s38 : State := .power 13640319 25509120 37 1 2
private def z38 : Certificate := (decode 4096 (inflate 83 0x53d5303638aeef5d9e0c7aa78d64d5a173c0158374f0c35b6d5603dba9b678187aea59fbd59c546062b05677aec3c7bbcca95adf3b0c6d5afaf95cdebb3c6aba9a02b1bd7630637d187cd65bb999930f59e1062d0b8dbcf52b18e70ab)).1
private def s39 : State := .scan 13640319 25509120 31 3
private def z39 : Certificate := (decode 4096 (inflate 139 0x1878f08ad122556e3c150bdb4f0f21f0d8f87a44ac47b751e3177878f6c1ac96fc0f5e31587ae36f03cf1c547879e1673c0180f0bf381def0d8fdc67916063d60aa5a79e0c7069d44bb05663bb9981973a32b9de7ef301ae095dcd5637418f5de554f5e8ac1f5587c0c1e5baa9bda831863a80cac15c5ebb19b1d1f4158b8dbd252c3de64794cb8d8ebdadacc3d372b0f4cc187baa999a82b19d7b59)).1
private def s40 : State := .scan 13640319 25509120 17 3
private def z40 : Certificate := (decode 4096 (inflate 154 0x7aef0f0f1e2e146428c12037cd9501fd0bbc31f6b1d828003d8cc0c060aa53bd53907cbb0e56393fd766f7542d5691c32bdd2fc378f20c0cd6df32480b2e29813e604623600304ce3c18834980d5e8bc5cae09a3b1d190a636fa6957fad5587458b9cf46303fc04f12937878f0c0bb3325b3e6348554c096c500d274031a42aa61c663abc0c527c9c088fd800c1acc5cac73a7b78f0f171878f6c74349cb0336f0f6b6cfd447578bf2aa7d6f45)).1
private def s41 : State := .scan 2850826671 5654521600 211 2
private def z41 : Certificate := (decode 4096 (inflate 111 0x468014a91c2bcb9860472375c9a8621912003187b36c395d43470047a293f98f9ab975867aa730fa54ec6f22c23807f908349a13bba2182390683e20193cbc47c3d0bc22ddbf9084c3f14189050a1f1f066c76af58ba023400a548e15e588dca3b850c01ac706066b40d2185f9c0c008c6fd8df82c18002879903cdf17)).1
private def s42 : State := .scan 2850826671 5654521600 163 2
private def z42 : Certificate := (decode 4096 (inflate 114 0x2639eae44e0d06934d2146095d02191eed0627606a19832f209fb032df6b8f2a1d6b5626f0ce363a30c060bc75a6131cf57227068349a690a304ae810c8f481eb2e8bc5cac99a387861238579730c08e46eb9350c4322400630021f0f9cd0f596b5ba3f36830650a1f1f066c76b40ab6268966ed42a6934035dad6af51cb43f36)).1
private def s43 : State := .scan 2850826671 5654521600 139 2
private def z43 : Certificate := (decode 4096 (inflate 129 0x11f00430c13e8b002240691e8a815660446300cd8800c7d2404580600c155030008ac9adb0eb5ab0eaff3b03e0e6391e363f06aa4bd00c09998251239f3028c03a34340d63a680218609f45801120348f4540ab3022318066c43d22b5dadd21fa5c7001078398e8157c183215160c6603146d8b02511101cfefffc9d55581200601a6060d830dab08c3c5e2eff3faec3f08)).1
private def s44 : State := .scan 3451000707 6785425920 107 2
private def z44 : Certificate := (decode 4096 (inflate 98 0x73cbafec183781411601f6ea6249b9c8e0406d584415fb4fb075e617f89dde0a67a86bdbc0f3c7151e1e7859cf1efae8ee96039e5d462bd9b158f0f741eab5ec75e77fe5f1e52b1811c91dca10594018e463785aac0ebc3c3cd9f03401818f323c64e028147954b1932a9587b36)).1
private def s45 : State := .scan 3451000707 6785425920 83 2
private def z45 : Certificate := (decode 4096 (inflate 125 0x6aac7a8726848c00d7ac292fb6817054ed133f1468014a91c2983748ba8a8e03a3606c71aa1ca3ff22822b54fcc01df335b498f56f75d28bf5b7aad7b1d781ead01d036a920053d2282392c400d9e777da58efe487a141eab5ec75e07ab40740daa49caf3a1def0d857129394897e20a5e07ee9e07b63a3ed0f741b78f6c0780f1e28690c0a08bc0fb753f08)).1
private def s46 : State := .scan 79373016261 156347522240 101 2
private def z46 : Certificate := (decode 4096 (inflate 95 0x3c0c7e888ef20fc2fe4ea692a872b1cef7a1456a9e987c7a293f98d061cae33bde2557a4f93811163cb208ae13d2e514cf44477907e10de595d58cb40165e8cac0d55e3c760aa0a3c3c3175cb302ed04586c72261dbc895603985fc62bd9b203a3de5650e70b07aa3cab05)).1
private def s47 : State := .power 150043509 282726080 23 1 2
private def z47 : Certificate := (decode 4096 (inflate 183 0x1d7831478f031530619d02eaa42b01edd5e750791fdfe721f89ab49a0d3a0180e4348872e51fa98b55feb556041c3118a1982cc038dc2b5b2ac235ec41edf4d2aff5aab020e188c01af5172f0bddcc77542d580f6eaf5c1350c4f401069f4fd81e38a01a7f158c4fcc06083ed623dade1806f0b825ad74137f9d8794de921a6109f355e671e83b1a7f9c31802314001f49071183b02886018426921801f2e1d6b581bdee615f3a68edeabc3e3d149fcc6db0479d8ace1e7841f85fc9d4d3d860bc0c3ff2c873f6c47d80958debb)).1
private def s48 : State := .scan 4351261761 8481782400 59 2
private def z48 : Certificate := (decode 4096 (inflate 107 0x5c10cb2f45878efc8dddd1aecbc0f6c747da1ee836f4aa08fa7eb6e2ba2be319ebf92bee9e6c0d7b781e78e2a3e0a65a81e21b1fb8cf1bd2c6e4b6b56700b9f703d77cb8ba9f5d8306131a244a55026a61979230652582eab85a2a63d73a0fb1f2901851b61558783d673cbaa16c08a48664303d8f4df1d)).1
private def s49 : State := .power 150043509 282726080 29 2 2
private def z49 : Certificate := (decode 4096 (inflate 122 0xebd73a0c063d3068f4a575bfde6b2752ca58dd28845794e496cee3e3785ab0310aa8ac5daef82b8f74f3603027534f6182f1d6984c73d0c67c0f0e6e0fbb98e8fa65f335b4af414fe7e76b8225f1a6426555d6dea59e3c78c43a11a8ccd8b69f5d9e1e2e170a323f711ecd9934f63a0621151ec0cac3c0652586d58418030c3a0b1d6ebd9715d1ebb)).1
private def s50 : State := .scan 4651348779 9047234560 47 2
private def z50 : Certificate := (decode 4096 (inflate 105 0x1ed866b6931eac28c3b796411b9623db1d1f687ba0dbc7b603c0798bfa3cfb18511ca4c1c3dce46b10546d3c3c0ca4f4235199b15cceee61b3ea63c03a7be8f75ecb8b29f5d862cd3ab0775ab363d542f395ad59c06d58e9d2a0f141c1a746f8eaf35ec367d4c7b1d5e48e4332b41e6c2c759b587b1d)).1
private def s51 : State := .scan 4651348779 9047234560 37 2
private def z51 : Certificate := (decode 4096 (inflate 142 0xf14a88d101999864f461160181ac1d78dc28c1208901a8600fe4ce5e8089428c1460018e0d8360498000083980c0039f8c338309c80e371f0600f6954c4033771f84cce6921915aed76b56155fe763c3020e188c50cc16601c6e1588d5c2e1cee1fb76210d0358e0c0cd6df32480b2e29813e67c0f0e5903f6d0d0987c7a293f98f9ab975867aaa38469d88780f1eb9f716892447edbfce7fe050e6cd88fa55)).1
private def s52 : State := .power 150043509 282726080 31 2 2
private def z52 : Certificate := (decode 4096 (inflate 101 0x1718f5ce8301cebdeae17b7519069d5dcb09f5dcc263ac5598f533490186d8589ddcd597d2b83d767970a0f30c08e46eb9350c43225a08b9d53fba3c6777d34abfd74b172b94f42e36f4c745231bc115c2f6eaf030c743c422b20efa2742f6b49bc3d951831bdc9e1e032e6acbe95c1ebb)).1
private def s53 : State := .scan 5551609833 10743591040 41 2
private def z53 : Certificate := (decode 4096 (inflate 99 0x3c0614ee25247b0882bb74280deaf03cf1b707be98b804117db618a337713b219e08ca96b7ace0173ee07ae3bc9ea08b8db656b56700b9d1f362e27d7606e2a0e4061dbc09e18643ac6d478ac159debb0f1eef32a56b7cecf1b51e2ee8f1edb87b0847fd2a2acea50566de7aaf1ebc6)).1
private def s54 : State := .power 150043509 282726080 41 1 2
private def z54 : Certificate := (decode 4096 (inflate 118 0x363515e5a419063181a4e6030a36b6c36dd7cacf1704363f711ecd993298ca47b68fb44eb8c5743bbaa8c690aa95adf3b1832f415ba3c7ae3a295b9c58ad494c6ded62c518789d7219f362c27d7724e71590eee63715072030dd0b5a71edb83c1eb3ea2065cd3818636aa9c21b6ee661eef2f1754c8f15a3d4c8f15a9298d9e7ba2a7a00ab)).1
private def s55 : State := .scan 150043509 282726080 43 3
private def z55 : Certificate := (decode 4096 (inflate 83 0xe47215bc015909a8ae2d233d53c5c1c640ca64ddda2958debb9f4dcde1e3dd1579a8ac160de3db70180d5e2c69c60675e54c3d272f70582bca9954ac6f3dca9806176d6d812690cc860f67b494c0c75e54e0259479ecf741581bccd25)).1
private def s56 : State := .scan 150043509 282726080 29 3
private def z56 : Certificate := (decode 4096 (inflate 199 0x6df2e08e41a27ade9201811606418c1c80c4f3eb55604e80030604ce240600460190688c4e733c9ed360d073000234039a0180d60a0c12d76b55870fedd461bce8df77331e28ca1c9a13bba2182390683e20193c6f6116cdf6ea1d3dbd5e0787818934277744304720d07890f63b172baae5263be66b6931eadeeba51c322df50068bdce6f87fa1f18cf6aca69b252b19ddd3d61c1e5f747dbbacd079c2ae378e4187957f84f70f7391c0caaba3bf08307949e83187b362ca7d77a53a541812b1bcc8079b4f7151e03b6aadef8ceed15f6eebcf16b2561e3dee85a7e98def45)).1
private def s57 : State := .scan 31359093381 62242252800 281 2
private def z57 : Certificate := (decode 4096 (inflate 103 0x1837744304720d07c403278c785c3957b49d4d3d860bc7583d0b872c00131f3572eb0cf531b4117400c2850f8f83363b5a05ee08b03041819adbe6491f03c28021f1f066c76a061ec0e0a80a0572ea189bc1500188c50cc0cf972035b23181be3a58879825121812b00d23e69581807558f61105)).1
private def s58 : State := .scan 31359093381 62242252800 211 2
private def z58 : Certificate := (decode 4096 (inflate 116 0xc4628660b300e370ac4508c061acc5d347f5d80269ec305e3ad30988180d198ec5d787f5d83263e6ae5d619ea9cc3e9521914398c3fc800c014a91c2bcb9860472375c95985d548872c11fa9e9232293f98f9ab975867aa730f30af70ed03faee460cfe4ea69ec305e3ad301bcb21cac9e482850f8f83363b5a055a317d8b99dab05)).1
private def s59 : State := .power 1650478599 3112112640 23 1 2
private def z59 : Certificate := (decode 4096 (inflate 113 0xf09cbc0c36a18a780063918cebec8a3c3c311690c2d810f6f4c8060692980f4b785c117169185bf317d2c84e8ef741fb40d63830335b7cc9202cb8a604fbbd845e03f368fed7efd30f8f4503d2c822e13fc918a320f91c0d8e343d8ec1591477ba180124dce44c3b7f3c3c317518af63a609f6ae00b0065d9583dba7e4debb)).1
private def s60 : State := .scan 51164836569 99587604480 41 2
private def z60 : Certificate := (decode 4096 (inflate 102 0x1e0608e41a0f88064f2f11fe921a6109f355e671e83f7ad6b427f84790fcd6d263d5f6e9a08e2b15821231b6165bebb180626bc30f489582f6ea3316f3601e5c11a0c7fe58af67b75781971b0d9f531e01d7b1d2bb1fef899adf4e9506f00f3cc3b6acd8e874f49cb00c90aa962e177c051f36)).1
private def s61 : State := .scan 1650478599 3112112640 37 3
private def z61 : Certificate := (decode 4096 (inflate 140 0xad1e2491167c753dd70360204e0b10f1e2e3dce47032aae8ef5200897c7be63a84aea63d73a01e71e954095e4fe7e265661755c147cc88ca0192185ac2d3530f655e6d58415ddebb3c426a2acea690ac0c8c965797a2cbbfb53a30a1e44ae47e30071160d64b0c03795abcbc984c5860f8e9588eee6600e12c3952dfd68141c2670ac6f031eb6c3045b1c56300c1ed25300625173558c1ed372b03cb359)).1
private def s62 : State := .scan 1650478599 3112112640 29 3
private def z62 : Certificate := (decode 4096 (inflate 122 0x6decac2b891fef96c1eee9c8c5028188457b4c7963d25b3ba4b003067a42b0310a634972e7a564657b2e2c8f9daefb4432352a56bbdba9bf0568f00fa601a432c560bf9ec39d07a16ae67b7537e01e0f316f3604663a589dc7e4e56300306f32180cdbcac7acb9c7bab387a126086c7c0118ffd217b690c4cecd14b6ab2e51d3476d1ed707aec3e55)).1
private def s63 : State := .scan 18155264589 34235364800 37 3
private def z63 : Certificate := (decode 4096 (inflate 91 0x3c32e09c33f87b9c8e065504573bdbabce4538c118064de0a75a80c26344b7c8690ab19ea6f21894032430b57b7cecf170a3031774031a42aa60a3cabb7815e7486f1e18312c3fc38742e3d549a54b741f768a583ddb58eac78b8e7376cfccad0f75bd48ad25)).1
private def s64 : State := .scan 18155264589 34235364800 29 3
private def z64 : Certificate := (decode 4096 (inflate 128 0xc5e9127ba79d9306181ec74beef7731d1f1189ecf3a01b64153bdb400c29dc48fc9e0a8dd0b85191fb8cf22da65582def0d9183292c08cc74b13ba4b05d50258182329e962f2fcf14f0324a5647aeea734abfd74b054751de191c0d8e3543947fe915d44cb5e2e30652a23139ce9956f3f0cc2634437cd9e3291862a2b7b744b666c095ddfe403a0ab2fa5707aec3e55)).1
private def s65 : State := .power 1240029 2125760 11 4 3
private def z65 : Certificate := (decode 4096 (inflate 132 0x1b79e6cf2a9ed761bec8c53c308b0620d8e2fe9e1237558f63a5cd74507b082f6eb26075e1e37bb81eb857b056051de6dcd39e1e6c6034856c0fa5c7a47ee3cafd7740abd272912a349e0a5a27fde514cf444779ee829651eee8c6c335b498c4fbd045691def0debcc3e71490c2eba41968029dc48f8c6b7048c6e62df82b4d00c19b0b02512aaa54560f6bd414bbc13e954f6bb)).1
private def s66 : State := .scan 4658788953 9136516480 71 2
private def z66 : Certificate := (decode 4096 (inflate 115 0x3022b54f4c3e3d149f8c18d198bbb28ede060f5c7791e1ed82effa1e03c78de4663b055851e7975fdd36f5053868f7713d9e740f0b822f76c60319e5c03cc981d7878dec1165b6a6dc67916063d60a6619b78f00f1e1ed82ef0f0f1e6d59715819bb89ce633362ca31e01e3c3dd06debdac2c10918dd0ac600664e82b07aa6dab2e)).1
private def s67 : State := .scan 306287163 595212800 43 2
private def z67 : Certificate := (decode 4096 (inflate 130 0x3c30636fa6957fae966d053fe8c62ef03af1ee817054c787b60b8d8fb8ad03c02e755439b5623db05de1e1e3c5c6de079e0c7b4988c6e98521d3c3c336f1e01e3c3db05de1e1e3cdab2e2b25ddccc0cb86d58b01f65ef485594f990798d10df1d2b09ddccc78b86d58b01b3e6c7ca8418c1668a72979693787b2b5ab3c75c329d53c5c2e75ebaa16ac6f00cf4b31e74c797d)).1
private def s68 : State := .power 16120377 29760640 19 1 2
private def z68 : Certificate := (decode 4096 (inflate 101 0x1eb3c8e63a2918de08b4db5c67560eeb566c9994c6b3cc3f76ae44ab23f24611c8341f100c9e5e23fd2434c213e6b6e115a93c338d8e8c33a337713b219e08ad17e301e3d70a33763147cd8ac67d90dd0768d78338c9ebdab7fc674f70223f6dfe721f89ab49a0d8ec3959774f3e9581ebb)).1
private def s69 : State := .scan 16120377 29760640 29 3
private def z69 : Certificate := (decode 4096 (inflate 136 0x31ec21a37813a25bed952b4be7686770cedda9158df07184e1636931f643d673cb82fa59d3c6e28069397b82c75e54c3d272b2bd760c3c3dd54af4f9da2406929b29e3c3cd6d863d3349d300303495e6ee8c1e95b5b63a0507d353b7531d95533cf53218032325767aec3c3d752adcedd4db1d1e79adab53e76065c8b2bc78ba9563033aa99e3d2b19d7a5977c04c6c7599e9663d763795925)).1
private def s70 : State := .scan 16120377 29760640 17 3
private def z70 : Certificate := (decode 4096 (inflate 178 0xe9e06b825709944a958477bc4ac1719e45a5502572bf200ce4538c6d59b15a0f1189b1afa86000c26e59adc1163eb4f7d27534f6182f1d6984c73d5c89c1a436b790fdba8f2fc01585f3b19dc2bd7031ae30afc3d69ec3834ea25d82b31ddd189dddb3f0b572f5b2bd70a0fda06b1c1819adbe6490165c530ebf872b3ef42e7406f5781e78db83c3d73aaa08b6db06275c88f73a5c99a78f531d90f59cf2e0bdadad218d543e1a37b810f980db71e0613855addba981ba3c7ae3a2958de1e3dd45597a6baec6325)).1
private def s71 : State := .scan 2724343713 5059308800 19 3
private def z71 : Certificate := (decode 4096 (inflate 128 0x3cbb0be7633a3c3d0fc1527c9061bd2208f4b1031e14ee252797045ded806d531d41bc0c33af317719e458f5047e619c121563019f530607a16cf3cb9d6f045d7adce9e186cf3ba582a228ef17030312c3f71588eee8e663bcb0635e8b1ae63af0f36a3cb9e00ab7be403183bbbaddccd7787b8abdb0b9696309b958c2ec9c2ac3d0ca8ba7983363aa96eaa61b6dad77)).1
private def s72 : State := .scan 400529367 765273600 23 2
private def z72 : Certificate := (decode 4096 (inflate 135 0x3c5073b18500019a9fcc6414288862770fe8796e33c9ed96ab1601c8c0018999821ec0aa78818060047e13350c4f401069f4fd81e38a01b49878bc5e2f175b8fddccc0c4363e1e85b730c9eb39e5c03cc981d78f5972e69e18c4186d85723ecad13a893563ad1a79e37a874f56b51032f69c013918a3e10ab77331980690aadcedd4c64e82bef5a0c0d254f0f5d4ab19b1d1f014f0f4b36c)).1
private def s73 : State := .scan 21080493 38263680 19 3
private def z73 : Certificate := (decode 4096 (inflate 122 0x1e28f0c59a7560eeb566c7aa86be0cc1aca2ddd38568f5b11e926e5bd226f6197861b562c0118ffd217b691e49222c785b57983363af0f2ea9905f9ec1a91651f6d568f5b2bf279d830f14181a4af377781eeaa6f4c8636aa987a4e5ee0b7831263d4c82edd4c64e82bebf061bcbcf5a79e6d52c1bcf4cd77c04ac60633d9ea981bab3fc636aaf4cd25)).1
private def s74 : State := .scan 6808999239 13052166400 29 2
private def z74 : Certificate := (decode 4096 (inflate 132 0x1e18c03522f03ddd2b84ca299e888c62f58541ca4799303af0f1bddc0f6d527829ccfced70a306006c042de52d679e0c1c3dcb3e0a5a2faec798b79b035ede079e5d548559cf531594032430b585a6b43c78b85df0340e86d47973c2dbb4b31c4583592babd763db71e1ef0b7aea755d4952acaf9084b0f9acb773187b6e3dd7d97b20f7157b6158df8c6c7a916327415606db36c)).1
private def s75 : State := .power 358368381 652608320 19 2 2
private def z75 : Certificate := (decode 4096 (inflate 138 0x3261ea0abc7ad878a0e8d0d07c0cae53eda3249b9c89876f0456bbdba8fd84363e0f8e95c8fb20649a43327bb75799783ce156b7e7ce46359354a4cf0279b751f57a4f93811199bd62e79d19e03116e5ab50ef730a1baf30bfc4eef056eca7114a035f4bfa719c56500c90c2d6169a9878f7452bbbd77063181b9a76d0af2a61e952b1be7601c1d8da02b2bd7618ea0f5cf0b72d2e32661ec0dcebb)).1
private def s76 : State := .power 358368381 652608320 23 1 2
private def z76 : Certificate := (decode 4096 (inflate 138 0x7aef2a98d87098c01abc5777aecf06388b06b25757aec3c18bb2ebd6ef3d33eb0561e18f30c6fc2869ecf3c6f50f747dee8610d0c5ddb7b23c56879272babd761e0c5d975ebb7154bbae0c19d54b74f2b1ec7a67c211f119449cdda1b554e025677aecf779e2c2d9be1f6ca95a5f3b0f6dc789396b83930f1ee70ab0bb7502863d2b13e76deaa9657e6f1e24ae37771cde3d2db3cacf75bade00ab)).1
private def s77 : State := .scan 103568462109 188642068160 19 3
private def z77 : Certificate := (decode 4096 (inflate 97 0x1930359e54af1eb61e030a7712923d84415dbdb430626bc300ede90ad67b751e0c9341bdc5fe0bc0c71163c2dabe13c49a43324bf24798eac95d3cec0f3c1fbae3d9eebe8f0c60eb05637aecf6c746062b05ce09e1bc79752bffc7b6dd17e47b43b757a615eb0f75a861ec8ad25)).1
private def s78 : State := .power 1240029 2125760 17 2 3
private def z78 : Certificate := (decode 4096 (inflate 111 0x5c6fb3c0dd060d77c04bc7b59879e6cfa98f00e86848c57b2e5ce85c31086f34f54f0db1d7953952e6fc0cc7260f63785aad9e760c3c6210de69ea526741f4d4fc91bade00ab18bbcaa573f07d5e3d6ce4c32ef2b83d767a6f1e1bcadff0cdbcf52e6b8f4ad718f5d4e1d48f5de5561eeb50c37731d54de3d379bd32)).1
private def s79 : State := .power 23560551 42515200 23 1 2
private def z79 : Certificate := (decode 4096 (inflate 110 0x2e3633c19e553c76d3cf551bbaa2c7460c26e59d71bc794178f84786f2b23d763d779591ebb0f2a958788c49526ee631e1ea5627aec37d9552f0fadb61c6547b23cba9697e679e5d4aeff0f6b6b03186dae8f5dd9cae8f5dd9cae8f5d8f5cf5251bb98c306f2bbfd5a7a9707cedb53d4ae0f5d8f1eeaa60ea5bd32)).1
private def s80 : State := .power 1240029 2125760 19 3 3
private def z80 : Certificate := (decode 4096 (inflate 80 0x30319ea68edaa962ea56079e6d52b0f5ce9e5589dbabc7baf4b43e76ba9583d759edb6d692a0dbcf52b7d3b8676eaf5ce9e5589dba8f3dd05587830545d3e11e74c4edd5ebbc18f52ba3d763d73aa9a3a9a2a3cf6d67badf3eab)).1
private def s81 : State := .power 1240029 2125760 19 1 3
private def z81 : Certificate := (decode 4096 (inflate 71 0x3d86d61e1bc18f52c8f9daea561e061372f8f9db6e2a9b3b68c184dcb3ae378f282f1a5b799b5b58b9d1fa43a53cf6c67ab8ddcccc5bd4ac8f5d87954ac3db796ebd5e9bc6eb7cfaac7c3d76bb5d4ab)).1
private def s82 : State := .scan 1240029 2125760 13 4
private def z82 : Certificate := (decode 4096 (inflate 94 0x2ef3359c3c3c304a299e888ef30102823d2c5a2be6680138aeaedef0d85457440690cb1582fc8030073a0f42e56675bc11757e33a19e1e0802b3fc639cbc2737357b7cec786f7d1872a72e6e00c14799866cf2afe87aeb1bc2d563e3f958c2fd35bcdecf9779bcca55)).1
private def s83 : State := .scan 2959949223 5816079360 71 2
private def z83 : Certificate := (decode 4096 (inflate 106 0x73f98f9ab938822ec1fccc99e03c074f6f5781e8349a13bba2182392185c39c36284d27c9c088fdbdf0e63588c1c4a4f9380068ccba0ad8a3b0d814ee2524180f847e5eeee6619d3df4ea078f19303af1ee8177c220adda7b780030a7710635982a60063c3db05de1e1e3cfb1f2f8de8cdf478af6b305)).1
private def s84 : State := .scan 95482233 181752480 37 3
private def z84 : Certificate := (decode 4096 (inflate 190 0x361aa18a3c197a2b93d763363a0e1349f270223f6a0c395ea7e63cef23c3db05dff43c07ace1e78654df1dc298f42ef1e1ed82ef0f0f1e2e36f03ea60367c220abd94d529dc48fdce08ae37b7537e0ad1e01e3c3db05de1e1e3d60a8594cc68912a31be5c6ea830275c8e3cd9307898e80b28cc583e0259778f5d50474bdcc2bc78b8e354cbe66a835d2dd2d8d31d148c6f04570bf92f03787a233590c898986703019f2e2caf062e36f031e78a8adedd18677818f030b9e7e16ac63a0c315a1e0de17e0c9954ad4166db8f0f799035de59a918dab08)).1
private def s85 : State := .power 8680203 15146040 11 3 3
private def z85 : Certificate := (decode 4096 (inflate 107 0x64e22c7a91c2a03140a0f2ac61e578b1c10c6558c3db0b0e567b954701f372b5f5cebb0f3c518300f06226deb41823c067837adbe757e307863c4f9243225d17dbb1060426514cf401b1d053968e0d33e2526432caa6461a0f9b7caaf1fffc0959ff814117169b387879eac531abc5833c0158315ecd9cebb)).1
private def s86 : State := .scan 2508578667 4649834280 29 3
private def z86 : Certificate := (decode 4096 (inflate 135 0xf1ea6f8670f73168cc14ba5f5d81a4d068a48604d0c33be132b1bc2deb9b4f42670c5d4d7cdf531eb9d01bd5e428c6d59717d3ebb0f54c3d9579b56105777aec192684ce156d76ea6dbc3db71e6c2b9bf0331c9ba29587bc29372d77eb71d5e70be3eb6e8a8f1edb8f0f3af97b82308f062b05617aec6e8303495e6ee630f0f6de9919f9fdc0f74cf5320f06d9fa44c3799e5b6a99d3745)).1
private def s87 : State := .power 8680203 15146040 17 2 3
private def z87 : Certificate := (decode 4096 (inflate 134 0x1ae15e1e0df061bdb0acde760f0183147954b1a7e181b1c5717aef408031c4670f57b987e18e59fde6f594033e6f592caf1e2e15e494faee66b80c11e83b1a7f9c31802314001f49071183b028863a2e1cae087faec3c18bafefd37281e144729e859757485586f98f367d4c78074f0f0c0315ecb973290c4eb90cf9b1caa0c740a0e12c3952ac628f1edba02561e1ec6f225b6a5d4ab)).1
private def s88 : State := .scan 8680203 15146040 11 4
private def z88 : Certificate := (decode 4096 (inflate 147 0x1de63ca987b2af3a24d63543c1862414287c7c19b1e3cda2e625faec1942be66b6931eadee08af23bde2546831833bd27541161b0cd00271709a4f2561e912ae0c314f52208b8b498c30f0630f21e615e0c57b366dbb999d40c4628660b300e370ac4508c192f800c31bff141cc723c6c7e4322b5aac68ff3b2fcaa5757aec1f4538ee8f8de0018cf4b4f5ba99f37303d8f4b30db6daa5943accf0cfd41c29ed54dd459f01)).1
private def s89 : State := .power 668375631 1275456000 29 1 2
private def z89 : Certificate := (decode 4096 (inflate 115 0x3c0c063db0c32e01e0c5c7713d2fd3f8c8cb728e0d7719e9660633d4ae5394b1e170472619ce8f078f0c13a9a7b0c178eb4c2639eae44e0d21b5bc87fc979b00312b035563d4393427774430472db0e5fa7f930987e0a93e4e073a5d054c51fb5fbf4dca11052c41bf7e919d7f0b0731cd0300603c2d560c00d48b01e7ac5cbba7)).1
private def s90 : State := .scan 20719644561 40814592000 79 2
private def z90 : Certificate := (decode 4096 (inflate 113 0x18dad02ad89a259bb50a9a4d2146087d90c6008e41a27ade920180c785c12d6ab3e3fced9579c7b1be399f8a3400a501b970e59a7dbabc30527c9c088fd83caa872ad3386778f38949f27000d1997415b14703af0c126987ce75f8829e3463c0642b894990d74314330677be8141c1b2d388155323c6f948eb05831b561105)).1
private def s91 : State := .scan 24729898347 48467328000 59 2
private def z91 : Certificate := (decode 4096 (inflate 129 0x74180295238579730c08e46eb9350c4322400630006f2cc22ade0ff3b3c22ded0358e0c0cd6df32480b2ed64f873dafd77408a6d263d5f681ac7a08b9af46033d38ac46f0364c0e8c83e470371b6d74032de1806d867a84cc1830bb96cbebb180626bcb55a2f994d07c04ad5a3c03ed11c030f65c588f83e0259778f00e9e1e18062bd9b279e6c03cb8358c03db6dab05)).1
private def s92 : State := .scan 668375631 1275456000 47 3
private def z92 : Certificate := (decode 4096 (inflate 157 0x195b075e6063d32ad37a9aac57452ab81cdef0d9183292c1755c0197a2c3c2e33c8b033be586faec629e79b035ede07c1f5704794b4615ab3805cfb890d215633a58c26344894aa04b9b49bc0d95ad59c1f1d300c263ac59800c3522caf63a63605718714e53225b098c01abc583183eb0561ba3ed1531ebbe065743bbbc1c54783c7b034181b1c9bf02cf58c09348554ac18a1d6f0056065de1e3cbaa65231bcc86e831e99e00ab91c64b2bc7a958f36c)).1
private def s93 : State := .scan 668375631 1275456000 31 3
private def z93 : Certificate := (decode 4096 (inflate 125 0x3c3187a0e306f06289b08d060df1d5c51e49d2418324e80d5aa958063d2b2e508c2a1f747b65c9503a171b0dea5767aec18f1704298c0785ab4cef7e8cac3d225a27f9f65e8b0e332e2d03ddd2b9d583ae06c04b1564b7beb62344bb9623e0f80960c63d829d29e1971ff6f99ad33a2c4001853b891f92fe46eee95c466bc3d2cb9b329da8326ebd971653f01)).1
private def s94 : State := .scan 7352131941 14136304000 37 3
private def z94 : Certificate := (decode 4096 (inflate 99 0x5790f30af23e00f24186f2c5725def12a30c32381b1c687b08829874600c1527c92185c116107f9f8d817782f471a18e3160c00c07c2100f67ac5cd950c598d8e8c0c432cbd19587a17047b4b4c7558ae8a557039bdf5b06ee5ee3803cf4d419728e9584eee8c01837de56499ad7d)).1
private def s95 : State := .scan 1032944157 1913184000 19 3
private def z95 : Certificate := (decode 4096 (inflate 176 0xb8506067843751082b93d76336f062ad26834e80720d80618123a1cf7c581f631ac13b0350007239f1be3b878bac4febb061bccebf5d8c5c11189ecf3ba082969bebb18af1e01e3c3dd07aa3cb8183b7822b95edd47e7a6bc30f52156d3e63c0ce8f078f6d4f01ec74b2e0a6c9d315382a8f640618a323f719e45a432c55a2e96de3c4a0192185ac2d2794618f5431ac97382f7802b2cc033d2f8fadba2a63261e3db1ed8ab7730c3c3d752adcedd4db338b32063d537452c035de554c1bcf4cd77cdd3d77)).1
private def s96 : State := .scan 17560050669 32630416000 29 3
private def z96 : Certificate := (decode 4096 (inflate 139 0xdbc1f49bde25096f4c9eedd40a3228069397b8219b0aacf0c39e5d7f63d84615eeeef041e62c303c8956a3a5b0cf4b0b4980de5677aecf15a1e0de16eda58dd56576eee2b5a02b2bd761eb6c739c5643bbb790d952f6fc18931ea64176ea3e025606da8f060606b15603a5ce46f321bb75301860d48b5c131ea9ef592e7079c58c9954ac3db0ac0c060a8ba7980c8c958f2ea59b54b07b3d335df01)).1
private def s97 : State := .scan 17560050669 32630416000 19 3
private def z97 : Certificate := (decode 4096 (inflate 155 0x3c18ebc8a07adaac2f9d8f0f17018fd111de41f85fc9d01e010e5ea7dbabc306777d34abfd43d0e559265a30b2f465606aaf1e3b055051de030a7712923d84415dbdb404574523b94b8bc5f5d832ab15ed300df2e2b4463e0f809632ed52b3d65c5727aec78f06f41cc2bd58ca78c609498e1507e17f27534f64de2ee6a3bdd0c1889ecf3a01acfe4efb20c4d787b96f41171b6b437b610d1bdc087e1fa4600dee2e69c3c7863af63a576f3b0fa55)).1
private def s98 : State := .power 1154466999 2125760000 23 1 2
private def z98 : Certificate := (decode 4096 (inflate 134 0x2b40c184ac6f3201d2e7326952cefc307b578ac5e763c50730f9f8e67c78efe547a173a32b5b0e31fa9f7985ab17ad878a00c1e399f8a340086dca6d052d0bf65687ba022b54f4c3e3d14d3411f96278a3215c4a4e5225ca822bc0ef730b9f703d71de4787b8e426555d6dea5860c9341bdc5fe0b79e10d0c5ddb7ba78da8f36159fadc6de060c51f0855ee87b6e3cd85737e78baa16ab)).1
private def s99 : State := .scan 1154466999 2125760000 29 3
private def z99 : Certificate := (decode 4096 (inflate 96 0x1c855adf3b03060675533e0261433d4c150d781b9abb773051e1e92bcfeecf2b93d763033aa99e3d2b1ee8a56e71bb42e746062b05677aec3779e2c2d9ba9619e5ceaa599edb2ebd02050cf7990781aeb19b6db74540a18f4ac4f9d8c7af6a95d1ebb06bbcb2bd76d6d8f52)).1
private def s100 : State := .power 60761421 106288000 19 2 3
private def z100 : Certificate := (decode 4096 (inflate 121 0x3678f5c6c384c600d5e50ca72f079c2ad6f8c079bf94cb6eee2730f868dee043a5c6242abd02022d415b5f8ceb7997bd9ff4cd6d263d5f6818012bac45d6947d78f5c78961f295c0f6ea3ccc3c3df79654b0db5c8eee9403232560f2de00ac37e5715de5683dba8f91e3966ee6619d1f4161b5ab0588633cab522c3c356aa6660166d6a0ab0f532)).1
private def s101 : State := .power 60761421 106288000 23 1 3
private def z101 : Certificate := (decode 4096 (inflate 56 0x78060ceaa64bdcc2ed752b0f551aa4dce9298cd4930c755f4e37722f6b9ea61431e9589f3b0dd3dd363b751e558833caa78a78f5ceaa68ea6a2de3d31d57d3)).1
private def s102 : State := .scan 60761421 106288000 11 4
private def z102 : Certificate := (decode 4096 (inflate 166 0x1e3d758bcec7b8f060335b5613f923018a3fbac31ec20bdc10c061e0c6033d8aeee618f6117f064855e4fc84aa563d37cd8ac5e761ed8d091ba3c3d0731805783740bbe03053068c46fd2a9e7650c8d48c36c7433c0300306b8500f17047c1906783050e860f00cf1098c46c61cb584f6b1126acdb0e715faec06ff3f954e2ee633c19e5543aec6631764480cf0869e5d50274e6d1e18a4eb6430b5580def9246453deab2bb76a458066016eaa9c2b4fe737d87daee17d2ac7da0)).1
private def s103 : State := .scan 145037511927 285804180480 67 2
private def z103 : Certificate := (decode 4096 (inflate 97 0xf1edb80c0600183c733f1468014a91c2a5f748b95d17299581aab1ea1c9a13bba2182392185c395ee77bc360ff3f1ccfc4c61ecba0aa4a38003175fdfa46f22ae9865a603049a61f30c5de0a586043f054990cb16030e8cac3d2c586c3341e912ae693c61f2a88c67a95afb05)).1
private def s104 : State := .scan 4678629417 8931380640 37 3
private def z104 : Certificate := (decode 4096 (inflate 169 0x1ecac1c3118a1982cc038d8f63b05411fd76788681ac706066b6f992404e21cc41fe303154f4c3e3d149fcc7cc18bbc5cae0ba7b78197f83e470363ef57583867030307d0b29857b0530457440690cb25771857e1000c7a96e8b0545bb98e830f3c5c28caf1b29f230dde616b300a3c30f0635b562e3630c3a165d5cb15cafc64466bc300ede90ab59e6d78197059a741e912c19f1d4783cf4c61e3c0c10d18dd0c9500cbbc3d071877966de0f4e158f6067520dee33af07b593033f51c6)).1
private def s105 : State := .power 425329947 744281720 11 1 3
private def z105 : Certificate := (decode 4096 (inflate 155 0xd9f956f4c85e763dde06e861bc2d56e3cdaf21ec0d5aacf6f786c2a2ba02b05ddd8918feafa808d482955e2b29ddd180306fbcac89b3caabd9b164f6b38c48554bd6fb751e7d27b7578f030187e10a97a3e3a644fbba6bbe9a55feb556041c30c395439b3620c756792b035563d4393775ab36fc84e53b0cd6d263d5851876f2c822c20ff3f1ccd837482960c11eab86222c33d5c0193f30db0b00f37c5cacc7dd0c5de5570d3df1a70fc058ebb)).1
private def s106 : State := .scan 122920354683 228494488040 19 3
private def z106 : Certificate := (decode 4096 (inflate 127 0xdbc0c3db02326cd1c462738559ef5320b048616ea9698275c867c74ed50e1833deb08b5157b2e2b33d763ca98622764e37ca531fb8cf22da6794b67d8830ede04f09698f30c6fc286530d1eaf63a576f3b0f74ecb8f6065c07bba3d0f86c7c1f1d2de9c7ae388ca24e5de0fb654ad2f9d8195e5e45331de70619dfed952b4be760181a4a63afa0c798059b54b177)).1
private def s107 : State := .scan 8081268993 14885634400 23 3
private def z107 : Certificate := (decode 4096 (inflate 143 0x1d3c315ea128e7970c435b2185aac06f7890f610593dac5c283a3606c71aa1e0c30033d43956297eb6d9e6cd1f0f7391c0caa08ae77b751f1194032430b585a4c10d0c560acef5d9e2b43c7bc2ddb4b93776be6ad0bbc3c7b9c2d6fcf17542d561e7830e0f2fba3eddd1603495e6ee8c1e959252b3c187079c2fcfadbbcf16b25737aec3c0cb91653ccf2cd6d5ae3619ee8a8fd7b54b3ae0db58de7ba0ac5df01)).1
private def s108 : State := .scan 425329947 744281720 19 4
private def z108 : Certificate := (decode 4096 (inflate 69 0x3d43a7958f692eaf8a8c31e618df850ca62da884158bcec3c318618830dd0b5a70f1e061372dd14de1e3cbb6b751563ebb2336b3d4ac3d71860ceaa5e7add4deb395546ee63aa9bcf63d5459e55)).1
private def s109 : State := .scan 425329947 744281720 13 4
private def z109 : Certificate := (decode 4096 (inflate 98 0x2b41819b624e9f5baf28460c97c2fa5f1bd3d8e8f0c742cbd19c411f52dad031e2e086c7c1f1d2cb8180cf9717b5cf03183390c1ba396530dae30edaab41e6d028c8a7bd5657e4c019b6e3c5687b615edf831263d4c82edd4c6a9ea5667aef4a56ac1838e661badd54cf1bc2d6ed5)).1
private def s110 : State := .scan 2977309629 5210237760 11 4
private def z110 : Certificate := (decode 4096 (inflate 109 0xfb44ade1b57845400630348664e196982347ba2fe40eeef0035c2f42fb762113b219e04bc0fe42772406583afce97528029e55d0608b1f5bbc790784c600d5e2c18c1f582c030ceaa5bd21c6dd5e0dd0c3c8f9ea64ef3b078791fd01581ec194c68f4ac952c030cf2ad60ac6f064299e553c53daa986f5459f01)).1
private def s111 : State := .scan 20841167403 36471930040 11 4
private def z111 : Certificate := (decode 4096 (inflate 96 0xf1e1ee86b91c2a0061eb8e70c57bc340c0d71b0f9a560607c474b1baafa6075baa9bd2271b7578f146b850606784379c67912f3d6e3b2b1b96bdbf4480d253676e65a5752de00abd7ea8618330d64ae6f5dc6e292a6ad2d9f0331b0356ab13e41ef32d2158f0f36db54b745)).1
private def s112 : State := .power 177147 265720 7 1 4
private def z112 : Certificate := (decode 4096 (inflate 170 0x78f36795c3cedb5491ac7a9900fb80f1e965d9252c078f4b36db54b7452dafdac6f7aaadf8bf6aacdfa647f9687ec678ee07863bc8f03018864480f225636e5a03ab62689669060217045f8bdef42b2e29813e6046395045792e5a60306490165c53027ccf8efe5f34700bf9555d00bf5b67f0bc95dcec019e01ae08c078374461b0c1f06033c00e8f9a428c10f6f5a0de03601be0c3740b85060f00a1d00c363a3e42aa825ad98bf6eaf078f179bea64db7b985f8bf2a979dcc7769dcdeab)).1
private def s113 : State := .scan 25332021 44640960 19 3
private def z113 : Certificate := (decode 4096 (inflate 47 0x5c0de70f85eebb3d2c0de70edaf587b23eee9580d7581dba9973aac0edd4cba960df779d8f6ef3b0f4faee630f4b67b59b54ce95)).1
private def s114 : State := .power 1948617 3188640 13 3 3
private def z114 : Certificate := (decode 4096 (inflate 82 0x2e7478f4acf52c3dd58c67b3d4b06f3d8f24d099c2adaf8c061bcac8f5d9e0de581f3b6b6b33cb9d54cf0c379797e67ea0e1a17567d66de3c30c7a5627aec1f372c44ba6a76ea61ea563c319eae3dd3dd5ffe19b79ea5cd76a0add3)).1
private def s115 : State := .power 1948617 3188640 13 1 3
private def z115 : Certificate := (decode 4096 (inflate 146 0xfc1bec835d6076ed48ac6f0db3c02e7dc0f0c128d32b15fc91843431776dbb999671e9607cedadacc32e75530c19192eeb98eaa5980e32a37733316ab23b7530f3a0b3c54ac7bc435b2185ab81fc987d455a9f3b0cd8f52324a5fe7b58af4de7ba0ab1bd0f86c7ee23d9b188fced71b0d9f531e01d7b1d2c27d76197787b2b5abd182a07b3c3dd54d9f087ba6676eaf326552ceb8f6fdd91f5dcc63d2dd7abda9158deab)).1
private def s116 : State := .power 278652231 494770640 17 1 2
private def z116 : Certificate := (decode 4096 (inflate 101 0x6f1e4500dcd5dbb98e8cd5aa9e34b6f2d0fadba29bfba1e5590f983c33af4d14fa296d9e7b0c5e23f7a34542a61e3cd856f7e0db647ced73a7956276eaf5ce8f2a97b5c1b6b23d763d779591ebb0cbbcf4aeff680de0d7633cf15a1e49caeaf5d8c5cc336f3d4b9ae631edac0f5dffdbd32)).1
private def s117 : State := .power 21434787 35340760 13 2 3
private def z117 : Certificate := (decode 4096 (inflate 62 0x1e3c33aa9606f2df64628cb917b5d252b3cdaa59778f1eabda919d18f061ceac10918af65cb9949bc3dc5ac9ca52309b97f5c6363d48b7ae035d99fa833db137d956bb5d4ab)).1
private def s118 : State := .scan 3065174541 5446197120 17 3
private def z118 : Certificate := (decode 4096 (inflate 94 0x1e678bafefd30f9c40a08d4b11e061516461ad47830303bcfdd4c61ea5727aecf2e755325ee6146bad8fc979b54d1a1754c86e9e184dd66ee63afdbced77954ad0c6348554ac2f9d8c2ec633da4a67434855c9f3b1e1eeaa5d5f9bc7892b8ddcc36c3796ebd9b965df37)).1
private def s119 : State := .scan 235782657 389014080 13 4
private def z119 : Certificate := (decode 4096 (inflate 69 0x74f0f0f751563d4ad67f6ca95a5f3b030cebd2e0f9daef9b95ba60d73a3e0f372feb80d769c2b1bc189cc9a54b3f5a3c36e0edcc87aea558f962ed779bcb6cf3d2cdacf55ebb1ea9e7a9bcb6d5)).1
private def s120 : State := .scan 33716919951 59911888400 17 3
private def z120 : Certificate := (decode 4096 (inflate 75 0x3c7a5b678324d06f717f8278618f4ac4f5debcf4b4f5d6d5ae3067229d97d32ac96f786c500dcd3b53e22de56ff8c67cff494b2ec78a0cf4ad4f9d87afef0d0567187a95c9ebb0df6554bcbf3dd6ebd9b965de55)).1
private def s121 : State := .scan 2593609227 4279420600 13 4
private def z121 : Certificate := (decode 4096 (inflate 45 0xfb43cdb74543e7d560d73a7954cc8ca7a49119c2b8be7606b9d7a5c1f3b5df372b6a0ac7d30bb5d67b6db58f67b1e9bcb6d5)).1
private def s122 : State := .power 177147 265720 11 2 4
private def z122 : Certificate := (decode 4096 (inflate 54 0x7b6a1819d6f006f03356aa78bdcc2ed752acf4ac3d9e95ae15e0c26e56379e95aeb0fb75f63f1f569bd5159b79ecf55eaf1eeab1e37958f7559e9bddc)).1
private def s123 : State := .scan 177147 265720 11 5
private def z123 : Certificate := (decode 4096 (inflate 24 0x3bbd3cf26f3d8b6de67964de7b3d8f4ca95378f15aec798ac7a65)).1
private def s124 : State := .scan 177147 265720 7 5
private def z124 : Certificate := (decode 4096 (inflate 3 0x5f2f5)).1
private def s125 : State := .scan 25139107917 49997875200 311 2
private def z125 : Certificate := (decode 4096 (inflate 116 0x9fce61f0db9474b85794dfeb92b33d2156f27f9d80165daf7d327f5d8027cc08e46eb8de822b8172d83433d53987cdff279a3802f1d688dce08be67bde259860472370c9c4116ccfa5c3f135618a3cab052c99e526083182cc038d81bff045818267924046a331d2b5c4071b030de44abda4700374305586f026042a4e8176bbe6d05)).1
private def s126 : State := .scan 26694104283 53058969600 313 2
private def z126 : Certificate := (decode 4096 (inflate 102 0x60188c50cc16601c6e15add3411b23f6ea0507ec305e3ad301bc39784fa5cff390fc4d58628f8ec14b1ec305e3ac1e8179fb507c403278c785f9e0f0fc4d58628f84414c03087e26ac31acc15060030626ac315ec14c13db300e363d8e962400c03578b006a04a958030f2a958075583e3b05)).1
private def s127 : State := .scan 32914089747 65303347200 271 2
private def z127 : Certificate := (decode 4096 (inflate 98 0x2aa189050a1f1f066c76b400c486170e564f2414287c7c19b1dad02830e5651aaac083862314330598061e872b00600a548e15e5cc3018f0e560029bbfce43e30068cc760a801850a1f1f064186f5d036ff390f6f4116134f618dab36304ff3837b80023fcb58032edc72c3da4f05)).1
private def s128 : State := .scan 32914089747 65303347200 199 2
private def z128 : Certificate := (decode 4096 (inflate 105 0x11c8341f100c9e5e23fd24357a2e6c4ffde9bbfce43f13569341a740301c86910e55ba1fe76007db7f9c87e26ad26834e87b2e8b958c347184340d63830335b7cc9202cb8a61b570e620fbb9873483c68014a91c2bcb9860472375c9599e01845c03f533fe17f27534f6182f1d6888df08b03037cab05)).1
private def s129 : State := .scan 35505750357 70405171200 199 2
private def z129 : Certificate := (decode 4096 (inflate 110 0x31f6dfe721f89ab49a0d3a019eb08af21cb669078d00295238579730c08e46eb92b30d8708e01ff3e872684eee88608e41a0f88064f2512155611cf620c757da06b1c1819adbe649011a0c3d70e572dca63d439f468014a91c2a5e8f81e140746aab020e188c01abd05434fe63e686547ce060046000c1b62181f17)).1
private def s130 : State := .scan 36024082479 71425536000 223 2
private def z130 : Certificate := (decode 4096 (inflate 99 0x42a0fc2fe4ea69ec305e3ac1ec22acdb2d3047a872684eee88608e41a0f880642a33872b06031c088fdb7f9c87e27f1172b0c03157fad5581070c46247199b6160d149fcc7cd5cef4122d3f98f983137829803120a143e3ef582960013a9a03e6c5801c441f012c0c3dec07a962f505)).1
private def s131 : State := .scan 36024082479 71425536000 173 2
private def z131 : Certificate := (decode 4096 (inflate 109 0x19c87e26ad26834e8072093c5cb4a79498181070c4628660b300e370ac4508c1aba4439668fa581ac706066b6f9924059714c09f54708bf07d2c3120a143e3e0cd8ed68156c4d12cd41c22b9872d304340d63830335b7cc9202cb8a605cf08f81ff3e0d2684eee88608e41a0f88064f2f11f0f42f08ae7bd2cfb36)).1
private def s132 : State := .scan 38615743089 76527360000 193 2
private def z132 : Certificate := (decode 4096 (inflate 107 0xe87830c482850f8f83363b5a055b12c31ec230e675faec183083f0bf93a9a7b0c178eb07b08af5bd2c196fe0447edbfce43f12187acba2e86a38022bd5f681ac706066b6463033c8a1cb08b0638111fb6ff390f9c439570699c580709ddb0c02eaa42ae3606004acc2ea912c2a911618f606580603e6d05)).1
private def s133 : State := .scan 40689071577 80608819200 193 2
private def z133 : Certificate := (decode 4096 (inflate 115 0x41a67e28d00295238579730c08e006a5875351c61358d50f06189050a1f1f066c76a061ecba2e5675ca40131eafb40d63830335a0690c0a1cac00457abed0358e0c0c891ea1cab83757da06b1c1818615ecba0a58301821f1e8a4fe62030307a45048d0023d149fcc4f5048b00e1230035ebd4c1b0ab28def5600c0f00560f60705)).1
private def s134 : State := .scan 42244067943 83669913600 193 2
private def z134 : Certificate := (decode 4096 (inflate 96 0xaac7a872684eee88608e41a0f88efc5cac6b94b03c733f1468014a91c2bcb111bd221cb92ff3eab1ea1c9a13bba21823906f745d0018de41f85fc9d4d01f2e82c4a1507e17f27534bdc1160c099f8a3400a549e0a639ff0bf9198e95a0d14f7c703caa5818daa6759b561105)).1
private def s135 : State := .scan 259166061 510182400 193 3
private def z135 : Certificate := (decode 4096 (inflate 105 0x13f187a61f1e8a4fc60c6c0523ce00f4c3e3d149a57f0a0031c1a67e2633d65d128541f84315ecd8ac180c4186f0b58a018f04a25563d43937768b05400637907e10de58ac87c6a87c79b21a8006e5ab0c1ffa42b00003864680d21812b21f1a1ec210d40d215ae5082c4d215cdc92f6b11207cdcb7d8)).1
private def s136 : State := .scan 259166061 510182400 181 3
private def z136 : Certificate := (decode 4096 (inflate 135 0x31b7d34abfd6aac083861876d872b02f4b636fa6957fad5581070c30edb0e558337d34abfd6aac083c962e56004477907e17f2743d9b4150018de41f851360d6e08b08b063811199bd70a180c70222c7a42c500c09201a4e6067c070a0031ed263d5f681ac7a48ba1b6931eafb40c0095985d52c82302c71aa1e0c303d84414c10a8f50e4ddd6acb8b0608f50e4c0c37cb90d09ffcb15b25)).1
private def s137 : State := .scan 259166061 510182400 167 3
private def z137 : Certificate := (decode 4096 (inflate 188 0x181a191aa1e0c3120a143e3e0cd8ed681a6872b86f4bddef20fc2fe4ea69ec304a24322872b8aef7c92031f34abfd6aac08386230061ec0e2e5b17fdec71aa1e0c3120a143e3f258b96237249a55feb55600606f48f3c3e3543c1862406143c0a09bc83982cd8e40319ea5833ade915dda4d63543c1862414287c7c19b1dacaa050e558d65a0c01d8e3543c1862414287c7e77ca872ac4b2d307938111fb6fe2a3781439600098f57da06b1832332e82982151ea1c9a13bb6183e07858398e6957fad575904de41cc166a0b0db7d8829606f45)).1
private def s138 : State := .scan 259166061 510182400 157 3
private def z138 : Certificate := (decode 4096 (inflate 171 0x4ea69ec305e3ad30988180d199745cae91a3d1aaac083862314330598071b85622846030d670e983faec07078d00295238579730c08e46eb935c761cae41a3c33c51a0052a470af2e61811c8dd72566785e1158f7a5c2a0fc2fe4ea69ec305e3ac7ac22b16ef73bbaa16ab0018e23f6dfe721f89ab49a0d3a01cab08b207d2e0e6388fdb7f9c87e26ad26834ea4f872b9ee52608d50f06189050a1f1f066c76b40a318dab872e9bfef31eafb40d63830335b7cc92f65d17372fd763f84158fa55)).1
private def s139 : State := .scan 259166061 510182400 137 3
private def z139 : Certificate := (decode 4096 (inflate 173 0x3c850c2639eae0c51f0182bf4febb9fd9714c09f302300f9b415527f5dec61f1f066c76b40ab62689661ec0e2e5644d1e2320a143e3e0cd8ed68156c4d12cc7ac22b8472d31bea58b09180c3003ec2bcfebbab6268966ed01bff0baeaa9fe76b880e370ac4508c192f807a595d213fcec03cc302391bae4d4310c896922e576cd1d7f033051b63b5a055b1344b34803361872ad18ff3b79ab975867aa730fa54eee5038bb88febbd8c340d63830335b7cc9202cb8a604fb5984620ff9ecfec1586327)).1
private def s140 : State := .scan 259166061 510182400 103 3
private def z140 : Certificate := (decode 4096 (inflate 173 0x1670f035c0f7433c0780f06b850eb14055314c09f37a58c65fe3223569341a7403a0c115e8b96cefad3098cabce0b96c1c60c08e46eb92b30baa1704778ff1906867aa730fa557bf2b9a3800c178eb6618d8091411e63fe7c3e3e0cd8ed681568c01bbff964bf9dcfd80c5cb04fd91e0c0030f3c0f0c740691103f77553fa1e812e9df4b184c73d0c60baa08b757d2d86038dc2b11423064be17d8297c2f29066c76b40ab62689661ec5cac99a3c3cc178eb4c2620603066b70e7e8ff207eae830fb03)).1
private def s141 : State := .scan 259166061 510182400 97 3
private def z141 : Certificate := (decode 4096 (inflate 138 0xf0de07860de03603c1bc1878a018e83033c6d51b18494b237948187f172c33f650737805783740b80f06f834ceea60604d6331d3e97fef65c530dab363097ddcc301c6e158830a1eba927f9d80600d6df32480b2cbee9052e19e52c00642bcb9860472370c9c40a08f91ff3c3118a1982cc038d81bff02824cfcb9860472372aaec1807986047003b7962aef8180c72d60c03d2c3bf872b24fb6d5)).1
private def s142 : State := .scan 19137367557 37957570560 199 2
private def z142 : Certificate := (decode 4096 (inflate 110 0x2aac083862314330598071b856228460c97c00618dfc5b1d178bad0febb007f27534f6182f1d6984c73d0c60baa45845a83e9757fad5581070c4628660b300e370ac450aef872e01e5315eae7bedbfce43e312a815763606b1c1819ad918c0df3682d08c14ddfe721fde824cf6106061857b1d430003141583da4b17)).1
private def s143 : State := .scan 21019731579 41630883840 163 2
private def z143 : Certificate := (decode 4096 (inflate 103 0x33f93a9a7b0c178eb4c2639e8633e3b872b0868f0f6046a87830c482850f8f83363b5a051a6f874b51c0d20b7f0223f6dfe721f18034666d172f2bddcc3f270223f6dfe721f18efc5d1547007a61f1e8a4fe63e6864e21cac00457abed0358e0d2a81574196f8343e1a7a9946e82c31eaf65d05)).1
private def s144 : State := .scan 24784459623 48977510400 103 2
private def z144 : Certificate := (decode 4096 (inflate 121 0x106bc47fa48698427cd5799c7a0ec69fe70c6008c0183caab5aac54ff3b59c00639a55feb556041c3118a1982cc038d81bff847dd8a0e30f4c3e3d149fcc7cd5c8b5ee1cb62ff3e39e888ef20fc2fe4ea692a872adb32d18063f7e987c7a29346acbb0a5394c580115aa7a61f38822c0318df1b00cf2c558337da59b16001e3d62ac011f92af65d05)).1
private def s145 : State := .scan 313727337 612218880 97 3
private def z145 : Certificate := (decode 4096 (inflate 130 0x671a065bf8111fb6ff390f8c5ee1cab2ae19de3c0071293e4e073a5d054c51e1e18bafee9a0c30baa450499f12920c079560a80e8cac0ddf2c41b2cc0be960c1fda0ade015d1e31ace0001c1fa32b035563c06bec14ba0f774637391c080e8b850180e617f18a05d54855803051f1bc8959438e5b559ff8233cf0600181b72cf81a0180c1a91603d9f85ac27a6fa0acdab1d)).1
private def s146 : State := .scan 313727337 612218880 67 3
private def z146 : Certificate := (decode 4096 (inflate 143 0x5798b0031861349a428c10fb218c011c8344f570b872ad807fe483277d6984c73d5c89c1a0d269a428c12ba0431828db0dadfe3fe7d10c11c8341f100c9e5e23fd2434c213e6abb00cf00b5aed1f4b305377f9c87e26ad26834e80720d8061800690cb308b847bdccafa9634a5af06f0618603af95dceee66b818c3c8341a4d11aa063055c99cde2e7707d3d9f452b09fee6170af06f0b59805c3522ca1dab08)).1
private def s147 : State := .scan 7215728751 14106543360 101 3
private def z147 : Certificate := (decode 4096 (inflate 90 0x2e1460c03c181ba02cda43768ee341601bcada65581866c03c1818ebc4ff3f2fa42ea3ddd1606494b28f77552a2b08ca3cdf058680060cf2aa128f0fb2560ac23948620f38aa54560f6efa020d0acbdb5610692980c6d52b5b630006f2dea4580f3d57b36)).1
private def s148 : State := .power 13640319 25509120 23 1 3
private def z148 : Certificate := (decode 4096 (inflate 186 0xf0636a9d29ec747879789f6eaf38a8f8099b460f0606d82ef0f0f1ef225bed83116619e0c60c03a181ae01ba3c3c19adc11d92d180f5c28c78078303740bb0f6c996860ceaa61588067a58bb1eb855fcb9a6ee636f502eb40e19183c781be7fe2c0fb18d25fc821febb9f98c01078398e8157c183214c1acc5ccedffbd2a773efe8020f0731d02af8306429bd8468aff21b187e26ad26834e80720d80618123a1cf7c50d07c062f1738a7fef4287c7c19b1dad02ad89a259bb50a9a4d2146019d162f172eb1e52cfa2c15dba19395d1ebb)).1
private def s149 : State := .scan 14636062287 29080396800 313 2
private def z149 : Certificate := (decode 4096 (inflate 100 0x64d3d860bc75a6131cf572270690d2309440642bcb9860472375c9a8621912003187b872c7b0c178eb4c2639e86305d548874cfcb9860472375c9a860306780439613d18620193cbc47f4b3682a0e6920064f2f11f0f42ebb0603502ad18e74ba85d7067e0b00c018624bf21eaf65d05)).1
private def s150 : State := .scan 14636062287 29080396800 211 2
private def z150 : Certificate := (decode 4096 (inflate 125 0x39a428c10fb218c011c90c0a08ad60bfcec003064be0030c6ffc50731c8e27778b9756f29604d4310c890018c0087c3e73438b426f70e55a19fe760c7562318a1982cc038dc2b11423064be0030c6ffc5809161156347f9da815cbac33d53987d2a773efe8020f0731d007b2ec397c4f298b7b0c178eb4c2639eae44e0d06936962f173c27ddd33060dfb105)).1
private def s151 : State := .scan 395569251 765273600 67 3
private def z151 : Certificate := (decode 4096 (inflate 148 0x31ee5109a4f93811199c861cac53e6d1e030f1e1e280d9e740f0b8233a5a7b2df30601e3c3c501b3a74e208b1db0f9aeee66b9d014c952ae0c7a5baaa08b031c60000c185dd1b299a830675f2b15ddd35954096678184824a571bbb9980c89514cb506033ea63c03a7bae1e824a2ecb30cbbc7807434246f4863accf2e0bdac0310a8a8f611f030a1e00b06357930008ad4559243d2b6b6b30187998675e3c24a567a965cd7a)).1
private def s152 : State := .scan 395569251 765273600 59 3
private def z152 : Certificate := (decode 4096 (inflate 112 0x7f76301e0cbb23e00927be30f755574eedd4c478613b9f7f401078398e8157c183215160c6603146d8b02511101cfeef878b96c6f4f6f7760d33f1468014a91c2bcb9860300df8730afd77680c6cf3bbe00a7a450472588f0c618062ebfba6c8605045e07f92f360065c165890186f2c8c6e758ac0301b486785d743e55)).1
private def s153 : State := .scan 11471508279 22218443520 61 3
private def z153 : Certificate := (decode 4096 (inflate 158 0x2c03173a0e370a6301e04c6b141b2cc0bea928e30c8c34f57004cb4c600d9e77be5661ca669f1834e2e13b8565c7b034018e4772841820fab802b20c67802b24125300dd561e6f48a08b086802cbd161c665c5701ca4c030e8597572c572bdba81466ee276433c1179b6067229d97d32ae13a2e52b00060a8acdab1df946e3f719e45a432c55a2def128670c03b7912b23e0176baa453d98c82bc56065086f0b58469aa5ba29601912a295831518f3d4ad7d)).1
private def s154 : State := .power 13640319 25509120 29 1 3
private def z154 : Certificate := (decode 4096 (inflate 158 0x2ef0f0619f0137878f2e1419e01ae3940f63a573bee8f0783783284f060af00cf171b0fdf04664b5e2e1430c5c2839fcdcac8b94fd61a0f81a328f1f0044f671e030de58ad03bde2400d9b076f70e920c1927406ad54ac031e9597281c14bebe773f6105678b8d8ff00db00de0c1845b1c56023fd76017d52156d196980f0606f00cf0f175489cd865e0c0c2e15e47c071878baa90ab49f33ba1e83bc1bc1861805c283d295987290dce208d0c323e16ab)).1
private def s155 : State := .scan 15645445893 31019089920 227 2
private def z155 : Certificate := (decode 4096 (inflate 108 0x8f50e4d09ddd10c11c8341f100c854670e5a37bba2c18e0447edbfce43f121890cb21cb0604cfc51a0052a470af2e619f038b9586018abfd6aac08386230061ecda0a60c5062414287c7f97e79e482850f8fc960a60fb6fd8d19829600d6383030df052c002753407cd8b0038883e02581849502ea59b561105)).1
private def s156 : State := .scan 15645445893 31019089920 181 2
private def z156 : Certificate := (decode 4096 (inflate 125 0x115f3572eb0cf54e61f4a9dcfbfa0083c1cc740955ad6a8fa580c014a91c2bcb9860472375c9a86219120031800f59761cdc1f777d6aac083862314330598071b856228460c97c00618efe1cbc8794b0e0f1a0052a470af2e61811c8dd726a180c19e05845d03e97c088fdb7f9c87e26ad2683062b1872cbbfef0a83f0bf93a9a7b0c178eb1eb08ac5be6dab1d)).1
private def s157 : State := .scan 15645445893 31019089920 157 2
private def z157 : Certificate := (decode 4096 (inflate 106 0x27f3987d2a773efe8020f0731d02af830642a2c18cc066c36b55a29fe7691833ad3098e7ab9138341a4d348518257408647bb418d35adbe3fe7dd619ea9cc3e953b9f7f401078398e8157c183215160c4c1eb878b964cf2901d72eb0cf54e61f4a9dcfbfa0083c1cc740abe0c18061bd22d6b127d2dbf08)).1
private def s158 : State := .scan 17336845449 34284257280 139 2
private def z158 : Certificate := (decode 4096 (inflate 99 0xe87830c482850f8f83363b5a055a3125c3961deee99fa61f1e8a4fe63e6ae458198091439569596efa6957fad5581070c4600d7a8b9917ebb98180312b035563d439342461ce97414b106aa7a61f1e8a07a175d066fa695761f360a80aac7a47199b20031bcc042d61919395abd05)).1
private def s159 : State := .scan 19873944783 39182008320 79 2
private def z159 : Certificate := (decode 4096 (inflate 110 0xd269a428c12ba04323dda0c4ec0d433065e413f6044d8d199761caeb07faeed01883f0bf93a9a7b0c178eb4c2e78455a770ce3aac7a872684eee88608e41a0f121ecda2eaaa3e2c011883fcfc733e3c760a5947ec80db9c8e06c6c60f48bce06be66b68f582962617f899be5c80c8c341f36434180c37990f63b05)).1
private def s160 : State := .power 422849889 816291840 59 1 2
private def z160 : Certificate := (decode 4096 (inflate 114 0x62e1461e019765b87f19719e6b177b6b8cf3bcd696f6981c639d4227c300dd0b00060d48c28f2ae15e1c2fe4ea69ec305e3ad30988180deec395d03477ba0e0ff3f1ccfc4c61ecba0aa4a3bc06ebc0fb753018d7d97a32b0f42e08f6968795c6f6ea61bc03ec8c0317518af60a5f2faee2341599e5c1c300a36c2ac181be835d)).1
private def s161 : State := .scan 422849889 816291840 79 3
private def z161 : Certificate := (decode 4096 (inflate 106 0x3fa0c8957cb0608a9ea652a55c829406af159ceeebcd68f00f1e061806f971daa1558a8f606988531a4a675e62c1f08cb9e95b6a784a9606f2b59c1f0133af5d50b580621515952b229d3035d987cd2b5c6743d84158c0675e62fdeab03464cc336f3d4b3615846eecac0c4dd067a5bc01980f2cbbcad27)).1
private def s162 : State := .scan 422849889 816291840 67 3
private def z162 : Certificate := (decode 4096 (inflate 130 0x32e678060628f80bf69fd978062eb96600de1704774b6418e2b2dfefbd4642b891fb9c115c6f6ea050c009c2eb6c600c4d64e56b39e5c03c78b8e36187acb8ad4df7add3cf3601e5c11a8cc74ac0c9ba79e6c03cb82357b561ec6e99700f06177304aae006000c23c06af15c6eee9400231ff85aad574b60525801833dc22344d5c0a3c300360216b08d354b03d9b199e325)).1
private def s163 : State := .scan 422849889 816291840 43 3
private def z163 : Certificate := (decode 4096 (inflate 122 0x32ec33c18c180743035c0374787955045713dba9971878f030ad0619e000db5c27296045a42aa5691def0d0c5cdc9629a07954ac7b506bac3f09e4fcab21d2cc72b79cf4de5c27fde51253368e132893b228f138d063ff0b70588012400a36c2ac9f63901372c4aa08bbf5a1dc2e14600e42ad63bdf1030e8468f57055bde9534a0b0c3caa822cc3f08)).1
private def s164 : State := .scan 422849889 816291840 37 3
private def z164 : Certificate := (decode 4096 (inflate 153 0x7970a0cf00d71de644ee9683c790cccc1cdf362f94e8e308b0633018a34186f02822c04f2d034c213e6abcce3d07634ff38630046280030f42f08ab173fcedd2434c213e6abcce3d07634ff38630046280030f52308b537bdccafab806f368f1eb8518f00f061ee836f0f5d52c5733dba8c1e3c5198d8fc1aa92f4030266609448e7cc00c77e2ec61fec8f2e0066ee88608e41a0f88064f2f11fe921a610901e9b08c21ff2418fd9b3a7b6d5)).1
private def s165 : State := .power 504691803 969346560 41 1 2
private def z165 : Certificate := (decode 4096 (inflate 159 0x5a0c61e3c0c28c61acb328f5718db1c9471845b1c5609ca58db967c20b60ffbd5e4c06c05c2770acbdb5580383986d858a1d60b1079c302edacae9ddbabc0c670c6008c50007d241c460ec0a21806109a4860072ac22fd8f8677c28c711fb6ff390fc4d5a4d069d00c072181611a03fe48f019d19581aab1ea1c9bbad597415094778a30c128a67a223bcc040a08ae23e6d78f0031e1e280d9e75eb853c0c213288337a44b00c41d9f012c01a3256af7e4debb)).1
private def s166 : State := .power 504691803 969346560 59 1 2
private def z166 : Certificate := (decode 4096 (inflate 116 0x8565c7b082e83fef1189d90df362e37d77099d7223c06ef95cceeec545641198e9793ebb0346e3fef55c46a2c1dbade44ab0cbbc0e8c83e4703636f48a08d0b14247993dce46b1053ed4019c88f0186f48796197818a98f5ce80dea339d2e4cca46131a26ae44ab29f32e33a00dd0ac6033af1ef522c0c18cf52b18c7aea63acef6ab)).1
private def s167 : State := .power 504691803 969346560 61 1 2
private def z167 : Certificate := (decode 4096 (inflate 105 0xcddc4ec86f97174bebb849821b1f00463ff485eda60e30e396fb05688e880c3d9b174bebbb3805cfb884ca34cac57e327560848de90b8db1bfa5108ac82331d2b29f640f1eda9e01e3c3de90ad27f3ecd3ab04aa04c743a7ab47807ded61119ad78ac600c30f1c9e79d456061fd56957ce3799e44ab)).1
private def s168 : State := .scan 504691803 969346560 67 3
private def z168 : Certificate := (decode 4096 (inflate 71 0x44f15151ec7624075bc0981669d58243225594f98f083cc58607912b1e2e1b562c3d2299c34636c31b0d9f53b6b022921990c0f63de320e692030ede16b00c45396ac92965781e58bb1ea8f2a99d7b59)).1
private def s169 : State := .scan 504691803 969346560 47 3
private def z169 : Certificate := (decode 4096 (inflate 165 0xfb431b7f9c87e26ad26834e80720d80618123a1cf59f018bc5cee1f7762a3d43934277744304720d07d6c86910e5795f36bc0cb8ef99ada4c626cf8ec14b08f774780d253c68c600c185613b4f01865c03cc9ee62d1982974bebb85306b6b2db18c7ae7406f5190acb8f60b9707954ac6f1e0053d2155e930a2f5d80d867b7ccb60f12030de04d4b106181d0b2eae58fa96c7ee33c8b48658ca968c0194a888c51f364183390c1ba1623e008c5ea201e5537a58ac65bcde327)).1
private def s170 : State := .scan 559253079 1071383040 53 3
private def z170 : Certificate := (decode 4096 (inflate 115 0x4d27916065e8aef7fbd1225f1d32eb6c186059a756090c895e4fc80300714a0ac38e5b6ac74ac6098e8a4637822d36d719d5821237962b19edd8841e62c307c77570b5986062e1b562c06cf1ecd99329c452af6d8c32f032e361b3ea76d560180d8e2b18242acd62b20f8830dd0b2bc0cb9d54c7599ea65403d2dd54b33c0cdad5e)).1
private def s171 : State := .scan 22929376239 43952213760 47 3
private def z171 : Certificate := (decode 4096 (inflate 96 0x787a0cc0b9ac0bfcfe247fff2255b465a630180225f1a6506baeb7bc480115a25befa583045641ee2b0619f05304701960eb81b012c596daab15ed300df2e3b542278a8a9eae1061edd3e520a5444628f973a6531acf30fdc609f31b9a59b0ab21507b9ab0f67a99425eb74)).1
private def s172 : State := .power 13640319 25509120 47 1 3
private def z172 : Certificate := (decode 4096 (inflate 86 0x30180c5e23f7a3454226de56d8634187bcca54b09dd27a11a8ccd8ae67fbe2a2a03bdac6d21899b0257772b60216ac60622957b6c4b431788fde8d15089b795b61661819e78dea1d3d028b48554cd7033cb2ef8420c0d215637b48606f2ce54ab)).1
private def s173 : State := .scan 13640319 25509120 41 4
private def z173 : Certificate := (decode 4096 (inflate 107 0xf5d6f537830f03140a320f9130af66cc8a38c502801853b2e3d973d653fd067223d7b564901960b6ab0629e823307e552c33e4603cf4d6f45763bba57060c5dd3d005642a33522dd7cb29f000c2730fe3206521894494ac1867c04c01860d48b063a0acdaa563000e33375e98c0c7bee0f5d4ab0f2acf75f)).1
private def s174 : State := .scan 13640319 25509120 31 4
private def z174 : Certificate := (decode 4096 (inflate 144 0xcb8f485684b78067878b86e85807ecb5ec74642a15c4a48f60a6cd1c1819c8a765c7b2e2b15dddbce8594c2bd82c41800690aac7b2e2b06266c0a4f41bd22de30030678130fdd120071cb6d537c14b03f5583ccebc78b81812b88cd787a59736653fd061850f0b8c5d9bd22584343cb7912b4fc315e1e0c61e83862ea31ba3228e30b2eae04f0b1062881889d90df1d8900273cd2c031ed6df3b7cec637a958fa55)).1
private def s175 : State := .scan 4351261761 8481782400 103 3
private def z175 : Certificate := (decode 4096 (inflate 81 0x63a041fa32b03557595d10cb4014ee25274105c9203674e6f4b1580383f4671700045819273065f40600c19e65a52c3d9eb2e2b0618134f8c1a71708342b2e3d847c806069299e44b0e92018d252c0186f3207c04b0601e96dad7a)).1
private def s176 : State := .scan 4351261761 8481782400 97 3
private def z176 : Certificate := (decode 4096 (inflate 107 0x4f25606aac7b9d8519ca73bbe00d4bf25394d906191c0d8d8d5e82aa28e0089ecf3b3f30db3f20394b02397ccd00dab052c42b89491ee166930bf8de90b018745bd22586c18d27f90f4ac1e59b560a58866777c0f80e1427298a8029dc4a4f2e0918dce44c3b7964ccc1180671901ab552b00c7acfcb16ed5)).1
private def s177 : State := .scan 4351261761 8481782400 79 3
private def z177 : Certificate := (decode 4096 (inflate 147 0x78183c7ba1a1f1ad0178dff706606c71ad32dd3f9001cf25606aab076f045927dba8141d1b0363633d7f29394c18c19d9fc36ed5d58cb461d19581aab51ae8c65a3083fcc306f82982491bc6caa04ac83833036d5600e13cd41863dec300ba9560f8ba0186c3018f4acbb94c54019ddf1ebcea77beb661f39d7360a7ad1f490706fd832ed5d0060a920c07c14c10fcd6d1eb2e4341a14c603c2d57348c9857948f3860fb01)).1
private def s178 : State := .scan 4351261761 8481782400 59 3
private def z178 : Certificate := (decode 4096 (inflate 118 0x1e28078305780678b8e300d700dd0cf01e03ef70457abdbabc318f00e86fa7503c78181bc0e9f16cb4c2bd4351c000cb9ac07aeaa4411952d78da8629e01b0c3cf0848de646d96861815832afd775560a36c2edb101aaac1dbc2d625fe798275ee2b92e526060456a80c1bc89669fe7e06e3ca5818f695ee4683e4d97552208ae67f246327)).1
private def s179 : State := .scan 311640368193 615211950080 127 2
private def z179 : Certificate := (decode 4096 (inflate 97 0x3f44477980963fac4189e4ac0d558f01a4b0536e8eaf49f248555e753d2e61f3f1ce208b70fe43619ada4c46359829751eeeaa64703639c4116107f9c52430458063f74d7ac1501f30c1be5c8140456a80c1bd21600cc080fb05888d507b082b7a03d0b560c00d25301eebf05)).1
private def s180 : State := .scan 367456553541 723778764800 97 2
private def z180 : Certificate := (decode 4096 (inflate 92 0x187a61ede962ad8b2d8531b7c014f4115e677bc3614c6df0053caa822c53f90866777c014f42e08b04fb750283837efd23781411661fe7f5e61f38a486175d20cb4c060934c2ff139bc14b10ae252643e701df3352a81302514c061be6c6099b076f32079624b05)).1
private def s181 : State := .scan 4651348779 9047234560 97 3
private def z181 : Certificate := (decode 4096 (inflate 134 0x249b9c8e0406d584415fb2961cf2eb96605ceba7b7bd0a25f1a6776bf0556ca6c1d7985fee75d00062276433c89599960a3e10600c3051f0840bb5df2e400c29dc4a48f6110576ca58c0018538c118061bf0a009246c3037b84ec0d73605d9583d8e9621fc3dcc5a33052c5c679160677cac009246c317a4350282b090aaf94b09ec19817743035df034000c0c31adab060f693fc9ab08)).1
private def s182 : State := .scan 4651348779 9047234560 83 3
private def z182 : Certificate := (decode 4096 (inflate 125 0xc9e4ac0d558f01a83046358a0dfbf48cebf0534e8e61f3f1b00cf0baebc65a63006cf3bbed2c760a5b07fdeaf26985fe2758c2863e34c061be0a8031df2341837cb8b143303076f0b56418cf00564824a60b918db361822c00730f9f8d806781411761fc800e0fd19581aab1e035f60a6cd1832854cbe46a332e2b41e1328b6ab00d23b9ac07a5b6ac150f45)).1
private def s183 : State := .scan 4651348779 9047234560 59 3
private def z183 : Certificate := (decode 4096 (inflate 176 0x7856830cf00b87700385066c2b46fe32191ab6bf6c40098c4dbd704acb77c0f8e958972931ed262315ec74b82ffbc56a94d061be6c5b67bbbfbe888c61eb2e40604012b37c74b18d0c718b0600600e430b6000daa56d341198fd6df832b5a86771fb2d0c4cd836c3aafd76027ecd9a34fd543c36d650d1c611a0372d5ab77bd280757a4f9397046958a0fb3ceefadb045c87f9ec094533d1118c49f0b60a67a222c3a0c116107f9e9a300c01c5006d5842038e59754b208c607800c1e2ef2b8ef4b7ec053f08)).1
private def s184 : State := .scan 260925662151 515692369920 131 2
private def z184 : Certificate := (decode 4096 (inflate 100 0x65563d238cc74f4bf5d8031e014f489cb62aae5225467acb8ffa306606c71a1ecb8acf3948c0312b035563c063d575332d9e4ac0d558f01a4b0536e8e6946c0d8e352a822c21349f250609fdf44463037962ac012b035578f36418600d55e3c74ac180180257c62c0003158306a21105)).1
private def s185 : State := .scan 327544980147 644615462400 65 2
private def z185 : Certificate := (decode 4096 (inflate 95 0x6d40c0303e025943ca4c10f8f4503d2255bb65a30a67a223bc83f0862bd9b4152947d866b6931eac28df36fcb8e53c4a4f920c3791574632d31cf2ebfba6830df1d829e346000c44f679d03c03cf99bac4d8ddf2b6e62df82b4d00c19b0b02512aaa33cabf23d2cfb105)).1
private def s186 : State := .scan 338648199813 666102644480 83 2
private def z186 : Certificate := (decode 4096 (inflate 99 0x4d63543947feba9596c6f1be399f898d7a829af4734837efd30f8f4666d052ea3fefb3ceef8029e91411621fe7ecf3bbed2c760a5b07bb98603f8d33d11161f2a08b80fe32997ccd6d2bd052db7d76000c44f671e030dfcf998b032bc56dcb3e0680304a24e8141c8554ac0795a4b05)).1
private def s187 : State := .scan 371957858811 730564190720 71 2
private def z187 : Certificate := (decode 4096 (inflate 98 0x3c03a1e0c303d9718d7ebb0c51b03638d50e503791411cd62d866b6931eac28c3b7a479c4f4b0c5d7f7e9b94760af0a3c4627b3cef49d50b822df6d60ebcc2fe3140d8608af37f3e25f1a6776bf0556ca67a30a7182300c9bc14c1a291dca6c5800538c1de564fb1c809b96dab05)).1
private def s188 : State := .scan 5551609833 10743591040 79 3
private def z188 : Certificate := (decode 4096 (inflate 113 0x160ebcc2fe3147c070ab7fbd1225f18354608ea96c2a2ba291dda0983e846a331d2b033911e030de90b09e8c23dca604446f0b5803cdf36300c0194a88c4d8ddf2c4c7b4c037cd8c115ed31e44b06300060cf809581f1d4003295111bc89611e1801b010b5831a54acaab06c31e184a9863d4f4c803b758319ea5606bbcab6c)).1
private def s189 : State := .scan 5551609833 10743591040 43 3
private def z189 : Certificate := (decode 4096 (inflate 127 0x5c678318300e8606b806e8f0f41f1e01b621a8f1188c606f0262d883006aab076f025917f9f5560db0b1a52c1bf4d5d45bde240f1eb8518f09a55f58af3bbdcd2fd8e9713ebb0f0f07eb73eb6ef2f0a1c9bbbd82b8edf6b57d40162e37aa0c0730f9f8e67e26f4b208ae63bde240088c4f674e9c41163b60c7229d971ecb8ba5f5d8328506605dd0c0d77e14637a)).1
private def s190 : State := .scan 6151783869 11874495360 61 3
private def z190 : Certificate := (decode 4096 (inflate 158 0xe8f0c6f20fc289b05d55d06e19c603be66b6931eadeeba51968c03175fdd34186f8ec1521470c01ae33cba8c57b856bbba3dbb89d90cf04654b63f719e45818f582c42c1d70f521812331d14b0636ae1478f14044be34c84f360a596faec010cb2f45872a8231a5a300652a23139ce995711a25be432256062896f90c8960c6000c19f012b01e58b0630026344b7c8690ab19d2d814960d85593ad01822a7a990338c8060525875f89466b0560603cb7d8)).1
private def s191 : State := .scan 6151783869 11874495360 47 3
private def z191 : Certificate := (decode 4096 (inflate 113 0x1b51e0c11c9a55e577d2b36e533dc7cd2aec38cfe597298a8038949ca44a8d7a829eb4706857129394897e20a609f746560603aaa0954c8e06550256433c13881411c12dc9d0f061801ded56007f9d8f133ceefa695795bd65d056251e1fa2be66bdf04569bf200cb075e60633d4115aaf6ec4181571bc2e30f7804116f45)).1
private def s192 : State := .scan 7052044923 13570851840 59 3
private def z192 : Certificate := (decode 4096 (inflate 134 0x3c300c4ac0d558f50e4d09184aa05045699e971e83e4703638d0f63b052f83f64188670f73168cc14ba5f5dc1a1515907e0b0608ac82bc58318f66c5b63c403175fdd36f5055051de28188742cbab822d36c0ca4f423418ffcb15ecfc60022b44d5c09593a00db0c115d0437be80635c67560eeb566c999486275c8e3cd8ac0c01c5282b030edd5919ba160c6009f31b9a59752c1eb6c)).1
private def s193 : State := .scan 150043509 282726080 43 4
private def z193 : Certificate := (decode 4096 (inflate 148 0x781a4a9e1e31d18188e7a223bc83f0a26c17552208ae33e6d1957934c3e76d822ff6d070652a2313b24de0bf0e44780c37a42c22a075bf9c32e390583af30319eabaab7bc480115a2448f57083513570b55830cf2255c261e1861e390d21d630c3d22563c5c6ea558787ae3c545641199b326531acf30fdc609f4e1675f2c4261f582c3da4a560c30db75f400c31061ba161806f2b0f6b283d296daa5863c01600cd416dab6c)).1
private def s194 : State := .scan 150043509 282726080 23 4
private def z194 : Certificate := (decode 4096 (inflate 201 0x3d73ab01edd5edb8f0f171b5545470c0f5c7791e06d82e306bbe6c5c47bb98e806f5a0c0c15e019e0de962c83f90781ed8e8fb40dd06ded33c2c41860b85067806b8d8ff00db3e5c563bfdc0c0d707503c78beeb75553841580e8f0f0624e583c6f600ab01f66640747954c0f531ce2050459df9eebc7818dbd273c53dbc783d2f4bedd4789e4ea3dd3cd8c7818d85c3e11eb8d80f09c2b52f9b4f3c6dc1e06b81ee86780f01e55829611eee63a0df5005c5f8786741fbd58f7403c18ebc0f3c5c1d906b81ee8678079800d759365a30ee738df36fcb5ddcef6aa3c798e5e1f95b27)).1
private def s195 : State := .scan 1650478599 3112112640 31 4
private def z195 : Certificate := (decode 4096 (inflate 83 0xdbd6703078f4fc96b05ceab71bde1a1e3d2b2fa70d0da830789b95d4eee8b4ade1385fdfa381e92c343c7a560f4df3641c1a26c61e0c0c2ef81c4300b06f4896280a70dd7f69c04ca12f54f4096060f537959252c18f408c035c8b7d8)).1
private def s196 : State := .scan 13170348009 26189363200 367 2
private def z196 : Certificate := (decode 4096 (inflate 102 0x2f1d6984c73d5c89c1a432c872c361924059714c09f302311b00181bd22872ae613b9e5e23fd2434c21203a0c39560c005feb9350c432240063001eb17403024d069d00e41b00c31e45e7034c2639e86306c30499b026a18864480f008246236309dcfbc14855c1b3d0c67cda8460c02c19f17)).1
private def s197 : State := .scan 13170348009 26189363200 283 2
private def z197 : Certificate := (decode 4096 (inflate 118 0x6131cf57227068349a690a31b5611172bbd68e060075a6131cf572270683498029e9643956627f9da19924059714c09f302311b00182671e0c48708b817bde85b1dad02ad89a259bb50a9a4d21558c395cb3470350cc16601c6e1588a118325f0018637f16e6e1ce29f774cfcb9860472375c9a862191200318010f87eb308ac181864f05)).1
private def s198 : State := .scan 18683516943 36903193600 109 2
private def z198 : Certificate := (decode 4096 (inflate 103 0x4fe6b06066b6f9924059714c09f302311b001826751b5b287fc9da63e6957fad5581070c462866067cda2e6a5faec7818a4f938111fb001828785c395ce7a58c50286a67a223bc83f08628f97614272983fcfc733f14e2055dd883303638d1ebcf570c446317d2c1832861ba18002ea558f63b05)).1
private def s199 : State := .scan 20521239921 40474470400 97 2
private def z199 : Certificate := (decode 4096 (inflate 103 0x60c3120a143e3e0cd8ed68156c4d12cd20c048b08be07e6d181899f8a3400a548e15e5cc3023801dbe1164dfe48c18131eafb40d63830335a0690c0a1cab72e19c1b0cd6d263d5f6e9a08e2b11e061b3ceef8029e91411c9620186261f30c4de0a80c8e0406d59b15a0e600c4ae4e5806466e905)).1
private def s200 : State := .scan 306287163 595212800 79 3
private def z200 : Certificate := (decode 4096 (inflate 135 0x766871cf44477907e144d82ea873cac4788c41fe7e399f1e3b052ca3f64180c5d7f7e91bc8aba61c338018f0bfc1f230d07c060a58303024d3031dee39403d2de015d1e01d0cf063af76d2a563019e18601e5c165e8ce208fa96bd8c63c03a1bae06c04b19e000c44d8d272b41dea6f8e96036dd2faec1aef2a99862ec631e01f4c918de58ac784d031252b062bc563c33c0018bb2b24fc6)).1
private def s201 : State := .scan 306287163 595212800 43 3
private def z201 : Certificate := (decode 4096 (inflate 193 0xf033c036c33c0780e867860c18061bc2d5e317f9d80743064fbfa0083c1cc740abca1eb172bbb68e0c184ee7dfd0041e0e63a055d83598b9599b4718bf63b0536e8c1ae018a3fdeab10e190678378300e8606b8fb05a2faec60183c1bc1ae1403c38f36355418d9518a0620c09f302311b00182671e0c41a4d11aa063055c99980610f6180e230c92e1e2e7f2fec831e5cc302391bae4d4310c890018c0087c3e73438b4268d12850f65d178b95dd3477dd79e3293781a1997904fd8176822fccf8671b05f5005783f181e83bc1bc1b61805c28f82999e37a)).1
private def s202 : State := .scan 8527679433 16457633920 43 3
private def z202 : Certificate := (decode 4096 (inflate 121 0x19c783783744ca44bdc5665ca650038a002a8c68ccd99947a1fec18378238ac560a67a03d0499e77a4eaa42af620c8683e11f2856810c1e563d65d0558d3d8e8f83cc7ab7b5795def0dae7229c608c0326f053ad42480cb075c0d80962ae0da20348690b06001a42ab1ec14b1098c46e3f719e4e2e106a25bef45683c446f0b558301f2e86c51ab1d)).1
private def s203 : State := .scan 13557237057 25921517440 37 3
private def z203 : Certificate := (decode 4096 (inflate 96 0x1879e2e14600e8d81b1c6b498569ca67b12f8d3213cd829dea030d15f3352a822c76d0788c4f66c1dbf9c6134a35de240f2b49e0a6aa7b30ce8f0f492378df1ccd836c82ad28e783180e19c3dcb3e0a9594ff419c8e3c77e1421bc2d6116a2af60a674787a22c03795a4f6c)).1
private def s204 : State := .scan 499731687 952340480 43 3
private def z204 : Certificate := (decode 4096 (inflate 105 0x173a0f619a004e204bf0fb75311189ecf3ba082a769e7819b3ea63c03a7be8f75ecb9732906527a11ad33330cbc0cb8d86cfa98f01f1df9482957a3300257582ca053cb36f4b160c7418620f31a26ae90b1b486266c095ddcad80812cc0165c537a452b90eb166038d862b10d92958de061ea6dab6c)).1
private def s205 : State := .scan 499731687 952340480 37 3
private def z205 : Certificate := (decode 4096 (inflate 126 0x3a81e7819d7995c8e06c71a1ec760a62d180fe3066f4895641c32f032e01e64c0ebc3c0c22d19829b6a00ce453b2fa6578bdba989d7223c061bcb1f98640a7ab478078f0f6c7a460fa1de5631ace0173a7a16ab8880e54b30cb807aea99005d4ac6f4116d7e37da1e28088c4f671e035ce08c69698c010d8fdc615199b158ceee8c46e3fef5583232867bd746ed5)).1
private def s206 : State := .scan 16120377 29760640 37 4
private def z206 : Certificate := (decode 4096 (inflate 118 0x32ed752ce139ada4c62751822b54f9b4787a0d3aa10de90f896c1f14c6bd1e2a1136f67e04b33cb818d119af0c3d4855b4f99609dd2586d58ea469e18d53c5c36a7bdd0ac87777838a9e802c32f41599e066d6e52b1e13b934a9806f2b494b280bb379672a560c53c3c0c4500dcd3049a82b3af958f037990dd0c3c0c37a64303d3324b37)).1
private def s207 : State := .scan 16120377 29760640 17 4
private def z207 : Certificate := (decode 4096 (inflate 207 0x6f579af001bc0c3c87b78067975521b1628386d860170a0cf00d71b1d0c3d82a5652c15e0c03c181ba01bd6831b560bf003a181ae01ba3c3c187acb8b06001819e01b61b61e0c7912ae0c063e29e97726251c0c7a565ca106018018335b601bcad80990006eabd221d6f48822c7d6bc1bfc036c743578ac8f5d8cd9e9f6a9829ede78509e0c15e019e2e38c035c037433c07aea81411b58671be954bae60f0c7180f06d863e1dca5811bc6860df1d2f33ddd18837ec7b2e6251c0d7ccd001bd2c5676b2cc0ef9821f9a01b563b120346c6359300c0de560db2a590464618fcab9f33e6e5630be96327)).1
private def s208 : State := .scan 12416410377 24488755200 97 2
private def z208 : Certificate := (decode 4096 (inflate 104 0x8dc527f31f3572eb0cf54e61f4a9ddca11873607f64188f50e4d09ddd10c11c8341f100c9e54708f3b11e27b8f9a55feb556041c311891c663b175951de130f9f8e67e2630f65d0538e8ed0cf3c0c3a32b035563c06bdc1189620186261f30c4de0a80c8e0406d59b15a0e600c4ae4e5806466e905)).1
private def s209 : State := .scan 400529367 765273600 43 3
private def z209 : Certificate := (decode 4096 (inflate 148 0xf654c746c080fb05619d3c336eabd27c9c0e74ba0a98a39e2c1d79818c028dadc11cd865e065de3d73a037abc0f3c5c0de8230b0ce006527a13881330198b79b035108304d64e6619b78f1a0cb83caa56318f4cebdc2861e2e388cce1b1f00463bea994ff419372b0606eab955c21ec30652a23139ce9956f3a5cae0d1490c2d863d81a62460ca4b02331d3e54229a52dd7d30c741cc06f0b5637818f54f4015878b926dab08)).1
private def s210 : State := .power 21080493 38263680 19 1 3
private def z210 : Certificate := (decode 4096 (inflate 134 0x3c317787a0e6f88de616ab0be420d1407d60b7d834bb99b6e06b8578300f0606e80630f00d193b2fd77c0004e1836201c2a43320601d54ac07caa05045bda4de7887b0c0711860300d1b85468014a88d101999864f46f48c23d53f9b4781ec2bcb48f062e3630c3d37281958572986dc67975cb31e015d2dbde24008ad12254637cbbe1c88f1eae1069049cac18d2415e6ee66c9d4ebb)).1
private def s211 : State := .scan 21080493 38263680 29 4
private def z211 : Certificate := (decode 4096 (inflate 116 0x31d00014a0f4895cc3c338fe34cf444630379141191623c64c3c1861b6dab1d2c0cf3931a21be6cf1a7b1d1e187831a4b7731b0c3caa59866dc552b494b2814f2a9983d4c18e6131ef2bc1edd4db3c7b6ed017f82f031ce6e6ac61b66b2560c33cf0306372d7a7d6db58de0c3c3de64303799a4b522c3c18c787baa95aeb1bfe8f745)).1
private def s212 : State := .scan 211078976409 417669324800 149 2
private def z212 : Certificate := (decode 4096 (inflate 102 0x21f1e8a5b5563d96f000df86751eaf0f8f4663a695faeec71a0348644cdb10031f340377d9547da4c626cf9b1645eee8e6d2631367cb8b02f7730fd111de60258feb15572912a33d65c58c6f8d8067962ac0dbed2cd8adb498c4e7102560029a0c30baa04c00644b1c5683cdcb121583dabd05)).1
private def s213 : State := .power 6808999239 13052166400 43 1 2
private def z213 : Certificate := (decode 4096 (inflate 105 0x31e9ca9ec75e0c246061bc0958e396bc263d5f681ac63d9b415d547780625606aac7a872684eed860f2ac5cacb3eda03679ddf0053d22822c43edd40a3215c4a4e50c374829a34600897c6990995575b74b18742cb12035da08badb0623f719e45818f582fc2c1d70f52158309a50586d692e145ebb)).1
private def s214 : State := .scan 6808999239 13052166400 47 3
private def z214 : Certificate := (decode 4096 (inflate 138 0x7a5878b826b1aa1e0c3120e41be5d054d3f9dae14600ec71aa1e0c3120e45622e82a3d4c01c3dce46b10546ca4c60cb075c0d80962cb6c0c01ceac1091bd215706a244b9518004e166d597161e61e78a337713b219e08ca96bce359e95985d5025667987cd2b0303cdeb81e1e28188457b4c7963d30ce3cf4d64322624b667668a5b5599e61ca956009bddcac3c89cbeb267804f5bd9f56181eb74)).1
private def s215 : State := .scan 6808999239 13052166400 37 3
private def z215 : Certificate := (decode 4096 (inflate 157 0x14f2c2d23c7ba050c03a29798f299ec73d111de41f85fc8ccba0a73d1f02378df1ccfc4c61ecba0a71d1ec30549f24186f48822d43f90004937391c0caa08b0fedf335a6580620f16f71803067990053cab1ec0f0aef5d87daedddc56a370a636fa6957fae962e5b27bbaebfbf4c3e3c1837cbbf263949821965e8cac0d2782975bebb065c6797589b1b1d851bbba31719e5d4635282a18012400a36c2ac9e4e1580c03494c2ea9c4115a5f3b1f8fa55)).1
private def s216 : State := .scan 8242472763 15662599680 41 3
private def z216 : Certificate := (decode 4096 (inflate 103 0x5ce830f3de00ab0c41f85fc9d4d3d8636acba0a735faeed0f141832951189b7a58ec96d68079e61db567d82c0c0cf321e42b8949f25ee08e8b15a2cd3ab0775ab363d1f9dae0b34eac17b55a4f52cf0c4858eb7912c300ac3c3c5795c61c5394bcb48f1e2875bc09607a661e2f2f0ac16dad27)).1
private def s217 : State := .scan 8242472763 15662599680 31 3
private def z217 : Certificate := (decode 4096 (inflate 134 0x781894494acaf5d8f0f77978062ebfbf4dca078511ca627b3cecfe1a37814115a07a5b03914e304601937829d6a12406583ae06c04b15706d10187b362c5c678deb80003176560f6b105314a5e1163c0de16b23eb6dbd0ca6eff3831adf9c472d78b8e7975fd8306f02822c03edd5e70f73918683e11053dd42a600b34eac17b55a4e963098d10df1d2b03006189b960dfa657ff8fa55)).1
private def s218 : State := .power 358368381 652608320 23 1 3
private def z218 : Certificate := (decode 4096 (inflate 136 0x3a3c183147954aeef5debc3c7863c0156d7c630770f39cde8e9a173a0c3cf086e0204ac3c0c5de0f31bf2a06067c7500c36c1bcc5508a01abc5606556b05b6b46e83c79b96fb063940ce8abbdd3c6d41888ef20fc2fe4ea69a6822e4bf9006003679ddf6963b052d83ddcc3a65f33400aa77a08c0b10621965e8cac0d27c29dddd440c44ec867912b21e188b48616c033ade175d1bb757cab)).1
private def s219 : State := .scan 10392683049 19578249600 37 3
private def z219 : Certificate := (decode 4096 (inflate 101 0x15e43ecd41d633c1960ebcc0c67a822b55edd5e527a16537c14c350934829406c04895613d4b1d19530f734b77978560b75f2c3c0c67a684b460f67bc01561b67e7a6b7d58e85d8c747861e7515bc0157230dce1603757b7cec3cea72dbaf730bb18ebcd416e70b0c02b07a99752b0f359)).1
private def s220 : State := .power 358368381 652608320 29 1 3
private def z220 : Certificate := (decode 4096 (inflate 138 0x2efa98f030f14180cf4e896b1d7b1d384a6cf9e60d48b1a701c2670b03037963742c1ef4a59d381a463147c04b114f7ce1590a9b9734e06918c6a45603464ad274030db6de994a9bcf06f41cc71167c7587ba3c45bda06b1c1819ad918c26f172cbbf758df1ccfc51a0052a470a60dd22e705faec790994533d111de4663b055851cf0f140c422bda63cb1e8fd6dde5e107b9ab0f77b577f87cab)).1
private def s221 : State := .scan 11109419811 20883466240 37 3
private def z221 : Certificate := (decode 4096 (inflate 119 0xdbc033d2cad20c834dcad272cb8e414a888c51f2e74f6d3d3ba4b02331d3e5406ebc3c181812be31590eee61bda9e1e78daa54de939580c375683f9ec3e99df180fac160c67a684b59f95dade90329307716edd46db8f0f7802ac6edd43acc3cf693a018d2155b5f19a42c06daeaf5d8f6dc787bc2deaf730bb19e552b03cac1e66ba96745)).1
private def s222 : State := .scan 358368381 652608320 31 4
private def z222 : Certificate := (decode 4096 (inflate 83 0x3dd00de5623f180388b1e00adb0ac0613770f6d590995dcd5637c603eb1372b0f9593483ce173eb75302ecdecfac2480692973820690aabb9579c31737b87bc01637e31f703d2530464de560c3dd54de563dd54ac0f2dd5ae75e96dad25)).1
private def s223 : State := .power 1240029 2125760 17 2 4
private def z223 : Certificate := (decode 4096 (inflate 140 0x378f5d4b147e5630f0869e0cf025cdf8c18a7b4a9610defb9d776860620c28db0aac26f789680c2bdadb00ceb7554e15ae3d5030628f2a95ddebbfa4ae4e9b77458f030630f610cb773050e83eece1580c18a3f40581831a550279b751e03ecbc0f0c7478f0303741b7836c078694b4ef7730c1861752b56ef7c92f4ceb79657537e11e0dd0cf0601e6dcd83faec12fd9b16d3ebb03c95cebb2fa1ddf32)).1
private def s224 : State := .power 541892673 1020364800 29 1 2
private def z224 : Certificate := (decode 4096 (inflate 161 0xf15e43dbd273c76d78f14650e4d09ddb0c1f01c2b6f42e36044be34ceed7e0aadeda1ae33cba8c57b856bbb98f1083cc58607912b33d2b30baa05166cbaa90ab63f25e28098f9ab975867aa730fa54ee7dfd000606f6b710ff2006aac7a47199b15c974f0344f679d9fd28df1d82b828f1ee453b2e3d97158aeee6619d798b01f65e07b63a3f4cab05d2d9e0f1eda9e01e3c3dd7b362d27d77230652581198ea269e7819b1d0e9ead5b5563c00d4936d58e9591ebb)).1
private def s225 : State := .scan 16798672863 32651673600 43 2
private def z225 : Certificate := (decode 4096 (inflate 116 0x1b1b7d34abb0f9b05513f9dae078c43c9c088fd83caa872ad33867018ef99ada4c626de914115a87d4b781e78e2a3c3cf00c4ac0d55ef4115c07a5cd787b967c14f35063a1a2335060c0df362d27d761e0f59cf2e01e64e55025713f213ba4b003067a42b09edd4c0c51f68a98f5cf22784b4618830dd0b2bce719d3cab063d57b1d)).1
private def s226 : State := .scan 541892673 1020364800 41 3
private def z226 : Certificate := (decode 4096 (inflate 103 0x3cf4de1862a2a3d8e9b2a0f09cc3cc37460e85c6de060c6a45603464ad27378f1e2e1b562c1f1d2b91ddcc384c600dee2e69c606f83b1b96cde648c63522b18c3dd3d0158f7687bd64ce8384b0e54b7bf56878f3af9ba52639c8c51f083301a42ad7796dbd3859de554c147862e6cca0b1d3745)).1
private def s227 : State := .scan 12463531479 23510905600 41 3
private def z227 : Certificate := (decode 4096 (inflate 66 0x2e741e90acf140c422b208cc74bc9f5d8f2b8c39d0f63a59d38787b6e0c5cd567879b1b408f1ebab58b17033caa56a9e618df838540f1d41e56179532a96e8a5607958787b6db7a65a4)).1
private def s228 : State := .scan 12463531479 23510905600 29 3
private def z228 : Certificate := (decode 4096 (inflate 168 0xbbc78187ba0c79c649ee9e71a0052a470a6f57460ff3b5a0c165e8cac0c0785d75f7e1d15f33403afc14bcdf5d87a63a291dca5c564beca0e189d44bb0606047e4a8f37e995ffe1eb9d061e18b9e04d1f08f5c28c8a4fe63e60c5de0a903faec79fbf4c3e3d149f8c18c19adc397c9f6ea3c3d49e8594c2bd829c4fced7062a2b20be95c4fb2ae30e741e912dad30f9f4e161ce2b77ce129b38183d38558f0c600897c69941aebaf368f0f0cd9e78184bee8fb7778061372b578b325)).1
private def s229 : State := .power 23560551 42515200 23 1 3
private def z229 : Certificate := (decode 4096 (inflate 142 0x6c746b85060678b8519a8819e3b69e79b051e18783183cde9134696c74341a280693a01bcadb0aac0618bb2d2d20c8318e82ac065db3f329a1ee8b77303f958bf0662c192761ee8f0c3065bf8111fb72a08edb11e3270ac54547b1d3654227b593965d52270e6d3d06947fe16c01fb76211ea1c9a13bba2182390683e2019a6872fcbedd4faa9834b678622b44897c5eb0562d3d8e8f83ce46f0bd6331f532)).1
private def s230 : State := .scan 683255979 1275456000 31 3
private def z230 : Certificate := (decode 4096 (inflate 128 0x63dd067b01d2d9f0831b3c3188a55f5a34f63a3f5108304568912f8bd65c564bbb99830c5454077b57a3f9395ad59c0f2255a8fc307c531af4783f3b5de1ecad68f6deb810f36860c4a24efb775e78a9e802acef8c0f3c21b2a55cfa6e6f3d37b8c831e18f543147c2157b22a99836c61e1ee8ab3d9079ea5b6a9bc6e8fd22cddcc30f3d4b3fa3d9ec78f55eaf4b745)).1
private def s231 : State := .scan 19814423391 37030739200 31 3
private def z231 : Certificate := (decode 4096 (inflate 98 0x18f7419ec874b61b6dab08478628912f8e9958afe4cee92c00c19e90b9b4bc3132b30baae0a3cda31ee83837b8c1503c7507b5bd62b01edb7771cf529379cb435b59b187b6e0c49cb5c17baa959ce45bb986d67a9606eac2f9d879a82bb3d760f2c3dd55dc03e7d9e3d37958f301)).1
private def s232 : State := .scan 730377081 1360486400 37 3
private def z232 : Certificate := (decode 4096 (inflate 57 0x61ebcf74ab0f765e2e1ac9617ced71b1ea47c94b1ff525431e1ee833d4c82edd4db18787b6f4c8cfc992a1d6ead73a79563d2db3c7a563c3d4ada8379ec7b37)).1
private def s233 : State := .scan 23560551 42515200 29 4
private def z233 : Certificate := (decode 4096 (inflate 69 0x1971b774f11ee00e96c36c6b156069a505f3e12c0f4de5692975f63f3018061372cba98eadadccdbcb13eb6daa66018f4ac1e5baa98c787baa958f75537b51522c3e962e36f2dd6eab1e3795925)).1
private def s234 : State := .power 447650469 809914560 23 1 3
private def z234 : Certificate := (decode 4096 (inflate 122 0xe8f839bc3c18f04096c7d6db79e6c147861e139bd15d1ebb030f21f83ac3eddd1c03496ee583f13f180095dcd6f7e8a01a4e806348555ac99b0257252b07a70ac0c5e907061ba0c1867813a798f36342bca06bd1714f4f63ee06131a25be4348558cf36bc9183292c3ec160cf4868ea58ff00dce158c63c3c5c61e3db1e00b037ddcc0f5330f358ab)).1
private def s235 : State := .scan 447650469 809914560 29 4
private def z235 : Certificate := (decode 4096 (inflate 96 0xb80cebc06badc74b6060eb0561bc0bfb1160db156ee6187954b0066397a59adab0c6cf864363e008c77d534f661e770375bdc03d1bc72af645631e94ac63a8ade00c75601a1461dbcc8aeddfd180317657a7cec033d67d628c3c3de6467e7f72ecde0f2cdacf59b9587925)).1
private def s236 : State := .scan 8505358911 15390502400 23 4
private def z236 : Certificate := (decode 4096 (inflate 135 0x1f706060af0f063004dd334fec193b69e79b050eb1400c2a2b3b4861806f2b0f57b1d2d6b8311490aade6f7896798359300c7f55e406b796ab11d2d8183ac15a22c7802c1ed27f901b9c5ba298358ab0f3c5c0c38a5057f699dc7e4e6aa86618dee2ce9c0d23934a962806f67e05e583b1a4e72a7b5501375e96e8a600c06251735697cecf52c41e6e5667aef4a567a9607a6f2b494c745)).1
private def s237 : State := .power 28520667 51018240 29 1 3
private def z237 : Certificate := (decode 4096 (inflate 115 0x18e23385adfa247a56a7ced25300dff4f5f941ea2ac6f9d83018bb2bd3e76929806eaf2f9d87b6e3c49cb5c106bac2edd4787a4af377461ea5b1f3b5c7dc33b750eac7ad6500cf9ba0cf4de7aa79bddc1ebb6b76606464d9db990c1f5c16f0f6dc7bafb2ddd2bc9954accf5d8cdb29e1e49756b33d4cb4aea59835de595e965d4ab)).1
private def s238 : State := .power 655975341 1175545280 29 1 3
private def z238 : Certificate := (decode 4096 (inflate 95 0x60eb05de08624c0cac15c5ebbabce18b4bbb4e2a8cf2a99d6eaa63af66ff288b06b27694c583173589f5b74540a0c19372b9bd763db71e1ef0b7ad2cc0c690aa9585f3b1e3a87a9905dba8141d05f3a90f0f6b6d9a5dd98ffa92fc87bfa065c8b6cf2b1ecf67a563dd6f32)).1
private def s239 : State := .power 1240029 2125760 23 1 4
private def z239 : Certificate := (decode 4096 (inflate 63 0x1d0018c1d60ac6f5dec2a2ad4f9da4a6019b6dab37300f57a5b6acdcc2f8019e9bcf52db54c07bd418db6de5baf7f4f52db54b0f87aa0c3ccd757700eac3d8dd563d76babb9d3)).1
private def s240 : State := .scan 1240029 2125760 17 5
private def z240 : Certificate := (decode 4096 (inflate 103 0x10fe877cb81867819d15d6ee66b8d8ebcd7cc0194a88c4d8ddf2c1822bda63c89613d18306d8583050608f9a5b3c311ca0af89f9b4787a93d0b2eae08b4db0f1e283065f4ac3cb916518f171ce61f0d8f87a44ac47b751e0ce327adacc6fb54ac7b17bac9ee07f2a9aee17d2ac7c3d72af52a55)).1
private def s241 : State := .scan 1240029 2125760 11 5
private def z241 : Certificate := (decode 4096 (inflate 228 0x7baf3261e939ed761b67861e0c6d036ddcc75eb85060618b8519ce33c89797e3fcc9badb6f0783037406a8f2ea913d9fadb3f95d76b36f3dc474f3cb85060f06b8519bb19b63bb45829d2a1530f0cdbc78078781e797030e2d683cb85c0f74037a59e731cb4c0c15e1e0df3f1837830030f00cf197ba9e0c2e01ba0fb1172b0068e782fb56105b5f3b47e837ebe954ad3b98c7ae1419e6c2cf3c18182bc3c18c3df83a53d8e8c0cb851878cbb0ff07ea7c6062e1461e0c0c17d6d83138812e6fc60a741ee6ac92960c63d8e9606716031f1dedd40c4187452d17d77e88a72d7369839ee55025643d812690aa958314f4c80f9f85ac22c0607cdeb3c64c3f4ced5)).1
private def s242 : State := .scan 3532842621 6906594240 79 3
private def z242 : Certificate := (decode 4096 (inflate 109 0x15e47c07bc0dcbdd69d969823d1103582bc685faec193f30db0b000a0b3e6d052c17d770686456378df1ce204b74fe42130fc1524180390f9d8f4b86677a4ea962b2871cf407a58b08b0620cc092958307a59b5611850c51031fc9453213a6aa644c3b7b84d279ac55832f6b08f01ae341601bcad25306a2b105)).1
private def s243 : State := .scan 95482233 181752480 31 4
private def z243 : Certificate := (decode 4096 (inflate 185 0x1530f1ed80de03d48ae0b94ed4792400af32b160c035c2bca0c115cef6ec4181571ba3c3d073180578336cbaabb0699be15ff77ab8a8f0f8d0f57b1d30030c3b756b9def12030cebff29199e00ab065f7f2af5d818f0f171da0c11e033c1bc0740baa58ab18cb46e86848dd1e1e8398c02bc1ba05df01c2bdf64787d42d56a7c6030335b599e0f4cc3c3c5063c3018335b498f561461dbc8a08ba4fe427630d15f23418ac414b0df5d832854c952ae0d51824ae0d0c8af69806f9b441817dd5c2e3934ed512ee61dbc2d6745868f57b36)).1
private def s244 : State := .scan 2508578667 4649834280 31 4
private def z244 : Certificate := (decode 4096 (inflate 121 0x17033e0ec61e43cc2bc1baf66c5ee0bcd828f83b1802ea58eda0e30e3960dfa656a7cec03f6c465661b0ab59f909d8c0de56ef958190631cd007cb59d7eee56063c5c11c06006b2574bbba3d1f07c210b2986c8e9a378130c7b1d300c3114ae52b09f8c848dd576d5581ae3079c2ac0d4167dde8460c1986b27e949851b615581801dc3d4e19f01)).1
private def s245 : State := .power 8680203 15146040 23 1 4
private def z245 : Certificate := (decode 4096 (inflate 97 0x3c0c378f78295c1b1c56bdae2fc33618303caa572bf21068a01b9b97fc21a0d3ea8ade00adadaccf0300c4dced5063655e115a21be6cf1a7b1d02830656136cf84162131803578e1501819e00cc3018e22c1ac95d5ebb18b8e8a674dd14b0300c49b96c5cdaac629e5baa9bd32)).1
private def s246 : State := .scan 8680203 15146040 17 5
private def z246 : Certificate := (decode 4096 (inflate 115 0x3dd0dc5460c3b8737bc4b3cc7f8578b0308d0f4ad7d2b379d8786306d87417e4b4612b786d5e0debe9fa9f1878434f06060462ecc3d44d8b9c187b0257068a48616c31ec21063d8ea7e64374f87a690aac18a53199b960c6d69298ea339834a24e62a78618e8f3dd14d94f6a96019192b3d530cf3d2de64063caf4b6d52df1ff501)).1
private def s247 : State := .scan 668375631 1275456000 31 4
private def z247 : Certificate := (decode 4096 (inflate 102 0x1ee8618b8506031ec0d03293031d78783187a0e3176bbe5cf3d91e20c315e978bebb001857831ac99aa113dac9cb067914f58e869d8de16ab61d2c628f83060de3d819583133b31eebe59b0ac3bb18031ed87f82b06266c0679e0c76d5643ccebd8ea02340691ddb8e5baf960c75f884657b36)).1
private def s248 : State := .scan 1032944157 1913184000 19 4
private def z248 : Certificate := (decode 4096 (inflate 130 0x798b1e065c2807831e16ae57e32130f30af06e8607c74b06060461e0c093c480f323d4115bfe3c1e5d4cc3047a2803035d9749fc84ec61a2918de90ab0dbde24008955b8f362b060011e030de16b060a36c3046ae6d18f1704e46281466ee276433c11952d3059a14c0e6960c0c1adb7a08b3f042fc0338b482951189b7a58ec968c2340603734cf2267c8ded272b1e1eb6c)).1
private def s249 : State := .scan 26552740977 51018240000 47 3
private def z249 : Certificate := (decode 4096 (inflate 101 0xf741e5634060cd6d661fc84ee63a20348690ac57e401960eb87a90ac184d031252b4960acb774f43116065796147b8cf22c0cefab652c6aac5745a6764b4c0c08c5d987a88e95a7e30a765c7b2e36d40628140c422bda63cb1e92d3030250f52c0dd577b8e4d2414abdc600d6d55c25eb74)).1
private def s250 : State := .scan 33479542971 63772800000 31 3
private def z250 : Certificate := (decode 4096 (inflate 128 0x3af0c72b784bd01260360216e8b10623923b9420bc0f7730f87b96f489bd2d3000e7916e52c0311c030f61056a0638c6036c6b3cedf3b0f316f61e032c1d79818cf5045f6d819c8a765c7b0572ca62335e1e965c66a844f15153d5c0197d4f0f20f31a244a55026a4b6b8c39d07a44b6b486266c09c2cdab082b030070961ca9fb4b9350560c69296215372b74c7b03)).1
private def s251 : State := .scan 1154466999 2125760000 31 4
private def z251 : Certificate := (decode 4096 (inflate 114 0x3cb031ebe3c0ce453b2e3d97158aeee95cee93d09c4096b69838c1bcf59717b5d8b0c5d72cc7962c43edd478021b1fb8c2a33362b19ddd1a834e8c287912b91f8c984c5bd700c41b1c56c05c0794687c363e1e912ead2300c4a0192185ac18c1eef4bd00decfe7e17e019c58070961ca95806ffaae54ab90aac7803d22f4b745)).1
private def s252 : State := .scan 1397512683 2550912000 29 4
private def z252 : Certificate := (decode 4096 (inflate 117 0x3d47955198b1e0618131a25be43485733dbb1083cc5860f8eeae44ab23e307912f8d32138efcbdf641e835e06f025c5a407079c4adef22563c53d068a7bd806f2b49cad8e2b1ec0c7b634c745231bc115c2fc84ee92c00c19e90b9b48f0070961ca96f7e8e07954b78133cf2e188186b27e94980c1519c305d538f03c22d415baaf4952)).1
private def s253 : State := .scan 60761421 106288000 19 5
private def z253 : Certificate := (decode 4096 (inflate 129 0x1e0cbbc0c1b9c32dba8741835cf00580c1bd25cb9eebe59b5062b0975d879e0f38f07abc7ba854cf6c7430c5c283f341cc36c2c83ddd4ecbdb5564196e5e791690dc176f7a153254ab8d81ae6ab850f6d905334a5fd005583c3cab5f99dd4ab9f9bcf59f59b54ac3e56005d67a561e958f6063dd07076349d56ee6187a42aa63c019e7973e7ea2acd4160f4b1779552a55)).1
private def s254 : State := .scan 8081268993 14885634400 29 4
private def z254 : Certificate := (decode 4096 (inflate 89 0x75e18d8619adaeefc3063a0c3cf170a32bdf2033c1ec18d62c0c114e9bdf9edecfab03ddcb6aac0e868331d0c3781325ee614781878617b5a41e59d3fb8c0301badad2300c77019772c4f9ecf52b578c10fda8c6b6ace75de247a99030060f9b959eb58)).1
private def s255 : State := .scan 425329947 744281720 23 5
private def z255 : Certificate := (decode 4096 (inflate 102 0x1e1e1837a0e630f06186dbec16b5c067845a1351684b61351560c53d708343e1a7a99694b75f2c560b00678bb0311160d6576ee8d0624a9e8130c0709a8ab01f8c0181b1db7990053caa9c4cc30379907954cf2ad61000c84cae4e5ae0d5e70aca0ab0607a6f2b6b6c037959ea560f3d4b255)).1
private def s256 : State := .power 177147 265720 7 4 5
private def z256 : Certificate := (decode 4096 (inflate 76 0x1ebb316303d2de00b3ecbc0f617c80cfc1025c78478633c1838f6178e6d1e009cdcdeaf730fc31cb37754559431ba0c19c6f84a960c756d8557afd50cd8e861bcc96fcf6f0f6b6d5a5b0db0f541b5afa617d2ac7d32)).1
private def s257 : State := .scan 139098127311 274095494400 83 2
private def z257 : Certificate := (decode 4096 (inflate 90 0x19adbe6497b2e2ea9e5260f4c3e3d149fcc7cd5c8b5b61cab1acb4c310f270223f6dfb1bdd172fb3ddd35006cf3bbed2c760a5b07bb98603dce470371b6c118126987cc3177829820fd19587a58ac304333b7d40644c37430490028db0aac00c67a95abd05)).1
private def s258 : State := .scan 7320954069 13704774720 31 3
private def z258 : Certificate := (decode 4096 (inflate 117 0x363c422dee31b0e7975fd8f611052fb7d761f25ea4194a88c4e73a655bce966f2b99ddccc0c1bcacc7775e4780ca4b0dab1d48ca628069297f82c0945cf55d4952c060c69299adaab8d8c0cf00564263006af1c2a15a1e3c5c1c63f4a46139b9aaceedd4c18f55d4842afef76664a96060184dcada437cd282b30799a4a636b19d7b59)).1
private def s259 : State := .scan 7320954069 13704774720 23 3
private def z259 : Certificate := (decode 4096 (inflate 122 0xf6c1dc0c2c8633d2b45f8c0031a32560db7a58d9f0da1e28c3049a61f39d7e20a78d1878f78a8af69806f971653ebb1e0621515952b2487acfcb193a9bcc90186143c015c2fc600e0f8aef2b41f900c5e06f025603f19dd6f48956ef3b3c5c746c0d8e3543c1862406143c021cb14ff25e6c0379774f3e63690c150630f3a83db0ac5cebd75489be55)).1
private def s260 : State := .power 481308399 892819200 23 1 2
private def z260 : Certificate := (decode 4096 (inflate 157 0x3cd7f0331de704b612c33d4cbbade912adde761e3c3679ddf0053d22822c43edd5e3c621d0b29857b0552e85cc1f61ea4f0f3c57795a0fe4b3cf0f3dad78ae07775e78b594f3cfb0576f3b060188e0180030ce180c13d0186277430c4c0c6069fb02151e9d00e0e009a01a80d58461e2e56601fddcc743432cbd19581a4f052eb7d7637884c6896fef9793ebb924c263de5783dba9819b0e0f385ffad79530f1e6c2ac0cbbc3d4156061ea595ec756ebb)).1
private def s261 : State := .scan 481308399 892819200 29 3
private def z261 : Certificate := (decode 4096 (inflate 162 0x6dea6e80acf086597a32b93c14d75006bb51edd4c4500d252ff06a61e3dd7d76ee61c458f005dfad070a30d64e5dbdc3ce70b9bf738b28f8415ab478078f0f6c17787878f1754b156cbd4b0cf15a060de16ede63c3b3938098a9e067b5dcc06093776be6ad0a0183522dd14b0f093776beeb77335c0309b958c7385581879d4e5b77980c8c9cb43b8ad49ce54f63af2a72a5617cec3363af0f7452c70586d61eba962e7552c5df0841c446f321baac66de3796db745)).1
private def s262 : State := .power 25332021 44640960 19 2 3
private def z262 : Certificate := (decode 4096 (inflate 93 0x3ce98f2a7b1bc47c6f7061d2e4d06f74347abd8e95dbcec3c30cf4c4b10f1e3f0af2f35f119449cbbc13070ae6ab0bb751f012b49756788c6c21a31b618aa1da8a48616ac47b762067a4307980d71cd78eea85ab355119449cdd4f3c4900d8e2b8bd76307b5dd3d32)).1
private def s263 : State := .power 25332021 44640960 23 1 3
private def z263 : Certificate := (decode 4096 (inflate 106 0x1e2e38533caa93dd2afa61e7830e0f2fba3eddd549b97f5d0ca8ab0cf005baf2a61e3dd7ced29378787b5b6cd2d87a44db3e02600c5d9747d6db54c112a0b27c23ce989f187a6f1e96e9ba2a3e82ac3db79e36a3dd7d36eef00f24ad3774a3a6374f4019ae031831ea5747aec66dee9835de59a918dbd32)).1
private def s264 : State := .scan 4281111549 7588963200 19 4
private def z264 : Certificate := (decode 4096 (inflate 90 0x1e1e0a8ab1e29e79c5a2335e18076f4856b3dba8141c829406c048956137bc36474daf6ae90e1a5eab17060c4dcb6d58416ef3b0868c6e8643f3b5c18330d64ae6f5d8183dac5654e108361b551e552b0f32f0a30d64b0be76ba96eaa5818c0cf67a96dad25)).1
private def s265 : State := .power 1948617 3188640 13 2 4
private def z265 : Certificate := (decode 4096 (inflate 126 0x2a63c30edd717e3c0c18c7a9900c7867807824e580600cf4c57bcdea4803d9e95aeb3d4c87af533af0c63d2c97d7768678f5c283f6f38df1d2b03d76063dc601977ac158c0cf2aa60cebc87c68194a03578ace77730e0f166db566c5647aec62ef0f76a292185ab11edd4dc5a12c3952b9be76300625173558c1ed772b6810c3c3047a29ef5595dbbfa7a958cf32)).1
private def s266 : State := .scan 629403291 1147910400 23 3
private def z266 : Certificate := (decode 4096 (inflate 115 0x5c7399372dbaf79b98f39316183e3a6c3f3b6dc1e0f06187f870f6d1926837b8c150a9878f75f5dbbaa9372feba512155378f125418f4ac67b623c7b6e0f01bdc5cd38c5186095dcd56376ea65de1e3dde616f5d4b0cf2ea66bbe02561e1876ed1f096d8c3067954f14f6f1e95bfe1e958186f2b23d76336f3d4d1db56b8dab52)).1
private def s267 : State := .scan 10699855947 19578249600 23 3
private def z267 : Certificate := (decode 4096 (inflate 122 0x6c7430626bc3d2cd8ace7dd0c315151ec74d9503c18e22c1ac95d5ebb1e062ecaf4f9da0f372b33d760f2dd7cb0f140c422b20be9eaa0f170da9e2860037a44ab71f860f8a635e8f150ea5a2a70338540311e8a4a973eb41f38b7aee2aa95c9f3b03232563c3ce8a9e939587ae141f4d4edd47c86a2de0c5d9757eecd05657e90b35d4ad7798dab52)).1
private def s268 : State := .scan 563150313 978912480 19 4
private def z268 : Certificate := (decode 4096 (inflate 63 0x1eea379a8ab07a63634c744061ecb8b85f5d9e315159077d13a173a1a12c3952c6fcc09bdb370309b97f5c79752acf2eba0acdd63c3db79bcb75531d7aed759edb6db6b3d4b6d5)).1
private def s269 : State := .power 1948617 3188640 17 1 4
private def z269 : Certificate := (decode 4096 (inflate 96 0xfa33e026177961eb522c079ebfa7a965d8067baa962e384e2587ca5703dbb52479edb7454f3d9ea597d878f4ac78b8e29301bc0980fd6db54b0f15e5c8c9db56bbe6e560c3c507069d718b3a70f1ea652406464ba3e76bac6e9e5bcc87cb363af5d67b6db59ea58799e958ab)).1
private def s270 : State := .scan 1948617 3188640 13 5
private def z270 : Certificate := (decode 4096 (inflate 57 0xf78378f07ba0accf0c143a1a4e89d0a79e2ed7e954ac077732df4b34fb0df27e5531dc0f67aa799e5b6b3c5d4de5bc0166e36533cf62b1ebb158f759b58ac55)).1
private def s271 : State := .scan 4737087927 8905871520 23 3
private def z271 : Certificate := (decode 4096 (inflate 100 0x30af229307837830cf973addccc0db3cf0608b032956d6e4b4611acf30edab067cd8e14fcab027534f6182f1d6984c73d5c18a05d522c22ac10ff3b59c01374cd3ec0f52ee9c6e8f030f4ac6f033dafa561e536e6dcc32f1e00c9372dbbcc91c9a54b30c56a4a6785ab219c7b0b35cf6c)).1
private def s272 : State := .scan 80530494759 151894586480 31 3
private def z272 : Certificate := (decode 4096 (inflate 98 0x316f397a323f719e4e204b8db43f1335beac74280c56b1580603638ad7b55a1dba8f1e49372deb83efc218d148c6f2c7d4b41949e846a557059d2ecd0797db0ac077760cc3593f4a4c0c1a96de04cf3c6c21a31ba192a01883b1b96c095c94ad2730458072155ca9806176bbe0359)).1
private def s273 : State := .scan 6409001313 11874495360 29 3
private def z273 : Certificate := (decode 4096 (inflate 108 0x3dcd787a58e978bebb0f062f037812e2d2789cc9a54b3bf4cea2ac952b6dd53065821237962eed23ca9878f75f5dfde7326952bcbe7637cd282b30f49cacf031c1d8dcb66bde6e8f0c60eb05637aec3cf1b51eebe5ae0c19835945bb98e8f3dd15e6ee8c48554d9e600cf4ac3d2de00b1703796e9e563da6f52)).1
private def s274 : State := .scan 278652231 494770640 23 4
private def z274 : Certificate := (decode 4096 (inflate 90 0xeab0f3c3a16537cd8acd77731d1860c4b0f94b4b49e30661ac95cdebb0c0624dcb62ea6be6f0f0324dcb6ee6d1818945cd5697c642ab06294c66b063679e0ceaa59b6dab5847aac3dc5dbacdaa597537818f1fd3d4b0f0633d4b2ef3d2b1eeaa56bacf255)).1
private def s275 : State := .power 21434787 35340760 13 2 4
private def z275 : Certificate := (decode 4096 (inflate 75 0x6d40f0f0619f0130b9d19252c07c2edd463d4ad252c00dbfae0c19d54b14f4c80f9f560f4b7452b063b2f07b49cccf01ea3cb12531ce61f0d8f83e3a7ca83dd0da02cba9570a3181a42aa6cbde6ebd3787b3f32)).1
private def s276 : State := .scan 6194653443 10849613320 19 4
private def z276 : Certificate := (decode 4096 (inflate 74 0xceaa61b64f6b3b2f45872ab82865b26905280d7d31541eff0af195dcc36f2c5070961ca96f7e87d457c7d6db54b6c7463c26e59d73dd7b372c494ac074f2b1ecf52b079eabc378f1ea5747aec7a5b6f5459e55)).1
private def s277 : State := .scan 21434787 35340760 17 5
private def z277 : Certificate := (decode 4096 (inflate 47 0x1d18061ecde6ebe6f03cf4acb3ea147b22b3dd6eaa58bbc7aeb23b757a6fa99e95dfe3d2dd55dc3db65c6de7afe81aef2cfe9ea65)).1
private def s278 : State := .scan 3065174541 5446197120 19 4
private def z278 : Certificate := (decode 4096 (inflate 113 0xf3da8de654159b798dbd418627560eb81b012c5592def81905280d80912b89f900600c31372c1bf4cafff0787a5678da9e0608d0624b742b715180ca4f418c3d9b15d4fba3c4e61f0d1bdc0874b604a3ff32f718d9f012b01d7a6173a36b6c07b3d6b08759860628c8a01a4e66edaa98f32003d9ea59754e5effa7a96dad25)).1
private def s279 : State := .power 235782657 389014080 17 1 4
private def z279 : Certificate := (decode 4096 (inflate 98 0x3cf3679e066de3c49cac5e760f0318074d2d9e554f402a9373a4a4de5976d6ea2acb01e9589f3b07aa2c7cfe7d6e9e3d2b03cf033a36c2c74652a2313b219e08ad17b751f41560f030f69298c3c3086ca95a5f3b1e96e8fd2548b0030db5d1ebb1e965daea5600cf4d1cdaaeeddc)).1
private def s280 : State := .scan 33716919951 59911888400 17 4
private def z280 : Certificate := (decode 4096 (inflate 81 0xfd7b1e21e0802b3fc038633e025bafaf1ee8c7818e70bcbf1e066c63c0c1ecf7812c066de1ea0c1f772b41a42b75533eee6743a050d76604b4c7a0404e46f321bb7502830c5cd637e604deb2803796dab522b00063fae98f4b745)).1
private def s281 : State := .power 177147 265720 11 3 5
private def z281 : Certificate := (decode 4096 (inflate 95 0x1e5da7e59b78f0f741c28c28dadacefd33a8ab2dab0f6ca95a5f3b03036d692980ceaa5bcc800615e9707ced759eb3eb00f3d7f4f532959e6c63c0c21a31adab3fd2533aa960de3c1f13e761ebac8f8c6b4a958cf6aa7c00f67afe9ea601eaf66e875e9bcf67aee1e964ab)).1
private def s282 : State := .scan 665541279 1142064560 19 4
private def z282 : Certificate := (decode 4096 (inflate 57 0x36f3d4ac1e7ad48c2eb0f0dd7aeb63b76a48f3db5a4a9e1eb853cab13b7578f75e9687ced752b0f0dec02bffd672aa8f747b6b23d77533d2bbfd4163d48ce95)).1
private def s283 : State := .power 177147 265720 13 1 5
private def z283 : Certificate := (decode 4096 (inflate 75 0x568aa9e7bac958317581d792547865c15174e6d54ac0c379bcb7552b1eeb256378f4ca58695c6ee61c85c2f79b98daa5b6b0c232667a9bcb6ed703d4ccf5331e060c67a9a29e7973aac0edda9265d4b36aaf5d8ab)).1
private def s284 : State := .scan 177147 265720 7 6
private def z284 : Certificate := (decode 4096 (inflate 144 0x3bbe5c7aab9af3368f1e43ccf0b743f5b67f552e3c23d77b4f641e8c97cf6b078b857b5b583c1bd25300cdb6d530af6c2ab57bd8beea558f5f9cc3c0ddc18673be9568f3b3c8feaa5a1fd581f7dbe5de3c0db7a6479704ade6c143a19e0c63c01d6f045bdf9eebc78182255663c095aefe7c4a8dc635d422803cf4d419728e9584eee99c363e0f8ea0c00c68c95b4cf17b9adf4aa5ba9dea6f07ba95a7e563f57c55)).1
private def s285 : State := .scan 177147 265720 7 6
private def z285 : Certificate := (decode 4096 (inflate 1 0x1f)).1
private def s286 : State := .scan 13640319 25509120 47 5
private def z286 : Certificate := (decode 4096 (inflate 99 0x48c0618783050e86bd4420ef06f49cad0706bbcab742c424606170a7b591803e7e16b08d07954cf81960611b3c18182f6db0606eabe52c234068ddd95837b62187b0830755b36161fbd59136f2b6c2c089cf98dcd54ca4c0f6952c0303da915b405831805d67a5bc01590ad4548b75f)).1
private def s287 : State := .scan 13640319 25509120 37 5
private def z287 : Certificate := (decode 4096 (inflate 127 0xd9f95630f0606170af5d5705bb75783060af0f0630f41cfcafc83de90ab0be301e0f7aca634c33c560cd50879e9877b8e0f4b25f5dc24615a9914e9630784e160603d33cf5708d878183c7bc2d806170d64c75f880f506036b49d00cf2a9827102563dd0d060183c1ae1ac95c4eee95c18f177434a9571b918f06e861bc0a301eaf160c73401b5a4e9e91318fa55)).1
private def s288 : State := .scan 13640319 25509120 23 5
private def z288 : Certificate := (decode 4096 (inflate 91 0x1d1ae741819e0f60c301bcc4c33aa04afff0f6dc79703050e8618b86b3f20c3c1828785aae130f3d4e160c7962b6dc183c4dcaea7dd1e18c3c18185cf0b5590e96c063a1862e14183f94ac300c51e3c0c079ea636db5610560c30079765dda74887cfd218f45)).1
private def s289 : State := .scan 596453949 1130904320 43 4
private def z289 : Certificate := (decode 4096 (inflate 112 0xa7a0c630f41de0de0db0c02e14f4b15643a58c51f063c1bc1ae140031ea59754b1611a03001bcae03bdf2486a0b3a5a6003494c750180f63a5830302480cf7ac18287552b24a58303050eaacfac19e6f82960c1fd90721837434d421e189ac8616b08f0c255180f2a96f225644ffb2155835df0830d67e5467a96e8b6c)).1
private def s290 : State := .scan 16120377 29760640 31 5
private def z290 : Certificate := (decode 4096 (inflate 124 0x606d8e830c3c23403a2ad6533d37835c28785c61e6d52c18dacf59716f5cf14f0f030c170af06e8603c2d56737bc36463c1ba19e0c3ec160c0c01ba19e0c1b0ab0606f067bd60c7cfcb1563c0c44e34068dc7c1f08b7986b6ac18185d4abb6ab21e181baac1aef2a95832ed7540bebd3bdaac0c7b7533e870a83cc758ab0649e207a9c2c030cf2addcc359)).1
private def s291 : State := .scan 21080493 38263680 19 5
private def z291 : Certificate := (decode 4096 (inflate 170 0x7ae3630c5c28307835c2bcffc89e12d79b1b2a6f88b00de0d70a01ef0b5582def120037836c307c210c0d70a1e00b063e7e58ab1e41c611a0307832f20fe4018f53fd40603d8e960c0c092033deb08b5153d32d8c953caa618f57b3641c261e1818fe83751560c0de7a56d85583037c14b47b5831d783da9158c0f67aa63c03095bc18287430f5c94787b0e82b30fe4001248d8606f70830186f32d2d8608bff5b823d1400a79577b67865c11e8a0f607522c0cd8c7887c34f7452b49ff527)).1
private def s292 : State := .scan 16798672863 32651673600 79 3
private def z292 : Certificate := (decode 4096 (inflate 111 0x3c0c1e1f04e52f55c51e487a5887f200092006b3f20c494c0de7acb8c0300f2dc3f90035d9f1620c44dbd3220cb4c003030c6b6ac181be5570030038601b61596eeee846adaab4dbde2400b7de90c00b9185d7ca99f0c3d026d4b4c1d0d62b060014f2ac7b082c43c1830bb9583000679553d0b584f4f72a6180dab1d)).1
private def s293 : State := .scan 23301384939 44896051200 61 3
private def z293 : Certificate := (decode 4096 (inflate 97 0x11806560aee394b180112f8caa04d69686345231bcb16db60600e7560848de90ab88d12df7d41c33861e91462e23d842181f2ef90603135e1ee5bd045c6da2335e18076f4856b3f18008ad138c830644abe838649fe1a437c74b063000c262c303c8bfb215587a70ab9a36e8b77)).1
private def s294 : State := .scan 541892673 1020364800 43 4
private def z294 : Certificate := (decode 4096 (inflate 160 0xf6558c3c878cdac9394b02507a993465a600c45b96ab50cb4c0039e3051f032c1818176566820a6e94985c0315e97c9eee95c32cbab912df6d070652a23139cc665c560c47ee30a8cc762400b7de90c07822de8a588368a47728e99ea03140c422ba2030f60af994ff41912af960c1153d4c818f6befc8319e9a832e51d2e27d77068554560debd4340c7acfc2d58180062a2a03bdabd1edd8841c613855e80b1091baae82b7552c2123755e90ac1867c051f08)).1
private def s295 : State := .scan 541892673 1020364800 31 4
private def z295 : Certificate := (decode 4096 (inflate 144 0xf54c781b60560e1a30f0050e8678378300f0606e717049ea4061e3c0c2b41b61805ce831ea05db5b823c25a6307f60ac0f5d878f0cf831e0de0d70a01e0c14fa265a0c33aaabaa3cda0c0c1e0c302cbab813c2c5079d583afce971a6a12406583ae1e962c27a308f01af4560c0019e555ec17d51189d90df362b0dddd188dc7ee30a8ccdbe1c860dd22400ac165d52295c1a1515952b0606f2b06f58ab065ed5b25)).1
private def s296 : State := .scan 21180935349 40814592000 59 3
private def z296 : Certificate := (decode 4096 (inflate 98 0x1811a0c560b0cf774ae9923b940cbedf5dc1a1515d101a432c55c1a8912a31be6d12005bef48603c116280634468912f8bd65c564bbbb0715d10187b057cca4c0189a832e50341832843785ab030c303c01583030ba9577b95f4a21151ec0cac0c018626e587b3de16b00c73ab16c)).1
private def s297 : State := .scan 683255979 1275456000 41 4
private def z297 : Certificate := (decode 4096 (inflate 143 0x3c57878186683d0b6358801b3a74e2e0619698e4160eb81b012c754b4c0c0a4f41bd22de3039a5830306b6de962accfc983418c1668a72979690c300de5693a018c1ea8ab6c2abd7cf4614ee20c6a5052e37d771b8fdc6791690c11852d31cd2414a035f4ad0790b3e6c56064c262c303c895a8f6ea05195c95f18ac87774ae43385600e0fb5bd441ed2a580618f522dd7cb106854dcac1867c053d008b36dad27)).1
private def s298 : State := .power 23560551 42515200 29 1 4
private def z298 : Certificate := (decode 4096 (inflate 113 0xf36a961e75156db8783030b8578374300e307f13d2c6281754e208e87eb6d8c3173a0c1e3d70af0600303464ae639498251252b28e53099449cbe0f77472463785ad83fcf3031e6419add74879b47f76300f4a51e1ec3d2158c7298e48c675f2b30e52c0abc980df82c1818126f7aac028db0c115adf3b0f07f082c3cdd4ab)).1
private def s299 : State := .scan 730377081 1360486400 41 4
private def z299 : Certificate := (decode 4096 (inflate 132 0xbbed1f1a6030df2e2b10f4281435c6797518d4a0ad594c6a414a888de90ad27f3ecd3ab04aa05fd064dcac0cbb71cb6d5972787818604eb911e9540967690c4cecd14b6ab2e5033030239301bc0a567b952c500c67a96ebe56dea062115d101a432c55bcf5203cf4d64322624b4c73490186d8580648554b7b801a81079c30c335b56180f67a5bc2d6018a318daa567a95a4b37)).1
private def s300 : State := .scan 23560551 42515200 23 5
private def z300 : Certificate := (decode 4096 (inflate 174 0x1e1e7f6b9e6d707aef4aea58bbcb738560f53dbd41819e0de0c03c181b63c89560ba58c1e0de0db0c02e141caa04d49698e680f06b8578300f0606f2c5643c36c3d295987296001a42ab06729590f3187954b80fe40017233c2d590f018f4ad2a583024f05343ed76f52c1f83cacd7861e06301df3357b559465a630180225f18337a08af57e4018039d583bad58ec4a180c18718b06060638ada65599f934c07cdcad5e2cbd4ac3c78a781941cfacdbc03cf31e00b07b49cc0c78033cf4ac1eaf4b75f)).1
private def s301 : State := .scan 827099343 1530547200 31 4
private def z301 : Certificate := (decode 4096 (inflate 128 0x3035c6c61e0c5028c83e461b2a812b88ef7896d219658901aed046d4b4c115d148ee52e2b41e23139cc666d4206464ac1893c1597b20cb8e3da2be66bdf04674b4c720a54462739d32ade6f7890022ac303c2d611e18494ac1976baa58ab1e06226c61ed6fbcac0cb8ed13e98d12252a812e6d3da9d1850f225723dbb1083dcd597a2cb822cdb6addcce8c784dcb745)).1
private def s302 : State := .scan 28520667 51018240 31 5
private def z302 : Certificate := (decode 4096 (inflate 93 0x1755e46191c080dab362e13f641e8498f30c6fc286531a3d2de44de0c51225f18354608ea96bc3610d18dd0c9503049a0dee868f6e85831d3a6e560c6b160603796ebe67463c5c11a0c0de643d841bcb6cf91d617a5ba2a3c786741819ef0056bac06d55e96dab37)).1
private def s303 : State := .scan 1240029 2125760 23 6
private def z303 : Certificate := (decode 4096 (inflate 91 0x56a4a603d9e5d4ac3d8796f00601ecf2ea560f53cac3d54558075bab5de55a97c99e55303d53cf78033db6ea5801d7a5977954b07b152c5d61e3c30e0fb5af15c0fb2035055ae1884379a7a9499e643d752ac786f3796daa561ebb5d4adb71edb6d67a994b255)).1
private def s304 : State := .scan 1240029 2125760 17 6
private def z304 : Certificate := (decode 4096 (inflate 82 0x1efb8ad49dcebb1e1ed86de78ea5b6cf8420d9e7a5c5f87ae7552c5de5976494ac075e3d4ac3d758f53d3201b7966db6a985daeb0f3d4cb086fadd3c3c0db591ebb03065db6160060df41581857b5b580c1ecf54f54559252c3f4ced5)).1
private def s305 : State := .power 177147 265720 7 2 6
private def z305 : Certificate := (decode 4096 (inflate 63 0x1d7a9ead1e962ef2b0f6b29e3c3dd0eb7802e3c23d70a3c00de0c5cd6116a0d455923e9e92a456000c38e5667aef48861ecdfe40690aacf59f5600c00cf2a982a2b75577254ab)).1
private def s306 : State := .scan 11070093177 21427660800 61 3
private def z306 : Certificate := (decode 4096 (inflate 107 0x7830c7f876b2cc01bd215ec77bc4a0fd19587a58ab08cb4c60c00182cbd16f41161fd91dca11ea30d48c7deaec6e14c6e93aa16ae73bde2534f8d321341f381def4261cf2eb96a8d75b6f7a54d3e37a2b41c19372b3d70a1899c7019c8a765cf504714b4c115d15ed560ca11eef6ab8348e25452b3d4b7d8)).1
private def s307 : State := .scan 14920560369 28570214400 41 3
private def z307 : Certificate := (decode 4096 (inflate 104 0x1e64c018f00a7a04af2bbde1b0ae25272912b6c11621fc803223a2be319ebf92bbbb79d0b2eae08b08a801835233c0208c5f0da1ee8141fc699e8037ba0a5807bba56189af0f72de822e36d07065280d5e2c1822ba037cb8c6c0aa4c689aba43925a639a480c36c2c19e16acf5379587b3d4cbbbd8)).1
private def s308 : State := .scan 481308399 892819200 23 4
private def z308 : Certificate := (decode 4096 (inflate 90 0xf033631e24ef75d9e2b478e2baa16db6ea1d063c31bcbb700565283c181ba018d683071eb704794b6b595304c68912ab31e08bfb486267669d6966df0019e967d8f562b58ac19d14ac1861b6dab1d2b1ec3c7d2aa3c0c7a5ba7878181efea4e6f1e0624b6c)).1
private def s309 : State := .power 25332021 44640960 23 1 4
private def z309 : Certificate := (decode 4096 (inflate 77 0x171b780d215b5f8c60ce696018f36a99253ab5546b4883952b24019adac500cf2a98271e0cfcc81e0147955a6ee61e38cc3033af1e2e36f5562ba2d33b25a639a482957b8c03cdf2e2b0f536cf80a0f9c9b67d05bd32)).1
private def s310 : State := .scan 25332021 44640960 17 5
private def z310 : Certificate := (decode 4096 (inflate 78 0x1bc786187954c9d4eaa3e0caf21d3c33f042d82e30f95f187a99444635b5619ed85637da3c75ea9161fa676007867e0802c5daea558019e56b916daa58f06f51e1890eb157ce4db54ac0c799e96eaa5ba3f9cbd5e96dab58)).1
private def s311 : State := .scan 629403291 1147910400 23 4
private def z311 : Certificate := (decode 4096 (inflate 116 0x1b1d7aec83b06a45861b5a430b58b8c7ae395c298dbe9a01a4b0533e8e0d4cbe6680154ef4118162a349373918683e11053dd423e00926e5bd228c0051b5b9c4117b7e781bcb2bc78b819e6f8ea05c63c0cd6d5bfe831819f014601ba72a6359c3c3d71cae0d1490c2d863d8e9591ebb0f031ea669299d61194c5c97aeba9c04c745)).1
private def s312 : State := .scan 10699855947 19578249600 29 4
private def z312 : Certificate := (decode 4096 (inflate 85 0x36f3cd828f0c0cd8d5e2ceb8303397a30f4ad07e3030f52b81ddde085ab20e6030a36b738580620f5156032ecadadac0c6d584200c706930f6068f0f79419584660216c0379774e06918c6a456b9ab00d231bcca82b7802c5c0f54f2b5df01)).1
private def s313 : State := .scan 563150313 978912480 19 5
private def z313 : Certificate := (decode 4096 (inflate 113 0x1bd5e3c53cab41d2d86c1dc49ce92930305792a5601be8c3e6958181e6f2cdb7d831ba958f170b9d18f0304371c81d0a0c186f8e960067a744b5810dc716f82183d9eebe581831d54ac33d64c00c93505616983b1a43325bf3e723147c2156eef04016060184dcacf52db54ac014f67dbd3200032e45976ba96eaa6f2dd2a55)).1
private def s314 : State := .power 37023723 63772800 23 1 4
private def z314 : Certificate := (decode 4096 (inflate 94 0x20c630f2a9616983b1b40db7747223385adf8675f2c0c0ceaba0ac1e0f67ad4a6e600601a325be0c9ba637c6738b9c10cd8558181bab6b7660cd6d62e746db83173558df92cc3e17cec78ea1ea64176ea3e02561e06dacf36ad48b75467954c67a5631d7a6f1be7d57d3)).1
private def s315 : State := .scan 1948617 3188640 17 6
private def z315 : Certificate := (decode 4096 (inflate 88 0x1eb7d6e9e1e3da4a637aa00791f9547019809974c0197c736ddcc6abce18ba9a2cdd3caa5807831515642bc1005baa9661818bb1bdd33d67d58001be7fb87a9c86dac6f2b3d4b6d6929bc795563c01567a67cdcde563e0f5787a5bab154b07aa3cac55)).1
private def s316 : State := .scan 278652231 494770640 23 5
private def z316 : Certificate := (decode 4096 (inflate 163 0xf0f6c147830cf323bb762116078326e560796fb06f01b1878314f4015a5f3b00c0c3170a32bcf3774680c3170a36c2ab030181e74a80c6a456b9420b1303787830c7ba158601819bf2a00c3d2f2d218d62c0c00cbb2b07b5241b6dab773046018f69398f4a569395800f14f030f0c7430c5df1d2c0c22d56a8ab0629e812c5011e035d99f084187a16b0d83025725f91e96f0b56180606fa0e7d57d3001821b8e3f4a4c197a0ade00ac0c0ce8a80679566e58b9548c745)).1
private def s317 : State := .scan 21434787 35340760 17 6
private def z317 : Certificate := (decode 4096 (inflate 81 0x1e3d2dd3c3c3783225ed1eaf63a7094862313b9372d6067812dd54b0b03d4ae67776cd81ac784b67d0d954e157ce46d6d81725e96e8a600047831582b0bd761890add559f5bab07a592a95b7a8031e93f4f52b0f5d4ab01b64ac55)).1
private def s318 : State := .scan 12645284301 22841291200 23 4
private def z318 : Certificate := (decode 4096 (inflate 95 0x1d1e0d70a0c0cf0868f57b1d51eeab47818b8e22c36df60ae0f5d8180cf613bba313b18d48b75f40c426e5603bbbcb2155303b92a6019d54b785ac5de0606bb09f8c90aead20c9348554ac07e300606c75b0b03006464aecf5d9e982eb3d2de00c099d4566d54796e8b52)).1
private def s319 : State := .scan 2302911 3720080 17 6
private def z319 : Certificate := (decode 4096 (inflate 86 0xebc7d33c010995c9cb5c11871caccf5dd05601bee74c06d67a96daa59752b5c28f0306e312741bba51061bd66b056300306061dbabdbe76929bcb28c3c1ecf4cd77954ad25300c1eb3733690de00c02b5d67a560053caa6f2c51e567afe9ea65)).1
private def s320 : State := .scan 177147 265720 11 7
private def z320 : Certificate := (decode 4096 (inflate 79 0x59c3cb3a8ac0f4cf3d2b07abd2c1e994aa6f1e3b83d73a3c30f08a8cebe58064480cf785ac18d5e5e8fd54b07f2b5cebd752cd8c7878a0c19121ec22a4597033eb05a7e98deb976db552a6176bac6eab1f2cd8eac5baf52c55)).1
private def s321 : State := .scan 177147 265720 7 7
private def z321 : Certificate := (decode 4096 (inflate 74 0x13ecf3f9dcde79b71a29ecf2e6b83cf36a961ecf785abcee675e1e0c61e92959debb07ba96add5e33cf36a781822c0fd01f2a00c3c65d9f082f69e123755c1b512e304a5bcf72f3b186c755339fb0147b54b2f5)).1
private def s322 : State := .scan 177147 265720 11 8
private def z322 : Certificate := (decode 4096 (inflate 67 0xf6d5c55bcc8029ea8b1eb29ead30db2edadb05d4c7a91600067a91bcb0f5a921d6eaa5600dacf5fd494de3c33a3caa6f2c003575156bac3cb7552c1ed2543ab154b001b6dacf52db552c55)).1
private def s323 : State := .scan 177147 265720 7 8
private def z323 : Certificate := (decode 4096 (inflate 21 0x173a79ae7619b7ba63c3799d561e1eba95607fd680b2f5)).1
private def s324 : State := .scan 177147 265720 7 9
private def z324 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s325 : State := .scan 177147 265720 7 10
private def z325 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s326 : State := .scan 177147 265720 7 11
private def z326 : Certificate := (decode 4096 (inflate 0 0x0)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s20.Closed ∧ s124.Closed ∧ s285.Closed ∧ s321.Closed ∧ s323.Closed ∧ s324.Closed ∧ s325.Closed ∧ s326.Closed := by
  have h0 : s0.Closed :=
    checkCertificate_sound z0 s0 [] True.intro (by decide +kernel)
  have h1 : s1.Closed :=
    checkCertificate_sound z1 s1 [] True.intro (by decide +kernel)
  have h2 : s2.Closed :=
    checkCertificate_sound z2 s2 [] True.intro (by decide +kernel)
  have h3 : s3.Closed :=
    checkCertificate_sound z3 s3 [] True.intro (by decide +kernel)
  have h4 : s4.Closed :=
    checkCertificate_sound z4 s4 [s1,s2,s3] ⟨h1,⟨h2,⟨h3,True.intro⟩⟩⟩ (by decide +kernel)
  have h5 : s5.Closed :=
    checkCertificate_sound z5 s5 [] True.intro (by decide +kernel)
  have h6 : s6.Closed :=
    checkCertificate_sound z6 s6 [] True.intro (by decide +kernel)
  have h7 : s7.Closed :=
    checkCertificate_sound z7 s7 [] True.intro (by decide +kernel)
  have h8 : s8.Closed :=
    checkCertificate_sound z8 s8 [s7] ⟨h7,True.intro⟩ (by decide +kernel)
  have h9 : s9.Closed :=
    checkCertificate_sound z9 s9 [] True.intro (by decide +kernel)
  have h10 : s10.Closed :=
    checkCertificate_sound z10 s10 [] True.intro (by decide +kernel)
  have h11 : s11.Closed :=
    checkCertificate_sound z11 s11 [] True.intro (by decide +kernel)
  have h12 : s12.Closed :=
    checkCertificate_sound z12 s12 [s11,s9,s10] ⟨h11,⟨h9,⟨h10,True.intro⟩⟩⟩ (by decide +kernel)
  have h13 : s13.Closed :=
    checkCertificate_sound z13 s13 [] True.intro (by decide +kernel)
  have h14 : s14.Closed :=
    checkCertificate_sound z14 s14 [] True.intro (by decide +kernel)
  have h15 : s15.Closed :=
    checkCertificate_sound z15 s15 [s14,s13] ⟨h14,⟨h13,True.intro⟩⟩ (by decide +kernel)
  have h16 : s16.Closed :=
    checkCertificate_sound z16 s16 [] True.intro (by decide +kernel)
  have h17 : s17.Closed :=
    checkCertificate_sound z17 s17 [] True.intro (by decide +kernel)
  have h18 : s18.Closed :=
    checkCertificate_sound z18 s18 [s6,s5,s0,s4,s8,s12,s15,s16,s17] ⟨h6,⟨h5,⟨h0,⟨h4,⟨h8,⟨h12,⟨h15,⟨h16,⟨h17,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h19 : s19.Closed :=
    checkCertificate_sound z19 s19 [] True.intro (by decide +kernel)
  have h20 : s20.Closed :=
    checkCertificate_sound z20 s20 [s19,s18] ⟨h19,⟨h18,True.intro⟩⟩ (by decide +kernel)
  have h21 : s21.Closed :=
    checkCertificate_sound z21 s21 [] True.intro (by decide +kernel)
  have h22 : s22.Closed :=
    checkCertificate_sound z22 s22 [s21] ⟨h21,True.intro⟩ (by decide +kernel)
  have h23 : s23.Closed :=
    checkCertificate_sound z23 s23 [s22] ⟨h22,True.intro⟩ (by decide +kernel)
  have h24 : s24.Closed :=
    checkCertificate_sound z24 s24 [s23] ⟨h23,True.intro⟩ (by decide +kernel)
  have h25 : s25.Closed :=
    checkCertificate_sound z25 s25 [s24] ⟨h24,True.intro⟩ (by decide +kernel)
  have h26 : s26.Closed :=
    checkCertificate_sound z26 s26 [] True.intro (by decide +kernel)
  have h27 : s27.Closed :=
    checkCertificate_sound z27 s27 [s26] ⟨h26,True.intro⟩ (by decide +kernel)
  have h28 : s28.Closed :=
    checkCertificate_sound z28 s28 [s27] ⟨h27,True.intro⟩ (by decide +kernel)
  have h29 : s29.Closed :=
    checkCertificate_sound z29 s29 [] True.intro (by decide +kernel)
  have h30 : s30.Closed :=
    checkCertificate_sound z30 s30 [] True.intro (by decide +kernel)
  have h31 : s31.Closed :=
    checkCertificate_sound z31 s31 [s28,s29,s30] ⟨h28,⟨h29,⟨h30,True.intro⟩⟩⟩ (by decide +kernel)
  have h32 : s32.Closed :=
    checkCertificate_sound z32 s32 [] True.intro (by decide +kernel)
  have h33 : s33.Closed :=
    checkCertificate_sound z33 s33 [] True.intro (by decide +kernel)
  have h34 : s34.Closed :=
    checkCertificate_sound z34 s34 [s33] ⟨h33,True.intro⟩ (by decide +kernel)
  have h35 : s35.Closed :=
    checkCertificate_sound z35 s35 [] True.intro (by decide +kernel)
  have h36 : s36.Closed :=
    checkCertificate_sound z36 s36 [] True.intro (by decide +kernel)
  have h37 : s37.Closed :=
    checkCertificate_sound z37 s37 [] True.intro (by decide +kernel)
  have h38 : s38.Closed :=
    checkCertificate_sound z38 s38 [] True.intro (by decide +kernel)
  have h39 : s39.Closed :=
    checkCertificate_sound z39 s39 [s38,s37] ⟨h38,⟨h37,True.intro⟩⟩ (by decide +kernel)
  have h40 : s40.Closed :=
    checkCertificate_sound z40 s40 [s39,s35,s36,s32,s34,s31,s25] ⟨h39,⟨h35,⟨h36,⟨h32,⟨h34,⟨h31,⟨h25,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h41 : s41.Closed :=
    checkCertificate_sound z41 s41 [] True.intro (by decide +kernel)
  have h42 : s42.Closed :=
    checkCertificate_sound z42 s42 [s41] ⟨h41,True.intro⟩ (by decide +kernel)
  have h43 : s43.Closed :=
    checkCertificate_sound z43 s43 [s42] ⟨h42,True.intro⟩ (by decide +kernel)
  have h44 : s44.Closed :=
    checkCertificate_sound z44 s44 [] True.intro (by decide +kernel)
  have h45 : s45.Closed :=
    checkCertificate_sound z45 s45 [s44] ⟨h44,True.intro⟩ (by decide +kernel)
  have h46 : s46.Closed :=
    checkCertificate_sound z46 s46 [] True.intro (by decide +kernel)
  have h47 : s47.Closed :=
    checkCertificate_sound z47 s47 [s45,s46] ⟨h45,⟨h46,True.intro⟩⟩ (by decide +kernel)
  have h48 : s48.Closed :=
    checkCertificate_sound z48 s48 [] True.intro (by decide +kernel)
  have h49 : s49.Closed :=
    checkCertificate_sound z49 s49 [] True.intro (by decide +kernel)
  have h50 : s50.Closed :=
    checkCertificate_sound z50 s50 [] True.intro (by decide +kernel)
  have h51 : s51.Closed :=
    checkCertificate_sound z51 s51 [s50] ⟨h50,True.intro⟩ (by decide +kernel)
  have h52 : s52.Closed :=
    checkCertificate_sound z52 s52 [] True.intro (by decide +kernel)
  have h53 : s53.Closed :=
    checkCertificate_sound z53 s53 [] True.intro (by decide +kernel)
  have h54 : s54.Closed :=
    checkCertificate_sound z54 s54 [] True.intro (by decide +kernel)
  have h55 : s55.Closed :=
    checkCertificate_sound z55 s55 [] True.intro (by decide +kernel)
  have h56 : s56.Closed :=
    checkCertificate_sound z56 s56 [s55,s54,s53,s51,s52,s48,s49] ⟨h55,⟨h54,⟨h53,⟨h51,⟨h52,⟨h48,⟨h49,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h57 : s57.Closed :=
    checkCertificate_sound z57 s57 [] True.intro (by decide +kernel)
  have h58 : s58.Closed :=
    checkCertificate_sound z58 s58 [s57] ⟨h57,True.intro⟩ (by decide +kernel)
  have h59 : s59.Closed :=
    checkCertificate_sound z59 s59 [] True.intro (by decide +kernel)
  have h60 : s60.Closed :=
    checkCertificate_sound z60 s60 [] True.intro (by decide +kernel)
  have h61 : s61.Closed :=
    checkCertificate_sound z61 s61 [] True.intro (by decide +kernel)
  have h62 : s62.Closed :=
    checkCertificate_sound z62 s62 [s61,s60] ⟨h61,⟨h60,True.intro⟩⟩ (by decide +kernel)
  have h63 : s63.Closed :=
    checkCertificate_sound z63 s63 [] True.intro (by decide +kernel)
  have h64 : s64.Closed :=
    checkCertificate_sound z64 s64 [s63] ⟨h63,True.intro⟩ (by decide +kernel)
  have h65 : s65.Closed :=
    checkCertificate_sound z65 s65 [s64] ⟨h64,True.intro⟩ (by decide +kernel)
  have h66 : s66.Closed :=
    checkCertificate_sound z66 s66 [] True.intro (by decide +kernel)
  have h67 : s67.Closed :=
    checkCertificate_sound z67 s67 [] True.intro (by decide +kernel)
  have h68 : s68.Closed :=
    checkCertificate_sound z68 s68 [s67] ⟨h67,True.intro⟩ (by decide +kernel)
  have h69 : s69.Closed :=
    checkCertificate_sound z69 s69 [] True.intro (by decide +kernel)
  have h70 : s70.Closed :=
    checkCertificate_sound z70 s70 [s69,s68,s66] ⟨h69,⟨h68,⟨h66,True.intro⟩⟩⟩ (by decide +kernel)
  have h71 : s71.Closed :=
    checkCertificate_sound z71 s71 [] True.intro (by decide +kernel)
  have h72 : s72.Closed :=
    checkCertificate_sound z72 s72 [] True.intro (by decide +kernel)
  have h73 : s73.Closed :=
    checkCertificate_sound z73 s73 [s72] ⟨h72,True.intro⟩ (by decide +kernel)
  have h74 : s74.Closed :=
    checkCertificate_sound z74 s74 [] True.intro (by decide +kernel)
  have h75 : s75.Closed :=
    checkCertificate_sound z75 s75 [] True.intro (by decide +kernel)
  have h76 : s76.Closed :=
    checkCertificate_sound z76 s76 [] True.intro (by decide +kernel)
  have h77 : s77.Closed :=
    checkCertificate_sound z77 s77 [] True.intro (by decide +kernel)
  have h78 : s78.Closed :=
    checkCertificate_sound z78 s78 [s76,s74,s75,s77] ⟨h76,⟨h74,⟨h75,⟨h77,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h79 : s79.Closed :=
    checkCertificate_sound z79 s79 [] True.intro (by decide +kernel)
  have h80 : s80.Closed :=
    checkCertificate_sound z80 s80 [] True.intro (by decide +kernel)
  have h81 : s81.Closed :=
    checkCertificate_sound z81 s81 [s79,s80] ⟨h79,⟨h80,True.intro⟩⟩ (by decide +kernel)
  have h82 : s82.Closed :=
    checkCertificate_sound z82 s82 [s81,s73,s78,s70,s71] ⟨h81,⟨h73,⟨h78,⟨h70,⟨h71,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h83 : s83.Closed :=
    checkCertificate_sound z83 s83 [] True.intro (by decide +kernel)
  have h84 : s84.Closed :=
    checkCertificate_sound z84 s84 [] True.intro (by decide +kernel)
  have h85 : s85.Closed :=
    checkCertificate_sound z85 s85 [] True.intro (by decide +kernel)
  have h86 : s86.Closed :=
    checkCertificate_sound z86 s86 [] True.intro (by decide +kernel)
  have h87 : s87.Closed :=
    checkCertificate_sound z87 s87 [s86] ⟨h86,True.intro⟩ (by decide +kernel)
  have h88 : s88.Closed :=
    checkCertificate_sound z88 s88 [s87,s84,s83,s85] ⟨h87,⟨h84,⟨h83,⟨h85,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h89 : s89.Closed :=
    checkCertificate_sound z89 s89 [] True.intro (by decide +kernel)
  have h90 : s90.Closed :=
    checkCertificate_sound z90 s90 [] True.intro (by decide +kernel)
  have h91 : s91.Closed :=
    checkCertificate_sound z91 s91 [] True.intro (by decide +kernel)
  have h92 : s92.Closed :=
    checkCertificate_sound z92 s92 [] True.intro (by decide +kernel)
  have h93 : s93.Closed :=
    checkCertificate_sound z93 s93 [s92,s91,s90] ⟨h92,⟨h91,⟨h90,True.intro⟩⟩⟩ (by decide +kernel)
  have h94 : s94.Closed :=
    checkCertificate_sound z94 s94 [] True.intro (by decide +kernel)
  have h95 : s95.Closed :=
    checkCertificate_sound z95 s95 [] True.intro (by decide +kernel)
  have h96 : s96.Closed :=
    checkCertificate_sound z96 s96 [] True.intro (by decide +kernel)
  have h97 : s97.Closed :=
    checkCertificate_sound z97 s97 [s96] ⟨h96,True.intro⟩ (by decide +kernel)
  have h98 : s98.Closed :=
    checkCertificate_sound z98 s98 [] True.intro (by decide +kernel)
  have h99 : s99.Closed :=
    checkCertificate_sound z99 s99 [] True.intro (by decide +kernel)
  have h100 : s100.Closed :=
    checkCertificate_sound z100 s100 [] True.intro (by decide +kernel)
  have h101 : s101.Closed :=
    checkCertificate_sound z101 s101 [] True.intro (by decide +kernel)
  have h102 : s102.Closed :=
    checkCertificate_sound z102 s102 [s101,s99,s98,s100,s95,s97,s93,s89,s94] ⟨h101,⟨h99,⟨h98,⟨h100,⟨h95,⟨h97,⟨h93,⟨h89,⟨h94,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h103 : s103.Closed :=
    checkCertificate_sound z103 s103 [] True.intro (by decide +kernel)
  have h104 : s104.Closed :=
    checkCertificate_sound z104 s104 [] True.intro (by decide +kernel)
  have h105 : s105.Closed :=
    checkCertificate_sound z105 s105 [s104,s103] ⟨h104,⟨h103,True.intro⟩⟩ (by decide +kernel)
  have h106 : s106.Closed :=
    checkCertificate_sound z106 s106 [] True.intro (by decide +kernel)
  have h107 : s107.Closed :=
    checkCertificate_sound z107 s107 [] True.intro (by decide +kernel)
  have h108 : s108.Closed :=
    checkCertificate_sound z108 s108 [s107] ⟨h107,True.intro⟩ (by decide +kernel)
  have h109 : s109.Closed :=
    checkCertificate_sound z109 s109 [s108,s106] ⟨h108,⟨h106,True.intro⟩⟩ (by decide +kernel)
  have h110 : s110.Closed :=
    checkCertificate_sound z110 s110 [] True.intro (by decide +kernel)
  have h111 : s111.Closed :=
    checkCertificate_sound z111 s111 [] True.intro (by decide +kernel)
  have h112 : s112.Closed :=
    checkCertificate_sound z112 s112 [s82,s40,s56,s47,s43,s62,s59,s58,s65,s88,s102,s109,s105,s110,s111] ⟨h82,⟨h40,⟨h56,⟨h47,⟨h43,⟨h62,⟨h59,⟨h58,⟨h65,⟨h88,⟨h102,⟨h109,⟨h105,⟨h110,⟨h111,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h113 : s113.Closed :=
    checkCertificate_sound z113 s113 [] True.intro (by decide +kernel)
  have h114 : s114.Closed :=
    checkCertificate_sound z114 s114 [] True.intro (by decide +kernel)
  have h115 : s115.Closed :=
    checkCertificate_sound z115 s115 [s113,s114] ⟨h113,⟨h114,True.intro⟩⟩ (by decide +kernel)
  have h116 : s116.Closed :=
    checkCertificate_sound z116 s116 [] True.intro (by decide +kernel)
  have h117 : s117.Closed :=
    checkCertificate_sound z117 s117 [] True.intro (by decide +kernel)
  have h118 : s118.Closed :=
    checkCertificate_sound z118 s118 [] True.intro (by decide +kernel)
  have h119 : s119.Closed :=
    checkCertificate_sound z119 s119 [s118] ⟨h118,True.intro⟩ (by decide +kernel)
  have h120 : s120.Closed :=
    checkCertificate_sound z120 s120 [] True.intro (by decide +kernel)
  have h121 : s121.Closed :=
    checkCertificate_sound z121 s121 [s120] ⟨h120,True.intro⟩ (by decide +kernel)
  have h122 : s122.Closed :=
    checkCertificate_sound z122 s122 [s116,s117,s119,s121] ⟨h116,⟨h117,⟨h119,⟨h121,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h123 : s123.Closed :=
    checkCertificate_sound z123 s123 [s115,s122] ⟨h115,⟨h122,True.intro⟩⟩ (by decide +kernel)
  have h124 : s124.Closed :=
    checkCertificate_sound z124 s124 [s123,s112] ⟨h123,⟨h112,True.intro⟩⟩ (by decide +kernel)
  have h125 : s125.Closed :=
    checkCertificate_sound z125 s125 [] True.intro (by decide +kernel)
  have h126 : s126.Closed :=
    checkCertificate_sound z126 s126 [] True.intro (by decide +kernel)
  have h127 : s127.Closed :=
    checkCertificate_sound z127 s127 [] True.intro (by decide +kernel)
  have h128 : s128.Closed :=
    checkCertificate_sound z128 s128 [s127] ⟨h127,True.intro⟩ (by decide +kernel)
  have h129 : s129.Closed :=
    checkCertificate_sound z129 s129 [] True.intro (by decide +kernel)
  have h130 : s130.Closed :=
    checkCertificate_sound z130 s130 [] True.intro (by decide +kernel)
  have h131 : s131.Closed :=
    checkCertificate_sound z131 s131 [s130] ⟨h130,True.intro⟩ (by decide +kernel)
  have h132 : s132.Closed :=
    checkCertificate_sound z132 s132 [] True.intro (by decide +kernel)
  have h133 : s133.Closed :=
    checkCertificate_sound z133 s133 [] True.intro (by decide +kernel)
  have h134 : s134.Closed :=
    checkCertificate_sound z134 s134 [] True.intro (by decide +kernel)
  have h135 : s135.Closed :=
    checkCertificate_sound z135 s135 [] True.intro (by decide +kernel)
  have h136 : s136.Closed :=
    checkCertificate_sound z136 s136 [s135] ⟨h135,True.intro⟩ (by decide +kernel)
  have h137 : s137.Closed :=
    checkCertificate_sound z137 s137 [s136] ⟨h136,True.intro⟩ (by decide +kernel)
  have h138 : s138.Closed :=
    checkCertificate_sound z138 s138 [s137,s134,s133] ⟨h137,⟨h134,⟨h133,True.intro⟩⟩⟩ (by decide +kernel)
  have h139 : s139.Closed :=
    checkCertificate_sound z139 s139 [s138,s132,s131,s129] ⟨h138,⟨h132,⟨h131,⟨h129,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h140 : s140.Closed :=
    checkCertificate_sound z140 s140 [s139,s128,s126] ⟨h139,⟨h128,⟨h126,True.intro⟩⟩⟩ (by decide +kernel)
  have h141 : s141.Closed :=
    checkCertificate_sound z141 s141 [s140,s125] ⟨h140,⟨h125,True.intro⟩⟩ (by decide +kernel)
  have h142 : s142.Closed :=
    checkCertificate_sound z142 s142 [] True.intro (by decide +kernel)
  have h143 : s143.Closed :=
    checkCertificate_sound z143 s143 [] True.intro (by decide +kernel)
  have h144 : s144.Closed :=
    checkCertificate_sound z144 s144 [] True.intro (by decide +kernel)
  have h145 : s145.Closed :=
    checkCertificate_sound z145 s145 [] True.intro (by decide +kernel)
  have h146 : s146.Closed :=
    checkCertificate_sound z146 s146 [s145,s144,s143] ⟨h145,⟨h144,⟨h143,True.intro⟩⟩⟩ (by decide +kernel)
  have h147 : s147.Closed :=
    checkCertificate_sound z147 s147 [] True.intro (by decide +kernel)
  have h148 : s148.Closed :=
    checkCertificate_sound z148 s148 [s146,s142,s147] ⟨h146,⟨h142,⟨h147,True.intro⟩⟩⟩ (by decide +kernel)
  have h149 : s149.Closed :=
    checkCertificate_sound z149 s149 [] True.intro (by decide +kernel)
  have h150 : s150.Closed :=
    checkCertificate_sound z150 s150 [s149] ⟨h149,True.intro⟩ (by decide +kernel)
  have h151 : s151.Closed :=
    checkCertificate_sound z151 s151 [] True.intro (by decide +kernel)
  have h152 : s152.Closed :=
    checkCertificate_sound z152 s152 [s151] ⟨h151,True.intro⟩ (by decide +kernel)
  have h153 : s153.Closed :=
    checkCertificate_sound z153 s153 [] True.intro (by decide +kernel)
  have h154 : s154.Closed :=
    checkCertificate_sound z154 s154 [s152,s150,s153] ⟨h152,⟨h150,⟨h153,True.intro⟩⟩⟩ (by decide +kernel)
  have h155 : s155.Closed :=
    checkCertificate_sound z155 s155 [] True.intro (by decide +kernel)
  have h156 : s156.Closed :=
    checkCertificate_sound z156 s156 [s155] ⟨h155,True.intro⟩ (by decide +kernel)
  have h157 : s157.Closed :=
    checkCertificate_sound z157 s157 [s156] ⟨h156,True.intro⟩ (by decide +kernel)
  have h158 : s158.Closed :=
    checkCertificate_sound z158 s158 [] True.intro (by decide +kernel)
  have h159 : s159.Closed :=
    checkCertificate_sound z159 s159 [] True.intro (by decide +kernel)
  have h160 : s160.Closed :=
    checkCertificate_sound z160 s160 [] True.intro (by decide +kernel)
  have h161 : s161.Closed :=
    checkCertificate_sound z161 s161 [] True.intro (by decide +kernel)
  have h162 : s162.Closed :=
    checkCertificate_sound z162 s162 [s161] ⟨h161,True.intro⟩ (by decide +kernel)
  have h163 : s163.Closed :=
    checkCertificate_sound z163 s163 [s162,s160,s159] ⟨h162,⟨h160,⟨h159,True.intro⟩⟩⟩ (by decide +kernel)
  have h164 : s164.Closed :=
    checkCertificate_sound z164 s164 [s163,s158,s157] ⟨h163,⟨h158,⟨h157,True.intro⟩⟩⟩ (by decide +kernel)
  have h165 : s165.Closed :=
    checkCertificate_sound z165 s165 [] True.intro (by decide +kernel)
  have h166 : s166.Closed :=
    checkCertificate_sound z166 s166 [] True.intro (by decide +kernel)
  have h167 : s167.Closed :=
    checkCertificate_sound z167 s167 [] True.intro (by decide +kernel)
  have h168 : s168.Closed :=
    checkCertificate_sound z168 s168 [] True.intro (by decide +kernel)
  have h169 : s169.Closed :=
    checkCertificate_sound z169 s169 [s168,s167,s166] ⟨h168,⟨h167,⟨h166,True.intro⟩⟩⟩ (by decide +kernel)
  have h170 : s170.Closed :=
    checkCertificate_sound z170 s170 [] True.intro (by decide +kernel)
  have h171 : s171.Closed :=
    checkCertificate_sound z171 s171 [] True.intro (by decide +kernel)
  have h172 : s172.Closed :=
    checkCertificate_sound z172 s172 [] True.intro (by decide +kernel)
  have h173 : s173.Closed :=
    checkCertificate_sound z173 s173 [s172,s170,s171] ⟨h172,⟨h170,⟨h171,True.intro⟩⟩⟩ (by decide +kernel)
  have h174 : s174.Closed :=
    checkCertificate_sound z174 s174 [s173,s169,s165,s164] ⟨h173,⟨h169,⟨h165,⟨h164,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h175 : s175.Closed :=
    checkCertificate_sound z175 s175 [] True.intro (by decide +kernel)
  have h176 : s176.Closed :=
    checkCertificate_sound z176 s176 [s175] ⟨h175,True.intro⟩ (by decide +kernel)
  have h177 : s177.Closed :=
    checkCertificate_sound z177 s177 [s176] ⟨h176,True.intro⟩ (by decide +kernel)
  have h178 : s178.Closed :=
    checkCertificate_sound z178 s178 [s177] ⟨h177,True.intro⟩ (by decide +kernel)
  have h179 : s179.Closed :=
    checkCertificate_sound z179 s179 [] True.intro (by decide +kernel)
  have h180 : s180.Closed :=
    checkCertificate_sound z180 s180 [] True.intro (by decide +kernel)
  have h181 : s181.Closed :=
    checkCertificate_sound z181 s181 [] True.intro (by decide +kernel)
  have h182 : s182.Closed :=
    checkCertificate_sound z182 s182 [s181] ⟨h181,True.intro⟩ (by decide +kernel)
  have h183 : s183.Closed :=
    checkCertificate_sound z183 s183 [s182,s180,s179] ⟨h182,⟨h180,⟨h179,True.intro⟩⟩⟩ (by decide +kernel)
  have h184 : s184.Closed :=
    checkCertificate_sound z184 s184 [] True.intro (by decide +kernel)
  have h185 : s185.Closed :=
    checkCertificate_sound z185 s185 [] True.intro (by decide +kernel)
  have h186 : s186.Closed :=
    checkCertificate_sound z186 s186 [] True.intro (by decide +kernel)
  have h187 : s187.Closed :=
    checkCertificate_sound z187 s187 [] True.intro (by decide +kernel)
  have h188 : s188.Closed :=
    checkCertificate_sound z188 s188 [] True.intro (by decide +kernel)
  have h189 : s189.Closed :=
    checkCertificate_sound z189 s189 [s188,s187,s186,s185,s184] ⟨h188,⟨h187,⟨h186,⟨h185,⟨h184,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h190 : s190.Closed :=
    checkCertificate_sound z190 s190 [] True.intro (by decide +kernel)
  have h191 : s191.Closed :=
    checkCertificate_sound z191 s191 [s190] ⟨h190,True.intro⟩ (by decide +kernel)
  have h192 : s192.Closed :=
    checkCertificate_sound z192 s192 [] True.intro (by decide +kernel)
  have h193 : s193.Closed :=
    checkCertificate_sound z193 s193 [s192] ⟨h192,True.intro⟩ (by decide +kernel)
  have h194 : s194.Closed :=
    checkCertificate_sound z194 s194 [s193,s191,s189,s183,s178] ⟨h193,⟨h191,⟨h189,⟨h183,⟨h178,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h195 : s195.Closed :=
    checkCertificate_sound z195 s195 [] True.intro (by decide +kernel)
  have h196 : s196.Closed :=
    checkCertificate_sound z196 s196 [] True.intro (by decide +kernel)
  have h197 : s197.Closed :=
    checkCertificate_sound z197 s197 [s196] ⟨h196,True.intro⟩ (by decide +kernel)
  have h198 : s198.Closed :=
    checkCertificate_sound z198 s198 [] True.intro (by decide +kernel)
  have h199 : s199.Closed :=
    checkCertificate_sound z199 s199 [] True.intro (by decide +kernel)
  have h200 : s200.Closed :=
    checkCertificate_sound z200 s200 [] True.intro (by decide +kernel)
  have h201 : s201.Closed :=
    checkCertificate_sound z201 s201 [s200,s199,s198,s197] ⟨h200,⟨h199,⟨h198,⟨h197,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h202 : s202.Closed :=
    checkCertificate_sound z202 s202 [] True.intro (by decide +kernel)
  have h203 : s203.Closed :=
    checkCertificate_sound z203 s203 [] True.intro (by decide +kernel)
  have h204 : s204.Closed :=
    checkCertificate_sound z204 s204 [] True.intro (by decide +kernel)
  have h205 : s205.Closed :=
    checkCertificate_sound z205 s205 [s204] ⟨h204,True.intro⟩ (by decide +kernel)
  have h206 : s206.Closed :=
    checkCertificate_sound z206 s206 [] True.intro (by decide +kernel)
  have h207 : s207.Closed :=
    checkCertificate_sound z207 s207 [s206,s205,s203,s202,s201] ⟨h206,⟨h205,⟨h203,⟨h202,⟨h201,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h208 : s208.Closed :=
    checkCertificate_sound z208 s208 [] True.intro (by decide +kernel)
  have h209 : s209.Closed :=
    checkCertificate_sound z209 s209 [] True.intro (by decide +kernel)
  have h210 : s210.Closed :=
    checkCertificate_sound z210 s210 [s209,s208] ⟨h209,⟨h208,True.intro⟩⟩ (by decide +kernel)
  have h211 : s211.Closed :=
    checkCertificate_sound z211 s211 [] True.intro (by decide +kernel)
  have h212 : s212.Closed :=
    checkCertificate_sound z212 s212 [] True.intro (by decide +kernel)
  have h213 : s213.Closed :=
    checkCertificate_sound z213 s213 [] True.intro (by decide +kernel)
  have h214 : s214.Closed :=
    checkCertificate_sound z214 s214 [] True.intro (by decide +kernel)
  have h215 : s215.Closed :=
    checkCertificate_sound z215 s215 [s214,s213] ⟨h214,⟨h213,True.intro⟩⟩ (by decide +kernel)
  have h216 : s216.Closed :=
    checkCertificate_sound z216 s216 [] True.intro (by decide +kernel)
  have h217 : s217.Closed :=
    checkCertificate_sound z217 s217 [s216] ⟨h216,True.intro⟩ (by decide +kernel)
  have h218 : s218.Closed :=
    checkCertificate_sound z218 s218 [s217] ⟨h217,True.intro⟩ (by decide +kernel)
  have h219 : s219.Closed :=
    checkCertificate_sound z219 s219 [] True.intro (by decide +kernel)
  have h220 : s220.Closed :=
    checkCertificate_sound z220 s220 [s219] ⟨h219,True.intro⟩ (by decide +kernel)
  have h221 : s221.Closed :=
    checkCertificate_sound z221 s221 [] True.intro (by decide +kernel)
  have h222 : s222.Closed :=
    checkCertificate_sound z222 s222 [s221] ⟨h221,True.intro⟩ (by decide +kernel)
  have h223 : s223.Closed :=
    checkCertificate_sound z223 s223 [s222,s220,s218,s215,s212] ⟨h222,⟨h220,⟨h218,⟨h215,⟨h212,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h224 : s224.Closed :=
    checkCertificate_sound z224 s224 [] True.intro (by decide +kernel)
  have h225 : s225.Closed :=
    checkCertificate_sound z225 s225 [] True.intro (by decide +kernel)
  have h226 : s226.Closed :=
    checkCertificate_sound z226 s226 [] True.intro (by decide +kernel)
  have h227 : s227.Closed :=
    checkCertificate_sound z227 s227 [] True.intro (by decide +kernel)
  have h228 : s228.Closed :=
    checkCertificate_sound z228 s228 [s227] ⟨h227,True.intro⟩ (by decide +kernel)
  have h229 : s229.Closed :=
    checkCertificate_sound z229 s229 [s226,s225,s224,s228] ⟨h226,⟨h225,⟨h224,⟨h228,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h230 : s230.Closed :=
    checkCertificate_sound z230 s230 [] True.intro (by decide +kernel)
  have h231 : s231.Closed :=
    checkCertificate_sound z231 s231 [] True.intro (by decide +kernel)
  have h232 : s232.Closed :=
    checkCertificate_sound z232 s232 [] True.intro (by decide +kernel)
  have h233 : s233.Closed :=
    checkCertificate_sound z233 s233 [s232,s230,s231] ⟨h232,⟨h230,⟨h231,True.intro⟩⟩⟩ (by decide +kernel)
  have h234 : s234.Closed :=
    checkCertificate_sound z234 s234 [] True.intro (by decide +kernel)
  have h235 : s235.Closed :=
    checkCertificate_sound z235 s235 [] True.intro (by decide +kernel)
  have h236 : s236.Closed :=
    checkCertificate_sound z236 s236 [] True.intro (by decide +kernel)
  have h237 : s237.Closed :=
    checkCertificate_sound z237 s237 [] True.intro (by decide +kernel)
  have h238 : s238.Closed :=
    checkCertificate_sound z238 s238 [] True.intro (by decide +kernel)
  have h239 : s239.Closed :=
    checkCertificate_sound z239 s239 [s237,s238] ⟨h237,⟨h238,True.intro⟩⟩ (by decide +kernel)
  have h240 : s240.Closed :=
    checkCertificate_sound z240 s240 [s239,s233,s229,s235,s234,s236,s211,s210,s223] ⟨h239,⟨h233,⟨h229,⟨h235,⟨h234,⟨h236,⟨h211,⟨h210,⟨h223,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h241 : s241.Closed :=
    checkCertificate_sound z241 s241 [s240,s207,s174,s154,s148,s141,s194,s195] ⟨h240,⟨h207,⟨h174,⟨h154,⟨h148,⟨h141,⟨h194,⟨h195,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h242 : s242.Closed :=
    checkCertificate_sound z242 s242 [] True.intro (by decide +kernel)
  have h243 : s243.Closed :=
    checkCertificate_sound z243 s243 [s242] ⟨h242,True.intro⟩ (by decide +kernel)
  have h244 : s244.Closed :=
    checkCertificate_sound z244 s244 [] True.intro (by decide +kernel)
  have h245 : s245.Closed :=
    checkCertificate_sound z245 s245 [] True.intro (by decide +kernel)
  have h246 : s246.Closed :=
    checkCertificate_sound z246 s246 [s245,s244] ⟨h245,⟨h244,True.intro⟩⟩ (by decide +kernel)
  have h247 : s247.Closed :=
    checkCertificate_sound z247 s247 [] True.intro (by decide +kernel)
  have h248 : s248.Closed :=
    checkCertificate_sound z248 s248 [] True.intro (by decide +kernel)
  have h249 : s249.Closed :=
    checkCertificate_sound z249 s249 [] True.intro (by decide +kernel)
  have h250 : s250.Closed :=
    checkCertificate_sound z250 s250 [] True.intro (by decide +kernel)
  have h251 : s251.Closed :=
    checkCertificate_sound z251 s251 [] True.intro (by decide +kernel)
  have h252 : s252.Closed :=
    checkCertificate_sound z252 s252 [] True.intro (by decide +kernel)
  have h253 : s253.Closed :=
    checkCertificate_sound z253 s253 [s252,s251,s250,s249] ⟨h252,⟨h251,⟨h250,⟨h249,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h254 : s254.Closed :=
    checkCertificate_sound z254 s254 [] True.intro (by decide +kernel)
  have h255 : s255.Closed :=
    checkCertificate_sound z255 s255 [] True.intro (by decide +kernel)
  have h256 : s256.Closed :=
    checkCertificate_sound z256 s256 [s255,s254] ⟨h255,⟨h254,True.intro⟩⟩ (by decide +kernel)
  have h257 : s257.Closed :=
    checkCertificate_sound z257 s257 [] True.intro (by decide +kernel)
  have h258 : s258.Closed :=
    checkCertificate_sound z258 s258 [] True.intro (by decide +kernel)
  have h259 : s259.Closed :=
    checkCertificate_sound z259 s259 [s258] ⟨h258,True.intro⟩ (by decide +kernel)
  have h260 : s260.Closed :=
    checkCertificate_sound z260 s260 [] True.intro (by decide +kernel)
  have h261 : s261.Closed :=
    checkCertificate_sound z261 s261 [] True.intro (by decide +kernel)
  have h262 : s262.Closed :=
    checkCertificate_sound z262 s262 [] True.intro (by decide +kernel)
  have h263 : s263.Closed :=
    checkCertificate_sound z263 s263 [] True.intro (by decide +kernel)
  have h264 : s264.Closed :=
    checkCertificate_sound z264 s264 [] True.intro (by decide +kernel)
  have h265 : s265.Closed :=
    checkCertificate_sound z265 s265 [s264] ⟨h264,True.intro⟩ (by decide +kernel)
  have h266 : s266.Closed :=
    checkCertificate_sound z266 s266 [] True.intro (by decide +kernel)
  have h267 : s267.Closed :=
    checkCertificate_sound z267 s267 [] True.intro (by decide +kernel)
  have h268 : s268.Closed :=
    checkCertificate_sound z268 s268 [s267] ⟨h267,True.intro⟩ (by decide +kernel)
  have h269 : s269.Closed :=
    checkCertificate_sound z269 s269 [s266,s268] ⟨h266,⟨h268,True.intro⟩⟩ (by decide +kernel)
  have h270 : s270.Closed :=
    checkCertificate_sound z270 s270 [s269,s263,s261,s260,s262,s259,s257,s265] ⟨h269,⟨h263,⟨h261,⟨h260,⟨h262,⟨h259,⟨h257,⟨h265,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h271 : s271.Closed :=
    checkCertificate_sound z271 s271 [] True.intro (by decide +kernel)
  have h272 : s272.Closed :=
    checkCertificate_sound z272 s272 [] True.intro (by decide +kernel)
  have h273 : s273.Closed :=
    checkCertificate_sound z273 s273 [] True.intro (by decide +kernel)
  have h274 : s274.Closed :=
    checkCertificate_sound z274 s274 [s273] ⟨h273,True.intro⟩ (by decide +kernel)
  have h275 : s275.Closed :=
    checkCertificate_sound z275 s275 [] True.intro (by decide +kernel)
  have h276 : s276.Closed :=
    checkCertificate_sound z276 s276 [] True.intro (by decide +kernel)
  have h277 : s277.Closed :=
    checkCertificate_sound z277 s277 [s276] ⟨h276,True.intro⟩ (by decide +kernel)
  have h278 : s278.Closed :=
    checkCertificate_sound z278 s278 [] True.intro (by decide +kernel)
  have h279 : s279.Closed :=
    checkCertificate_sound z279 s279 [] True.intro (by decide +kernel)
  have h280 : s280.Closed :=
    checkCertificate_sound z280 s280 [] True.intro (by decide +kernel)
  have h281 : s281.Closed :=
    checkCertificate_sound z281 s281 [s279,s278,s280] ⟨h279,⟨h278,⟨h280,True.intro⟩⟩⟩ (by decide +kernel)
  have h282 : s282.Closed :=
    checkCertificate_sound z282 s282 [] True.intro (by decide +kernel)
  have h283 : s283.Closed :=
    checkCertificate_sound z283 s283 [s282] ⟨h282,True.intro⟩ (by decide +kernel)
  have h284 : s284.Closed :=
    checkCertificate_sound z284 s284 [s283,s270,s277,s274,s271,s272,s275,s281,s241,s246,s243,s253,s248,s247,s256] ⟨h283,⟨h270,⟨h277,⟨h274,⟨h271,⟨h272,⟨h275,⟨h281,⟨h241,⟨h246,⟨h243,⟨h253,⟨h248,⟨h247,⟨h256,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h285 : s285.Closed :=
    checkCertificate_sound z285 s285 [s284] ⟨h284,True.intro⟩ (by decide +kernel)
  have h286 : s286.Closed :=
    checkCertificate_sound z286 s286 [] True.intro (by decide +kernel)
  have h287 : s287.Closed :=
    checkCertificate_sound z287 s287 [s286] ⟨h286,True.intro⟩ (by decide +kernel)
  have h288 : s288.Closed :=
    checkCertificate_sound z288 s288 [s287] ⟨h287,True.intro⟩ (by decide +kernel)
  have h289 : s289.Closed :=
    checkCertificate_sound z289 s289 [] True.intro (by decide +kernel)
  have h290 : s290.Closed :=
    checkCertificate_sound z290 s290 [s289] ⟨h289,True.intro⟩ (by decide +kernel)
  have h291 : s291.Closed :=
    checkCertificate_sound z291 s291 [] True.intro (by decide +kernel)
  have h292 : s292.Closed :=
    checkCertificate_sound z292 s292 [] True.intro (by decide +kernel)
  have h293 : s293.Closed :=
    checkCertificate_sound z293 s293 [] True.intro (by decide +kernel)
  have h294 : s294.Closed :=
    checkCertificate_sound z294 s294 [s293] ⟨h293,True.intro⟩ (by decide +kernel)
  have h295 : s295.Closed :=
    checkCertificate_sound z295 s295 [s294,s292] ⟨h294,⟨h292,True.intro⟩⟩ (by decide +kernel)
  have h296 : s296.Closed :=
    checkCertificate_sound z296 s296 [] True.intro (by decide +kernel)
  have h297 : s297.Closed :=
    checkCertificate_sound z297 s297 [] True.intro (by decide +kernel)
  have h298 : s298.Closed :=
    checkCertificate_sound z298 s298 [s297,s296] ⟨h297,⟨h296,True.intro⟩⟩ (by decide +kernel)
  have h299 : s299.Closed :=
    checkCertificate_sound z299 s299 [] True.intro (by decide +kernel)
  have h300 : s300.Closed :=
    checkCertificate_sound z300 s300 [s299,s298,s295] ⟨h299,⟨h298,⟨h295,True.intro⟩⟩⟩ (by decide +kernel)
  have h301 : s301.Closed :=
    checkCertificate_sound z301 s301 [] True.intro (by decide +kernel)
  have h302 : s302.Closed :=
    checkCertificate_sound z302 s302 [] True.intro (by decide +kernel)
  have h303 : s303.Closed :=
    checkCertificate_sound z303 s303 [s302,s301] ⟨h302,⟨h301,True.intro⟩⟩ (by decide +kernel)
  have h304 : s304.Closed :=
    checkCertificate_sound z304 s304 [s303,s300,s291] ⟨h303,⟨h300,⟨h291,True.intro⟩⟩⟩ (by decide +kernel)
  have h305 : s305.Closed :=
    checkCertificate_sound z305 s305 [] True.intro (by decide +kernel)
  have h306 : s306.Closed :=
    checkCertificate_sound z306 s306 [] True.intro (by decide +kernel)
  have h307 : s307.Closed :=
    checkCertificate_sound z307 s307 [] True.intro (by decide +kernel)
  have h308 : s308.Closed :=
    checkCertificate_sound z308 s308 [s307,s306] ⟨h307,⟨h306,True.intro⟩⟩ (by decide +kernel)
  have h309 : s309.Closed :=
    checkCertificate_sound z309 s309 [] True.intro (by decide +kernel)
  have h310 : s310.Closed :=
    checkCertificate_sound z310 s310 [s309,s308] ⟨h309,⟨h308,True.intro⟩⟩ (by decide +kernel)
  have h311 : s311.Closed :=
    checkCertificate_sound z311 s311 [] True.intro (by decide +kernel)
  have h312 : s312.Closed :=
    checkCertificate_sound z312 s312 [] True.intro (by decide +kernel)
  have h313 : s313.Closed :=
    checkCertificate_sound z313 s313 [s312] ⟨h312,True.intro⟩ (by decide +kernel)
  have h314 : s314.Closed :=
    checkCertificate_sound z314 s314 [] True.intro (by decide +kernel)
  have h315 : s315.Closed :=
    checkCertificate_sound z315 s315 [s314,s311,s313] ⟨h314,⟨h311,⟨h313,True.intro⟩⟩⟩ (by decide +kernel)
  have h316 : s316.Closed :=
    checkCertificate_sound z316 s316 [] True.intro (by decide +kernel)
  have h317 : s317.Closed :=
    checkCertificate_sound z317 s317 [] True.intro (by decide +kernel)
  have h318 : s318.Closed :=
    checkCertificate_sound z318 s318 [] True.intro (by decide +kernel)
  have h319 : s319.Closed :=
    checkCertificate_sound z319 s319 [s318] ⟨h318,True.intro⟩ (by decide +kernel)
  have h320 : s320.Closed :=
    checkCertificate_sound z320 s320 [s319,s315,s310,s317,s316] ⟨h319,⟨h315,⟨h310,⟨h317,⟨h316,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h321 : s321.Closed :=
    checkCertificate_sound z321 s321 [s320,s304,s290,s288,s305] ⟨h320,⟨h304,⟨h290,⟨h288,⟨h305,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h322 : s322.Closed :=
    checkCertificate_sound z322 s322 [] True.intro (by decide +kernel)
  have h323 : s323.Closed :=
    checkCertificate_sound z323 s323 [s322] ⟨h322,True.intro⟩ (by decide +kernel)
  have h324 : s324.Closed :=
    checkCertificate_sound z324 s324 [] True.intro (by decide +kernel)
  have h325 : s325.Closed :=
    checkCertificate_sound z325 s325 [] True.intro (by decide +kernel)
  have h326 : s326.Closed :=
    checkCertificate_sound z326 s326 [] True.intro (by decide +kernel)
  exact ⟨h20, h124, h285, h321, h323, h324, h325, h326⟩

private theorem close0 : (State.scan 177147 265720 7 4).Closed := allRoots.1
private theorem close1 : (State.scan 177147 265720 7 5).Closed := allRoots.2.1
private theorem close2 : (State.scan 177147 265720 7 6).Closed := allRoots.2.2.1
private theorem close3 : (State.scan 177147 265720 7 7).Closed := allRoots.2.2.2.1
private theorem close4 : (State.scan 177147 265720 7 8).Closed := allRoots.2.2.2.2.1
private theorem close5 : (State.scan 177147 265720 7 9).Closed := allRoots.2.2.2.2.2.1
private theorem close6 : (State.scan 177147 265720 7 10).Closed := allRoots.2.2.2.2.2.2.1
private theorem close7 : (State.scan 177147 265720 7 11).Closed := allRoots.2.2.2.2.2.2.2


private theorem allBranches (r : ℕ) (lo : 4 ≤ r) (hi : r ≤ 11) :
    Search (3^11) (powerSum 3 11) 7 r := by
  interval_cases r <;> first | exact close0 | exact close1 | exact close2 | exact close3 | exact close4 | exact close5 | exact close6 | exact close7

end OddWeirdNoFiveCertificateArithmetic

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro b q j value noFive base prime coprime largest
  dsimp only
  intro bound odd count deficiency primeEq excessPositive small
  have branches (r : ℕ) (lo : 4 ≤ r) (hi : r ≤ 11) :
      OddWeirdNoFiveCertificateArithmetic.Search (3^b.factorization 3) (OddWeirdNoFiveCertificateCoordinates.powerSum 3 (b.factorization 3)) 7 r := by
    rw [value]
    exact OddWeirdNoFiveCertificateArithmetic.allBranches r lo hi
  exact OddWeirdNoFiveCertificateArithmetic.noFiveTinyImpossible branches (by omega) noFive base prime coprime largest
    (by omega) odd count deficiency primeEq bound excessPositive small
