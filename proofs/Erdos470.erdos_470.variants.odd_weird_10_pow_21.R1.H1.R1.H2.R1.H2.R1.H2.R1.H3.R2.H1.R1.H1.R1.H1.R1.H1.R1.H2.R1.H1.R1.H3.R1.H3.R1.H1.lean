import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1

/-!
The kernel checks the exact bounds, prime tests and final excesses for this
branch of the valuation-ten eight-prime search.

Research by Maurizio Parton with Codex. Uses the coordinate lemmas from
#15985 and the arithmetic criterion of the direct ancestors.
-/

namespace OddWeirdTenEightPrimeCertificateCoordinates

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


end OddWeirdTenEightPrimeCertificateCoordinates

namespace OddWeirdTenEightPrimeCertificateCoordinates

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

end OddWeirdTenEightPrimeCertificateCoordinates


/-
Exception classification for the valuation-15 odd primitive-abundant slice.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The sound search calculus is adapted from the verified OddWeirdTenEightPrimeCertificateCoordinates.Core
module (itself extending H4, PR #149992). Here the rejected predicate excludes
the listed cofactor values, and a new terminal rule recognizes those values.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdTenEightPrimeCertificateCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdTenEightPrimeCertificateCoordinates

namespace OddWeirdTenEightPrimeCertificateCoordinates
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

end OddWeirdTenEightPrimeCertificateCoordinates

namespace OddWeirdTenEightPrimeCertificateCoordinates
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

end OddWeirdTenEightPrimeCertificateCoordinates






namespace OddWeirdTenEightPrimeCertificateTerminal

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

end OddWeirdTenEightPrimeCertificateTerminal

namespace OddWeirdTenEightPrimeCertificateArithmetic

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

end OddWeirdTenEightPrimeCertificateArithmetic

namespace OddWeirdTenEightPrimeCertificateFloors

open OddWeirdTenEightPrimeCertificateCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdTenEightPrimeCertificateArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdTenEightPrimeCertificateArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdTenEightPrimeCertificateFloors

namespace OddWeirdTenEightPrimeCertificateFloors

open OddWeirdTenEightPrimeCertificateCoordinates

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

end OddWeirdTenEightPrimeCertificateFloors

namespace OddWeirdTenEightPrimeCertificateFloors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdTenEightPrimeCertificateArithmetic.primeTest p = true := by
  change (if OddWeirdTenEightPrimeCertificateArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdTenEightPrimeCertificateArithmetic.primeTest p = true
  by_cases test : OddWeirdTenEightPrimeCertificateArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdTenEightPrimeCertificateArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdTenEightPrimeCertificateArithmetic.primeTest_true]
  · exact OddWeirdTenEightPrimeCertificateArithmetic.primeTest_true p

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

end OddWeirdTenEightPrimeCertificateFloors

namespace OddWeirdTenEightPrimeCertificateArithmetic

open OddWeirdTenEightPrimeCertificateCoordinates OddWeirdTenEightPrimeCertificateFloors

private def Candidate (b s q e : ℕ) : Prop :=
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdTenEightPrimeCertificateTerminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdTenEightPrimeCertificateTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdTenEightPrimeCertificateTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdTenEightPrimeCertificateTerminal.powerSum q e := by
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
  let total := (s*divisorSum xs)*OddWeirdTenEightPrimeCertificateTerminal.powerSum q e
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
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdTenEightPrimeCertificateTerminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdTenEightPrimeCertificateTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdTenEightPrimeCertificateTerminal.checkTerminal_sound check current.1 current.2.1.le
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
  decide (147 ≤ n.gcd s) || OddWeirdTenEightPrimeCertificateTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdTenEightPrimeCertificateTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdTenEightPrimeCertificateTerminal.lastPrime_eq current.1 current.2.1.le current.2.2.1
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

end OddWeirdTenEightPrimeCertificateArithmetic


namespace OddWeirdTenEightPrimeCertificateArithmetic

open OddWeirdTenEightPrimeCertificateCoordinates OddWeirdTenEightPrimeCertificateFloors ArithmeticFunction Finset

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
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdTenEightPrimeCertificateTerminal.powerSum q e := by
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
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdTenEightPrimeCertificateTerminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdTenEightPrimeCertificateTerminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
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

end OddWeirdTenEightPrimeCertificateArithmetic

namespace OddWeirdTenEightPrimeCertificateArithmetic
open OddWeirdTenEightPrimeCertificateCoordinates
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
  #[(0x5555,2), (0xaaaa,2), (0x55555555,4), (0xaaaaaaaa,4), (0x5555555555555555,8), (0xaaaaaaaaaaaaaaaa,8), (0x1830,2), (0x555555,3), (0xc18,2), (0xaaaaaa,3), (0xc60,2), (0x1863,2), (0x8630,2), (0x618,2), (0x1860,2), (0x1bd5,2)],
  #[(0x3060,2), (0xc618,2), (0x3183,2), (0xf555,2), (0x618c,2), (0xdea,2), (0x7aaa,2), (0x630,2), (0x6183,2), (0xc183,2), (0xc18c,2), (0xc186,2), (0x3180,2), (0x18c,2), (0xdeaa,2), (0xbd55,2)],
  #[(0xf55555,3), (0x3186,2), (0xc603,2), (0x18630c,3), (0xaaaaaaaaab,5), (0x7aaaaa,3), (0xbd5555,3), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16), (0x30c,2), (0xc306,2), (0x55555555555555555555555555555555,16), (0xf760,2), (0xfdd8,2), (0xdeaaaa,3), (0xd555,2), (0x63018c,3)],
  #[(0xc181,2), (0x6f55,2), (0x7eec,2), (0x61830,3), (0x55555555555555,7), (0x3f76,2), (0x37aa,2), (0xfbb1,2), (0x186,2), (0x618c3,3), (0xeaaaaa,3), (0xeaaa,2), (0x78f3,2), (0xc18c0,3), (0x618c30,3), (0xc60c,2)],
  #[(0x6f5555,3), (0x30c618,3), (0xfbb0,2), (0x1fbb,2), (0xfbb3,2), (0xaaaaaaaaaaaaaa,7), (0x318630,3), (0x6f555555,4), (0xde3c,2), (0x78f7,2), (0x3de7,2), (0xc0c,2), (0xc603183,4), (0xf555555555,5), (0xc79e,2), (0xdeaaaaaaaa,5)],
  #[(0x79ef,2), (0xcf55,2), (0xc0c3,2), (0x3d5555,3), (0x6f55555555,5), (0x63018,3), (0x618318,3), (0xadea,2), (0xc1818630,4), (0x7dd8,2), (0x7bd5,2), (0xdeaaaaa,4), (0x37aaaa,3), (0xfdd9,2), (0x6f5,2), (0x79e3,2)],
  #[(0x60c,2), (0xbeec,2), (0x3de3,2), (0x1830c6,3), (0x1bd55555,4), (0xaaab,2), (0xc60c18,3), (0xc18630,3), (0xc30,2), (0xc030,2), (0xc3,2), (0xf76f,2), (0xbd56,2), (0xc60c186,4), (0xaaaaaaaaaa,5), (0xf79e,2)],
  #[(0xc3186,3), (0xbd555555,4), (0xdd8f,2), (0xaaaaaaaaaaaaaaaaab,9), (0xaaaaaaab,4), (0xe7bc,2), (0xf55555555555,6), (0x3d55,2), (0xeede,2), (0x60c18c,3), (0x183,2), (0x1860c603183,6), (0x7bcf,2), (0x1bd555,3), (0xc1818630c,5), (0xeec3,2)],
  #[(0x3060c306,4), (0x8030,2), (0xc18c063,4), (0x601863,3), (0xc18c1863,4), (0xfeec,2), (0xf5555555,4), (0xc300,2), (0xab1e,2), (0xf763,2), (0x1837aa,3), (0xf3de,2), (0x7aaaaaaa,4), (0xdbd5,2), (0xf1e3,2), (0xc6031830,4)],
  #[(0xc18c06,3), (0xdd8c,2), (0x6018630c18c0,6), (0x63018c3180,5), (0x306,2), (0xc3060,3), (0xdd9e,2), (0xdd98,2), (0xe78f,2), (0xeecf,2), (0xbd55555555,5), (0x180c,2), (0x7aaaaaaaaaaa,6), (0xaaaaaaaaaaab,6), (0xfbb7,2), (0x618c31860,5)],
  #[(0x6f555556,4), (0x3eec,2), (0xbb3c,2), (0xc19e,2), (0x1f76,2), (0x5bd555,3), (0x630c6,3), (0x3180c60c18,5), (0xd5555555,4), (0xc78f,2), (0xf1ef,2), (0xc18c0630c60,6), (0xf767,2), (0x180,2), (0xc1bd5555,4), (0xc060,2)],
  #[(0x30c61,3), (0xc60300,3), (0x7f76,2), (0x78f0,2), (0xdd83,2), (0x318630c0,4), (0xdeb7,2), (0xdf76,2), (0x30c618c30,5), (0x3de3cf,3), (0x1830c60deaaaaa,7), (0x1860c0c3,4), (0x7aab,2), (0xf1e1,2), (0xc3063018c,5), (0xefbb,2)],
  #[(0x18c186,3), (0x61bd5,3), (0x7aac,2), (0x7bc79e,3), (0xc318,2), (0x31830c60,4), (0x318f,2), (0xc61803,3), (0x19e0,2), (0xc063,2), (0xaaaaaaaab0,5), (0x3060c3060c60,6), (0xaaaaaaaaaaaaaaaaaf,9), (0x3180c618,4), (0xc1830c18,4), (0x7bc,2)],
  #[(0xc18c0630c6018,7), (0x3c18,2), (0xfddb,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab,17), (0xc60300618c30,6), (0xc1831830,4), (0x7aaaaaaaaaaaaa,7), (0x555555555555555555555555555555555555555555555555,24), (0x3030,2), (0x3c78,2), (0xc300618318,5), (0x6f55555,4), (0xf556,2), (0xc183180c,4), (0x555555555555555556,9), (0x6183030,4)],
  #[(0x80c6,2), (0x3d555555,4), (0x18630c0186,5), (0xbf76,2), (0x1eaaaa,3), (0xcf5555,3), (0xbcf0,2), (0xdeaaab,3), (0xeec0,2), (0x618c18,3), (0xd556,2), (0xde3cf7,3), (0x61bd5555,4), (0xdeaaaaab,4), (0xaaac,2), (0x37aaaaab,4)],
  #[(0xeaab,2), (0x618c3186,4), (0x1ede,2), (0x9f76,2), (0x5bd6,2), (0xadeaac,3), (0x555555555b,5), (0x7ab7,2), (0x3d555555555555,7), (0x61bd55,3), (0x78f783,3), (0x60,2), (0xc7aaaa,3), (0xc1830c183180c618,8), (0x60c18c0630c6,6), (0x3180c60c1860c18c0630c6,11)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .scan 2727414261 5356895040 83 2
private def z0 : Certificate := (decode 4096 (inflate 106 0xc63cfd378f6c0780f2de3d703c2f30b0f5160aac13cae2533c9e48cf6e82ab08ef7335e8316de807a13cc77e4755cf9e6a4f14a5e03c07a8821be650dff81e13056757500c3aaff7f9cc37b7532e1c0e43963193411eb441e7ef1f542b7ea90797572831c992acc06018f96d82ef8b2b0c0f78f9607b04)).1
private def s1 : State := .scan 2727414261 5356895040 61 2
private def z1 : Certificate := (decode 4096 (inflate 146 0xf060605e4310889436d21894c2a1cc0d798061106180e1b0e0601a3b17ea4e40168180621cc1c0c67297beb4164f2793acc0f2c18442434b834c10d13821c13eee660c3abd4b045e6083af4d2086f5faee430a886135b41ca00e1cc063aaba64de933ebede0787ba3670c6c1011090d2e0d304357a692a5d614f146064a2ac0c8318e1bafb80035d2a2b1ce6e836f1ed80f01e5bc7ae078b8309ada0c5a4eae33eb1ab00)).1
private def s2 : State := .power 143548119 267844752 19 1 2
private def z2 : Certificate := (decode 4096 (inflate 177 0x74306e9c0c1e6d40618b6d358185ec061828f8398030c147c1d006f2c4b6e6f7cb1e18110884fc0d086f5cc207fda0323003b0440c2814063eb16918302531dfdb02f2188adba0bd36a3fcedb318a32399230757a960030de07276f6caf90eca863fac07ac10b10a873051b3a56018f55784dcdef728680f5b936048c030c604a01806999832ac060a02ad0a604bc316a874c106060042bb106301821d1a0c01806000c30e2f3e8530000068406001afb852e2400e4830c371ebcaa552a9537c7eee6f9595ebb)).1
private def s3 : State := .power 143548119 267844752 31 1 2
private def z3 : Certificate := (decode 4096 (inflate 120 0xa4af1ee86b5556331584c9116f78c6e00d7664d10f0309fc42a881a247617db2f585811b8999b0c6088b0e1d1584afe6a336f1efb50a60af6087e990f2def36057dbc0fad4d13342185618d862b91f33d9a8032312e813466f9807d29794d324c8c73c63a1d3cf0a7ab41f9731b3e792d56edde3753cb9e12bbac8c5de1e3dcb558c36db6f6d74)).1
private def s4 : State := .scan 143548119 267844752 37 3
private def z4 : Certificate := (decode 4096 (inflate 74 0x23b0bed97ac260184c4ad1341ee99af7333cd86d9932027f1292aacaf729e3787b3a5697cedb93cce9ab89a4a3c7b3b55a5dba9971d44c6cd9dab1e1198b2d8fad94037b11575ba187a594f2a98c1e599e96777)).1
private def s5 : State := .scan 46366042437 91364820960 107 2
private def z5 : Certificate := (decode 4096 (inflate 93 0xf140446d3708544309ada0c5a4eae33caf2792307576314ae49db5b20c0022533c9e4a6302ef30e8460894cf27838453ee62196062dbd003593bd1d837762803b5496e600feb01eb3430182530aa30f668608746b4d7640774c39a300c0c60146ce9560063771eb04)).1
private def s6 : State := .power 2440318023 4568241048 19 1 2
private def z6 : Certificate := (decode 4096 (inflate 122 0x39e783c1bc1ae1c0b1d781e19b5608623f3b6ea783054a1c188746000c600442213f03422339c93af55fac464600760881850280c7d62d230604a63bfb605e4310818af669d72b1a70a7818752c1179820fbec0604bf770e0c060cf0982f4dc0ff3b07ae10a886135b41ca00e1cc0e7060df349526b0af7464732460eaf52c0061bc27a6f9aed34b143)).1
private def s7 : State := .scan 70769222667 137047231440 37 2
private def z7 : Certificate := (decode 4096 (inflate 110 0xe8c305181928ab0320c6386ebee1e493b1b6418d3d50b80f7753a9933c9d1e08673f3b5c1be0c57206b1f1bcd80797063cc29ea2ab95edd4030fc50a1bd1577351862ef80170a0c3120811793ebb9c52e8cc36ac08ae477733019128443e0e60993ce91bd77c08fd3747ee7c3e08aaa9998a5ba3f780f2b1eaa302)).1
private def s8 : State := .scan 75649858713 146183713536 37 2
private def z8 : Certificate := (decode 4096 (inflate 101 0x3cb6e31b1b23c7fc0281754260afeaeb8c1861c0e4220c3c64909789a57983c788e4ff192479daf3f68318057b346ce790e9ec59e01e0cbec08bc9f5dcce82c303db95a8fb9766a14a43e74472b184fe21543f5119f3cf295f7e0386eb8b74e78b9e13520c57159500f481063d779553d4d)).1
private def s9 : State := .scan 2440318023 4568241048 37 3
private def z9 : Certificate := (decode 4096 (inflate 104 0x3a7b814b1bc0d7135787a741bf01ee97b5919cb8ac7831f7e9ee0aedd6bec3a7bf7130d8dc80dd3747ee7c2dbf44fe25255797cedb9a4c256b59af161ef1f47c00ac78e00c674b5ac832fa875bd940763a99595ebba4a3e950972cac61312b0f0f7e70799a2660c52acf4b0c5620f58889a79ed13)).1
private def s10 : State := .scan 2440318023 4568241048 23 3
private def z10 : Certificate := (decode 4096 (inflate 125 0xfd9985011196ae53fb4a58c25f068cd9204563bbba360c01f8a2b035648466d59a16f42c37ebba9c06e58c64d02360fd775f91def83342b85ddd30466ec31542b21eff0a94f060e5603bba375e2c3de03037db7578bf2aaf0f166bc81a6d2448d75c60cbd81832eaa2baba51161c3b7c187acd0aee7ccdf8c280ae40df12cec7a68e63030f63f0243ba98f2e)).1
private def s11 : State := .scan 41485406391 77674978080 19 3
private def z11 : Certificate := (decode 4096 (inflate 87 0xd873c60a1e191100598cf09626c83018b69eae800b319e06c08830e4ac69c44d0eb3d4410b9431e1e5d878ffeb4c3718215c074461c8ef7c1822173c9eddc8eef023a4c8f1ba63618b0f388c6c191584ac26af063a3217e45595ee55333af1eb47)).1
private def s12 : State := .power 8444007 14880264 17 1 3
private def z12 : Certificate := (decode 4096 (inflate 137 0xd73a1d1f4a41f84c37578b9e12b03cbeeb2fab08f64c815eb2fd131b6006d8f5a3969fce7783f95cfcd545e5e181bf283f9678464070a96ade06b3a8078f7afb800183e0836021a18a65f80728a6f5d207f5dd8067ea3bbb998601e6ab9f3cd49e29501e62bdba861e5bc60c08748a4b2459bdcccf0633c7300f1e187345aa18c0c61ee1c80bb6160af2a1e45980f854e7bd947b0233b8e76ab)).1
private def s13 : State := .power 160436133 297605280 29 1 2
private def z13 : Certificate := (decode 4096 (inflate 157 0xf3c6fa0d2d81b5a58f3b3fb0b6be76b8f74cd95e124ab9ac8cdab002b3c31f472b20e850ec7c62abc490410d7320c4a73f7658d12d13f88550fd37bad420056dfc20c606b21da88068530ec8cbbc6e6b50065fa26cccc62dd01568531f3a9b95c3b1f18aab0efb042b8df3279700f355cf9e31f982fb906e9c3c1e5be9a689930e79eb84bb6d73ca4480b3610c59e8eebcccf1bc3d9d2f6b2f747d89bd096abdcc29edcc00b161a4c7cac0c7aa6674ab)).1
private def s14 : State := .power 160436133 297605280 31 1 2
private def z14 : Certificate := (decode 4096 (inflate 109 0x1e1e3c0c70d63c25ab89bd4596f015818e1529af41cb14318717dad7b94f1bc3d9d2b4be760c44819402b8bf45c37bc258b2b184c4ac3c3dc7b11202c3c3d3a0df87b8720374dd79500f49559b78446fde97c8f0def0155a5f2db9ad400c5423031a2bee2f9da928fa998a6ee36f44cf9428798ea263a898dbded)).1
private def s15 : State := .scan 160436133 297605280 23 3
private def z15 : Certificate := (decode 4096 (inflate 82 0x6df3dacc3c7b8d0c21a3781b2aba80307c4011e81ae66a60304a6730f8138688197787b66f3a7b825833f5c05606061c59661879b54b2ea923bcec617db8e371555378f113418f4ac7aa898578f1f80df10f55ebb5d67b6db6dad20)).1
private def s16 : State := .scan 3048286527 5669380584 29 3
private def z16 : Certificate := (decode 4096 (inflate 148 0x1e558186146baa12cad90f1ee860606e9ec68848ac85649d0a2533c9e4a6302ef30e8463dc4378d3474d101863efb1a1f0250d1291bd73e6983374644a110f839826584ed99a89eb47f85d7e889456ca307b3db0c5ba7032255b6edac0d0a61d9196eed1c26337eaa1668633b3fb0b6be76b8d9f3c6ac01b778e2cb559b7e1bc5cf095ed646063035f4ae2fd170e02b1ac9ec6f09d1c423cadf98c1eb1f337c966d94f2b5df00)).1
private def s17 : State := .scan 57917444013 107733111360 23 3
private def z17 : Certificate := (decode 4096 (inflate 74 0x22ede57690c2e0a896d87068c557880600c325b7308cb1e6c383561bd2441dac19128ad95ef960c59e8eeb7768e12b019c7962e3835629ead07e5861e9a3b6ef018b3d1dd799e8eb9177fc6c00c6cf3db6dad20)).1
private def s18 : State := .scan 8444007 14880264 19 4
private def z18 : Certificate := (decode 4096 (inflate 56 0x1e3c1e0675e1ee4ac3678f51e8b777f3101edb425aeeb1e0fcaa676b00c1e7afab1d797c0f2a992f730af5d736561ee5c661ebbcde5b6f33fe8f36b0f7e913)).1
private def s19 : State := .scan 1866125547 3501113544 19 3
private def z19 : Certificate := (decode 4096 (inflate 182 0x2de3ca65f80728ca8618160034218280eac501f00eb9c4bf99a80f0019230757a9608bcc10606bb4a9e58588063880600c332108e28c272019df4cb32c8543a35a6d6cf8c77a03429870f9a410c1109142c00c0a0c72327a81c1561190c4f46170a69583003b563161f293ab51f96b148a16006050639198bc500d6a8754e545c67dfeab1906534e03f5d8dd030ce3e0a4b2439bdccc03bf1850f6e5723f2f0b998de06c0aeaf0f0309899862ef2aa7adcac3c18efd186ac08acc777335ce8031c358f095980ebc56a3a19ed47)).1
private def s20 : State := .scan 31724134299 59713436556 31 3
private def z20 : Certificate := (decode 4096 (inflate 103 0x3c7aea70eb13c0c9455819762d8bef1d09cc5efb042ba4e8911ff80502ea84c156fe3ecd62232890409133741d822061b895a663784ac21e9ece81f68c67a965c723bdf0668570bde33f68318057b34334c86129cfdd8e9323c6ea7f862b5f019128443e0e5fb09e314b780ab7305533a3eef26)).1
private def s21 : State := .scan 2085669729 3890126160 31 3
private def z21 : Certificate := (decode 4096 (inflate 107 0x3c3c788c6e338ba9abcecfec2dd84318a5bdd00d2330e072037a2ade6a6741df8c287ce88ed61ed9e2cf74f5783dbabc89422171581ae26af3a46f5cfca9ac20c606b21da6ebca807a4aacdbc7617255983cde7a6f42559c89ff1a0eabbc65227312ca79e6c18f985d7c233a0e2ccc1e98dab6c1e99d7ba5)).1
private def s22 : State := .power 109772091 194506308 19 1 3
private def z22 : Certificate := (decode 4096 (inflate 155 0x3c783c0cb8c78199d2ac074a41f850606019eaaeb784b3c0cf1babc5c1220c44d0cf7ceca262561e3c5030ce3c218f457a7499fc0a5c869a68991e2c7132c37ae81e902783df747d2906061bc0d6e8c034238a309cfef930883462500caac6e2aaa82c9d5eb795da721cb90c4e08571bbb9983140c338f0863d15e92c7862ef801cc7597335185638f9c57a3f2fc0a5c869a5ca1865de1ed9e2e9a609942b89ef1be5ec7132dd39e72e2db3fedf0)).1
private def s23 : State := .scan 109772091 194506308 17 4
private def z23 : Certificate := (decode 4096 (inflate 102 0x1f5f63c33470156690070fd03c578300f061ee83630f0f33a920af58806f2d0fadb679e5c1228580181418e47a0aad53e258e8c9f4374e6f82170bebb8346e974661b56045723bbb5f520c51cac0301c56cbf861bb9df2e4fadd9e036b3d5181977959ebf41819d7a5b6a98dbccf2db54dfa5)).1
private def s24 : State := .scan 27113706477 50592897600 31 3
private def z24 : Certificate := (decode 4096 (inflate 56 0x65bea65878507b55b920cf5883bf550b343aff7e9ee0aebbc3dc090176c3fa066807aed77c0906cf30bae2ccf1ba7954c36cba99e6747c599e3d98a799fa5)).1
private def s25 : State := .power 1427037183 2529644880 19 1 3
private def z25 : Certificate := (decode 4096 (inflate 92 0x3a787ae067f22d31e6ecaff26176bab9433679818eab61cad80c18fa35d509581835f1eabacf1b002c18e1d1e57e90c2e067f219f072db18611403001bd24503fcec3c78a0619c78431e8af4e94a73f15b72fa6b5fefb1a1f02384cbf40ca023031312dea0b7f0)).1
private def s26 : State := .scan 18551483379 32886446316 17 4
private def z26 : Certificate := (decode 4096 (inflate 116 0x1ef98cf0c8c80cf4b29ada26cc78fc08b03e76b8d9fc8a96295603c4c37ef6e5600e2ad896303d3a0df8180d1556bbe0e6094c595867b8959e6c75e41a6cbd9ac22fa5fa1c5ff25aa181ac0318f95b8256c3159e00c9b2ee6a0384590c932e044cb943b044ab6bbacc5cc28d9d30db6deba477b99489a1eaeb175c95563c01e34dfa5)).1
private def s27 : State := .power 11042163 19131768 19 1 3
private def z27 : Certificate := (decode 4096 (inflate 67 0x1e5c030a8a4ef0b36dcb93c0f69e64ac374f70be7f74795a266741f223ce9b596578f58f965c6c63db795ba47aaf0de0c7a95d1ebba52a9a3896a98c7aef2b23d76336f1e95ba47aaf3ef65)).1
private def s28 : State := .power 187716771 326302932 19 1 3
private def z28 : Certificate := (decode 4096 (inflate 81 0x1e3c65226f37768d54b08ab79571659b05e35918bb67748ad15d9ebb0799a2cc7560f536d59895830f146443e20f2afda861e8b2ac60f36aaf354553a4ddcebd2db54b6cf0f3d4ae4f5d865c7512b13d7606ad26daa5976bb3ef65)).1
private def s29 : State := .scan 649539 1062876 13 5
private def z29 : Certificate := (decode 4096 (inflate 87 0xd9f5a36bf4c2bcc730e1d1a0cbaae8076ef820c60fcd1f406b7c18181128aaa97a7dc6cc4cc001baacf4ad75801bd575843d7b6c7ac994ef543bedea67f343a3cb23eb65d4c756cef6cbd4f589ab1ffa1f8315e41de167c26f2acfaeba8198ac55)).1
private def s30 : State := .scan 45791849961 89058380040 41 2
private def z30 : Certificate := (decode 4096 (inflate 105 0x1d1e28c273fbe4c220d1894032ab1ba5c840371eb9600f9e4341bca98c2863fb69b8428672e81411e185065efb7027ad12d5e2850de8abb9a87af879700f31de481ab19f913c542948079eba045c4faee714ba33067703745750733a0b7a49d8ac53d639807d2b346088500b2e361cb562ec7aa3e0102)).1
private def s31 : State := .scan 48949908579 94995605376 37 2
private def z31 : Certificate := (decode 4096 (inflate 118 0xf060b800183e0836021a18a65f80728ca861815e9a75d087fd1033f25e67bb98dd09cc5e0c609ff1a6904348fd7678184600c37ba346596de84e62f76823430a30df41bcb022b8df3201cc1e2db086f5ccd72b066d61d223d515995d404a73f763a4cabec367d4079778116687b33030e2cb7478f226580c4c4b0f3a89583ccf2cbbe0102)).1
private def s32 : State := .scan 1579029309 2968612668 41 3
private def z32 : Certificate := (decode 4096 (inflate 76 0xb141ab14f5683dba8061c1a5aaddb8307abd9d31a250885c5606d0aea0e1b1b901757ced71b3e78cf839da850a61d91307b3db586eb780aac07ba66cad86db971638b2d566dcc01860c7cac6397181ea61763795777)).1
private def s33 : State := .scan 1579029309 2968612668 31 3
private def z33 : Certificate := (decode 4096 (inflate 137 0x1763cd81365785ed63c186439746a9c10badf5d87b299f8adb97d351818502860656d595e33c0606c17b985f4b173a336b0e9106062eaa2abd9edd5e0c231b046baae82395b02cfa086ff16f0959b0c193e86c718d2081159cf7f67d4078074f0f0c037a2ab19f91185070f18eb353a4c743a7b167807e7163350c5237b757be68ac87775a67fef3be5f75eb47c95628fa540586d9b8958fa55)).1
private def s34 : State := .scan 26843498253 50631338282 37 3
private def z34 : Certificate := (decode 4096 (inflate 119 0x3dd563c184be0ddd8a00c07a8823f73c8cbdcccc67a82afbc678a0f6ab7035733ee595f887adcba9a8f2290e6037ae80395b0e0d2d5fd66151e5662960f5aa158f6c3dc436b9035693f2d958a0c73464991e0613ff79ddba8141c2a5aac0671a00601baaf18de3c18fbf4f704b1e03030a3676b0184796f015663a7e3193160f67b97181eb26)).1
private def s35 : State := .scan 26843498253 50631338282 29 3
private def z35 : Certificate := (decode 4096 (inflate 160 0x1b3cb23e76bbfb3dd8a00ed50e914960ab44fdca1d8f8c55789db821bcfced700c321cb908c675056b4b030c3876fa0cde82ae3c7b886c718cf59a366852330e06355e9a2668510f8dabf0629901b3f4d2c6c11b3a60486269ea2af2b2f75e9687cedbac3d007fd1182450b00302831cf2c10ea3f5d87b7d06eec501f07822766ee391def83342b85ddd67e3e0a4b2439cacc152f1759892c185622377811b26595f887b3b7ad85c4b14bae2b2ec5707aec3e55)).1
private def s36 : State := .power 92884077 164922926 17 1 3
private def z36 : Certificate := (decode 4096 (inflate 125 0x14a47879e6c1478630ca377305dfd10db62875a8016062ec0c1eeb5004181a2cb00cbaaaf095baf5c0f74787ab5073c0ff44183787a0c18e6da7f0d4c2ed40d4c99cbc631f82218180383462ab2d9200502830648100614f7babd54ef6fc5fea79b0dbce1b5d291f60dac3a4564fb27d7733ac44738e896422171584b0ff0c3bc0c00c03f09c05f377d386d765)).1
private def s37 : State := .scan 1764797463 3298458520 31 3
private def z37 : Certificate := (decode 4096 (inflate 128 0x8855adbab92dcdb7acf31818c1ea7ab0f10dffc8208cd9bf983d4940598cf0565575c7b886f1a68e99bb86eb6f01b3ff0c99ba1a97b5bec08f932604fe21149b40dc12c67cf18e874f3de48039598e1bae2cd85811bae7ae3e5679ea0b18b3c44cb2e386c6e405db09bc3dc380aac6f91e2fb5af9733a3e792e2b0bd760f3344cac7b604c6d8f0879987b3b67998f300)).1
private def s38 : State := .power 92884077 164922926 19 1 3
private def z38 : Certificate := (decode 4096 (inflate 125 0x3c785c0192555bbcec063c33c0df284ab20cc7f719e12acc707af81e1e1838c552cbaa06b39719d0e8f06501375201c222f7abd01a2110b318c01c984472300300a0500c08c832106030e04315596c164fd37b3fcec3c0f72e8c0c9455b3905746c831dab6c223d05755757830ac71f38af47e5e1529e0c1cb943ec7a68e6618dd4f33ad1bcdaa587b4c7edf0)).1
private def s39 : State := .power 92884077 164922926 23 1 3
private def z39 : Certificate := (decode 4096 (inflate 73 0x143db3b80c30e072180064c608b5a118e0d58a7ab41f9679b1e12cf31d9fd85bb0bc51f63901cb3c9e1eba96f0158dd5e6d52db795716561ef533ca4619577f846b916ee66b826ccd9dab0f06f3d335d5e7)).1
private def s40 : State := .power 92884077 164922926 29 1 3
private def z40 : Certificate := (decode 4096 (inflate 29 0x6f2b6f07a581edb078f7b61eb118858b9d7aea59b54b18b7a965dfc27baa95aeb)).1
private def s41 : State := .scan 20527381017 38804008446 31 3
private def z41 : Certificate := (decode 4096 (inflate 92 0x33ab3e76f0c3795a43966f50618b6f403d09e63bdbabc87507b55b920ce5660a978bacc49652e8cc175728c01861c59bd4578cac6eab1e64f24608cd8e9bde19e790d6aaaff65b05561bee41eddc8c3d6e5723dbabc8583ccf9df91e31c060cbb5d50956e62ef26)).1
private def s42 : State := .scan 1207493001 2155778247 29 4
private def z42 : Certificate := (decode 4096 (inflate 50 0x2f5bc0bb750283de29f23132c7cbea015e97f420c87977426780b006eab73e46936533ed019dc79d44ceb759cb8c0f54f3d662617531ed8f5)).1
private def s43 : State := .scan 1207493001 2155778247 17 4
private def z43 : Certificate := (decode 4096 (inflate 118 0x39f8e0f4d9727d6dd20f1e733ed1bc78c707b0c5879b051f64478183cc69020180de604b3ce07561ea495f678787ae061832f733318051b3be62bdba8146486d5558cc56132445bde300088e1ea8861bd155df33f2a95b9883612f4d5811700f446f1e3551d0c500c281b607a5b03d1bcf53642c0dd59ed841e0c60c0cce958069b79c6313)).1
private def s44 : State := .scan 15697409013 28036897420 19 4
private def z44 : Certificate := (decode 4096 (inflate 91 0xd9e067831a0c675806dae47bf80f843d8fc08e19e478f0ce83b56f046f797df50d5e2c3de03ca00db0ceee6342987165a4d4190831f9160306344e8e6094835df002b0c3ef74ecb02611f2b09eff0b6ac03c0f5d2982f5167ccae5313305453d6503fd47ba5)).1
private def s45 : State := .scan 2064884481 3616524163 19 4
private def z45 : Certificate := (decode 4096 (inflate 82 0xe9e06bbcaa563c1e01aeb0bb750283de29f23132b0c5ce8c0c6837e061e568aecf5d87d4edd4df94c18a5d1f71a6019b55a6ee63527ddf306bacf6d679c5962ef80162f5bc53b7500defa9ea3cc08c45992f730bb5d4ac631ea3d51)).1
private def s46 : State := .scan 17369322399 32677059744 31 3
private def z46 : Certificate := (decode 4096 (inflate 83 0xd870ef29581fa278446d370854430801c0b1832eaa2dcd73d267dee672fe3403bcb7776a777230f5b96d35dea050d1343ace5d023050830de558f3e36aaab051f043f1f9dae141dfaa859a187ac5c4f7c95581971fa9e6c7552b5cf26)).1
private def s47 : State := .power 1021724847 1815392208 17 1 3
private def z47 : Certificate := (decode 4096 (inflate 114 0x39faae8bc50762a8c092778be078786363acdf932ad408b5a10f3cd86fc9945e625ca1e6cc7ea06709ed4d31b057ab1a1180c1c4f786067a840a0cf4af07ed0070dfe2b28058a5c3f4b712b3c5192101b0c3cf03c6a7b23140bb1f8afbf8057a5725d087b3b81c1571e3a4a79e7a9d9b02533987c09013043480b33b81b86d765)).1
private def s48 : State := .scan 19412772093 36307844160 31 3
private def z48 : Certificate := (decode 4096 (inflate 95 0x32de0c1edc4b0f0df41bba6146ceee69bd623019b58731bf05753de20d41c3d0204f1a2379e118d8668b5430f3c5ce8c0c51db6ee63af2bfe45bdc4ac0f1f9bd761f2bdca009e79c7960375cd64f4c7f706dac2fd11ed8f2645dfdac3d752dd54c1759e966c7b63d4cf26)).1
private def s49 : State := .power 1021724847 1815392208 19 1 3
private def z49 : Certificate := (decode 4096 (inflate 106 0x78f17033f90c060af4ae877748b14ab060f4b2ea923bcecf033af0f60600c32806e9bf82ee606f2cf1b022b0320c63035f4ae2f5d87954b36cce95795f3a9f2ef7418f0ce83019ec07893d5d279dab6c21bd7335dac193e86c727f0f9a160bfa23054bc5d6624b31c1e3c46e4056dea322cc75bc7fedf0)).1
private def s50 : State := .scan 13282423011 23729769576 19 4
private def z50 : Certificate := (decode 4096 (inflate 72 0x78f2f9c8600dd56b3c480e2ad896183f261765d8e19e4f5f00c038aaea6a30e044cac0c879621e61765d8b1a1831818706f6adf680fa016062ea5607aaf096787800c18f9f285188b2c53d6503fd47ba5)).1
private def s51 : State := .power 78594219 129670872 13 1 4
private def z51 : Certificate := (decode 4096 (inflate 70 0xe9e1efe4cebd5e63a1d1a0c1bc3c7a81ab3e603876101f31fb35600df5587d7c1878032251657edc311efab00186f2f684f71667958061b6ba3d761e8f2c062bd3c511bcf52cbbcaa587a96d9565)).1
private def s52 : State := .power 78594219 129670872 17 1 4
private def z52 : Certificate := (decode 4096 (inflate 67 0xf5d75f6f0c27f10aa206846030479d32ba8a7a0369989d2846f2cbb6771e563dd54de3cba967c986eb8b36183544c7165618fd68f83aaddcc7419e99b3b6f0186eafd218db78d2b44cceab)).1
private def s53 : State := .scan 191062546389 359469977580 29 3
private def z53 : Certificate := (decode 4096 (inflate 93 0xfaff46171555bce5630635f4b29f5dc37778c5841ab8ac3de715da479b3cf0fe6faec0d949ce31f12c8cccc6f09560326cacaf19e030360cae466143c25f92c18507da53958c2b14f644b3b114b22050c319dab674accdc4ab6dd95b01831f5ecea33772c033b920)).1
private def s54 : State := .scan 213540493023 399411086200 29 3
private def z54 : Certificate := (decode 4096 (inflate 110 0x3cf173a181e552d97d771788d4cac1777467714d314ca2f18d8668ae07f459cc37140c3280580618fd40d759ee5d025e1e0f4b9f18061911c62ce6b06a0b0c1f022b09ddd1add862a85643fa2cfec2b9bd760386ff1580c18c7cb7a8304363720374dd0717f61ca6f3b5806225165585dba806f62154b08aadd5753)).1
private def s55 : State := .scan 864536409 1426468165 13 5
private def z55 : Certificate := (decode 4096 (inflate 81 0x1501e961ea861eced58f75ba783eaa56b9d1918033c036d74bdff611f2b99ddd69184b5c92c33e758f72552cd8e8c0c4fe2525599f71b3131b78070f33aa966d59320dad5a31b5bf563a99595ebb0f035d7165ba3eef1ffa3cdac55)).1
private def s56 : State := .power 221847093 380686754 19 1 3
private def z56 : Certificate := (decode 4096 (inflate 57 0x367ce6eee37747987b6f7434c11e591f71a5943af4de7b3d479601818af4b43e76ba9581b678f4ac4f5d830de5ed0bdd7a5ad0c5962efa81e95da4ee0f5dbf0)).1
private def s57 : State := .power 59049 88573 13 2 5
private def z57 : Certificate := (decode 4096 (inflate 65 0x1759e9bcac3db59e6c75ebae2db655835ce836db5a26bd333dd64acb7add5ae740379c36b2dfaa0c3031f6de6eed1c0599f259b65d67a8f2cdabe63d9ea3cb759b0dbcb33dc5b6cab)).1
private def s58 : State := .scan 59049 88573 11 6
private def z58 : Certificate := (decode 4096 (inflate 80 0xbbc7ae14f2aa22f780add5cbf6c9fd66fd77994ad8b6f568ac7953be9687f5607df6f93f89deebd4a954ac787f37ab46f1e994ae7e67b0ebec38ab85ef3131b57e8f75bab5e6ca5ba7966c78f99d1e7b8b33c3caadb2f52a65)).1
private def s59 : State := .scan 59049 88573 9 6
private def z59 : Certificate := (decode 4096 (inflate 1 0x7d)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s59.Closed := by
  have h0 :=
    checkCertificate_sound z0 s0 [] True.intro (by decide +kernel)
  have h1 :=
    checkCertificate_sound z1 s1 [s0] ⟨h0,True.intro⟩ (by decide +kernel)
  have h2 :=
    checkCertificate_sound z2 s2 [s1] ⟨h1,True.intro⟩ (by decide +kernel)
  have h3 :=
    checkCertificate_sound z3 s3 [] True.intro (by decide +kernel)
  have h4 :=
    checkCertificate_sound z4 s4 [] True.intro (by decide +kernel)
  have h5 :=
    checkCertificate_sound z5 s5 [] True.intro (by decide +kernel)
  have h6 :=
    checkCertificate_sound z6 s6 [s5] ⟨h5,True.intro⟩ (by decide +kernel)
  have h7 :=
    checkCertificate_sound z7 s7 [] True.intro (by decide +kernel)
  have h8 :=
    checkCertificate_sound z8 s8 [] True.intro (by decide +kernel)
  have h9 :=
    checkCertificate_sound z9 s9 [] True.intro (by decide +kernel)
  have h10 :=
    checkCertificate_sound z10 s10 [s9,s8,s7] ⟨h9,⟨h8,⟨h7,True.intro⟩⟩⟩ (by decide +kernel)
  have h11 :=
    checkCertificate_sound z11 s11 [] True.intro (by decide +kernel)
  have h12 :=
    checkCertificate_sound z12 s12 [s4,s3,s2,s10,s6,s11] ⟨h4,⟨h3,⟨h2,⟨h10,⟨h6,⟨h11,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h13 :=
    checkCertificate_sound z13 s13 [] True.intro (by decide +kernel)
  have h14 :=
    checkCertificate_sound z14 s14 [] True.intro (by decide +kernel)
  have h15 :=
    checkCertificate_sound z15 s15 [s14,s13] ⟨h14,⟨h13,True.intro⟩⟩ (by decide +kernel)
  have h16 :=
    checkCertificate_sound z16 s16 [] True.intro (by decide +kernel)
  have h17 :=
    checkCertificate_sound z17 s17 [] True.intro (by decide +kernel)
  have h18 :=
    checkCertificate_sound z18 s18 [s15,s16,s17] ⟨h15,⟨h16,⟨h17,True.intro⟩⟩⟩ (by decide +kernel)
  have h19 :=
    checkCertificate_sound z19 s19 [] True.intro (by decide +kernel)
  have h20 :=
    checkCertificate_sound z20 s20 [] True.intro (by decide +kernel)
  have h21 :=
    checkCertificate_sound z21 s21 [] True.intro (by decide +kernel)
  have h22 :=
    checkCertificate_sound z22 s22 [s21] ⟨h21,True.intro⟩ (by decide +kernel)
  have h23 :=
    checkCertificate_sound z23 s23 [s22,s19,s20] ⟨h22,⟨h19,⟨h20,True.intro⟩⟩⟩ (by decide +kernel)
  have h24 :=
    checkCertificate_sound z24 s24 [] True.intro (by decide +kernel)
  have h25 :=
    checkCertificate_sound z25 s25 [s24] ⟨h24,True.intro⟩ (by decide +kernel)
  have h26 :=
    checkCertificate_sound z26 s26 [] True.intro (by decide +kernel)
  have h27 :=
    checkCertificate_sound z27 s27 [] True.intro (by decide +kernel)
  have h28 :=
    checkCertificate_sound z28 s28 [] True.intro (by decide +kernel)
  have h29 :=
    checkCertificate_sound z29 s29 [s27,s28,s18,s12,s23,s25,s26] ⟨h27,⟨h28,⟨h18,⟨h12,⟨h23,⟨h25,⟨h26,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h30 :=
    checkCertificate_sound z30 s30 [] True.intro (by decide +kernel)
  have h31 :=
    checkCertificate_sound z31 s31 [] True.intro (by decide +kernel)
  have h32 :=
    checkCertificate_sound z32 s32 [] True.intro (by decide +kernel)
  have h33 :=
    checkCertificate_sound z33 s33 [s32,s31] ⟨h32,⟨h31,True.intro⟩⟩ (by decide +kernel)
  have h34 :=
    checkCertificate_sound z34 s34 [] True.intro (by decide +kernel)
  have h35 :=
    checkCertificate_sound z35 s35 [s34] ⟨h34,True.intro⟩ (by decide +kernel)
  have h36 :=
    checkCertificate_sound z36 s36 [s33,s30,s35] ⟨h33,⟨h30,⟨h35,True.intro⟩⟩⟩ (by decide +kernel)
  have h37 :=
    checkCertificate_sound z37 s37 [] True.intro (by decide +kernel)
  have h38 :=
    checkCertificate_sound z38 s38 [s37] ⟨h37,True.intro⟩ (by decide +kernel)
  have h39 :=
    checkCertificate_sound z39 s39 [] True.intro (by decide +kernel)
  have h40 :=
    checkCertificate_sound z40 s40 [] True.intro (by decide +kernel)
  have h41 :=
    checkCertificate_sound z41 s41 [] True.intro (by decide +kernel)
  have h42 :=
    checkCertificate_sound z42 s42 [] True.intro (by decide +kernel)
  have h43 :=
    checkCertificate_sound z43 s43 [s42,s41] ⟨h42,⟨h41,True.intro⟩⟩ (by decide +kernel)
  have h44 :=
    checkCertificate_sound z44 s44 [] True.intro (by decide +kernel)
  have h45 :=
    checkCertificate_sound z45 s45 [] True.intro (by decide +kernel)
  have h46 :=
    checkCertificate_sound z46 s46 [] True.intro (by decide +kernel)
  have h47 :=
    checkCertificate_sound z47 s47 [s46] ⟨h46,True.intro⟩ (by decide +kernel)
  have h48 :=
    checkCertificate_sound z48 s48 [] True.intro (by decide +kernel)
  have h49 :=
    checkCertificate_sound z49 s49 [s48] ⟨h48,True.intro⟩ (by decide +kernel)
  have h50 :=
    checkCertificate_sound z50 s50 [] True.intro (by decide +kernel)
  have h51 :=
    checkCertificate_sound z51 s51 [s49,s47,s50] ⟨h49,⟨h47,⟨h50,True.intro⟩⟩⟩ (by decide +kernel)
  have h52 :=
    checkCertificate_sound z52 s52 [] True.intro (by decide +kernel)
  have h53 :=
    checkCertificate_sound z53 s53 [] True.intro (by decide +kernel)
  have h54 :=
    checkCertificate_sound z54 s54 [] True.intro (by decide +kernel)
  have h55 :=
    checkCertificate_sound z55 s55 [s54,s53] ⟨h54,⟨h53,True.intro⟩⟩ (by decide +kernel)
  have h56 :=
    checkCertificate_sound z56 s56 [] True.intro (by decide +kernel)
  have h57 :=
    checkCertificate_sound z57 s57 [] True.intro (by decide +kernel)
  have h58 :=
    checkCertificate_sound z58 s58 [s56,s57,s29,s45,s40,s39,s38,s36,s43,s44,s52,s51,s55] ⟨h56,⟨h57,⟨h29,⟨h45,⟨h40,⟨h39,⟨h38,⟨h36,⟨h43,⟨h44,⟨h52,⟨h51,⟨h55,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h59 :=
    checkCertificate_sound z59 s59 [s58] ⟨h58,True.intro⟩ (by decide +kernel)
  exact h59

private theorem close0 : (State.scan 59049 88573 9 6).Closed := allRoots

end OddWeirdTenEightPrimeCertificateArithmetic

private theorem sameNumbers {oldN : List (ℕ×ℕ) → ℕ}
    (step : ∀ x xs, oldN (x::xs) = x.1^x.2*oldN xs) (empty : oldN [] = 1)
    (xs : List (ℕ×ℕ)) : oldN xs = OddWeirdTenEightPrimeCertificateCoordinates.number xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih => rw [step,OddWeirdTenEightPrimeCertificateCoordinates.number_cons,ih]

private theorem sameDivisorSums {oldS : List (ℕ×ℕ) → ℕ}
    (appendEq : ∀ xs ys, oldS (xs++ys) = oldS xs * oldS ys) (empty : oldS [] = 1)
    (one : ∀ x, oldS [x] = OddWeirdTenEightPrimeCertificateCoordinates.divisorSum [x])
    (xs : List (ℕ×ℕ)) : oldS xs = OddWeirdTenEightPrimeCertificateCoordinates.divisorSum xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih =>
    calc
      oldS (x::xs) = oldS [x]*oldS xs := appendEq [x] xs
      _ = OddWeirdTenEightPrimeCertificateCoordinates.divisorSum [x] *
          OddWeirdTenEightPrimeCertificateCoordinates.divisorSum xs := by rw [one,ih]
      _ = _ := (OddWeirdTenEightPrimeCertificateCoordinates.divisorSum_append [x] xs).symm

private theorem sameTerminalSums {oldS : ℕ → ℕ → ℕ}
    (step : ∀ p e, oldS p (e+1) = p*oldS p e+1) (empty : ∀ p, oldS p 0 = 1)
    (p e : ℕ) : oldS p e = OddWeirdTenEightPrimeCertificateTerminal.powerSum p e := by
  induction e with
  | zero => exact empty p
  | succ e ih => rw [step,OddWeirdTenEightPrimeCertificateTerminal.powerSum_succ_mul,ih]

private theorem transport (h : (OddWeirdTenEightPrimeCertificateArithmetic.State.scan 59049 88573 9 6).Closed) : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  change OddWeirdTenEightPrimeCertificateArithmetic.Search 59049 88573 9 6 at h
  intro xs hlen q e hexp fits candidate
  have localFits : OddWeirdTenEightPrimeCertificateCoordinates.TailFits 9 (xs ++ [(q,e)]) := by
    generalize hp : (9:ℕ) = p at fits ⊢
    generalize ht : xs ++ [(q,e)] = factors at fits ⊢
    clear hp ht
    induction factors generalizing p with
    | nil => trivial
    | cons head rest ih =>
      rcases head with ⟨r,k⟩
      rcases fits with ⟨lower,large,prime,odd,pos,tail⟩
      exact ⟨lower,large,prime,odd,pos,ih _ tail⟩
  have numberEq := sameNumbers OddWeirdTenEightPrimeSplitCoordinates.number_cons (by rfl) xs
  have divisorEq := sameDivisorSums OddWeirdTenEightPrimeSplitCoordinates.divisorSum_append (by rfl) (by
    rintro ⟨p,a⟩
    exact congrArg (fun s : ℕ => s*1) ((OddWeirdTenEightPrimeSplitCoordinates.powerSum_eq_sum p a).trans
      (OddWeirdTenEightPrimeCertificateCoordinates.powerSum_eq_sum p a).symm)) xs
  have terminalEq := sameTerminalSums OddWeirdTenEightPrimeSplitTerminal.powerSum_succ_mul (by intro p; rfl) q e
  have threeSum := (OddWeirdTenEightPrimeSplitCoordinates.powerSum_eq_sum 3 10).trans
    (show (∑ i∈Finset.range (10+1), (3:ℕ)^i) = 88573 by decide +kernel)
  obtain ⟨lo,deficient,primeEq,size,positive,small⟩ := candidate
  simp only [numberEq,divisorEq,terminalEq,threeSum,(by decide : (3:ℕ)^10=59049)]
    at lo deficient primeEq size positive small
  exact h xs hlen q e hexp localFits ⟨lo,deficient,primeEq,size,positive,small⟩

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  exact transport OddWeirdTenEightPrimeCertificateArithmetic.close0
