import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
This finite certificate rules out unrepresented positive excess below 147.
The rule uses exact proper-prefix residues and the divisor sum, with each
remaining arithmetic branch checked by the kernel.

Research by Maurizio Parton with Codex. Uses the coordinate lemmas from
#15985 and the arithmetic criterion of the direct ancestors.
-/

namespace OddWeirdFourNoFiveCertificateCoordinates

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


end OddWeirdFourNoFiveCertificateCoordinates

namespace OddWeirdFourNoFiveCertificateCoordinates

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

end OddWeirdFourNoFiveCertificateCoordinates


/-
Exception classification for the valuation-15 odd primitive-abundant slice.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The sound search calculus is adapted from the verified OddWeirdFourNoFiveCertificateCoordinates.Core
module (itself extending H4, PR #149992). Here the rejected predicate excludes
the listed cofactor values, and a new terminal rule recognizes those values.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdFourNoFiveCertificateCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdFourNoFiveCertificateCoordinates

namespace OddWeirdFourNoFiveCertificateCoordinates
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

end OddWeirdFourNoFiveCertificateCoordinates

namespace OddWeirdFourNoFiveCertificateCoordinates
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

end OddWeirdFourNoFiveCertificateCoordinates






namespace OddWeirdFourNoFiveCertificateIntervals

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


end OddWeirdFourNoFiveCertificateIntervals

namespace OddWeirdFourNoFiveCertificateResidues

open OddWeirdFourNoFiveCertificateIntervals Finset

private def prefixDivisors (n : ℕ) : List ℕ :=
  (List.range 147).filter (fun d => decide (0<d ∧ d∣n))

private def closed (n s : ℕ) : Bool :=
  let g := n.gcd s
  let bits := subsetBits (prefixDivisors n)
  decide (74≤g) || (decide (3<g) && (List.range (146/g+1)).all fun k => bits.testBit (g*k))

private theorem singleDivisor {b g E : ℕ} (bPos : 0<b) (hi : E<147) (pos : 0<E)
    (large : 74≤g) (base : g∣b) (excess : g∣E) : ∃ S⊆b.divisors,∑ d∈S,d=E := by
  obtain ⟨k,eq⟩ := excess
  have one : k=1 := by
    by_contra! h
    have two : 2≤k := by
      by_contra! lt
      have zero : k=0 := by omega
      simp [zero] at eq
      omega
    have bigger := Nat.mul_le_mul large two
    omega
  refine ⟨{g},?_,by simpa [one] using eq.symm⟩
  exact Finset.singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨base,bPos.ne'⟩)

theorem closed_sound {n s b E : ℕ} (checked : closed n s=true) (prefixDivides : n∣b) (bPos : 0<b)
    (pos : 0<E) (small : E<147) (divides : n.gcd s∣E) : ∃ S⊆b.divisors,∑ d∈S,d=E := by
  let g := n.gcd s
  have base : g∣b := (Nat.gcd_dvd_left _ _).trans prefixDivides
  simp only [closed,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at checked
  rcases checked with large | ⟨gPos,table⟩
  · exact singleDivisor bPos small pos large base divides
  · change (List.range (146/g+1)).all (fun k => (subsetBits (prefixDivisors n)).testBit (g*k)) = true at table
    obtain ⟨k,rfl⟩ := divides
    have kBound : k≤146/g := (Nat.le_div_iff_mul_le (by omega : 0<g)).mpr (by
      change g*k<147 at small
      rw [Nat.mul_comm]
      omega)
    have inRange : k ∈ List.range (146/g+1) := List.mem_range.mpr (Nat.lt_succ_of_le kBound)
    have hit := List.all_eq_true.mp table k inRange
    obtain ⟨S,sub,total⟩ := represented_of_testBit (List.nodup_range.filter _) hit
    refine ⟨S,?_,total⟩
    intro d mem
    have recorded : d∈prefixDivisors n := List.mem_toFinset.mp (sub mem)
    have dvd : d∣n := (decide_eq_true_eq.mp (List.mem_filter.mp recorded).2).2
    exact Nat.mem_divisors.mpr ⟨dvd.trans prefixDivides,bPos.ne'⟩

end OddWeirdFourNoFiveCertificateResidues


namespace OddWeirdFourNoFiveCertificateTerminal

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

end OddWeirdFourNoFiveCertificateTerminal

namespace OddWeirdFourNoFiveCertificateArithmetic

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

end OddWeirdFourNoFiveCertificateArithmetic

namespace OddWeirdFourNoFiveCertificateFloors

open OddWeirdFourNoFiveCertificateCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdFourNoFiveCertificateArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdFourNoFiveCertificateArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdFourNoFiveCertificateFloors

namespace OddWeirdFourNoFiveCertificateFloors

open OddWeirdFourNoFiveCertificateCoordinates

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

end OddWeirdFourNoFiveCertificateFloors

namespace OddWeirdFourNoFiveCertificateFloors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdFourNoFiveCertificateArithmetic.primeTest p = true := by
  change (if OddWeirdFourNoFiveCertificateArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdFourNoFiveCertificateArithmetic.primeTest p = true
  by_cases test : OddWeirdFourNoFiveCertificateArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdFourNoFiveCertificateArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdFourNoFiveCertificateArithmetic.primeTest_true]
  · exact OddWeirdFourNoFiveCertificateArithmetic.primeTest_true p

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

end OddWeirdFourNoFiveCertificateFloors

namespace OddWeirdFourNoFiveCertificateArithmetic

open OddWeirdFourNoFiveCertificateCoordinates OddWeirdFourNoFiveCertificateFloors Finset

private def Candidate (b s q e : ℕ) : Prop :=
  (¬ ∃ S⊆b.divisors,∑ d∈S,d = s*OddWeirdFourNoFiveCertificateTerminal.powerSum q e-2*(b*q^e)) ∧
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdFourNoFiveCertificateTerminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdFourNoFiveCertificateTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdFourNoFiveCertificateTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdFourNoFiveCertificateTerminal.powerSum q e := by
  rw [divisorSum_append,samePowerSum]
  simp [divisorSum]

theorem close_size {n s p r : ℕ} (bound : 10^21 ≤ n*minimum p (r+1)) :
    Search n s p r := by
  intro xs count q e repeated fits candidate
  have size := minimum_le fits (last_repeated xs repeated)
  simp only [List.length_append,List.length_singleton,count,totalNumber] at size
  have total := bound.trans (Nat.mul_le_mul_left n size)
  have actual := candidate.2.2.2.2.1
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
  exact (not_le_of_gt candidate.2.2.1) le

private theorem close_common {a b n s p r : ℕ} (check : OddWeirdFourNoFiveCertificateResidues.closed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*OddWeirdFourNoFiveCertificateTerminal.powerSum q e
  have lt : twice<total := candidate.2.2.2.2.2.1
  have cap : total<twice+147 := candidate.2.2.2.2.2.2
  have basePos : 0<base := by have := candidate.2.2.1; omega
  have intoBase : a∣base := first.trans (dvd_mul_right _ _)
  have gNum : g∣base := (Nat.gcd_dvd_left _ _).trans intoBase
  have gSum : g∣sigma := (Nat.gcd_dvd_right _ _).trans (second.trans (dvd_mul_right _ _))
  have gTwice : g∣twice := dvd_mul_of_dvd_right (gNum.trans (dvd_mul_right _ _)) _
  have gTotal : g∣total := gSum.trans (dvd_mul_right _ _)
  have positive : 0<total-twice := by omega
  have small : total-twice<147 := by omega
  exact candidate.1 (OddWeirdFourNoFiveCertificateResidues.closed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

private theorem close_gcd {n s p r : ℕ} (check : OddWeirdFourNoFiveCertificateResidues.closed n s=true) : Search n s p r :=
  close_common check (dvd_refl _) (dvd_refl _)

private theorem close_power_gcd {n s p e r : ℕ} (check : OddWeirdFourNoFiveCertificateResidues.closed n s=true) : Power n s p e r := by
  intro a _
  exact close_common check (dvd_mul_right _ _) (dvd_mul_right _ _)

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
    have absurd := candidate.2.2.1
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
  have actual := candidate.2.2.2.2.2.1
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdFourNoFiveCertificateTerminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdFourNoFiveCertificateTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdFourNoFiveCertificateTerminal.checkTerminal_sound check current.2.1 current.2.2.1.le
    current.2.2.2.1 lower repeated current.2.2.2.2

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
  OddWeirdFourNoFiveCertificateResidues.closed n s || OddWeirdFourNoFiveCertificateTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdFourNoFiveCertificateTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdFourNoFiveCertificateTerminal.lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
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
      OddWeirdFourNoFiveCertificateResidues.closed n s || decide (10^21 ≤ n*cachedMinimum p (r+1)) || decide (2*n ≤ s) ||
      decide (1<p ∧ s*cachedNumerator p (r+1) ≤ 2*n*cachedDenominator p (r+1))
  | .power n s p e r =>
      OddWeirdFourNoFiveCertificateResidues.closed n s || decide (0<p ∧ 10^21 ≤ (n*p^e)*cachedMinimum (p+2) (r+1)) ||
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

end OddWeirdFourNoFiveCertificateArithmetic


namespace OddWeirdFourNoFiveCertificateArithmetic

open OddWeirdFourNoFiveCertificateCoordinates OddWeirdFourNoFiveCertificateFloors ArithmeticFunction Finset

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

theorem prefixTinyImpossible {b q e v : ℕ} {allowed : ℕ → Prop}
    (branches : ∀ r : ℕ, 4≤r → r≤11 → allowed (r+2) → Search (3^v) (powerSum 3 v) 7 r)
    (value : b.factorization 3=v) (lower : 3≤v) (noFive : ¬ 5 ∣ b)
    (base : 1 < b) (prime : q.Prime) (coprime : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q) (repeatPower : 2 ≤ e)
    (odd : Odd (b*q^e)) (many : 5 < (b*q^e).primeFactors.card)
    (count : allowed (b*q^e).primeFactors.card)
    (smallDeficiency : 0 < (b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ))
    (primeEq : (q : ℤ) = 2*(∑ d ∈ b.properDivisors, (d : ℤ))/
      ((b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ))+2)
    (bound : b*q^e < 10^21)
    (excessPositive : 0 < (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ))
    (noSubset : ¬∃ S⊆b.divisors,∑ d∈S,(d:ℤ)=(sigma 1 (b*q^e):ℤ)-2*((b*q^e:ℕ):ℤ))
    (excessSmall : (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ) < 147) : False := by
  have bPos : 0 < b := by omega
  have three : 3 ∣ b := (Nat.prime_three.dvd_iff_one_le_factorization bPos.ne').mpr (by omega)
  obtain ⟨ys,coords,slotsLo,fits,_⟩ := noFiveBase three noFive prime largest repeatPower odd many
  have numCoordinates : number (primeCoordinates b) = b := primeCoordinates_prod bPos.ne'
  have num : 3^v*number ys=b := by
    simpa only [coords,number_cons,value] using numCoordinates
  have cardinal : (b*q^e).primeFactors.card = b.primeFactors.card+1 := by
    rw [Nat.primeFactors_mul bPos.ne' (pow_ne_zero _ prime.ne_zero),
      Nat.primeFactors_prime_pow (by omega : e≠0) prime,Finset.union_singleton]
    exact Finset.card_insert_of_notMem fun mem => (Nat.lt_irrefl _) (largest q mem)
  have exactCount : (b*q^e).primeFactors.card=ys.length+2 := by
    have baseCard := primeCoordinates_length b
    rw [coords,List.length_cons] at baseCard
    omega
  have allowedHere : allowed (ys.length+2) := exactCount ▸ count
  have slotsHi : ys.length ≤ 11 := by
    by_contra! above
    have right := minimum_le fits (last_repeated ys repeatPower)
    simp only [List.length_append,List.length_singleton,totalNumber] at right
    have minTail := (minimum_mono_length (p:=7) (by decide)) (show 13≤ys.length+1 by omega)
    have huge : 10^21≤3^3*minimum 7 13 := by decide +kernel
    have scale := Nat.pow_le_pow_right (by decide : 0 < 3) lower
    have final : 3^3*minimum 7 13≤b*q^e := by
      calc
        _ ≤ 3^v*(number ys*q^e) := Nat.mul_le_mul scale (minTail.trans right)
        _ = _ := by rw [← Nat.mul_assoc, num]
    exact bound.not_ge (huge.trans final)
  have isCoordinates : PrimeCoordinates (primeCoordinates b) :=
    ⟨fun _ mem => (primeCoordinates_prime_pos mem).1, primeCoordinates_pairwise b⟩
  have sumB : divisorSum (primeCoordinates b) = sigma 1 b := by
    rw [divisorSum_eq isCoordinates,numCoordinates,sigma_one_apply]
  rw [coords,divisorSum,List.map_cons,List.prod_cons] at sumB
  change powerSum 3 (b.factorization 3)*divisorSum ys = _ at sumB
  rw [value] at sumB
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdFourNoFiveCertificateTerminal.powerSum q e := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (coprime.pow_right _),sigma_one_apply_prime_pow prime,
      samePowerSum,powerSum_eq_sum]
  have partNat : sigma 1 b = (∑ d ∈ b.properDivisors,d)+b := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have part := congrArg (fun x : ℕ => (x:ℤ)) partNat
  push_cast at part
  have candidate : Candidate b (sigma 1 b) q e := by
    refine ⟨?_,?_,?_,?_,bound,?_,?_⟩
    · rintro ⟨S,sub,total⟩
      apply noSubset
      refine ⟨S,sub,?_⟩
      have order : 2*(b*q^e) ≤ sigma 1 (b*q^e) := by
        exact_mod_cast (show 2*((b*q^e:ℕ):ℤ)≤(sigma 1 (b*q^e):ℤ) by omega)
      rw [← Nat.cast_sum,total,← sumMul,Int.ofNat_sub order]
      push_cast <;> rfl
    · omega
    · exact_mod_cast (show (sigma 1 b : ℤ) < 2*(b:ℤ) by linarith)
    · convert primeEq using 2 <;> congr 1 <;> linarith
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdFourNoFiveCertificateTerminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdFourNoFiveCertificateTerminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  apply branches _ slotsLo slotsHi allowedHere ys rfl q e repeatPower fits
  simpa only [num,sumB] using candidate

end OddWeirdFourNoFiveCertificateArithmetic

namespace OddWeirdFourNoFiveCertificateArithmetic
open OddWeirdFourNoFiveCertificateCoordinates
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
  #[(0x5555,2), (0xaaaa,2), (0x55555555,4), (0xaaaaaaaa,4), (0x5555555555555555,8), (0xaaaaaaaaaaaaaaaa,8), (0xc18,2), (0x1830,2), (0x3060,2), (0x55555555555555555555555555555555,16), (0xc60,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16), (0x555555,3), (0x630,2), (0x1860,2), (0xaaaaaa,3)],
  #[(0x618,2), (0x6183,2), (0x3180,2), (0x1863,2), (0xc183,2), (0x3186,2), (0x618c,2), (0xc306,2), (0x18c,2), (0xc18c,2), (0xc603,2), (0x30c,2), (0xc618,2), (0xc063,2), (0x8630,2), (0x60c,2)],
  #[(0x5555555555,5), (0x1bd5,2), (0x183,2), (0xaaaaaaaaaa,5), (0xc060,2), (0xc181,2), (0x860c,2), (0x555555555555,6), (0x3063,2), (0x180c,2), (0xdea,2), (0x3183,2), (0xc030,2), (0xc3186,3), (0x55555555555555,7), (0x603,2)],
  #[(0xc3,2), (0xaaaaaaaaaaaa,6), (0x60c18,3), (0x61830,3), (0xc0c3,2), (0x6180,2), (0xaaaaaaaaaaaaaa,7), (0x618c3,3), (0x63018,3), (0xc180,2), (0x18630c,3), (0x180,2), (0xfdd8,2), (0xfbb0,2), (0xf555,2), (0xf55555,3)],
  #[(0xc60c,2), (0x5555555555555555555555555555555555555555555555555555555555555555,32), (0x30c618,3), (0x180c60,3), (0x618c30,3), (0x18630,3), (0x7aaa,2), (0xc186,2), (0xfeec,2), (0x3030,2), (0x30c18,3), (0x60c60,3), (0x7aaaaa,3), (0x6181,2), (0x60,2), (0xc31860,4)],
  #[(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,32), (0x7eec,2), (0x30c0,2), (0xeaaa,2), (0xd555,2), (0xf5555555,4), (0xaaaaaaaaaaaaaaaaab,9), (0x6f55,2), (0x186,2), (0x63060,3), (0xc1860c,3), (0xc318,2), (0x6183030c,4), (0xf555555555,5), (0x1860c0,3), (0x60c3060,4)],
  #[(0xdeaa,2), (0x555555555555555555555555555555555555555555555555,24), (0xbd55,2), (0xc1831830,4), (0x181,2), (0xf760,2), (0x7f76,2), (0xfbb3,2), (0xd55555,3), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,24), (0x79ef,2), (0xf3de,2), (0xc6031830,4), (0x618303,3), (0xbd5555,3), (0x7aaaaaaa,4)],
  #[(0xf55555555555,6), (0x555555555555555556,9), (0x183063,3), (0x7aaaaaaaaa,5), (0xc18630,3), (0x3c78,2), (0x6f5555,3), (0xc1830c18,4), (0xc180,3), (0xc3060,3), (0x180c18,3), (0xcf1e,2), (0xeaaaaa,3), (0xc018630c,4), (0xc3030,3), (0xc300,2)],
  #[(0x30603,3), (0x60c0c3,3), (0x79e3,2), (0xc18186,3), (0x318060,3), (0xe7bc,2), (0x7aaaaaaaaaaa,6), (0x3f76,2), (0xf79e,2), (0xd5555555,4), (0xc3060c60,4), (0xc1818630,4), (0xc18c063,4), (0xdeaaaa,3), (0x6f55555555,5), (0xc6031863,4)],
  #[(0xc60180,3), (0xc3063,3), (0xaaab,2), (0x18c3060,4), (0x18630c18,4), (0xc60c18,3), (0xc18c0630,4), (0x618030,3), (0xc61830,3), (0xbd555555,4), (0x78f0,2), (0x18030c,3), (0x5860,2), (0xc79e,2), (0x618c03,3), (0x618c3063,4)],
  #[(0xc0630c18,4), (0xc0c18,3), (0x3d55,2), (0x7bcf,2), (0xaaaaaaaaaaaaaaaaac,9), (0xf555555555555555,8), (0x18c063,3), (0x318630,3), (0xc030,3), (0xeaaaaaaaaa,5), (0x3180c618,4), (0x183060,3), (0x30c6183,4), (0xc18183,3), (0x618c30,4), (0x63018c,3)],
  #[(0xbd55555555,5), (0xd555555555,5), (0xc6030,3), (0x3fbb,2), (0xfdd9,2), (0x618c06,3), (0xc3180c,3), (0xf1ef,2), (0x3de0,2), (0x3180c018630c,6), (0xc3060618,4), (0xf5555555555555,7), (0x6300,2), (0xdeaaaaaa,4), (0x183060c60,5), (0xc0600c3186,5)],
  #[(0x8f1e,2), (0x18c306,3), (0xc183180c,4), (0x6f555555,4), (0xdeaaaaaaaa,5), (0xeaaaaaaa,4), (0xc18c1863,4), (0x37aa,2), (0x18630c0,4), (0xdd86,2), (0x3d5555,3), (0x306,2), (0xc18c06,3), (0x619e,2), (0x618180,3), (0xc1830630,4)],
  #[(0x63018c318,5), (0xc030c618,5), (0xbf76,2), (0x1bd555,3), (0xc31860c60,5), (0x30630618,4), (0xc30,2), (0x6018630,4), (0x7fbb,2), (0xc78f,2), (0x1860c0c3,4), (0x30603186,4), (0xc3060618c3,5), (0x7aaaaaaaaaaaaa,7), (0xc180c,3), (0xc31860c603,6)],
  #[(0xff76,2), (0x5618,2), (0x18030c618,5), (0x3018c,3), (0xc7bc,2), (0x618c30630,5), (0x3180c60c,4), (0x60c0630,4), (0xf766,2), (0xf1e3,2), (0x186060,3), (0xfdd860,3), (0x18030c6180,5), (0xaaaaaaaaaaaaaaaab0,9), (0x3060c18c1863,6), (0x183018c3060,6)],
  #[(0x1bd,2), (0x60c1860c,4), (0x318,2), (0xc060c1831830,6), (0x37aaaa,3), (0x3c7b,2), (0xc60300618c30,6), (0xc030c6183,5), (0x60c183183,5), (0xde3c,2), (0x37aaaaaaaa,5), (0xc60300618c3,6), (0x7aaaaaaaaaaaaaaa,8), (0xf1e1,2), (0x183060c60c,5), (0x78f7,2)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .scan 95823 177144 17 2
private def z0 : Certificate := (decode 4096 (inflate 83 0x48a0ec6954055a5f3b18ff2f7478f6186ab3879e385b5430acaf5d8c5de1e3de76aa6ab39e1bc79752bc3e761ba7b4478b386ef73e3c3ed62bc78b9e02f17b9bf04c780af0fadb679e5cf9243b753cf6319ed5e761baebd188572f5b13e)).1
private def s1 : State := .power 567 968 13 4 2
private def z1 : Certificate := (decode 4096 (inflate 126 0x63d71ca9c2f7aba65de19779e95c1f3b3d4b29e0c5d386eb77331ee8f1eb8d9f0c3d59c30c60cba95e1f3b0dd3da23c3ed62bc78ba956c76ea3310aa70bdcce9b7abbac0b3064ae158d55b5dba9977878f79d87bd7d07bcebc5cf993d59cf0c60cba95e1f3b18f04d52ba3d761bbdcf8f0fb58af36e552ba3d7619778f5d4ab43b753cf67b1bcf6d72f3b5d4ab)).1
private def s2 : State := .scan 567 968 17 3
private def z2 : Certificate := (decode 4096 (inflate 23 0x1d7aed758dd7abd5eaf4ccf75bb4dba8d768f5b2eb3d335de65)).1
private def s3 : State := .power 3969 6897 13 4 2
private def z3 : Certificate := (decode 4096 (inflate 105 0x36f3cee861b716d7cec679e2d63c9f95d5ebb0f061bcad0f9d8cebd75345ee63b51e95c1f3b5a8aa837731e02af3b99b103c78a0e55016ebdcc6cf3c3cd9f0c5dbb998f7478f5c6cfb7bd6cacf3db5546ee679e5d4b43eb653cf3b0345ee63b515c1ebb1ba79e6d52e0f9d96b7a9581ebb0f4fcf6bb)).1
private def s4 : State := .scan 4695327 8857200 19 2
private def z4 : Certificate := (decode 4096 (inflate 159 0x7a2b0af778b015ebbfa86f695837dbabd73a3cf175db878f6c1700f3100363a0dbd9af4dec3c783c6961286a45abeac171f64f16b078070af00f0f03cf363a1f819a79b1e6d0b5635dee6303af0f0f3ec9e07b850780d9f826f0f64104326cc7863033d4ac8777330de1ecd5acf7c45590dee633c3cd8e874f5aeba5a0faec6385c16f56e7d6c3c53c3c9f191f6b14f0f28cac4f9d8c78267c01c6ee6f68caaa377333114668bdcc63d73d88e0fb58b99ed3f)).1
private def s5 : State := .scan 793510263 1497544400 19 2
private def z5 : Certificate := (decode 4096 (inflate 110 0x2e0b1fdbcfad99d4a3b18ed060cf0fb4aedbedd4073f6b4fef5b6bfceb6306c5612b0edf6b75e1e1e7d93c0f70a0f01b3f04de0787a47055c87dbb268445863b03254704c361c4ee6c8da278f79d1e0f1ef0355bddba8306484ba3e766dcaa74b386ef73e3c4f58cf571bb99aef1e9787cecc43d4ac8f5d879ed3f)).1
private def s6 : State := .power 27783 48400 17 2 2
private def z6 : Certificate := (decode 4096 (inflate 109 0x197795536de0cba9647d6cbbc7a5647aec7af67b9beae988e71d589f3b0cf3aaa5627cecf363aa9647d6cbbc7aea5687cec1b76bb9bcf66f3b5cead5eb6deaee6f2ac628c19b54c967c1354b23e76b9d1f4664bdcde3c3cd4d92f733af1e6d52b23d763d7b7a1eeb67b9bc7a6d773787a5b3dadd7aeb579d8f4ab)).1
private def s7 : State := .power 27783 48400 19 1 2
private def z7 : Certificate := (decode 4096 (inflate 19 0x1e5d6336f37958f75badd563d76379bcac7badd6eab)).1
private def s8 : State := .scan 32867289 62022543 19 2
private def z8 : Certificate := (decode 4096 (inflate 149 0xf03058fede7d6ccea51d8c57b1b695ab7dba8f995d3d9dbd08c3072fa1c5c0d3fb0ab9fced7781f803d71b3cf03c03a79e6c0cd1eef61e1e60986cf0781d781edb956c26d5faec7ae3cefd582efdc1e03c7bbdbc0f1708218b663c31dec3c7861c8604e17dac51f75b50f5cf23786d13c7bce8f078f781aadeedd47865c760591f5b17ba32c8fad946b9d1fa22ba3d7619779e9687d6ca79e76068bdccebc79b54ac8f5d879ed3f)).1
private def s9 : State := .power 194481 338921 13 4 2
private def z9 : Certificate := (decode 4096 (inflate 133 0x30db3caebb5986e8108c7f4625cf30af65d042ea3ddccfb507a0ffa604f3107a5627cec186f2f0fad9778f4ac8f5d87a02bd6ea61bc18ba7b3b7a11860e5f43ee002683d81584c81f7731879e96f03ed403605affe8363f01e2e75ecba085d47bb99f798b4543d235d61cde3d71dec3d6f5580dee6367819ea5727aec6e9e1eba956276eaf5de3d2f0f9d9887a9591ebb0f4fcf6bb)).1
private def s10 : State := .power 194481 338921 17 2 2
private def z10 : Certificate := (decode 4096 (inflate 95 0x5de1833aa992f733af5d4d17b98ddaee6f379563146bb13e7619b06c4647dac53c3c9f192cede3db54b43e761f57adb76bb98cf66f3b5f4f7aba6d986747e88b23e7619d1fa22c8f9d867e06484edd4f3cd9e552d0f9d8f75eadd7679759bcecf36b379d86f3abb9bcab)).1
private def s11 : State := .scan 194481 338921 19 3
private def z11 : Certificate := (decode 4096 (inflate 17 0x3c7aa65de6f2b1edb6d54f1bcde563db6daabd)).1
private def s12 : State := .scan 1361367 2372568 13 3
private def z12 : Certificate := (decode 4096 (inflate 105 0xf0db0e2733fd3027837431e9589f3b5adea68b3d50bcee661bc78306f2ad47e8b58f3fae781ac30fcb7a95c9ebb1ba7b449377319eebd3c59dbc7a5687cec3dbe3dcec63c14ce85c45783dba994c0c1836269bb998cc379edae8f5d8cc7ae7b128ddcc75edb8bcee663dd7a667837cde763355d36d5)).1
private def s13 : State := .power 9529569 16608097 13 2 2
private def z13 : Certificate := (decode 4096 (inflate 140 0x186d9f1f379591ebbe53b9d8c678447a1d78cfe0186f975c5c7676f1ef3a3c1ef1561871e1bc3067552f0fad9778f4ac8f5d87a02bd6ea61bdfedcfbfe3d618ea616f7b30c3fdb9f7fc6fda60f5a55eb77b9bcf0f173f01e1a33c0780e9e79f903c3d90410e5b38545c0d3f2ba1ddcc61e4222c31d81783ebb19b3cf0f363a1d3d035f9f5b0f0633d5c6ee66bbc7a5e1f3b310f52b23d761e7b4fcf6bb)).1
private def s14 : State := .scan 9529569 16608097 17 3
private def z14 : Certificate := (decode 4096 (inflate 69 0x16b558dd1830ab9647cecc42ac8edd4f3ecf6b75baa9986306484ac4f5d865c760591f5b17ba32c8fad9778f5d4ad0f9d836ed77379ecde76bbcdaee6fabcecf52caf1ea9e7a99d7abd2cbbcacf5)).1
private def s15 : State := .power 66706983 116256800 13 2 2
private def z15 : Certificate := (decode 4096 (inflate 120 0x1bacc3747c642831e5839be4104376cc7ae14657b7aab01d95bc79752c8fad831831ea5747aec7aef2b23d77ca773b18cf14073f6b4fef5b6bfce8d061eb613eafd767becdd5ee836f1ed80f01e62370f3d8c10b88f7733e0f8b63574f151678f5c77b0f5cdfaf731c5dea5727aec62bc78ba956c76eaf5de3d2f0f9d9887a9591ebb0f4fcf6bb)).1
private def s16 : State := .scan 66706983 116256800 17 3
private def z16 : Certificate := (decode 4096 (inflate 60 0xbbc36d91f3b1eebd2d0f9d87d5eb6db6d5330dd92f7318f2425627aec32e367954ac4f5d8f5cf6251bb99e7d5eb6dbcdb6eafcbced752cc32eb1eba99e7b3d2cdacf5)).1
private def s17 : State := .scan 3268642167 5696584168 13 3
private def z17 : Certificate := (decode 4096 (inflate 72 0x31e099ea37733e007b5d8c57863afe3fa31267c820872d98f2d63c78b831c7e7dac5c7826a95d1ebb061bcbc3e7662156476ea3e005e77330f637460c2ae591f3b310ab23b753cfb3dadd6eaa66bbcdf57)).1
private def s18 : State := .power 81 121 7 10 3
private def z18 : Certificate := (decode 4096 (inflate 70 0x3da3a333c30de7abb9d8c7599eea89e79d8166de1ba30c147c6030c6d5939cb67d6a04231c7e9e98cf2e7552f0fadb679edaaa37733e007b5d8cdbcf91f3b1eebd2d0f9d87d5eb6db6d5333dd6f92)).1
private def s19 : State := .power 81 121 7 2 3
private def z19 : Certificate := (decode 4096 (inflate 183 0x1df8fe7f958f6c679b1d18315e9687ceda9af5ba994db54ceb77caadfa554f17dcccf7a958f47f558f87ecc30bf9ee7636bf1af3e4f3c578f170319ea68b3d50bcee661bcf618bbeaa59d419ec6085c47bb99e3c7ba3eea79e2aadeedd4786ef6aa5e1f5b0de7babc3e76d195546ee63c055e77330e5faee763187ebd6ea69f8cfb02b1eecd77c298707c6aad6edd4de75e2e74f43ddbe8330f310ab23b7532981bab03e7633a79ea581f3b198f36aa0ddcc74db6ed0ee7633cf6d637835d8cc6f2ac6e9e37b5d7633e3b35d4ab)).1
private def s20 : State := .scan 81 121 7 4
private def z20 : Certificate := (decode 4096 (inflate 9 0xf73b7d30fd331f4aabd)).1
private def s21 : State := .scan 27692847 54383208 79 2
private def z21 : Certificate := (decode 4096 (inflate 133 0xf94e7bbf32ba66cc28780c2dcd6633af03d6b03a070bb703f007ae3679e078074f3cd8f0185af93fc919f64f03dc283c06cfc13781e1e1e0628e31754da0ac2b3183c87879f64f03dc283c06cfc13781f8682be2cc6170a1d3db87bf00f1b703af1ee8177c32085e6faec6e9e79b0304de079e1e2e7e03cdab713c0032c63c4958ce8f3c0f5c79d81aac187b60bbf945631b787b04)).1
private def s22 : State := .scan 27692847 54383208 59 2
private def z22 : Certificate := (decode 4096 (inflate 119 0xd860c9ad0801ce6045c19588341f2318a1cac0194184218118034be3e0ca54ac012401c398d2d8c06000008a00c0129a2e0e11298b42030060348a0d0ecbc66512f00418df27a0d06826257d9cf0f361b1f80f1c281a9fdeb6d7f9d6c92dbac25c77bb99ae0b5ffd06c7e03c70a1e01b3cf2e0ba8f5ce8f0787879e96ac82125655bed633f)).1
private def s23 : State := .power 95823 177144 17 2 2
private def z23 : Certificate := (decode 4096 (inflate 112 0x7818c0c1b63c9a5a18d13d67ac1754d956576ea61ee8f1e471870dff6e7dff1eb0c5d53685bf6cc0c0f3cf219fdf6db914c85b5acc03e801ab1a5725218195306598df09715c476707d62152b99ebf8fa477b7536cf0db0304de079e1e2e7e00deaceb7b99d0033f207bd3c4564e1828f81261ef6e821697cec63b595ebb)).1
private def s24 : State := .scan 1820637 3542880 67 2
private def z24 : Certificate := (decode 4096 (inflate 85 0x15ca201ae05f0faeeeb6a1eb9d00f36ac80be1f5d8cd8e874f5acf00f9015d8eee607703061d4aad47e8c130d9f6a1e03e4ed1b3d2a758e2b18ef61ed1daa4063bd87b476a901821061b715b356b9f958ce8f078f5cf992c03254aa598cc3dc3)).1
private def s25 : State := .scan 1820637 3542880 43 2
private def z25 : Certificate := (decode 4096 (inflate 200 0xb1fdbcfad99d4a3b18ed43a430cb0a03b01e1eb8d9e78067220fc199607c70dae4d787612b00691ff47ee1e01ed1805c6c177dd4f0f173a3c1e3c1e079e07bce8f0798803a7a1f6955803c0374f6e3d3e4b501d016b3c03c3c0fc130fb3753cb85c0f75ed84c2bf5de463184ca7ce340785ab14fe8ffa0dbc7b603c07988dc7a7c96a03a05d50b6559879e96f03ed403605affe8363f01e385fe558e33ca4c66b38ad38f6190476d9c670d8e5fe234363c157f8719b7b460173a3cf03d71b1d7b043f544cebcc400ef6f03df64f5057e6d30b8801dede07b63cd956737b9bc3f0c)).1
private def s26 : State := .scan 34592103 67491864 47 2
private def z26 : Certificate := (decode 4096 (inflate 120 0xc43cd8078187066581f1c36b935305364df2bc45031f4a83187edd4c6dc3cf03df66eaf741b78f6c0780f1efb082183663747ceab10a9581832ea9b2ac97e8c43cd81826f03cf0f173a3cab0462d9d9e3dc2bc03dff41b7bf8dcda2f0798879b0304de07cb8cd513c62e391bdda26cf9ab5e8c02e75ec9d136760a1d3d6ba62b186c33db58df2e)).1
private def s27 : State := .scan 657249957 1282522560 59 2
private def z27 : Certificate := (decode 4096 (inflate 130 0x270c147c30ae037dac5df1883f0b3d30b7c155c077b99d1e781eb8f3bf560bbf70780f556085f6faecf00ccbb0760e5b3da878074f6e1efc03cbaa6cab25bdcc2bcc43cd80783046a43273f5458c3cc43cd80783046bbaab59bdcc385c400ef6f03db7a6cac67b7500608b0c732c9b3861e16bd1805ce8f939584eee678183da33c1878ab3018f5cf62331edb6de5ba6dab20)).1
private def s28 : State := .scan 12487749183 24368105784 47 2
private def z28 : Certificate := (decode 4096 (inflate 118 0x3db9f7fc6fda699d080d10af0c51f2eb0ba3b01e1e69abf8fd431a43028230291b703af0f0f3ec9e0199e01e2608fd7dadd076a1e01d3db87bf00f6d597168bebb9bc3b23180c694aee7773325b528746bbaab59bdcc385c400ef6f03db7a6cac67b750618785af460173a3e4e5613bb99e008b4543d0f558c01861b11987abd759e57b2e)).1
private def s29 : State := .power 95823 177144 19 3 2
private def z29 : Certificate := (decode 4096 (inflate 192 0xb8cf2e063a3018315e9592eee61d171acc9e41c60c690c00b09f5dc1832ea98aad8edd4c3786190635c801179780ec8838841e694e1842b4feca10039cc08b832b10683e4631439580328308430230069781a5505a8541c61f7b98dea787dac57af81bcf33d93630064c0c034bc071fa4d350c009269bf7ae9800ec886835286108875b34c06000c33060304e407290601a5536a85415831f01e3015ebbfabcd08a2032fd39de41ee52f8ff0e825b63bed6ebc0f00d9e79705d47ae74783c3c3cfeb9d0e83b662e59528bc63bb695790e78f19f15d1ebb)).1
private def s30 : State := .scan 2203929 4251456 37 2
private def z30 : Certificate := (decode 4096 (inflate 124 0x7844225953065b1b0558f48077b781efb3757ba0dbc7bc6e90dedd4db78f00ffab05de1e1e6de08592faec78f0b59eeff11eeb53689e0f68cf2e01e6dc7b272b29ddccc31dd6d40c88ec4acc77731b356bd180dab2058d9c79fdc2e200f31744f0cebcc14d2deab41fa0f79d1e0f311035703dba9818af2d41e9f99ace33033c5cebda9accf16be519b6f02)).1
private def s31 : State := .scan 1165878441 2253271680 31 2
private def z31 : Certificate := (decode 4096 (inflate 121 0x170183cd08a2032fd39de41ee52fa5dd0190d8a06266300c4a60d52a387a4705a82b0973c78654c19663591d55608ed11e781eb8f3bf560bbf70780f1ef89057059ad43c03a7b70f14181832ea9b2bc5edd4ddd2394a8eff1d9b4460f310f360609bc1e9b3d2786fbada87ae741ec4acc777330f037478f5c6cf8626d806f2b19d78f52b1e57b20)).1
private def s32 : State := .scan 26815204143 51825425784 31 2
private def z32 : Certificate := (decode 4096 (inflate 110 0x3d2fa1f700134a54364522acc232bbcd044adb644030229a130baa4705a83117edde03c0f7d9baeaa580cfd415c1669d562152b03065d536578bdba9bba472951dfe3b278c367da878074f0f5c6d5939eaa315064b460c1d4aacc6f733a78783cc43cd82ea91ba278f01845a43005e5a83d4c56b819e7b6a99d7b20)).1
private def s33 : State := .power 95823 177144 29 1 2
private def z33 : Certificate := (decode 4096 (inflate 192 0x78a0c194488449bd36764f1e16bd1805ce9e98b9278f15e5a83d4c5637cec18e3531727d6caf250069f1585ebb0f0f5de552bb3d77f02b0f1ea569faf0f16a1eb9d00f363cc55c4f6ea3e21479f9bace1bcebc5cf0f66bdcce8c3de75e7683959e978d62fa079a3803cddcc30f1e95633b426d8c3c1e621e6c03cb9e62ac27b75329ecd5af46017548d5c8f6ea3cf79d78b9e1ecd7b9bcf16b1e4fcb2be76792d41e3de2556ee61fd73b01589f5b29e1eb8d9f4c589f5b28c31b1d7b535b1f5b1d93dd50d9673c6dcaa5667aec1879752b3b2552ca3e98ab)).1
private def s34 : State := .power 95823 177144 31 1 2
private def z34 : Certificate := (decode 4096 (inflate 135 0x1d661edb878f78d5717cec188a5196c7d6caf061572cb8d9e552b07962eac6b30312b0618ed06a7dac5de1e3db1f32ab77335c7f9c440556976ea0c0d2a55367d03171b7a7c5b1f3b22946bdd1967759f165c6de558cea8561e6dc3c7bc6aac2edd4f0f5c6cf3dda0c5670f0f5c6cf3dda0be3e760cf3aaa5d1f5b29e1e519747d6ca31e2e7c90f0f353bde88ac7879d513cf63d31e02ab)).1
private def s35 : State := .scan 95823 177144 23 3
private def z35 : Certificate := (decode 4096 (inflate 113 0x3637f5780d75a8ecac0a3fd18c1ee22ad5e7637a7dba7b58a3ddcbd6caf5c144f3eb667528ec63b50e0c43a2200630021030abd05a9d819e09bc0f0f7d73af03c03c7ae7403c5c1881e5d5e6c743a783c0f3db565d092e1bddccb7a974f6b07ebc5cebd76ba960de7aa61bcde6f2ac60de7aa6d9e7a56379ecf67a965cd3f)).1
private def s36 : State := .scan 4680091143 9194922616 89 2
private def z36 : Certificate := (decode 4096 (inflate 102 0x20fc2cf77c7b02821791eee6600e8747c64283137b9c15a1663030e7177d54b07b0cb8bdddccc875b223d0034fe085d6faec671abdbc0f7d9babdd06de3dd52e2377730c02e7479e07ae3cefd5bda4a75b0c2bd9027b70f7e01e752ab8c56789e40f7a59f022c0dd06dea32acf00d7796dab2e)).1
private def s37 : State := .scan 4680091143 9194922616 61 2
private def z37 : Certificate := (decode 4096 (inflate 115 0x3c22818998c031298354a8f1001cef5fb9e446c180699982f2c09cc46871d8c0629fad030021549d59821d190c0187b028250682c11fbb98e8689cec60c690c08ac21a4660c14089305d5317bd9a25cfdad3fbd6daff3a34187ad84b66f773051b850780d9f0e8d4cae9ec840c733092b3ce7baa9675211190c1be41043eecc6355)).1
private def s38 : State := .scan 307687653 599017760 61 2
private def z38 : Certificate := (decode 4096 (inflate 96 0x8dd1221e6fe2ade7e8b50f5ce8079f903cf36ac9cace7774b2857fe6cc5c9b45e1e2d43d73a01e6c798aac2765ee43ae0b17dadd3c3c1e621e6c0b81b2a2f363a1d3d6b3c07a46ab51bdcc63cfee17100f9015c8eeece8f0798879b05d5235647e5b553366ad67bdeaafeb89)).1
private def s39 : State := .scan 307687653 599017760 43 2
private def z39 : Certificate := (decode 4096 (inflate 131 0xf0c12a552e11ef731ebbcfad99d4a3b18ed438310e888018c00181be82c4ec07beb9d781e01e3d73a01e2e0c40f2eaf363a1d3c1e079e07ae3bd87b460781da5df663c1eeb7d78cfe3f601a9c2d5e677b99d1e781ee141e0367e09bc0f0f7d73af03c07a16ac53bdcc7348764631076f415a4fd6db3cf2e01e6dc0ebc3c5ae0ad2da3bc7ae7403cfc81ef4b3e08582faecfb00)).1
private def s40 : State := .scan 5846065407 11411288328 57 2
private def z40 : Certificate := (decode 4096 (inflate 119 0x3c501953065b219fb9e910ef731b781e7878b9f80f0d19e03c074f3c389055701dee6f1e6dc0ebc3c3cfb2781ee141f4c82ab9dedd478f5ce8079f903de9bdc1579d29d65e33596f41585b44183289108931b765673bbb3b6b3c03feac1778f65c5d4faec0c3c1e621e6c0c137b765c4faec79458e0f6049886b1a7c660671dbc7bb0378df27)).1
private def s41 : State := .power 16194087 29950888 19 3 2
private def z41 : Certificate := (decode 4096 (inflate 159 0xd8cf392a32b2c3b7abc0ef730a1a152b03574df510665f983791aac5765318332fcc1bcc5560bb2b0e7558850de6cdc9e0325b528737a62b5c3e6e896f55f2e426f9715d1ebb0db3ef198846ea872b834e8071bbc8618006aad84fe1f777674d5fc7f446f2382bc2cd15854ae67af895dae2f7774672f19acb0c7b2e2b15ddccf1eb8518308879a432e2c17d7679c2c5661386f4d9b93c19b0d9f3aac4aa46ab29bdcce8f07832896f55f2e426f9715d1ebb)).1
private def s42 : State := .power 16194087 29950888 19 1 2
private def z42 : Certificate := (decode 4096 (inflate 142 0x27e1ba3292c09480e53b5a7cb401eaa4c5001110347e951d97d0d81108be84600031d91011401803152c0c002392b064d4c6060000210c0604bc011684458301e555a6a15073a7def6d8f8c31c5833bed631e6041f8332c0f8e1b5c9a9829b26f95e22818fa5418c3f6ea3c3f0178bdcc63cc0c38310e888018c008442281328a42a531186de4c1490c41e9a830675a5e00c7cee7f09a0958eb486f95c1ebb)).1
private def s43 : State := .scan 372464001 718821312 37 2
private def z43 : Certificate := (decode 4096 (inflate 109 0xfa5476bf8f01da2085e6faec66c0c13781e7878b9f80f36ac10b65f5d8f0798879b0304de079edab2e4cd9cf18b8e46f76897dadd1e0f1ee15e01e3c6ecc55133a3c1e3dc2bc07b202d87d763c3787b356b3df1156437b99d798261b3cf3a9704f1e0308b533f2f747d316e8f1eb8ea85688581599d79d50c789)).1
private def s44 : State := .power 16194087 29950888 23 3 2
private def z44 : Certificate := (decode 4096 (inflate 108 0xdce6c0e8b31e2759760af6405d4faee67426181e46ad47b75060388306dc588981a7e80633d4b3a95b3dcde188733e00562ed20f10aa3e321418f2dc208d0a41ec615bab97d3ebb0f1e1870ec8fc25cd99ec22ec7ca899d1e0f065130cd89e3c0611690c01796a0f4fcc61e3db1edc60679edaa675ec816ebb)).1
private def s45 : State := .power 16194087 29950888 29 1 2
private def z45 : Certificate := (decode 4096 (inflate 162 0x6789a062ec5e4faec0710a3cfcbabe764218d2a552b0be76019e95b5355861867a5fe1de142bfc4431bb2f27d760618e16d50c6dbba3b1063c3dabe88351e7e62b3f90f7542c2f9d806952a98ebd2b4fd30c301d19a9b44f07b4679700f36fdd5ae1c66c743a7ad6780f48d5a8f6ea051818ab958debb0de75e1762b1bd7633fcbdd1e3dbe2adaedd40af4c567fae75ef0f62fa07af3777668cf97b98d8ebda9be5ee630f0f5cf015b1f5b2e367954c6c7552b6a6ab)).1
private def s46 : State := .power 16194087 29950888 31 1 2
private def z46 : Certificate := (decode 4096 (inflate 97 0x14b61c8600cb7745e54ab0796ea8594018e218d5a9f5b28c3de75e768394f7b3467cfa031c76cbdcde1e7a96c7cec78b9f240c7aa3cad3e2b52ec0ab4bb75787bcebde02ab4bb7532e3fcbde02ab0bb7506067a96c7cecfcbd4accf5d8c0ceaabdcf93c3c9f19d1f46679ee8cab)).1
private def s47 : State := .scan 16194087 29950888 23 3
private def z47 : Certificate := (decode 4096 (inflate 120 0x7f1beb308caef34112b6d9100c08a684c1970c4e36d45be802a524888180117d0c43cd389c830636ea0d05983f77378196daff3ad98b9654a2f18a7492337a95c42581861e1aa0ab2a780f1b70f1ed82e01e62006c741b7b35e9bd878f078dc3dd1f75b50f03d0fb4ab5eef732be95cbd6c1f9f00d77955067a66bbeae987b1bcf4cd77d5d3d3f)).1
private def s48 : State := .scan 51999213357 101234272480 43 2
private def z48 : Certificate := (decode 4096 (inflate 117 0x741d2f6dc883f066581f1c36b86143c3ed2ab5eed1c28394e7bbf32ba0607b0932ecc3d3700446e6d2da3bc7ae7403ce33596f415853c678f70af00f06224c6dd959ceee60af0f16a1eb9d00f067c9cb09f5dcce84c303c8d5a8f6ea7b356bd181e46ab51d97b81830ea556a37b98ef61ed19e5c2ea91ac0ce8f078f5cf992cb8dab20)).1
private def s49 : State := .scan 62946416169 121481126976 29 2
private def z49 : Certificate := (decode 4096 (inflate 111 0x7a15248cc1f20c6b90022f2f01d91071083cd00f0fb4ae50efd6de2b6dc883f066581f1c36b86143c3ed2ad7bbdcc6cf00b9d1e788551e0cdeab1adef4d8f47294c037cb8b29f5d8dd18189d65d9f272c27d761971b0d9f6a1e07a46b6c3c2bb9735a61cf79d1e0f1efb038544f10763728de1ed1c00c61e3dd81595d)).1
private def s50 : State := .scan 2736800703 5061713624 29 3
private def z50 : Certificate := (decode 4096 (inflate 97 0x3c3d2b2393acbb057b2735544ce8f078f70af0c3362796b1e3dd1e3d863addcc38351e7e62b39e061572f8f9d86363af6a6b63eb6254b173aa96f01561818d0a61c8600cb7733cf2e0b02c1eb6e47fd73b01589f5b06f033d4b63e76378f1c7563c5d4ac7bc0562e15ea6dab62)).1
private def s51 : State := .scan 2736800703 5061713624 17 3
private def z51 : Certificate := (decode 4096 (inflate 131 0x70a183780e2600c6ab5cef7ae4d61d6c88ce2c1560dd96951dafb19eb043000e71149540d59388a5bd560300a36a6b140bb78b057afa1e2bc78ba956c76ea35cfc0854ae67afc2532ac819e0c23359c569e550182aefa40387646310767c10f3511850aff11949be5c5d4faec01349d5625531727ad81477a96dab2e71bb98c7d7d2e0fad97787836cf802dd76337e9ed633e)).1
private def s52 : State := .power 567 968 13 2 3
private def z52 : Certificate := (decode 4096 (inflate 254 0x6cf0c30cf0608c8f50c067a960f78670bdcce8f00467a6585f3b0606755581581e5bc3d66477d332d60c1ba3e0d3aa5476deab2dd9694c0c715801280f4063a1e552b07b6e823addccc784b23359f30022d08604500138bd526f34001cec191183c72b20001c7c194e1844375393069dbd31b4d4160f79e1fd5e5f3b1edf27f2a9993ecc3f9ed8c3d71b05c7e43c5ac0e836f1e36e03bd8781e0f03a1f80783c3cd86cf00b81e1b8c43c0f00f1eb9d016b3c0039cc08b832b10683e46314395802274ca85418c1f7b9adea787dadd3d07c1cbe87dc004d2950df848212634fbb9987879b1d0e9e0f03cf03d71dec3da301b0d9e0fba879e0074781f80f1707a7f36a01b05df757ba05ce8f0781d1f0082504fa9f77331fa5c1f3b1f4ab)).1
private def s53 : State := .power 3113397 5943520 23 2 1
private def z53 : Certificate := (decode 4096 (inflate 127 0xf0310e888018c008442281328a42a531186de4c1490c41e9a830675a5e00c7f8a3735034864f09a0a6fb0068857a2506834ae4559adcbe1d19a54a4180699180c0c38dced81aadfd3eb1bb84d04ccdf7731b460361b3c1f750f3c00e8f03f01e2e0f4fe6d40360bbeeaf740b9d1e0f03a1d06c3ec8f0787970b9d00f03c079e1a33c0f00e9e79b00f7b184d05c7d8)).1
private def s54 : State := .scan 3113397 5943520 29 2
private def z54 : Certificate := (decode 4096 (inflate 125 0x74f07b4679700f36f272d27d763c1e621e6c0c137b766aa8bc2d7a300b9d1e79754c56b8719b1d0e9eb59e01f2758bed6e8cc130d9f6ab9af30e3173a3c1e3dc2d74bc1f5d9e1e6c743a7ad67bd89783ebb1eb8ef61ed1dcd5c0f6ea3ffe8f1ebbe005717aec6630fcbd4accf5d8df80aa5b1f5b283034f93c3c9f19d1fa22cb8d8f01bdd1966cd763d51f0c)).1
private def s55 : State := .scan 1123936317 2151554240 29 2
private def z55 : Certificate := (decode 4096 (inflate 106 0x3d309c5de24c6e9dc46eee60609bc0f3c3c5cfc018061874c82b1a78ded1805ce8f3c0f5c79d3d41571d27850aff110c4aa62ab19bdcc385c400ef6f03db564e5633bb98c3c1e621e6c0c13564e897dac70a7bcebced072b3e68c6069fbcdddd93c3ced0f377764f3535f1f5b06367954c6c7552b0f399)).1
private def s56 : State := .scan 21354790023 40879827736 23 2
private def z56 : Certificate := (decode 4096 (inflate 112 0x66d69f2d007aa9314004440d1fa54765f43604422fa118000c764404500730e5426825b25d20f14a8ed7e3418bb410b0df5d86d9e79700f36e075e1e1e6cf8215c2eee6f4de1d91f84b8cd5131b0d9f6a1e01d3c3d939613ebb0f06fc982a62e4fad9479f1f6b171b787b5355b9dbbc07be49cfc91eba962e7552c5df02)).1
private def s57 : State := .power 163863 297176 19 2 2
private def z57 : Certificate := (decode 4096 (inflate 204 0x37a67401cc9c4fced7181a6f0e9548d893c7830183623e4f643c334bb998fe4f3b06018db516fa00a949222060045f4310f34e2732d836ac011a01c880c06ac41a726018462513700500014e92a001806a7cd20e0c86e60180301802b57e61b568341a0958a4ff5d87cac9e761818d309c5de24c69f410aed777330c03cdb81d787879f64f03d73c060aaf57b7531349d56214379b2b19edd43a7ad67807fd58f31558cfd1fdc2e2006cfc32ac2765a04ae55015d9f5b2998f18c0dd32b8bd7637479e2d73f3959f973e79bbbb27baa3cddccc3c62324e76ea01bcab18b8daa5631e254ebb)).1
private def s58 : State := .power 163863 297176 23 2 2
private def z58 : Certificate := (decode 4096 (inflate 135 0x5c717952a9b3651baae8cac600dd56576ea3f34c6e51595ebbfae75ef0f62d94de5767aec3c3d752adcedd5e7fec45667aefe0594f3dd54cfa630dd5670f3c70a7bb41697cec6f7d5aa5767aec6fc079d50b63e765a8f4ac679e5d4ac79d31828f83b1b945657aec62ef0f1ed8f9955bb9986360d88f8fb58b8dbd3e3e59cf0f1752accedd418f5de554f3cdaa594f3cec0b36f336a6ab)).1
private def s59 : State := .scan 163863 297176 29 3
private def z59 : Certificate := (decode 4096 (inflate 31 0x3d9ea9976bb1eabd379ec62ea6f2c57a9e58ba98ebd2b3d578cf2c3d4cc3d752dd5ae5)).1
private def s60 : State := .scan 899771733 1718025760 23 2
private def z60 : Certificate := (decode 4096 (inflate 144 0x3c4e77907b94be9774064362818998c031298354a8f1001cef5fb9e446c18069998254aab4d415a7b9e792d407405acf00f0f03f04c3ecdd4f2e1703dd07f9fee14600c067ead2ab2078078608b454011718baa62bdc3bc2d7a300b9d1e78eeaada6f733a3c1e3dc2bc03d8655b8dee67644f0618b6357522fb58b9d1e0f1ee16ba64a8bdd1f75b55cdc13c3d8cc66cd71b3caa6cb3e0ac0b3ceaa959e9aa19d7b99)).1
private def s61 : State := .power 47356407 85901288 19 2 2
private def z61 : Certificate := (decode 4096 (inflate 136 0x1ba3e74019318f625a2faecf030a15ff9b31724f1e6c060d88f93d90f0cd2eefc9e9cd3c61c3b231883b3e085a2faecf142c6bb278f078472ffcd98b9278f030500636e2e2f9d9140c7d1627d6c6dcaa5f1f3b00cf52c3cdaa587bc0da6dd461e2951dafc68317682161bebb1ba30f16a1eb9d00f363cc556137b98d87ff478f5df002b8bd7630379617cecec9eea8f37730c3cf52ce654ebb)).1
private def s62 : State := .power 47356407 85901288 23 1 2
private def z62 : Certificate := (decode 4096 (inflate 101 0xc3c46431762e2f9dae3034a954d9b28c57a569f163aac787b57d031e04f8d93d33af5d4b3c6ac5c7f97ba3e18ab7733019212bb3d7637e03de02d9b28c57a5633af5d4b366d4d571095d1956176ea65c7f99fa2ddccc0c71d747d6cb8ec0e9f40cfb30049bb9806f2b1edaa997795a8cab)).1
private def s63 : State := .scan 13686001623 24825489656 19 3
private def z63 : Certificate := (decode 4096 (inflate 136 0xb8dbcf52b279d863634222d15980f64e62a89e5c060b02f8fadbb429d7678e378b015ebbfabcd08a203019fab4aac81e01e1822d15980f6405e4faeeeb6a064d46f317c3f5b75a96fe9588f6ea79e2e74783c7bc55703dba8f034a96c7d6ca0c0d3e4f0f27c61759ee98ab279d8f0f1460606f9233b75063d75581571095d1956176ea6d8c7879d5126ee60a796f0163af5daeb3db6dad3e)).1
private def s64 : State := .power 567 968 17 2 3
private def z64 : Certificate := (decode 4096 (inflate 119 0x6d806fd1185de5baa270feb307bf5fc9e762fd06db6b0cdacf54f37c0edd4f2dd58f63d331eabdab958e6f83f9e3d3f97ba0d816a1e01d1e075e7f5c79d1e0f1e0f03db05de1ecd5ae7f6133afd762f6a961f982fccfd16ee667fd1e3dbe2f8fad95e3c5ceaa5727cec7878d4dd3e879e7554ac4f9d878f75e95b46553368caa67b718dd4ab)).1
private def s65 : State := .power 10773 19360 23 2 2
private def z65 : Certificate := (decode 4096 (inflate 103 0x6dac0f5d8f6c48f1ea796eaa5980e54e17b9bc7aea70bdcde3d7795586ee678f5d4b03eb65daed781f5b0f5ab981bc7b6ab0ddcde3db7956876eaf310aa70bdcce9e7baa9607d6c379be076ea7982f731b79567a55878de3d7795586ee66e15eeaa5707cec6f3e07cec7b03b7530f36a965d4ab)).1
private def s66 : State := .scan 10773 19360 23 3
private def z66 : Certificate := (decode 4096 (inflate 34 0x1f0f319b607cec7bab03e763cba982f731b3caaf75d9e53cb17531d7a561eba96eaa58bbcdf57)).1
private def s67 : State := .scan 204687 368808 23 3
private def z67 : Certificate := (decode 4096 (inflate 100 0x3c0c1bce17bd5ccd0d67954f0fb5baf1e6d52f0f9d9885591f932161bb98c7b6ab0ddcde3d385ef573018c18f52ba3d76375e3c5d4ab63b7530615e9707cec33af4b83e76378f6d561bbac0cc3c33cf6d53859c32ef1eba956876ea6d98f36aa0ddccf1eba9607d6ca3f449e552c5df57)).1
private def s68 : State := .power 3889053 7008320 23 1 2
private def z68 : Certificate := (decode 4096 (inflate 123 0x5c063063d4ae8f5d8f5de5647aec183755a1dbabc7ab0ddd606031832ea5787ced883d2ad8edd4f3cdaa689eb0cf4b83eb619e7a5c1f5b6cf2e0f9daea560339aaa78fa311a23c59c183755a1dba8c7baad0edd4db3cf4b83eb61ef0160a79eaa37733cf6d551bb99e79752d0fadb67da8aa5c1f3b0cebd3059d9e5607aec78f755305ee636f2acf4ab)).1
private def s69 : State := .scan 73892007 133159048 23 3
private def z69 : Certificate := (decode 4096 (inflate 89 0x30f061bcad0f9d836dc1f3b5d4ac3c31832ea5787ceda32aa8ddcc395385ee6f1e9c1f6b7552c0de7973aa9787d6ca1a42c377335ceae0f9d9ea56019e9a2f733af4d1676f3d4d0fb5ba79e6d52e0f9d81b6b03d763d7581dba9e3d2c0fad87ad5cc6d5)).1
private def s70 : State := .scan 567 968 19 4
private def z70 : Certificate := (decode 4096 (inflate 53 0xffab0cf4b83eb6dbd606f2b3d21b6e0f9daea561e0de5a1f3b5cebd752e0fad81bab03e763d581bcad760fd5a7e1eba9561f563e99e7b1e98daa95)).1
private def s71 : State := .scan 20793591 40388832 43 2
private def z71 : Certificate := (decode 4096 (inflate 133 0x3e807a06b64fb750729cf77e6574cd986c5092b34ece3cf4b781f6a01b02d7ff41b1f80f1c2e96087ed98f36e075e1e1e7d93c0f70a0f01ef6acfbf400e7558850de62ac17b75329883d09860791b1368bc3c5a87ae7403cd8f315584fd0f095c1a43002b21ddcde78b9d1e0f1eb9f605a0faec67f9fee1711235641ec0acfcff5cf0f558c38ecccee88ac3c7baac66c7552cd9970)).1
private def s72 : State := .power 670761 1262151 31 1 2
private def z72 : Certificate := (decode 4096 (inflate 151 0x33c786385063cbfe18a3e05047e523d2de00c9a5bfa5623f9333186f558067a9be405607aec663cbd4ae4559adcbe1d19a54a4180699180c0c38dced81aadfd3eb12f8dc860109a0ae07eee66185ce8741b781e7879b1d0e9e79b01e0f361dec0ebc00b8d82e3f21e2eaf7e01ed80f03ddef718261b05c2e0787a59f0282504e05f7730c7adaa4675e7e40f5d5ee8fdc3c03da300b8d82efba9e1e2e74783c79bb84958d7673e9581ebb)).1
private def s73 : State := .power 670761 1262151 37 1 2
private def z73 : Certificate := (decode 4096 (inflate 142 0x18f143061870ec88051aea98ab59edd4f0f34c7a56f1560c6984e2ee315ec10be5f5d8dd3da33cb8079b703af5d53156b3dba9e1e418c60690c00b2bc0cbbf448f3357531448844b2a6782af3a4675e3c03dff41fe704d59715d2eee66181873aac42862bd971daa2cd70e171003bdbc3f8f49e0c3171c1ec80d951663022d5ee23f7d0668fcae98b33c5ac793f2caf00cf533af5d4b31eb9d54b36f3378aab)).1
private def s74 : State := .scan 670761 1262151 41 3
private def z74 : Certificate := (decode 4096 (inflate 99 0xe0f8b8e61965873c4a298b33c7721d7058d9c3d9ab5e8c0f31644f0cebcc130d9e7bc495c0eee661e06e8f1ebbe009b63c3d66197033caa5601c29874c5b9f5b28f0799a7c56305d0c36e2b9bd7631478f5c6cf1ec31b6ee6600e0ec69f998cc1e66b9d5637b7181ea66fad51313e)).1
private def s75 : State := .scan 2607248007 5121601848 71 2
private def z75 : Certificate := (decode 4096 (inflate 120 0xe378b015e8a032432e82383b037466dc0fc0856db9107e0ccb0203f84ba12570dbed62e177ee0f01e3ddede19a305037322a642d56d99e063552cea7ba77c785ac93edd4c41e23d0ebc663f2190410b48f7733079918c41f859ea64155cef6ea6d9e1860609bc0f3c3c5cfc07868e01042f97d763c00a7b70f7e05cd593860a3e04987ba0ea904)).1
private def s76 : State := .scan 3287399661 6402002310 41 2
private def z76 : Certificate := (decode 4096 (inflate 114 0x3d18a32acfde0378f1ee80befbfe37ed34ce8406884399f20b09584348186433fbedb7220e1861dbe16ac0bfa0793aac42a56060cbaa6caf17b7536ded19e5c03cdb81d79ff82abd9edde007b4679700f1e2ea91aad26f7e68325b5290c80f9516f60986cfb50f01f2768cf4ce8f078f5cebde2ac031139540558c0909657b27)).1
private def s77 : State := .scan 3514116879 6828802464 43 2
private def z77 : Certificate := (decode 4096 (inflate 120 0x1b186190cfefb6dc883cfe125679bed628f3c0f70a0f01b3f04de0787beb9d18060067a85ab94ef78b1825733d7e1328de91c15e166ffa0ff382f207ad60740bbe05047ebed62e363a063d1c8dc864ec97dac51e0f1ee15e01e3c6ecc47e76b8ff3fdc2bdf605e0faec1ae3678180d218619862e14180e98ab0f669e7682b031e6d531b657b20)).1
private def s78 : State := .power 113358609 213400077 31 1 2
private def z78 : Certificate := (decode 4096 (inflate 110 0x310309647225cfdad3fbd6d034aa070b55b9768e3601857a5673bb99ae067dd6d43c88b5640d19ec8523670c3cd8e874f3c388b033a3c1f4c67c80ae0f5d8f0197e9cef20f7297d2ee80c86c503133180625306a951e20039debf73c801caa630ba82f4def733a039fb5a7f7adb5fe75b18362b095877673e9581ebb)).1
private def s79 : State := .scan 113358609 213400077 41 3
private def z79 : Certificate := (decode 4096 (inflate 104 0x8a46cc3993e1f9dae74783c7ae1460c30cd89e4ae0d21801590eee679e1e6c743a7aaa5703bb98e8141832ecbcb5519586367d199f0c4c4428f3f374f4c060b037a7e818f186dc7eb38780d2a56319ed3f430f1ee8f1edf1baf731878f79da62ad6edd4783cde6f3d378df762c18d8eaa567ff25a2)).1
private def s80 : State := .scan 113358609 213400077 29 3
private def z80 : Certificate := (decode 4096 (inflate 144 0xb5c1cc2869843643022e97d77458e46e43022b39ddcc301c6e88060cbaa46ae27b75018b8e0f641cd91aac8edd4d3f546ee67e741944a62b05edd4181a6e1830ea5893ca4c5831c33045ba656f94fb3256a24422595303051aea82ab95edd4c318f6c3876463018d295dceeecedacf00ffab05dffc766d1df75b50f5ce817548db13c780c0c3622de75e2e7ccaf2d41ea62b254b30f1ef3b01565ab44867b638b33e)).1
private def s81 : State := .scan 19157604921 36064709571 31 3
private def z81 : Certificate := (decode 4096 (inflate 104 0x7835c283e51c2cecf3c65b219fdf6d83d0b75598f060b6447a00603c3eacfb7b98d8e8c0c4eb2ecf939613ebb3c41f17c45e61c315edeb00de56b81827a675e4eb2fccdd95cceee61f6a741e91adb0ff563c7aec5618b8519d32b00e438e478f4b28f2cb8c3c18a3cfcbabe767fd6f6e33a3f456e)).1
private def s82 : State := .power 3969 6897 13 4 3
private def z82 : Certificate := (decode 4096 (inflate 191 0xdbcf367e698706f9b7a62ae1bd94199eef81a54aa82af53edd934b4314a8ed7e35d38217cbebb0653ad98ef08c50f0f82af4fad879b1a273bfd2c41ef733f022b42a54740c3d823e67b819d5630cab49bde23069d445ab2068cf60e306348618bd9028ddcefaa3b9d8de79b1d0dfd41c6e9a8d752f83fc9004a03d016187955056efa0f714acd6e5f0e8cd2a520c034c8c06061c6e76c0d56fe9f5897d286133301825919acf980116843018399a0d04b423a41e18107e0ccb03e386d726a60a6c9be578b1866a7505738e78fd2a9797cec3e954f6bb)).1
private def s83 : State := .scan 1147041 2117379 31 3
private def z83 : Certificate := (decode 4096 (inflate 69 0x1818b8ec0be3eb6032ea74fa066cf2aa7b241e0cb8ec0e9f43cd8eaa59e359818db954be3e767fec45f1f3b1bdf5aa2cddcc33cb9d54b3c158158c67b1e998f36a99d37542c5ad58cf3d8dd57a2)).1
private def s84 : State := .scan 1147041 2117379 23 3
private def z84 : Certificate := (decode 4096 (inflate 132 0x3af5c163fb79f5b33a9477e127849dd7ebb8852a3b5f633d6085b2faec78631e0627511d89598eee8cc84b41f5d8c5c2ec630f1eeaa56f155cbd6ca650707c5c730cb2c3830f79d78df16a7d6c4a9f3e819b1ec46175fd158de83d0afe6f93bc6ce1ecd5af460798b22796b064ae98af2f9d8c7f97ba3c7b0c3559fb27baa3cddccd778787b536cfa0f0f1a9acd8eabfa2b1be55)).1
private def s85 : State := .power 3969 6897 17 4 3
private def z85 : Certificate := (decode 4096 (inflate 90 0x6de3c1e5d4cc3037819d359bb99e1b6dd511f002caf36e3cfeb9d19150f48d7587061ef3af1be2d4fad883306dc7cb386f3aaa6cd978ecda9aac6e8306065d4b7c90c019212bb3d7637e03de02d97b98578f1752ac606755331ea9e9f15878f33d2de02ab)).1
private def s86 : State := .power 3969 6897 23 1 3
private def z86 : Certificate := (decode 4096 (inflate 49 0x1e303d9ea833d305ee6f41bb9bcb36ca796ead752c0f67a6606dac0f5d8dd82f7379657a5631b3ccc7a6f2cc36d9758c5de555e999e4ab)).1
private def s87 : State := .scan 3969 6897 13 4
private def z87 : Certificate := (decode 4096 (inflate 106 0xdee6c43c5ce8c065b40d2a81ae49f65e7ed69fdeb687a63565ecf3030eb6447a1d760af64104505206122a1d1f192af6f323ff4584a962ef90411b6ee66332d5757ba0e374488449bd3659e1f57168a801bd2355b8ecb088b4543d23618f6405647aec66357e27d86fa80abcee665f8dd1ed54db3d1f00)).1
private def s88 : State := .scan 13292470737 26571600000 2529 1
private def z88 : Certificate := (decode 4096 (inflate 108 0x6045e100060448310e0c78c610861f6a0e189265c310d8b001815ea380293ab300c019588330001129a0039c60964e65e189dcc0311f1841bd4008e4b0010abbcb181126300379089d862270a0030181db85474011d9d8c2db1f003022a00a3cbc071f0006224c0af4e007b288062610d8c8f61341a0d068341)).1
private def s89 : State := .scan 89211213 177144000 313 2
private def z89 : Certificate := (decode 4096 (inflate 132 0xc602bd77f579861578499d00f170620797579b1d0e9e0f03cf03c3045c0d21804250c0363a0dbd9af4dec3c783c6e1e28383062ed0930030f03d73a3c1e1e1e7f5ce8741b7be570822038332c0f8c7b0c82198078261f66ea7970b81e280c6c155ae14783c3c3cfeb9d0e8363079550558b80c79d1e0f1e0f17548d6063bd878f07bd8a0183623300cf4ac3c1e5cf015587b9504)).1
private def s90 : State := .scan 89211213 177144000 281 2
private def z90 : Certificate := (decode 4096 (inflate 109 0x12fd779f5b33a947631da87486c26f03a02d678078781f8261f66ea7970b81ee83fcbc0c144065f9829e81da55600befbfe37ed34ce84067ad84c0f00f68c02e360bbeea7878b9d1e0f1e0f03cf03de74192db221a2033d8d8501c883f066581f1c36b86143cc616ab1846061e7d6ccea51d8c57b1b0b558cdbf02)).1
private def s91 : State := .scan 89211213 177144000 257 2
private def z91 : Certificate := (decode 4096 (inflate 163 0x46e6bdbd08c3072fa1f700134a572ac25f23bed638578078781e79b1d0fc0cd3cd86c17781d79829a438310e888018c00844218d3ea09b43eee9cdacf00f0f03f04c3ecdd4f2e1703dd07f978b82880cbf4e778181bcdad2ab247807806a7f7adb5fe75b3172c18582d2ad61cf078074f3cd819a3ddec3c3cc130d9e0f03af03cf173a0e3735305364df201b565d613b07ddcc14f3c0f00f1eb9d00f170620797579b1d0e9e0f03cf03d71b3c0d37004d2943d93d853f0c)).1
private def s92 : State := .scan 89211213 177144000 229 2
private def z92 : Certificate := (decode 4096 (inflate 159 0x302efeaf3422880cbf4e779070c7d2d2b067bdcc61e0f0f304c36783c0ebc0f3c5ce8f078f5c280305364df2bc58ee51fc24560cc0d2d04bea7b3b051e075e7f5c79d1e0f1e0f03db05de1ecd5ac30068857a2506834ae4559ad87a4750748fdbb2686eb667528ec63b50e0c43a220063003e9695624f68e360bbeea7878b9d1e0f1e0f03cf03de74783c78a1ac88699c2b014b924660ec61ec0a825744d2237eff8dfb4d33a101a215e18a3e1961767606355)).1
private def s93 : State := .scan 89211213 177144000 199 2
private def z93 : Certificate := (decode 4096 (inflate 124 0xc01a215e8941a0d2b91565874c85aadcde0d180e694a86c8a45598465779a0895b6c880604534260cb86271b6e4060df2084d0527d80033c0ebc0f3c5ce8f078f5ce80305364df2bc58ee51fc24560d2c92a0181243051e3f4961b564f04a0aa7b000185701938ad4b6c88699c2b011fabd84c69f77330075fe75b3172ca945e314e92306dd61737606f89)).1
private def s94 : State := .scan 89211213 177144000 173 2
private def z94 : Certificate := (decode 4096 (inflate 146 0x6c69780e3f49a6a180124d37ef5d3001d910d06a50c2110eb66980c0018660c0609c80e520c990626663034ed810d8cce807070051a1750a83b93ef731b0e212ce0830df2e5d0fddccc86c2b014b924660f90635c801179780ec8838841e694e1842b4feca10039cc08b830032690c02c3412b9f690608bc629d248cdea571096063155e9218061086180e210e0601a310dfb4dc017e0c4398362b0d04dadf7733cfb0c)).1
private def s95 : State := .scan 89211213 177144000 157 2
private def z95 : Certificate := (decode 4096 (inflate 177 0xf0301821d190c4bc001861c36890a600026418006fc180c958023a0c88ea06106c0c6c032688c1c314ead802273b31d91071fa756e5e00603001922066d644060044830c09100e6f8094cee7263d942a1bb50300060001849500186180c01159918030c0914865d04a0d0683412e145febb034ccc179604e623438ec60314fd6818010aa4eacc10e8c8625e000c30e1b448530001320c0037e0c064ac011d064475030836063601934460e18a756c01139d98ec8838fd3ab72f07cba0941a0d050abf7733c3f00)).1
private def s96 : State := .scan 1695013047 3374593200 487 2
private def z96 : Certificate := (decode 4096 (inflate 114 0xd338560297248cc1f20c6b90022f2f01d9107100c7d2a0c3bc6f20f7297d2ee80c86c5031331806253061837a636956420314e92466f52b884b0318aaf490c0336ad84c14e845026514854a6230dbc98067898495a9d19bd4ae212c0c62bb5688498210c6a74660f90635c80789821821140868321bc45830253c3300f6dd09)).1
private def s97 : State := .scan 1695013047 3374593200 421 2
private def z97 : Certificate := (decode 4096 (inflate 127 0x4b6c88699c2b014b924660f90635c801179780ec8838841e694e1842b4fecfd42ea0ab63780077a9d00e37790c3023f329cd8f3d93630064c0c034bc071fa4d350c009269818636ac268256838326a60a6c9be578b1dca3f848ac1a5925403024860a3c7e92c094cfe0941ce4b2a5178c53a4919bd4ae212c0c62abd24300c210c301c421c0c034fa0941ce060fb04)).1
private def s98 : State := .scan 1695013047 3374593200 373 2
private def z98 : Certificate := (decode 4096 (inflate 110 0x23f329cd8f3d93630064c0c034bc071fa4d350c009269bf7ae9800ec8868352861088731ae161a0a207eeead00e950d9148ab308caef34112b6d9100c08a684c1970c4e36d45be802a52430af6c3412f1de7ac0065fa73bc83dca5f4bba0321b140c4cc601894c1aa5478800e77afdcf2007dd85d41eabf6ea01bf27)).1
private def s99 : State := .scan 1695013047 3374593200 313 2
private def z99 : Certificate := (decode 4096 (inflate 122 0x71083cd29c308569fd942007398117065620d07c8c62872b006506108604600d2f8fcaa0369a82bcb3e00c48a1b79305243107a6a0c19d6978031fe28dcd62129bcb021dad984e2736ca2c50071f000624957a0d04ac847faee5f5ebd4ae4559adcbe1d19a54a4180699180c0c38dced81aadfd3eb12fa50c26660304b32c6f93d86826e07bed63a5)).1
private def s100 : State := .power 4695327 8857200 19 1 2
private def z100 : Certificate := (decode 4096 (inflate 161 0x1719e0c6de01878781bcebc0300306b9d00f0303c53c0cba8ced1092b06e7a615e0c0df228f800c764404500600c54b032ea9b415f60f9e00e86c08845f42300018ec8808a00c018a607d2d2c407cf0c2868341f2318a1cac0194184218118034be3e0ca571ea0d16fd9460060ebea1f055997dba8c86c720e18920323e0389cef792b85526760193030011c0c4606108bfb180106ad48a1517910180117b220c180003000607e80d42a0ab63afdee6f0fc00c9b3)).1
private def s101 : State := .scan 107992521 212572800 83 2
private def z101 : Certificate := (decode 4096 (inflate 107 0x42a81b9f7fc6fda699d080c0690c0ac2a0ec4233fbedb7220fc199607bb0b55b576887434231fd18973f6a0f2ac2549486f68cf0f173f01e1a33c0780e9e79f903c3d90410b08f7733c00f633a3cf03d71e77eac177ee0f37cf6f903d08c569f457131b781e1878b9d1f002b03305543033c7a561ea6ed104)).1
private def s102 : State := .scan 107992521 212572800 71 2
private def z102 : Certificate := (decode 4096 (inflate 122 0x61248cc1f20c6b90022f2f01d91071083cd29c308569fd942007398117065620d07c8c62872b004ea7d41a09bc1f673c7e7fb85780f078f079b1d02ef00668f1b70f03c3d0aba0321b140c4cc601894c1aa5478800e77af18d8a13412b35690781e62006c741b7b35e9bd878f078dc3dd1f75b50f01e0f1e0f1e2e03db003c3c0f0f5d5505628f693e)).1
private def s103 : State := .power 4695327 8857200 23 1 2
private def z103 : Certificate := (decode 4096 (inflate 152 0x1b1bfa83018f0c2bc78078f0315ec10b41f5d86f3a3c1e62007df995d3d9db06032e70b5725def35bce3fa312e79851aea98d59e3eb8d00e67afc244e54aaab00315a70600e55edb9462246f93c461a1976baa635621fa0797e0c43a72308a72eb10a95c62b3ac034c80112604924a8088d66520031c1ae8c09580001ab3000e7630cc0c281e38a8300600604b2b9d68845615249142801b58c01a643787c16a150a82b81be03e959debb)).1
private def s104 : State := .scan 136164483 265716000 47 2
private def z104 : Certificate := (decode 4096 (inflate 129 0xfc057aefeaf3422880cbf4e77907b94be96c1d850585d818b8fc81ef4def7188780323661d8410b80f77335c115984e2280cd295d2eee66e15e01effa0ff3826ac114b3d6f68cf2e01e6dc0ebcffc155ecf6ea6d86cfb50f00e9edc3dd7b2e2ca7d76009a4eab18655a4fd03170e171003bdcc5584fe48f0798879b00f2ea91acc0c1ed19e5c1552b185c2bd758dd7b2e)).1
private def s105 : State := .power 4695327 8857200 29 1 2
private def z105 : Certificate := (decode 4096 (inflate 126 0x1ae7418786001b11cea23061c3a7ea59ecb460c1e2bb3d6c0a3bd4b0c33db565c5627aef05e40c4422595306598d3f82336cec6a152a3b1f1bc1569d2066081997e66ecae67775ee6e7b6acb8ac4f5d8c578f03c62abd24300c210c301c421c0c034621bf69b802fc18874e46114e5d62152b8c56758069900224c09249501cd55416a15055a70fedd4f95d1ebb)).1
private def s106 : State := .scan 145555137 283430400 59 2
private def z106 : Certificate := (decode 4096 (inflate 109 0x3c8acc2711406694ae977733cf2e01e6dc0ebc3c3cd8f05578bdba8dc2bc03dff41fe4f2e7ab22dee6f004d27558954c5c9b44783c7b8578078f1bb64cf6f61ed19e5c1867c6d118f363a1d3d6b3c07a46ab51bdcce9e1e0f310f3605c0ba1f5dc8a3661cc9653c3c1e621e7892c18d86cf3dda1303079b54ad8e)).1
private def s107 : State := .scan 145555137 283430400 41 2
private def z107 : Certificate := (decode 4096 (inflate 148 0x78a1a670ac052e491983e418d720045e5e03b220e21079a538610ad3fb28400e7301bd69a82d1dfe878a1af198846ea430c821798efb58a3061e7d6ccea51d8c76a1c188744400c6004221140034fe826b0fbb99e78b583c038578078781e79b1d0fc0cd3cd86c17781d798261b3cf2e03c60b636148760786fdc1e03da386ffb732200a378b0b5ba7dba9e7868cf01e03a79e7e40f5d5ee8fdc3c03c7bbdc0616fab30f0fb00)).1
private def s108 : State := .scan 4512209247 8795199600 43 2
private def z108 : Certificate := (decode 4096 (inflate 106 0xf1f1bf69a674203442bd128341a5722acd6e5f0e8cd28314682d4174cf7b9863dfedcfbfe37e0c300df612e9bddccc3c0c3231883f08c28da9d5937e8f4b3ed43c03a7b70f75ecb8ed51184d275589548d5653f43dd1e0f1ee15e01e3c6ecc5510cb8d86cfb50f03d235806275c32ca0060c6e9958df27)).1
private def s109 : State := .power 4695327 8857200 37 1 2
private def z109 : Certificate := (decode 4096 (inflate 178 0x2bc3d81a1a61b11683ebba1d81583147e199e7888d0e8f8c8548601043bd44628c8acc27114954d9568b7b98d80c67aa85f6b75e1e5c1340c638ac877737818f7478f6a6ac7ba3f0ccc781efb3757ba0dbc7b603c079881e187535650ed1783cdb81d787879f64f03dc283e19043dd44c03cdb81d787879f64f03d73c060aaf57b753c3cc43cd81826f03cf2ea9b3b278f173a33b56f55a0dee675e60986cf3de24ae0777318f79d1e0f1ef035603dbabc86986dc9977878f7542c1bc3d466618d9e55330f752ab)).1
private def s110 : State := .power 4695327 8857200 43 1 2
private def z110 : Certificate := (decode 4096 (inflate 88 0x30f4bc1f5d8180d2a565d8b0f90faecf0f3c5b1aba78a8ffd1e3d71d50acf037f0cc28f834eb1c590faec62e0fcbc5074c599e1e6d69f9587a98fcff70af7d81590eee679e1e6c743a7ad786704f36e1e0c31e02ad71b3fff01559e2d7ca3787a02ab)).1
private def s111 : State := .scan 4695327 8857200 41 3
private def z111 : Certificate := (decode 4096 (inflate 101 0x360af5633d30182b73f46019ea6787aac6e8c8ad4a1d1a0c0c5d53657b3dba8f1ee15e01effa0dbda56ccf59e069bc3a55235f61de6c743a7ad6780f48d5a8f6ef01e3850c70cde1e3de7602ab3c5acf4ab0f3378ab33e018f4ab18b8dbc3d752b5c6cf2a96ea88f19879eeacb02b0f754)).1
private def s112 : State := .scan 15076694997 29950888000 317 2
private def z112 : Certificate := (decode 4096 (inflate 95 0x76f4230c1cbe87dc004d295a2b0a025f5ebbfabcd08a20301833c4c24ac0ca541eb80c9c56a5bf08496249f1bf69a6742eed5a9d5abf69a663063065d523f6d7f9d6cc1d56085899d4a3b18af6374929bf69a2037d20600d2f9498f625897ca71c6001ca786601baf64104)).1
private def s113 : State := .scan 15076694997 29950888000 271 2
private def z113 : Certificate := (decode 4096 (inflate 106 0x3bd6daff3ad98b9654a2f18a7492321895541a23f6ea03cfad99d4a3b18ed438310e888018c008442280069f504de1f773018107e0ccb03e386d726a60a6c9be578b1cfa82670fbb9870eef5b6bfceb662e59528bc629d248c8628d5055963c003004469da083d701938ad4b6c88699830c768b099dab20)).1
private def s114 : State := .scan 15076694997 29950888000 225 2
private def z114 : Certificate := (decode 4096 (inflate 105 0x10e95c1a74038dde430c08fcca73638b03e01613897ddd7fe75b3172ca945e314e92466f52b0348619612b216900cbf69a674203442bd128341a5722acf12d2af79cf0191f830c3072fa1f700134a54364522ac8cdab20b09b93eee607066581f1c36b935305364df2bc58c32ea98da55c539e0ddab20)).1
private def s115 : State := .scan 18250736049 35941065600 79 2
private def z115 : Certificate := (decode 4096 (inflate 107 0x1a2ba11860e5f43ee002694a86c8a455984657791d0648641412b1a691fd73a30c1a7fbdebabbf0f40616c6b33ce8108c7f4625cf30a35d53682b72cc18bbeaa59d48437a63056a59806c6dc4ae67afc20631d04306ceeb1dafe3c00c0aac110618991832cde98b028f8cc34b229218016018f52c18f1304)).1
private def s116 : State := .scan 23011797627 44926332000 49 2
private def z116 : Certificate := (decode 4096 (inflate 118 0xe8095ccf5e315ecb961483781d78781870b3d4fe2559833c637fd07f9876598d64e2c156fd2061bc78074f6e1ee8303065d5365974819448844b2a6f82170bebb1830e7558854ac3d057e6d30b8801dede07b6f4d9b93c19b0d9f6a1e01d3c3d7548d5653b28c2857fe6cc566008b4541f023346063622ca0e54b74f3dd54b037958df2e)).1
private def s117 : State := .scan 24598818153 47921420800 43 2
private def z117 : Certificate := (decode 4096 (inflate 134 0x1f2dbc66211baa1cae0d3a01c6ef2186047e6560a82f91ef730a1ab13f79520c70a0c797fdb9910051bc585add3edd47c6eb10a95cccc67aab2adee6f3cb8079b703af0f03067c112afb5ba0c783cc43cd81826f4c56b87834eb2ecf939613ebbbada87ae7403de62f89e4222d150037a46ab71bdcc775b50f5ce83d89598eee60a78783cc43cf1258064b67e56300306f9207e88df27)).1
private def s118 : State := .scan 793510263 1497544400 41 3
private def z118 : Certificate := (decode 4096 (inflate 107 0x1be7597cb18dab2e2fa7d763c8445a2a006f48d56e37b98d817430e65031ebb16018636a9587b992b1bc79da89dcd913c780c22d21802050c31a9ab00cf5e1c460d3ac71643ebb0de74783cc43de46d09e3c0611690c01796a0f4fcc61ed1c01063de1db40cf52b4f8c6c060d897879752ac36dbaa18d9f00)).1
private def s119 : State := .scan 793510263 1497544400 31 3
private def z119 : Certificate := (decode 4096 (inflate 152 0x1baf1e11a034aa02ab56cf1e2e018466b38a8a8c6f9056b3f5b7349d56214315ec9caee7777721dd637c9cb49f5dc8a3744c345c0dfc78bdcce9f5687cec1e664ae67afc24ea4300821691eee6618f195fc780181558216dbebb03a7b70f7e05ca303147c02e2b77733c32ef1eb9d00f3f207bd2d59717d3ebb0f436b861d81683ebb1eb8ef61e3df1171871ba79e2e74783c7b0240cf4cebc3cb9e02ac0c71d6e8fd1182ae98ae958fa55)).1
private def s120 : State := .scan 793510263 1497544400 19 3
private def z120 : Certificate := (decode 4096 (inflate 147 0x5de18fef00600c379612748064440c3787aed8f3c0c452152988f7556943fb7500608cc1f211ce3e9023e00044400c6004221140994521529bb424be779e830fe55821711eee678f1ee8397d2e491983e418d720045e5e03b220e21079a538610ad3860072a9b5415e41f017f24f76ea0dba3e76319e31e6046c1806999827f043aabecec09ce6211baa1cae0d3a01c6ef2186047e6539b198761412e09ecef52f0f9db3e)).1
private def s121 : State := .scan 134103234447 253085681200 31 3
private def z121 : Certificate := (decode 4096 (inflate 101 0x16a1e06030c303c05953c9245a2a1e81b527907a16f55e8fe4c1e85bd5598ecb088b0de1eab06006c4bd939a27a6740737245bb2b0e7401cc95dceee9cd021061d83067ac383c97325603bba3a06e99606157318f605e183e2f88bcc3e84c61e80ac060c69f185db7c560180d2a56bbe016e)).1
private def s122 : State := .scan 152556453 297176000 59 2
private def z122 : Certificate := (decode 4096 (inflate 129 0x38e52a3b1f19b565cd57dadd3c03bdbc0f7d91e7f15caf6ea79e6c0c13781e7878b9d1f042f17d767861c3b231883b7a0ad27eb6d9e79700f36e075e1e1e6cf82168bebb1ee15e01effa0ff27973aaa0ac29e3c3f23cc43cd80797548d63873062e383d903c6cec743a7ad6780f48d7d8779b1d0e9eb59e01f2758cf60f42deaac66c743a7ad67bc4958f03079b54ad8e)).1
private def s123 : State := .scan 152556453 297176000 43 2
private def z123 : Certificate := (decode 4096 (inflate 130 0x1e06996070cac19cf35b33a947631da870621d11003180108845026514854a622061bcc6a0ab7a7800e9e79b03347bbd878798261b3c1e075e079e2e74783c7ae740b85ce874f0f01e7801b1d06cf2ad05c9d8ba878f6c386ffb73ef31ec612b2a4621e03c078f5ce8f3c5d76e1e3db05c03cc400d8e83c4c25b9483c3781e7878b9f80f0d19e03d4560ec2085741d9c3f00)).1
private def s124 : State := .scan 2898572607 5661202800 43 2
private def z124 : Certificate := (decode 4096 (inflate 144 0x786acc0039d8c33030a078e2a0c01801812cae75a211585492450a006d63006990c2450a9480c06001847f4e18990018c00de0f64104a0d05c49f9eb1a6e009a0f6405f6bd9c3d0aa3e321418f2c1cdf27821ab66374f3c0f7d9babdd06de3db01e03cc45ce0ab40fb751f2d984e2280cd295d2eee66e171003bdbc0f7d91e3d608582faec3c1ed19e5c03cdb83e5c99b3df66a3791b3079133d2ac629e7baa99f04)).1
private def s125 : State := .power 8029287 14858800 19 3 2
private def z125 : Certificate := (decode 4096 (inflate 145 0x7bbd8f0c75fc7801bd3655a4679af83f0b3d4682bc2cc0ca15fe2343a3bd608c59ecde1d91f84b8cd518444642615ebaa6cab13b7578f061f8e1b5c9a9829b26f95e2c7728fe122b06963050f23a83217edde0062efaa9675067b1b888df6b7461825733d7e12752181410f1b30f030c287c90afd13ae5295f6b75e62261388a4aa6cab45d9586cfb50f2b10a1bcd958cf6ea780160660f310f75533cf6d5971589ebb)).1
private def s126 : State := .scan 184673601 356611200 31 2
private def z126 : Certificate := (decode 4096 (inflate 143 0x3e674203442bc3147c32e235a43070af00f0f03cf363a1f819a79b0d82ef03af304c3679e5c0783cb85ce8f01b7800f1703c5ceaaa82b1473c78a0e8747c6428300690c32085807bb9981effa0ff382f207ad61e80d58b6f733af310f360609bc0f3c6de085f4faec6e869bc3bac6f939693ebb18a3c1e3dc2bc03dff9b31278f631dec3da33cea591b4478c5de1e3de7602ab1ba3c1863aa1651e3d71d50b15d)).1
private def s127 : State := .scan 4247492823 8216916400 31 2
private def z127 : Certificate := (decode 4096 (inflate 133 0xf0c44adb644030229a13065c3138db516fa00a949222060045f4310f34e2732d836ac011a01c880c06ac41a72601803e4104a0d04ae447faec3c3171def7188780f01e3d73a3cf1757bcc60ab50ff26b10a95ccf5e31b7410e75161ca9a5b446621e6c0c13781e78dbc10be9f5d830f078318332ec15ec9cb89f5d8c5c19d78b9edc5b5f3b180de558c70a79be31d0cf756379ed70)).1
private def s128 : State := .power 8029287 14858800 29 2 2
private def z128 : Certificate := (decode 4096 (inflate 152 0x1ba0c1944880c51f272ea7d771f95caa02dd7b99d070d30db8b0be7601a54aac6add1e3dc28c221126f4d9d93c78e16d5002b3bd760383b1a55015e9f5b28cdb878f78d5585dba8060d88b36e37ceab16f568bdbabc7ba1a61388a4aa6cad17b751e3dc2bc03dff41b7b4ad97dac5c70a8b81aaa580faec63853cb9e1edd7bf35e3853dda0f5678351fe8ab4bb75787bcebde02ab4bb753c3d71b3cf768314f7b34658b8dbd3e2c3ce98ab)).1
private def s129 : State := .power 8029287 14858800 31 1 2
private def z129 : Certificate := (decode 4096 (inflate 132 0x914362d4c5697ced0e6f2accedd43ab6a6ac3c06257465585dba9830306c45b1f3b5c6cf2a9b27b2131b56dc80a04ae98af2f9d8c7f97ba3e98ab2bf27eac7b71f2cf061be48cedd4de7554d97b9851fa24dd50b10d8b5315a5f3b0f5c6cf3c4fcb4be763787ae3679e6f8b93eb62116056a7cec630f0f5df0059bb99818e3ab36e552cb8d9e552b1e1e35359b1d561e7a966a6ab)).1
private def s130 : State := .scan 8029287 14858800 29 3
private def z130 : Certificate := (decode 4096 (inflate 110 0xfc30a15ff9b2359e1c3da387647e12e335458c3c1e621e6c0c137a62ab09d94c0c383e3556b76ea32d41e3dda0ed670de75e2e7cca6ddd63634fce567ffa3c7ae787b97d14bc6af8fad8db87a7ef377330f188c939dba806f2ac62e7552cc3c669f959f00d77955067a66bbeae981bab1bc7a599e57abd5e958f754)).1
private def s131 : State := .scan 8029287 14858800 19 3
private def z131 : Certificate := (decode 4096 (inflate 167 0x2df8ff13b753c188a42a531186de4c1490c41e9a830675a5e00c7f8a3735884a6f2c0876b661389cdb28b1401c7c001863cc6a1505c91f688f7591f92f03051f192a91bd2cc7b61ceab10a9581b4a560bbb99f07a15ff9b3158e1f42630348600588981a7e8306bbe405b3dadd1f5fc7f462514c34155e477bcd622189543d5c6f6ea619f6a1e562152b03694ac17774922d15980f64ec9b387a8a61b716d7cec630f1ee8fe5161e06f2ca35dba9559bcee7f379d9e6f72f3b0fa55)).1
private def s132 : State := .scan 44088814917 85901288000 43 2
private def z132 : Certificate := (decode 4096 (inflate 121 0x786041f8332c0f8e1b5c9a9829b26f95e2c619a9d415ce3da38c31d78cfe3f74e8ecaa1f0b70d9800638f8de1eae43fa006008886255035b7486e9e01dec60188a0334a592faee1ac08746b0cbce90dd3cf36060ad8615ec10e3513c0325b5290c08ae27773320f42bf9be4ef1b3b1d0e9eb59e07b2078cf4ce8f078f5cebde2acd8018ab958df27)).1
private def s133 : State := .power 2320463943 4295064400 23 1 2
private def z133 : Certificate := (decode 4096 (inflate 115 0x3f34de0c4fcdaee6f42b15a7fb862df0576598f0c39d562152b034860885b3b1d06038563560615eea5566f3b0dd01dbd08c3072fa1f700134a54364522acc218d55a0af3b01e1e6dc0e8c83f0a2c0f864113b3d61ceab10a9581b4a560bbb99ae361b3ed43c03a7b0cab49d94618b6357523670f47e574c59862d74656575aebb)).1
private def s134 : State := .scan 2320463943 4295064400 29 3
private def z134 : Certificate := (decode 4096 (inflate 120 0xfab54b6c3065122112636ecace77751c31479fbeddccf3dc6431762e2f9d8f1705815b5355e6ad7a300b9d1fdd5ce1c786f0f1ef3b01558ddbb1e31c431aae2f9d8de1e1ebbcaa5767aefe056bb161ea8386c5a43002d2f9d8f15e1edaa6c7dadf241e18bbc3da38632ddd17952adcedd4db3c0d3e4f0f27c61758795b53561e0de7a66bbeaf62)).1
private def s135 : State := .scan 12141171 23232000 31 2
private def z135 : Certificate := (decode 4096 (inflate 102 0x6cf8dd12203798ab49edd4f07b4679700f36fdd5ae1cf16a1eb9d00f363af5d5316a6d1c6c367da878074f6ede33d319e2d63dbe337d0660cb8ff2f780aac2edd4cb8ff38887b17d03d79bbbb3467cbdcc6c75ed4df2f731f927c5f1f3b0c7e4a6365ee61479e95879752b0f13ee04f8c768)).1
private def s136 : State := .power 527877 968000 23 3 2
private def z136 : Certificate := (decode 4096 (inflate 177 0x33db54b28fd347ff4f0b352a3b5fc787a0305569bdbabc8acc270de91aad96f733a7ad678a5477baab39bdcc6c38556c6f0f7afa0312b065d8ae2f5dffd1e3d77c00ae2f5dc8a8cb171b7a7c583dfe98e8c034f92148d7c1f859ea7b1abb042ba0e7b826f03cf0f173f01e1a33c5320aad37b7579150045eaa574bbb99e7830646310767c10f351b5e8c02e7479e07ae79b2b59edd47831ee8f1eb8f1aab6bb753060a00c6dc5c5f3b0c7f97bdb8b8be76b8ff2f7b71717cec034a955d9a32c5c6de9f166f8ab)).1
private def s137 : State := .power 527877 968000 23 1 2
private def z137 : Certificate := (decode 4096 (inflate 154 0x1f8186f3c2cc6f3c0f5c79dfab05dfb83c078f77baec10bc0f77332894655b2def448844b2a6782af3a4674f5acf00ffab05de3d971baa20c95ca954ac07b7532980c51fe8bd3eb653cf1c29e6f8af2f9da2218fa395ee630f3c5cebdbe397d1ff478f5cf0f589f5b12a598787aef80266f8ab0f062951dafb19eb042d97d763c03a7b70f7e01e36fa2822d5f6b14f00ef6f03df66eb885541575d219b7b460173a3cf03d71e760aaf67b757cab)).1
private def s138 : State := .power 527877 968000 29 2 2
private def z138 : Certificate := (decode 4096 (inflate 93 0x7464a00d3e2b0bd7606a337bab8d5717cedff47d1956176ef019b536f7571aae2f9d862ef0f1ef1aae2f9dbfe8fe5189f6b170af5d637b115a5707634fce4fb58a3cf16b9f9c9f6b1479e2d74c5717cedff478f6f8c5b298c18f52ba3d763318bb1bcf54db7ac0ab)).1
private def s139 : State := .scan 527877 968000 29 3
private def z139 : Certificate := (decode 4096 (inflate 56 0x7ddef6f003159fc879a9aac2edd4f0f5c6cfa62c4fad8ec9e27eb3773053cf36a965329e3799a7c630f2b0f6d5300dd563319b54b0336f3d4b2994f4f91e55)).1
private def s140 : State := .power 10029663 18440400 23 1 2
private def z140 : Certificate := (decode 4096 (inflate 173 0x30f4a2303787ae93edd5e4468747c61ea0ade9e5ac61160c70db6ee8ec431ab53eb6067892c3dd19288c41f859ea64156fd21e69edb6f5603dba98fcbdd1e3dbe2ecfad88556e7e5a5f3b3b3022ca3c62e3bdee310f01e03c7ae7479e2eaf798c15e966de73602b1e94c271778931a7d042c37d76374f3cd81826f03cf0f173a7a0ab4e9436db6f686d1328383b1a550166fa06e8f1eb8d9f0c4dbb9990a61f4cacaf5d879e3853dda0b4be76792d41eb7b56ca60b0317d1ff47f28c5670f19adeab)).1
private def s141 : State := .power 10029663 18440400 29 1 2
private def z141 : Certificate := (decode 4096 (inflate 99 0x19e28c8981a7e667dac5c29eb02acf7f97ba3e98b33eb61e1cd55330ceac9f159e2838530e98ae6f9d86385b5431b6ee6f3c70a79be2ccfad878378f13e4cbb1ea9e7a99edc638556c6f0f7abdccebcb507a7e5e5f3b3c96a0f5bdab651855ce96719819ea9b67958de7b19b5a8cab)).1
private def s142 : State := .scan 4382962731 8409984000 29 2
private def z142 : Certificate := (decode 4096 (inflate 119 0x3e0ecf2a95cc6fb58a0e0daa9675211190c1be5d042b98df6b17781d787879f64f03dc283c06cf3de26085c07bb9bd309c4530cab0dd97231883f08c36e8218ea2675e3c03dff41fe704d582295f6b170af2d41e3dda0ed6786c5a43003d59ff2f747d315e5f3b0f5c6cfffc3d6a7d6c06257465585dba9e1eb8d9f002c2f9d9ffb11587955)).1
private def s143 : State := .scan 190563597 350416000 29 3
private def z143 : Certificate := (decode 4096 (inflate 88 0x3af0c71060db8b2be761e5ceb780b78192b95405baf7379e2d63c9f9657cec3c0c19e55331ec7a6780add1860adfd156376eaf5c6cf3c3ced0667dac5de1e3db1f32ab7731d0cf36aa6dbccf2dd50de1e3d2ac3c3d4db7ac0ac3c1bcf4cd77954acf5)).1
private def s144 : State := .scan 3620708343 6657952400 23 3
private def z144 : Certificate := (decode 4096 (inflate 150 0x1ee8306bbe00561e18f195fc780181558216dbebb0f1e2812b95405767d6cb819f0231d02118f01b564ed8a41e23b5fc7ea37b5640bf5b6c0875b2233861d320ac69e33cf2e01e7a6310767c10b45f5d878317430db8ae6f5d8de3d1690c00f4fb58bbc3c7b63e6556ee60467a6585f3b3ff622b0f78ab07bab5c707634aa02cd7b98d9e7b6dd50de18ba5d8ac6f5d879e3853dda0b4be761e0de7a66bbeecbc3cba958783799a7d62)).1
private def s145 : State := .power 27783 48400 19 3 3
private def z145 : Certificate := (decode 4096 (inflate 102 0x3dff41831f4be76019ea58aa98254d5b2b0cf75431b5a7c665f96370cf8018f6d1607c08fbb33c182d911e807a03057f4f2d6308b06386db7733e1b16a62b4be7606554ac3d71e32bf8f006360aad77b751e0c8b76ae6c0da235c6cf3c3cd9f0c3b4f4314718df16a7d6cf0206b07e961f4ab)).1
private def s146 : State := .scan 639009 1161600 29 3
private def z146 : Certificate := (decode 4096 (inflate 69 0x75eb857a5c1f3b1e6d541bb9bcb7460dd56876ea65cebd2b03d761e55861867a5c1f5b6cf3db54e0fb5ba79e6d52e0f9d96b5581dba8f3d2ac32e75581dba9e3db54c1670f3d4b2ea6f3d9ecf5)).1
private def s147 : State := .power 27783 48400 23 3 3
private def z147 : Certificate := (decode 4096 (inflate 60 0x3aac62ef0cbbcae0f5d9e9bc336f2b83e76b5bd4b83e763d6ae8f0c33cf4b83eb6dacf3633d4d0fb58a79eeaa70bdcceab3c33cf4b83eb65798855385ee636a9bcf4ab)).1
private def s148 : State := .scan 27783 48400 19 4
private def z148 : Certificate := (decode 4096 (inflate 71 0x1bdcafc4fb1878f52b7d46ebdb1161e0de7aa6d9aeda9b018cf571bb998cc3d8dd3cac6f3da7c6780b0df27e5531dc0c6183795c1f3b3d536c390a8ddccc33af1ea5707aec3cf52b1bcf67a5587cada2)).1
private def s149 : State := .scan 27783 48400 13 4
private def z149 : Certificate := (decode 4096 (inflate 219 0x786e863c1bc3d0719b1aba5f5f3b030de3c0c5c2bd5ecf62a0f802567b748e5315673b28c2858d5594def6d0f37a6caf0f9d9bf537b9d8c6af7baed66193facdf84f78a79e7ad6a97cbebb0c4dc3061be2ad66f730c9a5a3787ab09edd4062f7aac19b564068b38f87ed647aecf03f6b83d7637793fa02ab6eb650cf06f1e062ef035bd5a1f3b1e3f2374341a438e3abb986c0a00c51f002caf9d949ab97c7ceda9ac0312b065d8ae2f5dc1b8eac1edd8c0375e95a7e66c468926ee6f1e3fa80ca9832d908b7ea0ac8b3032857f88d0e8ef5823167b3787647e12e335461111909857aea9b2ac4edd4f8fd5a1f3b07d973e4cbec6ed5)).1
private def s150 : State := .scan 624478491 1240450860 313 2
private def z150 : Certificate := (decode 4096 (inflate 97 0x18c057aefeaf3422880cbf3053d69558020fc199607c70dae4d4c1cd98c2d8003c9fc6fda699d080c0690c321258185e7e37ed34ce85fcd21806108dd50e57060c1be41710648a0deaf30c2ed042c4cea51d8c7f1572f8d83270c79b4e4c06089711600c86d55012a5583e4104)).1
private def s151 : State := .scan 624478491 1240450860 263 2
private def z151 : Certificate := (decode 4096 (inflate 116 0xa5032db5fe75b3172ca945e314e92466f52b8831e4750788fdba8f067bfe37ed34ce84068857a2506834ac029e80d41dc3f6ea051830f3eb667528ec63b50e0c43a2200630021108a001a7f413587ddd348777adb5fe75b3172ca945e314e923051aeaa82add1e09bd3b4107ae032715a96d910d33856023f57a0959a348034c0fb27)).1
private def s152 : State := .scan 624478491 1240450860 229 2
private def z152 : Certificate := (decode 4096 (inflate 111 0xe736cc5cb2a5178c53a4919bd4ae212c0c62abd24300c210c301c430d05a83917edd4f75b072fa1f700134a54364522acc232bbcd044adb6447c0209413da7ddcde83e0e5f43ee002694a86c8a45598465779a0895b6c96e82504c69f77305c7a083d701938ad4b6c88699c2b014b924660f90635c2825614d20fb02)).1
private def s153 : State := .scan 624478491 1240450860 193 2
private def z153 : Certificate := (decode 4096 (inflate 129 0x383e7b26c600c9818069780e3f49a6a180124d37ef5d3001d910d06a50c2110eb66980c0018660c0609cfca5523a854156d43fb753cf0b94be9774064362818998c031298354a8f1001cef5fb9e446c180699982f2c09cc46871d00a35d536b4d4156883fb750181a54364522acc232bbcd044adb644030229a13065c3138db516fa001830dab2784d04ac6da403c7b5d)).1
private def s154 : State := .scan 624478491 1240450860 173 2
private def z154 : Certificate := (decode 4096 (inflate 126 0x6c3830c26660304b23359f30022d08604500138bd526f34001cec191183c72b20001c7c194e1844375393069e72600c062bf4d434c21b199480061160003224c0893022806000c33d3b30185d50ba8542a0b45bcf1ee8096063155e9218061086180e210e0601a310dfb4dc017e0c43a72308a72eb10a95c62b3ac034c80112604924abd82506825d31bf9db3f)).1
private def s155 : State := .power 32867289 62022543 19 1 2
private def z155 : Certificate := (decode 4096 (inflate 144 0x3a35c10860af0f06f9d8c1bc1807cbe1cc363a0e0c7830b80606f2fa0e91386001a7e5a01d2211790c302ba5b3bcf64b26f9574bc779ecb01979aae703033aa2f6825b37bb99e7878a0c011c9206181a53600dfebb034bc011684458312fca01ac880306ea1d91834e5800388302612901ca60d0801c4258180301a9d0631eca0c308c0018c008341e39070c490191f01c4e44d5b0d0682576d1fddccf0fc30c5b3)).1
private def s156 : State := .scan 755947647 1488541032 83 2
private def z156 : Certificate := (decode 4096 (inflate 113 0x1529d7bfe37ed34ce84068857a252a98da55608f018233f8fdd3b4107ae03270deb4aac5bb443a1b552cea7bbc54685aac33b45e3c53c3cf4b781f6a01b02d7ff41b1f80f173cdaac31da38019b703af0f0f3ec9e07b850780f89058ec620fc2cf51aac317781d187879f64f3c556061e7d93cdf156063c3d4ac1e5987aab04)).1
private def s157 : State := .scan 755947647 1488541032 67 2
private def z157 : Certificate := (decode 4096 (inflate 176 0x78002440603000619bb6c2a581861c3a580c0600e66309a002230ea001801076300221240c490c1140041f212c1800e9cc389cecc139854369cc0ba302731aa742031b6f946227644003001793043580c006535071086d3a81088318e6706184cf4260000c276c08bc2000c0890603061a9d42a150a854156e91fbdccebcf95e2c7728fe122b069649500c0921828f1fa4b02520394ed69f2d007aa9314004440d3fb0d04acfda41e5c188d08c3072fa1f700134a54364522acc232bbc6f48ea0d91fb753f00)).1
private def s158 : State := .scan 953151381 1860676290 47 2
private def z158 : Certificate := (decode 4096 (inflate 123 0x1e2efeaf3422880cbf4e77907b94be9774064362818998c27d04a0adbb03170476bf8fe88c50f2382ab90fe8780c186d52b95ddccd778f00e9edc3df8078d2958aeee61e8cf2e0c8c620ede82ae3a46f1e621e6c0c13781e79754c556737b985d8cf078f70af00f7fd7b272d27d760c3c5a87ae1400c19f272ca0c1e3d70a30616f558c1e0615e958df2e)).1
private def s159 : State := .scan 1018885959 1984721376 47 2
private def z159 : Certificate := (decode 4096 (inflate 137 0x740a033fbedb7220fc1030f605092b92ecede3db01e03cc46e3d3e4b501d016b3c03c3c0f86424ae737dac5c19767c30ea7e76b9d00f08cd65863d97174bebb1eb9d00f3f207bd37b82af3a4f01850b1aaf27b7532e1c2e20077b7bcc556537b9857878b50f5c2801bc8d5613f40c53c3c1e621e0c1d4aacc6f737dd6d43d73a05d5236c4f254ccfee171103618783da3a62ac606177954cd70)).1
private def s160 : State := .power 32867289 62022543 31 1 2
private def z160 : Certificate := (decode 4096 (inflate 185 0x1f03459c7ae38c76a1c188744400c600422114099452152988c36f260a48620f4d41833ad2f1ecba09413897ddd7b984e2280cb815d6eee66b819e3dc2bc03dff4031b765673bbb171ca531e6cf4da230f16a1eb9d00f363af64e5c4faec0d9ab5e8c0f235601a6e1830ea59945c6acc1e3d754d9687d6cb823307c831ae4008bcbc076441c420f34a70cea9612b921febb1bc9a0c30c1cbe87dc004d2950d9148ab308caef340315ec9e825674d200e9e79b03347bbd8787879704d3c70dae4d4c14d937caf0dea82ac91e03e9591ebb)).1
private def s161 : State := .power 32867289 62022543 37 1 2
private def z161 : Certificate := (decode 4096 (inflate 132 0x3a79e119ace2b4fca823f67b1cbfc4687473d415a53ca4d70c28dd4bc2791d0374cb0630f5c132e14641f859eef8f64104316cc6ebcdbc620fc2cf5320ab7e903feac17787879e96f03ed40f864115b676f68cf2e01e6dc0ebcffc155ecf6ea3c0707c5f115a0f6eaf5c77b0f68ee6b4c39ef3a3c1e3df60703f3b5c12b952a958cf3c3cd9f002c1bc3d466618d9e55330f752ab)).1
private def s162 : State := .scan 32867289 62022543 43 3
private def z162 : Certificate := (decode 4096 (inflate 93 0xf00c9a5bfa5623dba8301c41836e2c30db7682c76a743d901d2a2c740a0e158d5637818f5cca1862e74783c7ae75eea5e13cfcff70af7d81590eee63a05070ac6ab5c6cf3c3ced06f0f1ed8f6e2db0db2bdcca187906ab959e2e7552b6a6c7419e1e6d52b55cada2)).1
private def s163 : State := .scan 32867289 62022543 29 3
private def z163 : Certificate := (decode 4096 (inflate 175 0x3cdac4f5de098e8ca5476bf8f01da20867a8d0a951d8f8cdab2e32d465b528746a43273f546111619b6dab2e2b13d76315e6bf73c88d8300d33305e5813988d0e3b180c53f5a060042a93ab3043a32189780030c386d1214c0004c83000df830192b004741911d40c20d8101caaa150a82f12f3c3f95d1ebb5f83d9e788e5fe2343a3bd608c57dadd3d6b3c03eeb1deeabd9edd404d27558c32ad26f733a3c1e3dc2bc03d702f87d761e8fcae550156b8d9e7879b3e185b60a79e6d52c3d8de7bb7aac6f54)).1
private def s164 : State := .scan 5554571841 10486554661 41 3
private def z164 : Certificate := (decode 4096 (inflate 91 0x6db85f5dd92c45c4faefaf76374f460c69564a314660af4df6f558c0315768cf4c060adfd15603856356121cca050cf52e87d761879b1d031e63574f1513c41d8d3e2de776f002b0c70b4655819ed3f2b00f97d346d4d62e03030e8cb7479e9567baa18d9f00)).1
private def s165 : State := .scan 5554571841 10486554661 31 3
private def z165 : Certificate := (decode 4096 (inflate 157 0x375e3c0c71a0c55cc351184d28cbdc3f2c0d3f43619787d6cbbc075ebbfabcd08a23d612724fbb99e03efccae9eced830197385ab92ef731b1d0d309c5dc62bdb8b5ddcde064b6a50e8d7f199b471cd27558c32ad26f737dd675351bcc5f13c19e2e3973558f2b13e37c9cb43e76065df918c41f859ea64155cefe4c56a50eb61857b0438d44f018e3bc1fadbfcbc5c116fd2ac86f7318f5c77b03486185c0faec0c7bcecf8ac7b63d89787bd8958fa55)).1
private def s166 : State := .scan 5554571841 10486554661 23 3
private def z166 : Certificate := (decode 4096 (inflate 176 0xc43c0c286978625503642fdba9ed0d6faf19fc7ee9cc3b4424b6cf7731a1d96c867f7db60f42d56499e5e71fd18973cc28d754da0adcb353a5733d7e1329c4ab086790a95ccf5f8489caa07edde5df54c79b3028f8c061be4e6087659bd23923051b5355832e75601bdcc6de3c0c2b80c9c56a5a1e91c15f63f6ef021547c642831e590c0a085761bed6283a1d1f190a0c4dee7055c07dba830c52a3b5f633d6087da8bde3d1ca54740d2a9b2b05edd4186275978cf755e4f6ea7b42633d2ae432e49bb9be55)).1
private def s167 : State := .scan 1067895171 2080974940 53 2
private def z167 : Certificate := (decode 4096 (inflate 122 0x2515fc7f4624de91c157c1f6ea63373f3e9f9dae0c8c620f1490c11eafb58a78077b781efb375c42aa0abae9061860780b29fadb6f1e2951d8f8cdab2e32d44cebc7807bfe83fce09ab0452bed62e14783c7b851801832ea91ab89edd4c18181605584dee6f0f07b4678304aa46c4da38d86cfb50f00e9e98be2792a667f70b8881b3c0c1e3dd5137b1)).1
private def s168 : State := .power 56205009 104048747 19 2 2
private def z168 : Certificate := (decode 4096 (inflate 146 0xde3c0c3dd060d71f11589f3b3cfb307e167bbf3260af65d046c3f9dae031d7f1fd18937a470556a1dee6367c35810eb67360af29e4b6a50e8d4864e5b4faee0d0e633d4b06f3d41592f737dd667af18a05d523559c7688c0f7a715a7fb8630d0574598790ec8c620ecf9715caeee661bc7ae7403cfc81e78b81863d821a6a218b5e8c02e7479e07aea98ab99edd4f4c27558c32cc1f10b0330cebc7a958f0de67dc49ebb)).1
private def s169 : State := .scan 1292715207 2497169928 31 2
private def z169 : Certificate := (decode 4096 (inflate 113 0x3c781eef61e1e60a69e386d726a60a6c9be578b1dca3f1237c82826c4fbb98e8c304ae67af8955e085e07bb998f3f207bd37bdc621e03c9fc10ae777733c7b857807bfe80ca9bee21777335c71ba2440628f973a6ce1e0f68cf2e01e6dfbaae27f2704c367da8783d901d2a2c7419e2d63c9f965028618d4d599ddbc00b15d)).1
private def s170 : State := .power 56205009 104048747 23 2 2
private def z170 : Certificate := (decode 4096 (inflate 139 0x7e46e9e0600e54ad6f9d80cf52de24daee6f03223d0ebc67f00c31b565d0442521e28ca2442259537c10b85f5ddd5e28f8530e98ac0c1bf0cdb6eaf2851b9ac4253796043982875542d5855f00f1e7c2cf77e65471bcda0aaf63bde9a86854ae67af18a06f905579bdba9b635acf00ffab05de1e1e0de0aae17b763d42bfc470cab69fa078038530e98b73eb65196a0f1e6f8ac3c0dd58c67b5c16ebb)).1
private def s171 : State := .power 56205009 104048747 29 1 2
private def z171 : Certificate := (decode 4096 (inflate 154 0xe8f063da8cab0c30e7558850c57b272bb9ddd470c56a550f57b7cec786f6e1874c72bdccf015bc79810eb67360af2da6171003bdbc0f6de9b37278f3679e1e6cf8015ddebb064ae158d55b5dba9b6342987218032ddcde1eb8d9e7bb432ddd17952abb27baa185d9bd6f4eb2fcc1bcd96f8733a1d3d6b3c03feade98ab49edd47c428f3f3759cf16b1e3ced05d5f3b1e28f3c5ae98ae2f9d8df0660db916ee661e3119273f2478f52b19e02ab)).1
private def s172 : State := .scan 56205009 104048747 31 3
private def z172 : Certificate := (decode 4096 (inflate 91 0x3c1bd3e31b3cf7d9a32d8fad973ab6a6acb5078f79d87bd5efcd856358be87bf01ef016cd978ecda9ab0f12b0618ed06ab3861ee8f1eb8ed05c5f3b3d2de9f1f2ce7970581679d552b3d35430a3cac3d752cea8561e3dd7a5633af1ea667bacdacf52cbbccd3e)).1
private def s173 : State := .scan 16243247601 30076188461 29 3
private def z173 : Certificate := (decode 4096 (inflate 101 0x1e78af5f33d8981ba65777aef2310c6ab8be76e5cfaec5b61c6e89101bcc55a4f6ea0c316b1e3de1eedb2cac19762d2f9d8c6ffa3e8cab0bb7500de55fd1580383b1a55015e9f5b111034f8d8fb5be480c3d71b3cf7542b2bd7722a33e7d018e3b65ee6747d1986d63d636287a66bbeaf62)).1
private def s174 : State := .scan 16243247601 30076188461 19 3
private def z174 : Certificate := (decode 4096 (inflate 137 0xf79306e8ef173c8d92f733af061088bd54ae19a43c5019fdf6db9107e08187b0284a2a919a6043ad9110371e0ada7eb6d870ec8c620ecf821e6a36a83d0afe6f901584eee924d2743d9021b0cad0f9d8f6c743060de564bbba2e0c064ae550158735bd235b3dcc678605de1c6f93968cf3d31e32bf8f00302ab042db7d763ca6c7a391b90c80aca77731d661e1e18d9e789f15aaa572f3b0fa55)).1
private def s175 : State := .power 194481 338921 17 2 3
private def z175 : Certificate := (decode 4096 (inflate 122 0x6e9e563ddec6b7cb8c19d6030f6047367d9cf14395c1a74038dde430c08fcca7363cf64d8c01930300d2f01c7e938e82504b0977dac5c1881e5d5e18397d0fb8009a52a1b229156611953180f63412e89ecf1c61c37fdb9f7fc7ac379b42d5ad7b2bc07988dc7a7c96a03a02d678078781f8261f1216ac4bbdcc8fe552b43e760fb1cfceb6ea1ddf92)).1
private def s176 : State := .scan 84988197 162682080 31 2
private def z176 : Certificate := (decode 4096 (inflate 101 0x38dd1221126f4d967870f68cf2e01e7a7e12e33544798879b0304de079edab2e4cbed628f078f70af00f7fe6cc49e4ae14c3a62b9be763345831479fb2ddccd71fe5ef6e2e2f9d8c060d88f8fb58b8dbd3e3e3ed62e36f4f8f8fb58b8dbd4657a7cec033d2b0f2ea561e27dc0552c5cdc3)).1
private def s177 : State := .power 3695139 6778420 23 3 2
private def z177 : Certificate := (decode 4096 (inflate 112 0xb8d878cafe3c018dab2edee6f0651221e690cb8b05f5d878f6c6dc30e430065bbaf63da9ef58e8383c47a1d7e661a0abe0fb753dff41b7aea60cb318036e8215ceeee6f54a1d6c8881b8f055d74b4679700f36e075e1e06fede90f06e8c8981a7e66b39e2560c31da0d4fb58a3cf16ba62b8be76cd55cadf5b02ae98ab)).1
private def s178 : State := .power 3695139 6778420 23 1 2
private def z178 : Certificate := (decode 4096 (inflate 118 0x1ec743af20fc2cf77f0d055b07dba9b8e52a3b1f19b565cd5b3865de3d73a01e7e40f7a5bd055fe1c78f75e5a83d4c5637cec6f86c5a98ad2f9d8de1e78e167e5c5f3b062e36f4f8b29e87ac0c1918c41f8461b7410c75103a7b712b99ebfe9a437b7518074f6e1efc03c6dc0ebc9fc11eafb5baf31003bdbc0f7d91e1ea0aae17b757cab)).1
private def s179 : State := .power 3695139 6778420 29 1 2
private def z179 : Certificate := (decode 4096 (inflate 103 0x1e5d4de3c4ae550162bdcc6cf2a96f8c1e80aacaedd4f0f5c6cf3dda0c4fb58b857a9b6f581567895830c768353ed62ef0f68e005657aefeb9d7bc3d8af731b3cf6d6379ecf7465619d0618fa2c4fad971fe67e8b775ede2e7b71617cec3c62324e76ea0cf6de5e1f5b29947999e6d54db7ac0ab)).1
private def s180 : State := .power 70207641 129128901 23 1 2
private def z180 : Certificate := (decode 4096 (inflate 117 0x6dc30e0c63a32ecfad88530e8cab2bb75063d8123c3112ca9832d9030e66085701bed62e74618d9f07c6aad6edd4f0f2aa5631b1ae518c2653e6c61ecba085827bb99ae018466b38a8a8c6f9056b6d13cf360609bc0f3c3c5ce8f82178bebb0f1ef3af173a7a1eedf43c2812ba62bcbe7631fe5ee8fa62acafc9ffa3f9462b387adeab)).1
private def s181 : State := .scan 70207641 129128901 29 3
private def z181 : Certificate := (decode 4096 (inflate 87 0x1d060c7b4f8b0c67845a43004dbbb3a375bc05bc0c95caa02dd7b98cf16b1e4fcb2be761e0de3c7a958de7b1e99e02b75e182b7f4558ddba987ba3c7ae367c30b4be765a87a595ebb19e5baa180ceaa58b9d54b170af5d7c7565a8f4cd77954acf5)).1
private def s182 : State := .power 1333945179 2453788040 23 1 2
private def z182 : Certificate := (decode 4096 (inflate 132 0x7ee1860385635bb6595830c768354f4cf0f558bcec3c305b223d003562ab042e03ddd9d18a3c786061d315cdf3b1e1e7892c3c3859eefcca8e31754c6ac899e305de1e1e7a71fd118ec2e2437dadd0286854ae67af18a06f905579bdba8d73a01e7e40f7a59e3d97158aeee63c7a2c18e1b6ddccdc2c4c0d3f2f2f9d87bceede186ab3dec6061b71617cecdb87a98c57b98f7aab)).1
private def s183 : State := .scan 1333945179 2453788040 29 3
private def z183 : Certificate := (decode 4096 (inflate 69 0xc6952b1be76060cdb75433ac57982034fcccfb58b81bcb31eaf53d01619ec6edd46b8d9e18fa2ac6edd4f3c70a79be2bcbe761e0dd7a667badd6f019a1eea88f033d536deb02b0f06f334f91e55)).1
private def s184 : State := .scan 25344958401 46622311681 23 3
private def z184 : Certificate := (decode 4096 (inflate 101 0x1f5a3c1d8d2ac92ddbb26aa958786095ccf5f84ca712ac217eb6d8d52875b39b36558adee638a1e95cdf3b181bcbd3eb61ee8fdc6f5ab65379617cecdb87a7c5617aec3d0f564362d218026ddd473dd19592b8563558df3b1ef3bb7863addcc7419e998f67b4f8b01837d1962e36cd88c754)).1
private def s185 : State := .scan 4473063 8134104 29 3
private def z185 : Certificate := (decode 4096 (inflate 48 0x1da8b03e76bacf29e3d2c0fad97537866de5707cec336f3d4b83e765ad56076ea3caa8c7bab03e763cba983e83db581ebb3d379ecf5)).1
private def s186 : State := .power 194481 338921 23 2 3
private def z186 : Certificate := (decode 4096 (inflate 76 0x30051aea68bdcceab033d546ee6f1edaac37733cacf52c0186eab23b753cac0c3795a1f3b1edbcad0f9d8f4b0379687cec6f1edbcab43b751e555eba958033d345ee6f2ca0cf4d1f41edbcad0f9d87a56379ecf4ab)).1
private def s187 : State := .scan 194481 338921 13 4
private def z187 : Certificate := (decode 4096 (inflate 149 0x1e1ba783e276ea0cf6d551bb9806f3d2b066d9e2bdcec633db1d0d7560bbf70780306d861e78061e2e06f0f5d53182ab98fe87f95d76b30e9fd3dfd41eb019110c4aa1ebb2ff2401288c612272a9b2c93fc98552623d003694c10ecb31be1272b00e97a79548d59088d01b8ec31ea565d043c5458afe7efa0feaa579dccc4f799e87ed607bccfe5532bf13ed52c1fc5ec63d6767c8f1e58160675e965329e5533e008f63b551f00)).1
private def s188 : State := .scan 230071023 434179944 31 3
private def z188 : Certificate := (decode 4096 (inflate 139 0x78f717a2c67f1fba7474192180424b62f77330f115984e2ee31b1411ab673c3cd86cfb50f00e9e1ebbe4e5653bba291ba201832ea91aac27e818a78783cc43cd81703654432e361b3ed43d812026818e1998016066baa46ab23b7500c6b94628cc390c09306383c47a1d7e65ceac91da2f1e2e06f3c2b861d81683ebb1ba3c7ae367f28c0c1b126d8f2358378f1b7031ed8eaa56554ccf0ceaa9993f)).1
private def s189 : State := .scan 38882002887 73409626488 29 3
private def z189 : Certificate := (decode 4096 (inflate 138 0xdf75944620fc28b03cab042d03ddcc06043ad9119c6360afaf5c72ff11a1d1deb0430d468b1ca531e62ab19bdeb86f971589ebb1fa3d763d73a0c0754362fd761e018022343a3c19bd5635bdf79168acc21b2193958ceee61c1a75351bc8d5613b2c222d150f48d863d901591ebb031eeb6c38764631076f41571d21e42bb9735a61e151703486185c0faee3018bb458f7b12b68e3f2a5bc058399)).1
private def s190 : State := .scan 1361367 2372568 17 4
private def z190 : Certificate := (decode 4096 (inflate 131 0xdbc7878a0e1a6146d4d56576eaf4ad3e2caf36e78318332f9631b565c5f4faec0d6a0f66bf4bf3eb603174e1baddccd700c2ae56bb1653ccc01c1d8d2a80ab4be7631879e3859f9717cec18b8ec0be3eb6578336b5d8c6c33cba99aea67c3136c30f0dd0cf5383ed6ead752c0c60c379591ebb1e9657a563006dac0f5d9e998306f2b83e7633a79581f3b0f4ac6f3d9e957a2)).1
private def s191 : State := .scan 30599446059 60785635020 281 2
private def z191 : Certificate := (decode 4096 (inflate 95 0xe1ddeb6d7f9d6c60d8a126b0fbba3230f3eb667528ec621d6085ab8c73c060064deff8dfb4dddab0020fc199607c6061bcc6ac00064375b33a94741f028218259ad99d4981578218ec88399d498f3655818015aeb0de46aca543b1c56060180c19be4e4de561eaf65d04)).1
private def s192 : State := .power 1610497161 3039281751 31 1 2
private def z192 : Certificate := (decode 4096 (inflate 140 0x37e0a333787644028d754c55acfe481a6f0eeb1be4e5713bba49349d07a46b067c80ae8f5dee289e7d6ccea51d8c76a1c188744400c6004221160a82b947b471c4fa312e7ed69f06a642d56799e3c2a50e630f60475a8e2006cf9c45019a52ba5ddcde063c2d7a300b8507dd6a4f211168a83e4089b3c7e5a3060ea55e8f6ea33fb85c403e405b0faec0d9ab59ef7aabb247b7acc00d8936d5901591ebb)).1
private def s193 : State := .scan 1610497161 3039281751 37 3
private def z193 : Certificate := (decode 4096 (inflate 143 0xf0628c83b3e005711d9c30c39c45019705ecf7056c88f427f0435d44629eb59e01e3cd30187b047cbed62e031ccc60c690c094367fcff5cfb060bed6e831eb8d9fca30306c498909987b20433c63d1ca54740c3d823e67b088b45400de91aadc765605d0c3994601862ea558f6185941c7cc2edbe2b26742e22cb0e3747dd6d43dd4b4278f01845a43005e5a83d3f37818f5bd92182c160561e031c759d196754)).1
private def s194 : State := .scan 1610497161 3039281751 19 3
private def z194 : Certificate := (decode 4096 (inflate 198 0xebc31b1d0c3c0c305de0d70018f4bc77d961dafed4383018abdc5cb4818032fda699d0a99567e7820deaf34228955821dd3eee9218e0d07ae032715a96ff20acd1fb750280cc423754395c18306f97410aec9a4063cfad99d4a3b18af37a16ab02780074ed041eb80c9c56a54aa85acd1ef735bd612c8a43cd9e18bc58ee51fc24560d2c67c32125d01d2031c199607c70dae4d4c14d937caf163b947f0915ddd0595d8bada8786399ebf0994f9b7a6d055731def350c44b2a60cb640c3b0822029128b220e0d12635c10111030de1eb00cba96f0382abdbe761e3f0fb00)).1
private def s195 : State := .scan 52326863379 101973715580 43 2
private def z195 : Certificate := (decode 4096 (inflate 114 0xf00cb6d7f9d6cc5cb2a5178c53a4919bd4ae212c0c37a6350628fdba9eebc67f1fba7680315d849745eee600c57a5761d9c060088d3156eb7b98c78074f42a5733319eaacab7bd1221fa654f19e79700f2511883b3e085a2faec3c038dd12e6b9c3d72895d31547fb85c4001bd2355b8ecb7b0f68cf2e1d4ab1e0067a958df27)).1
private def s196 : State := .power 2754045441 5098685779 23 1 2
private def z196 : Certificate := (decode 4096 (inflate 128 0x3af0f06fd1159bced7030e0daa960306f0557b1dee674618c19978cd65867a82b8b68e3c5986dc56060dd7b2036bb98cf031c1a0f5c064e2b52db221a670ac052e491983e418d2190504b4a77dac5ce9e1e1825733d7c4b87046ecf58d42a54763e3782ab85edd4db3c1e3dc2bc03dff98ab49edd40c9a5a3061ec4ae4777330f107634aa02cc31b3fff0156575aebb)).1
private def s197 : State := .scan 2754045441 5098685779 19 3
private def z197 : Certificate := (decode 4096 (inflate 109 0x75e3c5d4ac4f9d9e7d98c41f859e3d4156c1f6ea0c1942a54763e336acb8ac97774b2397f88ca4df2e2ea7d770687319ea58379ea0ac97b99d3ead0f9d8f8787aa0e155b1bc3deaf733a30c0c1b116c7ceda9b1d187bcebced0729ec528cf9f43dd067a56a7cec7879d510eac3d2de02b170af5d6375eaf4ad3f)).1
private def s198 : State := .power 181061811 332161940 23 1 2
private def z198 : Certificate := (decode 4096 (inflate 131 0x3781837b7161ef1e8e52a3a06954d9582f6ea3c7ae3869851b7c72bdcce83034fb86636f68cf2e01e3c35e181bfb7a43c18a3226069f99ace18f25ab945717aee454659d31561e7850aff110c4aa62ab19bdcc385c44c21b2193958ceee630f0798879b0304d593a25f6b170af0f79d79da0e56701c36ec5f1f3b3fe8fe517c7cecffd88be3e76019ea5879b54b0f1752ae98ab)).1
private def s199 : State := .power 9529569 16608097 19 2 3
private def z199 : Certificate := (decode 4096 (inflate 115 0x53c0d7030c7caf5d80cf4c57b98f128301e8ac4597037818374f405561e78a1a61388a0334a75a8da83c308b486005a5f3b1e6c74674cb0be765bd62e033aa962e7552c6a6ac033c0c2bdbe330f6de79b03056ce6cd9562b7b98d8707a00de1eedf46dc3c7b63e6556ee6046431762b0bd763177c091e3d47e891e0d765816f92)).1
private def s200 : State := .scan 9529569 16608097 17 4
private def z200 : Certificate := (decode 4096 (inflate 61 0x6f06b9d07ca51bb99e1b63a19e1143de24ba7b5818214c3a32acaedd93484ac1e5bc05601b6f2ae98b35f998fc7cd1961e76058bbcab622c0f4b0f75531d7a561ebbcab57)).1
private def s201 : State := .scan 11273480127 21274994400 31 3
private def z201 : Certificate := (decode 4096 (inflate 146 0xc67830464f06fb7aad8edd4f3c28580af37a0aba47bdcce8ccf77e6574cde5cc37c85ab5cef731b1e3cc0875b39b05793f5b7479bc3bac6f939693ebb1e0c3171c1ec80d9518fcb7f4c31ec80ac8f5d818f6c088d0e8f8c0618ed10456cf638c3876463018d295dceeeecee22e0690c30b81f5d9e066de067d166c6b9ab0f2e061b6ea856303053caa563c57878c08631c5643bbbb278b5f28de067b4fcac03d123f456e)).1
private def s202 : State := .scan 19278318087 35690837600 29 3
private def z202 : Certificate := (decode 4096 (inflate 94 0x2efa2dd9f6ee61c1a8f3f65bba496056d4d570e8b4540117ddaa67a6f0f1ed8e869f9757cec86d5cacaf5d8c7813e79bb981574dd50ad188981a7e5e5f3b06114a32d8fadbaa20c30f7478f5df002b8bd7722a33e7d018e3b65ee6747d1986d63d636287a66bbeaf62)).1
private def s203 : State := .scan 19278318087 35690837600 19 3
private def z203 : Certificate := (decode 4096 (inflate 132 0x7bc98374778b9e46c97b99d790d60db8b0a7b3b02591c8973f6b4fef186dd092e8bdddd98764631078a486085d2faecf0c387646310767c10b45f5d878f1088b45400de91aadc7658445a2a1e91b0c7b202b23d763d71b0c7a868344c0d3f41835df202d9ed62bce0c7e4302557600d0eb6447a0069fc10badf5d8f29b1e8e46e43202b29ddd7b1e18d9e789f15aaa572f3b0fa55)).1
private def s204 : State := .power 1267432677 2325136000 23 1 2
private def z204 : Certificate := (decode 4096 (inflate 116 0xfad1c312b065d8ae2f5dc8a8cb787ac5c60ca2443cd2197160bebb0f035d8df3b18c30f7478f5df002b8bd77f02b70cc6c0875b2233861d320ac69e37b460173a3cf03d71e75eb0462bed6e818f47294c037cb8b29f5d861e16bd1805ce8f939584eee63a1b6f10c6ab8be763787b718d5f1f5b1b7a32f8fad971b79561e3d2ae98ab)).1
private def s205 : State := .power 66706983 116256800 19 2 3
private def z205 : Certificate := (decode 4096 (inflate 102 0x304de7e97d77100c5d3866a9eca00d3e2b0bd761e87ab0f6c383b1a55015e9f5b0306f4f8b019752b6a77b18a30611089654cf05654f1e06061d19dbe818bbc3c7b63c3dab65379617cecdec7620c1b71657cec0c19d6f01630f5c6cfffc3d6a7d6c3c0de5946bb6a6b019b54b0f1765816f92)).1
private def s206 : State := .scan 66706983 116256800 19 4
private def z206 : Certificate := (decode 4096 (inflate 105 0x379b80312ba32ac2edd41e88c06f2b2bd77f5cecfcc4fb58b8db2bd76d4d6060b0315ee67479e2d7015617cedf5b02bd3e761e0dd667baa18dac3c7baa9587b6ad5cad303d2e0fadb6b3d4b0061baac8edd4f2b1bcab00379607d6db58306f2b83d763c7a982ced5419e983e87c0f9daeb3db54b6d5)).1
private def s207 : State := .scan 66706983 116256800 13 4
private def z207 : Certificate := (decode 4096 (inflate 119 0xc377b9f1ed76315eb8c3c3c18b818c0f3c1bc06c07ac10ae23b3b3c7ae3ee418c196c867f7cc3fe415761fe4d3ad911e801ab155b880e7bccafc6a43022b5620dbd6019d55c482afcfad878af3d2de0618c1958854ac0c19754d965d23c30c1944884498dbb2b39ddd248b4540117ddaa67b254f4d9787d6ebe954bd6ea61e6d54cbec6ed5)).1
private def s208 : State := .power 3268642167 5696584168 19 1 3
private def z208 : Certificate := (decode 4096 (inflate 84 0xf061ee83064a9aaf733c3d812155bba8ef780b019e55ab958f037418306eb93eb66f8b171ceab10a9581a432e2b85ddcde8445a2b301ec9cc551b50787aea55b9dba9e1eba96f0f581f0be76064f93e176ef027cf37731d54c7561e96f92)).1
private def s209 : State := .scan 3268642167 5696584168 13 4
private def z209 : Certificate := (decode 4096 (inflate 91 0x3c578f0319e0c6d52ba3d760679b053d0168d946e9e064fd0c3c0cd4d82eadeaadbad9433c1bc7819d50b43e763c5787837830337c55abcec1e0fadf9206952adceddb115b96f52e2f9d908b02c1eb6e40379ea5bb426dc0f53006dac0f5d9e98cf67aaf4ad3e)).1
private def s210 : State := .power 81 121 7 6 4
private def z210 : Certificate := (decode 4096 (inflate 142 0xf6d9778f0cf6e4f0c57aee7633c6e9e1e18c186143c055c2f6eaf30313b7b12795260d88f93d90f0cc6de06484aecf5d8f4b2eda9dec6eb756ba96f0159b1dea675eba966ef6aa79e2bc1ba19e2ea5580dee636f06d9e061e18d9e3d43ade46b43eb601ae741fcb8eb4c3c2ac0b8c3fc86f92034a9586791dfdbcac47b75060388306dc588987a02c36dda0b00c06484b121bb20ee6bd6ea619ede77331f4ab)).1
private def s211 : State := .scan 81 121 7 5
private def z211 : Certificate := (decode 4096 (inflate 72 0x27bcd8cf631da81ae3ee079e5660c4ef2bc32b10e7bcc03688c07a5bc3f480f6ea45fcaa5eb7530decd3fcaa575daccdeea563d5fa5979be966c77a99dbe987e37caa59779ecf63d3799d325977998ac55)).1
private def s212 : State := .scan 81 121 7 5
private def z212 : Certificate := (decode 4096 (inflate 1 0x1f)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s20.Closed ∧ s212.Closed := by
  have h0 :=
    checkCertificate_sound z0 s0 [] True.intro (by decide +kernel)
  have h1 :=
    checkCertificate_sound z1 s1 [] True.intro (by decide +kernel)
  have h2 :=
    checkCertificate_sound z2 s2 [] True.intro (by decide +kernel)
  have h3 :=
    checkCertificate_sound z3 s3 [] True.intro (by decide +kernel)
  have h4 :=
    checkCertificate_sound z4 s4 [] True.intro (by decide +kernel)
  have h5 :=
    checkCertificate_sound z5 s5 [] True.intro (by decide +kernel)
  have h6 :=
    checkCertificate_sound z6 s6 [] True.intro (by decide +kernel)
  have h7 :=
    checkCertificate_sound z7 s7 [] True.intro (by decide +kernel)
  have h8 :=
    checkCertificate_sound z8 s8 [] True.intro (by decide +kernel)
  have h9 :=
    checkCertificate_sound z9 s9 [] True.intro (by decide +kernel)
  have h10 :=
    checkCertificate_sound z10 s10 [] True.intro (by decide +kernel)
  have h11 :=
    checkCertificate_sound z11 s11 [] True.intro (by decide +kernel)
  have h12 :=
    checkCertificate_sound z12 s12 [] True.intro (by decide +kernel)
  have h13 :=
    checkCertificate_sound z13 s13 [] True.intro (by decide +kernel)
  have h14 :=
    checkCertificate_sound z14 s14 [] True.intro (by decide +kernel)
  have h15 :=
    checkCertificate_sound z15 s15 [] True.intro (by decide +kernel)
  have h16 :=
    checkCertificate_sound z16 s16 [] True.intro (by decide +kernel)
  have h17 :=
    checkCertificate_sound z17 s17 [] True.intro (by decide +kernel)
  have h18 :=
    checkCertificate_sound z18 s18 [] True.intro (by decide +kernel)
  have h19 :=
    checkCertificate_sound z19 s19 [s3,s7,s6,s4,s5,s11,s10,s8,s9,s12,s14,s13,s16,s15,s17,s18] ⟨h3,⟨h7,⟨h6,⟨h4,⟨h5,⟨h11,⟨h10,⟨h8,⟨h9,⟨h12,⟨h14,⟨h13,⟨h16,⟨h15,⟨h17,⟨h18,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h20 :=
    checkCertificate_sound z20 s20 [s2,s0,s1,s19] ⟨h2,⟨h0,⟨h1,⟨h19,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h21 :=
    checkCertificate_sound z21 s21 [] True.intro (by decide +kernel)
  have h22 :=
    checkCertificate_sound z22 s22 [s21] ⟨h21,True.intro⟩ (by decide +kernel)
  have h23 :=
    checkCertificate_sound z23 s23 [s22] ⟨h22,True.intro⟩ (by decide +kernel)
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
    checkCertificate_sound z29 s29 [s27,s28] ⟨h27,⟨h28,True.intro⟩⟩ (by decide +kernel)
  have h30 :=
    checkCertificate_sound z30 s30 [] True.intro (by decide +kernel)
  have h31 :=
    checkCertificate_sound z31 s31 [] True.intro (by decide +kernel)
  have h32 :=
    checkCertificate_sound z32 s32 [] True.intro (by decide +kernel)
  have h33 :=
    checkCertificate_sound z33 s33 [] True.intro (by decide +kernel)
  have h34 :=
    checkCertificate_sound z34 s34 [] True.intro (by decide +kernel)
  have h35 :=
    checkCertificate_sound z35 s35 [s34,s33,s30,s31,s32] ⟨h34,⟨h33,⟨h30,⟨h31,⟨h32,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h36 :=
    checkCertificate_sound z36 s36 [] True.intro (by decide +kernel)
  have h37 :=
    checkCertificate_sound z37 s37 [s36] ⟨h36,True.intro⟩ (by decide +kernel)
  have h38 :=
    checkCertificate_sound z38 s38 [] True.intro (by decide +kernel)
  have h39 :=
    checkCertificate_sound z39 s39 [s38] ⟨h38,True.intro⟩ (by decide +kernel)
  have h40 :=
    checkCertificate_sound z40 s40 [] True.intro (by decide +kernel)
  have h41 :=
    checkCertificate_sound z41 s41 [] True.intro (by decide +kernel)
  have h42 :=
    checkCertificate_sound z42 s42 [s39,s40,s41] ⟨h39,⟨h40,⟨h41,True.intro⟩⟩⟩ (by decide +kernel)
  have h43 :=
    checkCertificate_sound z43 s43 [] True.intro (by decide +kernel)
  have h44 :=
    checkCertificate_sound z44 s44 [] True.intro (by decide +kernel)
  have h45 :=
    checkCertificate_sound z45 s45 [] True.intro (by decide +kernel)
  have h46 :=
    checkCertificate_sound z46 s46 [] True.intro (by decide +kernel)
  have h47 :=
    checkCertificate_sound z47 s47 [s46,s45,s43,s44] ⟨h46,⟨h45,⟨h43,⟨h44,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h48 :=
    checkCertificate_sound z48 s48 [] True.intro (by decide +kernel)
  have h49 :=
    checkCertificate_sound z49 s49 [] True.intro (by decide +kernel)
  have h50 :=
    checkCertificate_sound z50 s50 [] True.intro (by decide +kernel)
  have h51 :=
    checkCertificate_sound z51 s51 [s50,s49,s48] ⟨h50,⟨h49,⟨h48,True.intro⟩⟩⟩ (by decide +kernel)
  have h52 :=
    checkCertificate_sound z52 s52 [s35,s25,s26,s29,s23,s47,s42,s37,s51] ⟨h35,⟨h25,⟨h26,⟨h29,⟨h23,⟨h47,⟨h42,⟨h37,⟨h51,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h53 :=
    checkCertificate_sound z53 s53 [] True.intro (by decide +kernel)
  have h54 :=
    checkCertificate_sound z54 s54 [] True.intro (by decide +kernel)
  have h55 :=
    checkCertificate_sound z55 s55 [] True.intro (by decide +kernel)
  have h56 :=
    checkCertificate_sound z56 s56 [] True.intro (by decide +kernel)
  have h57 :=
    checkCertificate_sound z57 s57 [s55,s56] ⟨h55,⟨h56,True.intro⟩⟩ (by decide +kernel)
  have h58 :=
    checkCertificate_sound z58 s58 [] True.intro (by decide +kernel)
  have h59 :=
    checkCertificate_sound z59 s59 [] True.intro (by decide +kernel)
  have h60 :=
    checkCertificate_sound z60 s60 [] True.intro (by decide +kernel)
  have h61 :=
    checkCertificate_sound z61 s61 [] True.intro (by decide +kernel)
  have h62 :=
    checkCertificate_sound z62 s62 [] True.intro (by decide +kernel)
  have h63 :=
    checkCertificate_sound z63 s63 [] True.intro (by decide +kernel)
  have h64 :=
    checkCertificate_sound z64 s64 [s59,s58,s54,s53,s57,s62,s60,s61,s63] ⟨h59,⟨h58,⟨h54,⟨h53,⟨h57,⟨h62,⟨h60,⟨h61,⟨h63,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h65 :=
    checkCertificate_sound z65 s65 [] True.intro (by decide +kernel)
  have h66 :=
    checkCertificate_sound z66 s66 [s65] ⟨h65,True.intro⟩ (by decide +kernel)
  have h67 :=
    checkCertificate_sound z67 s67 [] True.intro (by decide +kernel)
  have h68 :=
    checkCertificate_sound z68 s68 [] True.intro (by decide +kernel)
  have h69 :=
    checkCertificate_sound z69 s69 [] True.intro (by decide +kernel)
  have h70 :=
    checkCertificate_sound z70 s70 [s66,s67,s68,s69] ⟨h66,⟨h67,⟨h68,⟨h69,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h71 :=
    checkCertificate_sound z71 s71 [] True.intro (by decide +kernel)
  have h72 :=
    checkCertificate_sound z72 s72 [s71] ⟨h71,True.intro⟩ (by decide +kernel)
  have h73 :=
    checkCertificate_sound z73 s73 [] True.intro (by decide +kernel)
  have h74 :=
    checkCertificate_sound z74 s74 [] True.intro (by decide +kernel)
  have h75 :=
    checkCertificate_sound z75 s75 [] True.intro (by decide +kernel)
  have h76 :=
    checkCertificate_sound z76 s76 [] True.intro (by decide +kernel)
  have h77 :=
    checkCertificate_sound z77 s77 [] True.intro (by decide +kernel)
  have h78 :=
    checkCertificate_sound z78 s78 [s77] ⟨h77,True.intro⟩ (by decide +kernel)
  have h79 :=
    checkCertificate_sound z79 s79 [] True.intro (by decide +kernel)
  have h80 :=
    checkCertificate_sound z80 s80 [s79,s78,s76] ⟨h79,⟨h78,⟨h76,True.intro⟩⟩⟩ (by decide +kernel)
  have h81 :=
    checkCertificate_sound z81 s81 [] True.intro (by decide +kernel)
  have h82 :=
    checkCertificate_sound z82 s82 [s80,s75,s81] ⟨h80,⟨h75,⟨h81,True.intro⟩⟩⟩ (by decide +kernel)
  have h83 :=
    checkCertificate_sound z83 s83 [] True.intro (by decide +kernel)
  have h84 :=
    checkCertificate_sound z84 s84 [s83] ⟨h83,True.intro⟩ (by decide +kernel)
  have h85 :=
    checkCertificate_sound z85 s85 [] True.intro (by decide +kernel)
  have h86 :=
    checkCertificate_sound z86 s86 [] True.intro (by decide +kernel)
  have h87 :=
    checkCertificate_sound z87 s87 [s86,s84,s85,s74,s73,s72,s82] ⟨h86,⟨h84,⟨h85,⟨h74,⟨h73,⟨h72,⟨h82,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h88 :=
    checkCertificate_sound z88 s88 [] True.intro (by decide +kernel)
  have h89 :=
    checkCertificate_sound z89 s89 [] True.intro (by decide +kernel)
  have h90 :=
    checkCertificate_sound z90 s90 [s89] ⟨h89,True.intro⟩ (by decide +kernel)
  have h91 :=
    checkCertificate_sound z91 s91 [s90] ⟨h90,True.intro⟩ (by decide +kernel)
  have h92 :=
    checkCertificate_sound z92 s92 [s91] ⟨h91,True.intro⟩ (by decide +kernel)
  have h93 :=
    checkCertificate_sound z93 s93 [s92] ⟨h92,True.intro⟩ (by decide +kernel)
  have h94 :=
    checkCertificate_sound z94 s94 [s93] ⟨h93,True.intro⟩ (by decide +kernel)
  have h95 :=
    checkCertificate_sound z95 s95 [s94] ⟨h94,True.intro⟩ (by decide +kernel)
  have h96 :=
    checkCertificate_sound z96 s96 [] True.intro (by decide +kernel)
  have h97 :=
    checkCertificate_sound z97 s97 [s96] ⟨h96,True.intro⟩ (by decide +kernel)
  have h98 :=
    checkCertificate_sound z98 s98 [s97] ⟨h97,True.intro⟩ (by decide +kernel)
  have h99 :=
    checkCertificate_sound z99 s99 [s98] ⟨h98,True.intro⟩ (by decide +kernel)
  have h100 :=
    checkCertificate_sound z100 s100 [s95,s88,s99] ⟨h95,⟨h88,⟨h99,True.intro⟩⟩⟩ (by decide +kernel)
  have h101 :=
    checkCertificate_sound z101 s101 [] True.intro (by decide +kernel)
  have h102 :=
    checkCertificate_sound z102 s102 [s101] ⟨h101,True.intro⟩ (by decide +kernel)
  have h103 :=
    checkCertificate_sound z103 s103 [s102] ⟨h102,True.intro⟩ (by decide +kernel)
  have h104 :=
    checkCertificate_sound z104 s104 [] True.intro (by decide +kernel)
  have h105 :=
    checkCertificate_sound z105 s105 [s104] ⟨h104,True.intro⟩ (by decide +kernel)
  have h106 :=
    checkCertificate_sound z106 s106 [] True.intro (by decide +kernel)
  have h107 :=
    checkCertificate_sound z107 s107 [s106] ⟨h106,True.intro⟩ (by decide +kernel)
  have h108 :=
    checkCertificate_sound z108 s108 [] True.intro (by decide +kernel)
  have h109 :=
    checkCertificate_sound z109 s109 [] True.intro (by decide +kernel)
  have h110 :=
    checkCertificate_sound z110 s110 [] True.intro (by decide +kernel)
  have h111 :=
    checkCertificate_sound z111 s111 [s110] ⟨h110,True.intro⟩ (by decide +kernel)
  have h112 :=
    checkCertificate_sound z112 s112 [] True.intro (by decide +kernel)
  have h113 :=
    checkCertificate_sound z113 s113 [s112] ⟨h112,True.intro⟩ (by decide +kernel)
  have h114 :=
    checkCertificate_sound z114 s114 [s113] ⟨h113,True.intro⟩ (by decide +kernel)
  have h115 :=
    checkCertificate_sound z115 s115 [] True.intro (by decide +kernel)
  have h116 :=
    checkCertificate_sound z116 s116 [] True.intro (by decide +kernel)
  have h117 :=
    checkCertificate_sound z117 s117 [] True.intro (by decide +kernel)
  have h118 :=
    checkCertificate_sound z118 s118 [] True.intro (by decide +kernel)
  have h119 :=
    checkCertificate_sound z119 s119 [s118,s117] ⟨h118,⟨h117,True.intro⟩⟩ (by decide +kernel)
  have h120 :=
    checkCertificate_sound z120 s120 [s119,s116,s115,s114] ⟨h119,⟨h116,⟨h115,⟨h114,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h121 :=
    checkCertificate_sound z121 s121 [] True.intro (by decide +kernel)
  have h122 :=
    checkCertificate_sound z122 s122 [] True.intro (by decide +kernel)
  have h123 :=
    checkCertificate_sound z123 s123 [s122] ⟨h122,True.intro⟩ (by decide +kernel)
  have h124 :=
    checkCertificate_sound z124 s124 [] True.intro (by decide +kernel)
  have h125 :=
    checkCertificate_sound z125 s125 [] True.intro (by decide +kernel)
  have h126 :=
    checkCertificate_sound z126 s126 [] True.intro (by decide +kernel)
  have h127 :=
    checkCertificate_sound z127 s127 [] True.intro (by decide +kernel)
  have h128 :=
    checkCertificate_sound z128 s128 [] True.intro (by decide +kernel)
  have h129 :=
    checkCertificate_sound z129 s129 [] True.intro (by decide +kernel)
  have h130 :=
    checkCertificate_sound z130 s130 [s129,s128] ⟨h129,⟨h128,True.intro⟩⟩ (by decide +kernel)
  have h131 :=
    checkCertificate_sound z131 s131 [s130,s126,s127,s123,s124,s125] ⟨h130,⟨h126,⟨h127,⟨h123,⟨h124,⟨h125,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h132 :=
    checkCertificate_sound z132 s132 [] True.intro (by decide +kernel)
  have h133 :=
    checkCertificate_sound z133 s133 [] True.intro (by decide +kernel)
  have h134 :=
    checkCertificate_sound z134 s134 [] True.intro (by decide +kernel)
  have h135 :=
    checkCertificate_sound z135 s135 [] True.intro (by decide +kernel)
  have h136 :=
    checkCertificate_sound z136 s136 [] True.intro (by decide +kernel)
  have h137 :=
    checkCertificate_sound z137 s137 [s135,s136] ⟨h135,⟨h136,True.intro⟩⟩ (by decide +kernel)
  have h138 :=
    checkCertificate_sound z138 s138 [] True.intro (by decide +kernel)
  have h139 :=
    checkCertificate_sound z139 s139 [s138] ⟨h138,True.intro⟩ (by decide +kernel)
  have h140 :=
    checkCertificate_sound z140 s140 [] True.intro (by decide +kernel)
  have h141 :=
    checkCertificate_sound z141 s141 [] True.intro (by decide +kernel)
  have h142 :=
    checkCertificate_sound z142 s142 [] True.intro (by decide +kernel)
  have h143 :=
    checkCertificate_sound z143 s143 [] True.intro (by decide +kernel)
  have h144 :=
    checkCertificate_sound z144 s144 [] True.intro (by decide +kernel)
  have h145 :=
    checkCertificate_sound z145 s145 [s143,s142,s144] ⟨h143,⟨h142,⟨h144,True.intro⟩⟩⟩ (by decide +kernel)
  have h146 :=
    checkCertificate_sound z146 s146 [] True.intro (by decide +kernel)
  have h147 :=
    checkCertificate_sound z147 s147 [] True.intro (by decide +kernel)
  have h148 :=
    checkCertificate_sound z148 s148 [s146,s147,s139,s137,s141,s140,s145] ⟨h146,⟨h147,⟨h139,⟨h137,⟨h141,⟨h140,⟨h145,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h149 :=
    checkCertificate_sound z149 s149 [s148,s131,s134,s133,s132,s111,s109,s107,s108,s105,s103,s100,s120,s121] ⟨h148,⟨h131,⟨h134,⟨h133,⟨h132,⟨h111,⟨h109,⟨h107,⟨h108,⟨h105,⟨h103,⟨h100,⟨h120,⟨h121,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h150 :=
    checkCertificate_sound z150 s150 [] True.intro (by decide +kernel)
  have h151 :=
    checkCertificate_sound z151 s151 [s150] ⟨h150,True.intro⟩ (by decide +kernel)
  have h152 :=
    checkCertificate_sound z152 s152 [s151] ⟨h151,True.intro⟩ (by decide +kernel)
  have h153 :=
    checkCertificate_sound z153 s153 [s152] ⟨h152,True.intro⟩ (by decide +kernel)
  have h154 :=
    checkCertificate_sound z154 s154 [s153] ⟨h153,True.intro⟩ (by decide +kernel)
  have h155 :=
    checkCertificate_sound z155 s155 [s154] ⟨h154,True.intro⟩ (by decide +kernel)
  have h156 :=
    checkCertificate_sound z156 s156 [] True.intro (by decide +kernel)
  have h157 :=
    checkCertificate_sound z157 s157 [s156] ⟨h156,True.intro⟩ (by decide +kernel)
  have h158 :=
    checkCertificate_sound z158 s158 [] True.intro (by decide +kernel)
  have h159 :=
    checkCertificate_sound z159 s159 [] True.intro (by decide +kernel)
  have h160 :=
    checkCertificate_sound z160 s160 [s159] ⟨h159,True.intro⟩ (by decide +kernel)
  have h161 :=
    checkCertificate_sound z161 s161 [] True.intro (by decide +kernel)
  have h162 :=
    checkCertificate_sound z162 s162 [] True.intro (by decide +kernel)
  have h163 :=
    checkCertificate_sound z163 s163 [s162,s161,s160,s158] ⟨h162,⟨h161,⟨h160,⟨h158,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h164 :=
    checkCertificate_sound z164 s164 [] True.intro (by decide +kernel)
  have h165 :=
    checkCertificate_sound z165 s165 [s164] ⟨h164,True.intro⟩ (by decide +kernel)
  have h166 :=
    checkCertificate_sound z166 s166 [s165] ⟨h165,True.intro⟩ (by decide +kernel)
  have h167 :=
    checkCertificate_sound z167 s167 [] True.intro (by decide +kernel)
  have h168 :=
    checkCertificate_sound z168 s168 [] True.intro (by decide +kernel)
  have h169 :=
    checkCertificate_sound z169 s169 [] True.intro (by decide +kernel)
  have h170 :=
    checkCertificate_sound z170 s170 [] True.intro (by decide +kernel)
  have h171 :=
    checkCertificate_sound z171 s171 [] True.intro (by decide +kernel)
  have h172 :=
    checkCertificate_sound z172 s172 [] True.intro (by decide +kernel)
  have h173 :=
    checkCertificate_sound z173 s173 [] True.intro (by decide +kernel)
  have h174 :=
    checkCertificate_sound z174 s174 [s173] ⟨h173,True.intro⟩ (by decide +kernel)
  have h175 :=
    checkCertificate_sound z175 s175 [s172,s171,s169,s170,s167,s168,s174] ⟨h172,⟨h171,⟨h169,⟨h170,⟨h167,⟨h168,⟨h174,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h176 :=
    checkCertificate_sound z176 s176 [] True.intro (by decide +kernel)
  have h177 :=
    checkCertificate_sound z177 s177 [] True.intro (by decide +kernel)
  have h178 :=
    checkCertificate_sound z178 s178 [s176,s177] ⟨h176,⟨h177,True.intro⟩⟩ (by decide +kernel)
  have h179 :=
    checkCertificate_sound z179 s179 [] True.intro (by decide +kernel)
  have h180 :=
    checkCertificate_sound z180 s180 [] True.intro (by decide +kernel)
  have h181 :=
    checkCertificate_sound z181 s181 [] True.intro (by decide +kernel)
  have h182 :=
    checkCertificate_sound z182 s182 [] True.intro (by decide +kernel)
  have h183 :=
    checkCertificate_sound z183 s183 [] True.intro (by decide +kernel)
  have h184 :=
    checkCertificate_sound z184 s184 [] True.intro (by decide +kernel)
  have h185 :=
    checkCertificate_sound z185 s185 [] True.intro (by decide +kernel)
  have h186 :=
    checkCertificate_sound z186 s186 [] True.intro (by decide +kernel)
  have h187 :=
    checkCertificate_sound z187 s187 [s185,s186,s179,s178,s181,s180,s183,s182,s184,s175,s163,s157,s155,s166] ⟨h185,⟨h186,⟨h179,⟨h178,⟨h181,⟨h180,⟨h183,⟨h182,⟨h184,⟨h175,⟨h163,⟨h157,⟨h155,⟨h166,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h188 :=
    checkCertificate_sound z188 s188 [] True.intro (by decide +kernel)
  have h189 :=
    checkCertificate_sound z189 s189 [] True.intro (by decide +kernel)
  have h190 :=
    checkCertificate_sound z190 s190 [] True.intro (by decide +kernel)
  have h191 :=
    checkCertificate_sound z191 s191 [] True.intro (by decide +kernel)
  have h192 :=
    checkCertificate_sound z192 s192 [] True.intro (by decide +kernel)
  have h193 :=
    checkCertificate_sound z193 s193 [] True.intro (by decide +kernel)
  have h194 :=
    checkCertificate_sound z194 s194 [s193,s192,s191] ⟨h193,⟨h192,⟨h191,True.intro⟩⟩⟩ (by decide +kernel)
  have h195 :=
    checkCertificate_sound z195 s195 [] True.intro (by decide +kernel)
  have h196 :=
    checkCertificate_sound z196 s196 [] True.intro (by decide +kernel)
  have h197 :=
    checkCertificate_sound z197 s197 [s196,s195] ⟨h196,⟨h195,True.intro⟩⟩ (by decide +kernel)
  have h198 :=
    checkCertificate_sound z198 s198 [] True.intro (by decide +kernel)
  have h199 :=
    checkCertificate_sound z199 s199 [] True.intro (by decide +kernel)
  have h200 :=
    checkCertificate_sound z200 s200 [s198,s199,s197] ⟨h198,⟨h199,⟨h197,True.intro⟩⟩⟩ (by decide +kernel)
  have h201 :=
    checkCertificate_sound z201 s201 [] True.intro (by decide +kernel)
  have h202 :=
    checkCertificate_sound z202 s202 [] True.intro (by decide +kernel)
  have h203 :=
    checkCertificate_sound z203 s203 [s202] ⟨h202,True.intro⟩ (by decide +kernel)
  have h204 :=
    checkCertificate_sound z204 s204 [] True.intro (by decide +kernel)
  have h205 :=
    checkCertificate_sound z205 s205 [] True.intro (by decide +kernel)
  have h206 :=
    checkCertificate_sound z206 s206 [s204,s205] ⟨h204,⟨h205,True.intro⟩⟩ (by decide +kernel)
  have h207 :=
    checkCertificate_sound z207 s207 [s206,s203,s201] ⟨h206,⟨h203,⟨h201,True.intro⟩⟩⟩ (by decide +kernel)
  have h208 :=
    checkCertificate_sound z208 s208 [] True.intro (by decide +kernel)
  have h209 :=
    checkCertificate_sound z209 s209 [s208] ⟨h208,True.intro⟩ (by decide +kernel)
  have h210 :=
    checkCertificate_sound z210 s210 [s200,s194,s207,s209] ⟨h200,⟨h194,⟨h207,⟨h209,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h211 :=
    checkCertificate_sound z211 s211 [s70,s64,s52,s87,s149,s187,s190,s188,s189,s210] ⟨h70,⟨h64,⟨h52,⟨h87,⟨h149,⟨h187,⟨h190,⟨h188,⟨h189,⟨h210,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h212 :=
    checkCertificate_sound z212 s212 [s211] ⟨h211,True.intro⟩ (by decide +kernel)
  exact ⟨h20, h212⟩

private theorem close0 : (State.scan 81 121 7 4).Closed := allRoots.1
private theorem close1 : (State.scan 81 121 7 5).Closed := allRoots.2


private theorem allBranches (r : ℕ) (lo : 4≤r) (hi : r≤11) (count : (fun n => n≤7) (r+2)) :
    Search (3^4) (powerSum 3 4) 7 r := by
  interval_cases r <;> first | exact close0 | exact close1 | omega

end OddWeirdFourNoFiveCertificateArithmetic

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro b q j value noFive base prime coprime largest
  dsimp only
  intro bound odd many count deficiency primeEq positive small noSubset
  exact OddWeirdFourNoFiveCertificateArithmetic.prefixTinyImpossible (allowed:=fun n => n≤7)
    OddWeirdFourNoFiveCertificateArithmetic.allBranches value (by decide) noFive base prime coprime largest (by omega) odd many count
    deficiency primeEq bound positive noSubset small
