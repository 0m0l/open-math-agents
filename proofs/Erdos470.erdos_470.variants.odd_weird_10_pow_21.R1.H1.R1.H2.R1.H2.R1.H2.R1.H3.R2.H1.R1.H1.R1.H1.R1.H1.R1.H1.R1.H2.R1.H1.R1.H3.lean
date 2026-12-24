import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-!
At valuation seven without a factor five, a proper-prefix common divisor
divides the full abundance excess. Subsets of the prefix divisors can
represent every admissible multiple and close the branch. The kernel
checks this rule and the remaining finite certificate using exact arithmetic.

Research by Maurizio Parton with Codex. Uses the coordinate lemmas from
#15985 and the arithmetic and central interval criteria of the direct ancestors.
-/

namespace OddWeirdSevenCertificateCoordinates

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


end OddWeirdSevenCertificateCoordinates

namespace OddWeirdSevenCertificateCoordinates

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

end OddWeirdSevenCertificateCoordinates


/-
Exception classification for the valuation-15 odd primitive-abundant slice.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The sound search calculus is adapted from the verified OddWeirdSevenCertificateCoordinates.Core
module (itself extending H4, PR #149992). Here the rejected predicate excludes
the listed cofactor values, and a new terminal rule recognizes those values.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdSevenCertificateCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdSevenCertificateCoordinates

namespace OddWeirdSevenCertificateCoordinates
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

end OddWeirdSevenCertificateCoordinates

namespace OddWeirdSevenCertificateCoordinates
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

end OddWeirdSevenCertificateCoordinates






namespace OddWeirdSevenCertificateIntervals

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


end OddWeirdSevenCertificateIntervals

namespace OddWeirdSevenCertificateResidues

open OddWeirdSevenCertificateIntervals Finset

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

end OddWeirdSevenCertificateResidues


namespace OddWeirdSevenCertificateTerminal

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

end OddWeirdSevenCertificateTerminal

namespace OddWeirdSevenCertificateArithmetic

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

end OddWeirdSevenCertificateArithmetic

namespace OddWeirdSevenCertificateFloors

open OddWeirdSevenCertificateCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdSevenCertificateArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdSevenCertificateArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdSevenCertificateFloors

namespace OddWeirdSevenCertificateFloors

open OddWeirdSevenCertificateCoordinates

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

end OddWeirdSevenCertificateFloors

namespace OddWeirdSevenCertificateFloors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdSevenCertificateArithmetic.primeTest p = true := by
  change (if OddWeirdSevenCertificateArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdSevenCertificateArithmetic.primeTest p = true
  by_cases test : OddWeirdSevenCertificateArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdSevenCertificateArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdSevenCertificateArithmetic.primeTest_true]
  · exact OddWeirdSevenCertificateArithmetic.primeTest_true p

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

end OddWeirdSevenCertificateFloors

namespace OddWeirdSevenCertificateArithmetic

open OddWeirdSevenCertificateCoordinates OddWeirdSevenCertificateFloors Finset

private def Candidate (b s q e : ℕ) : Prop :=
  (¬ ∃ S⊆b.divisors,∑ d∈S,d = s*OddWeirdSevenCertificateTerminal.powerSum q e-2*(b*q^e)) ∧
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdSevenCertificateTerminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdSevenCertificateTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdSevenCertificateTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdSevenCertificateTerminal.powerSum q e := by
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

private theorem close_common {a b n s p r : ℕ} (check : OddWeirdSevenCertificateResidues.closed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*OddWeirdSevenCertificateTerminal.powerSum q e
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
  exact candidate.1 (OddWeirdSevenCertificateResidues.closed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

private theorem close_gcd {n s p r : ℕ} (check : OddWeirdSevenCertificateResidues.closed n s=true) : Search n s p r :=
  close_common check (dvd_refl _) (dvd_refl _)

private theorem close_power_gcd {n s p e r : ℕ} (check : OddWeirdSevenCertificateResidues.closed n s=true) : Power n s p e r := by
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
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdSevenCertificateTerminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdSevenCertificateTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdSevenCertificateTerminal.checkTerminal_sound check current.2.1 current.2.2.1.le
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
  OddWeirdSevenCertificateResidues.closed n s || OddWeirdSevenCertificateTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdSevenCertificateTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdSevenCertificateTerminal.lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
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
      OddWeirdSevenCertificateResidues.closed n s || decide (10^21 ≤ n*cachedMinimum p (r+1)) || decide (2*n ≤ s) ||
      decide (1<p ∧ s*cachedNumerator p (r+1) ≤ 2*n*cachedDenominator p (r+1))
  | .power n s p e r =>
      OddWeirdSevenCertificateResidues.closed n s || decide (0<p ∧ 10^21 ≤ (n*p^e)*cachedMinimum (p+2) (r+1)) ||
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

end OddWeirdSevenCertificateArithmetic


namespace OddWeirdSevenCertificateArithmetic

open OddWeirdSevenCertificateCoordinates OddWeirdSevenCertificateFloors ArithmeticFunction Finset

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
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdSevenCertificateTerminal.powerSum q e := by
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
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdSevenCertificateTerminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdSevenCertificateTerminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  apply branches _ slotsLo slotsHi allowedHere ys rfl q e repeatPower fits
  simpa only [num,sumB] using candidate

end OddWeirdSevenCertificateArithmetic

namespace OddWeirdSevenCertificateArithmetic
open OddWeirdSevenCertificateCoordinates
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
  #[(0x5555,2), (0xaaaa,2), (0x55555555,4), (0xaaaaaaaa,4), (0x5555555555555555,8), (0xaaaaaaaaaaaaaaaa,8), (0xc18,2), (0x1830,2), (0x55555555555555555555555555555555,16), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16), (0x630,2), (0xc60,2), (0x555555,3), (0x1860,2), (0x3060,2), (0xaaaaaa,3)],
  #[(0x618,2), (0x6183,2), (0x3186,2), (0x618c,2), (0xc183,2), (0x3180,2), (0x1863,2), (0x18c,2), (0xc306,2), (0xc18c,2), (0xc618,2), (0xc0c,2), (0x8630,2), (0xc603,2), (0x5555555555,5), (0x1bd5,2)],
  #[(0xc063,2), (0xaaaaaaaaaa,5), (0x3183,2), (0xc060,2), (0x306,2), (0xdea,2), (0x180c,2), (0x5555555555555555555555555555555555555555555555555555555555555555,32), (0x30c,2), (0xc186,2), (0xaaaaaaaaaaaa,6), (0x3063,2), (0x63018,3), (0xc030,2), (0x55555555555555,7), (0xc181,2)],
  #[(0x183,2), (0xc3,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,32), (0x618c3,3), (0x180,2), (0xc0c3,2), (0xaaaaaaaaaaaaaa,7), (0x555555555555,6), (0x60c,2), (0x61830,3), (0xc60c,2), (0x18630c,3), (0xc180,2), (0x6180,2), (0x60c18,3), (0xfdd8,2)],
  #[(0xf555,2), (0xfbb0,2), (0x3030,2), (0x618c30,3), (0xf3de,2), (0x7aaa,2), (0xf55555,3), (0x7aaaaa,3), (0x186,2), (0x30c18,3), (0x63060,3), (0x18630,3), (0xc3186,3), (0x603,2), (0x7eec,2), (0xfeec,2)],
  #[(0x180c60,3), (0x7bcf,2), (0x30c618,3), (0x6f55,2), (0x79ef,2), (0xbd55,2), (0xc79e,2), (0xaaab,2), (0xfbb3,2), (0x318630,3), (0x60,2), (0xe7bc,2), (0xd555,2), (0xf760,2), (0xc318,2), (0xcf1e,2)],
  #[(0xf79e,2), (0x3c78,2), (0xf555555555,5), (0xc31860,4), (0x79e3,2), (0xc3060c60,4), (0xfdd9,2), (0xbd5555,3), (0xdeaaaa,3), (0x6f5555,3), (0xaaaaaaaaaaaaaaaaab,9), (0xf5555555,4), (0x7aaaaaaa,4), (0xc3060,3), (0x3f76,2), (0x3de0,2)],
  #[(0xf1ef,2), (0x6181,2), (0xc6031830,4), (0x30c0,2), (0x181,2), (0x7f76,2), (0x1860c0,3), (0xeaaaaa,3), (0xeaaa,2), (0xc18630,3), (0xdeaa,2), (0xe78f,2), (0x55555555555555555555555555,13), (0xf78f,2), (0xc1830c18,4), (0x63018c,3)],
  #[(0xf3c7,2), (0x3de3,2), (0x78f0,2), (0xc1860c0c,4), (0xc0c18,3), (0x3d55,2), (0xbd55555555,5), (0xd55555,3), (0x3180c6,3), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,24), (0x630c6,3), (0x60c60,3), (0xf766,2), (0x183060,3), (0xde3c,2), (0xf767,2)],
  #[(0xeaaaaaaaaa,5), (0x180c618c,4), (0x6f55555555,5), (0xc300,2), (0x30c6180,4), (0x618303,3), (0x3fbb,2), (0x7aaaaaaaaa,5), (0xcf78,2), (0xc18c063,4), (0xc6031863,4), (0x180c18,3), (0x3180c0,3), (0x18600c,3), (0x6300,2), (0xbf76,2)],
  #[(0x37aaaa,3), (0xd555555555,5), (0xc1818630,4), (0x600,2), (0xc6030,3), (0xc18186,3), (0x3c7b,2), (0x6f5,2), (0x60c18c,3), (0xdd9e,2), (0x555555555555555555555555555555555555555555555555,24), (0x60c0c3,3), (0x7aaaaaaaaaaa,6), (0xf1e3,2), (0xc1831830,4), (0x37aa,2)],
  #[(0x3063018c,4), (0x1860c60,4), (0xdd86,2), (0xf1e1,2), (0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555,64), (0x3180c618,4), (0xdd83,2), (0x30c6183,4), (0xc6183,3), (0x18630c0,4), (0xbd555555,4), (0x555555555555555556,9), (0xc18c063060,5), (0x18630c18,4), (0x3018,2), (0xdeaaaaaaaa,5)],
  #[(0x6183063018,5), (0xeaaaaaaa,4), (0x3180c60c,4), (0x37aaaaaaaa,5), (0x186060,3), (0x1e78,2), (0x318060,3), (0xf55555555555,6), (0x3de7,2), (0xc61830,3), (0xaaaaaaaaaaaaaaaaac,9), (0xc03,2), (0xf763,2), (0xc78f,2), (0xc3180c,3), (0xf783,2)],
  #[(0x61bd5,3), (0xff76,2), (0x618c30,4), (0xfbb1,2), (0xeecc,2), (0x3d5555,3), (0xc0630c18,4), (0x1800,2), (0x3eec,2), (0xd5555555,4), (0x1e7bcf,3), (0x7dd8,2), (0x630618c,4), (0xc183180c618c,6), (0xeecf,2), (0xeaaaaaaaaaaa,6)],
  #[(0x7dd9,2), (0x18030c618,5), (0x3180c60c18,5), (0x183063,3), (0x1860c0c3,4), (0xbd56,2), (0xc030,3), (0x183018,3), (0xdd98,2), (0x7aaaaaaaaaaaaaaa,8), (0x1fbb,2), (0x1e3c,2), (0xdd8f,2), (0x600c31860,5), (0xdeaaaaaa,4), (0x6f555555,4)],
  #[(0xc01860,3), (0x18c3060,4), (0xc19e,2), (0xc0c1830,4), (0x3180c183,4), (0xbc1e,2), (0x3186300c,4), (0x303018,3), (0x79e0,2), (0xc6018,3), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,64), (0x7aaaaaaaaaaaaa,7), (0xc18183,3), (0x60c3060,4), (0xc0600c3186,5), (0x1860c603183,6)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .scan 48667311 96668160 277 3
private def z0 : Certificate := (decode 4096 (inflate 153 0xc1ba1806c740725e0638c078307806b8245063c1bf97ac84ac51ef79e9857830f5c2982874187a0ef061b00df1786b0d86783047e6f084a1fd7734184f1e2e0890307818783050e860f00cf10b8c07836c30f43e12ab06001e0188c07818783030d860f00af2151107c966d6a00448183c0c3c1828743078067885c603de982f58061e83bc186c037c5cf5cacd9e0c2e01ba018c3d9744662c037c5e3f022b75dbc030c70e461867c02cf08)).1
private def s1 : State := .scan 233569413 466022400 1087 2
private def z1 : Certificate := (decode 4096 (inflate 123 0x7c58114004b33742b6ce80734dc06341895643bf9a385d0b1a6086c64314d00061870aa9ea8ad8d83003392397a02234a93000c7066f48612ab003022e0603492374991002460386b1ac5082b0022e0603492374991002460386b1ac5084000c00c091cbd0111a549806d59bc10b00cad4bd0111a54983d0382c8e79393181802bd9ba020f6930a3cab08)).1
private def s2 : State := .scan 233569413 466022400 1009 2
private def z2 : Certificate := (decode 4096 (inflate 110 0x36150910037a30873022e0603492374991002460386cea2517eb802280300baa6d05992b36000b952e292406000312330439812dd7033471285b0e1a189e00dab37939639707a5c52480c000624660873025bae0668e250b61c34313c1ec0a4e5885802270e60450012ccdd0adb3a01cd371078d52a8b325801eb904)).1
private def s3 : State := .scan 233569413 466022400 919 2
private def z3 : Certificate := (decode 4096 (inflate 120 0xa14500111034e29320a6d4181108c7cc0063ba2022803005965bd78d488193d31e8c010e603029a0089c3a2618a6c5a4b36fd2c0310d9e0c2295a86dc83120d18c18d8d304f006188dcf831393181a68c0854667603838026006d18c23f0c8449cac00186f3840089c398114004b33742b6ce80734dc41e354a00492360031e1e1127301f61904)).1
private def s4 : State := .scan 233569413 466022400 877 2
private def z4 : Certificate := (decode 4096 (inflate 155 0x44801c4a14500111034e29320a6d4181108c7cc0063ba2022803005965bd78d488193d31e8c010e603029a0089c3a2618a6ef40d7440181879784fe9613c88062370ef87f2632c9e5ca9714920300018919821cc096eb819a38942d870d0c4f00106a14d181bd8b01a691a8c4d0c0600c0de1f09fd2b06000fbc3678308a493ff17a56dc0d3e00672472f4044695260018e0d79604880000c6980073418724613a01c5e25cb1ec3209b42b060fb1e)).1
private def s5 : State := .scan 233569413 466022400 829 2
private def z5 : Certificate := (decode 4096 (inflate 121 0x133e94c407744341a923087436e4189068c60c6c698278030c46e7c189c98c0d346042a333b01c1c01300368f7d28cac2e5a1861c365b1b9241c6135004461b3a035b265fa5915e7e0ca403372038d81a7260b6b027911a84822e18b1ff3470ba1634c10d8c8629a000c30e154385b00013eebffa37220048371e61841b57280f43f13fa560c03f37)).1
private def s6 : State := .scan 233569413 466022400 787 2
private def z6 : Certificate := (decode 4096 (inflate 127 0x5ce4711d1c630910e14b2794c83634011d01cc00c06a441a78601845e5733004e8015a97a0019ed9ac1c198a83f2c0600c1d0be11a914d27115a58600c3782ccbf4b36bcff96188dc4ac748a6d246139301825bbce1002270e60450012ccdd0adb3a01cd371078d52801248dd6861108c4427860accf0c0180c7f6e28698c2a3326000c0df3793ed1e4bf7730cfb1e)).1
private def s7 : State := .scan 233569413 466022400 751 2
private def z7 : Certificate := (decode 4096 (inflate 130 0x21d6d604f223509045c3163fe68e1742c69821b190c534001861c2a870b600027dd7ff46e4400906e3cc30836ae5148dc79eb55e0045a6863ba20f4f1e93ed16abf774b628008881a714990536a0c088463e60031dd1011401802cb2debc6a440c9e98f460087301814d0044e1d130c5377a06ba200c1188867657069e3000710604c64c030c46e3f1e93ed0e26fa0cd40362)).1
private def s8 : State := .scan 233569413 466022400 733 2
private def z8 : Certificate := (decode 4096 (inflate 122 0x31a6096ef3840089c398114004b33742b6ce80734dc41e354a00492375a1844231109e182b33c3006031fdb8a1a630a8cc98003089800199cce4500d4693ed0c8efa0ce4c06096ef3840089c398114004b33742b6ce80734dc41e354a00492375a1844231109e182b33c3006031fdb8a1a630a8cc98003089800199cce4503d0f997e95eede8860fb00)).1
private def s9 : State := .scan 233569413 466022400 691 2
private def z9 : Certificate := (decode 4096 (inflate 124 0xa56dc0d3e00672472f4044695260018e0d79604880000c6980073418724613a01c5e25cb003025b958d8c2211285c8e610b0044c0d17034f861300618fb3aada17d02ff5dcd2ff50910037a30873022e0603492374991002460386cea2517eb80228030049a97a5876461c180301a610686cf4611995d340106cf00f49a4874f019e9c4fe97af79fc6cfb1e)).1
private def s10 : State := .scan 233569413 466022400 661 2
private def z10 : Certificate := (decode 4096 (inflate 112 0x8e80e6006035220d3c300c22f2b998027400ad4bd000cf6cd60e0cc541f96030060e85f08d48a69388ad2c312cc6b0271c61871e11b45b07e83249f003392397a02234a93000c706bcb02440000634c0039a0c392309d00e2f12e5801812dcac6c61108942e47308580226068b81a7c309842e3f2e846d1a41fa0b050fd9)).1
private def s11 : State := .scan 233569413 466022400 613 2
private def z11 : Certificate := (decode 4096 (inflate 153 0x10b600027dd7ff46e4400906e3cc30836ae5148dc79eb55e0045a6863ba20e715aaf53400c060032600c30af66fb42b388feee6180e0f1aa5002491bad0c22118884f0c1599e1803018fedc50d31854664c001844c000cce67229a31844c0734301834729a041368c04fd040d346042a333b01c1c01300368f7d28cac2e5a1861c365b1b9241c6135004461b3ad1c1d8c008848c3123304500107634d25a30018f60504da17162ff5dfc5bf37)).1
private def s12 : State := .scan 252766899 503808000 709 2
private def z12 : Certificate := (decode 4096 (inflate 111 0xe480ca15c50c009186241a499f4a6203ba21a0c3d976a8b11b94418c13ddf4b39db99d802e723a9ea8ac0301c433a068bc2a3bd299800183018baa5509560c2219d0345e151de94cc000c1858a10588d8c29a00cd7872910b6425571b18000610bac863283063067210558062599c0c648b0600c00e4b0f918328d08)).1
private def s13 : State := .scan 252766899 503808000 619 2
private def z13 : Certificate := (decode 4096 (inflate 121 0x608941a5b2f40302466094ce284c09300f23eda600389428a00222069c526414da831d5589994b43118065223606a6c901942b8a1801230c4834933e94c407744341a92308747e190493a020fbe9341ae7298800e697fce4ef72038d81a7260b6b01828f2ac124f11000624d06b9ca620039a5ff393bdc80e36069c980183033c0e64b00c1f61904)).1
private def s14 : State := .scan 252766899 503808000 547 2
private def z14 : Certificate := (decode 4096 (inflate 131 0x6facb7691980610e6180e219d0345e151de94cc000cfbc3678308a493ff17a56dc0d3e00672472f401853caa82fe9569c3fb7501140c062451096862cb7691980610e6180e219d0345e151de94cc000cfbc3678308a493ff17a56dc0d3e000de55fa7c87ebb0e9d428190a8a06273be9341ae7298800e697fce4ef72038d81a7260b6b027911a84822e180f40713325837cab04)).1
private def s15 : State := .scan 252766899 503808000 499 2
private def z15 : Certificate := (decode 4096 (inflate 144 0x601a7c603030e5134606d7fd63a453692309c980c12dde70801138730228009666e856d9d00e69b883c6a94009251e13fa55be8ffb2e58032b74403022984304f77d2ce76e67600b9c8e23a38c61221c2964f29906c68023a03980180d48834f0c0308bcaff705fd2d44f3f00062cb7691980610e6180e219d0345e151de94cc000cfbc3678308a493ff17a56dc0d3e00672472f404440d40826d0ae787faec3f37)).1
private def s16 : State := .scan 252766899 503808000 463 2
private def z16 : Certificate := (decode 4096 (inflate 119 0xc217590c652a400b8a018118065220d07066c2a122006f4610e6045c0c069246e93220048c070d9d44a2fd70045006009352f4b0ec8c383006034c3f789fd2f42f3f300627142b8a1801230c4834933e94c407744341a923087436e4189068c60c6c698278030c46e7c189c98c0d346042a333b01c1c01300368f7c03fdc27f4b333cfcc362)).1
private def s17 : State := .scan 252766899 503808000 421 2
private def z17 : Certificate := (decode 4096 (inflate 136 0x86ff2632c9e5ca9714920300018919821cc096eb819a38942d870d0c4f00106a14d181bd8b01a691a8c4d0c06083e96214961d286000bc800611d004764906005e41806ba200300399db21332fd339bf5d91418190a8ef4a6600067de1b3c1845249ff8bd2b6e069f003392397a02234a93000c706bcb02440000634c0039a0c392309d00e2f12e5801812dcac6c614093ed128bf7730cfb1e)).1
private def s18 : State := .scan 252766899 503808000 397 2
private def z18 : Certificate := (decode 4096 (inflate 166 0xc0609e00c311b9f0627263034d1810a8ccec0707004c00da3df4a32b0b96861870d96c6e4907184d4011186ceb47076300221230c48cc1140041d8d34968c0075a61c5a68609e42e155a605e5813c8ed6a1c18e700e3f7c8449f686243d3c6117a848801bd1843981170301a491ba4c88012301c3675128bf5c0114018024d4bd2c3b230e0c0180d30834367a308ccae9a008367807a4d243a7906cf48c30189a0c2279c873021403ebc38c15e30ddf1332fd2acfe7f6ea01bf0c)).1
private def s19 : State := .scan 329556843 654950400 313 2
private def z19 : Certificate := (decode 4096 (inflate 102 0x2710afe4e6e7208bf921a1886c4400c60043a1d3a9f7ba64b747bde7b4dbb5fb89c28750e37429e67a0f0737cdf54800c4627dab01c5e1511ca182e286e5f5e79eec4ab2153c18656372cc1c4ae8869cd1e12ac83cf0c060e143a871be1c172618904e6a5e955cd0c7391831833df56428df08)).1
private def s20 : State := .scan 329556843 654950400 229 2
private def z20 : Certificate := (decode 4096 (inflate 135 0x43830c09c4fa79ae8980fe2c6a446c0d4d9203285714300246189069267d29880ee886834a03377c4cc956dee89e39fcd0f0c23110a848a0d3b0180e370e0c302713e9e6ba2603f8b1a911b035347b0c8249ddc7f5dd2a3110a848a0d3b0180e370e0c302713e9e6ba2603f8b1a911bc2c124e6d4ff7b8983fbc82735203442ed158341a4530a557a9b0d8c83e5d272e19e8278078368d04)).1
private def s21 : State := .scan 329556843 654950400 199 2
private def z21 : Certificate := (decode 4096 (inflate 105 0x61434400734bfe7277b901c6c0d39305b5813c88d4241170c58ff9a385d0b1a6086c64314d00061870aa1c2d80009f75ffd1b9100dabaada15878ff5d8024712834b65e806048cc1299c509812601e47db4c007128514004440d38a4c829b506044231f30018ee8808a00c1e55826d0da8fa08f1efd9)).1
private def s22 : State := .scan 406346787 806092800 227 2
private def z22 : Certificate := (decode 4096 (inflate 110 0x245a49983e5c640ff50c61e78d6c3c03cc1820db8925b6e280b968a5a30dfe255a03b338dbd5a8cc5a60d58f158c01891030c7d9330f20c63a2ab18c3ce7b027730f8983063018de212b033fd6c706dc492da614f4dad41e66181e133ad75a0f9592caa0ab00c5264803bb37a54ab060037cc3a3ab000c6a01be6f04)).1
private def s23 : State := .scan 406346787 806092800 163 2
private def z23 : Certificate := (decode 4096 (inflate 116 0x850c2799e83f8c0d2485de4190a8a06273be9341ae7298800e697fce4ef72038d81a21afc4cc964efc7a3c3cf03c30fe260c1fde4139a901a21768ac1a0d229852abc06b149cacc9a7bc5010e897cf4b4da846266009ad2615309852a1cc6b5c9d787f5d801bc0367fe20db8925b6e280b968a5b738c45eb4de9b6255688e881d3f04)).1
private def s24 : State := .scan 54908009541 108904396800 145 2
private def z24 : Certificate := (decode 4096 (inflate 101 0x618b8ecb73f3c627dab018070d042b9c69e309dcc3e260c18c063df82ab9473f01e92675aeb41e232892c25c83f6ea00c2868348b4933ad75a0f11c2c20b2ef7730e158d9ac9b73e78c0187b02821634933ad75a3f00dd863db06066568f0558062932401860df1e9e8183caa560f57baa)).1
private def s25 : State := .scan 502334217 995020800 193 2
private def z25 : Certificate := (decode 4096 (inflate 119 0x30cebcb801d1e1ec0e6078074f3c181e78c4fb56030f4da12ab3ad99c60f1edecf161b8078f6c1700f1ee86004f3930e8c6b212af2bd7431da0f3c0f1adc773d80783183261f131f6610580f0325730c5f383caa82acc32e36f03c3da6ab3c0f19418187bf6ad33020d2206648cd300c681563171b1878f74030782b033af28acf0795ad704)).1
private def s26 : State := .scan 521531703 1032806400 173 2
private def z26 : Certificate := (decode 4096 (inflate 120 0x9f48b4933ad75a3f378215c77580f3c0f0c0a21e39fcd0f3c6b61e01e60c106dc490183037cde10725faec7861705534cc171f34f14407805ce8c184e2152f47c7a10d2a780c06cfb23781e1ed3559e078ca43a2540841603c0c95cc3175e7acb8cc3363fd6c37db7bc2660f814113d6f9f307746600f94c6c7465528ab033af5d4b0679be6f04)).1
private def s27 : State := .scan 3199581 6297600 193 3
private def z27 : Certificate := (decode 4096 (inflate 106 0x63c301e3b41e781e35b8ee7b023f7c40182a9a660b8f9a78a261608580f0325730c5b0ff6ac631e39fcd0f5c26e67479e01e5947fa5563c30063b41e781e35b8e7bd5608817030e1507c9158c7a660b8d8f8633a3cf01e667ed5600603c22326b5a62bef03cddd59700f40d603c9c54cacf54c33cb7a1)).1
private def s28 : State := .scan 3199581 6297600 167 3
private def z28 : Certificate := (decode 4096 (inflate 114 0x72c0c4ce158d9d67277308be8212ad4bbde7a30a642e1d198b78648038fc0210600044e5730c5f3b72181bc265b14cdcae21feb6415870ac6cd63e554037958f5be158c018604f4c1bd91eba3bd29c75610a2a78c00d4b8ccfa45a499d6af50958002a5f4ee7b47b37ddd220d23d747401698221a170e67c3376636f03cfb0c)).1
private def s29 : State := .scan 3199581 6297600 127 3
private def z29 : Certificate := (decode 4096 (inflate 125 0xcb801d790d8ce6e451096862cb7691980610e6180e219d0345e151de94cc000cfbc3678308a493ff178518dabb43283df6b23fc08b10b7f2a958c7fabc0c0c607806b6f09c42bf939b9c822fe4868621b11003180f36c4ab1873f8b7864803bb31e07055883f1803ee7b60c0ccaeb20ae01ffa39eefec958198be76e7cf18030f66f04401fd76307e9553f1e)).1
private def s30 : State := .scan 3199581 6297600 103 3
private def z30 : Certificate := (decode 4096 (inflate 172 0x3c6011e781e18e1b4c007128514004440d38a4c829b506044231f30018ee8808a00c016596f5e3522064f4c7a30043980c0a6802270e898629bbd035d100608c4433b2b834f180038837a4332fd2bcabd13cbea06ad63e3d7917c1450300d70af2693a187bcae15a7ca20c30d2d364d5382258febb8348e280cdcf9e313ed580c3d3682b887edd40063290e897cf4ba797410ec1f7764d813b987c4c183180de1323b6c1b7124060c2a7bb0c56a25841bca96003bb45359d61ee1b5474cb0c03f0c)).1
private def s31 : State := .scan 3199581 6297600 79 3
private def z31 : Certificate := (decode 4096 (inflate 192 0xb78f2c00360524300146f7d5a883fd76240c0346e4400906e3cc30836ae5148dc79eb55e0045a6863ba20e715aaf53400c060032600c8981a61a38a861813001cce4803934d27863d242fb806a6e8755b474a7e82608c03f43043887fbc06a43c2333e1ba3c1ae01801836c300b8fac78184441e0c1ebab12e5ba985c28683300de0d701e00c1b61c2b1ac018a3e00a53faec0717030c782f45fecb89881ec79a27f5dcd06114925b6e28063079550556b4e7e609a7261d18880628d0440062313ed580c3caae542a783088ca2c46094832c5aa6253dbf0c)).1
private def s32 : State := .scan 3199581 6297600 67 3
private def z32 : Certificate := (decode 4096 (inflate 169 0x1e01835c28078378300170a1d00c08c0329106c10f3607806b80628f001e0df06186b580015e0183d24060f01f0618a3c0723019e0c13a1ba1802bc3c0000114078024c074f417f4ae4af44f6c678062520c1e0dd0c0143a183d0706b82681801cce4d24060033c3143c25a46f9f802f20c035d1001801cce4d24060033c379b425a6af9fc1a2b1b9241c6135004461b3ad1c1d8c008848c3123304500107634d25a3001d6987169a181828787c2664f367cfe0d2207b565d082c15fa740)).1
private def s33 : State := .scan 5240071683 10421898240 379 2
private def z33 : Certificate := (decode 4096 (inflate 107 0x41ee7208bf921a1886c4400c60043a1d3a9f452172630d564e58304b77d209cd480d10bb4560d06914c294c3b662560c09660e2574434e617249242e46c146baa6d095601a2fe4868621b1100318010e874e80d9784aae2f76895d10d3985c90079782ac23406ba21b96180f485560c9245ed8b060a3cab08)).1
private def s34 : State := .scan 5240071683 10421898240 313 2
private def z34 : Certificate := (decode 4096 (inflate 119 0x5360fa296dce3117ad48e339b914425a18b2dda4660184398603886740de982cc9c4bfd900019f7904e6a406885da2b068348a614aaf5361b19a486236069f64a09273417ddcc0d2d36a118998026b49854c2614a8731a0d9eeb4572b74403018f0f82cc9567ce880eed07d2d36a118998026b49854c2614a8731a0d9eeb0c70d272b030fb04)).1
private def s35 : State := .scan 8639037099 17004149760 73 2
private def z35 : Certificate := (decode 4096 (inflate 118 0x2ffe4868621b1100318010e874ea7d1485c9a230ab6983ef07b8a0e3630a68f65d04939c4beee9e54a4803bb5fb89c28750e37429e67830379b6255648e89e1e60f9f37aae49b3232c8c74662a691395cc316c38fcba08b8a7bdd01220306782e8ba980197003af0f0f3ee80e8f0558062414759879e078e68328c8303066f0c03795ad704)).1
private def s36 : State := .scan 141623559 274260480 73 3
private def z36 : Certificate := (decode 4096 (inflate 158 0x271ad6f00e2de68d7d3b9e982b8aeb2483dfc6281754a95e47c64b2fd888fcb9c14f61b0221e233cd98d66463c38bcfc77e1828d754156d9f3db0221c28fc78ac60065c00f672b00c3140330f65c56064b2fdb56f415701ff452641fd633d65c7ba730ef3f0b91857b04330cdbc7807e9982eff5bde0ab36f0006119030de42cc00a78f4ac1e999eb373050a3230886238e560c64dedc7334c615f0630f63d1c60f0558c3900303d0158319ea5631f22ab92)).1
private def s37 : State := .scan 141623559 274260480 47 3
private def z37 : Certificate := (decode 4096 (inflate 124 0x98035c28c180783115619eddb3f0c46280615faec0113d02f4bfb28348d8c01b3cf46f5701b7a556a59e30781b61e0b4b17e345a4b21559667e6306002e5c0af01a81047053e577441c1b6ade954b62926c915a480cb4960cf2182b02ccbc3cb9dd4ab0f00c31533f2fd7600fb03e3caca7c3a7b11a84a7320c31e1e08ada0c6801bcdfab2567a82accfb0c)).1
private def s38 : State := .scan 141623559 274260480 37 3
private def z38 : Certificate := (decode 4096 (inflate 119 0x3c51806783780e8030a1831feb1806cf042d32e9f2b984e0013cd778e71c68941a5b2f40302466094ce284c09300f23a36f41664af40f440d17ad48e339b914425a18b2dda4660184398603886740d1785474037782cc976ef7bc46930a984c2950e6341b3dd68ae56e8806045308609eefa595ea34124e574ed3c0d311fc20ac33ac378fa55)).1
private def s39 : State := .scan 193153653 382894080 229 2
private def z39 : Certificate := (decode 4096 (inflate 110 0x66c7fad86fb6f7876802e360bbec27878b9d072892caa12cf01cc317cedcf9e313e3033e1908333c2490be76e7cf18030f65d044c62f9db9f3c634f7c2ca3c3c31ad87806cffc5847aef80411076f7876802e361b565c56067b60de9563181e01adbc03c3d754a96000a903e0456300f03067552cc32e36a96f0f04)).1
private def s40 : State := .scan 193153653 382894080 187 2
private def z40 : Certificate := (decode 4096 (inflate 113 0xf15e5500e80a21e01e1e07d9187cdb09e0c060e143a871b19f67546c0fbba4110ff00279c98746221509141a77d5d5380febb18a3c3cf1ad87806cffc5847b7b07faf66e140a02e5a2600de1f8955803a3170f586fb6f7876802e360bbec27878dec071b9631f12ab76cfc3c0c95cc317cedcf9e313ed580c3d3684accfb1e)).1
private def s41 : State := .scan 193153653 382894080 151 2
private def z41 : Certificate := (decode 4096 (inflate 134 0x2db438dd0a799e83f8c0d2485de4190a8a06273be9341ae7298800e697f8ab06ef09992f55f5d6f1e0f16f9141a760301c6e1c18604e27d3cd744c07f1635223606a6c90194237df24e742fbb9828ff5ecdce8741dcb452db9c622f5a91c673722884b4316586b0dab04939953eee94fcf4b4da846266009ad261407c4bb47fe89200eed7ee270a1d438dd0a28d597420b827ac079e362)).1
private def s42 : State := .power 5220369 10076160 67 1 2
private def z42 : Certificate := (decode 4096 (inflate 130 0xd4a61d1d5e87aec46a129b1159eeee8c44225318547e3d431ecb9306094e67f3338541cdf37823a29ec09d51556e1b320f1d6463fd6880740d6ee00790da9433f064ac3d015de7cc75f781ef9b61e7b78f6c079e1f76777730c075fdf5fb6b6882ae73e606f3cd81f8b91853d36558af181e0db3ff03c958051bdf558dd32ef1e01d3d6f7baf66e9e785228eb300baa54ab)).1
private def s43 : State := .scan 5220369 10076160 73 3
private def z43 : Certificate := (decode 4096 (inflate 138 0x183088455bd21754ff570a60060cf036186720b3945224b0f755991ae740603ebadafc15953f37f2101804652987e95592f180ca254402e741c98df2e3753986c3aa0f2916c558dd3cf3601e6eeabb79e958de90c8e6b0a61d70b7872ca18796079b03f11dfdaad678c060f2c0f3601e0c0de9533078374f3cd837766d6de147679e782ac184cc3061e0acc1fd0330cdbcf52de1d3030a2500b367)).1
private def s44 : State := .scan 5220369 10076160 59 3
private def z44 : Certificate := (decode 4096 (inflate 152 0x37c40c7e19200eed7ee270a1d438dd0be521c4ab087667181a97199f48b4933ad7583162841b17ebb886d65b4c85c3a3316983565dbb29d0431533765860038f95c87580780223476b59918074f5bde2839c98c028dbc415639f3db000d402ca0066c75e0186f0f59b1d556a1ba1dc28cb801d1907ee80c07d9823f682601e5c22f078a498c3678218e9d9d187bcae57ea42a3528b1216b00f9981e02ab18a79e6c0b26fd66decbaac6f5c)).1
private def s45 : State := .scan 5220369 10076160 37 3
private def z45 : Certificate := (decode 4096 (inflate 201 0xc74342c6e8f0f78c02bc1ba06ef0559e7cc60170a0c0d38a4c829b506044231f30018ee8808a00c016596f5e3522064f4c7a30043980c0a6802270e898629bbd035d100608c4433b2b834f1800388302632601c9a0d0e01c425a180301ab50631e924b0384ccbf4f16fe3d1e781e3f6045f2faef908d7030c0774403022984304f77d2ce76e67600b9c8e23a38c0324b2a992f14f6671b0d9e1861c2b1b3ace4ee61f13060e851f97420e2bf5df210030b2fdb6f9b95c41bd3682afc3fa9b7bc061c0af01a976882ac2db9af337ad5309657b4f1e2b78c029e6f4da0ab4b718d8f87)).1
private def s46 : State := .scan 6230763 11965440 61 3
private def z46 : Certificate := (decode 4096 (inflate 181 0x14898cb2280c7acb8eb4e8acd6774892c8556537bc46511f5ec78cd0af85c8c2bd97164bebb19b78f00fd3305dfeb78baa6cab65bdcc29ea21e01fa660b8c0d259b2b05edd4dc8e271200461eb3754d603ddafc0f2e1fb5713f643c1e581e6c03db563c9818512a20f81260f06f1eba9667b6de84ac03cdcee23a12b065d5571833c1e3dadbc38af7952b49edd4dc8e6b3b1ec7932e361b3ea83c0f48560c743a7a896b4c0c2887bae15bde867819d1e0fe42f782b00c45a4b01563023e59b3999e0f630a79661ea0219edef)).1
private def s47 : State := .power 168399 314880 37 1 3
private def z47 : Certificate := (decode 4096 (inflate 125 0x14f6011e188a8c3796518d9e08f5a0b1a633bd88de6cac67eca36303795b8e808e81a670d92c85590e33c0d60c60796f425633af1e2e0630dd06deb0ea3153489caf2f6a60cfc61c5e7e3a1b19855a20ab1cf8327a30de30c7b2e2b15ddccd7030d9f541e01d3d6f7bcd958cfdb4a287101bca97b6e30532e71f811983c0c18d5530cf3cba959c72cafa02ab)).1
private def s48 : State := .scan 168399 314880 31 4
private def z48 : Certificate := (decode 4096 (inflate 129 0xf1adeb5bc0c78a1b33f999c2b1b3a18a3e5d042e13ddcc085ca733f999c29eb7c6853e1d11ceec20ede82b0e1a031e959eb2e9ec36e5c0af07a1f057b4ff570af83187b1e8e307beac0346e560c00ee90dc367cdcb2877531d9e794ca787984d5c5b2ebcb7062edee601bcad46333c0c0c1aaa62acaa60af6aa58d3965d4cc33ab6eeab18b8275605533e8ac755335df92)).1
private def s49 : State := .scan 168399 314880 17 4
private def z49 : Certificate := (decode 4096 (inflate 138 0x35bc1450300d70af2686170a1d0c0c07cdcac2da7d24f00d7048a0c1837f2c1e0cb65a8c5d10c7d2147f8418b2c374f41c67873a53b0081433c2340037835c0780306d870af4ab1cef788d40f1a8033c1bc074018579afb54c2141b619e03d487837ad5068ab05780f01f650c03bd2b00185a9c21a35817b59debbb6e386e8f1ec08bbd866305787831c1860f06f51559a733c8566783f2ac6f5c)).1
private def s50 : State := .scan 631664649 1229291520 73 3
private def z50 : Certificate := (decode 4096 (inflate 132 0x30f366e746636759c9dcc3e260c1fde4139d06255a77c7af06130c880ec71d9f5e4303d841972d0691982cbf6db862d96a00597edb7a3c164719c54d0c2bd8221a0d23633d4b06f154da0bf21e0f1e28c30062670ac6ceb393b9845c6192841705fde86c5e0fdd01d8e3a3dbe17c1eee61cb20fdd01fa560608766b2eb063c3ed561b20327b999c0de42b08c819ef2a584687b37)).1
private def s51 : State := .scan 631664649 1229291520 67 3
private def z51 : Certificate := (decode 4096 (inflate 108 0x1d86c9078746221509141a760301c6e1c18604e27cc1c36a9f47f5d8f5c280a5c667d22d24ceb5d683c447b37842aa9f2b984b2bc06a5c667d22d21ea12cabace6ffc6dec8f5cc61ecba085827bba4719c54d2272b9862d87fbe543a3b0a066df58ac1801a97bf58002809e84abd1edd43a1a37462efa86ed5)).1
private def s52 : State := .scan 20376279 38415360 37 4
private def z52 : Certificate := (decode 4096 (inflate 167 0xf2c03c0f0618e868d8dd3d217ee31e0675e0600d4b8ccfa45a499d6bad1f81420f0bf5dd86c90db9702bc06a3410df4e78a1801b083b3e3c5830474f7878220c3c1818ddd667819b1d0e9e19b7831499001a4b3667c34063d2b71cac1e598783c1976baa6cabb7cae901801d1dd53f0650c0d6b30d3a1d118fe48ac188dd6583c15793f651b181bcad6b2c4183377dfb30f0188dc3a27c35601a363787b3e008600af4b6d5b4a6e7861aa985daea563181aec7a95b0a607aaf4cd62)).1
private def s53 : State := .scan 6500033001 12677856000 61 3
private def z53 : Certificate := (decode 4096 (inflate 124 0xc300f0608e9e36683030cdab043ed3830c33c18c18074342c6e8f0f78c029e67c0a085f4faee0c18378327af08c8181e5725d0430c7552c0bedd4018c19532b1ce83140cf060aad27b7501a5784680eb08c81b1712e1bcaea0c9f4824b0f55832d90558694193d965fb10f5971c32d069198187d530060cf5700a7957e9584680119031ee8eab0647cab04)).1
private def s54 : State := .scan 6948311139 13523046400 79 3
private def z54 : Certificate := (decode 4096 (inflate 115 0x41f7dd0802ca9f74bbbc6ea186046714015ec79294f0018ffb9a01b565c62cb46e9565890de0ac6984e6fe37952c061c061eb1599b18d9e7a633d2aed9ca871836107eed160afe9f98c195ab91853d21584640cf7952b030c08878b510ab472ab57230a7a42b0604800c3d862301e6fd62ae16008c8186f0f5831e1ec0036157b37)).1
private def s55 : State := .scan 6948311139 13523046400 59 3
private def z55 : Certificate := (decode 4096 (inflate 129 0x78619e0c60c03a1a16374787bc7308f9857b9082afedcf0838cdbc18678007a665faec190a92aa958177be7b6ac0b12d29e18dab02c45927bba4719c50f6045709d060f7f18e18b0600c4824b01560619f7c78d058718031ef9c0f802ca9e008ce2803862b94e82c094e6617fb5d87dba8c925b735fb604a7320c37cdcc10d8ce2b8e808a498c3869e98cf4abcbc156346)).1
private def s56 : State := .scan 8293145553 16058617600 67 3
private def z56 : Certificate := (decode 4096 (inflate 96 0x8500ec71dd62ac4b3f30302295094e67f3d086410b00f7730f33fdcd001816b8216dbebb85d2641fd8e862d3bb006c20ecf8f160c0609101ad68c079be8f05584740d38894c6591492cd9570af85c8c2bd8247363c35580032ea59b563c5683ef9860780ab5d60619b54b7a1)).1
private def s57 : State := .scan 8293145553 16058617600 59 3
private def z57 : Certificate := (decode 4096 (inflate 111 0xf1e0c61e43b815e0352d82bd821649eee61c3717229cdfe2b69821832d0691982300cc920222061bc3d6019752de070557b7cedb3461e0c0c060597ed2830d5608f8a78c3815e0352ef5055731def13a84a733f90f4060ab20fb750199fee68075cdd862a129ccfed56189f19e02ab92065d55798e14b125dfda83e55)).1
private def s58 : State := .scan 224139069 422595200 47 4
private def z58 : Certificate := (decode 4096 (inflate 155 0x585e2806341b518a9a44e56015edf1114f18446a129ccc2e3f00821de9c0698cb2fc315eeedaeee8c44225311ec30ac1867cdcb106c9c46a129f4aad975da964e232637cb8dd4e874463f922b0600728a1c406f2a55a4def9506bbe0480679570c8f004cf3b2b00af65c66a743a6b3b00af63c5763bba47359d8f63c86a3aaee8868dc4b86ab9800e4b0159d727a6f2b3d4b75c30063c818c91620d1f2a95a8aac18495bcaba2ac0303df2bd4b787)).1
private def s59 : State := .power 15309 26240 11 3 4
private def z59 : Certificate := (decode 4096 (inflate 198 0xf0de3cba95e77330dd187860bbe005807f7b058e871850dad61d1dc9750c64c3115c71e720b08c819ef0f82ab9be761e19d589f3b580787a7f405787d6db0e2d5c51bb9bd511e43a3a78378f63cf8a79e47f0155a1f6c3d70a3018378e300f0608e80daa6a5faec01af5917dba8063006ce82a7c3a3a06d7b0c7abdbe15d4eee63a0df50159b3cccbf8615d76b15e6c305140c035c2bc07cc4f0608ecf8f6d5b4c21fb5860af1e2e09d0c18678318300e9e81bf27f1b1bc71807bd09693ebb83436354555830df042cf61bd44c106d867a5582f18f07ec30b9d83ec00f6bb)).1
private def s60 : State := .scan 747706869 1474189440 163 3
private def z60 : Certificate := (decode 4096 (inflate 106 0x3c6015e0dd0018c29843eee96b0fb94755903a38dd731ac4eea7ce0339082ac2299b9f48818636ac791d4f8bcae618b61c7e6e5837bba5b14cdcaf4f1e2b41e0c3787c81ab2e9ed32170e8cc5bd2ae6bd761b199c47e185683c186f0f6019e6cc0005961dbf584f0cf5700a7a42b0b6b035eadbc30f0b04)).1
private def s61 : State := .scan 2900274741 5762304000 283 2
private def z61 : Certificate := (decode 4096 (inflate 100 0x987c4c183fbc82735203442ed158341a4530a56fe64e11fb7500c0bb79e313ed580e2f0a88e50c1714372faec15edf2113da6ddafdc4e143a871ba1451ab3784158190a9e0c32b1b9660e241e90c15616db8a02e5a261e8608838301a9b508c3d66f3d858c51f0c2b00c00c6a01828d08)).1
private def s62 : State := .scan 2900274741 5762304000 229 2
private def z62 : Certificate := (decode 4096 (inflate 119 0x68a5b738c45eb5238ce6e451096862cb7691980610e6180e219d0345e151d007be11272cb5e832f405cb452db9c622f5a91c673722884b43165bb48cc0308730c0710d641664e45fb750114a6ddafdc4e143a871ba14f33d07f181a490bbc83214de954c9724faec9a2324b6dc50172d14b6e7188bd6a4719cdc8a20c0b149cae49a78ddab37)).1
private def s63 : State := .scan 2900274741 5762304000 193 2
private def z63 : Certificate := (decode 4096 (inflate 118 0x3123300c21cc301c433a068bc2a3bd29980019f786cf06114927fe2f4adb81a7c00ce6ff13326327f1e80eb4572b74403022984304f77d2ce76e67600b9c8e23a38c61221c2964f29906c68023b6cfd3ec3f5dad48e339b914425a18b2dda4660184398603886740d1785477a53300033ef0d9e0c22924a4030df7c8449cb083a780c1b62)).1
private def s64 : State := .scan 3293532333 6530611200 239 2
private def z64 : Certificate := (decode 4096 (inflate 89 0x30c6ceb393b987c4c183180c7bf095841a5710ff00279c9874622018e3c20c030835e431948744be6c15ec20b1dcf6c1b712492caa0ba20c6521d128de5e0ab00c7f8013ce48de1fca936e7cf18a0410b1ed836e28b0558062920f801801e552b03e1904)).1
private def s65 : State := .scan 3293532333 6530611200 191 2
private def z65 : Certificate := (decode 4096 (inflate 102 0x7d29c42bf939b9c822fe4868621b1100318010ed7cc9a43f6ea306133ad75a0f958dcb30712ba21a730b923d65daa2b0469f2bf0c900776bf713850ea1c6e85146adf2106a0fbb9818be76e7cf189f6ac07178544729efd5158034f9442e1d198b7864803bb5fb89887aea8b26f7730c3f37)).1
private def s66 : State := .scan 3293532333 6530611200 149 2
private def z66 : Certificate := (decode 4096 (inflate 142 0x30c60043a1d3a9f452172688c2ada60fbc1ee2838d8c29a00cd78729100c46e1df0fe03e05aa9397806fe76b8d8d1b895d10d3985c92490b91c660ec69a7273d18a680ee8838841e6b5a1842eb21801db21332672ff6c18a848a0d3b0180e370e0c302713e9e6ba2603f8b1a911b03536480ca11850f2a82cc9f0bfd48f0c0c0bf713850ea1c6e853ccf41fc6069242ef20c854523f3793be8febb0f3c0fb1e)).1
private def s67 : State := .scan 3588475527 7106841600 191 2
private def z67 : Certificate := (decode 4096 (inflate 109 0x10631c1a47ae8ef4a710afe4e460de9542556359fcce158d9d6727730f8982520ce3c20acaba0cf2272b9862f9db9f3c62711f81420aecba0802a5f4ee7b60db8a3c25616d8ecfaf218ca58a097140453b80698860cf0182ac20d2b887fa8bca034c20f1d03c8556009d0c51f0cd5862805601c7cc0de59b6fb304)).1
private def s68 : State := .scan 3588475527 7106841600 137 2
private def z68 : Certificate := (decode 4096 (inflate 124 0x83b024117f2434310d888018c008743a753e8a42e4d11855b4c1f78398775049395d0afe76b806106dc492db71405cb452db9c622f5a91c673631dd49df87f5de08c14c004f3930e8c442a122834ec06038dc3830c0d3cbb547e0fbba3316f0c900776bf713850ea1c6c67d9d51b03eeeafc1a5710ff00279c98746221509141a3e55d515977d37781dab37)).1
private def s69 : State := .scan 3883418721 7683072000 149 2
private def z69 : Certificate := (decode 4096 (inflate 109 0x10b874662de19200eed7ee26207baa2f9bddd8e0c4ce158d9d6727730f8982532590c255c57c7a3c312da642e1d198b786480386efe12b82ffb0f11096d32170e8cc5bc27a84ac33d2d8d7d3b80698860cf0961d6b7b23d7474006fbe15801338563674314795777488348d8386b8a022947558019e552b00c7b7c)).1
private def s70 : State := .scan 3883418721 7683072000 109 2
private def z70 : Certificate := (decode 4096 (inflate 116 0xa4c8a212d0c596ed23300c21cc301c433a068bc2a3bd29980019f786cf06114927fe2f4adb81a7d62da1e11f58601e37d189f6ac0717854472860b8a1b97d79e6bbc7388a9be3d272e89eb0c386c1b7124b6dc50172d14b6e7188bd6a47190c51e64e61fed831fe004f3930e8c442a122834ec06038dc3830c79b625e83f6eaf03f1e)).1
private def s71 : State := .power 49157199 96038400 101 1 2
private def z71 : Certificate := (decode 4096 (inflate 118 0x250f60c45f1401c32329f9985c7e045927bb981c0af07a54fcba8c20c30eefed586086c6715c7404524c61c34f4c60146ddef5056f1e1870d8ecfaf218ca43a25f3d28187b2e8417d5fde0018dbc0fb279a35f4ee01a6218b4c21694fc58c774e4a7b1feaf031d7edff6dbc7e010441d85ee808d4b698f582165c7199c18daa560cbb7836a)).1
private def s72 : State := .scan 49157199 96038400 127 3
private def z72 : Certificate := (decode 4096 (inflate 104 0x8cc2819af560f70c5885c880c19c82c5de075e1e3008f3c0322603a2da80cf03df36c2f14046980f5ddbc037cdb0bc500c6e39bfd6f17031a8c56063cdaa674f485600ca530ed8ac3041cc367cf379561eb595adfcf0f1e6f1f23d2b782ac0db05de061e3dd54ac0cbbcad6b5e019e0636ad55796b)).1
private def s73 : State := .scan 49157199 96038400 103 3
private def z73 : Certificate := (decode 4096 (inflate 127 0x18dbaaf7764f603140e41d5750c622919992c0d593e905b158317541598f14f56aca31c31751eeeaf9e2e0075e71b7b238a0606f36e531ebb7e18ee8aca37dadd1fc5b801d19c6deb00cf2182b52ea0cc0d5b4cc171fe6670a8fdf160fe76b806e8fe2dc22fc60c5a608bc019e9596463a3314015ecdcac0cd6e6806d58f19d1e1edf30e3f002b030ceaae53c03f0c)).1
private def s74 : State := .scan 49157199 96038400 79 3
private def z74 : Certificate := (decode 4096 (inflate 128 0xab0c379c20044e1cc08a002599ba15b674039a6e20f1a8518dab2e9395dbcff5d9e5ef785ddb8f0031e18578300037958b7aec4c6f575acfc0d48a31b17ebbebc6a5a3d811799eee6362eb32581ae93edd40a0e595ed3c78d396e5e441f022b42e2c1e552b030de55831ecf5be165006306b85011600302d67fcb6640165890c7beb083dfc63862c6a28d042ca3dbf0c)).1
private def s75 : State := .scan 49157199 96038400 71 3
private def z75 : Certificate := (decode 4096 (inflate 141 0x678302c8c607863668f851ee30f56b53e977a5b97dba8037cde085d2faee24f0601e0c11d0c6cd072c8949554bf2feca5061b3baa9e0006681612595415799fa21e01fcbebcf35de39c71a250696cbd00c0919825338a13024c03c8fb69800e250a2800888f619aa93a7cfebb1e4ec06038dc3830c09c4fa79ae8980fe2c6a446c0d4d92032857143002461890693a1008449d867f5d83fb25a2faec3e55)).1
private def s76 : State := .scan 49157199 96038400 47 3
private def z76 : Certificate := (decode 4096 (inflate 154 0x3c030c3c18287433c25af061c6002bc00b8e47193c41a441e0db01e0188c035c0783030d8061700c062e36180c3c18a3c1664ab25746c2f063a0c303d70af01f313c18ed1056e5d462e3afdbdf7622b28df6b74780d9e188870a593ca641b1a008e80e6006035220d3c300c22e30c949cae1e7faee7335ad0c217590c652a400b8a018118065220d07066c2a122006f4610e6045c0c069246e93220048f0bb43ab3df6b740bea1eae37b753f0c)).1
private def s77 : State := .scan 933986781 1829531520 79 3
private def z77 : Certificate := (decode 4096 (inflate 168 0x986640c3c87476710a97a3e3c5e13d05860c987c4c6d59b95d634f000c2675aeb47cab042da1e820c184ae21fe004f18d1f86410c01f774624906bc863290e18af6f8cea7cfa851de907a6cb00c7f806d59ba1bc39755cd060c15e96dab2e8419e9cf17044e1c0cd862a691395cc317cedcc1ed7086e53c198a9a44e5730c5f3a96c3ae420e796834563203b1c740d2582ac1801899c2a0e6f821800113958053d21585b58d4030a7a6d6a066c62b07bf8c503df5831e03206a96f0f04)).1
private def s78 : State := .scan 2201725071 4379351040 397 2
private def z78 : Certificate := (decode 4096 (inflate 113 0xc09045fc90d0c4362200630021d0e9d4fa290b8fc0b5456ebdcb452db9c622f5a91c6737228831e1f89918630712ba21a730b9249217238c861eb2e84162170ea1c6e853ccf41fc74da3c25613c31f2c071b8706181389f37a5505584f0c1714372faf3c8a6b20b93968c2799e0c0de6cab064922e0037c78b060603d65d04)).1
private def s79 : State := .scan 2201725071 4379351040 313 2
private def z79 : Certificate := (decode 4096 (inflate 122 0x2db438dd0a799e83f8c0d2485de4190a8a06273be9341ae7298800e697f18a3e010893a34febb060037d209cd480d10bb4560d06914c2955ea6c3633490c46c0d3e30181860fbe49cb897a0982251ba4f13850ea1c6e853ccf41fc6069242ef20c85450301e90cc96107b9c822fe4868621b1100318010e874ea7d1485c9a22061bc3e64ac181868d04)).1
private def s80 : State := .scan 2201725071 4379351040 271 2
private def z80 : Certificate := (decode 4096 (inflate 123 0x78c0d2485de4190a8a06273be9341ae7298800e697fce4ef72038d81a7260b6b027911a84822e187aed0b243a7d6a4719cdc8a212d0c596ed23300c21cc301c433a068bc2a3bd29980019f786cf0611492520186fbe4224e5841d3c610a984c2950e6341b3dd68ae56e8806045308609eefa59cedccec017391c474718060f619aa93959fb4f034c4fb1e)).1
private def s81 : State := .scan 2558761569 5070827520 163 2
private def z81 : Certificate := (decode 4096 (inflate 110 0x23003bb5fb89c28750e37429e67a0fe303492172918e4264bc27e3d1e1e781e18d0691692675aeb41f2b1b9660f4189563df1e869241af218ca43a25f3d2d364c636aea9ed4f0046be9dcf6c1b7124b6dc51f2e8415dd741a60324906bc863290e894965505586366b26dcfa641e1d62b0600ca5b3e04560180eb908)).1
private def s82 : State := .scan 2558761569 5070827520 127 2
private def z82 : Certificate := (decode 4096 (inflate 115 0x45e84c09300f23eda600389428a00222069c526414da83022118f9800c774404500600b2cb7af1a910327a63d18021cc060534037784fe95c79e89e39ec68854245069d80c071b8706181389f4f35d1301fc58d488d81a9b240670e0b325a0bebbfc9cdce4117f2434310d888018c008743a753e8a42e4d11850f65d272c19fa762)).1
private def s83 : State := .scan 3986907561 7836733440 73 2
private def z83 : Certificate := (decode 4096 (inflate 113 0x7461839db9f3c627dab01c5e1511ca180c29e81e25d03fdb1e3b50ac6ceb393b987c4c12992c8612ab0acfc60c69a44e5730c5d7ad7042fb3fa93e907e6670ac6ce862bd9bc10ae13ac03c075094e67f3108c58b7683ac5938bcfc75918ff5a201e1f0567599c00cb801d7878c04855717a530c7b022b18dbc0f0cbafab04)).1
private def s84 : State := .scan 59506083 115246080 73 3
private def z84 : Certificate := (decode 4096 (inflate 159 0x60628f0f3c2a2780f01d3cf08ccfa45a43d4255a27aeca733f999c2b1ac692caa0aae63e329b07e05780d4b60a3721055907fd078ffce6fe31b3c10e74e6f1e19e01bd9e303561ecb8ac7801e9982ef1ec30c115b42cc3cf597158190b914e6ffc68b4961f6a20d990030de596b23d86411db580780f3bb083b3e0879a7378f0cf00decf1c890aac78014f0f5de552b07967fb580637b49601be3d3d3deb1660089c381830f7958301e81acc1f39a055537d9)).1
private def s85 : State := .scan 59506083 115246080 53 3
private def z85 : Certificate := (decode 4096 (inflate 109 0xf03510790ea1ec38dbd91eba3a0784aad933f305360fc0af01a96c146e420ab20feca1742e0579eb3730436330a6f48646c146baaae0cb1410b1ea1ba3e17852eb1eb03f2b06235f4ee01a621830f060ab86fb7501f6dbe6e571091c96556a6ccff56189e8c3796518d9e08f5a0b0317220358a2218a2c159b46)).1
private def s86 : State := .scan 59506083 115246080 37 3
private def z86 : Certificate := (decode 4096 (inflate 136 0xb82c0f01e6df08609eefa59cedccec017391c474718c2443852c9e5320d8d0047407300301a81aa93a9c7eee91c517f0c822b29ef75e3c01f5c2e97d760c1831837937c19e8319034fa45a499806f16a2ecfc31f4ee7b47b028239a9f3385636759c9d8f605042b9ae8314cdcb6990b874662d306adf10de68d7d3b80607df1014b8ccfa440c31d72088089c3a0fef4033e05085cd603f00)).1
private def s87 : State := .scan 2325911679 4609843200 193 2
private def z87 : Certificate := (decode 4096 (inflate 101 0x1170c48b4933ad75a0f958dcb307120f43f12ffba9e2298be76e7cf189f6ac0717856568f896bdd6b51d9f5e431948744be7a5a6860f5895a37dba8088c2b1b3ace4ee61f1304a64b0f84ab21d8d9d6727730f898dab2eddc920d16f0c91eb0440477a41e952b0600ca5b0f42580603e6f04)).1
private def s88 : State := .scan 2325911679 4609843200 127 2
private def z88 : Certificate := (decode 4096 (inflate 140 0xa5c77a53300033ef0d9e0c22924ffc5e95b7034f8019c91cbd0111a54980063835e58122000031a6001cd061c9184e8f509fd2c52f6671b781f0de143a871ba14f33d07f181a490bbc83215140c4e77d26835ce5310fdc1664b517d76fdc4e143a871ba14f33d07f181a490bbc83215140c4e46019bc41664be67d77ad07cac6e5983895d10d3985c92490b91c660ec69a31b8f272b0a69fad6f03cfb04)).1
private def s89 : State := .scan 2776088133 5474188800 79 2
private def z89 : Certificate := (decode 4096 (inflate 150 0xf063834572b74403022984304f77d2ce76e67600b9c8e23a38c61221c2964f29906c68023a03980180d480647cab04da1bd1f5863a1d079b95c418f2a5b37dba9b6786180f01e582170e8cc5bc32401dd9bd2184b46ea7801f16e0075e3dd02e0b241a47ae633d65d043765a4907bff1b7b68b50c6cc8f3c0f0c756d3305df6f3c740ab0441f16e0075e3dd02e0f4aac0c78b801d78f7401be6e60d80c70c989630e8eab18bbc7b7c)).1
private def s90 : State := .scan 3226264587 6338534400 73 2
private def z90 : Certificate := (decode 4096 (inflate 99 0xf39f14ee7b60db8925b6e2808e861ebaa2b96e8263aa00d81443c3dd0114ee7b60c0cc9421794f965780d4b8ccfa45a499f5610b4a7cb7815e0352e33388fdf0f596183c2235094e67f21e87da8f78c79c76bef03df36c3cf6f1eed1ca37ea4015f781ef9a3ce3a02e592335be8104)).1
private def s91 : State := .scan 75029409 144057600 59 3
private def z91 : Certificate := (decode 4096 (inflate 102 0x2bc0c7c2e511030ded4ebc7a32b3f0b91857b042c17d760089c48011818baa54cc9feae3f1e4db1d0d1bacb003067952e6dc63b0d53908079b563c5ff501b0544a8c08c1428d7b9660030d54b3672b52677116ac79a341838c18d1f8655531f21e0f1efba40301bd5718de160636caf4b787)).1
private def s92 : State := .scan 75029409 144057600 41 3
private def z92 : Certificate := (decode 4096 (inflate 110 0x1e0c31b0cf1464df52fb4dbb5fb89c28750e37429e67a0fe30349217791ec7a4ed23faec18308ef4a710a60d9e085843d607f0075bb98678e7ef647ae8ef4a710afe4e6e6de9b4256e5fd4ec38dbd91eba3a0089e8212daba830c7fdcd79a351567df0e5961e0637b499001a4b2a583000d2555d160ae5c60f0fb00)).1
private def s93 : State := .scan 2967542487 5839134720 103 2
private def z93 : Certificate := (decode 4096 (inflate 110 0x20fdd01d8e3a0692c860abd0fb7532e303af0f180479e07b5b0780f30606307a43055d07f647b60bbfd7ad6f03ea803605123f0cdda0e8330a84a7320c31d72089eb7df78b7003af2fa55dd80ea129cc830dfbbb7df78b7003af1efca0db05dfebd6b7b58ad700dd1fc5a31639a3ca3ac019af561e5cf57031e99f04)).1
private def s94 : State := .scan 2967542487 5839134720 67 2
private def z94 : Certificate := (decode 4096 (inflate 136 0x1e438c1f783dc5071b18534019af0e5220188dc3be1fc98cb27972a5c52480c000624660873025bae0668e250b6f4860bfa55828ffa9d6c1e3bd29c42bf939b9c822fe486860306781e25740faec767d790c652d7045b53d8006a5c667d22d24cff7055e17fd003965780d4b8ccfa440c31b566f043ce5a1d65fb6df372b8837a6d6a58d99c75fb7d81e03c078f6f79b95e9e5d044c3f9db62)).1
private def s95 : State := .scan 3448765593 6761103360 73 2
private def z95 : Certificate := (decode 4096 (inflate 125 0x10aee80ec71d9f4a46f3682ac13edd465918ff5a201d035bb84c316c3f4c15761fdb5befbc5b801d78f740b82a9a6d0c10b40f774a617229cdff8d6c82ab5dfe800446a129ccc95556a0de322e3088788cf055e67cc0c3ceec20ede82add3cf360591bc0f3c3c5ce9ee50632711a83057b2e2ca7866c0b23781e7bd0958300fd330fb2580033caa9ec2a79eb2e)).1
private def s96 : State := .power 80203851 153661440 43 1 2
private def z96 : Certificate := (decode 4096 (inflate 135 0x31d18783787ad8ac2f9d8f1cfdbe6e5710ff00279c987463a137841795fde86e6bcd1afa773477a84b2aea0c914e6ffc6deb00cf21e511f1e83db802235063ca9560cad5e96eaab505f523c31c1a0f9592ca9664f7bcf61d12f9e969b508c4cc0135a4c2a6130a50ceb9272b1c5fced71e603c074f603eb0691692675a904961f095817dbb1cbff1b7b23d74740153843529edf801585ebb)).1
private def s97 : State := .power 80203851 153661440 47 1 2
private def z97 : Certificate := (decode 4096 (inflate 174 0x1982dec8f5d1de94e215fc880cdab1e841695eee6f42e5399fccce150737cde086acb60733fdcd001816b8216dbebb85443c5a8036820abecfc1c61438870d57768f954ac036a96dab2e2b0f20f4c85c3a3316f0c9007768a6b212b62fb7536c741e3ac8c7fad100e81addc002bdbe15c874161cb2fdb5968f619042fb7d763743a7adf7de2dc00ebc7ba05df0c82179bebb030dd3c03afbc0f7cd1e7a5562baeb0f3bb083b7a0ad2b3201873bd88c57b2e5cd601f33001853d0366b9d18f0c295bd2ab)).1
private def s98 : State := .scan 80203851 153661440 59 3
private def z98 : Certificate := (decode 4096 (inflate 116 0xbbc0d33cecac02bd9719a9cf74346eb2c08fc78f94e0346eb2c3d0960cf0f56b8dbddafc0f2e00f971ea9d229450c0c19efaac278c19b1d0e9ea21e03d215f5b819b3add820723898de1eb300186aa59dd15b66bcf20632456304465061c318ebfda3de85063c7a961ed69305dbdcc037959ea563047fca0c79b54cf553033cb787)).1
private def s99 : State := .scan 2486319381 4768306560 43 3
private def z99 : Certificate := (decode 4096 (inflate 103 0x18c3cf031cc317cedcf9e313ed580e2e0618bab12fbba9e233c6dec8f5d1de901a4b0184acd3fb683f7407638ecfa52f597410ed96b0ef693209c0de6cac184c0312580aceb90465bba46c61e0dd1f024c3c062e15e0f6ce595e061ec630f60aa5bf56065c735a3ab6f0c75e99860675e96dab92)).1
private def s100 : State := .power 95727177 182472960 43 1 2
private def z100 : Certificate := (decode 4096 (inflate 129 0x1971b1d781861e77610767c10b45f5ddbf451a9471cae27774600dfb55e058e8383c77a538857f273739045fc947c4b3eeb6188d42539985c7e01043bd38797003af0f180479e07b5b07db20af67eb6ead443c03f4cc177fadeb0442d06f31aa4b00df2e3b5398d428d64e22187acdcbc9f5d8c0ce8f078f6b6f00f7ee47138903e3c98941851b776600cf4b31ebaa54ab)).1
private def s101 : State := .power 2587221 4801920 37 1 3
private def z101 : Certificate := (decode 4096 (inflate 108 0x18b818e8cd3b9682c6ba554b89f5d8f6045601cb23e5653bbabd25dfcbd013ad02c18c1eb42b0c0f5dd158cebec118e77ffe84b8ae1777335c78e1e581e6c03cf7d636e0dc62670de3ac6b07819b1d0e9ea25acb11bd02b18f2158b8dbc0cbec9554acbed1d6e8fc0b3faa615e47cb2bca3e3836d637ebfdcab)).1
private def s102 : State := .power 2587221 4801920 43 1 3
private def z102 : Certificate := (decode 4096 (inflate 87 0x62e454558301bcab0f5acad1bd3d4ed260d847caa860f2b2d6661e035d7a0587378b428d6fd656e7819d79f8607b9578167d1586dbec961e0636781a671f861588eee66b8f30f367c00b06fe81553156557c967d92b69982bdaaaf0f2eb3d2ae8aab)).1
private def s103 : State := .scan 2587221 4801920 29 4
private def z103 : Certificate := (decode 4096 (inflate 172 0x3af032e141ca0c3ba2b91fbc0c3c1bc3d071831836de953b5ef11854362631b39793ebb924ce8eab09bdcc29e80ac1810e898de1eab3d2b0f6d58f158de3c023fe00b5e9b8d867a5588f183748bf95643aebfcaa5bab1ee2939b9c822fe40c187210557acecce361d78c286ccfe6670ac6ce8628f976ec2741604b2fdb596d32c5045053e577441c1b111f8f1821ac146ddd593eb42c19f7c3f561ef40478f0628feabefa8627f2b9be763e3f83ec74bddd560f679f062e36f3d6aa58b8154ad46)).1
private def s104 : State := .scan 2587221 4801920 19 4
private def z104 : Certificate := (decode 4096 (inflate 153 0xff598d86783dc1a0ede0c51d8c19763d65c5fec1e39fe300af06e8170060de0c0dc8e29826f00c00615e0c6ef0955926cce39318d8e8683300de0d701e00d766f55de9d1c6c824b015784e7f0687063283030baa54ab587440726dc8606f3655f2fa40692ca96018a4d15861e9542556219f8fe1eab73b757a7e5976cdef75df6b163747c1a2c0d70a05d52a560c1e1a26f0607b374068986d71bf7a04614f4a95ebd6caf07e566f3b0fa55)).1
private def s105 : State := .scan 8307566631 16237836800 73 3
private def z105 : Certificate := (decode 4096 (inflate 112 0xdb0c037b0c0f0c7569b2cb3e063c30cf0601e6b40e8c0c3c19e55821fa9c30999e0c03cd81e5d505580c0c2bc18714f6189c6bd5cc77be79bcab0f3d65c588c000de69cb00e4abf0fb75006061d155e477be79828f2a95866d58f218012c60a3e04814031a8058603d86f0f580300da06301d6f01560301f532b0cdab04)).1
private def s106 : State := .scan 10056528027 19485404160 67 3
private def z106 : Certificate := (decode 4096 (inflate 140 0x3787a0e3085ca7330b3d415b17518452a129cc830c6d58215deeee9acb2fdb5bd415779f006c20f148fcdcc1e233c86332492aa96031752afabbb9362ae9905719def9598cb2fdb563c060aaf37b75197386dca22061bda9d75da4c8270336acdcb000de6fd592cb42b030de82ac20e309e8c378c31ecb8ba5f5ddda1b7230af65c60a4c800c3d9ba020cc780ac23e6f9b95a0e308881eae7a55c59adc7)).1
private def s107 : State := .scan 10056528027 19485404160 47 3
private def z107 : Certificate := (decode 4096 (inflate 129 0x7430618678300f256015e60a2819bbc155acff6079e18e8750e338a00e18ae53a0b022f078a498c28d754a95a877bc464d06303051bc1585b58d462b00c7a560ce420ab0b70cd8782fe644076c558667ec3a4ed580f59bae29f07e05783d365a87dba80965fb6ade82ae03edd405cb80c38fc1106189f181828de0ab20c6060a3782b0060ceb880679550c3dbe1fba746)).1
private def s108 : State := .scan 12679970121 24356755200 59 3
private def z108 : Certificate := (decode 4096 (inflate 106 0xe8cbfc1fba03b1b1ac5042ba0e8331965fb111f2aeec6eee618328710f11be085c2faec0113894c6151f9b958ceee8c4ccf6d58f15a51ff03065d536754fcc0c39dec462bd972e682189dcf460c15ecdcd54e87181867a561be3c580646eb2c00c19e54b9b7492670de3a1a8f93d17b958f52b03cb787)).1
private def s109 : State := .scan 12679970121 24356755200 43 3
private def z109 : Certificate := (decode 4096 (inflate 117 0xf75e1e0df3489cac02bd8f1f17ebb835424539bff183192823029f3d61cb2fdb56051a08575bbb9800cd841e292630a36f16a4dd74072c8a0338e80b91853d035580e2f07f72ac31a74f7bb94df3b1ed8ebca642c67d9372fd760c85fdb6e1892aaa0adabad2acbf6dbc7e19046453e1d138703360181bcdb2618d7ab5d56a4bfb03f00)).1
private def s110 : State := .scan 13554450819 25980538880 47 3
private def z110 : Certificate := (decode 4096 (inflate 113 0x3e6d2e3206cbab4aef737c92db9af346a2bbf82ab48ef730a1831e2d462ae9c182adf3e0698cb2fd88a0410aed777462711200462c4638300e8ec03d2acf505e6862679d958057b2e6cd063133ce8cdab1e2b09ddd239acec7b1e435b18d30834ecdf1e40a1a3712b12025f6730a7a02b0b6987745892de9803755e151f02)).1
private def s111 : State := .scan 13554450819 25980538880 37 3
private def z111 : Certificate := (decode 4096 (inflate 163 0xf8ac743002272b07c08d4bf5dc9333f9999ea0ad2ba8c18707e05780d48a0410b88f773024539bff1a8b0556a1eba03965fb6ac0d05aa2f4ab2d670bbba6c1f80c38fcbb3d7e18e1902830651900614f2a958063d2b067a1ddbbd763dbd9e0614c858cf425c57bba791a96d3217af82b9aeb8bfb6dc3125555a9933fa5597edb78fc32085f07bbb2711a84a7320c31d7208575bbb98179f85c8c29ee54440111a831e54ab004363b1f81182494043ab6f1ca2f9d8fa55)).1
private def s112 : State := .scan 16177892913 30851889920 43 3
private def z112 : Certificate := (decode 4096 (inflate 130 0x6c33e30e7fb341d425399fc87a1f0557bbdba8c066c20fdd07c32087ba7532632c8a4966cad17b75031c8d52641fb559cf992499e7466d58f1584eeec9c4c63672c061ecf59721ac2c3ceec20ecf82168bebb0c30e77ffd3c11f3418dd67e0de952b89edd8e41c60c68fc310d97561e21511941870c5703bba41d02a960c61ea31803129a0158191f2c33e00803796dabba)).1
private def s113 : State := .scan 437240349 811891840 29 4
private def z113 : Certificate := (decode 4096 (inflate 143 0x3cf1c578a0dbd61d43d608cda098c3d0719c6a2d25552ccbedd4018031ef6953eb59a00301eb374a53e0db5600de54e2baff734006f4a956b19fb021d65ac8f65c5883f741f2e2c4e6fe3147cdd0114931851b908c030cf2a82bc2ccf7bc30d863d4f500ac1f55818f6eaafacf9b39a96fd656e83e8b7ebcb700e0f2fdd1583018a9960f76c5587a6218a0158067a5baa9607b3d2b5d557b080cf4ad75d156787)).1
private def s114 : State := .power 15309 26240 13 2 4
private def z114 : Certificate := (decode 4096 (inflate 174 0x32ef2b19d787a7ce3d1e1e783795827e61e39a0ca31cb2c03af8c0f1cd0671cb2df5d80c02e141c98c756952acd6f739bea1ee9c7a3ede3c7818c0ebcc131e6cb1cf87eb8f75d8beb8663de3b66e7460c0de0396b783037404500c3170af2d9055817f6400d9a0e141b619e03d4878305793e18a3e4b3682acc3fb2d26cd070a0db0cf01ea40f5a87f5dc18c61e55b43a324cc9e958375ec20b01ef1805783740b821ac6c2aa0febb83182743147c30d01f7748e281892b3e5d042c1fa1f055a5b8deab)).1
private def s115 : State := .scan 2437789851 4833408000 199 2
private def z115 : Certificate := (decode 4096 (inflate 89 0x3d24ceb5d683e56372cc1c4ae886880cdab7c841f03eee604faf218ca43a25f3d2d36a118998f619aa6f53e93f4ee7b60db8925b6e2808ed1713189862f9db9f3c627dab1ec0a10608746659948744a4aaab572fa5388537ad534184f280560c3d65d04)).1
private def s116 : State := .scan 2437789851 4833408000 127 2
private def z116 : Certificate := (decode 4096 (inflate 117 0x195005965bd78d488193d31e8c010e603029bd233cc97e23e89e39ede0648a0d3b0180e370e0c302713e9e6ba2603f8b1a911b03536480ca15c50c0091862414584cc9d4bfdb06389c28750e37429e67a0fe30349217790642a28189cefa4d06e1c1664e05fea74cc171f864803bb5fb89c28750e37429e18c06d59bea8ba87ac37cab04)).1
private def s117 : State := .scan 2605913289 5155635200 173 2
private def z117 : Certificate := (decode 4096 (inflate 113 0x1b6d0bddcc6780f36f9b95c43fc009e46b87095705eba6392add3fe818af4bacfef553cd1afa773da0c8fc0210dca781a893489cae618be752d86d584231ee80306f647ae8e80226336acba0867400c2990b874662d341bc86d400dbe6e571063aaad4008942e1d190c1be5c58d44fa45ac55c6e711f801600d45580628d04)).1
private def s118 : State := .scan 2605913289 5155635200 131 2
private def z118 : Certificate := (decode 4096 (inflate 127 0xd870d836e2496db8a02e5a296dce3117ad48e321892c0664b947f318dbeca43a25f3d2d36a118998026b49030c5d52ac4af41ef737c43fc009e7261d188854245069d80c071b1819e55897c0fdba808ecfaf218ca43a25f3d2d364c636aea9ecfe76b8e34c385636759c9dcc3e260c18c06f3684ab5af5d96c6be9dcf6c1b7124060c0df37841c97ebb0f330fb1e)).1
private def s119 : State := .scan 2605913289 5155635200 103 2
private def z119 : Certificate := (decode 4096 (inflate 118 0x793bdc80e36069c982dac09e446a1208b862c7fcd1c2e858d304363218a680030c38550e16c0004fbaffe8dc880120dc0019f0c846d0f8afac31a1cc68367bad15cadd100c08a610c13ddf4b39db99d802e72388e8e31848870a593ca641bc7d9da15890ff5d8f00e8601ddafdc4e143a871ba14f33d07f181a490bbcc96073256a4ecd6b)).1
private def s120 : State := .power 84061719 161113600 31 2 2
private def z120 : Certificate := (decode 4096 (inflate 113 0x75ebb45edd5e0dd0c0361cb18018ca43a25f3f94860adc1fb75028c8b7864803bb450191f9bc10ba07a0c524db7cdcae21fe004f3923787c256a5fd901a97199f48b4933ad480191f80420b62f77302c71d9f5e431948744a81082c4e4c730c5f3b739782ac27860d7474011319d720860874640daf618f57b3784168bebb)).1
private def s121 : State := .scan 3614653917 7088998400 79 2
private def z121 : Certificate := (decode 4096 (inflate 108 0x307b5b5fb7d81e03c078f6f61892c860ad8ba9e29320fee68078782179bebb1867761078a47e085d2faec36cf00decf181ab0f60895a0c4a632c8a031eb2e2ba5fa818c9c46a1297acb8ad5100decf181ab1ea0b2998cb229fb558c53c03afbc2a31e2b0006119030de42ccad5e966c75ede186d61e96dab37)).1
private def s122 : State := .power 84061719 161113600 43 1 2
private def z122 : Certificate := (decode 4096 (inflate 192 0x63af0306f0f5b1727d6db1d183087462215018d56085c33f4dce8cc54d2272b9862f9db9a3c25ad75060c3815e0352e33388fdf1314f78180c31cf85c8c29e9b2ac56f788802235094bd65c86004ac3d01bd41573e071b1a7dab01c5e1511ca182e286e5f5e79aef1ce38d12834b59f04939a53eee6f4e215fc880de0ab827d768738857f273739045fc90d0c4362200630021c30a9c9da87f5d8783018af01a97199f48b493300de212af33e31e283c880ec71d9f5e430033d4255ca7e607adf60780f01e3dbd9e20d2b8848deb082d13ddcc7c39585ebb)).1
private def s123 : State := .power 84061719 161113600 47 1 2
private def z123 : Certificate := (decode 4096 (inflate 161 0x3f59823b3ebc863290e897cf4a061ecde105e37bbb1cf78e062fdb596d32c5045053c3110f16a3154682336833c318327a308ce9e6f11ce8c3245830300306787ac182eab507a990b874662de19200eed14b6425fb7537d44f01e03a7b00bc9f48b4933ad30f0f082db3ddcc74378b518a9a50cdf7c7053dbd80faeb6bf6fb03c07b7782b7a7e3740603ebadaff2155057d599c159f85c8df0430d398779f86fd58c6a8806f70233a31e01ea3ac03caa66baa6cab)).1
private def s124 : State := .scan 84061719 161113600 59 3
private def z124 : Certificate := (decode 4096 (inflate 149 0xf3c64e235094c1af505754fe891bacb003067952e6dd2499c378e860607b7eabaa0f00e9eb7df78af582397a6e1434cf3a3037cdcb49f5d8c57878aa72100f36ac78c54e0cb8d86cfaa0f03d2159b022d25abf0f1cf14346eb2c08fc78f94e0346e25c3618f6188f85cd67748fdb12cc83034ce1b2590afadc3363a1d3d443c07a42ad47edac354e440d66c08f9677458785b4c3ba2c496f4cc019e96eaaf91e958f7552b0f787)).1
private def s125 : State := .scan 84061719 161113600 29 3
private def z125 : Certificate := (decode 4096 (inflate 156 0xb801d19828a1e07ae15e001817a5c33ebb2401c377ed11fec819308b8c0df1e2b1c69e30dcf9d87fb55b23a3d29c429bd365a23eba308b786481ee510e7f0be76e60f40821903eee8ccb3283037cb8ac0cf68f66e803053006d58f180613819b54b0336a985d63d97420e196009fcaa586faed3f561faa9776e1e3ede2f818b8c3120fee6bcd1a18af6f8e0a7d9030c3ceec20ede82ae33f1bacfc23be9664fcc0c0acb0f0f118f9857aea952b18fd9)).1
private def s126 : State := .scan 49512352491 98214850560 193 2
private def z126 : Certificate := (decode 4096 (inflate 104 0x987c4c183fbc832f6a62744313d8744be7a5a6c98df2e821ec3eee6000fa538857f27373601be105670d3e5106bc863290e897cf4a06a3420b007a0ff317cedcf9e313ed58f619082d3bddd238a5406133ad75a0e6fbe21bc32401dd98f0f82ac031499200e1ade90aac1800df5a160038f956cf08)).1
private def s127 : State := .scan 1597172661 3069214080 43 3
private def z127 : Certificate := (decode 4096 (inflate 143 0x18cf0f3636e7cf189f6ac0717854472860b8a1b97d760af65daa3c87ddd1995cc317cedcf9e313ed580c02bd97420ae1bac31d0e9e18a329565fb6de3f02821781eeeb2c8a737fe35b20abfcf86293201ec33766f5dc5c306f0f41c60dee39595ebb18b85c0c33c06dbe9f5df54ac63e2b3ec80cfff420885a0986b71298c2a3f372b19ddd5f0f0606eabd631d0eb07b3d4ac6303609e71af72ac79403033cb7a1)).1
private def s128 : State := .scan 30346280559 58323123200 43 3
private def z128 : Certificate := (decode 4096 (inflate 144 0xf73c1ae38c00253402f23ddcc306428c78732658192b00a36eec0baf5e3206a31601863ae2051e555ede394df3b1e182bc0c1be50f52c13ddd189cc4311622b35ddd1898c2a3f022c1824940aac10e541304880c19bbb92ea0ca9526400692ca958af6ea06391aa4c83f6af67eca372b067550c7bfdcd419438870bd2b8cfcc677b11bcd958cfd972e77d52b06063e50db7a5529984a0c28de0ac19e552b03cb7a1)).1
private def s129 : State := .scan 3154526613 6186762240 71 2
private def z129 : Certificate := (decode 4096 (inflate 119 0x46e2603b1c767d790c65061ef841ef2c3747879e1513c0780e9ec07d60d22d21ea12bc4fed81e7878dec3cf0a89e03c074f60179a7be1b32c03a84a733f999e5e0ad0ba98019b083f741f0c821ee9cc36046a93209c0cdab2e2f17d76314f3cd81646f03cf0f173a7a0ab3631e01fa660bbc3c3d754a961b118e18ac60065c28ab07aa6dab2e)).1
private def s130 : State := .scan 3765080151 7346780160 43 2
private def z130 : Certificate := (decode 4096 (inflate 105 0xf141c425a18b2dda4660184398603886740d1785477a53300033ef0d9e0c22924ffc5e95b7034f801156f4abf4bd23d99c714a84a733f9e84320870cb0dd075f781ef9b61e7b78f6c3c3c10d74e3c186391aa4c83f6ab39e31e0630f76bf03c78baa54c49fc6eb2c08fc793128a1dacb28747999eb2e)).1
private def s131 : State := .scan 101758923 193336320 43 3
private def z131 : Certificate := (decode 4096 (inflate 90 0x21ccf3030c067a560f70c5943062fdb596d321633d0eec47580f42e27120046062ea952f6dc6f0c3c2895100dee6e5613bb98e86d9a0e5061c3165796461b3cf7d93033c7a561ea6f425831b0dd94ec73c51e3d752ac0cf6b5958c719aa07a8cbd333cdad46)).1
private def s132 : State := .scan 101758923 193336320 29 3
private def z132 : Certificate := (decode 4096 (inflate 128 0x3af2c939b9c822fe48686030679b415ae3fdb41e3bd29c42bf939b9c822fe48686031efd5159834fd9b850d06d462a691395cc34f7c2b28e82c0914e6ffc6deb0f43042b90e82c0c5c8a737f18a3cabbb0c672534796de960f6b1410babe7637a16c3c1694f60d77cb957d478180c6d52b0969ede1e9fa02b1edbdd0c0c0dde461af5edb833905589fd0cf6f761ef5c)).1
private def s133 : State := .scan 2340455229 4454791040 37 3
private def z133 : Certificate := (decode 4096 (inflate 105 0x18047c1f815e0352e33388fdf0f5960f1eeac3c063c638c1bbab2560ceaa18f7e955a9f523363a057a95ac0619f54067ff4f047cf4dc06f2ffa8629ec1510f0c303c8556a3e633c7b1e304ae21e40c648b033ec958c1169c8c3dcab21d7586033d2b6eecca5986ce56060cdb75c330c5c0de599eeb9ba)).1
private def s134 : State := .power 4424301 8055680 23 2 3
private def z134 : Certificate := (decode 4096 (inflate 173 0x1c8552b0f0c383e3a1d118331e02ae77ec80118a31ce9c3000a79567a82abcbe76063c0c11492aa99975066d727110c49642ab05bde23496183e00614f37a0ae9c7a31e1a8894c658de952b05fb6060c3451a1ec78d94e0346e25c3618f63d1103018377a56e4160615e43586c33c1bc181e952b81edd4de61e6c618636759c9dcc3e260c1fde401ec4abd6fccafe2e4539bff1a2d2581c15c1753c4a617229cdfe2bef8219e9c308878b518aa34119b416062e45d081160c0c018d54b147b535fd957)).1
private def s135 : State := .scan 3977446599 7733452800 37 2
private def z135 : Certificate := (decode 4096 (inflate 108 0x3a32230ab6983ef07b8a0e3630a680335e1ca440311b877c3f931964f2e54b8a49018000c48cc10e604b75c3d8641368577c3fd7781aa00d81443c73f9a1e7844fdb060664a10bca78c51907ee80ec71d1edf1914f63a0e514388455bd3659db8de1e0db1d0d1b89588ccf1bd83c7aef8120c78f52c3d8df37)).1
private def s136 : State := .scan 128304729 241670400 31 3
private def z136 : Certificate := (decode 4096 (inflate 101 0xf0cbbe0d228dc3a2631c31620c18f7a7a42ae0f9d8ced8ec1e0c11aa2abc5fb28345ba1003033e04663db1aa3f81e5c00ebc3c3de0aaf67ea47818a20f1ef01559ddba9b665503d4758b857aebe1ab1e06097f968c9833a79e37b01db156f7f43c0de1e7a958de7ba3b0c3c1e66de19946)).1
private def s137 : State := .scan 3720837141 7016497280 37 3
private def z137 : Certificate := (decode 4096 (inflate 118 0x38a3d2e37d779dd841e291f82174bebb060f2c0f0f8477d2cc9fdb4c3ba68d60070b61d155603c7a79e37b07db156f7db42d87477ef33314480aac3c0c8f9650eabe1aac798d30a36f1685818e72306347e04a1ac63b66e7c3306823089c7caa5737aee846146de16e8f1ebbe0081435011e3d752afaa58060f6aa58783d8c67ba2ab0f367)).1
private def s138 : State := .power 4424301 8055680 29 2 3
private def z138 : Certificate := (decode 4096 (inflate 137 0xf0de63510d88ca0c28dc848e6a18f795b58b8ed8cd8d7386b187b023ad3a1d3583da15710dfab21da5a059ed2bc7ba1a0d29834ee23a12ffaa612830a3782b067cdd46ee6f1ed8114ee7b60db8925b6e280b94becfaa2e3bfbd07bff1b7b23d73187b2e822929e780db70bebb0cbbc793d186f1bd055fdb81aeb39e30781b6dfa861afab0f078f14370d5606c13cd8d1f8627a42ae0f9d87cab)).1
private def s139 : State := .scan 137153331 257781760 37 3
private def z139 : Certificate := (decode 4096 (inflate 121 0x17440c718d462b89ddd7e8b4961eab61d758179b495a8c594f0c5c2e14644a623d9bb26b0c743a7a8878078f66ef1ac66300874f512c45703bba33540f1ef0e76ac03cde1e3db1e02ad71b3cf3785618d9e7bae266eeab1e7723f003d504cf57ee47e009bea1e0f7a058662883dbbaf7b77dc0b3e185a5f3b0317da2ab18f6743007cb5347e151f00)).1
private def s140 : State := .scan 4424301 8055680 19 4
private def z140 : Certificate := (decode 4096 (inflate 116 0x35bd874555b3cedc84f0f5c377774fde6e37ec01cebb0f3c2232631b1d0d0660185fdca77fb07e7f801e5dcde17ba9a6dd53bc0fe562fa7d6e8f0642ebda0558df6c0fb4d4cac3c78a7bb59d181be6e5a4faeec3076349602cd71b3f2ecf83c4c31ef6df50f07bd02ceb8637548e3e6f2b3d4b29e19b58f0f36a965d4b36a965df0c)).1
private def s141 : State := .scan 24293836791 46571276800 43 3
private def z141 : Certificate := (decode 4096 (inflate 138 0xebc3dca431b5f72e93edd4031a0da88537a54b10fec81910a4c8270336acb9ab418c8c221e233f2a1c0cd80606f36c98635eacd39628d0465bbabe0c18a06f0e1badb6e5c0619ea0abfcf8021b72888186fca37eca372b065224b0f55c18074767c10c120067fc0c19754d9659f060c2851ac99853d2a724fe0d3b88e84ac19bbaae93428d64cdf3778d060f52f72ac19462b03061256f2ac7b02)).1
private def s142 : State := .power 1278622989 2328563840 23 1 3
private def z142 : Certificate := (decode 4096 (inflate 109 0x1703783ea7d93de02ab0f0dd1f0761cb2bc1e81ab94f5d914e6fe3140baa6cb10feca372b067fc0c19754d95706a4c800d25952c1800692aae8b0572d758d8041d2641fdcd00f0f0433d3a2c009acee91ac55a4def9506bbe08e3ef065c72f40c723528e395c4eee94ce460c68fc30ad240351b0c59707cb7eab)).1
private def s143 : State := .scan 1278622989 2328563840 29 4
private def z143 : Certificate := (decode 4096 (inflate 105 0x1e7b83d76015eba9617a561bc799e96c686f215a17f523c0c4a672306347e18569201a8cbd8f1c2826746567e17230af608582faeec34263496af47558f0ce8f033de02adbc2c5d6063dc62670d92c857d6e0c4ea1d13e1aac87cc604a462eaabd1d59600c5e7deeb777c954adbc7c9e0c7f2bd6a755)).1
private def s144 : State := .scan 194010957 377856000 47 2
private def z144 : Certificate := (decode 4096 (inflate 108 0x3db01e14c85c3a3316f0c90070ddfc25a37531b1d7ae740603ebad678f65c562bbb99ae39dfffa12e2b85fa8675e580075f781ef9a7a82bf27f1bacfc1bd2a5adb8c6c367d5078074f0f5df2e64d06bfdafc0f38e5763f5061a28d0f63c6ca733ec354e4207bebab7492671f8619b0544a8c08ce8307e14cdc7)).1
private def s145 : State := .scan 5626317753 10970419200 47 2
private def z145 : Certificate := (decode 4096 (inflate 125 0x36341af218ca43a25f3f942556fdb338dbd24835e431948744be7a5a6860f5895a37fd81e8878b518a03c3e0abdcf81d3d6fbef16e0075e5820305571bdbabc3003361078a49ad3043ed38ce80c07d75b5fe42aa0aae57fb21713890023031754a97b6ed5cee912590aaca7cc61b3ea83c03a787aef9732682674783c7b5b780f63c59705328c981ea65df2e)).1
private def s146 : State := .power 6690033 12595200 29 2 2
private def z146 : Certificate := (decode 4096 (inflate 124 0x6580180f2e37d76060f2a9b53fa6681b93f30182263787b927f068b4961ec31ec78ac8f5d8f0c122834ec060392c15a4bfd4d872711a84a60cdeb51aebac30650e21887acdcace7ef061e152c9c47f6b9b7031e2e089c481f1e2cb9e54d1c7af031209cd480d10bb4560d06914c2955ea6c3633490c46c0d3e3018187289a37a6d05992ace5d13e9591ebb)).1
private def s147 : State := .scan 207391023 403046400 47 2
private def z147 : Certificate := (decode 4096 (inflate 124 0x85c8a737fe36f77f6a10cfd82eff5eb5bc0faa79a3431c36ec87d3479e30356d3305df6f3c078f7bf82ac03fec0f062773d183057b3735539e144a8806f67b6acdd53d370d6ec003afca9736ebe83c7b5b7807b58ac27fa20fa263588f14ec76ceb760b115d0eee619e300874f512c45940a1a363787aac3d82a25acb18043a7ad6601baac66c7552cd9f1e)).1
private def s148 : State := .power 6690033 12595200 31 2 2
private def z148 : Certificate := (decode 4096 (inflate 169 0x3aa0f03133a2ab99edd465b6d25bf546e1def300dd563d8f1707cedadcce158d9d6727730f8982520ce3c20acabac31a0da8c54d2272b9869ef85651f4dc7798d525806f971d8fced7037b05526181e42ad47ea5e2e741ca0c3863033c0c06a327a42ae0f9da88074f601193e91692675aeb41e23ac84aad2b3f30a1b33f999c2b1b3a18af65d043f65862e0618328710c43d66e5673bb99ae36f60a895101b563cb1a0f922d9764599196461b3ea9975819d1e0fea965c6d58f15c1ebb)).1
private def s149 : State := .power 6690033 12595200 43 1 2
private def z149 : Certificate := (decode 4096 (inflate 63 0xf507852cb8f3030b42b5be76d331eaabd7555c1944b6e48fd580f035c77a66bbed25971e60616856b7cec3cbe8f28c5b5f3b0c798c043d5cdf3b699b6de5ba795aef33ab5d557)).1
private def s150 : State := .scan 6690033 12595200 31 3
private def z150 : Certificate := (decode 4096 (inflate 92 0x2be6b71301d8e3b3ebc863290e895ae105779f4d3cf01e03f719b95c43fc009e31a3f0c8417d9eee63fd6880740d6ee0074787b03981e01d3cf367c02106dcb07d54ac0f9d806787b0325063ae1ba82306375500c67a96fb266331eef7854787954b171de95946)).1
private def s151 : State := .power 153870759 290214400 31 1 2
private def z151 : Certificate := (decode 4096 (inflate 112 0xf1eecb4cd02b19fb2838c18d1f801613ebb03067beb4f0231eebc0c48b4933ad75a0f958dcb307120f43f12ffba860315e0352e333e91692675af7425ed753046bc5a8c55d383055be7cc11ac9c46a1297acb8ac9777335c6c61e0f2c0f360591ab3744d0793526181e42ad47fa2ac3c1e581e6c1efab2c8d58f15c1ebb)).1
private def s152 : State := .scan 153870759 290214400 29 3
private def z152 : Certificate := (decode 4096 (inflate 87 0x582c2c6df5fb6b2da649607055e07fd83c31cefffd09715c2eeeab72e77d52b06063e50db7a0ab2f02f878f0306946f5707fbccc18c73c0c113e1aac878c06b8d9f82b42ad6fe81ba3f035c2b1bc3c7bbd2b28d3d3181a805943ace8ab3030f4b3ba)).1
private def s153 : State := .power 3539027457 6675456000 31 1 2
private def z153 : Certificate := (decode 4096 (inflate 111 0x5520d15a964f245633bb987069dc474262a701a375961e84b067953479981ee7b60db8925b6e280b968a5a30dfe255a03b338335e68d7d3b9a36f4255aa7e630dd27e76bbc7ae1400c378c33d415c53f379fa9d193c550793d1833e6e584faec0cf663f5036d723f7ac354061850f215723f6d61b24961ecf8f15c1ebb)).1
private def s154 : State := .scan 3539027457 6675456000 29 3
private def z154 : Certificate := (decode 4096 (inflate 142 0x3cf360a3c7c43a0986391a945acae1777302773de1aac66f7cac42f4c146ba960de7ac1126ee636011f26d841fbb4782ad73e0d73a306110f11be0869a73c50e9e7846a92c037cb8b29f5d81862e1adc4a623d9b98a9cf17019e6caf0f9d9f0f38a01a217a560f7748383e8b7ead07ea5e37b07f230c5703bb98e8141830c75c2b3c5cebdbc2c060c6a018d9f4567c00ac03923d4ad4031b0db28d76de16787)).1
private def s155 : State := .scan 81397631511 153536012800 29 3
private def z155 : Certificate := (decode 4096 (inflate 121 0xf0db3c0d10e165dbd3f88622d6565bbba6b9d958057b1e2b25ddcc3a5c6a92c7952ac675dd5cee91fb624fcc0c063ade6cab63b7578675e3c0c063064f46119030de54ae17b7519069dcf460cf9b9613ebb9cd49860790ab51fb6834ecc28790ab91edd4068bdcac19b563c5cec7e245068b49606b8b7610c745560335ead7555c02875bd54ad46)).1
private def s156 : State := .power 8435259 15744000 31 1 2
private def z156 : Certificate := (decode 4096 (inflate 156 0x31b0e931692c3d588fdb42e3006b5963d4069c0deaf1f8618d9e0c1baacc7ccafccc3061efb227e306349554c07eb6f318040ee8ac077731d028392aab1cf7ab80cf4acf72af8a6f3653aac3c1e581e6c1efacadc18cc3cf4b6240d603c0d71b3e8ab33cf05587973bc1fadb63a1a3712e1aad86f73787b0544a8c79c2fb5baf2c8c367d507b1e50d06acf030d9cb6be765503c79bbadfb75678dee185d5f3b0f1cf3d2acf0f36a959e6d546bb3dcab)).1
private def s157 : State := .power 244622511 457100800 31 1 2
private def z157 : Certificate := (decode 4096 (inflate 132 0xc1462671f801584eee8cf9031922b21dddfc0618eb856e1d5819255594dee6f0f07830c386c9642c49f8c0c3553c538de1ec10c18d1f81287a6e03030e3e5537878f6c780ab019af5633e046367835da8f6ea31e06089c481f1e2dfa879b3add801f1e2b91ddcc0633d4e14ebe8f03018c91c0fcedadd9186cf811829c1bc75f68eb3f023cf144a016eacf780b1878f7552b3dcab)).1
private def s158 : State := .power 290871 524800 29 3 3
private def z158 : Certificate := (decode 4096 (inflate 94 0x3db341c1a766143c855c8fdb42e3006b5963d4069c0deaf1f86181860756ba9bd57c1462661830e41893f303051bc158b9d0d07185a15663c7a78783cacb0f425723bb9813ad0381fadbcc6010fba2b01ddcc740a0c19695e550aa56e815b248f1eb85d61e56ba9bd57)).1
private def s159 : State := .power 290871 524800 29 1 3
private def z159 : Certificate := (decode 4096 (inflate 60 0x5bcde2e74054d7a5892ac5de555e960f4c75587958f52cbbccb005f52653a055a5dba8060d54b6d52b198ce836b3d4c2eb1e9bcac19758dd560f2cbac3cad76ba9bd57)).1
private def s160 : State := .scan 290871 524800 23 4
private def z160 : Certificate := (decode 4096 (inflate 104 0x333f9585f6aa4df4b03fe069b76dfab1276646b81e1da00b8d82efb09e1e37b078f0781e781eeac3c1e5800e874f07b043d70baa55895790dfada7e9591ebb1f9551e81430f6a6561e3c5d63d755e959646b1edaa9e7b3d6a65601c9280f377302a75533198f2ec7baac7aed7533cf4b7ab879ed69)).1
private def s161 : State := .power 127110627 239938560 31 1 2
private def z161 : Certificate := (decode 4096 (inflate 124 0x1ebbe0db56181e1ec29fdc6391ab62bc9edd406898d6b2c18180cf9717bb198f3c627dab01c5e1511ca182e286e5f5e79aef181a4b0f992b8273f3030e1b1d9f5e431948744be7a5fdc255635b323e2149907f58cf58216cbebb1ba3c3154e420300bc1ecb9d341d146a51c72b89ddccdbd83c7b5b7807b58ab71d76bfda3cf0558f0e815536d58f1591ebb)).1
private def s162 : State := .scan 127110627 239938560 29 3
private def z162 : Certificate := (decode 4096 (inflate 90 0x37b0f0c25399fccce150737df0ac63e9b9d193d186f2300ca9c10eb4e0cb8c193d186f1bd0561599c7358530eb85833ade0abaf02f878f03068ad25892fb99831bdca287c7325398e833c5107b7766b8f30f780ab0f2eba3aac18780c6bd667bae198796b)).1
private def s163 : State := .power 5526549 9997440 29 2 3
private def z163 : Certificate := (decode 4096 (inflate 100 0x7861e7798d5258f2a5bdbbc60146ba967a131b0c3cb780e39e063065224b0f578bf6506949ef59560650e8eac17ea6a27830032560146baa54ad67ed80d338fc00ac277757fb50d92c857d6e1e418c7d08016eacf173ee9031cb49651e1e66e4159646b492806363af6f0b7558f5d557)).1
private def s164 : State := .scan 5526549 9997440 29 4
private def z164 : Certificate := (decode 4096 (inflate 96 0x3eb8d9f28a181833905733f65993d2b2c459478f2857a5793fd0f0a2544037b3db566e72a70cebf330c18720ab51e30781bab5c2005637878f5bf561e5ceb3061e5d4ac679553d692db1d0c0f2db56aa5879c74f4ac6f2b6f1560796daa8756379583d31b551e567ad4cacf5)).1
private def s165 : State := .power 2415101913 4559462400 31 1 2
private def z165 : Certificate := (decode 4096 (inflate 141 0x36f3ce2926a1c422ade952c33f0d89c48011818baa54bdb7492670d92c85590e33cd95e1f3b1efad07cac6e5983895d10d3985c92490b91c660ec69a31b8f272b0a69ef018532170e8cc5bc32401dd98f2184ba6ea3c0607954fab338019b083c523f0436d3a241e552b15fe818510f793888624b2a558cebb426347e0072a7463a0552b09ddd5fed1e0c12590afadc0cd9d6dee860f4859e3d8f1591ebb)).1
private def s166 : State := .scan 2415101913 4559462400 29 3
private def z166 : Certificate := (decode 4096 (inflate 167 0x1d3c0c3c1818745765d6da0c958051b9056abdba808d64e221892c85560b7be56660780aae14c17555c18f67acb8ae4f5dd918e8c0c483fb9af331a3f02823029e1bf85ca22061bda9d75d37978bebb18a7a8818a4c800d259b2b05fb60c5507ae1400c233fb5793f523c1e3c53cf537cb8ac4f5d9f3f11401c2ed0b08fee902868dd6587a12b91ddcc61e6ceb6f7c317bd41e9c48a8eb747e059f0c40a186378565503d46418f7de60a1186aa586f55c3d381bd5c62bdaa958796b)).1
private def s167 : State := .power 105004431 189977600 29 1 3
private def z167 : Certificate := (decode 4096 (inflate 121 0x181cc30e77b118af66e5773bb981a28d00f58af47ed8071094d18ad2b6de84b0f396d4cacf533c056e8f1e186391aa4c83f6ab39bdf80de558f604561e3dd031c8d5258f2a558cf1e874f510f1288fc78aca77730231330c18720ab51f32bfda3df64ac477731d028385da15ae3cc3cf0e6089c7caa563033cb7a1478f1ec033d2b0f2ea56ba9bd57)).1
private def s168 : State := .scan 45886936347 86630415360 29 3
private def z168 : Certificate := (decode 4096 (inflate 117 0x1510f03217229cdfc6f055c07dba81400c37918061be08576bbb9870a8d526400692cd9582f6ea05031c8d5258f367a4fcc0c08c3d4df2e2b13d77541e0f4ba2f7731d01f0b94440daf82b6a7ec09dcf46119d3cb933418a4a287a78f17fd5309450ec4560cf7d69dba21e30712e1aad875d605e6d2568831e02b07b518ad247bc0583ba)).1
private def s169 : State := .power 15309 26240 19 3 4
private def z169 : Certificate := (decode 4096 (inflate 127 0x1d00cf71bba53464bba980f54795579548dd67e0de952d6dc78186898d6248d04c060af68156183de5d635bd396dab552b0f4c7983d3795b78bd2b03cf36a9587863fc464193d186f187e95967e0f1ac9c464c6f971ba9d76890deae0c8faf65c5747aef8acf0346e452580ac030c1aa960df6c560c324877531f1cf03d3795b78ab03cb6d543ab0f4b755d156f57)).1
private def s170 : State := .power 352107 629760 29 2 3
private def z170 : Certificate := (decode 4096 (inflate 124 0x6f41a5231bbad7b7113d2b53e760f2de02b00db79567a559e062ef0f1ed8f0f6ae3d1ae367954d9418f99a8056063c57be57a95b668141d15f35dd7da182bd71e61ef01558df523171b7a807ca0c7ccd402b00e0ec692c057be0479e2883dbbab4be763c18183552df60c6c7aa96c7ced71b3caa6ca0bd51e561e96eb858063d9ea594f0cdac7a6f2acf4ab)).1
private def s171 : State := .scan 352107 629760 29 4
private def z171 : Certificate := (decode 4096 (inflate 79 0x3d181891030c787355062945bd2b2c83c3cde186d6b499b16c38fc0196ee636059e7bc3b2fa970ed430c5588a516bf404cb8d8f01afab19f002c035de554f0dd6eaa663dd32bdf2d1586d55ea0dac6fa9a3c7aea663d7caf5)).1
private def s172 : State := .power 15309 26240 23 3 4
private def z172 : Certificate := (decode 4096 (inflate 92 0x63af22d1060d9caeaf5de040d2555366bbafb47c8f67a56ba95ae06796dab5331b7a16c383da156b7d4c19836745bb98153b3a0c78f67a96daa5bab3c6b679bbabcbe763c31b4cdeab99dba806f2af40b033a31ebe57a959e0615eba96eaaf93dd6eaa6f2acf4ab)).1
private def s173 : State := .scan 15309 26240 19 5
private def z173 : Certificate := (decode 4096 (inflate 110 0xafc0f2b0f0c679c503018c9c46a0c79b32a7e6061cef62379b3727f1bacfc1bd2a5adba0e3060af4b6d5971e3a6e74181a372292c05601863aa95837dd15831c36627daa837d2acbeac3f6058c3cbe8f6eebbf038f4d5680ac7b60c8f95530f787fc866d67a96daa595e019eeaa663dfcaf52db54b0fa58bbcca55)).1
private def s174 : State := .scan 37615606119 74448967680 151 2
private def z174 : Certificate := (decode 4096 (inflate 101 0x18be76e7cf189f6ac07178544729efd51700f419f48b4933ad75a0f958dcb2532555625cf7501c2b1b3ace4ee61f13060feec36aea94d4f87476140cdbe6e5710ff001828787c25875adec8f5d1de907a12b00054be9dc034c4306fbe16272639862ebcf5972181924834a46f21560187b7c)).1
private def s175 : State := .scan 40984167861 81017994240 109 2
private def z175 : Certificate := (decode 4096 (inflate 111 0x30e372cc1c4ae8869cc2e4924061be6f083217ddd9395c43fc009e7261d188854245069d80c072581e25a03fd96925b4c85c3a3316f0c90070ddfc25a37501c5bcd1afa773db06b6425dd75a6c5bcd1afa7700d310c186f1095ca7f650691b1a691395cc34f042c18019b7cd8de0ab00054a2acf8f1627263a2ac19f08)).1
private def s176 : State := .scan 561426957 1094837760 79 3
private def z176 : Certificate := (decode 4096 (inflate 117 0xcd9d6de28c300c2675aeb41f2b1b9660e2574434e418636acdf547a0fbbb260cdbe6e5710ff00279c918e4212d9ba863e92caf01a97199f48818636acde085709d04c10ecd79a35f4cbc156114cdcb699622b0600731b62c03cde84ab0f63170d6e1c03965fb6ac0a34110d0ba11853d0158030675c403795aea952c1818b1bee97b37)).1
private def s177 : State := .scan 28813880277 57205272960 241 2
private def z177 : Certificate := (decode 4096 (inflate 100 0xc30eb5d683e56372cc1c4ae8867acde106b0fbba471401e92675aeb41f2b1b9660e247ac4ab259948744be7a5a6d4231d09bc20b0600c6521d12f9e969b508c7423d082b00c0111ad75a0f958dcb18f36b503001be8c4fb56038b8f6050441fc60c6067c30c10d67c00b00c8f95a8108)).1
private def s178 : State := .scan 670090239 1300119840 67 3
private def z178 : Certificate := (decode 4096 (inflate 101 0x3b7f5a0f958dcb30712ba21a730b9249217238cc1ed13255853a382a21e2750ecd79a35f4851857b2e821751eeec9ec20fdd01cc6d96a00cfcc11d9278ed8aca48c77480679570d044187a3e554dfc8783cb04c6597edada20ab9cff5f78c3cbaae0cc36acb8ac1e5987b8b1807954adc7)).1
private def s179 : State := .scan 778753521 1505401920 59 3
private def z179 : Certificate := (decode 4096 (inflate 94 0x62e15e1e3561837fed9ae06786335e68d7d3b80698860c37884ab0cf5d6341b518a9a44e5730d3df0aca3ac31d0e9e79cf061bc61fa7261818a3e006f9715ac2606033e185631c43c5a8c55d383057f599c6c367fe3e0c61ec0ae3df5581b05443c0c00d464f40d9f0c)).1
private def s180 : State := .scan 18110547 34213680 43 4
private def z180 : Certificate := (decode 4096 (inflate 100 0x1e0c344de0c65d5e8ff43c6805883300ceb0060cdaa563bbba31108c07954b790ab37d93b4958aeee8c4cc7b862c41a2c0d77c0b0c98780c20f52b42aca75d8744c6f0f558328c86984a0c3ba2db54c7685637819498fc00b125bd330c0cf3d2cef4b033af4b75c4047fcaf54c31fcb02)).1
private def s181 : State := .power 107163 186960 13 2 4
private def z181 : Certificate := (decode 4096 (inflate 211 0x5de0c379a29d0d60d54ae4f5d9edbc7818b8c3c1b67c08bdd80c1bc78181eb4682de784fc19534f40d860f3030d8e86a0185c2bdbc30db37755cc01e7a56de160603d305d67a5580dacf52c71cb07b59d91bd60d33057960783020dc4e143a871ba14f33d078fc7a106f4fbb9870a0d3fa54af67b750061aa99a9cc63c5507c7f801594eee60bf6045eec55030c037fae1d1da65d10d390618dab043c37ddcc301c1f452db9c601f0c82164af4192442a122834ec06038d8c0cf09573ce7f1093446496db8a02e5a2968c3dd0955a93a2181dd8a085e07bbabe074346e256b2b11ddccd70bea1eb36fc310ebb)).1
private def s182 : State := .scan 960073317 1836695040 43 3
private def z182 : Certificate := (decode 4096 (inflate 112 0x1e18d8ebc3cb9867bcb2fd81f0c8215deeee8c81d0d0b914e4c60146de20aaf57ed83061bc32acc806347cb05f5d8c1e6c6a8802239767865c125ab8f608b37748e7552a4b00df1e2c97d7728a1c422ade952bd9fb28dcac19d5431efd2ac63a05071b8744c63862c41831ef4f405563747cc68ac36db54b28c0db6dab92)).1
private def s183 : State := .scan 30970107 57396720 31 4
private def z183 : Certificate := (decode 4096 (inflate 135 0x1d661e3dd59e063fccce158d9d67277308bf0e12bf4fea4783c78a0f33fdcd003dd0567599c731965fb6b6882ae73e78006f1879755c198787821797cec7bb54ac3cb00f0193d184672eb2cf98c32efe4201e7bc6f4157f6e1e41a7711d097fd43741d86a83d77c0901350c7bccc00bd337beb363a00613a1bc3fe4aa59861e06f2cd57de674662d86033d2b2d6661e007caf54dd70b75c)).1
private def s184 : State := .power 107163 186960 17 2 4
private def z184 : Certificate := (decode 4096 (inflate 124 0xaf1e2e00db5d5ebb060c2a6b3775e9593e1bd9cceaa584528bee59fe18c374300d870a8fc08ac57774a462e14180c1ae15e0c2480cd02d43fb2858cdb37782b82cce3033c0c2bc06bb8cef788ca293209c0de54b5cfc1e21e237cb8b06001cb3dd18d05a8afa983062e31c8d5258f367a4fe0d3b9e8de54b097a7a06ab8801a363787b3caa6f8f158df57)).1
private def s185 : State := .scan 2072853909 3908211840 31 3
private def z185 : Certificate := (decode 4096 (inflate 103 0x5df6f8ecfaf218ca43a25f3d2d364d53d525a9ef170565811f86216b182186898d6b2b91fa863aff68f7a141d86a90c40301bd5718f7d5687f6607f03cd841d9f044ad618e818e656d8ac07fa2acf173a7a1ec74187957c3563c5028cf2060df1e60d603d3818d54ac630f1e9574760ba99946)).1
private def s186 : State := .power 107163 186960 23 1 4
private def z186 : Certificate := (decode 4096 (inflate 139 0x6dac8f5d80578f52b065db7858035ceaa5833ea656018f7cb402c0f91ebb07986aa5946065c733cecac028d754a956b3c7a3e58de55db158f14f03281532b031e29e5baa9bd57183d8deb33c3cd828f2ad4cac6367c1ea59330a7a54e49fea07bba2b19d78674783c7b5b780f63c5bf55846e8fc0d70ac6f0f43d58f031b54b2863dd5ae10c75f50f0f780ac18fe5b498066db6a99aa27a5baa9bd57)).1
private def s187 : State := .scan 107163 186960 29 5
private def z187 : Certificate := (decode 4096 (inflate 86 0x7a6f2c7c861198f954b0be76ba96eaa6f2dd063c31c28c28dbbb95ef53f28f1e0609d6815617d4e059f002c2f9d83173aa96eaa56581eb532b035daea56bbccc3c780c2a65f1f3b5d4b3c08787aef802cfbd45679e5ccf5a9959eabc3db6daa65)).1
private def s188 : State := .scan 32486356287 64487424000 221 2
private def z188 : Certificate := (decode 4096 (inflate 87 0x44261f13060fef209cd4ad9096f0ff650b8768831948744be7a5a6c98c7a184183393b987c4c183fbc803d0384e4d813b987c4c183fbc803d0f84ac031499200eed7ee20c50f2ae50c001d683e56374782b037124b6dc6ab04407240d25553077508)).1
private def s189 : State := .scan 38625510231 76578816000 193 2
private def z189 : Certificate := (decode 4096 (inflate 101 0x3936e7cf189f6ac071785446506143e257a0f7b9863913f6c1b7124b6dc50172d133cabaa3a07ddcc0834ae21fe004f3930e8c442a12283062d3aa2baee836d8ecfaf218ca43a25f3d2d37d309564ae60068de7277308b8c3df043067277308bebed5cbe94e00c37e568e301e552c19f08)).1
private def s190 : State := .scan 40160298717 79601664000 163 2
private def z190 : Certificate := (decode 4096 (inflate 103 0x523e7a5a6d423133004d68b095734e7fa88848b4933ad75a0f958dcb30712a2e255a039fc4717cedcf9e313ed580e2f0acac955589558f67e008ecfaf218ca43a25f3d2d364d53d525a9f49fa773db06dc492da615ec7a1058304767d16f0c903caa82c83c3247acba7a60a600dab1e31b565d04)).1
private def s191 : State := .scan 255798081 503808000 163 3
private def z191 : Certificate := (decode 4096 (inflate 167 0x4fa4660d7477a538857f273739045eed68c4ad5bfb285c3a3316f0c900776bf7131185d535a9f4b8ccfa45a499d6bad0788ca24b2a84aaceb3f9c98e618be76e7cf180361610560c7d00d10ff07a54ac964a0c2879564d813bb1185d53682ac2299b01d8e3b3ebc863290e895ae1080a5c667d22d24cc02ea95415616d8ecfaf21801d17952b98018f56a06002670ac6ceb393b1ecde088088c2b1b3a8ab05d5ca95cc00c7a82b000165874662dfb564ac028f8f15a900c8f959eb04)).1
private def s192 : State := .scan 255798081 503808000 103 3
private def z192 : Certificate := (decode 4096 (inflate 169 0x113033c1bc0740185792b980181ae38c07954f95fb7501f0df48272379b3117fb2000c34b4da8461eb042bae69f2483dce41173d4157ccfaec4819308371310f58220e60038dc2a3f374372c0601b3958300f2b07a438955ba6ccef060022adeb0ea31718998026a3d82354febb06536a118998026a3d86410c45f77302496db8a02e5a2968c1bd095e33eba3f87c15c1750c4564117f2434310d888f619042c15e8307b9c822fe48686030679541576cf7bc46141d7d40d56017d2c5eb2e)).1
private def s193 : State := .scan 24119283573 47861760000 211 2
private def z193 : Certificate := (decode 4096 (inflate 107 0x43a25f3d2d36a118998026b498500775aa2fb1e820cdf6521d12f9e969b508c4cc0135a481863dfc4ab5873f304767d16f0c900776bf713103d81420ac03936e7cf189f6ac0717030de1f0955f2fa538857f2737390006cf082c032900c987c4c129065020858304d3930e6f4a9800cca87a06b00c30fab08)).1
private def s194 : State := .scan 31446660861 62220288000 127 2
private def z194 : Certificate := (decode 4096 (inflate 117 0x1b8925b6e280b968a5b738c45eb5238cc99eb37d51694f418cc420d2b887f8013ce4c3a3110a80c51faa2bb6e831285c3a3316f0c900776bf7106f895837dba80dec8f5d1de94e215fc880cdab1e841695eeeb2cafcd1afa7700d310c185d536b5032691395cc317cea5b7a556a006df372b8831d556a005961d190c1be6e560c4559f08)).1
private def s195 : State := .scan 305307387 598272000 127 3
private def z195 : Certificate := (decode 4096 (inflate 93 0x188ad97edb7cdcae21237ac20b44f77303815e0352e333e91030df2e8217d1eee91c67153489cae618b6f4aa0ab08a66e5b4c92c8560c00c742188003aa95b7782b0e5949dacb69940821821d9af337a0b65959e959c7304fa410b8fc78b1a8031ef2eb0f1f54b7a1)).1
private def s196 : State := .scan 305307387 598272000 67 3
private def z196 : Certificate := (decode 4096 (inflate 183 0x30c6015e0dd02e00c1be0d238a030c6d53c03e82308a570ac3da78c21b1103c0d56f6e880c01714642a2394301853caab51cba3d79a80e2f0a88e50c0615edf1027f5dd2789c28750e36379541566cfaec48193083713850ea1bd6f8839800e372cc1c4ad9058c5d10172d2bd65c56ebdca5ebd9ba0181220647e1880637a712ab0cd99df108ab78180067954b023a7c3a3b49e270a1d438dd0a799ef38de6d0955973a376bf713850ea1c6e853ccf41e3e55d53e8febb02be9556a7de3d1e0f1e31aa2007ec00ac7b61805eb2e)).1
private def s197 : State := .scan 503344611 976128000 67 3
private def z197 : Certificate := (decode 4096 (inflate 178 0x32e39660e2574434e617249242e471983b1a69c9cf4629a3d8149d727f5dc43290e897cf4b4da846266009ad261530f4e255608e8e09e6c618702bc06a5c667d22061be10d8a7d8001b083f741f0082160c11d92065d55798e14b125dfc179b060c1bc186790ace0fbd91eba3bd29c42bf91019b563d082d2bddd5fe2ef2cb59e5c961f055c07f52f06062e44060ce4157066019d6f0182fc8783c78a02235094e64196982171bebb1eb850199030f605118fcb901351ed9cb28019b54ac6173a31e28607c00b7a1)).1
private def s198 : State := .scan 8251551 15744000 67 4
private def z198 : Certificate := (decode 4096 (inflate 127 0x51e1e838c18eb5cf8637eab9141b6b2da642e1d198b07a6d055c27f523c1e3c53d31965f862bdddb5ddd983000e151f801851f0441d86c9c8400c378c3f4aac7ae140031ea5b6ac78b11b1bd9cb28019b54ac6173a35db90603c34a0ca9ee8ad24880dd574755e14cc3033a01bcbccf985ce8c7ba18011818e4158f14303e3c588dd00ac63b43050eac63d54cf67)).1
private def s199 : State := .scan 8251551 15744000 31 4
private def z199 : Certificate := (decode 4096 (inflate 146 0x1e3ce787818783030d860f00af34f0432a7ddd5fe2bfa06af6f9dac2f1464f86e8f06b8060060db0c02e3eb1e062e14183c183c033c030c7c4aaddb663f405f38f5e0c5c0c6a43c2340f066b1d93fca835c28c1807b58ac27b7501a5784681e0c7acdcb1ab853007bba430de0acc3c5875678318307b1e2ba1ddcc03787a0e306f061861e952c187180306d870dfdc8e6a3f7bbb9870de3a1a372b3d2b7becc30be96362)).1
private def s200 : State := .scan 3676441041 7202880000 67 3
private def z200 : Certificate := (decode 4096 (inflate 115 0x31a1637433c079622b94eb0c037fae1d1d3c1bc06d59715987413c1823a7818b85070a0db0cf14082175bebb836f41f0691ebdd375018600d402b02e820c8980e8eab1ccff5138a9a18f76c82e4c311561c1b6ac0e39609eee96f7758ac9f48019922b78c7b2e436927263a3aae6006d02b0637760418636730a3e0080679570d04)).1
private def s201 : State := .scan 3929988699 7683072000 127 3
private def z201 : Certificate := (decode 4096 (inflate 101 0x12cbf6d581af82abc0f5d3048a737f18a05d5ca3041f815e7acdcb1078a498c28defab293b56f48561e300a3782b0600c6aabd8f1580726836a315c72b52333975878e8ec31ec08ad4d9278c028dc82ac0118067bcc0336afbcb0c09c0ceb856a4515611faa95a6345601bcad40301edab92)).1
private def s202 : State := .scan 3929988699 7683072000 109 3
private def z202 : Certificate := (decode 4096 (inflate 102 0x614c92c3d5a97aee2eb3cb92ca9749fdb62eb3cb92cd9a575fee6800c07acb8ae63e9a00c129ccc2e3f2e30182cb5992cda5bdd07cdcad2485d647b1e2b062595eb59622a61f2c959f0c82202490bfb03e5c71cb41a4660b2d647b2e30436338a03ca957309657ac456f18053d6882b00fb00)).1
private def s203 : State := .scan 3929988699 7683072000 67 3
private def z203 : Certificate := (decode 4096 (inflate 115 0x378f0f141b7ac2638c879e0de03d9e085b6faec78f3605918c0f3c6cd1f0a3db0cf01ecbda9575d78a19e6c0b23181e7818b8502bd4353c30c0ba5dde3750c0180f0f68dd43003a2ac03cde95415853f3030252f0607e62118e3b0a9f2bba21b33f90f4d956719fce6ff1537cb901dd01eb157068ab051aea5833f25042c30cfb1e)).1
private def s204 : State := .scan 4690631673 9123648000 79 3
private def z204 : Certificate := (decode 4096 (inflate 126 0x25e8031fe6670a0cbaa0af6ba8c18706dacb6990b19e1f7613a08c3815e0352e3206b5eecc7418bd2acbf6941870d043465a2f4ab2d67972587f28194ab2d664b6a0c4fb518a7acdd0283836d5bd2a9e4523e552b062d70488c933bb083c524d69821f69c309854183862c1818c1e90ab27b10f11be5c8083303de808ed1d86dbeca024831bc2b28056003d57b37)).1
private def s205 : State := .scan 4690631673 9123648000 59 3
private def z205 : Certificate := (decode 4096 (inflate 163 0x3c060c60db0c02e141e6d870a8fc00aeeba0d2e3206b11715eee600336e18d62c8bfb28348d8d3430e1a7a30060de1eab0003caa59754aad4337b9bc0c78303019e18889e95ef7ae98e6006b5b5a9f310c01a9719037a57e9f6ea00c7f999c2a3f2e2bace830bfb6dc312555415b575185276b2da6032d3042da3ddd1883dff8dbdb44155cc7aec36338a9a50ed3042c41b6b2da63d608583006241f9e84dcc0c6a58301f02418600d4643002f4ac079ea12ae47ea46346)).1
private def s206 : State := .scan 5451274647 10564224000 73 3
private def z206 : Certificate := (decode 4096 (inflate 104 0xc5780d4b8ccfa440cc9410cf96830621b72e05780d4682175bebb86c43c5a8855a20ab1cf80061bc8c030dfbb006c20ede90c822e18b59624d6946616088097a050030de4601953822d7a686067ffa1372b00061bc6f4a961300c49602b00c31eae0f37cb8b060604a41801b399d54ac30a3cb7a1)).1
private def s207 : State := .scan 5451274647 10564224000 59 3
private def z207 : Certificate := (decode 4096 (inflate 118 0x797d834ef6b2da642e1d68e519def3da5597edb7933d6f87ccb41a4660b2d664b3696f7758ac9f48019922b062c5042e7a8f0336f56b5cc6b1158774197a051907ee80ec71d1edf0c59686dfe0fdd01cc6d9055701ebac3965fb6ac0d05a8f75d01cb2fd887ac110172888186f2a5603294c31ec091924066815906b4980f4b787f286f5c)).1
private def s208 : State := .scan 126773829 240096000 47 4
private def z208 : Certificate := (decode 4096 (inflate 143 0x49562e36f031e12da642e1d198b51e0ab42fb7501dd01d8e3b3e948de6d05715d60e30e4c43c4679b2ac195a8ed1d5831754158717a5597edb78fc0a085e07bba31108c4c658de90ac180063d2b5d52a5841c61c9880de1eab0607a42b067c791e1e780627a30de30c7b2e2e97d7728a1c4385e955bcdef11941853cde90ac25b52c9c47f6d49feae3f0c300cdab692b6f80d1b8970d87852c0f6a6560c0f7cb6b)).1
private def s209 : State := .scan 4119024231 8055680000 127 3
private def z209 : Certificate := (decode 4096 (inflate 100 0x1c1f815e0f415f175a6c1f815e0f2aa0ac0914e6fe3147c10c107e030e3f1e2b0c2db1d0c1be3c60874763f0c9e98cf4ab031eff6ac964b62926c915a480cb4960c7a12c5421ac146ddd593eb42c19f02300625b148fc00b10618d9cc29e87aafcccf2a958063d2b500b0c092b3cab92)).1
private def s210 : State := .scan 4119024231 8055680000 103 3
private def z210 : Certificate := (decode 4096 (inflate 128 0x1ba1801cb92c05745f6ea05180398db156059fc5f8d975699def3d8d4b47b1e6653e490bacc9642d2ba8c2db9a01b566e80ee83e6e868be287b0c2b72e2d4796b7957a733c3ed506007d81f022bace83b5968f63c5f27bb981dd01eb1689fdb62eb32590ae13edd4041fba0f971eb2c189cdfc6281754aa4719c50f63c868be2ad6830031a3e552c69d3d68e50c03f0c)).1
private def s211 : State := .scan 4986187227 9666816000 61 3
private def z211 : Certificate := (decode 4096 (inflate 146 0x629ed9a0e5030634d2272b9862d871f80410aef3a0b0335e68d7d2146fbe2d29e300018ffb9af346a2ade90c155a877bc464d06d46280f36565276ade90ac20f7fe1ab06390e503fd83cad6f647ae63756085917bba311088d425399fc87a1f6a3dbde7b11a84a7320c31e1e08ada0b0317220306720ab83300df45e501a377386dcb816882bea7e60f85c8c29e9b2b06130937bcc28f974469230035193caa618f57b37)).1
private def s212 : State := .scan 6286931721 12083520000 37 3
private def z212 : Certificate := (decode 4096 (inflate 169 0x1970a0e9203a2aac11d186eba3a07952b1eef79e862bc06a5c667d22067bf76f3a0c667da8c54d2272b9869ef866cb002cbf6dbc9ad7bb9242fedb70c49603ca874761525ab83003552c7a6d4a3c7a35c6cf86e14ac71a7c2e1d198b7868f055b37f651b1842e5399fccce14f5be3429e30de596b3cb92c3f94077bcf733fd633d66e58304764940301e96f0382aefb6fa5f3b39a1879b0e77ffe84b8ae1777302773d184674f2e4cd074a0ca9a19ef2a58b8501ab8b5b15833ae20dadc7)).1
private def s213 : State := .scan 248658989103 489785344000 103 2
private def z213 : Certificate := (decode 4096 (inflate 94 0x2ffc6dec8f5d1d03cdb94677b9850d07bff1b7b23d73187b2e821609eee604a733f999c2b1ac692caad4319f802e5c0af01a96c15edf1414f965fb6b2d0670e0ab0df5fb6ac0d7f280707e057b4fbb984e6fe315ecdcc060b2c486f2a585b58d462b49019692c18dab04)).1
private def s214 : State := .scan 6720513219 12889088000 43 3
private def z214 : Certificate := (decode 4096 (inflate 138 0x1eab7731b0398fb6df372b887f83caa84b3aebfdcd79a35f4851857b2e821751eee8c4427a30de30c7b2e2e97d7706a4c8270379b2b00111a83057b373000e151f80180628f2a9583cdea3410b8be760795878be8f2ff07ee80ec6c6b1410b20f777c2e5c0af07a1f057b4ff570af83187b1e43032912587b0c075c8223c62efe2d0a359388feda93f834ee23a12b41c67a12db1d0c015e96dab92)).1
private def s215 : State := .scan 216790749 402784000 37 4
private def z215 : Certificate := (decode 4096 (inflate 135 0x65c0c7552c23b0db42adc9d1b0c83fb9af34686386dd90df6b74342e4539bff1ad9055fe7c78f1404d6774892c8556537bc46511f5ecb8b06363a328710f119e0aad17fb078608744c63ba2b06720b171b19e111941851b90784fde0c60f5a15ae3af3de02adbbab1e060bd2c032ea561e1e283834ecc28790aac47cc6180e4aab07e48c6cc3c55861692c3cdaa567bade02acd6b54ad40)).1
private def s216 : State := .scan 216790749 402784000 19 4
private def z216 : Certificate := (decode 4096 (inflate 193 0xf060af23e552c2f9d9ad630c036c33c07b2ec6babdd0c3c0db05de0d701edab1e2c13ddd5600decf03c31b1d0c3c0db05de0d701efb3042c37d760f06b850180facad861e06b81ee8606badcb3f0f3d6f869a7438c2af754a95c9f3b1e5c2bc8733da34130af720b0edbc18d1f2fabfbc18784640dadb28dd0cf01e4a0df7c2cb7d77617cbf6187d7731d78783030cf4af6f9d80cf0a99797cec0c1ecf3c1559e5c2830c035c6c743419806f06b80f0060db3ef85d6faec0ef52db01bcd09f9818d2555b5f640cb6305797d83060efc15580f1e9f552b0fb00)).1
private def s217 : State := .scan 9506536893 18892800000 313 2
private def z217 : Certificate := (decode 4096 (inflate 98 0xc106dc492db71405cb452db9c622f5a91c664d409395ce34f18003ad07cac6e5983895d10d3985c92492590e256003bb5fb89c28750e37429e67a0f1f866a901c9185b6e280b968a5b738c5161329e580e2f0a88e50c061dd6efaf72d130dab2e2c72e0fa267cdcc11597d9cdf08)).1
private def s218 : State := .scan 9506536893 18892800000 241 2
private def z218 : Certificate := (decode 4096 (inflate 113 0x133004d6930a984c2950e6341b3dd68ae56e880679564e5706d3e7c30cac6e5983895d10d3985c92490b91c660ec69a7273d180f4da64f71fb75017ee270a1d438dd0a799e83f8c0d2485de4190a8a0600c19754aa64ab56744301883e56372cc1c4ae8869cc2e492485c8e3307634d3926301b565d27431fd77341837cab04)).1
private def s219 : State := .scan 10162160127 20152320000 241 2
private def z219 : Certificate := (decode 4096 (inflate 87 0x41a5710ff00279c987462212630baa550955cd0c13ace4ee61f13060f41095842f9db9f3c627c606f4dad406887f8013ce4c39bd21e54b3290e8946ed9ca936e7cf180351a0858f6c181995a3c15601801c42481e81cf06061e0ac261475807ad704)).1
private def s220 : State := .scan 10162160127 20152320000 191 2
private def z220 : Certificate := (decode 4096 (inflate 103 0x6521d12f9e969b508c4cc0135a4c2a6130855a64e7d0fbb981439c42bf939b9c822fe4868621b1100318010e875ea64ae51cfcc03099d6bad07cac6e5983895d10d398580fd38956b0e7e009d6727730f898307f7904e6a406e8433545740d3e517140453b9ed836e2496db8a023be984aacfb37)).1
private def s221 : State := .scan 10162160127 20152320000 149 2
private def z221 : Certificate := (decode 4096 (inflate 124 0xc6cea7d1485c9a230ab6983ef07b8a0e3630a68033547992f10efd6dc8c310d888018c008743a753e8a42e4d11855b4c1f783dc5071b18534011d8fc0a09273e37ddcc0904e6a406885da2b068348a614aaf5361b19a486236069f180c0c3944d19f2e8249cb857a0b02fdc4e143a871ba14f33d07f181a490bbc83215140c4e461408249d6c7f5dc28fb1e)).1
private def s222 : State := .scan 14095899531 27709440000 73 2
private def z222 : Certificate := (decode 4096 (inflate 127 0x1d0c18ff00279c98746221509141a760301c6c606790e255610e8832670ac6ceb393b987c4c1290671e105655d6182ef13e30013a8f954aec3ac4b1bd5760d99de075e1e061dd01d8dbd2182b42eb2cb42e03fec3c6065399fcf421904386587863afbc0f77edab006f0f82acf3e008c0c6eead37fa00eb363fd61cc31ec78ce8f3c0f0c129cbab0f6c01bab2d304)).1
private def s223 : State := .scan 15407145999 30228480000 61 2
private def z223 : Certificate := (decode 4096 (inflate 123 0x180c70683e56372cc1c4ae8869cc2e492485c8e3307634d18d1f8f49cae29a7861870ac6ceb393b987c4c183a147e5d0838afd761f62d99197fe36f647ae8ef4a81082b0ce8263f5c3b35e68d7d3596a28d99c111a84a6c4567bf50799d958057b1e6ad6032ef1e01d3d6fe781832ea9b2ac786740603eaf03030fd2c0880de1eb30019d1e78a0159eb04)).1
private def s224 : State := .power 327811617 629760000 59 1 2
private def z224 : Certificate := (decode 4096 (inflate 124 0x1c1f815e0f415f17598cb2fdb5bd5a9b6f788e77610767c10f34e99e76560146baa54ad67ecb086306754c0c67a960dffb630c0f7cd1e0636b2da6030c3df82b22ea0c07e9982eff5c3b354782b9a7f7386dc8c29e9b2b95fe86f544037b3c60652f5971592eee60a3c7b5b787179ede9b3b2cce0a65cc306790aac60f030a35d4ac63544aa6746bb7beab)).1
private def s225 : State := .power 327811617 629760000 61 1 2
private def z225 : Certificate := (decode 4096 (inflate 109 0x60066c20f14935a6087da74ac193d186f1867a82ac33f319dd2018636acdd3341d2c95bd215818c78074f5befa1ef19ead4abaeb0f3bb083b7a0ad2b320e77ffd3cb8ac177737aa3f81e5c00ebc3c3d65c5773bb982bc1e581e6c0b237a54f4b3382983060f0558c0890deae3030f9688f52b4959e7b6a99e42ab)).1
private def s226 : State := .scan 327811617 629760000 47 3
private def z226 : Certificate := (decode 4096 (inflate 147 0x3c51f828c80e636c558167f0d8ce2ae8ea952ac133f303027830de5946367823d68260066c20f148fc10db4e87033610767cb8add78c81a8c580618eb88f80410b8be76b8dded53974dc2fb7068a354963cd9e96641ca287101bca95a4ff603c7b5b78078f3df5713f6d61aa72103df6780227a056305d8cfcbc8e6b3b00af63c5763bba47358b5b15833ae19a612830a3782b36a96066c743a7a896b2cb824aacb47cb0b86)).1
private def s227 : State := .scan 327811617 629760000 29 3
private def z227 : Certificate := (decode 4096 (inflate 151 0x1ed8678a03f29e78d4019e0c388515566e3fb7500300642a28189cefa4d061837a6dca58f4696c147de20aad63bdcdf2ce6c1a2ade0db7a0ab80fedabef05fc30acb77755afa0d701bcfabf5dc1a1a18bf6d581af82ba2ea180c483fb9a01d7208c0a78c2615094e64f50561cb180f5c9410ecfb5baf01830b4995df41bfc2a2394305c50dcbebcf35de39c71a250696cbd00c0919825338a1305d52a82cc9e8bfd49f954ac6f9d8fb00)).1
private def s228 : State := .scan 7539667191 14510720000 43 3
private def z228 : Certificate := (decode 4096 (inflate 107 0xc79cf83062239101d8e3b3e60af6f8d4a7d0bba03b1c740d2581c155ac77bcf431e2d462a6861c3411014fd852463ba4033cab86821fab1cd0c0c5194ab2fdb6f9782abc0ef79e8c37965896820aae37eda0d0d8d00e8eab83515bd2a6044e2531964524b3655a2ebb18880dd560d77c78b060ca8f61992)).1
private def s229 : State := .scan 12813158421 25190400000 79 2
private def z229 : Certificate := (decode 4096 (inflate 114 0x611395cc317cedcf9e313ed58f65d084d53de0f927f50070730d9cb08fea54183ba4853cde075e60bba03b1b1ac5042ba0e837f0c5ad414f3db05dfeb8766bccc68fc0a08c0a7bc53c78e7e3a1b19c5006cf042b9dddd2d8c81ad67ba73000c7a565c00ebc83b3e3c583d31feaf03030c7b022b035c1cfe8430de006f2c6ab04)).1
private def s230 : State := .power 413327691 787200000 31 1 2
private def z230 : Certificate := (decode 4096 (inflate 110 0x2e3cc061bcbd07bde23491877407638e8f6050433658194ab2fdb6e1892c860ad8baf5f7965acf560911a8062a65892efe0aad6f9db9f0a88e50c1714372faf3cd778e71c68941a5b2f40302466094ce284c09300fd305992b1576677c9b73e78c4fb56038bc2a2394305c50dcb0c3d66faa3307ddcc7ae158debb)).1
private def s231 : State := .scan 17773090713 34636800000 47 2
private def z231 : Certificate := (decode 4096 (inflate 116 0x1b186119035b18775066df372b887f8013ce48c721096cdd6c3f0b9702d1057d599c03cb801d787879c523f0436d3a25319645018f597164bebbe420301f5d6b3c7b0472d04c35bb000ebef03db566e5633bba47138900230f59b9ca9d1899e7466d58f1584eeeaff6bf03ce395d8eeef90f0796079b0720ab1e522806607999eb37)).1
private def s232 : State := .scan 413327691 787200000 47 3
private def z232 : Certificate := (decode 4096 (inflate 132 0x7faea59388c98df2e37538c1119450f58d89f982232830a3721239ad1d596247cc677b118af65c76a7318f154e420300bd754a9a93f19d7fb5f8e39d29d07d131ac4594659186cfaa65d60674783faa5971e84b0f00648a0d1f8617d7cec8554cac183d2de02c61e5f479462b032fb852b0323e59461edaa6780ac2177a560cdb75c41e059f004187956336cbae8ab033af4b787)).1
private def s233 : State := .scan 11986503039 22855040000 43 3
private def z233 : Certificate := (decode 4096 (inflate 121 0x1e59b186113d1efd56a0e8d85872cbf6d581a0b51edee6fffce6fe31b3c115bd37054b2711931be5c5d4faee971aa4b1e54ab19d77573b00af63c584faec194b63518c0636db566e563c6b677ffe84b8ae177737aa59388d418f055fdb8783088ca287c768d060e306347e189e81ac5c6de0c60f86b8b703061af63d9cb107a9982a69eab818f7d9)).1
private def s234 : State := .power 14252679 26240000 29 2 3
private def z234 : Certificate := (decode 4096 (inflate 103 0x3dd7a83061e062efa3c8dbd402c0c7838ebef2ec71d9f3057bbb65d0461c0af01a9719035b20ac2bace6ffc6deb00cf0382b72ea180c5fb6b2da642c66d5be3c29e3098542539985d1e0b208bc1fba7ab500e2f078a498c2bd97162956518af66e56980183377635228ab08fe1a085b5f3b2a957)).1
private def s235 : State := .power 441833049 839680000 43 1 2
private def z235 : Certificate := (decode 4096 (inflate 144 0x79c620f7fe36f5806781f298fcc63a0c194388621eb2e6cf4d02868dd6583905598def714346e25c355cc0072580acf426741ce6ffc6deb0325042f23ddcc3c75918e8cc54d2272b00af6f85b07bba5331965f862bdddb5fa94b8d525806f971653ebb0c5539080c02f3f6af27eda5143880de54ad27fa0637b078f6b6f0d62b11fb69cd4b7eab3c6010e9ea2588b1e40c648b18043a7a89623057c3d4759b1e42ab)).1
private def s236 : State := .scan 441833049 839680000 47 3
private def z236 : Certificate := (decode 4096 (inflate 92 0xb0bc50d1bacb0720ab31bdeffe4cbc524aaa9ad1586dbec961e1e49d87a42ae47ea70544a881e42ab51d76232830a3782ab11e30197db09e782ac83de95935a2d5a8ab033ab782ac01d42f4ac183d6d256301806eabc2982271f2a958c0cf3db54cf552c0f7cb69)).1
private def s237 : State := .scan 14252679 26240000 31 4
private def z237 : Certificate := (decode 4096 (inflate 129 0x3063a0f0a58063d4ad2580ac6b6f141cb2bc06a5c667d220618dab37821689eeee68328710e147e5c582faecf107a964cdf1e2b09ddcc3a4cef2456924ced8b3d099d1e1e7848a0d1692c0da13f306568eab00af4b7d92c6b62f45619eeb8631ec091e3c7e3e954ac0cb8ec2f0184e86f0ff943d6eaa6658078f52b3d4ce8f07d4cad0660d54ac636a958797a59b3cb300)).1
private def s238 : State := .scan 6228420723 11996928000 43 3
private def z238 : Certificate := (decode 4096 (inflate 140 0x67e0b4be68d7d3b94782abc2ef79e98ff333856367431c3410b4cf7764e235086c671407952ae612c61c7e04861ec0a085703bbabe3c305fb6b2da642e1cde90da9a366706f2cbf607c3208577bbb98149907f63a18b4c10b0df5dc1a1b1a9447e18568381a8cbd9ba0c797386dca2206d7c15759f01cefffa7971582eee8c442241e80b0c7abd8f4f4c1138900230f59baa683a592fb9573001f54b7a1)).1
private def s239 : State := .scan 7853226129 14996160000 31 3
private def z239 : Certificate := (decode 4096 (inflate 126 0x2883c874f65b1afa7700c0f81410e8bf5d833153489cae618be707a55055799def3d18466156dcd00dab37407772eab0665e0aae07fb078674787861229cdff8dbd601bef85661d04c030de5962431bbc15ad6671ceffe060cbaa6cab25d76773d184640c379b2b99fb28dcacf4ac1baf6086019b54b28f0f0c0ce8cbb7b9571bd7ab07b67300c35ecf2a9857b1e)).1
private def s240 : State := .power 270800901 499872000 31 1 3
private def z240 : Certificate := (decode 4096 (inflate 104 0xa4418628f92c3e303d8618d9f38a019d192b9862f9db9f3b0fd3055c37fd81effce6fe31b3c10e67e76b81860ca1c4310f59b959cfde01ca286060cf7d5c4f6ea03451a1ec78c29e90ac032ea561e39f069dc47425ff50f2db1318e18b1060c7bd3d0358b8dbc0c78a0e8ab06037957d5faade06ab)).1
private def s241 : State := .scan 5145217119 9498880000 29 4
private def z241 : Certificate := (decode 4096 (inflate 108 0x1b783756552b81fec061e062ef0f06ead0355cc304cf30bb782ac0c740e94e8554cac188f985db776048a8ab060379561ea320186d54f2a987acc70c5c0c7461e5cee49fc959f1e40301bcfc9fb00de5ff546f5eac1ee1906038bc7caa86d3966f0ac301ecf4b781aae20069c0deae033d2b6f0b0a9961ed46)).1
private def s242 : State := .power 750141 1312000 19 2 4
private def z242 : Certificate := (decode 4096 (inflate 99 0xf2883c181bc3caa704ff66bca2aad6fb60787836c7b3960f06f0f51900de3d2ac187a6f485562f3b03dd4aca20622ade0db01e00c1bcd9649ff60f9fa552b179d9513253a2cc147d1557303c0c3dcc143a0f0a675bc0d66f67c3cd82bd2c031ea56b0b1fcb402c3dd54ac7bade1eab)).1
private def s243 : State := .scan 500344047 944640000 31 3
private def z243 : Certificate := (decode 4096 (inflate 185 0x1b8c032d25747aec66de0c4627dab01c5e1511ca182e286e5f5e79aef1ce38d1292caa64f51fb7639199c47e18570dd603c0cffce4c60146de20ab1cf9bc0ddafc0f2e0075ecb8cd4e034cf3a3037cdcae27ea19d1e0f1ed6de01ed62adc75daff6bf1c7404d62d6c6652280667acdd46ee601bc19455633cf37b3c606ada69042e3f00821de9cf17018231338fc09c3580cbbc3d82a2589834133af0f2e780ab20f7a563781aedc82ac78f630a1a0f526183e3c5df50c5c060af681563147e06d0b033ab6eeac18b818d402ca3c7b0c)).1
private def s244 : State := .scan 14509977363 27426048000 31 3
private def z244 : Certificate := (decode 4096 (inflate 129 0xf060d54c8fb5baf1e283d24cc1f372b3069e7878a1a17229cdfe2b69ddbdddd8e184ee7a308ce9e5c99a0c3a27120037a42ac27eca367bf4af3b6336f062fdb596d321633d0eec4741f85cb80c3a3c158d3fd9a1a375960f7dd0fd6de0e25c35623fd80c30bb720ab1e061ea563c6ae76015ec78aec777734f0f39d0de1eb747c2ed0b033c3d59ad630f35eadbc2c5df0c)).1
private def s245 : State := .scan 534850533 1007616000 37 3
private def z245 : Certificate := (decode 4096 (inflate 98 0xd8080b31e31cf85c8c29e82bcaccefe420301f5d6b7a0ac2b338c3ddafc0f1e2ea953127ef00648a4b016ef303c7bab5b26b07b42ac60675e1eeb8833d335cd6233a7abe3cb4965c31ccadb156f7f66059fd52b3bd761e034955ae367954b11f335193c3c1ed54b0f07b54cad40)).1
private def s246 : State := .scan 17253243 31488000 29 4
private def z246 : Certificate := (decode 4096 (inflate 84 0x6f78e8ebced835c283033de1eb08a019ef01566815cfd4fac060c741e14b03d2dd70b0338d52641fd633d6085b2faeec2f74031a4aaa61c7e049e19f34f75c2b1eeb8587d2c0307c2f9d9ea67552cc7867566b5bd402c3dd54ac7baa95940)).1
private def s247 : State := .power 750141 1312000 23 2 4
private def z247 : Certificate := (decode 4096 (inflate 158 0xe8f0dc601863619e782ac4f9d80678304a5ecc7773018d255683f643177c78b0608a00e1768580618eaa560df74560c0de1eb006b9d07178f95c0eee8e8606f570619e42c3923d4bdea034e0628f8016186dbc396018f52b500ac0301c28c28dbbb96bacf2a958f6d52b500b1120647caa74a086e312580ac22938d7bf5ef692c183dccc3033c310db9702bc1e87c15ed6671b1d781971f40aa5bec99d19ad6f035db77560795968f90cd8eaa5baa9bd57)).1
private def s248 : State := .power 750141 1312000 29 1 4
private def z248 : Certificate := (decode 4096 (inflate 146 0x312292aa97bdb0c48a8aab0bfb2008600f95eb532b00cf4b7552c01830a9b6ddcc0379595ebb0351f26de559e96f5703544f0f36349602bded99d1e78a2405585f3b614ac781e9bcac787baa9bcadbc7c8f67b3d2b5d4ac060c24ab755d156067465f47860b42adafa95533c32ef2b500c0337574de27d6db54ac67461ee5231bbad7b6c75e553aa5717aeec2f7aa9587b78563cdb6d973ab0f4b755d15611f4cbacf4ab)).1
private def s249 : State := .scan 750141 1312000 13 5
private def z249 : Certificate := (decode 4096 (inflate 239 0xf6f679bc2c318f3d1378300f83300de1e079972c0ca3410e54e3c5c042ff801f3a68c8f9b2b1cdc58dd0cf01e71cf3963c03df5015d76c678e018f6eed9ba860dfeb87474f06f01b0281044453cf2dfbbb3c0d25558f226374300d870a0db0019404753f17a0559367fa8c58622118e3960c00c941870c6000186ce8037c21f3d3719fe02d57f43d618c0db3cf4ac65bf53c7f4f1ed8e861e0dd3caa5ff6c6e8f92aa99b5d61b6d8e86e3995dd98e6c1a2ade0db01e6d5971ab2c1e3d1fe02cb6ea45fcac07bf5f954b0bc50d31965f862bdddb5ddcc089c4a632c6f4d9b93f30182271200461eb37395380d1bacb0720ab0671d2ef553d00ac3f552b4fc1f5587cf0375baa98e9b6db54cb00)).1
private def s250 : State := .scan 2137151709 4189399680 127 3
private def z250 : Certificate := (decode 4096 (inflate 91 0x622ac3c880ec71dc2c10c7969864407638ed16d4299fc1b6b2da642c6f0f82ac2299b96d32c4560c00e636c58002809e80daa0d23b6e6bccc68f9560880ee80e63e955c1a2b1907c00c28755eb156008766bccde82d96567a560dd2b022b493486f2b5acb7a1)).1
private def s251 : State := .scan 3523412277 6835336320 67 3
private def z251 : Certificate := (decode 4096 (inflate 117 0x63dff01f002e09e83a583dff8dbd91eba3a0755425a5750c64c31e2d462ae9c182ac23206feb1ad65803066f0c033aab7f056786031f4ee7b47b028239a9f0e30a180707e05780d4b60a3721055907dbb1c6062e453931fed592bba20e8ab3ae410b106868c37965ac8f6190476d063400de30f2eab8330dab2e2b41c611918754b7a1)).1
private def s252 : State := .scan 57760857 110247360 37 4
private def z252 : Certificate := (decode 4096 (inflate 176 0x1d7de0633c1bc072d6f0622ade9b2b5cf8f5e45802bc0c3c2281806b85780f989e0c0de90c15a175838c232300f0622ac3855a5407f5d8022945559767e18fa5b15e377bf038dbd601be5c58300336e1892ca98163635acb139a996dab2e8250c1ed5dd8bd776f95d1559cd0c3e96067406d65b4c85c3a33169a0c18d1f2ac20db968367761078a498c28dbc5a936f7a1cc24def88c7e5c569244225319645018f582471800692aaf58ab834358cf52de850d30a4e4e221892c85611a0f4855833ae20dadc7)).1
private def s253 : State := .scan 887416803 1681272240 43 4
private def z253 : Certificate := (decode 4096 (inflate 113 0x367830c2bc18518c34e0c06d8e868dc4ac468a71806e8f83065c60d77c78b06170a0c063c30af2c45883065c60d77c090d1b7bcd9598b1ba3e0d3b7b71d0c1e838c18c1bdfab00d1b893de07bf97a018607552fb3f0a8d51dc53fd5c7e04860044c63673353a1c6787ab00c7a56dde3a00d17b95833ae20dad4088b6dab92)).1
private def s254 : State := .scan 1517535243 2820494960 31 4
private def z254 : Certificate := (decode 4096 (inflate 190 0x2e08d31d0d1b1ba19e6c03cbaa6cb0b71ed8e8c0c1bc3d071864cc29e80abd5fb206006ce6001d15580fddabd773083b01bcaf43d762218a0159eeee8c4422400f74601e552b0630b04303025328a18183390558cebbab9d8057b1e2c27d77060ce415860c9cbecf535ec78c0cffc480f4b10feda4d693465a20c09dcf460c15ec78ac6777462203755835df042c418c60cd88de42ac57eda170e89c481f1e2c19e433c186898d6248d06263db39622c0fb496f0e597041e2328a1eb1756e0650af4b08fe19060089c7caa56065013d68580628167)).1
private def s255 : State := .scan 1517535243 2820494960 19 4
private def z255 : Certificate := (decode 4096 (inflate 116 0x3a78187b94bc06ebd32d3a1c615ecb9a6eeafd46701b63a1a363743588b9ea881e35678378f6045692440f4e69f99d6f038c01832ed754157dcc633e01eee60af21c615e0dd0c1e90b62cce33c0c31d0e30af066d8307a55cdf3b636239d18648f34e99e7467a13753a1d118f9857bdf564360f526183e3c614f2a9581e5bca95b40)).1
private def s256 : State := .scan 71135120889 141116620800 191 2
private def z256 : Certificate := (decode 4096 (inflate 101 0x3bb4532eb527bde7bc98737a42be27bde7b0e8946ff6fe1fb75003099d6bad1f8215c234fca6a22de19200c31928215cf7418a773db06061870dbb3dd04318be76e60f4682163b9ed0647f771bce4ee607a82c83c20f9b95819ed1ecdd0060a600dab1e300c270336a96066d530bac7b08)).1
private def s257 : State := .power 2294681319 4409894400 43 1 2
private def z257 : Certificate := (decode 4096 (inflate 109 0x1613787a8ebb3eb6dbd0b30d54b6b7ac37a98009e7261d188854245069d80f5909559a3a20c95cc317cedcf9e313ed580e2fa7d5159375863a1d0063fee6bcd1a8ab7a430556a1def3d6341b518a9a44e5797e521defc0bf6d65a3d86410bedf5d832b572888186f369045e0ecf8f20c31388f954c63d866ecdebb)).1
private def s258 : State := .scan 2294681319 4409894400 59 3
private def z258 : Certificate := (decode 4096 (inflate 133 0x171b0cf3785644e0fdd01d8e3a3dbe18b2c068878b518a03c3e0abdcf9e18d7386dc8c29e9b2ac575d618328710c43d66e5673f780d1018f9432edefaac1f2555c2a21e2d401b41055f67cf6c6a952641381bc155c2fdb4a287108ab7a6cb3b71e2846146ba9591f433de54b033af1e152c9c47f6d49f8cd8e818e46807ac558f03019e0ab0f6d63781b0552f72ac79403033cb787)).1
private def s259 : State := .scan 2294681319 4409894400 29 3
private def z259 : Certificate := (decode 4096 (inflate 143 0x3c5070a0db0cf01ea5b05793e1ba3c1ae01801836c30f43e12b44fb7579f86303c31b347c297f042cb7d761e3cbe07863619e28c5a5f3b0c6c6a13024117f2434301837df1827f5dce4c13ace4ee61f13060fef209c8c2d189579df1e8c31fe6670ac6ceb393b980051bc184add3fb6b6e6bcd1afa428c28d754aad4f1b338e6a0c18443c46060a35d505572bf640cff81832ea9b64c3115b42ae8b0572f318fd9)).1
private def s260 : State := .scan 89692108947 176395776000 67 2
private def z260 : Certificate := (decode 4096 (inflate 103 0x490f4af3dd99df0d836e2496db8a02e5a2968c1bd2a84af51f5daf41a5710ff00279c987462215018a3cabaa3aafd77613c42e5399fccce1419efc15f1758bc1fba03b1b183d2182ae83fb20c78b518a9a1870d044053c6130a84a60cde952ae2f4a8c030df372c542536c558627d692c33e1904)).1
private def s261 : State := .scan 2893293837 5512368000 47 3
private def z261 : Certificate := (decode 4096 (inflate 115 0x534315330d38c0606037aae137bdc50d404037959624787862874f54a92c79b3d27e314f0f078f18e30720ab31d746eab11e30637b07830c28dc87c8780c1bc3d9f022c3c22c06a01829d0aa9958307a59d70b0cfc0d7c3d6b2bbbd76063db1eaa587b18c3cadbc2c018636a958307a5bd5c0c7b63d54b0f6379ee8ab033af4b787)).1
private def s262 : State := .scan 83905521273 160042417600 31 3
private def z262 : Certificate := (decode 4096 (inflate 109 0x1e0cbbc3c18780cdbc1b6f4855edf3b0f1e2e060bb80f5d37958eeee8a032874755bcebb138903e185733bba5b526183e045c4faec194b63518c0636db7a6caca6c364b015e67c1943a3ab05fb6060c3451acbaacc75d8744c63ba2b06720b03048a0d1692c0da13fb9b79560fb495a711f2c47cc7685819d7b1e)).1
private def s263 : State := .scan 3092831343 5879859200 47 3
private def z263 : Certificate := (decode 4096 (inflate 86 0x24735a3afaddbe948324b0f581818745580c2f4b08fa7a06b1700dd5e8f6eaf366e7464481f1e2dfaba074a77c9e37b07c961eab030f4ac617555a80833ddb156008e8606f57064956787335363e636dd71031cb4965063d779553d403047fcb69)).1
private def s264 : State := .power 99768753 183745600 31 1 3
private def z264 : Certificate := (decode 4096 (inflate 145 0xf1bd81a151aea970bebb0c01a661830f0556937bc460d3bc91d29c068dc4ad66790c8d8dfd898c70c5ef546e1def300dd576c5581a9a181bd5c1aef80232d6561e3c5c1350c54cbe9f5de6c31692bb1ddcc3a4c7e00588347caa56cbab1e2839cdff8dbd91b057b37822a29e7878d6e25318547e6e5d4faecf283b230d9f3b0f4856d6e019e9656e18dec1e0c30a3720b0d7d58783c8958907618f954ac79c82ac7d57)).1
private def s265 : State := .scan 99768753 183745600 29 4
private def z265 : Certificate := (decode 4096 (inflate 149 0xf0fb6d8e86d9a0c060d70af7beb73eb6d96f53b74dce8303035c1127a9582eee61c6c6f5769d761d692ce41671a61c2b1b3ace4ee61f13060c60379b4255ad7e631d0030de596254682235f6b7460c221e233cd956abaed5aa549907a5d9667787b8ac3ce8cdab1e2e27d7606c13c234c303c8558f3d09587f0037a022806884a68c581831ad65b6a998f00606bbe00bd2c0307b552c428c36733079bcf5aa961e745678f4cb00)).1
private def s266 : State := .scan 1895606307 3500353680 29 4
private def z266 : Certificate := (decode 4096 (inflate 155 0x7862bc3c6acf06f060f66ea1e9b9d18f03030cf6519fc422bee59e7e77480618f4295a0d4b2711cbaade6f788d25860f801853cde82ac228009d438c386b8a1a80875bc055806d3961ef5792c0d5678a21e06110c45acbcdf5d862773d184674f373f53a1d138900230f59baa68307a964cdf37ca8f65c808cc1a773d1bc8556137bdc50d1b8970d5730941877459e0aac0d4d83da186033d2b280561806dbcabcbac5c280d5d15bd57035013d46)).1
private def s267 : State := .power 5250987 9187280 19 1 4
private def z267 : Certificate := (decode 4096 (inflate 145 0x1e0f3d52ebb07879561e5bd5c197d1e18f05a57837ac45af541860f060af4d196000c19f0056d074a0c30a1e02b060a1d54adefab22128a31f69c0ca181ad6c5a0e941953431ef5993a930c0f03664fcc0c08c3d4c2bdc848d80cf80159eb3732bb996f52b0f53cf173a35c2bcf21e0df2590ac2dd0730b8502bd2cb7d7739183057a5837eb1573086d00ae977760c606f2b58ae2868d8df7456e3964f6b07e961f4ab)).1
private def s268 : State := .scan 3502408329 6614841600 31 3
private def z268 : Certificate := (decode 4096 (inflate 126 0xe9e185c50172d14b6e7188bd6a46de90c25782fc7a3c3cf031b3ec80cd88c57b2e3b539e61878510319330a7a54e49f8cd8e874f5487b1e33a7a42ab23fb07863965fb6b2d0670e0ab00fea479498fc00c94e635f6c35492c0da13f19e39ef0158182f4cd70379bd2159cea1d131bc3d5663c60f20c6303518cc31ad9eeb856063dd563de0c8d8d402ca3c7b0c)).1
private def s269 : State := .scan 3743953731 7055831040 37 3
private def z269 : Certificate := (decode 4096 (inflate 97 0x7970a181e552b95ddcde3de4e2350949ea0ad29f98d86cfaa0329125953927ef08b740aa5777aec3c7bab518dd41184e86f0f66065de1ea01818eaa663db24563c4398d4641c2e31d0861580fdec0d7c3d6b2bbbd761e9c0deae78a22a9592559f54b00c1ed54b0f07b54cad40)).1
private def s270 : State := .scan 120772701 220494720 29 4
private def z270 : Certificate := (decode 4096 (inflate 125 0x75e1bc7818d39c32d079acec03863b5380728a1e5d736e838c0c3e57bc15e35dcc5258f0f5ae7e370e89c481f1e2dfaa73526183e3c5df54cdb7a12b1e20f52c99853d2a58dbb0863e8400b11603519060d77c0901a51bd5e8aac0c5acceed7033c003060d9cac377759645455831ac5119c5a4b75c47aac0c7818ba9583171b7a80587baa958375baa95940)).1
private def s271 : State := .scan 5250987 9187280 23 5
private def z271 : Certificate := (decode 4096 (inflate 113 0x1e561e3e51285c883d035be7e0f7f0c5a7249e830c50eb787adeae063c0c5d4ad752de02c76aa3cf03361c1d8d2580b36bb190c5a4b8be76515583092add57455847eaabc0cb827522a3abcbe763d2acf4acfc4ea45475797ced81cc518b4be760c5c6dea0161ef0159b783cb1753795b78f93dd557a61b7956067b3d4b255)).1
private def s272 : State := .scan 5250987 9187280 11 5
private def z272 : Certificate := (decode 4096 (inflate 162 0x288f532f52e1540f41c60c15e0dd02e00c1be4b21775d43193019e366838506d86780f3d6085d07bb9872cc1450300d70af01f2e2c07bc6015e0dd02ef97202281806b85780fd62ae0d1560a3cf8bf5d83caa560c3d52b0840bed647f8031d77518dd00d54ef187836c74346c62bd9b95d9ebbfc31d18783780c1aef2aa96832f479be5c74a099d78f0300c18c1b6f55ce7cc07c1832e306bbe04b1a0c740c063c30ed8b0fe1e98c7a82acd8f462c1ed663e7ea65f340)).1
private def s273 : State := .scan 4888668897 9004059200 23 4
private def z273 : Certificate := (decode 4096 (inflate 96 0xb807832ef0f06ead01558df6c06d9af0f3c172d7586c7433c5cf0f61b0cf0f3c3a01bc1ebd2b0607b3d2b7beab0f6cd1e06a43d4ae677731a73a056a3f6dd02aa050d404037959622c46e1d692dfaaa0c3a2aae37af560f70c83018051aea59b54ad6b3030e62dbae2f4b787)).1
private def s274 : State := .power 2187 3280 7 6 5
private def z274 : Certificate := (decode 4096 (inflate 122 0x1e6cf38bb9bc7b60bbc0d455583c3cab0f2deae007b23d761e5580dacf52c3de02c00f2dd54c75530daa9580166f67818306aa8b7730e1ac781aad1e761ba79618c0db6578faafbc0c2860c30c1f0034d3a37121bc3da93f18032452580b75ef7f8f9553d0361d2f2b6c55bdf6d248f9551aeaab81d574555cd0c17a561e95785aa958783d752ca02ab)).1
private def s275 : State := .power 2187 3280 7 3 5
private def z275 : Certificate := (decode 4096 (inflate 102 0x2fc7baf35a3d69bba4185b3987a8374f0f079af5601866d52de1d36c38bbd4f1418fd5531f2c023ea17a565acacf52db54b000630f6ab535e98c0c7b6f2acf4ad75d1d5a7e59b3cf4cbd4bc0de674643a3a79752b060f75537a42ab179d8ce8f838c1bc1861805cf2a625993eaa5c3dcdeab)).1
private def s276 : State := .scan 1717260831 3383385600 97 2
private def z276 : Certificate := (decode 4096 (inflate 114 0x30c0a21e39fcd0f3c227ed836e2480c181be6f082c2bddd3c306f647ae8ef4a70061bc3e12d1ba9bf9080181ef9b61e7b78f6c0780f2c03d70e42d4a19ff8b518a9a50cdf7c7053d8120fee6bcdee82acc3181ab69982efb79e03d46821820fc0af07a6cac6f032c8c7fad1358b033a3c3cf0a8c08c12ba2ab18031aaa6eb904)).1
private def s277 : State := .power 90382149 169169280 19 1 2
private def z277 : Certificate := (decode 4096 (inflate 124 0xf0c0c2e14644807183dc5c7c53a0865d4b067c320889ac065df84b9ca620039a5ff393bdc80e36069c982dac09e446a1208b862c7fcd1c2e858d304363218a680030c38550e16c0004fbaede90c27f4ba33cfde1c28750e37429e67a0fe30349217790642a28189cefa4d06b9ca6200307cba09272b9969ef01844fdb06dc4924b2182b607fe83ec30b1ea)).1
private def s278 : State := .scan 90382149 169169280 23 3
private def z278 : Certificate := (decode 4096 (inflate 119 0x3ccf1ad85fdb6f9b95c43fd4584abd4fcc67860f060b9702bc1e87c15ed3f781857a5a2faef7d535cd60063dadbc2203790acdbc786f4d95667f43ccf1bebd2e83fe8afbc0f7cdb0f3dbc7b603c07bc182ab5dfa97833ec3541eb850f215723fd033cc6010f867df503756b8400ac6f1ec09063c88f54cd51030f5de55330f6eeb36f06db3ba)).1
private def s279 : State := .scan 136667817 264499200 31 2
private def z279 : Certificate := (decode 4096 (inflate 117 0x1705ce4711d1c630910e14b2794c83634011d01cc00c06a441a78601845e5733004e8015a97a0019ed9ac1c198a83f2c0600c1d0be11a914d27115a5862598df741665fa56037a23cb03c2895100decf1fb55b4f1981aff68f3905e5b8c75678b9d3d01559ddba9bab0c0c3672b18f318087ab215532b19d79548018578f5333cdadc7)).1
private def s280 : State := .scan 3143359791 6094502400 37 2
private def z280 : Certificate := (decode 4096 (inflate 123 0x1d07a499d6bad07cac6e5983895d10d1019b56f9083e07fa8f141d425399fcf4219043865860cfceec20ecf821e4fced77f210180faeb59e3d82170bebb030c5c2e74644a623d9b98a9cc060af4ae8777639e2e089f0d5e0f6eaf5c75fed1ef4268a706183553853b318043a79ef035703dba8759e39ef0159e39e75c2b06d8f554c31fca3c7a9587b1e)).1
private def s281 : State := .scan 5942079 11020800 29 3
private def z281 : Certificate := (decode 4096 (inflate 110 0x1bdffd3c78b8df5df175d685cf6e8c5b96ef2cb12d04155c6ff65be3316a3ae7c080a9a62d666b03cd81646f03cf0f1bdeed2eeeab42ebc3787bd71866b263a8c8bea1e5d633c3959e35b18b8dbd402ca3c6f0f63a32a81e3cddd5cdf3b19d070ab498ab1a6ab40563e04f0f1ea561e5158e9bc398d9e7b6a998f75c)).1
private def s282 : State := .scan 2145090519 3989529600 23 3
private def z282 : Certificate := (decode 4096 (inflate 182 0x2e18e5e9581f3b5507860914e6ffc60c7be0864cb0780728a1c406f2a5693f651bacb003067952b09edd40446506146f0556237bdc50d1b1bc3d56061eaf66e8377559e12dde30c7b372e37d763099e7656015ecb8cd4e604465143d62eadc633c6010e9ea2588f14e0cbbc3d8279f64b03030d54b28c3cb9eae063d37a42ab779d83ccd70b8ffb9af346a2ade90c155a87e6662450bb42b1be763006183552b18fb28caa614ad06d5c5b2ec8b3278628c8b01a8c66ac62d874772e3d1e7879d70ac2f5d83ccd462c0cdad69)).1
private def s283 : State := .power 312741 551040 19 2 3
private def z283 : Certificate := (decode 4096 (inflate 154 0x3f1350cde16f571e0c18c78a01581ebbed7ac6111941851b90784fe1718035acb06030d54c2edefafabac6a5597edb70c49643056c5d479601e5ad02861bd5fb5a660d9d16ee63c0557852b1f4c2863d2c3c09e3dc800d25abb86cc81460c221156f485659f301822712988f63c5e4faec62bc3c55390801bc855613aeb1879b3adbdf0c5ef57f627c3558c51f61aa430ac3c7bca961e0478dd1e3d70a7b02cf3de1cc558031e999462b0f5d557)).1
private def s284 : State := .power 312741 551040 23 2 3
private def z284 : Certificate := (decode 4096 (inflate 100 0x8c9818707b42ad6fb63c3dd54d97bd4cde1e79b3caa9377379567a5587ae03c3d2ac4fa9a05551e1889ddb7efdaec528af97bd4ccd7dc0b3c7b0c6dbba2806a03cddccd71b1d54ad4f9daa347c73c5ceaa5727cec7b6a95b714564f307879bc325ee6fd3354ac4f5d8f0de66a018dbd57)).1
private def s285 : State := .scan 312741 551040 19 4
private def z285 : Certificate := (decode 4096 (inflate 142 0x12fc18d6de28c894c6591492cd9568baeb02750e89f0d5643aecea1c61c3306821894d00ac188f98dbd2155bbcec3ce7e7656015ec78cb4e63a0507069de48ae87ea19d796461b3ed8ab41d7730f367c00b03030d54b28c3cba9581b6db563c7d77305fa7d773bddaee61bd4ac7c0c31861138fc0136ee94c955c9f3b3d4ac663781ac0af0f9d8cebc7baa958f74dd713caa581bcf67a6f1e9bcb33db6dad40)).1
private def s286 : State := .power 4065633 7202880 19 1 3
private def z286 : Certificate := (decode 4096 (inflate 109 0x3363a0639148fc32a6560c19d56a7f43c51e3dbd87b86cf8026226f52d7619ff883b7aaed1b32021b1d8fc30b4df5d8dd07dafc0f35a0146baa54ab59d766b3ba46b17b6e3187bb5f81e3cdab1e2e27d77c594186ce66033d9eb2e51f507a994dd59e18ebe8f6eebbf020c3cf173af6eecc0db79676c58b9e02ab)).1
private def s287 : State := .power 1004211351 1873536000 23 1 2
private def z287 : Certificate := (decode 4096 (inflate 150 0xe8c88819e2e787aad8edd5eb9d0283c5f383d3673dd6c30db9702bc1e87c15ed3f634c6597ec450208576bbb98e8cacfc23a1818baa6caf67eca3759f837a54b5b70300d330c187213c3795bd2f1e60f5c2808d4b698f59bab29f19d841fba03a3c156f9f3018c193d186f1867a82b8acc8caa7210180fabde6cae67edb0544a8805ce9e952c6dd6d89c481f1e2dfa8628fb0d5390836ac78b03363a1d3d44b5965c6d58f15c1ebb)).1
private def s288 : State := .scan 1004211351 1873536000 29 3
private def z288 : Certificate := (decode 4096 (inflate 105 0x3c9d866eeab1ba0fb9ed836e2496db8a02e5a2600de1f8955803a23c7ba1a45068b49606d0b320e0f3a1bc3ddb8c9c0c51f002ca32a94559f64ac31adbc5cf0f5818c19438870bd2ab79e30f0c6184465061c316bd4309d48a4b015d9f5b75678b9d3d0f76d743129d02ac60f67bab783f279b54b355)).1
private def s289 : State := .scan 52853229 93676800 23 4
private def z289 : Certificate := (decode 4096 (inflate 89 0x39e18e20c780aadaeddf2bd4ad0b61cef62379b2eedc0caa74200bb77660f4cd7555e2f1f2caf9daea580dd67dbbe8f0c1ee6ae3d0c7a6ce30f2eba2aac3c79763795745561eead8167c00b0be765828056c296000de56ba96eac6f00cf4b31ed4d7b53)).1
private def s290 : State := .scan 13054747563 24356755200 23 3
private def z290 : Certificate := (decode 4096 (inflate 114 0x2e30cb818ebc3c19d606790af3b6cfb231d1952c9c464c6f971ba9c18d146a50f59ba26b0c61e43a27120f485573094187745833ca971db7ba1a17cedcf9e313ed5e16105700d3ea8061bab41fe83f37cec63630f1eeaa56f05594c06518ac3c783187a5643f53a05b5f3b5c6cfc15a156b76ea02a6987bade1eab8bbd4ad69)).1
private def s291 : State := .scan 687091977 1217837760 17 4
private def z291 : Certificate := (decode 4096 (inflate 92 0x1b78f0f14f1e2cac3a4c7e005892b7a42ac0f9d8070dd15a4b7872de1d375f18b85190e6307b7eadbc33d58f031cce8aae67b7501130c5a4acef5d830cf015ba027522a3abcbe760c30dad402b03cb75c31ceae01ea01585ebbe459d1e552b42d9e5b6a9bcb75c)).1
private def s292 : State := .power 24057 39360 13 3 4
private def z292 : Certificate := (decode 4096 (inflate 84 0xdec7a560f2c0f67ab433c32e3630f1e28606518ad40a9a1dea9e79b186114c13787b022f76037798a00e17685806183552c1bf58b741c2e534070d04c060af519183dc3166f0b08c49554baf023c31443c5c2d8aca2aacbe87752b1f4ab)).1
private def s293 : State := .power 24057 39360 13 1 4
private def z293 : Certificate := (decode 4096 (inflate 109 0x4fbdb80607d2f9d9ea5b6a9651e78b8078f6c7dd2addd983d336f0ac3dd70cc0756bac67a059b7836c7430336f4776dd430c386c5e0fdd019ea0af8bac1e1729ccc2cf5ca855b735ac91c6615bf5831e4305704fcc7a72df618e8c0c6f2cb59e5c961fca03e3d79ad635acb0336f1e1e75c2b518ce7e1f958deab)).1
private def s294 : State := .power 24057 39360 17 2 4
private def z294 : Certificate := (decode 4096 (inflate 89 0x75e0c5c2bd58d04cf0159801835569bb9bcb3a2b3f5ecc379851e781831a8eac600dd585f3b3d530cf2dd71300d7033e00660650e21e233c155a2f6ea6d9f61aa72106d58f347a75bd396774983d8dd3c3ca034fbc5637d1566cc0c379bcb33d2b1bcab)).1
private def s295 : State := .power 994203639 1874959520 23 1 2
private def z295 : Certificate := (decode 4096 (inflate 159 0x3c578197030d8716a6c5800c0b115c6741004a7330bfdaada33f303024539bf8c51f043041f80c38fc78adfdcd6b15600b2c4ac4569242c63ba2b49340c018d570dbb43bbaac309a80e2f0a88e50c1714372faf3cd778e71c68941a5b2f40302466060e1a0927409fd770a8ef4a710afe4e6e7208bf921a1886c440f2ac4ae41f8f47c9217f6dbe6e571091bd61079cb0f6b6f0031e3c5a8c501e03ca87062fc315ec78c14230a7a02b0066bd59a7c96eddebb)).1
private def s296 : State := .power 994203639 1874959520 31 1 2
private def z296 : Certificate := (decode 4096 (inflate 111 0x32c16194c1a773d1bca9f13f834ef2486d62b43e76a26441f0c2d33ddddd01d8e3b3ebc8607b082f13ddd35965fb10f5822f6b0039dfffa12e2b85fbd541e01d3d6f78a0f4f2e2b05ddd8ef24ec3d215b5b8c11899860c39055a8f995fed1e720b0838c18d1f86278783cb03de072330d9cc6c367c00c6d58f15c1ebb)).1
private def s297 : State := .scan 994203639 1874959520 37 3
private def z297 : Certificate := (decode 4096 (inflate 104 0x1b3ec9290c4a4192587ac2dc0c18a7a06ab1e1821b72e030e3e558215c6fd478512a201bd9e07aea952ac675d1868a35ac74599031ccadb1580fd49eeac3c1e589f6ee630f2fa3ca315806181bd5e1d7a660f4b29e81aac78674181a217a56baaafbe3dd15610b61c7e00983d8c57b552b03cb367)).1
private def s298 : State := .power 3440151 6107360 17 2 3
private def z298 : Certificate := (decode 4096 (inflate 146 0x1ae741835c75c37504c70d60af0306f079be3ce377379e0c63c0c5c7101bab91edd43ade42ae0f9d80619704d43037ab80ebb5ed03f6bac38fc0a38181bd54ad6b2caf4fc063d327196085c7431ef3ae5b7de233c857f9f3180ebef03ddfb6b6882ae73e3ca65ce1b1d8fcdcb69f5d8c5183cb03cd81646f0f66e5753bb982bc3c55390807bc855613aed0a34c303c85994b63518cc063db79561e66baa6cf1c7b8dd557)).1
private def s299 : State := .scan 79123473 146576640 29 3
private def z299 : Certificate := (decode 4096 (inflate 115 0x1d1e0cb4a328710f119e0aad17eda2d39186fd616ea8c00ccf0a2544037b3c0f5df2e2b19ddd290c4a4192587abdbe7631e61e6cf862eddd9831b1d7b785987bde6f0f5f702cf8626ddd9892acc3d462c0c27522a3abcbe763dd59e2e787af7b77dc0fb9ab8f4618d8ebdbc2dbc0861e3d4ac3d752ceb856063d57a9e19b5aa755)).1
private def s300 : State := .scan 1819839879 3377370080 29 3
private def z300 : Certificate := (decode 4096 (inflate 113 0x1b346de16707de596b32580f29dedd463c38bcf6f418c0c146baa0aae57fb27352dfacadd7db0d507aef8f286b0c69142ed0ac6f9db5018b49717cecb807a8ec57b985d9ee630f0613a87648fd586f60aa656a015878309d6815edf3b0c6b67973c3d77e071c1a534631562614558b9d54b177c311fc8552cd8c79752cf0b55)).1
private def s301 : State := .scan 3440151 6107360 23 4
private def z301 : Certificate := (decode 4096 (inflate 93 0xf0f06180de58f6e8c581f9bd770bd7da2407a56de16063067fe72633d4155aafdb0630712b11a29d60ea958f61e1844c31ef6df7ac8de55d15561e3db795745560fcac3e5600db6d537961ea8f1ebbcabe57aa6eacf36a96daa60679edaa675e3d4ad512ad4d7b53)).1
private def s302 : State := .power 44721963 79831920 23 1 3
private def z302 : Certificate := (decode 4096 (inflate 99 0x584f06306066eeac036bdbd57ee01a621830f7d56e0e8833ff39bfe83946fd4e011e7bec960f0630651d62e061cef62379b2eedd510c3ce743787bb798c75eee8b07b1e3d8c28f0f502a65bae18f1c674783c7b5b780f63c5bf50f5c29e1844e3f003d56000de558c6eeabed515bd57)).1
private def s303 : State := .scan 13371866937 24918028800 29 3
private def z303 : Certificate := (decode 4096 (inflate 90 0x6de180336f9b95c43fc009e46b87095a17f6c0ca1c43851f97160bebbb79857a5777aec601b6babd763177db1560fdc0f6188f1e062773d1bca9f1667057a807eac00e0edeabb5f52f1ad9ef0e7aa0c95661e87ac030de558f0191f2bb3d763063f968155)).1
private def s304 : State := .power 264627 436240 13 3 4
private def z304 : Certificate := (decode 4096 (inflate 146 0x1e3c30bac3d402b0619f854db3c0cf089c480118b1160bebb1e4440cf781add1f07a964cdf1e2b09fbc180c5e7deeb777ca1ec78e47ea65bae1831c18d7abd3e760c33e009e56de1596006b8d8707cad1d56c3aeb0252317555e51532b07b7eabc157aa65673bbb9d2292c05bb5d61b6fb2808e81a81532dd70c6ea9e1818d25552b0be767a96317685f76ee0552ff61e06755331ef0158b9d7a5b6a961ea8f3d2b5d557)).1
private def s305 : State := .scan 264627 436240 13 5
private def z305 : Certificate := (decode 4096 (inflate 145 0x1f678c53c3c3787b02cf066c20fdd01d1e0ab7cf81a632cbf0c57b042f97d77068546a92c79530e2c3d822cdddf2c023f051d034ced8b067cdccebcb5999eaf800379627d6db54de595e1e518787bd54accf5df2202de5ba3cf4ad7555c3e9b67aa960de3c3cdb6d52db54ccf00c3d6aa8060f959ebb00af4b6d52c57dea5727aec0c7b6ad5506db6a98dab55418619e3d2b13d76067b3d4ac6f0f3d4b6d52c50136d5)).1
private def s306 : State := .power 718991559 1344537600 23 1 2
private def z306 : Certificate := (decode 4096 (inflate 149 0xf08a061e0deb59d2b1cd83dff8dbd91eb98c3d9741148fe76b8d8799fee680168b52ef1e860c52641fd633d608572bbba78c39dec46f365ddbb973b0f43ef2c1bbb19eb2e69bb98cf38c983edb78fcb8c796875cb815e0301e1f055c07dba9b60af2c003afbc0f7cd1ebaa6cad17ed8194388621eb372fa7d763143a7a887807e9982ef971653ebb030c5c35bb000ebf2a5613f53319d8f618563019d78f7aa961ec6f9715d1ebb)).1
private def s307 : State := .scan 718991559 1344537600 29 3
private def z307 : Certificate := (decode 4096 (inflate 153 0x16f61c35828de0ab1bd0696cbd00c0919825338a13024c03c8fb69800e250a28008881a714990536a0c0884623747c4cc956c23ffb07ae141ca287101bca95693c6030c7391831a3f0250d626307b42b5be7637818f6c7aa9606eac633db8e63ed07ade3755e5d60614342e4539bfc57df046ed6079ab9dd2358ab49e3031838970d56c3c7af2c8c367d532eab41d76752292c0577e040a0c1863ae159e35ba0159e7d92c0cdbcac679e53d46)).1
private def s308 : State := .power 37841661 67226880 23 1 3
private def z308 : Certificate := (decode 4096 (inflate 92 0x3a3e6307b42ffb663a2add54b171ffe737f18a3e01bb5bbb9828f834ef2459f55bdbce5c60f6eeac018635eae07ec86f5701c958166ad9e2d25f5f3b1e0c15e95c5ebb1847cc6c7aa961ef0fab031ea594f2a9bd570f3c6b7540f51d56d7d4bc18fe5b498dbd57)).1
private def s309 : State := .scan 37841661 67226880 19 4
private def z309 : Certificate := (decode 4096 (inflate 96 0xb9d181818a3c1ae367c08b7d80c3c3937f0c5a6e3e50f37a42ab779db668c8de81a93f18032452580b75ef7f8f9550c7bd633e00860c0c51e0d7033e048bea1e2ad80479e066de92aa99e7bd095baaaf61bd4ac7c00319eae377379567a66b8063e533af1ea567a96dad40)).1
private def s310 : State := .scan 6395240709 11428569600 19 4
private def z310 : Certificate := (decode 4096 (inflate 105 0x37558f0c0c61e0dd1f060f35a7e63061be5c72a09bc7ae141c2a0f526181e42beb7063c916cbac20e30b42ac7b1e2e0f9dae74f3c2203147c30d74e0c792761e90adaddbec1f0d5942bd2c1edac5607cec3c18a7ad66747c1e6b3ba449642ab29e3d1831bbb3caa589162ed0be3eb6daa6f2db3cb75c)).1
private def s311 : State := .power 2910897 4801920 13 1 4
private def z311 : Certificate := (decode 4096 (inflate 125 0x1443c3cdb75c40379ea56079bcb0f5b399d3eab1eb9830c61e0dd074759f811e78a21e2e0063db1d0c0c92c3d66c61e6bd583d5ecdd1fc84df650c3c3030e2d45614fcc60c0cddd5806d7b7aafaf563ccf0c6b0ea00cf06f01d02ea82ab88ef730af0f4bcb718dbd510f6059e188c4ce1bc758d060f52f72ac19c72d76032efb0df4786790e607a59dd158deab)).1
private def s312 : State := .scan 7908907149 14790832000 29 3
private def z312 : Certificate := (decode 4096 (inflate 106 0x1e78a218de47e76b8e6b3b00af63c584faec0618d7ad2dc608b515bbcc0f1eead462b0c6b67bae158797d2a965dfac58a3f49a2dfb227f4289c7e008cd3e48ac3c780c06f5749e320d532f7a8f7561e532c468a7418c606a336fa906a9959e35ba3b7ad65885c662d475cf6c675c2b19d01535e9653d46)).1
private def s313 : State := .power 416258271 739541600 19 1 3
private def z313 : Certificate := (decode 4096 (inflate 176 0x78f4ac788a6098ebdcfc29875c4ad06786392aaff6d9aed58611485c6267975a5b80707b430c067a560f57b1e2bb79dae367862375960060cf2a5cdbb970b61d1d6fdb9001a80615ee41561e0c33e185973a0c3cf173a19ee57774f2bd696cd066747600dd563d9b95c9ebb0db3fc32401ddafdc4e10c325082b9869f82de597ec0f86410aef77731a21e2d46280f0f82af73e3ca1c43c46782ab45fa97854b27110c49654ab19f318d1bacb003067952b09edd404d6761e81aac0d17d7ab0f7e95e76df4ab)).1
private def s314 : State := .power 416258271 739541600 23 1 3
private def z314 : Certificate := (decode 4096 (inflate 105 0x7419e01830b4969bebb0f5b62631c31929d22851851b7772d759f0c2db1d0c1894d19f6eee747cab6740318f4aba2ab2a33bffe9e5c560bbbbe47bab0f07bc157b7cec7b91de958c36cee91818bc986ce5737aecf4ac8318fa1003b5631d7da3abcbe763c0635eaf4f9d8c1afab2aad1563debdbd57)).1
private def s315 : State := .scan 416258271 739541600 17 4
private def z315 : Certificate := (decode 4096 (inflate 126 0x1e7970a1b668307830c2bd8f1fa82633c182283d2fb7d77398d30c0f0f56b3dba809acec7b0254d06786392aaff6ab63b7579608dcf740ab15f3221119450ec45663bba47358b5b1580699d1d563d8f1591ebbe2de63528b11fa9d508c4cf2eae07ec83129064961eb0b7030629e81aaf486fa2ab782b31f8f878061babc3e767a96019534f3cdaa5b6a9bcb75c)).1
private def s316 : State := .scan 5411357523 9666865200 19 4
private def z316 : Certificate := (decode 4096 (inflate 105 0x30a9965c60618b8578783048e4aaa5f67c30c30cbaa54ab4bedaa9068ac62670de39d29d42d16fd6107d02b38e707dadd1f6ff84763f023ed3a4d0e89c483d215d5bb7d29064961eb09ad1586d9efaaf8acfb62c0f4b17181a375960060cf2a5cdb8f6c30f405594041e36f4be3eb6daa6f2db3cb75c)).1
private def s317 : State := .scan 32019867 52824400 17 5
private def z317 : Certificate := (decode 4096 (inflate 62 0xceb367c3587455987fd83d70a0c7b0c2c9ed62e38b4e786c07eb6dacf173aa96f5703aac3c336b3d4acf52ca01eead752dd563d76baabef75bab5d4b1779e9bcf67af95ea65)).1
private def s318 : State := .power 2187 3280 11 4 5
private def z318 : Certificate := (decode 4096 (inflate 96 0x1b796e9e79b1866d571bb9872919b1e1f350cb8f0e8f8018304c6a2aac0eb0630796f01581e9bd5700061bcab3d2b5d745558f00ebda9af4b2555e3dd0eacbd2dd5b5b780cdae0f5d8f6aa58f5d010e9e55305d7455601d561e558796f01560dd0c0d77c013afa58be99eab)).1
private def s319 : State := .power 2187 3280 11 1 5
private def z319 : Certificate := (decode 4096 (inflate 79 0x11fc3f47999e0cfc146867d94baee5618948324b015590dee6f2ca32a9852b500c28f0f2dd54b3c2a6d9e5b6cb81ecf5463d57b534186db6d6a9af4b2556facde6e6a232abef52cbac57a66a998ac1b6cbac3cac3d2c964ab)).1
private def s320 : State := .power 8216559 14097440 19 1 3
private def z320 : Certificate := (decode 4096 (inflate 107 0xf3668d75b1dbb5543af6a659700635eaf4f9da1b7a591f5b6d52c3c57aef2f0f9daea56061bcde5baa9583171865c77a59781d4ab1baae623d2b13d76061baac8eddaaa3c32ef3d2d0fadb6a960fc9f3b1bc787a5589dba8d779e9e38f5e3d4b5d8a2ac06ebcf026578dea8954e0fb5baa962e67bab5d4ab)).1
private def s321 : State := .power 2187 3280 13 2 5
private def z321 : Certificate := (decode 4096 (inflate 58 0x3cb366bbcca5837d858d255b781d4ab030dd6ead752ac7a595ebb1ea9533af5d8f54f2c958f33cbac66c7461e1eeaa57a7cec3ca0158de563d2ccf2eb3d8f158ab)).1
private def s322 : State := .scan 2187 3280 7 6
private def z322 : Certificate := (decode 4096 (inflate 126 0x7f7b3c0c18c7a5703f52308a03c1ae3ae1601aef2aa1b8e5e3dacc66ef798ddf2bd2fb84ff015599df2937eab9dc3f665f4f0306f519cebb0f03f336c5596dee6f1e0dd0cf060591bc0f0cbaa54ab39f319e0fa015d3ced5fa2df4aa671fccc3f552b4fc7e1ea6d9f0a6795526ee60a35d4d17bd4cc6c6a23d4b83e76ba95aea67958de9e7b15536de67964ac55)).1
private def s323 : State := .scan 2187 3280 7 6
private def z323 : Certificate := (decode 4096 (inflate 1 0x1f)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s323.Closed := by
  have h0 :=
    checkCertificate_sound z0 s0 [] True.intro (by decide +kernel)
  have h1 :=
    checkCertificate_sound z1 s1 [] True.intro (by decide +kernel)
  have h2 :=
    checkCertificate_sound z2 s2 [s1] ⟨h1,True.intro⟩ (by decide +kernel)
  have h3 :=
    checkCertificate_sound z3 s3 [s2] ⟨h2,True.intro⟩ (by decide +kernel)
  have h4 :=
    checkCertificate_sound z4 s4 [s3] ⟨h3,True.intro⟩ (by decide +kernel)
  have h5 :=
    checkCertificate_sound z5 s5 [s4] ⟨h4,True.intro⟩ (by decide +kernel)
  have h6 :=
    checkCertificate_sound z6 s6 [s5] ⟨h5,True.intro⟩ (by decide +kernel)
  have h7 :=
    checkCertificate_sound z7 s7 [s6] ⟨h6,True.intro⟩ (by decide +kernel)
  have h8 :=
    checkCertificate_sound z8 s8 [s7] ⟨h7,True.intro⟩ (by decide +kernel)
  have h9 :=
    checkCertificate_sound z9 s9 [s8] ⟨h8,True.intro⟩ (by decide +kernel)
  have h10 :=
    checkCertificate_sound z10 s10 [s9] ⟨h9,True.intro⟩ (by decide +kernel)
  have h11 :=
    checkCertificate_sound z11 s11 [s10] ⟨h10,True.intro⟩ (by decide +kernel)
  have h12 :=
    checkCertificate_sound z12 s12 [] True.intro (by decide +kernel)
  have h13 :=
    checkCertificate_sound z13 s13 [s12] ⟨h12,True.intro⟩ (by decide +kernel)
  have h14 :=
    checkCertificate_sound z14 s14 [s13] ⟨h13,True.intro⟩ (by decide +kernel)
  have h15 :=
    checkCertificate_sound z15 s15 [s14] ⟨h14,True.intro⟩ (by decide +kernel)
  have h16 :=
    checkCertificate_sound z16 s16 [s15] ⟨h15,True.intro⟩ (by decide +kernel)
  have h17 :=
    checkCertificate_sound z17 s17 [s16] ⟨h16,True.intro⟩ (by decide +kernel)
  have h18 :=
    checkCertificate_sound z18 s18 [s17] ⟨h17,True.intro⟩ (by decide +kernel)
  have h19 :=
    checkCertificate_sound z19 s19 [] True.intro (by decide +kernel)
  have h20 :=
    checkCertificate_sound z20 s20 [s19] ⟨h19,True.intro⟩ (by decide +kernel)
  have h21 :=
    checkCertificate_sound z21 s21 [s20] ⟨h20,True.intro⟩ (by decide +kernel)
  have h22 :=
    checkCertificate_sound z22 s22 [] True.intro (by decide +kernel)
  have h23 :=
    checkCertificate_sound z23 s23 [s22] ⟨h22,True.intro⟩ (by decide +kernel)
  have h24 :=
    checkCertificate_sound z24 s24 [] True.intro (by decide +kernel)
  have h25 :=
    checkCertificate_sound z25 s25 [] True.intro (by decide +kernel)
  have h26 :=
    checkCertificate_sound z26 s26 [] True.intro (by decide +kernel)
  have h27 :=
    checkCertificate_sound z27 s27 [] True.intro (by decide +kernel)
  have h28 :=
    checkCertificate_sound z28 s28 [s27] ⟨h27,True.intro⟩ (by decide +kernel)
  have h29 :=
    checkCertificate_sound z29 s29 [s28,s26,s25,s24,s23] ⟨h28,⟨h26,⟨h25,⟨h24,⟨h23,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h30 :=
    checkCertificate_sound z30 s30 [s29,s21] ⟨h29,⟨h21,True.intro⟩⟩ (by decide +kernel)
  have h31 :=
    checkCertificate_sound z31 s31 [s30,s18] ⟨h30,⟨h18,True.intro⟩⟩ (by decide +kernel)
  have h32 :=
    checkCertificate_sound z32 s32 [s31,s11] ⟨h31,⟨h11,True.intro⟩⟩ (by decide +kernel)
  have h33 :=
    checkCertificate_sound z33 s33 [] True.intro (by decide +kernel)
  have h34 :=
    checkCertificate_sound z34 s34 [s33] ⟨h33,True.intro⟩ (by decide +kernel)
  have h35 :=
    checkCertificate_sound z35 s35 [] True.intro (by decide +kernel)
  have h36 :=
    checkCertificate_sound z36 s36 [] True.intro (by decide +kernel)
  have h37 :=
    checkCertificate_sound z37 s37 [s36,s35] ⟨h36,⟨h35,True.intro⟩⟩ (by decide +kernel)
  have h38 :=
    checkCertificate_sound z38 s38 [s37,s34] ⟨h37,⟨h34,True.intro⟩⟩ (by decide +kernel)
  have h39 :=
    checkCertificate_sound z39 s39 [] True.intro (by decide +kernel)
  have h40 :=
    checkCertificate_sound z40 s40 [s39] ⟨h39,True.intro⟩ (by decide +kernel)
  have h41 :=
    checkCertificate_sound z41 s41 [s40] ⟨h40,True.intro⟩ (by decide +kernel)
  have h42 :=
    checkCertificate_sound z42 s42 [] True.intro (by decide +kernel)
  have h43 :=
    checkCertificate_sound z43 s43 [] True.intro (by decide +kernel)
  have h44 :=
    checkCertificate_sound z44 s44 [s43,s42] ⟨h43,⟨h42,True.intro⟩⟩ (by decide +kernel)
  have h45 :=
    checkCertificate_sound z45 s45 [s44,s41] ⟨h44,⟨h41,True.intro⟩⟩ (by decide +kernel)
  have h46 :=
    checkCertificate_sound z46 s46 [] True.intro (by decide +kernel)
  have h47 :=
    checkCertificate_sound z47 s47 [s46] ⟨h46,True.intro⟩ (by decide +kernel)
  have h48 :=
    checkCertificate_sound z48 s48 [s47,s45] ⟨h47,⟨h45,True.intro⟩⟩ (by decide +kernel)
  have h49 :=
    checkCertificate_sound z49 s49 [s48,s38,s32,s0] ⟨h48,⟨h38,⟨h32,⟨h0,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h50 :=
    checkCertificate_sound z50 s50 [] True.intro (by decide +kernel)
  have h51 :=
    checkCertificate_sound z51 s51 [s50] ⟨h50,True.intro⟩ (by decide +kernel)
  have h52 :=
    checkCertificate_sound z52 s52 [] True.intro (by decide +kernel)
  have h53 :=
    checkCertificate_sound z53 s53 [] True.intro (by decide +kernel)
  have h54 :=
    checkCertificate_sound z54 s54 [] True.intro (by decide +kernel)
  have h55 :=
    checkCertificate_sound z55 s55 [s54] ⟨h54,True.intro⟩ (by decide +kernel)
  have h56 :=
    checkCertificate_sound z56 s56 [] True.intro (by decide +kernel)
  have h57 :=
    checkCertificate_sound z57 s57 [s56] ⟨h56,True.intro⟩ (by decide +kernel)
  have h58 :=
    checkCertificate_sound z58 s58 [] True.intro (by decide +kernel)
  have h59 :=
    checkCertificate_sound z59 s59 [s52,s51,s58,s57,s55,s53] ⟨h52,⟨h51,⟨h58,⟨h57,⟨h55,⟨h53,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h60 :=
    checkCertificate_sound z60 s60 [] True.intro (by decide +kernel)
  have h61 :=
    checkCertificate_sound z61 s61 [] True.intro (by decide +kernel)
  have h62 :=
    checkCertificate_sound z62 s62 [s61] ⟨h61,True.intro⟩ (by decide +kernel)
  have h63 :=
    checkCertificate_sound z63 s63 [s62] ⟨h62,True.intro⟩ (by decide +kernel)
  have h64 :=
    checkCertificate_sound z64 s64 [] True.intro (by decide +kernel)
  have h65 :=
    checkCertificate_sound z65 s65 [s64] ⟨h64,True.intro⟩ (by decide +kernel)
  have h66 :=
    checkCertificate_sound z66 s66 [s65] ⟨h65,True.intro⟩ (by decide +kernel)
  have h67 :=
    checkCertificate_sound z67 s67 [] True.intro (by decide +kernel)
  have h68 :=
    checkCertificate_sound z68 s68 [s67] ⟨h67,True.intro⟩ (by decide +kernel)
  have h69 :=
    checkCertificate_sound z69 s69 [] True.intro (by decide +kernel)
  have h70 :=
    checkCertificate_sound z70 s70 [s69] ⟨h69,True.intro⟩ (by decide +kernel)
  have h71 :=
    checkCertificate_sound z71 s71 [] True.intro (by decide +kernel)
  have h72 :=
    checkCertificate_sound z72 s72 [] True.intro (by decide +kernel)
  have h73 :=
    checkCertificate_sound z73 s73 [s72] ⟨h72,True.intro⟩ (by decide +kernel)
  have h74 :=
    checkCertificate_sound z74 s74 [s73,s71,s70] ⟨h73,⟨h71,⟨h70,True.intro⟩⟩⟩ (by decide +kernel)
  have h75 :=
    checkCertificate_sound z75 s75 [s74,s68] ⟨h74,⟨h68,True.intro⟩⟩ (by decide +kernel)
  have h76 :=
    checkCertificate_sound z76 s76 [s75,s66,s63] ⟨h75,⟨h66,⟨h63,True.intro⟩⟩⟩ (by decide +kernel)
  have h77 :=
    checkCertificate_sound z77 s77 [] True.intro (by decide +kernel)
  have h78 :=
    checkCertificate_sound z78 s78 [] True.intro (by decide +kernel)
  have h79 :=
    checkCertificate_sound z79 s79 [s78] ⟨h78,True.intro⟩ (by decide +kernel)
  have h80 :=
    checkCertificate_sound z80 s80 [s79] ⟨h79,True.intro⟩ (by decide +kernel)
  have h81 :=
    checkCertificate_sound z81 s81 [] True.intro (by decide +kernel)
  have h82 :=
    checkCertificate_sound z82 s82 [s81] ⟨h81,True.intro⟩ (by decide +kernel)
  have h83 :=
    checkCertificate_sound z83 s83 [] True.intro (by decide +kernel)
  have h84 :=
    checkCertificate_sound z84 s84 [] True.intro (by decide +kernel)
  have h85 :=
    checkCertificate_sound z85 s85 [s84,s83] ⟨h84,⟨h83,True.intro⟩⟩ (by decide +kernel)
  have h86 :=
    checkCertificate_sound z86 s86 [s85,s82,s80] ⟨h85,⟨h82,⟨h80,True.intro⟩⟩⟩ (by decide +kernel)
  have h87 :=
    checkCertificate_sound z87 s87 [] True.intro (by decide +kernel)
  have h88 :=
    checkCertificate_sound z88 s88 [s87] ⟨h87,True.intro⟩ (by decide +kernel)
  have h89 :=
    checkCertificate_sound z89 s89 [] True.intro (by decide +kernel)
  have h90 :=
    checkCertificate_sound z90 s90 [] True.intro (by decide +kernel)
  have h91 :=
    checkCertificate_sound z91 s91 [] True.intro (by decide +kernel)
  have h92 :=
    checkCertificate_sound z92 s92 [s91,s90] ⟨h91,⟨h90,True.intro⟩⟩ (by decide +kernel)
  have h93 :=
    checkCertificate_sound z93 s93 [] True.intro (by decide +kernel)
  have h94 :=
    checkCertificate_sound z94 s94 [s93] ⟨h93,True.intro⟩ (by decide +kernel)
  have h95 :=
    checkCertificate_sound z95 s95 [] True.intro (by decide +kernel)
  have h96 :=
    checkCertificate_sound z96 s96 [s95] ⟨h95,True.intro⟩ (by decide +kernel)
  have h97 :=
    checkCertificate_sound z97 s97 [] True.intro (by decide +kernel)
  have h98 :=
    checkCertificate_sound z98 s98 [] True.intro (by decide +kernel)
  have h99 :=
    checkCertificate_sound z99 s99 [] True.intro (by decide +kernel)
  have h100 :=
    checkCertificate_sound z100 s100 [] True.intro (by decide +kernel)
  have h101 :=
    checkCertificate_sound z101 s101 [s100] ⟨h100,True.intro⟩ (by decide +kernel)
  have h102 :=
    checkCertificate_sound z102 s102 [] True.intro (by decide +kernel)
  have h103 :=
    checkCertificate_sound z103 s103 [s102,s101,s98,s97,s96,s94,s99,s92,s89,s88] ⟨h102,⟨h101,⟨h98,⟨h97,⟨h96,⟨h94,⟨h99,⟨h92,⟨h89,⟨h88,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h104 :=
    checkCertificate_sound z104 s104 [s103,s86,s76,s77] ⟨h103,⟨h86,⟨h76,⟨h77,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h105 :=
    checkCertificate_sound z105 s105 [] True.intro (by decide +kernel)
  have h106 :=
    checkCertificate_sound z106 s106 [] True.intro (by decide +kernel)
  have h107 :=
    checkCertificate_sound z107 s107 [s106] ⟨h106,True.intro⟩ (by decide +kernel)
  have h108 :=
    checkCertificate_sound z108 s108 [] True.intro (by decide +kernel)
  have h109 :=
    checkCertificate_sound z109 s109 [s108] ⟨h108,True.intro⟩ (by decide +kernel)
  have h110 :=
    checkCertificate_sound z110 s110 [] True.intro (by decide +kernel)
  have h111 :=
    checkCertificate_sound z111 s111 [s110] ⟨h110,True.intro⟩ (by decide +kernel)
  have h112 :=
    checkCertificate_sound z112 s112 [] True.intro (by decide +kernel)
  have h113 :=
    checkCertificate_sound z113 s113 [s112,s111,s109] ⟨h112,⟨h111,⟨h109,True.intro⟩⟩⟩ (by decide +kernel)
  have h114 :=
    checkCertificate_sound z114 s114 [s104,s60,s113,s107,s105] ⟨h104,⟨h60,⟨h113,⟨h107,⟨h105,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h115 :=
    checkCertificate_sound z115 s115 [] True.intro (by decide +kernel)
  have h116 :=
    checkCertificate_sound z116 s116 [s115] ⟨h115,True.intro⟩ (by decide +kernel)
  have h117 :=
    checkCertificate_sound z117 s117 [] True.intro (by decide +kernel)
  have h118 :=
    checkCertificate_sound z118 s118 [s117] ⟨h117,True.intro⟩ (by decide +kernel)
  have h119 :=
    checkCertificate_sound z119 s119 [s118] ⟨h118,True.intro⟩ (by decide +kernel)
  have h120 :=
    checkCertificate_sound z120 s120 [] True.intro (by decide +kernel)
  have h121 :=
    checkCertificate_sound z121 s121 [] True.intro (by decide +kernel)
  have h122 :=
    checkCertificate_sound z122 s122 [s121] ⟨h121,True.intro⟩ (by decide +kernel)
  have h123 :=
    checkCertificate_sound z123 s123 [] True.intro (by decide +kernel)
  have h124 :=
    checkCertificate_sound z124 s124 [] True.intro (by decide +kernel)
  have h125 :=
    checkCertificate_sound z125 s125 [s124,s123,s122,s119,s120,s116] ⟨h124,⟨h123,⟨h122,⟨h119,⟨h120,⟨h116,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h126 :=
    checkCertificate_sound z126 s126 [] True.intro (by decide +kernel)
  have h127 :=
    checkCertificate_sound z127 s127 [] True.intro (by decide +kernel)
  have h128 :=
    checkCertificate_sound z128 s128 [] True.intro (by decide +kernel)
  have h129 :=
    checkCertificate_sound z129 s129 [] True.intro (by decide +kernel)
  have h130 :=
    checkCertificate_sound z130 s130 [] True.intro (by decide +kernel)
  have h131 :=
    checkCertificate_sound z131 s131 [] True.intro (by decide +kernel)
  have h132 :=
    checkCertificate_sound z132 s132 [s131,s130,s129] ⟨h131,⟨h130,⟨h129,True.intro⟩⟩⟩ (by decide +kernel)
  have h133 :=
    checkCertificate_sound z133 s133 [] True.intro (by decide +kernel)
  have h134 :=
    checkCertificate_sound z134 s134 [s133] ⟨h133,True.intro⟩ (by decide +kernel)
  have h135 :=
    checkCertificate_sound z135 s135 [] True.intro (by decide +kernel)
  have h136 :=
    checkCertificate_sound z136 s136 [s135] ⟨h135,True.intro⟩ (by decide +kernel)
  have h137 :=
    checkCertificate_sound z137 s137 [] True.intro (by decide +kernel)
  have h138 :=
    checkCertificate_sound z138 s138 [s137] ⟨h137,True.intro⟩ (by decide +kernel)
  have h139 :=
    checkCertificate_sound z139 s139 [] True.intro (by decide +kernel)
  have h140 :=
    checkCertificate_sound z140 s140 [s139,s136,s138,s132,s134,s125,s127,s126,s128] ⟨h139,⟨h136,⟨h138,⟨h132,⟨h134,⟨h125,⟨h127,⟨h126,⟨h128,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h141 :=
    checkCertificate_sound z141 s141 [] True.intro (by decide +kernel)
  have h142 :=
    checkCertificate_sound z142 s142 [] True.intro (by decide +kernel)
  have h143 :=
    checkCertificate_sound z143 s143 [] True.intro (by decide +kernel)
  have h144 :=
    checkCertificate_sound z144 s144 [] True.intro (by decide +kernel)
  have h145 :=
    checkCertificate_sound z145 s145 [] True.intro (by decide +kernel)
  have h146 :=
    checkCertificate_sound z146 s146 [s145] ⟨h145,True.intro⟩ (by decide +kernel)
  have h147 :=
    checkCertificate_sound z147 s147 [] True.intro (by decide +kernel)
  have h148 :=
    checkCertificate_sound z148 s148 [] True.intro (by decide +kernel)
  have h149 :=
    checkCertificate_sound z149 s149 [] True.intro (by decide +kernel)
  have h150 :=
    checkCertificate_sound z150 s150 [s149,s147,s148] ⟨h149,⟨h147,⟨h148,True.intro⟩⟩⟩ (by decide +kernel)
  have h151 :=
    checkCertificate_sound z151 s151 [] True.intro (by decide +kernel)
  have h152 :=
    checkCertificate_sound z152 s152 [s151] ⟨h151,True.intro⟩ (by decide +kernel)
  have h153 :=
    checkCertificate_sound z153 s153 [] True.intro (by decide +kernel)
  have h154 :=
    checkCertificate_sound z154 s154 [s153] ⟨h153,True.intro⟩ (by decide +kernel)
  have h155 :=
    checkCertificate_sound z155 s155 [] True.intro (by decide +kernel)
  have h156 :=
    checkCertificate_sound z156 s156 [] True.intro (by decide +kernel)
  have h157 :=
    checkCertificate_sound z157 s157 [] True.intro (by decide +kernel)
  have h158 :=
    checkCertificate_sound z158 s158 [] True.intro (by decide +kernel)
  have h159 :=
    checkCertificate_sound z159 s159 [s156,s157,s158] ⟨h156,⟨h157,⟨h158,True.intro⟩⟩⟩ (by decide +kernel)
  have h160 :=
    checkCertificate_sound z160 s160 [s159,s150,s144,s146,s152,s154,s155] ⟨h159,⟨h150,⟨h144,⟨h146,⟨h152,⟨h154,⟨h155,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h161 :=
    checkCertificate_sound z161 s161 [] True.intro (by decide +kernel)
  have h162 :=
    checkCertificate_sound z162 s162 [s161] ⟨h161,True.intro⟩ (by decide +kernel)
  have h163 :=
    checkCertificate_sound z163 s163 [] True.intro (by decide +kernel)
  have h164 :=
    checkCertificate_sound z164 s164 [s163] ⟨h163,True.intro⟩ (by decide +kernel)
  have h165 :=
    checkCertificate_sound z165 s165 [] True.intro (by decide +kernel)
  have h166 :=
    checkCertificate_sound z166 s166 [s165] ⟨h165,True.intro⟩ (by decide +kernel)
  have h167 :=
    checkCertificate_sound z167 s167 [] True.intro (by decide +kernel)
  have h168 :=
    checkCertificate_sound z168 s168 [] True.intro (by decide +kernel)
  have h169 :=
    checkCertificate_sound z169 s169 [s167,s166,s168] ⟨h167,⟨h166,⟨h168,True.intro⟩⟩⟩ (by decide +kernel)
  have h170 :=
    checkCertificate_sound z170 s170 [] True.intro (by decide +kernel)
  have h171 :=
    checkCertificate_sound z171 s171 [s170] ⟨h170,True.intro⟩ (by decide +kernel)
  have h172 :=
    checkCertificate_sound z172 s172 [] True.intro (by decide +kernel)
  have h173 :=
    checkCertificate_sound z173 s173 [s171,s172,s160,s164,s162,s169] ⟨h171,⟨h172,⟨h160,⟨h164,⟨h162,⟨h169,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h174 :=
    checkCertificate_sound z174 s174 [] True.intro (by decide +kernel)
  have h175 :=
    checkCertificate_sound z175 s175 [] True.intro (by decide +kernel)
  have h176 :=
    checkCertificate_sound z176 s176 [] True.intro (by decide +kernel)
  have h177 :=
    checkCertificate_sound z177 s177 [] True.intro (by decide +kernel)
  have h178 :=
    checkCertificate_sound z178 s178 [] True.intro (by decide +kernel)
  have h179 :=
    checkCertificate_sound z179 s179 [] True.intro (by decide +kernel)
  have h180 :=
    checkCertificate_sound z180 s180 [s179] ⟨h179,True.intro⟩ (by decide +kernel)
  have h181 :=
    checkCertificate_sound z181 s181 [s180,s178,s177,s176,s175,s174] ⟨h180,⟨h178,⟨h177,⟨h176,⟨h175,⟨h174,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h182 :=
    checkCertificate_sound z182 s182 [] True.intro (by decide +kernel)
  have h183 :=
    checkCertificate_sound z183 s183 [s182] ⟨h182,True.intro⟩ (by decide +kernel)
  have h184 :=
    checkCertificate_sound z184 s184 [s183] ⟨h183,True.intro⟩ (by decide +kernel)
  have h185 :=
    checkCertificate_sound z185 s185 [] True.intro (by decide +kernel)
  have h186 :=
    checkCertificate_sound z186 s186 [s185] ⟨h185,True.intro⟩ (by decide +kernel)
  have h187 :=
    checkCertificate_sound z187 s187 [] True.intro (by decide +kernel)
  have h188 :=
    checkCertificate_sound z188 s188 [] True.intro (by decide +kernel)
  have h189 :=
    checkCertificate_sound z189 s189 [] True.intro (by decide +kernel)
  have h190 :=
    checkCertificate_sound z190 s190 [] True.intro (by decide +kernel)
  have h191 :=
    checkCertificate_sound z191 s191 [] True.intro (by decide +kernel)
  have h192 :=
    checkCertificate_sound z192 s192 [s191,s190,s189,s188] ⟨h191,⟨h190,⟨h189,⟨h188,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h193 :=
    checkCertificate_sound z193 s193 [] True.intro (by decide +kernel)
  have h194 :=
    checkCertificate_sound z194 s194 [] True.intro (by decide +kernel)
  have h195 :=
    checkCertificate_sound z195 s195 [] True.intro (by decide +kernel)
  have h196 :=
    checkCertificate_sound z196 s196 [s195,s194,s193] ⟨h195,⟨h194,⟨h193,True.intro⟩⟩⟩ (by decide +kernel)
  have h197 :=
    checkCertificate_sound z197 s197 [] True.intro (by decide +kernel)
  have h198 :=
    checkCertificate_sound z198 s198 [] True.intro (by decide +kernel)
  have h199 :=
    checkCertificate_sound z199 s199 [s198,s197,s196,s192] ⟨h198,⟨h197,⟨h196,⟨h192,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h200 :=
    checkCertificate_sound z200 s200 [] True.intro (by decide +kernel)
  have h201 :=
    checkCertificate_sound z201 s201 [] True.intro (by decide +kernel)
  have h202 :=
    checkCertificate_sound z202 s202 [s201] ⟨h201,True.intro⟩ (by decide +kernel)
  have h203 :=
    checkCertificate_sound z203 s203 [s202] ⟨h202,True.intro⟩ (by decide +kernel)
  have h204 :=
    checkCertificate_sound z204 s204 [] True.intro (by decide +kernel)
  have h205 :=
    checkCertificate_sound z205 s205 [s204] ⟨h204,True.intro⟩ (by decide +kernel)
  have h206 :=
    checkCertificate_sound z206 s206 [] True.intro (by decide +kernel)
  have h207 :=
    checkCertificate_sound z207 s207 [s206] ⟨h206,True.intro⟩ (by decide +kernel)
  have h208 :=
    checkCertificate_sound z208 s208 [] True.intro (by decide +kernel)
  have h209 :=
    checkCertificate_sound z209 s209 [] True.intro (by decide +kernel)
  have h210 :=
    checkCertificate_sound z210 s210 [s209] ⟨h209,True.intro⟩ (by decide +kernel)
  have h211 :=
    checkCertificate_sound z211 s211 [] True.intro (by decide +kernel)
  have h212 :=
    checkCertificate_sound z212 s212 [] True.intro (by decide +kernel)
  have h213 :=
    checkCertificate_sound z213 s213 [] True.intro (by decide +kernel)
  have h214 :=
    checkCertificate_sound z214 s214 [] True.intro (by decide +kernel)
  have h215 :=
    checkCertificate_sound z215 s215 [] True.intro (by decide +kernel)
  have h216 :=
    checkCertificate_sound z216 s216 [s215,s214,s213,s212,s211,s210] ⟨h215,⟨h214,⟨h213,⟨h212,⟨h211,⟨h210,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h217 :=
    checkCertificate_sound z217 s217 [] True.intro (by decide +kernel)
  have h218 :=
    checkCertificate_sound z218 s218 [s217] ⟨h217,True.intro⟩ (by decide +kernel)
  have h219 :=
    checkCertificate_sound z219 s219 [] True.intro (by decide +kernel)
  have h220 :=
    checkCertificate_sound z220 s220 [s219] ⟨h219,True.intro⟩ (by decide +kernel)
  have h221 :=
    checkCertificate_sound z221 s221 [s220] ⟨h220,True.intro⟩ (by decide +kernel)
  have h222 :=
    checkCertificate_sound z222 s222 [] True.intro (by decide +kernel)
  have h223 :=
    checkCertificate_sound z223 s223 [] True.intro (by decide +kernel)
  have h224 :=
    checkCertificate_sound z224 s224 [] True.intro (by decide +kernel)
  have h225 :=
    checkCertificate_sound z225 s225 [] True.intro (by decide +kernel)
  have h226 :=
    checkCertificate_sound z226 s226 [s225,s224,s223] ⟨h225,⟨h224,⟨h223,True.intro⟩⟩⟩ (by decide +kernel)
  have h227 :=
    checkCertificate_sound z227 s227 [s226,s222,s221,s218] ⟨h226,⟨h222,⟨h221,⟨h218,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h228 :=
    checkCertificate_sound z228 s228 [] True.intro (by decide +kernel)
  have h229 :=
    checkCertificate_sound z229 s229 [] True.intro (by decide +kernel)
  have h230 :=
    checkCertificate_sound z230 s230 [s229] ⟨h229,True.intro⟩ (by decide +kernel)
  have h231 :=
    checkCertificate_sound z231 s231 [] True.intro (by decide +kernel)
  have h232 :=
    checkCertificate_sound z232 s232 [] True.intro (by decide +kernel)
  have h233 :=
    checkCertificate_sound z233 s233 [] True.intro (by decide +kernel)
  have h234 :=
    checkCertificate_sound z234 s234 [s233] ⟨h233,True.intro⟩ (by decide +kernel)
  have h235 :=
    checkCertificate_sound z235 s235 [] True.intro (by decide +kernel)
  have h236 :=
    checkCertificate_sound z236 s236 [] True.intro (by decide +kernel)
  have h237 :=
    checkCertificate_sound z237 s237 [s236,s235] ⟨h236,⟨h235,True.intro⟩⟩ (by decide +kernel)
  have h238 :=
    checkCertificate_sound z238 s238 [] True.intro (by decide +kernel)
  have h239 :=
    checkCertificate_sound z239 s239 [] True.intro (by decide +kernel)
  have h240 :=
    checkCertificate_sound z240 s240 [] True.intro (by decide +kernel)
  have h241 :=
    checkCertificate_sound z241 s241 [] True.intro (by decide +kernel)
  have h242 :=
    checkCertificate_sound z242 s242 [s240,s239,s238,s241] ⟨h240,⟨h239,⟨h238,⟨h241,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h243 :=
    checkCertificate_sound z243 s243 [] True.intro (by decide +kernel)
  have h244 :=
    checkCertificate_sound z244 s244 [] True.intro (by decide +kernel)
  have h245 :=
    checkCertificate_sound z245 s245 [] True.intro (by decide +kernel)
  have h246 :=
    checkCertificate_sound z246 s246 [s245,s243,s244] ⟨h245,⟨h243,⟨h244,True.intro⟩⟩⟩ (by decide +kernel)
  have h247 :=
    checkCertificate_sound z247 s247 [] True.intro (by decide +kernel)
  have h248 :=
    checkCertificate_sound z248 s248 [] True.intro (by decide +kernel)
  have h249 :=
    checkCertificate_sound z249 s249 [s248,s246,s247,s237,s232,s231,s230,s234,s227,s228,s242,s216,s208,s207,s205,s203,s200] ⟨h248,⟨h246,⟨h247,⟨h237,⟨h232,⟨h231,⟨h230,⟨h234,⟨h227,⟨h228,⟨h242,⟨h216,⟨h208,⟨h207,⟨h205,⟨h203,⟨h200,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h250 :=
    checkCertificate_sound z250 s250 [] True.intro (by decide +kernel)
  have h251 :=
    checkCertificate_sound z251 s251 [] True.intro (by decide +kernel)
  have h252 :=
    checkCertificate_sound z252 s252 [s251,s250] ⟨h251,⟨h250,True.intro⟩⟩ (by decide +kernel)
  have h253 :=
    checkCertificate_sound z253 s253 [] True.intro (by decide +kernel)
  have h254 :=
    checkCertificate_sound z254 s254 [] True.intro (by decide +kernel)
  have h255 :=
    checkCertificate_sound z255 s255 [s254] ⟨h254,True.intro⟩ (by decide +kernel)
  have h256 :=
    checkCertificate_sound z256 s256 [] True.intro (by decide +kernel)
  have h257 :=
    checkCertificate_sound z257 s257 [] True.intro (by decide +kernel)
  have h258 :=
    checkCertificate_sound z258 s258 [] True.intro (by decide +kernel)
  have h259 :=
    checkCertificate_sound z259 s259 [s258,s257,s256] ⟨h258,⟨h257,⟨h256,True.intro⟩⟩⟩ (by decide +kernel)
  have h260 :=
    checkCertificate_sound z260 s260 [] True.intro (by decide +kernel)
  have h261 :=
    checkCertificate_sound z261 s261 [] True.intro (by decide +kernel)
  have h262 :=
    checkCertificate_sound z262 s262 [] True.intro (by decide +kernel)
  have h263 :=
    checkCertificate_sound z263 s263 [] True.intro (by decide +kernel)
  have h264 :=
    checkCertificate_sound z264 s264 [s263] ⟨h263,True.intro⟩ (by decide +kernel)
  have h265 :=
    checkCertificate_sound z265 s265 [s264,s261,s260,s262] ⟨h264,⟨h261,⟨h260,⟨h262,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h266 :=
    checkCertificate_sound z266 s266 [] True.intro (by decide +kernel)
  have h267 :=
    checkCertificate_sound z267 s267 [s265,s259,s266] ⟨h265,⟨h259,⟨h266,True.intro⟩⟩⟩ (by decide +kernel)
  have h268 :=
    checkCertificate_sound z268 s268 [] True.intro (by decide +kernel)
  have h269 :=
    checkCertificate_sound z269 s269 [] True.intro (by decide +kernel)
  have h270 :=
    checkCertificate_sound z270 s270 [s269,s268] ⟨h269,⟨h268,True.intro⟩⟩ (by decide +kernel)
  have h271 :=
    checkCertificate_sound z271 s271 [s270] ⟨h270,True.intro⟩ (by decide +kernel)
  have h272 :=
    checkCertificate_sound z272 s272 [s271,s267,s255,s253,s252] ⟨h271,⟨h267,⟨h255,⟨h253,⟨h252,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h273 :=
    checkCertificate_sound z273 s273 [] True.intro (by decide +kernel)
  have h274 :=
    checkCertificate_sound z274 s274 [s273] ⟨h273,True.intro⟩ (by decide +kernel)
  have h275 :=
    checkCertificate_sound z275 s275 [s249,s199,s272,s274] ⟨h249,⟨h199,⟨h272,⟨h274,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h276 :=
    checkCertificate_sound z276 s276 [] True.intro (by decide +kernel)
  have h277 :=
    checkCertificate_sound z277 s277 [s276] ⟨h276,True.intro⟩ (by decide +kernel)
  have h278 :=
    checkCertificate_sound z278 s278 [] True.intro (by decide +kernel)
  have h279 :=
    checkCertificate_sound z279 s279 [] True.intro (by decide +kernel)
  have h280 :=
    checkCertificate_sound z280 s280 [] True.intro (by decide +kernel)
  have h281 :=
    checkCertificate_sound z281 s281 [] True.intro (by decide +kernel)
  have h282 :=
    checkCertificate_sound z282 s282 [] True.intro (by decide +kernel)
  have h283 :=
    checkCertificate_sound z283 s283 [s282] ⟨h282,True.intro⟩ (by decide +kernel)
  have h284 :=
    checkCertificate_sound z284 s284 [] True.intro (by decide +kernel)
  have h285 :=
    checkCertificate_sound z285 s285 [s284,s281,s279,s280,s283] ⟨h284,⟨h281,⟨h279,⟨h280,⟨h283,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h286 :=
    checkCertificate_sound z286 s286 [] True.intro (by decide +kernel)
  have h287 :=
    checkCertificate_sound z287 s287 [] True.intro (by decide +kernel)
  have h288 :=
    checkCertificate_sound z288 s288 [] True.intro (by decide +kernel)
  have h289 :=
    checkCertificate_sound z289 s289 [] True.intro (by decide +kernel)
  have h290 :=
    checkCertificate_sound z290 s290 [] True.intro (by decide +kernel)
  have h291 :=
    checkCertificate_sound z291 s291 [s290] ⟨h290,True.intro⟩ (by decide +kernel)
  have h292 :=
    checkCertificate_sound z292 s292 [s289,s288,s287,s291] ⟨h289,⟨h288,⟨h287,⟨h291,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h293 :=
    checkCertificate_sound z293 s293 [s285,s278,s277,s286,s292] ⟨h285,⟨h278,⟨h277,⟨h286,⟨h292,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h294 :=
    checkCertificate_sound z294 s294 [] True.intro (by decide +kernel)
  have h295 :=
    checkCertificate_sound z295 s295 [] True.intro (by decide +kernel)
  have h296 :=
    checkCertificate_sound z296 s296 [] True.intro (by decide +kernel)
  have h297 :=
    checkCertificate_sound z297 s297 [] True.intro (by decide +kernel)
  have h298 :=
    checkCertificate_sound z298 s298 [s297,s296,s295] ⟨h297,⟨h296,⟨h295,True.intro⟩⟩⟩ (by decide +kernel)
  have h299 :=
    checkCertificate_sound z299 s299 [] True.intro (by decide +kernel)
  have h300 :=
    checkCertificate_sound z300 s300 [] True.intro (by decide +kernel)
  have h301 :=
    checkCertificate_sound z301 s301 [s299,s300] ⟨h299,⟨h300,True.intro⟩⟩ (by decide +kernel)
  have h302 :=
    checkCertificate_sound z302 s302 [] True.intro (by decide +kernel)
  have h303 :=
    checkCertificate_sound z303 s303 [] True.intro (by decide +kernel)
  have h304 :=
    checkCertificate_sound z304 s304 [s303] ⟨h303,True.intro⟩ (by decide +kernel)
  have h305 :=
    checkCertificate_sound z305 s305 [s301,s298,s302,s304] ⟨h301,⟨h298,⟨h302,⟨h304,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h306 :=
    checkCertificate_sound z306 s306 [] True.intro (by decide +kernel)
  have h307 :=
    checkCertificate_sound z307 s307 [] True.intro (by decide +kernel)
  have h308 :=
    checkCertificate_sound z308 s308 [] True.intro (by decide +kernel)
  have h309 :=
    checkCertificate_sound z309 s309 [s308,s307,s306] ⟨h308,⟨h307,⟨h306,True.intro⟩⟩⟩ (by decide +kernel)
  have h310 :=
    checkCertificate_sound z310 s310 [] True.intro (by decide +kernel)
  have h311 :=
    checkCertificate_sound z311 s311 [s309,s310] ⟨h309,⟨h310,True.intro⟩⟩ (by decide +kernel)
  have h312 :=
    checkCertificate_sound z312 s312 [] True.intro (by decide +kernel)
  have h313 :=
    checkCertificate_sound z313 s313 [s312] ⟨h312,True.intro⟩ (by decide +kernel)
  have h314 :=
    checkCertificate_sound z314 s314 [] True.intro (by decide +kernel)
  have h315 :=
    checkCertificate_sound z315 s315 [s314,s313] ⟨h314,⟨h313,True.intro⟩⟩ (by decide +kernel)
  have h316 :=
    checkCertificate_sound z316 s316 [] True.intro (by decide +kernel)
  have h317 :=
    checkCertificate_sound z317 s317 [] True.intro (by decide +kernel)
  have h318 :=
    checkCertificate_sound z318 s318 [s317,s315,s316] ⟨h317,⟨h315,⟨h316,True.intro⟩⟩⟩ (by decide +kernel)
  have h319 :=
    checkCertificate_sound z319 s319 [s294,s293,s305,s311,s318] ⟨h294,⟨h293,⟨h305,⟨h311,⟨h318,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h320 :=
    checkCertificate_sound z320 s320 [] True.intro (by decide +kernel)
  have h321 :=
    checkCertificate_sound z321 s321 [] True.intro (by decide +kernel)
  have h322 :=
    checkCertificate_sound z322 s322 [s320,s321,s319,s173,s140,s143,s142,s141,s114,s49,s59,s187,s186,s184,s181,s275] ⟨h320,⟨h321,⟨h319,⟨h173,⟨h140,⟨h143,⟨h142,⟨h141,⟨h114,⟨h49,⟨h59,⟨h187,⟨h186,⟨h184,⟨h181,⟨h275,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h323 :=
    checkCertificate_sound z323 s323 [s322] ⟨h322,True.intro⟩ (by decide +kernel)
  exact h323

private theorem close0 : (State.scan 2187 3280 7 6).Closed := allRoots
private theorem allBranches (r : ℕ) (lo : 4≤r) (hi : r≤11) (count : (fun n => n=8) (r+2)) :
    Search (3^7) (powerSum 3 7) 7 r := by
  interval_cases r <;> first | exact close0 | omega

end OddWeirdSevenCertificateArithmetic

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro b q j value noFive base prime coprime largest
  dsimp only
  intro bound odd many count deficiency primeEq positive small noSubset
  exact OddWeirdSevenCertificateArithmetic.prefixTinyImpossible (allowed:=fun n => n=8)
    OddWeirdSevenCertificateArithmetic.allBranches value (by decide) noFive base prime coprime largest (by omega) odd many count
    deficiency primeEq bound positive noSubset small
