import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1

/-!
At valuation four a primitive candidate with at least two factors of five
has neither seven nor eleven in its base. Each surviving excess is
coprime to the odd base, so the base and its divisor sum are coprime.
Lean checks a finite certificate using that condition and successive prime floors.

Research by Maurizio Parton with Codex. Uses the coordinate lemmas from
#15985 and the arithmetic criterion of the direct ancestors.
-/

namespace OddWeirdFourCertificateCoordinates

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


end OddWeirdFourCertificateCoordinates

namespace OddWeirdFourCertificateCoordinates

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

end OddWeirdFourCertificateCoordinates


/-
Exception classification for the valuation-15 odd primitive-abundant slice.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The sound search calculus is adapted from the verified OddWeirdFourCertificateCoordinates.Core
module (itself extending H4, PR #149992). Here the rejected predicate excludes
the listed cofactor values, and a new terminal rule recognizes those values.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdFourCertificateCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdFourCertificateCoordinates

namespace OddWeirdFourCertificateCoordinates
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

end OddWeirdFourCertificateCoordinates

namespace OddWeirdFourCertificateCoordinates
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

end OddWeirdFourCertificateCoordinates






namespace OddWeirdFourCertificateTerminal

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
  b*q^e < cap ∧ 2*(b*q^e) < s*powerSum q e ∧ s*powerSum q e < 2*(b*q^e)+315

private theorem large_excess_mono {b s q e d : ℕ} (positive : 0 < q) (order : e ≤ d)
    (large : 2*(b*q^e)+315 ≤ s*powerSum q e) : 2*(b*q^d)+315 ≤ s*powerSum q d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le order
  clear order
  induction k with
  | zero => simpa using large
  | succ k ih =>
    have exp : e+(k+1) = e+k+1 := by omega
    rw [exp,pow_succ,powerSum_succ_mul]
    have scaled := Nat.mul_le_mul_right q ih
    have bound : 315 ≤ 315*q := Nat.le_mul_of_pos_right _ positive
    calc
      2*(b*(q^(e+k)*q))+315 ≤ (2*(b*q^(e+k))+315)*q := by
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
      else if 2*(b*q^e) < s*powerSum q e then decide (2*(b*q^e)+315 ≤ s*powerSum q e)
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
      · have large : 2*(b*q^e)+315 ≤ s*powerSum q e := by simpa [checkPowers,capEx,goes] using check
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
      else if 2*n < t then decide (2*n+315 ≤ t)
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

end OddWeirdFourCertificateTerminal

namespace OddWeirdFourCertificateArithmetic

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

end OddWeirdFourCertificateArithmetic

namespace OddWeirdFourCertificateFloors

open OddWeirdFourCertificateCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdFourCertificateArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdFourCertificateArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdFourCertificateFloors

namespace OddWeirdFourCertificateFloors

open OddWeirdFourCertificateCoordinates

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

end OddWeirdFourCertificateFloors

namespace OddWeirdFourCertificateFloors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdFourCertificateArithmetic.primeTest p = true := by
  change (if OddWeirdFourCertificateArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdFourCertificateArithmetic.primeTest p = true
  by_cases test : OddWeirdFourCertificateArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdFourCertificateArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdFourCertificateArithmetic.primeTest_true]
  · exact OddWeirdFourCertificateArithmetic.primeTest_true p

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

end OddWeirdFourCertificateFloors

namespace OddWeirdFourCertificateArithmetic

open OddWeirdFourCertificateCoordinates OddWeirdFourCertificateFloors

private def Candidate (b s q e : ℕ) : Prop :=
  b.Coprime s ∧ b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdFourCertificateTerminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdFourCertificateTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdFourCertificateTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdFourCertificateTerminal.powerSum q e := by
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

private theorem close_common {n s p r g : ℕ} (nontrivial : 1 < g) (base : g ∣ n) (sigma : g ∣ s) :
    Search n s p r := by
  intro xs _ q e _ _ candidate
  have gNum := dvd_mul_of_dvd_left base (number xs)
  have gSum := dvd_mul_of_dvd_left sigma (divisorSum xs)
  have gOne : g ∣ 1 := candidate.1.gcd_eq_one ▸ Nat.dvd_gcd gNum gSum
  exact nontrivial.ne' (Nat.dvd_one.mp gOne)

private theorem close_gcd {n s p r : ℕ} (nontrivial : 1 < n.gcd s) : Search n s p r :=
  close_common nontrivial (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

private theorem close_power_gcd {n s p e r : ℕ} (nontrivial : 1 < n.gcd s) : Power n s p e r := by
  intro a _
  exact close_common nontrivial (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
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
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdFourCertificateTerminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdFourCertificateTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdFourCertificateTerminal.checkTerminal_sound check current.2.1 current.2.2.1.le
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
  decide (1 < n.gcd s) || OddWeirdFourCertificateTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdFourCertificateTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdFourCertificateTerminal.lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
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
      decide (1 < n.gcd s) || decide (10^21 ≤ n*cachedMinimum p (r+1)) || decide (2*n ≤ s) ||
      decide (1<p ∧ s*cachedNumerator p (r+1) ≤ 2*n*cachedDenominator p (r+1))
  | .power n s p e r =>
      decide (1 < n.gcd s) || decide (0<p ∧ 10^21 ≤ (n*p^e)*cachedMinimum (p+2) (r+1)) ||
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

end OddWeirdFourCertificateArithmetic


namespace OddWeirdFourCertificateArithmetic

open OddWeirdFourCertificateCoordinates ArithmeticFunction Finset

private theorem productNotDeficient {xs : Coordinates} (valid : PrimeCoordinates xs)
    (enough : 2*number xs ≤ divisorSum xs) : ¬ (number xs).Deficient :=
  fun h => enough.not_gt ((deficient_iff_divisorSum_lt valid).mp h)

private theorem candidateAfterThirteen {k q e : ℕ} {xs : Coordinates} (exp : k = 2)
    (candidate : Candidate ((3^4*5^k)*number ((13,1)::xs))
      ((121*powerSum 5 k)*divisorSum ((13,1)::xs)) q e) :
    Candidate (26325*number xs) (52514*divisorSum xs) q e := by
  subst k
  change Candidate ((3^4*5^2)*(13^1*number xs))
    ((121*powerSum 5 2)*(powerSum 13 1*divisorSum xs)) q e at candidate
  rw [← Nat.mul_assoc (3^4*5^2), ← Nat.mul_assoc (121*powerSum 5 2)] at candidate
  exact candidate

private theorem baseExcludesNondeficient {b q e m : ℕ} (bPos : 0 < b) (prime : q.Prime) (repeatPower : 2 ≤ e)
    (primitive : ∀ d∈(b*q^e).properDivisors,d.Deficient) (divides : m∣b) (bad : ¬m.Deficient) : False := by
  have qPower := prime.one_lt.trans_le (Nat.le_self_pow (by omega : e≠0) q)
  have smaller := (Nat.le_of_dvd bPos divides).trans_lt (lt_mul_of_one_lt_right bPos qPower)
  exact bad (primitive _ (Nat.mem_properDivisors.mpr ⟨divides.trans (dvd_mul_right _ _),smaller⟩))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem smallPrimesAtFour {b q e : ℕ} (bPos : 0 < b) (prime : q.Prime) (repeatPower : 2 ≤ e)
    (primitive : ∀ d∈(b*q^e).properDivisors,d.Deficient)
    (value : b.factorization 3=4) (twoFive : 2 ≤ b.factorization 5) :
    (¬7∣b) ∧ (¬11∣b) ∧ (13∣b → b.factorization 5=2 ∧ b.factorization 13=1) := by
  have p3 := (Nat.prime_three.pow_dvd_iff_le_factorization bPos.ne').mpr value.ge
  have p5 := (Nat.prime_five.pow_dvd_iff_le_factorization bPos.ne').mpr twoFive
  have seed := (by decide : (3^4:ℕ).Coprime (5^2)).mul_dvd_of_dvd_of_dvd p3 p5
  have forbid {m : ℕ} (divides : m∣b) (bad : ¬m.Deficient) : False :=
    baseExcludesNondeficient bPos prime repeatPower primitive divides bad
  refine ⟨?_,?_,?_⟩
  · intro seven
    have inside := (by decide : (3^4*25:ℕ).Coprime 7).mul_dvd_of_dvd_of_dvd seed seven
    exact forbid inside (productNotDeficient (xs:=[(3,4),(5,2),(7,1)])
      (by unfold PrimeCoordinates; decide +kernel) (by decide +kernel))
  · intro eleven
    have inside := (by decide : (3^4*25:ℕ).Coprime 11).mul_dvd_of_dvd_of_dvd seed eleven
    exact forbid inside (productNotDeficient (xs:=[(3,4),(5,2),(11,1)])
      (by unfold PrimeCoordinates; decide +kernel) (by decide +kernel))
  · intro thirteen
    have pPrime : Nat.Prime 13 := by decide
    have atLeastOne := (pPrime.dvd_iff_one_le_factorization bPos.ne').mp thirteen
    constructor
    · by_contra! h
      have p5High := (Nat.prime_five.pow_dvd_iff_le_factorization bPos.ne').mpr (show 3 ≤ b.factorization 5 by omega)
      have larger := (by decide : (3^4:ℕ).Coprime (5^3)).mul_dvd_of_dvd_of_dvd p3 p5High
      have inside := (by decide : (3^4*125:ℕ).Coprime 13).mul_dvd_of_dvd_of_dvd larger thirteen
      exact forbid inside (productNotDeficient (xs:=[(3,4),(5,3),(13,1)])
        (by unfold PrimeCoordinates; decide +kernel) (by decide +kernel))
    · by_contra! h
      have p13High := (pPrime.pow_dvd_iff_le_factorization bPos.ne').mpr (show 2 ≤ b.factorization 13 by omega)
      have inside := (by decide : (3^4*25:ℕ).Coprime (13^2)).mul_dvd_of_dvd_of_dvd seed p13High
      exact forbid inside (productNotDeficient (xs:=[(3,4),(5,2),(13,2)])
        (by unfold PrimeCoordinates; decide +kernel) (by decide +kernel))

private theorem firstAfterFive {b q e : ℕ} {p a : ℕ} {xs : Coordinates}
    (coordinates : primeCoordinates b = (3,b.factorization 3)::(5,b.factorization 5)::(p,a)::xs)
    (fit : TailFits 7 ((p,a)::(xs++[(q,e)]))) (seven : ¬7∣b) (eleven : ¬11∣b) : 13 ≤ p := by
  have prime := fit.2.2.1
  have lo := fit.1
  have mem : (p,a)∈primeCoordinates b := by rw [coordinates]; simp
  have divides := (Nat.mem_primeFactors.mp (mem_primeCoordinates.mp mem).1).2.1
  by_contra! h
  have cases : p=7 ∨ p=11 := by interval_cases p <;> first | decide | exact ((by decide : ¬ Nat.Prime _) prime).elim
  rcases cases with rfl | rfl
  · exact seven divides
  · exact eleven divides

private theorem baseFactor {b p a : ℕ} {ys : Coordinates}
    (coordinates : primeCoordinates b = (3,b.factorization 3)::(5,b.factorization 5)::ys)
    (mem : (p,a)∈ys) : p∈b.primeFactors := by
  have listed : (p,a)∈primeCoordinates b := by rw [coordinates]; simp [mem]
  exact (mem_primeCoordinates.mp listed).1

private theorem thirteenIsFirst {b p a : ℕ} {xs : Coordinates}
    (bPos : 0 < b) (coordinates : primeCoordinates b = (3,b.factorization 3)::(5,b.factorization 5)::(p,a)::xs)
    (low : 13 ≤ p) (thirteen : 13∣b) (exp : b.factorization 13=1) : p=13 ∧ a=1 := by
  have actual : (13,1)∈primeCoordinates b := mem_primeCoordinates.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨by decide,thirteen,bPos.ne'⟩,exp.symm⟩
  rw [coordinates] at actual
  have localMem : (13,1)∈(p,a)::xs := by simpa using actual
  have ordered := primeCoordinates_pairwise b
  rw [coordinates] at ordered
  have tailOrder := (List.pairwise_cons.mp (List.pairwise_cons.mp ordered).2).2
  rcases List.mem_cons.mp localMem with equal | later
  · exact ⟨(congrArg Prod.fst equal).symm,(congrArg Prod.snd equal).symm⟩
  · have higher := (List.pairwise_cons.mp tailOrder).1 _ later
    exact (by omega : False).elim

private theorem nextPrime_le {b p a : ℕ} {xs : Coordinates}
    (coordinates : primeCoordinates b = (3,b.factorization 3)::(5,b.factorization 5)::
      (13,1)::(p,a)::xs) {r : ℕ} (above : 13 < r) (primeFactor : r∈b.primeFactors) : p ≤ r := by
  have mem : (r,b.factorization r)∈primeCoordinates b := mem_primeCoordinates.mpr ⟨primeFactor,rfl⟩
  rw [coordinates] at mem
  have after : (r,b.factorization r)∈(p,a)::xs := by
    simpa [List.mem_cons, Prod.mk.injEq, show r≠3 by omega, show r≠5 by omega, above.ne'] using mem
  have sorted := primeCoordinates_pairwise b
  rw [coordinates] at sorted
  have tailOrder := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).2).2
  rcases List.mem_cons.mp after with equal | later
  · exact (congrArg Prod.fst equal).symm.le
  · exact ((List.pairwise_cons.mp tailOrder).1 _ later).le

private theorem floorWithoutThirteen {b q e p a : ℕ} {xs : Coordinates}
    (coordinates : primeCoordinates b = (3,b.factorization 3)::(5,b.factorization 5)::(p,a)::xs)
    (fit : TailFits 7 ((p,a)::(xs++[(q,e)]))) (seven : ¬7∣b) (eleven : ¬11∣b)
    (thirteen : ¬13∣b) : TailFits 17 ((p,a)::(xs++[(q,e)])) := by
  have low := firstAfterFive coordinates fit seven eleven
  have mem := baseFactor coordinates (by simp : (p,a)∈(p,a)::xs)
  have notThirteen : p≠13 := by
    intro eq
    exact thirteen (eq ▸ (Nat.mem_primeFactors.mp mem).2.1)
  have hPrime : p.Prime := fit.2.2.1
  have minimum : 17 ≤ p := by
    by_contra! h
    interval_cases p <;> first | contradiction | exact ((by decide : ¬ Nat.Prime _) hPrime)
  exact ⟨minimum,fit.2⟩

private theorem exponentBoundWithoutThirteen {b q e : ℕ} {ys : Coordinates}
    (length : ys.length = 4) (rep : 2 ≤ e) (fit : TailFits 17 (ys++[(q,e)]))
    (numberEq : (3^4*5^b.factorization 5)*number ys=b)
    (bound : b*q^e < 10^21) (evenFive : Even (b.factorization 5)) : b.factorization 5 ≤ 14 := by
  by_contra! high
  have minExp : 16 ≤ b.factorization 5 := by obtain ⟨_,hk⟩ := evenFive; omega
  have lowTail := OddWeirdFourCertificateFloors.minimum_le fit (last_repeated ys rep)
  simp only [List.length_append,List.length_singleton,length,totalNumber] at lowTail
  have lowFive := Nat.pow_le_pow_right (by decide : 0 < 5) minExp
  have huge : 10^21 ≤ (3^4*5^16)*OddWeirdFourCertificateFloors.minimum 17 5 := by decide +kernel
  apply bound.not_ge (huge.trans ?_)
  calc
    _ ≤ (3^4*5^b.factorization 5)*(number ys*q^e) := Nat.mul_le_mul (Nat.mul_le_mul_left _ lowFive) lowTail
    _ = _ := by rw [← Nat.mul_assoc,numberEq]

end OddWeirdFourCertificateArithmetic

namespace OddWeirdFourCertificateArithmetic

open OddWeirdFourCertificateCoordinates OddWeirdFourCertificateFloors ArithmeticFunction Finset

private theorem baseCoordinates {b : ℕ} (odd : Odd b) (three : 3 ∣ b) (five : 5 ∣ b) :
    ∃ ys : Coordinates, primeCoordinates b = (3,b.factorization 3)::(5,b.factorization 5)::ys := by
  obtain ⟨xs,coords,minimum⟩ := primeCoordinates_three odd three
  have mem : (5,b.factorization 5) ∈ xs := by
    have all : (5,b.factorization 5) ∈ primeCoordinates b :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,five,odd.pos.ne'⟩,rfl⟩
    rw [coords] at all
    simpa using all
  have sorted := primeCoordinates_pairwise b
  rw [coords] at sorted
  have sortedTail := (List.pairwise_cons.mp sorted).2
  cases xs with
  | nil => simp at mem
  | cons x ys =>
    rcases List.mem_cons.mp mem with eq | inside
    · exact ⟨ys, by simpa only [eq] using coords⟩
    · have low := minimum x (by simp)
      have high := (List.pairwise_cons.mp sortedTail).1 _ inside
      change x.1 < 5 at high
      omega

private theorem appendedFits {b q e : ℕ} {ys : Coordinates}
    (coords : primeCoordinates b = (3,b.factorization 3)::(5,b.factorization 5)::ys)
    (oddB : Odd b) (oddQ : Odd q) (prime : q.Prime) (positive : 0 < e)
    (largest : ∀ p ∈ b.primeFactors, p < q) : TailFits 7 (ys ++ [(q,e)]) := by
  have inBase (x : ℕ × ℕ) (mem : x ∈ ys) : x ∈ primeCoordinates b := by
    rw [coords]
    simp [mem]
  have exceedsFive := primeCoordinates_pairwise b
  rw [coords] at exceedsFive
  have order := (List.pairwise_cons.mp (List.pairwise_cons.mp exceedsFive).2).2
  have lower x (mem : x ∈ ys) : 7 ≤ x.1 := by
    have high := (List.pairwise_cons.mp (List.pairwise_cons.mp exceedsFive).2).1 x mem
    obtain ⟨k,hk⟩ := primeCoordinates_odd oddB (inBase x mem)
    change 5 < x.1 at high
    omega
  have max x (mem : x ∈ ys) : x.1 < q := by
    rcases x with ⟨p,a⟩
    exact largest p (mem_primeCoordinates.mp (inBase (p,a) mem)).1
  have fiveSmall : 5 < q := by
    apply largest
    have mem : (5,b.factorization 5) ∈ primeCoordinates b := by rw [coords]; simp
    exact (mem_primeCoordinates.mp mem).1
  have seven : 7 ≤ q := by
    obtain ⟨k,hk⟩ := oddQ
    omega
  apply tailFits_of_sorted (by decide)
  · intro x mem
    rcases List.mem_append.mp mem with before | last
    · exact lower x before
    · have eq := List.mem_singleton.mp last
      simpa only [eq] using seven
  · intro x mem
    rcases List.mem_append.mp mem with before | last
    · have localMem := inBase x before
      exact ⟨(primeCoordinates_prime_pos localMem).1,primeCoordinates_odd oddB localMem,
        (primeCoordinates_prime_pos localMem).2⟩
    · have eq := List.mem_singleton.mp last
      subst x
      exact ⟨prime,oddQ,positive⟩
  · rw [List.pairwise_append]
    exact ⟨order,by simp,fun x mem y last => by simpa [List.mem_singleton.mp last] using max x mem⟩

private theorem coprimeWithDivisorSum {b q e : ℕ} (v : b.factorization 3=4)
    (twoFive : 2≤b.factorization 5) (bPos : 0<b) (odd : Odd b) (prime : q.Prime) (repeatPower : 2≤e)
    (primitive : ∀ d ∈ (b*q^e).properDivisors,d.Deficient)
    {E : ℤ} (pos : 0<E) (small : E=2 ∨ E=7 ∨ E=11 ∨ E=22)
    (divides : (Nat.gcd (sigma 1 b) (2*b) : ℤ) ∣ E) : b.Coprime (sigma 1 b) := by
  have p3 := (Nat.prime_three.pow_dvd_iff_le_factorization bPos.ne').mpr v.ge
  have p5 := (Nat.prime_five.pow_dvd_iff_le_factorization bPos.ne').mpr twoFive
  have seed := (by decide : (3^4:ℕ).Coprime (5^2)).mul_dvd_of_dvd_of_dvd p3 p5
  have qPower := prime.one_lt.trans_le (Nat.le_self_pow (by omega : e≠0) q)
  have bad {p : ℕ} (which : p=7 ∨ p=11) (pDvd : p∣b) : False := by
    have cop : (3^4*25:ℕ).Coprime p := by rcases which with rfl | rfl <;> decide +kernel
    have d : 3^4*25*p∣b := cop.mul_dvd_of_dvd_of_dvd seed pDvd
    have lt : 3^4*25*p < b*q^e := (Nat.le_of_dvd bPos d).trans_lt (lt_mul_of_one_lt_right bPos qPower)
    have defic := primitive _ (Nat.mem_properDivisors.mpr ⟨d.trans (dvd_mul_right _ _),lt⟩)
    rcases which with rfl | rfl
    · exact (productNotDeficient (xs:=[(3,4),(5,2),(7,1)])
      (by unfold PrimeCoordinates; decide +kernel) (by decide +kernel)) defic
    · exact (productNotDeficient (xs:=[(3,4),(5,2),(11,1)])
      (by unfold PrimeCoordinates; decide +kernel) (by decide +kernel)) defic
  have seven : b.Coprime 7 := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr (bad (Or.inl rfl))).symm
  have eleven : b.Coprime 11 := ((by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr (bad (Or.inr rfl))).symm
  have co : b.Coprime E.toNat := by
    rcases small with rfl | rfl | rfl | rfl
    · exact odd.coprime_two_right
    · exact seven
    · exact eleven
    · exact odd.coprime_two_right.mul_right eleven
  let g := Nat.gcd b (sigma 1 b)
  have gB : g∣b := Nat.gcd_dvd_left _ _
  have gS : g∣sigma 1 b := Nat.gcd_dvd_right _ _
  have link : g ∣ Nat.gcd (sigma 1 b) (2*b) := Nat.dvd_gcd gS (dvd_mul_of_dvd_right gB _)
  have gE : g∣E.toNat := by
    have linkInt : (g:ℤ) ∣ (Nat.gcd (sigma 1 b) (2*b) : ℤ) := by exact_mod_cast link
    have result : (g:ℤ) ∣ (E.toNat:ℤ) := by rw [Int.toNat_of_nonneg pos.le]; exact linkInt.trans divides
    exact_mod_cast result
  have both : g ∣ b.gcd E.toNat := Nat.dvd_gcd gB gE
  rw [co.gcd_eq_one] at both
  exact Nat.dvd_one.mp both

private theorem candidateCoordinates
    {b q e : ℕ} (value : b.factorization 3=4)
    (twoFive : 2 ≤ b.factorization 5) (base : 1 < b) (prime : q.Prime) (coprime : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q) (repeatPower : 2 ≤ e)
    (odd : Odd (b*q^e)) (primitive : ∀ d∈(b*q^e).properDivisors,d.Deficient)
    (many : 5 < (b*q^e).primeFactors.card) (count : (b*q^e).primeFactors.card = 7)
    (smallDeficiency : 0 < (b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ))
    (primeEq : (q : ℤ) = 2*(∑ d ∈ b.properDivisors, (d : ℤ))/
      ((b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ))+2)
    (bound : b*q^e < 10^21)
    (gcdDivides : (Nat.gcd (sigma 1 b) (2*b) : ℤ) ∣ (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ))
    (excessPositive : 0 < (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ))
    (excessValues : let E : ℤ := (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ)
      E=2 ∨ E=7 ∨ E=11 ∨ E=22) :
    ∃ ys : Coordinates, primeCoordinates b = (3,b.factorization 3)::(5,b.factorization 5)::ys ∧
      ys.length = 4 ∧ TailFits 7 (ys++[(q,e)]) ∧
      (3^4*5^b.factorization 5)*number ys = b ∧
      Candidate ((3^4*5^b.factorization 5)*number ys) ((121*powerSum 5 (b.factorization 5))*divisorSum ys) q e := by
  let E : ℤ := (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ)
  change E=2 ∨ E=7 ∨ E=11 ∨ E=22 at excessValues
  have excessSmall : (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ) < 315 := by
    change E < 315
    rcases excessValues with eq | eq | eq | eq <;> omega
  have bPos : 0 < b := by omega
  have three : 3 ∣ b := (Nat.prime_three.dvd_iff_one_le_factorization bPos.ne').mpr (by omega)
  have fivePos : 1 ≤ b.factorization 5 := by omega
  have five : 5 ∣ b := (Nat.prime_five.dvd_iff_one_le_factorization bPos.ne').mpr fivePos
  have oddB : Odd b := odd.of_dvd_nat (dvd_mul_right _ _)
  have oddQ : Odd q := odd.of_dvd_nat ((dvd_pow_self _ (by omega)).trans (dvd_mul_left _ _))
  obtain ⟨ys,coords⟩ := baseCoordinates oddB three five
  have fits := appendedFits coords oddB oddQ prime (by omega : 0 < e) largest
  have cardinal : (b*q^e).primeFactors.card = b.primeFactors.card+1 := by
    rw [Nat.primeFactors_mul bPos.ne' (pow_ne_zero _ prime.ne_zero),
      Nat.primeFactors_prime_pow (by omega : e ≠ 0) prime, Finset.union_singleton]
    apply Finset.card_insert_of_notMem
    intro mem
    exact (Nat.lt_irrefl _ ) (largest q mem)
  have baseCard := primeCoordinates_length b
  rw [coords] at baseCard
  have numCoordinates : number (primeCoordinates b) = b := primeCoordinates_prod bPos.ne'
  have num : 3^b.factorization 3*(5^b.factorization 5*number ys) = b := by
    simpa only [coords,number_cons] using numCoordinates
  have numLeft : (3^b.factorization 3*5^b.factorization 5)*number ys = b := by
    rw [Nat.mul_assoc,num]
  have enoughFactors : (b*q^e).primeFactors.card = ys.length+3 := by
    simp only [List.length_cons] at baseCard
    omega
  have isCoordinates : PrimeCoordinates (primeCoordinates b) :=
    ⟨fun _ mem => (primeCoordinates_prime_pos mem).1, primeCoordinates_pairwise b⟩
  have sumB : divisorSum (primeCoordinates b) = sigma 1 b := by
    rw [divisorSum_eq isCoordinates,numCoordinates,sigma_one_apply]
  rw [coords,divisorSum, List.map_cons,List.map_cons,List.prod_cons,List.prod_cons] at sumB
  change powerSum 3 (b.factorization 3)*(powerSum 5 (b.factorization 5)*divisorSum ys) = _ at sumB
  have sumMul : sigma 1 (b*q^e) = sigma 1 b * OddWeirdFourCertificateTerminal.powerSum q e := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (coprime.pow_right _),sigma_one_apply_prime_pow prime,
      samePowerSum,powerSum_eq_sum]
  have co := coprimeWithDivisorSum value twoFive bPos oddB prime repeatPower primitive excessPositive excessValues gcdDivides
  have partNat : sigma 1 b = (∑ d ∈ b.properDivisors, d) + b := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have part := congrArg (fun x : ℕ => (x : ℤ)) partNat
  push_cast at part
  have candidate : Candidate b (sigma 1 b) q e := by
    refine ⟨co,?_,?_,?_,bound,?_,?_⟩
    · omega
    · exact_mod_cast (show (sigma 1 b : ℤ) < 2*(b : ℤ) by linarith)
    · convert primeEq using 2 <;> congr 1 <;> linarith
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b * OddWeirdFourCertificateTerminal.powerSum q e : ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b * OddWeirdFourCertificateTerminal.powerSum q e : ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+315
        by rw [← sumMul]; linarith)
  have numberEq : (3^4*5^b.factorization 5)*number ys = b := by
    simpa only [← value] using numLeft
  have sumEq : (121*powerSum 5 (b.factorization 5))*divisorSum ys = sigma 1 b := by
    rw [value] at sumB
    rw [Nat.mul_assoc]
    exact sumB
  exact ⟨ys,coords,by omega,fits,numberEq,by rw [numberEq,sumEq]; exact candidate⟩

end OddWeirdFourCertificateArithmetic

namespace OddWeirdFourCertificateArithmetic
open OddWeirdFourCertificateCoordinates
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
  #[(0x5555,2), (0xaaaa,2), (0x55555555,4), (0xaaaaaaaa,4), (0x5555555555555555,8), (0xaaaaaaaaaaaaaaaa,8), (0x55555555555555555555555555555555,16), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16), (0x5555555555555555555555555555555555555555555555555555555555555555,32), (0x1830,2), (0xc18,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,32), (0xc60,2), (0x300,2), (0x180,2), (0x630,2)],
  #[(0x618,2), (0x60c,2), (0x600,2), (0x3060,2), (0x1860,2), (0x3180,2), (0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555,64), (0x618c,2), (0x18c,2), (0xc060,2), (0x180c,2), (0x8630,2), (0xc180,2), (0x183,2), (0x60,2), (0x6183,2)],
  #[(0xc0c,2), (0xc030,2), (0x1800,2), (0x6300,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,64), (0x1830c6,3), (0xc6,2), (0xc6030,3), (0x181,2), (0x30618,3), (0x3180c0,3), (0x1863,2), (0xc18630,3), (0xc183,2), (0x3186,2), (0x306,2)],
  #[(0x3183,2), (0x30,2), (0x18c3,2), (0x183060,3), (0x1806,2), (0xc0,2), (0x183030,3), (0xc181,2), (0x18c060,3), (0x180c03,3), (0x18c0,2), (0x555555,3), (0x6181,2), (0x618c06,3), (0x60c3,2), (0xc60300,3)],
  #[(0xc03,2), (0x6180,2), (0xc18c,2), (0xc186,2), (0x186,2), (0xc3,2), (0x18060,3), (0x18018c,3), (0x1860c0,3), (0x30c18,3), (0xc3060,3), (0x3030,2), (0x60618,3), (0x186060,3), (0x18030,3), (0xc1863,3)],
  #[(0x5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555,128), (0x18180,3), (0xc00c,2), (0x3063,2), (0xc6000,3), (0xc6183,3), (0x60030,3), (0x60c3,3), (0x318630,3), (0x555555555555555555555555,12), (0x180c0c,3), (0x6030,2), (0x180630,3), (0xc03030,3), (0xc18300,3), (0xc1860,3)],
  #[(0xc0c3,2), (0xc00,2), (0xc600,3), (0x1860c6,3), (0x18300c,3), (0x3060c0,3), (0x181830,3), (0xc18060,3), (0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555,160), (0xc600630,4), (0xc60c3,3), (0xc,2), (0x300c0,3), (0x30c,2), (0x303060,3), (0x60c3180,4)],
  #[(0x18630180,4), (0x30618c3,4), (0xc063,2), (0xc18630,4), (0x1818,2), (0x618c060,4), (0x1806060,4), (0xc18186,3), (0x618c06018c,5), (0xc60300c6,4), (0x630c0,3), (0xc186300,4), (0x603,2), (0x618183,3), (0xc06,2), (0x18c00183,4)],
  #[(0x6183,3), (0x183183,3), (0xaaaaaaaaaaaa,6), (0x1830600,4), (0x18630,3), (0x60c30,3), (0x1803,2), (0xc000c3,3), (0xc6000c18,5), (0x63,2), (0x600c18630,5), (0x18183,3), (0x60300,3), (0x18186,3), (0xc603030,4), (0xc1830,3)],
  #[(0xc18180,3), (0xc1806,3), (0x3003186,4), (0x1830c,3), (0xc0600,3), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,24), (0xc30630,3), (0x300618,3), (0x618030,3), (0x618c3060,4), (0x60060,3), (0xc0c00c6,4), (0x30060c3,4), (0x3186060,4), (0xf5555555,4), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,128)],
  #[(0x30c0186,4), (0x318018,3), (0x1863018060,5), (0xc0301806,4), (0x60c0,3), (0x180c03030,5), (0x60c3186,4), (0x180c6,3), (0x183060030618,6), (0x618180,3), (0x30060c31863018060,9), (0xc0301806060060,7), (0xc1800c600630,6), (0x180c03180c0c,6), (0x18600c,3), (0x830c,2)],
  #[(0xc181830c,4), (0x301806060,5), (0x630c18c,4), (0xc03018060600600c1863,10), (0x18018c00,4), (0xc18630c0,4), (0x60c31806,5), (0x18183060c,5), (0x60030618c,5), (0x180060c3,4), (0x5555555555555555555555555555555555555555,20), (0xd5555555,4), (0xc60300c1830,6), (0xc0c0306,4), (0x6183030,4), (0x30c60,3)],
  #[(0x300c0c00c,5), (0x618c000c,4), (0x180c03180c0c183060030618,12), (0x60063,3), (0x303060c3,4), (0xc1800c6006300060c0,9), (0x18063003,4), (0x1830c60180c03030,8), (0x1830c600,4), (0xc18030,3), (0x1830c618c06,6), (0x60c318060300c0c00c,10), (0x3180c0c183,5), (0x18c06060,4), (0x183060c0,4), (0x6300,3)],
  #[(0x60030618c0301806060,10), (0x30618c000c,6), (0x60300c0c,4), (0x18183060c0,5), (0x1863018063,5), (0xc60300c1830018c,8), (0xc0030618,4), (0xc18c180,4), (0x180c0180,4), (0x30603,3), (0x18306003180,6), (0x18c06060c18300,7), (0x1830c6000618c060,8), (0xc61831830,5), (0xc18c180c0030618,8), (0x5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555,176)],
  #[(0xc306,2), (0xc18063,3), (0xc18630c0c180,6), (0xc1800c6006300060c0c18630c0c180,15), (0x18183060c0060c318060300c0c00c,15), (0x618186,3), (0x63003,3), (0x630c0c183,5), (0x30618c3030603,7), (0x600c18630c60300,8), (0x3180c03180c0c183,8), (0x1860c60c0600,6), (0xc01830c6,5), (0x60c318060300c0c,8), (0x18063018183060c0,8), (0x18001863018063,7)],
  #[(0xc6000618c06018c,8), (0x180c0180c18063,7), (0x18c00183030618c3030603,11), (0xc1800c6006300060c0c18630c0c180c60300,18), (0xc03018060600600c18630c60300c1830018c,18), (0xc18c180c0030618c000c3,11), (0x18c303,3), (0x180c0180c180630c6030,10), (0x180c03060c,5), (0x18183060c0060c318060300c0c00c01830c618c06,21), (0x180c0030618c000c,8), (0x1830c6000618c06018c06060c18300,15), (0x318018c00,5), (0x1863018063018183060c0,11), (0xc30630c18c,6), (0x180060c318001863018063,11)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .scan 25640839575 51254924336 1951 1
private def z0 : Certificate := (decode 4096 (inflate 89 0x10e97e9a230fc34764d389d5aab51ec064b872084b022a0387c7eaf09b3f26cf3e00438194c980000d189ab0e6b1abec41874c8e318076d87302610c897830b519680e8d4a63002314c01ef6880c98ceac31090d04c16086c3d8d0ec481abec6a20057bdf)).1
private def s1 : State := .scan 25897034475 51766620752 1933 1
private def z1 : Certificate := (decode 4096 (inflate 82 0x369368bdba54188543ef389ba9821b49a3d2f3b438c003030a94d0e8111a2502536b8f52e8522184329912b94824b36630321e188a5fa3018918c37d419001a151a86c7e1e00c73029b09a569e3d316364e5f1091562c20399e587bdf)).1
private def s2 : State := .scan 26281326825 52534165376 1921 1
private def z2 : Certificate := (decode 4096 (inflate 86 0x18dcf88d3c190a9381a5f189568658189161c0dc3cdd9a8323035ab151f0057a3f35a18021b5aa9c4a8018c6d3beda6904c2314c01c38c710a9510195f0180e3a06035b229420000eb5970c446931e8ac8819159f002ef120645e1b26c7b057bdf)).1
private def s3 : State := .scan 26409424275 52790013584 1909 1
private def z3 : Certificate := (decode 4096 (inflate 75 0x44a2bf2fbda67b5698e4265920357eff09e4c5e91658a5768335be526390d6347a82600679eabbfb963401190c4b21b1f94cd633909081a13239300f40068ed1624188644b7f096044f52030c48d8000980187bdf)).1
private def s4 : State := .scan 27562301325 55092647456 1863 1
private def z4 : Certificate := (decode 4096 (inflate 87 0x44187f8e7c565fa688c3f0d1d934e2756aad47b0192e1c8212c08a80e1f1fabc26cfc9b3cf8010e065326000034626ac39ac6afb1061d3238c601db61cc09843225e0c2d465a03a35298c008c53007bda2032633ab0c424341305821b0f630057bdf)).1
private def s5 : State := .scan 27690398775 55348495664 1863 1
private def z5 : Certificate := (decode 4096 (inflate 87 0x44187f8e7c565fa688c3f0d1d934e2756aad47b0192e1c8212c08a80e1f1fabc26cfc9b3cf8010e065326000034626ac39ac6afb1061d3238c601db61cc09843225e0c2d465a03a35298c008c53007bda2032633ab0c424341305821b0f630057bdf)).1
private def s6 : State := .scan 27818496225 55604343872 1833 1
private def z6 : Certificate := (decode 4096 (inflate 74 0x355f33044e6539a3caea361a5182f552bec421f1e6352a9e06b24240d64afcc61d60879826ba18a61a31c4a430e1338cc5722f35a450e623099d6c194485300012a61803526090c72f818875143185855347bdf)).1
private def s7 : State := .scan 28202788575 56371888496 1823 1
private def z7 : Certificate := (decode 4096 (inflate 75 0x52f55f33044e6539a3caea361a5182f552bec421f1e6352a9e06b24240d64afcc61d60879826ba18a61a31c4a430e1338cc5722f35a450e623099d6c194485300012a61803526090c72f81887514318585450dfdf)).1
private def s8 : State := .scan 28330886025 56627736704 1823 1
private def z8 : Certificate := (decode 4096 (inflate 75 0x52f55f33044e6539a3caea361a5182f552bec421f1e6352a9e06b24240d64afcc61d60879826ba18a61a31c4a430e1338cc5722f35a450e623099d6c194485300012a61803526090c72f81887514318585450dfdf)).1
private def s9 : State := .scan 29483763075 58930370576 1727 1
private def z9 : Certificate := (decode 4096 (inflate 63 0x7e7b5f2fbda67b5698e4265920357eff09e4c5e91658a5768335be526390d6347a82600679eabbfb963401190c4b21b1f94cd633909081a13239300f40068ed16241886019ebdf)).1
private def s10 : State := .scan 30380445225 60721308032 1625 1
private def z10 : Certificate := (decode 4096 (inflate 66 0x3f5eae87a6bd3aaa6c2fb18894658158e3494070d91522a5a9fb616a942a44969533a5599811e01e3618c08748e9721be536597789ca9871e185a8314ed8478c1658c8629315c4e341fdf)).1
private def s11 : State := .scan 30892835025 61744700864 1579 1
private def z11 : Certificate := (decode 4096 (inflate 64 0x61e03d7fbe3eabe66089cca734795d46c34a305eaa57d8843e3cc6a553c0d648481ac95f98c3ac10f304d74314c3463894861c267198ae45e6b48a1cc46133ad832890a6067ab368)).1
private def s12 : State := .scan 31020932475 62000549072 1567 1
private def z12 : Certificate := (decode 4096 (inflate 76 0x652d8163c0c3adffdf6fb27133fe4da2f6e95062150fbce26ea6086d268f4bced0e3000c0c2a5343a0446894094dae3d4ba1488610ca644ae52092cd98c0c87862297e8c0624630df50640068546a1b1f0367ab368)).1
private def s13 : State := .scan 31405224825 62768093696 1529 1
private def z13 : Certificate := (decode 4096 (inflate 68 0xc44627e5ff7ebd5d0f4d7a7554d85f631128cb02b1c69280e1b22a454b53f6c2d52854892d2a674ab33023c03c6c31810e91d2e437ca6cb2ef139530e3c30b50629db08f182cac037ceeb368)).1
private def s14 : State := .scan 31661419725 63279790112 1499 1
private def z14 : Certificate := (decode 4096 (inflate 57 0x10daed7ec1a0eeffff3daf97ded33dab4c72132c901abf7f84f262f48b2c52bb419adf2931c86b1a3d4130033cf55dfdcb1a008c862590d8fca66ac037ceeb368)).1
private def s15 : State := .scan 21349575 42641368 2001 2
private def z15 : Certificate := (decode 4096 (inflate 91 0xc2f9f7b4cf6ad31c84cb24067a95610588c44a32c0ac71a4a0386c8a9152d4fd8f50b55c6225199098e1d239863a1d44cd86036d5dd160c74601c94070d91521800d752ab05056043254c0894406eaa82aae810d91451bd0555c3a6b451ec020480060f677ba)).1
private def s16 : State := .scan 21349575 42641368 1933 2
private def z16 : Certificate := (decode 4096 (inflate 92 0xaa6c2fb18894658158e3494070d91522a5a9fb616a9420c19e070785aae620089cfa9b72a7592f126064a98112df677cf409154cf50785ab001098830fb3f7b4cf6ad31c84cb2406afcc9ab048415b3b72a7592f126064a98112df677cf400deee050830a35eb04)).1
private def s17 : State := .scan 21349575 42641368 1861 2
private def z17 : Certificate := (decode 4096 (inflate 95 0x45e5565f348a273ea6dca9d64bc498192a6044b7d9df3d024553034262330c8bd605162c0327bdaf97ded33dab4c72132c901abf7f84f262f1460ba955019265a690ab148e234f0642a4e0697c6255a19606245870370f3766a0c8c0d6ac51857a558b46e690a0037cab04)).1
private def s18 : State := .scan 21349575 42641368 1783 2
private def z18 : Certificate := (decode 4096 (inflate 115 0x432730d18446b1348558a4711a78321527034be312ad0cb03122c381b879bb35064606b562a3e00af47e6ac15ec0375168b802699aa7f571125b34e0191101dc24730c743a899b0c51f8988a18323b6a0360fc0f583458b00c86eabe66089cca734795d46c34a305eaa57d8843e3cc6a553c0d648481832ea81c16495203b54ab04)).1
private def s19 : State := .scan 21349575 42641368 1753 2
private def z19 : Certificate := (decode 4096 (inflate 75 0x43af719ba53a2f2ab2f9a45139f536e54eb25e24c0c9530225becef9e8122a981a1311986461549036140186ddd660d163061e69c0e576be5f7b4cf6ad31c84cb2406afdfe13c98bd22cb14aed04f4aacac918fbb)).1
private def s20 : State := .scan 21349575 42641368 1723 2
private def z20 : Certificate := (decode 4096 (inflate 85 0x16e8e5ee3374a745e5565f348a273ea6dca9d64bc498192a6044b7d9df3d024553034262330c8c2a9206c280244c36ac0a111640301811394fd31125b34e0191101dc24730c743a899b0c51f8988a18323b6a0360fc18bb0c486eaa85c918fbb)).1
private def s21 : State := .scan 21349575 42641368 1657 2
private def z21 : Certificate := (decode 4096 (inflate 100 0x1fc00d1184c761939868c223589a42ac52388d3c190a9381a5f189568658189161c0dc3cdd9a8323035ab151f0057a3f35a18021b5aa9c4a8018c683cab04834222c5606457130e31fe7b5f2fbda67b5698e4265920357eff09e4c5e91658a5768335be526380303c1e172461ce4fb04)).1
private def s22 : State := .scan 21349575 42641368 1597 2
private def z22 : Certificate := (decode 4096 (inflate 100 0x8efaff7c7d57ccc113994e68f2ba8d869460bd54afb1087c798d4aa781ac90903592bf31875821e609ae8629868c71290c33d2aa0305cfe5a853594e1f85f4c4496cd3806444077091cc31d0ea266c3147e2622860c8eda80d83f062ec3560c58ec3c6b6c34c12e0f4073eb00c0073d02)).1
private def s23 : State := .scan 21349575 42641368 1543 2
private def z23 : Certificate := (decode 4096 (inflate 127 0xc2ef10a4e5ab77398de4072f855cefd510c5c7f1cf8acbf4d1187e1a3b269c4ead55a8f60325c390425811501c3e3f5784d9f93679f0021c0ca64c000068c4d587358d5f620c3a64718c03b6c39803781e573f43a0683bbfffcf6be5f7b4cf6ad31c84cb2406afdfe13c98bd22cb14aed066b7ca4c721ac68f504c00cf3d577f72c6879550383e7d876d03b560102)).1
private def s24 : State := .scan 21349575 42641368 1471 2
private def z24 : Certificate := (decode 4096 (inflate 78 0x7559a8c9fa558116472ff5dc7430617d2a9592e065b25f36b0603d7fbe3eabe66089cca734795d46c34a305eaa57d8843e3cc6a553c0d648481ac95f98c3ac10f304d74314c3463894861c267198ae45c1f682c07cab04)).1
private def s25 : State := .scan 21349575 42641368 1231 2
private def z25 : Certificate := (decode 4096 (inflate 157 0x18b8fe02efa55415cc6f7eb60314e8bc5642797f2aa0aad133fdba80adc6227d3f6cd4347f5541d76ab7f9da4c0397c2ae77ea8e191ef5804191a5f7dac180c0e66e0074630bf9558282aad94bf7bd04c145e148430377ac020c912fbed613aa2f0a42180be7a0c7f4bbf9d8008f472212e864663b549e8051a3f5541d58627fb75019488c4fcbfe1faaa03055bbcdfe769901aed09bb8bdab0463a7df6b0604d00d1d850fe087673bf9d8180fc02b306)).1
private def s26 : State := .scan 21349575 42641368 1171 2
private def z26 : Certificate := (decode 4096 (inflate 117 0x11084ce0191101dc24730c743a899b0c51f8988a18323b6a0360fc18bb0d583163b0f1adb0d304b80d4f854aef95a186318c0cd0d2612c0035f2237ea74b6450f0c6ba979184cd646300006247438e80e400099062251884c7c3110878618f0382c2f3ead4f3fdba80af00c30016fc0d76db7f9da3d33018fcab022b3acfeeef00373d02)).1
private def s27 : State := .scan 21349575 42641368 1123 2
private def z27 : Certificate := (decode 4096 (inflate 174 0x2ad31c84cb2406afdfe13c98bd22cb14aed066b7ca4c721ac68f504c00cf3d577f72c68023218964363f299ac67212103426472601e800d1da2c48310c896fe12c089ea4061891b000130c2c8d8726fe4700d9eacc1aa059303fddd1cb6c44077091cc31d0ea266c3147e2622860c8eda80d83f062ec3560c58ec3c6b6c34c12e0353e152bbe568618c63033434984b000d7c88dfa9d2d9143c31aea5e461335918c0001891d0e3a0390002641889462131f0c4421f3a7ac0205686003dfcec0307e0102)).1
private def s28 : State := .scan 21349575 42641368 1087 2
private def z28 : Certificate := (decode 4096 (inflate 159 0x43e3cc6a553c0d648481ac95f98c3ac10f304d74314c3463894861c267198ae45e6b48a1cc46133ad832890a6000254c3006a4c1218e5f0310ea28630b0aa6c983121004325b0a90b022ac6e7c4e1d74379560d503bb0dfebbbf57eff09e4c5e91658a5768335be526390d6347a82600679eabbfb963401190c4b21b1f94cd633909081a13239300f40068ed1624188644b7f096044f52030c48d80009861646c3937f2399a30af7755030b0dfebbc78c5eb02)).1
private def s29 : State := .scan 21349575 42641368 1051 2
private def z29 : Certificate := (decode 4096 (inflate 152 0x8703299300001a313561cd6357d8830e991c6300edb0e604c21912f0616a32d01d1a94c6004629803ded1019319d5862121a0982c10d87b1a1d890357d8d448c798311db5cd58618918180c015ed40aed61fbed61488a5768335be526390d6347a82600679eabbfb963401190c4b21b1f94cd633909081a13239300f40068ed1624188644b7f096044f52030c48d80009861646c3937f2399a8bc5406033d2ab059f7d91dfe7606005eb02)).1
private def s30 : State := .scan 21349575 42641368 1021 2
private def z30 : Certificate := (decode 4096 (inflate 135 0x4b6abbfb963401190c4b21b1f94cd633909081a13239300f40068ed1624188644b7f096044f52030c48d80009861646c3937f2399a8bc54070d8e31830315e956b3088b178c8ff77466474b90df29b2cbbc4e54c38f0c2d418a76c23c60b2c6431498ae271b4586c723f6b87c37095f9b30181188a980001896c422b4131c624da486d2d8d3aa8981806f2aeea11162b1847efb581806fbb)).1
private def s31 : State := .scan 21349575 42641368 991 2
private def z31 : Certificate := (decode 4096 (inflate 116 0x1c46fd4e96c8a1e18d752f23099ac8c60000c48e871d01c8001320c44a31098f862210f9d432233101db62e00ba447641886060f4aa81c1e48d933bfcec00a1cc46133ad832890a6000254c3006a4c1218e5f0310ea28630b0aa6c983121004325b0a90b022ac6e7c4e1c1895c326ac089cba19720f2ab2b2455ac53efd6c4406fbb)).1
private def s32 : State := .scan 25370271225 50714240192 1955 1
private def z32 : Certificate := (decode 4096 (inflate 84 0x9b45edd2a0c42a1f79c4dd4c10da4d1e979da1c600181854a6874088d128129b5c7a9742910c2194c895ca41259b318190f0c452fd180c48c61bea0c800d0a8d4363f0f00639814d84d2b4f1e98b1b272f8848ab16101ccf2c0c18030dfdf)).1
private def s33 : State := .scan 26020235475 52012386272 1933 1
private def z33 : Certificate := (decode 4096 (inflate 82 0x369368bdba54188543ef389ba9821b49a3d2f3b438c003030a94d0e8111a2502536b8f52e8522184329912b94824b36630321e188a5fa3018918c37d419001a151a86c7e1e00c73029b09a569e3d316364e5f1091562c20399e587bdf)).1
private def s34 : State := .scan 26280221175 52531644704 1921 1
private def z34 : Certificate := (decode 4096 (inflate 86 0x18dcf88d3c190a9381a5f189568658189161c0dc3cdd9a8323035ab151f0057a3f35a18021b5aa9c4a8018c6d3beda6904c2314c01c38c710a9510195f0180e3a06035b229420000eb5970c446931e8ac8819159f002ef120645e1b26c7b057bdf)).1
private def s35 : State := .scan 26670199725 53310532352 1905 1
private def z35 : Certificate := (decode 4096 (inflate 79 0x7ccc113994e68f2ba8d869460bd54afb1087c798d4aa781ac90903592bf31875821e609ae8629868c71290c384ce3315c8bcd69143988c2675b0651214c0004a98600d4982431cbe0621d450c616154d930624200863057bdf)).1
private def s36 : State := .scan 26800192575 53570161568 1893 1
private def z36 : Certificate := (decode 4096 (inflate 73 0x1daf97ded33dab4c72132c901abf7f84f262f48b2c52bb419adf2931c86b1a3d4130033cf55dfdcb1a008c862590d8fca66b19c84840d0991c9807a0034768b120c43225bf84b0227a90186246c0000c57bdf)).1
private def s37 : State := .scan 27970128225 55906824512 1833 1
private def z37 : Certificate := (decode 4096 (inflate 74 0x355f33044e6539a3caea361a5182f552bec421f1e6352a9e06b24240d64afcc61d60879826ba18a61a31c4a430e1338cc5722f35a450e623099d6c194485300012a61803526090c72f818875143185855347bdf)).1
private def s38 : State := .scan 28100121075 56166453728 1823 1
private def z38 : Certificate := (decode 4096 (inflate 75 0x52f55f33044e6539a3caea361a5182f552bec421f1e6352a9e06b24240d64afcc61d60879826ba18a61a31c4a430e1338cc5722f35a450e623099d6c194485300012a61803526090c72f81887514318585450dfdf)).1
private def s39 : State := .scan 28230113925 56426082944 1823 1
private def z39 : Certificate := (decode 4096 (inflate 75 0x52f55f33044e6539a3caea361a5182f552bec421f1e6352a9e06b24240d64afcc61d60879826ba18a61a31c4a430e1338cc5722f35a450e623099d6c194485300012a61803526090c72f81887514318585450dfdf)).1
private def s40 : State := .scan 28620092475 57204970592 1789 1
private def z40 : Certificate := (decode 4096 (inflate 74 0x28176f4d7a7554d85f631128cb02b1c69280e1b22a454b53f6c2d52854892d2a674ab33023c03c6c31810e91d2e437ca6cb2ef139530e3c30b50629db08f182cb190c5262b89c6d161b1c8fdae1f0dc257debdf)).1
private def s41 : State := .scan 28750085325 57464599808 1783 1
private def z41 : Certificate := (decode 4096 (inflate 84 0xc25faa218b8fe39f1597e9a230fc34764d389d5aab51ec064b872084b022a0387c7eaf09b3f26cf3e00438194c980000d189ab0e6b1abec41874c8e318076d87302610c897830b519680e8d4a63002314c01ef6880c98ceac310909857bdf)).1
private def s42 : State := .scan 29920020975 59801262752 1643 1
private def z42 : Certificate := (decode 4096 (inflate 73 0x16ffefb7d93899ff26d17b74a8310a87de71375304369347a5e768718006061529a1d022344a04a6d71ea5d0a4430865322572904966cc60643c3114bf4603123186fa83200342a350d8fc3c018e60450dfdf)).1
private def s43 : State := .scan 30829970925 61618667264 1545 1
private def z43 : Certificate := (decode 4096 (inflate 58 0x290c3d0777fff9ed7cbef699ed5a6390996480d5fbfc279317a4596295da0cd6f9498e4358d1ea098019e7aaefee58d00464312c86c7e53358ce4180336ac02b368)).1
private def s44 : State := .scan 31349942325 62657184128 1499 1
private def z44 : Certificate := (decode 4096 (inflate 57 0x10daed7ec1a0eeffff3daf97ded33dab4c72132c901abf7f84f262f48b2c52bb419adf2931c86b1a3d4130033cf55dfdcb1a008c862590d8fca66ac037ceeb368)).1
private def s45 : State := .scan 31479935175 62916813344 1489 1
private def z45 : Certificate := (decode 4096 (inflate 67 0xc2cf7488c4fcbfefd7aba1e9af4eaa9b0bec622519605638d2501c364548a96a7ed85aa50a9125a54ce956660478078d863021d23a5c86f94d965de272a61c78616a0c53b611e37ceeb368)).1
private def s46 : State := .scan 21665475 43271536 1987 2
private def z46 : Certificate := (decode 4096 (inflate 106 0x308c08e4fcc113994e68f2ba8d869460bd300f50185ac265d9fbda67b5698e43ec01752aa16b06361a31128cb02b1c69280e1b22a454a78bd805660c809c0322203b848e618e87513361bddc120c5601f62cf79c4dd4c10db6e7ab25831d18072501c3430f582162310fba00dab022c182e80f8120dabba)).1
private def s47 : State := .scan 21665475 43271536 1867 2
private def z47 : Certificate := (decode 4096 (inflate 110 0x265f8e7c565fa688c3f0d1d934e2756aad47b0192e1c8212c08a80e1f1f1e956b30684160c13faf4eaa9b0bec622519605638d2501c364548a96a7ed85aa508306781e5616b09fd7a44c60042a4b669c0322203b848e618e875133618a3f101f00acc20b10e8efa3ef699ed5a6390996480cf52ac1210809787e7759)).1
private def s48 : State := .scan 21665475 43271536 1801 2
private def z48 : Certificate := (decode 4096 (inflate 94 0x2ede9af4eaa9b0bec622519605638d2501c364548a96a7ed85aa50a9125a506f77048b15ad9ec9c4cff9368bdba54188543ef389ba9821b49a3d2f3b438c003030a94b1d5503922ae6345d17ccc113994e68f2ba8d869460bd54afb1087c798c0c1819f059585ab0fb04)).1
private def s49 : State := .scan 21665475 43271536 1753 2
private def z49 : Certificate := (decode 4096 (inflate 102 0x19cbe576be5f7b4cf6ad31c84cb2406afdfe13c98bd22cb146f60a0f2455c4a21f4c4496cd3806444077091cc31d0ea266c3147e2622860c8eda80d836f4060f245643efd510c5c7f1cf8acbf4d1187e1a3b269c4ead55a8f60325c390425811501c3e3f5784d9d82875541e48c30c07e0102)).1
private def s50 : State := .scan 21665475 43271536 1723 2
private def z50 : Certificate := (decode 4096 (inflate 70 0x3f3daf97ded33dab4c72132c901abf7f84f262f48b2c52bb413d2ab0595922aea260607b7d93899ff26d17b74a8310a87de71375304369347a5e768718006061529a1d02234406ba9558283c918fbb)).1
private def s51 : State := .scan 21665475 43271536 1657 2
private def z51 : Certificate := (decode 4096 (inflate 90 0x187effcf6be5f7b4cf6ad31c84cb2406afdfe13c98bd22cb14aed066b7ca4b050eaa83c2e48ac0c48e4d0d6300e5f0ab9dfaa218b8fe39f1597e9a230fc34764d389d5aab51ec064b872084b022a0387c7eaf09b3f26cf3e004381aea5560a172461ce4fb04)).1
private def s52 : State := .scan 21665475 43271536 1621 2
private def z52 : Certificate := (decode 4096 (inflate 97 0x15bb9cc6f20397c2ae77ea8862e3f8e7c565fa688c3f0d1d934e2756aad47b0192e1c8212c08a80e1f1fabc26cfc9b3cf8010e065326000034601f3b8241a1116407fff3daf97ded33dab4c72132c901abf7f84f262f48b2c52bb419adf2931c86b180f01cac2e48b00c005eb02)).1
private def s53 : State := .scan 21665475 43271536 1567 2
private def z53 : Certificate := (decode 4096 (inflate 116 0x9065e5d0c8cc77e00688c263b0c9cc346111ac4d2156291c469e0c8549c0d2f8c4ab432c0c48b0e06e1e6ecd419181ad58a8f802bd1f9ad0c010dad54e25400c6369df6888c57b59a87966263faf0be98892d9a700c8880ee1239863a1d44cd8628fc4c450c191db501b07e0c5d86ac18b1d878d6d869be77502c1818c181bb560102)).1
private def s54 : State := .scan 21665475 43271536 1531 2
private def z54 : Certificate := (decode 4096 (inflate 147 0xc23e039065e5d0c8cc77e00688c263b0c9cc346111ac4d2156291c469e0c8549c0d2f8c4ab432c0c48b0e06e1e6ecd419181ad58a8f802bd1f9ad0c010dad54e25400c6369df6d348261181ec0375502b4c6ef10a4e5ab77398de4072f855cefd510c5c7f1cf8acbf4d1187e1a3b269c4ead55a8f60325c390425811501c3e3f5784d9f93679f0021c0ca64c000068c4d587358d5f620c3a63051f3b83540ac0c18185eb02)).1
private def s55 : State := .scan 21665475 43271536 1481 2
private def z55 : Certificate := (decode 4096 (inflate 66 0x2a791a8cfa99aea9fd785f4c4496cd3806444077091cc31d0ea266c3147e2622860c8eda80d83f062ec3560c58ec3c6b6c34c12e0353e152bbe568618c63033423d825a237670c1f60102)).1
private def s56 : State := .scan 21665475 43271536 1459 2
private def z56 : Certificate := (decode 4096 (inflate 87 0x44819999a01a3b0a8a6628553c65ec072793c4e397b8cdd29d1795597cd2289cfa9b72a7592f126064a98112df677cf409154c0d0988cc3230aa481b0a00914663f098f4ea40300669ecd998b8631cc09cc963c0c18185d4aa80c16179f5581dab00)).1
private def s57 : State := .scan 21665475 43271536 1231 2
private def z57 : Certificate := (decode 4096 (inflate 159 0x46363e962bfb050555b797ef73071f392b00acdfb00ac95cba7f7748644c684cc6f20397c2ae77e9429df4aa80c1d5e0a7fb75031b98de4072f855cefc087fee97c5f7dac1812c98de4072f855cf28ff2aee8e6977f3b0610a06747d55630bbdd4aa80c1d56d45fbdcc130875bffa0617baa07077c8bdfad8000025b1d854533142a9df04ef5aca80befb584398191a898df58272b3dfad831c2af92b062fe76573b1fddcc39a98c18fd9dab53efb58bd6b306)).1
private def s58 : State := .scan 21665475 43271536 1153 2
private def z58 : Certificate := (decode 4096 (inflate 129 0x18b065f631128cb02b1c69280e1b22a454b53f6c2d52854892d2a674ab33023c03c6c31810e91d2e437ca6cb2ef139530e3c30b50629db08f182cb190c5262b89c6d161b1c8fdae1f0dc257e6cc0604622a60000625b108ad04c7183d60a0b0bcfab1dcff6ea018115993ea02ab61afdee60b2c46b13485001ded52ac10ee377f3b263aa96e7a085f46bfd770a1bb54ab04)).1
private def s59 : State := .scan 21665475 43271536 1093 2
private def z59 : Certificate := (decode 4096 (inflate 176 0xa454b53f6c2d52854892d2a674ab33023c03c6c31810e91d2e437ca6cb2ef139530e3c30b50629db08f182cb190c5262b89c6d161b1c8fdae1f0dc257e6cc0604622a60000625b108ad04c71893690061e81e573eaf041fdef1f034498d389d5aab51ec064b872084b022a0387c7eaf09b3f26cf3e00438194c980000d189ab0e6b1abec41874c8e318076d87302610c897830b519680e8d4a63002314c01ef6880c98ceac31090d04c16086c3d8d0ec481abec6a2463cc1807c0205683300dfebb890373d02)).1
private def s60 : State := .scan 21665475 43271536 1063 2
private def z60 : Certificate := (decode 4096 (inflate 160 0x8ec279317a4596295da0cd6f9498e4358d1ea098019e7aaefee58d00464312c86c7e53358ce42420684c8e4c03d001a3b45890621912dfc258113d480c312360002618591b0e4dfc8e66a2e315ec1aa0d047bf9d922a5e77cf409154c0d0988cc3230aa481b0a00914663f098f4ea40300669ecd998b8631cc09cc963d4a9f000311a9b06225e0aa4e330c06044e90038c4d4011794c44194bc4c32450f3050e19149d48e2b09a2b54ab04835410a0f7f3b06fbb)).1
private def s61 : State := .scan 21665475 43271536 1033 2
private def z61 : Certificate := (decode 4096 (inflate 153 0xc1800245198fc263d3a900c019a7b36662e18c730273258f52a7c000c46a6c1889782a938cc3018113a400e31350045e53110652f130c9143cc1438645275238ac266b20ac478c01b6a956a07931bfd760694d0e8111a2502536b8f52e8522184329912b94824b36630321e188a5fa3018918c37d419001a151a86c7e1e00c73029b09a569e3d316364e5f1091562c20399e58183086456750a8f531861800baa0305cfab4287f7b9806fbb)).1
private def s62 : State := .scan 21665475 43271536 997 2
private def z62 : Certificate := (decode 4096 (inflate 135 0x6fee58d00464312c86c7e53358ce42420684c8e4c03d001a3b45890621912dfc258113d480c312360002618591b0e4dfc8e66a2f1501c3638c6c083e010484459124f7f3b292188e4358d1ea098019e7aaefee58d00464312c86c7e53358ce42420684c8e4c03d001a3b45890621912dfc258113d480c312360002618591b0e4dfc8e66a2f1501c3638de80e56172455bbc3efd6c035eb02)).1
private def s63 : State := .scan 21665475 43271536 967 2
private def z63 : Certificate := (decode 4096 (inflate 107 0x4761e00c73029b09a569e3d316364e5f1091562c20399e58183086456750a8f5318722a5c2bba18908618eaac141648b21cbfdba868544a3218964363f299ac67212103426472601e800d1da2c48310c896fe12c089ea4061891b000130c2c8d8726fe47335178a80e1b1c636041f0284458b6d47fbb98fbb)).1
private def s64 : State := .scan 25217217675 50407978544 1955 1
private def z64 : Certificate := (decode 4096 (inflate 84 0x9b45edd2a0c42a1f79c4dd4c10da4d1e979da1c600181854a6874088d128129b5c7a9742910c2194c895ca41259b318190f0c452fd180c48c61bea0c800d0a8d4363f0f00639814d84d2b4f1e98b1b272f8848ab16101ccf2c0c18030dfdf)).1
private def s65 : State := .scan 25890874425 51753387224 1933 1
private def z65 : Certificate := (decode 4096 (inflate 82 0x369368bdba54188543ef389ba9821b49a3d2f3b438c003030a94d0e8111a2502536b8f52e8522184329912b94824b36630321e188a5fa3018918c37d419001a151a86c7e1e00c73029b09a569e3d316364e5f1091562c20399e587bdf)).1
private def s66 : State := .scan 26295068475 52560632432 1921 1
private def z66 : Certificate := (decode 4096 (inflate 86 0x18dcf88d3c190a9381a5f189568658189161c0dc3cdd9a8323035ab151f0057a3f35a18021b5aa9c4a8018c6d3beda6904c2314c01c38c710a9510195f0180e3a06035b229420000eb5970c446931e8ac8819159f002ef120645e1b26c7b057bdf)).1
private def s67 : State := .scan 26968725225 53906041112 1889 1
private def z67 : Certificate := (decode 4096 (inflate 82 0x18165f348a273ea6dca9d64bc498192a6044b7d9df3d024553034262330c8c2a9206c280245198fc263d3a900c019a7b36662e18c730273258f52a7c000c46a6c1889782a938cc3018113a400e31350045e53110652f130c91019ebdf)).1
private def s68 : State := .scan 27238187925 54444204584 1879 1
private def z68 : Certificate := (decode 4096 (inflate 81 0x11999ff26d17b74a8310a87de71375304369347a5e768718006061529a1d022344a04a6d71ea5d0a4430865322572904966cc60643c3114bf4603123186fa83200342a350d8fc3c018e60536134ad3c7a62c6c9cbe2122ac585ebdf)).1
private def s69 : State := .scan 27642381975 55251449792 1863 1
private def z69 : Certificate := (decode 4096 (inflate 87 0x44187f8e7c565fa688c3f0d1d934e2756aad47b0192e1c8212c08a80e1f1fabc26cfc9b3cf8010e065326000034626ac39ac6afb1061d3238c601db61cc09843225e0c2d465a03a35298c008c53007bda2032633ab0c424341305821b0f630057bdf)).1
private def s70 : State := .scan 27777113325 55520531528 1833 1
private def z70 : Certificate := (decode 4096 (inflate 74 0x355f33044e6539a3caea361a5182f552bec421f1e6352a9e06b24240d64afcc61d60879826ba18a61a31c4a430e1338cc5722f35a450e623099d6c194485300012a61803526090c72f818875143185855347bdf)).1
private def s71 : State := .scan 28989695475 57942267152 1683 1
private def z71 : Certificate := (decode 4096 (inflate 74 0x3fbedf64e267fc9b45edd2a0c42a1f79c4dd4c10da4d1e979da1c600181854a6874088d128129b5c7a9742910c2194c895ca41259b318190f0c452fd180c48c61bea0c800d0a8d4363f0f00639814db20c0dfdf)).1
private def s72 : State := .scan 29124426825 58211348888 1657 1
private def z72 : Certificate := (decode 4096 (inflate 79 0x5ec072793c4e397b8cdd29d1795597cd2289cfa9b72a7592f126064a98112df677cf409154c0d0988cc3230aa481b0a00914663f098f4ea40300669ecd998b8631cc09cc963d4a9f000311a9b06225e0aa4e330c06067ab368)).1
private def s73 : State := .scan 29259158175 58480430624 1649 1
private def z73 : Certificate := (decode 4096 (inflate 75 0x5bffbedf64e267fc9b45edd2a0c42a1f79c4dd4c10da4d1e979da1c600181854a6874088d128129b5c7a9742910c2194c895ca41259b318190f0c452fd180c48c61bea0c800d0a8d4363f0f00639811431eeeb368)).1
private def s74 : State := .scan 29663352225 59287675832 1605 1
private def z74 : Certificate := (decode 4096 (inflate 65 0x63faf0be98892d9a700c8880ee1239863a1d44cd8628fc4c450c191db501b07e0c5d86ac18b1d878d6d869825c06a7c2a577cad0c318c60668693096001af911bf53a5b2287e7ab368)).1
private def s75 : State := .scan 29798083575 59556757568 1587 1
private def z75 : Certificate := (decode 4096 (inflate 84 0x884ba19198efc00d1184c761939868c223589a42ac52388d3c190a9381a5f189568658189161c0dc3cdd9a8323035ab151f0057a3f35a18021b5aa9c4a8018c6d3beda6904c2314c01c38c710a9510195f0180e3a06035b229420067ab368)).1
private def s76 : State := .scan 31010665725 61978493192 1461 1
private def z76 : Certificate := (decode 4096 (inflate 85 0x38c4b8196c90c7c0720cbcba19198efc00d1184c761939868c223589a42ac52388d3c190a9381a5f189568658189161c0dc3cdd9a8323035ab151f0057a3f35a18021b5aa9c4a8018c6d3beda6904c2314c01c38c710a9512401b6ac02b368)).1
private def s77 : State := .scan 22455225 44846956 1933 2
private def z77 : Certificate := (decode 4096 (inflate 83 0x7cbef699ec4862eac165557310044e7d4db953ac9789303254c00f40f2ab0d24ac190a9381a5f189568658f5dd2018d669c0322203b848c62bd2ac1a2e30be7de18061baab05055800fef0c030df05055643f0d1d005080c0f9d9be7706)).1
private def s78 : State := .scan 22455225 44846956 1831 2
private def z78 : Certificate := (decode 4096 (inflate 88 0xc5c7f1cf8acbf4d1187e1a3b269c4ead55a8f603257c6a95775082c43a20c3fc73e2b2fd34461f868ec9a713ab556a3d80c967ab3082c0327bdaf97ded33dab4c720186f60a0b0b5654e8df33044e6539a3caea361a51800cf52ad66113dc18ddab59)).1
private def s79 : State := .scan 22455225 44846956 1777 2
private def z79 : Certificate := (decode 4096 (inflate 88 0x8bec7d35e9d553617d8c44a32c0ac71a4a0386c8a9152d4fdb0a0c37cee2c806369755f33044e6539a3caea361a5182f552bec400cf52ac58b123035443171fc73e2b2fd34461f868ec9a713ab556a3d80c970c180d752aa039585ab00c0143b560102)).1
private def s80 : State := .scan 22455225 44846956 1723 2
private def z80 : Certificate := (decode 4096 (inflate 91 0x180c15ee3eabe66089cca734795d46c34a305eaa57d8843e3cc6060c0c2ea5560a0b24560180d1d0071f55f33044e6539a3caea361a5182f552bec421f1e633d601048b200c129fa6224b669c0322203b848e618e875133618a3f12c59e81458b03003b560102)).1
private def s81 : State := .scan 22455225 44846956 1657 2
private def z81 : Certificate := (decode 4096 (inflate 73 0x3063002ebdbe3eabe66089cca734795d46c34a305eaa57d8843e3cc6a553c0d6484bd611169f48a1feef6fb27133fe4da2f6e95062150fbce26ea6086d268f4bced0e3000c0c2a52c75560a0f2461ce4fb04)).1
private def s82 : State := .scan 22455225 44846956 1621 2
private def z82 : Certificate := (decode 4096 (inflate 101 0x18cbd80e4f2789c72f719ba53a2f2ab2f9a45139f536e54eb25e24c0c9530225becef9e8122a981a131198646156d0db56010284458ad1e8efc00d1184c761939868c223589a42ac52388d3c190a9381a5f189568658189161c0dc3cdd9a8323035ab151f0057a3e7ac142e48b00c005eb02)).1
private def s83 : State := .scan 22455225 44846956 1567 2
private def z83 : Certificate := (decode 4096 (inflate 91 0x52d8163c0c3adffdf6fb27133fe4da2f6e95062150fbce26ea6086d268f4bced0e3000c0c2a5343a0446894094802c261752ab050785c91594b604463f09fffe7b5f2fbda67b5698e4265920357eff09e4c5e91658a57682036ac1a11162c1818c181bb560102)).1
private def s84 : State := .scan 22455225 44846956 1531 2
private def z84 : Certificate := (decode 4096 (inflate 123 0x4761514cc50aa78cbd80e4f2789c72f719ba53a2f2ab2f9a45139f536e54eb25e24c0c9530225becef9e8122a981a13119864615490361401228cc7e131ecf540ad31bbc429396addce637901cbe1573bf5443171fc73e2b2fd34461f868ec9a713ab556a3d80c970e410960454070f8fd5e1367e4d9e7c0087032993007ceeb30684458ac0c18185eb02)).1
private def s85 : State := .scan 22455225 44846956 1471 2
private def z85 : Certificate := (decode 4096 (inflate 133 0xccccd00d1d854533142a9e32f60393c9e271cbdc66e94e8bcaacbe69144e7d4db953ac9789303254c0896fb3be7a048aa60684c466191855240d850048a331f84c7a7520180334f6637cef75502b00e1f67ba44627e5ff7ebd5d0f4d7a7554d85f631128cb02b1c69280e1b22a454b53f6c2d52854892d2a674ab33023c03c6c31810e91d2e437c0c1be7706a815a6406871873d02)).1
private def s86 : State := .scan 22455225 44846956 1447 2
private def z86 : Certificate := (decode 4096 (inflate 131 0xec90f63426810da1c8296c0b1e061d6ffefb7d93899ff26d17b74a8310a87de71375304369347a5e768718006061529a1d022344a04a6d71ea5d0a4430865322572904966cc6061e95582cae7d60c090cca2921decdac180f5fef8faaf998227329cd1e5751b0d28c17aa95f6210f8f31a954f035921206b257e630eb043cc135d0c530d18e252186181be0b2b9f560603f3b)).1
private def s87 : State := .scan 22455225 44846956 1405 2
private def z87 : Certificate := (decode 4096 (inflate 69 0x308c44e2f3401caf23519f5335d53faf0be98892d9a700c8880ee1239863a1d44cd8628fc4c450c191db501b07e0c5d86ac18b1d878d6d869825c06a7c2a577cad0c00c3d825a0b063851f4ab02)).1
private def s88 : State := .scan 22455225 44846956 1201 2
private def z88 : Certificate := (decode 4096 (inflate 146 0x75ad46cc18614fbaa070755a697ef730033d5d0c534dfb3bdd364befb584b407f003446131d864e61a300387dd595558f17ef7305bffbed1fb5601ba3ea5dfcec01c3aab44885272d5bb98ddeb00ac95d427f77302ef10a4e5ab6027f40e0aab702fdefe59052d8163c0805047f2ad65c05f7dac1811330426ef10b68fe030557af1fedd406f66d602faaa0abc79bfcec00005962e197d2a968b37f9d800317a9560906)).1
private def s89 : State := .scan 22455225 44846956 1093 2
private def z89 : Certificate := (decode 4096 (inflate 129 0x17d8c44a32c0ac71a4a0386c8a9152d4fdb0b54a15224b4a99d2accc08f00f1b0c6043a474b90df29b2cbbc4e54c38f0c2d418a76c23c60b2c6431498ae271b4586c723f6b87c37095f9b30181188a980001896c422b4131c601e55acda0d8f77f3b2cac0d63f95503558757ef7303021d52e560c76f52ad65f0df7dac23515e97b271337e9560caf2fbed610930bd4ab59)).1
private def s90 : State := .scan 22455225 44846956 1067 2
private def z90 : Certificate := (decode 4096 (inflate 91 0x43b134eb25e24c0c9530225becef9e8122a981a13119864615490361401228cc7e131e9d480600cd3d9b33170c639813992c7a953e0006235360c44bc1549c66180c089d2007189a8022f298883297898648a1e60a1c32293a91c55eb59b41583e7f7730cfb3b)).1
private def s91 : State := .scan 22455225 44846956 1051 2
private def z91 : Certificate := (decode 4096 (inflate 170 0x610ea266c3147e2622860c8eda80d83f062ec3560c58ec3c6b6c34c12e0353e152bbe568618c63033434984b000d7c88dfa9d2d9143c31aea5e461335918c0001891d0e3a0390002641889462131f0c4421f3a8644662f5b43581efe7601bcd2501c364548a96a7ed85aa50a9125a54ce956660478078d863021d23a5c86f94d965de272a61c78616a0c53b611e305963218a4c57138da2c36391fb5c3e1b84afcd980c08c454c0000c4b62115a098e3126d200c3d8285e7d66817fb753f00)).1
private def s92 : State := .scan 22455225 44846956 1021 2
private def z92 : Certificate := (decode 4096 (inflate 170 0x21d23035ab151f0057a3f35a18021b5aa9c4a8018c6d3beda6904c2314c01c38c710a9510195f0180e3a06035b229420000eb5970c446931e8ac8819159f002ef120645e1b26c7d0807400c5a407120c4a236c601eee0d502b2f07efb584af3766a0c8c0d6ac547c015e8fcd6860086d6aa712a00631b4efb69a41308c530070e31c42a5440657c06038e8180d6c8a5080003ad65c3111a4c7a2b22064567c00bbc48191786c9b1f4201d00316901c48318d7ac120d502b9d07efb581806fbb)).1
private def s93 : State := .scan 22455225 44846956 991 2
private def z93 : Certificate := (decode 4096 (inflate 152 0xa18021b5aa9c4a8018c6d3beda6904c2314c01c38c710a9510195f0180e3a06035b229420000eb5970c446931e8ac8819159f002ef120645e1b26c7d0807400c5a407120c4a236c6006f73d502da61feee6001ac95f98c3ac10f304d74314c3463894861c267198ae45e6b48a1cc46133ad832890a6000254c3006a4c1218e5f0310ea28630b0aa6c983121004325b0a90b022ac6e7c4e1c1895c326ac01baab059f558f43efd6c4406fbb)).1
private def s94 : State := .scan 22455225 44846956 937 2
private def z94 : Certificate := (decode 4096 (inflate 135 0x1af911bf53a5b22878635d4bc8c266b23180003123a1c740720004c831128c4263e188843e750c88cc4076d8b802e911d9062191a31b5609068b15d663f7dac2bd4efb69a41308c530070e31c42a5440657c06038e8180d6c8a5080003ad65c3111a4c7a2b22064567c00bbc48191786c9b1f4201d00316901c4831288db1801bd01d8c187a554060f0b922acf09f7eb60c0c143b560102)).1
private def s95 : State := .scan 24541507575 49058158688 1979 1
private def z95 : Certificate := (decode 4096 (inflate 86 0xc13ea6dca9d64bc498192a6044b7d9df3d024553034262330c8c2a9206c280245198fc263d3a900c019a7b36662e18c730273258f52a7c000c46a6c1889782a938cc3018113a400e31350045e53110652f130c9143cc14386452746301eeeb368)).1
private def s96 : State := .scan 25095596175 50164733696 1973 1
private def z96 : Certificate := (decode 4096 (inflate 89 0x111a78321527034be312ad0cb03122c381b879bb35064606b562a3e00af47e6b4300436b55389500318da77db4d209846298038718e2152a2032be0301c740c06b6452840001d6b2e1888d263d15910322b3e005de240c8bc364d8fa100e811a31eeeb368)).1
private def s97 : State := .scan 25234118325 50441377448 1955 1
private def z97 : Certificate := (decode 4096 (inflate 84 0x9b45edd2a0c42a1f79c4dd4c10da4d1e979da1c600181854a6874088d128129b5c7a9742910c2194c895ca41259b318190f0c452fd180c48c61bea0c800d0a8d4363f0f00639814d84d2b4f1e98b1b272f8848ab16101ccf2c0c18030dfdf)).1
private def s98 : State := .scan 25926729075 51824596208 1933 1
private def z98 : Certificate := (decode 4096 (inflate 82 0x369368bdba54188543ef389ba9821b49a3d2f3b438c003030a94d0e8111a2502536b8f52e8522184329912b94824b36630321e188a5fa3018918c37d419001a151a86c7e1e00c73029b09a569e3d316364e5f1091562c20399e587bdf)).1
private def s99 : State := .scan 26619339825 53207814968 1905 1
private def z99 : Certificate := (decode 4096 (inflate 79 0x7ccc113994e68f2ba8d869460bd54afb1087c798d4aa781ac90903592bf31875821e609ae8629868c71290c384ce3315c8bcd69143988c2675b0651214c0004a98600d4982431cbe0621d450c616154d930624200863057bdf)).1
private def s100 : State := .scan 27034906275 54037746224 1889 1
private def z100 : Certificate := (decode 4096 (inflate 82 0x18165f348a273ea6dca9d64bc498192a6044b7d9df3d024553034262330c8c2a9206c280245198fc263d3a900c019a7b36662e18c730273258f52a7c000c46a6c1889782a938cc3018113a400e31350045e53110652f130c91019ebdf)).1
private def s101 : State := .scan 27727517025 55420964984 1811 1
private def z101 : Certificate := (decode 4096 (inflate 86 0x2810d18446b1348558a4711a78321527034be312ad0cb03122c381b879bb35064606b562a3e00af47e6b4300436b55389500318da77db4d209846298038718e2152a2032be0301c740c06b6452840001d6b2e1888d263d15910322b3e005ddebdf)).1
private def s102 : State := .scan 28004561325 55974252488 1763 1
private def z102 : Certificate := (decode 4096 (inflate 72 0xe3eabe66089cca734795d46c34a305eaa57d8843e3cc6a553c0d648481ac95f98c3ac10f304d74314c3463894861c267198ae45e6b48a1cc46133ad832890a6000254c3006a4c1218e5f0310ea2861ebdf)).1
private def s103 : State := .scan 28420127775 56804183744 1699 1
private def z103 : Certificate := (decode 4096 (inflate 72 0x8730399d0f4d7a7554d85f631128cb02b1c69280e1b22a454b53f6c2d52854892d2a674ab33023c03c6c31810e91d2e437ca6cb2ef139530e3c30b50629db08f182cb190c5262b89c6d161b1c8f8007bdf)).1
private def s104 : State := .scan 28558649925 57080827496 1687 1
private def z104 : Certificate := (decode 4096 (inflate 70 0x187c2fa6224b669c0322203b848e618e875133618a3f13114306476d406c1f831761ab062c761e35b61a609701a9f0a95df2b430c631819a1a4c258006be446fd4e96c8a1e18d752e151019eeeb368)).1
private def s105 : State := .scan 29805349275 59570621264 1543 1
private def z105 : Certificate := (decode 4096 (inflate 68 0x88c4fcbfefd7aba1e9af4eaa9b0bec622519605638d2501c364548a96a7ed85aa50a9125a54ce956660478078d863021d23a5c86f94d965de272a61c78616a0c53b611e30596321b6ac02b368)).1
private def s106 : State := .scan 29943871425 59847265016 1523 1
private def z106 : Certificate := (decode 4096 (inflate 66 0x2a33ea66baa7f5e17d31125b34e0191101dc24730c743a899b0c51f8988a18323b6a0360fc18bb0d583163b0f1adb0d304b80d4f854aef95a186318c0cd0d2612c0035f2220c1eceeb368)).1
private def s107 : State := .scan 30082393575 60123908768 1499 1
private def z107 : Certificate := (decode 4096 (inflate 57 0x10daed7ec1a0eeffff3daf97ded33dab4c72132c901abf7f84f262f48b2c52bb419adf2931c86b1a3d4130033cf55dfdcb1a008c862590d8fca66ac037ceeb368)).1
private def s108 : State := .scan 30497960025 60953840024 1461 1
private def z108 : Certificate := (decode 4096 (inflate 85 0x38c4b8196c90c7c0720cbcba19198efc00d1184c761939868c223589a42ac52388d3c190a9381a5f189568658189161c0dc3cdd9a8323035ab151f0057a3f35a18021b5aa9c4a8018c6d3beda6904c2314c01c38c710a9512401b6ac02b368)).1
private def s109 : State := .scan 30636482175 61230483776 1453 1
private def z109 : Certificate := (decode 4096 (inflate 64 0x30486651490ef66d60c07aff7c7d57ccc113994e68f2ba8d869460bd54afb1087c798d4aa781ac90903592bf31875821e609ae8629868c71290c384ce3315c8bcd628c36ac02b368)).1
private def s110 : State := .scan 23087025 46107292 1867 2
private def z110 : Certificate := (decode 4096 (inflate 103 0x4625565f348a273ea6dca9d64bc498183143aaa030b5654e8df33044e65390c0051aea5560b2aabde43aa9b0bec622519605626837c141d57310044e7d4db953ac93d07cee0c560042adb7d8c44a32c01bc0e0b720642a4e06978057b3b8246d80189381a5f9e81202700c1e956046018a3cabba)).1
private def s111 : State := .scan 23087025 46107292 1783 2
private def z111 : Certificate := (decode 4096 (inflate 93 0xc6d2eabe66089cca734795d46c20c181be01ba8446e3d74a745e5565f348a273ea6dca9d64bc498192a604480c19754060f0b5601a1d4e8bcaacbe69144e7d4db953ac9789303254c0030f6b3084048a2f2ab2f9a45139f536e54eb25e24c0c18a1e070b58bd60104)).1
private def s112 : State := .scan 23087025 46107292 1723 2
private def z112 : Certificate := (decode 4096 (inflate 93 0x16e8e5ee3374a745e5565f348a273ea6dca9d64bc498192a6044b7d9d0367a2c5601c36397b8cdd29d1795597cd2289cfa9b72a7592f126064a98112df00e286f9dd660d0830473097ea8862e3f8e7c565fa688c3f0d1d934e2756aad47b00033d2ab050785ac73d02)).1
private def s113 : State := .scan 23087025 46107292 1627 2
private def z113 : Certificate := (decode 4096 (inflate 113 0x30b9cc6f20397c2ae77ea8862e3f8e7c565fa688c3f0d1d934e2756aad47b0192e1c8212c08a80e1f1f07d660d16ad800312301c9e4f138e5ee3374a745e5565f348a273ea6dca9d64bc498192a6044b7d9df3d030dbb8345a7d2287fbbdbec9c4cff9368bdba54188543ef389ba9821b49a3d2f3b430f40e0b24584fdbf59)).1
private def s114 : State := .scan 23087025 46107292 1597 2
private def z114 : Certificate := (decode 4096 (inflate 79 0x54febc2fa6224b669c0322203b848e618e875133618a3f13114306476d47a5540617245850a275bb9cc6f20397c2ae77ea8862e3f8e7c565fa688c3f0d1d934e2756aad47b0192e1c8212c08a80e1f1f00ba95503cac918fbb)).1
private def s115 : State := .scan 23087025 46107292 1543 2
private def z115 : Certificate := (decode 4096 (inflate 110 0x6177885272d5bb9cc6f20397c2ae77ea8862e3f8e7c565fa688c3f0d1d934e2756aad47b0192e1c8212c08a80e1f1fabc26cfc960af4ab0684459070aa65272d5bb9cc6f20397c2ae77ea8862e3f8e7c565fa688c3f0d1d934e2756aad47b0192e1c8212c08a80e1f1fabc26cf1c1baaa070585c91876d03b560102)).1
private def s116 : State := .scan 23087025 46107292 1483 2
private def z116 : Certificate := (decode 4096 (inflate 82 0xc791a8cfa99aea9fd785f4c4496cd3806444077091cc31d0ea266c3147e2622860c8eda80d83f062ec3560c451bcaa81e7d60c6b2436bf60d0777fff9ed7cbef699ed5a6390996480d5fbfc279317a4596295d37c0375088b2073d02)).1
private def s117 : State := .scan 23087025 46107292 1453 2
private def z117 : Certificate := (decode 4096 (inflate 127 0xc0190f63426810da1c8296c0b1e061d6ffefb7d93899ff26d17b74a8310a87de71375304369347a5e768718006061529a1d022344a04a6d71ea5d0a443006ba9550382e7d57120666668068ec2a2998a154f197b01c9e4f138e5ee3374a745e5565f348a273ea6dca9d64bc498192a6044b7d9df3d024553034262330c8c2a9206c280245198fc25eb04a81806fbb)).1
private def s118 : State := .scan 23087025 46107292 1423 2
private def z118 : Certificate := (decode 4096 (inflate 131 0x4ca9967ac59ee91189f97fdfaf5743d35e9d553617d8c44a32c0ac71a4a0386c8a9152d4fdb0b54a15224b4a99d2accc08f00f1b0c6043a474b908183caacae7d575593502312e065b2431f01c832f2e864663bf003446131d864e61a3088d62690ab148e234f0642a4e0697c6255a19606245870370f3766a0c8c0d6ac547c015e8fcd6860086d6aa712a00603d07cfab06fbb)).1
private def s119 : State := .scan 23087025 46107292 1367 2
private def z119 : Certificate := (decode 4096 (inflate 80 0x855ae24c3a430ec90f63426810da1c8296c0b1e061d6ffefb7d93899ff26d17b74a8310a87de71375304369347a5e768718006061529a1d022344a04a6d71ea5d0a4430865322572904966cc6061e9558285e7d591e1807e7702)).1
private def s120 : State := .scan 23087025 46107292 1123 2
private def z120 : Certificate := (decode 4096 (inflate 157 0x17ea8862e3f8001d5fd0755a057ef730302ed5ee3e72e0627fc03745d6abfd770eea793271719bf4ab04832a4befb584cc61ffdbed812fec141d56345fbdcc1ddffe2c0c0d0fbaa0307559117ef78fd329396addce62c37eceeb2690bbf9d80ca5b02c781875bcdeeac14156e0b7f9da1cc087cb2cf740bbd601022d8e5febb8c4ba80047f2aa06b439bfced14ac305fb3b3799dfcec1842982df552bc58ff6ea00c29f552c166ff3b00000317ac02b306)).1
private def s121 : State := .scan 23087025 46107292 1051 2
private def z121 : Certificate := (decode 4096 (inflate 132 0x874fcc113994e68f2ba8d869460bd54afb1087c798d4aa781ac90903592bf31875821e609ae8629868c71290c384ce3315c8bcd69143988c2675b0651214c0004a98600d4982431cbe0621d450c616154d930624200864b61521604558d8900baa070585e7d56f75fbdeb63f569b9fedd418000711e7c542eea82aad9abf7b9850d0daf4e818637a95608aa6fbed612d0187cab04)).1
private def s122 : State := .scan 23087025 46107292 1021 2
private def z122 : Certificate := (decode 4096 (inflate 176 0x95d46c34a305eaa57d8843e3cc6a553c0d648481ac95f98c3ac10f304d74314c3463894861c267198ae45e6b48a1cc46133ad832890a6000254c3006a4c1218e5f0310ea28630b0aa6c983121004325b0a90b022ac6e7c4c028755406179f7a81dfe7601c9ed33dab4c72132c901abf7f84f262f48b2c52bb419adf2931c86b1a3d4130033cf55dfdcb1a008c862590d8fca66b19c84840d0991c9807a0034768b120c43225bf84b0227a90186246c0004c30b2361c9bf91c030f609682b2407efb581806fbb)).1
private def s123 : State := .scan 23087025 46107292 991 2
private def z123 : Certificate := (decode 4096 (inflate 166 0x30b54a15224b4a99d2accc08f00f1b0c6043a474b90df29b2cbbc4e54c38f0c2d418a76c23c60b2c6431498ae271b4586c723f6b87c37095f9b30181188a980001896c422b4131c624da486d2d8d3a3d2aa0707cfab1707f7b980c1e7a048aa60684c466191855240d850048a331f84c7a7520180334f66ccc5c318e604e64b1ea54f800188d4d83112f0552719860302274801c626a008bca6220ca5e26192287982870c8a4ea471584cd641580f2ab2b9f558983efd6c4406fbb)).1
private def s124 : State := .scan 23087025 46107292 937 2
private def z124 : Certificate := (decode 4096 (inflate 154 0x29df6d34826118a600e1c638854a880caf80c071d0301ad914a1000075acb86223498f456440c8acf80177890322f0d9363e8403a0062d20389062511b630037a03b1830f50183c2e48ab2227dfad8304701944a04a6d71ea5d0a4430865322572904966cc60643c3114bf4603123186fa83200342a350d8fc3c018e60536134ad3c7a62c6c9cbe2122ac5840733cb030610c8acea151ea630e454b06ba95582cfaad3a1f7eb60c0c143b560102)).1
private def s125 : State := .scan 24378187275 48731731664 1995 1
private def z125 : Certificate := (decode 4096 (inflate 86 0x18d669c0322203b848e618e875133618a3f13114306476d406c1f831761ab062c761e35b61a609701a9f0a95df2b430c631819a1a4c258006be446fd4e96c8a1e18d752f23099ac8c60000c48e871d01c8001320c44a31098f862210f9d4307bdf)).1
private def s126 : State := .scan 24664708575 49303924208 1979 1
private def z126 : Certificate := (decode 4096 (inflate 86 0xc13ea6dca9d64bc498192a6044b7d9df3d024553034262330c8c2a9206c280245198fc263d3a900c019a7b36662e18c730273258f52a7c000c46a6c1889782a938cc3018113a400e31350045e53110652f130c9143cc14386452746301eeeb368)).1
private def s127 : State := .scan 25094490525 50162213024 1973 1
private def z127 : Certificate := (decode 4096 (inflate 89 0x111a78321527034be312ad0cb03122c381b879bb35064606b562a3e00af47e6b4300436b55389500318da77db4d209846298038718e2152a2032be0301c740c06b6452840001d6b2e1888d263d15910322b3e005de240c8bc364d8fa100e811a31eeeb368)).1
private def s128 : State := .scan 25381011825 50734405568 1955 1
private def z128 : Certificate := (decode 4096 (inflate 84 0x9b45edd2a0c42a1f79c4dd4c10da4d1e979da1c600181854a6874088d128129b5c7a9742910c2194c895ca41259b318190f0c452fd180c48c61bea0c800d0a8d4363f0f00639814d84d2b4f1e98b1b272f8848ab16101ccf2c0c18030dfdf)).1
private def s129 : State := .scan 25954054425 51878790656 1933 1
private def z129 : Certificate := (decode 4096 (inflate 82 0x369368bdba54188543ef389ba9821b49a3d2f3b438c003030a94d0e8111a2502536b8f52e8522184329912b94824b36630321e188a5fa3018918c37d419001a151a86c7e1e00c73029b09a569e3d316364e5f1091562c20399e587bdf)).1
private def s130 : State := .scan 26097315075 52164886928 1925 1
private def z130 : Certificate := (decode 4096 (inflate 83 0x79a45139f536e54eb25e24c0c9530225becef9e8122a981a13119864615490361401228cc7e131e9d480600cd3d9b33170c639813992c7a953e0006235360c44bc1549c66180c089d2007189a8022f298883297898648a1e60a1830dfdf)).1
private def s131 : State := .scan 26813618325 53595368288 1893 1
private def z131 : Certificate := (decode 4096 (inflate 73 0x1daf97ded33dab4c72132c901abf7f84f262f48b2c52bb419adf2931c86b1a3d4130033cf55dfdcb1a008c862590d8fca66b19c84840d0991c9807a0034768b120c43225bf84b0227a90186246c0000c57bdf)).1
private def s132 : State := .scan 27529921575 55025849648 1783 1
private def z132 : Certificate := (decode 4096 (inflate 84 0xc25faa218b8fe39f1597e9a230fc34764d389d5aab51ec064b872084b022a0387c7eaf09b3f26cf3e00438194c980000d189ab0e6b1abec41874c8e318076d87302610c897830b519680e8d4a63002314c01ef6880c98ceac310909857bdf)).1
private def s133 : State := .scan 27959703525 55884138464 1727 1
private def z133 : Certificate := (decode 4096 (inflate 63 0x7e7b5f2fbda67b5698e4265920357eff09e4c5e91658a5768335be526390d6347a82600679eabbfb963401190c4b21b1f94cd633909081a13239300f40068ed16241886019ebdf)).1
private def s134 : State := .scan 28676006775 57314619824 1625 1
private def z134 : Certificate := (decode 4096 (inflate 66 0x3f5eae87a6bd3aaa6c2fb18894658158e3494070d91522a5a9fb616a942a44969533a5599811e01e3618c08748e9721be536597789ca9871e185a8314ed8478c1658c8629315c4e341fdf)).1
private def s135 : State := .scan 28962528075 57886812368 1587 1
private def z135 : Certificate := (decode 4096 (inflate 84 0x884ba19198efc00d1184c761939868c223589a42ac52388d3c190a9381a5f189568658189161c0dc3cdd9a8323035ab151f0057a3f35a18021b5aa9c4a8018c6d3beda6904c2314c01c38c710a9510195f0180e3a06035b229420067ab368)).1
private def s136 : State := .scan 29392310025 58745101184 1543 1
private def z136 : Certificate := (decode 4096 (inflate 68 0x88c4fcbfefd7aba1e9af4eaa9b0bec622519605638d2501c364548a96a7ed85aa50a9125a54ce956660478078d863021d23a5c86f94d965de272a61c78616a0c53b611e30596321b6ac02b368)).1
private def s137 : State := .scan 29535570675 59031197456 1523 1
private def z137 : Certificate := (decode 4096 (inflate 66 0x2a33ea66baa7f5e17d31125b34e0191101dc24730c743a899b0c51f8988a18323b6a0360fc18bb0d583163b0f1adb0d304b80d4f854aef95a186318c0cd0d2612c0035f2220c1eceeb368)).1
private def s138 : State := .scan 23876775 47682712 1831 2
private def z138 : Certificate := (decode 4096 (inflate 87 0x3024b3899ff26d17b74a8310a87b18067a5542d610d06562690ab148e234f0642a4e0697bd4ab048315807a2f9d6cde5582418b0609fd7a7554d85f6311261b5601ba2b4e2670df9061eb593044a234f060f677023000392c67a954c0315e959ebba)).1
private def s139 : State := .scan 23876775 47682712 1753 2
private def z139 : Certificate := (decode 4096 (inflate 84 0x914b2fd510c5c7f1cf8acbf4d1187e1a3b269c4e8186f9dd661058184c58da5d57ccc113994e4301e554060b0b58063e98892d9a700c8880fa8036ac0209088dc7ae94e8bcaacbe69144e7d4db953ac93d00a35d58285ab00c0143b54ab04)).1
private def s140 : State := .scan 23876775 47682712 1693 2
private def z140 : Certificate := (decode 4096 (inflate 57 0x3e17d31125b34e0191101dc24730c7439eb00acc1a111b9a7e7b5f2fbda67b127ac120d082c48007d0f4d7a7554d85f631128cb02b1c69287a030785ac73d02)).1
private def s141 : State := .scan 23876775 47682712 1621 2
private def z141 : Certificate := (decode 4096 (inflate 84 0xfd7aba1e9af4eaa9b0bec622519605638d2501c364548a96a436d583458c112fdf1f55f33044e6539a3caea361a5182f4c03d2ab0505922c2440c8aff7dbec9c4cff9368bdba54188543ef389ba9821b490c0057b048b16060c60007cab04)).1
private def s142 : State := .scan 23876775 47682712 1567 2
private def z142 : Certificate := (decode 4096 (inflate 77 0x14ca4e5ab77398de4072f855cefd510c5c7f1cf8acbf4d1187e1a3b269c4ead55a8f60325c390425803140ba95503cac91572018477d7fbe3eabe66089cca734795d46c34a305eaa53c5e95775162c1818c181bb560102)).1
private def s143 : State := .scan 23876775 47682712 1531 2
private def z143 : Certificate := (decode 4096 (inflate 64 0xafd8341ddfffe7b5f2fbda67b5698e4265920357eff098e3d609088b1628b4cd754febc2fa6224b669c0322203b848e618e875133618a3f131143063d4ab0284458ac0c18185eb02)).1
private def s144 : State := .scan 23876775 47682712 1471 2
private def z144 : Certificate := (decode 4096 (inflate 102 0x2312e065b2431f01c832f2e864663bf003446131d864e61a3088d62690ab148e234f0642a4e0697c6255a19606245870370f3766a0c8c0d6ac547c015e30a79559585c9159118f802bb5fb0683bbfffcf6be5f7b4cf6ad31c84cb2406afdfe13c98bd2226c36a95775088b15a6406871873d02)).1
private def s145 : State := .scan 23876775 47682712 1447 2
private def z145 : Certificate := (decode 4096 (inflate 103 0x18c0da79901aed09bbc429396addce637901cbe1573bf5443171fc73e2b2fd34461f868ec9a713ab556a3d80c970e410960454070f8fd5e1367e4d9cc0decfac181219945243bd9b58301ebfdf1f55f33044e6539a3caea361a5182f552bec421f1e6352a9e06b2426203781e561724560603f3b)).1
private def s146 : State := .scan 23876775 47682712 1381 2
private def z146 : Certificate := (decode 4096 (inflate 120 0xadc41874cb3d62cf7488c4fcbfefd7aba1e9af4eaa9b0bec622519605638d2501c364548a96a7ed85aa50a9125a54ce956660478078d863021c6f9deeaa05800464074861d921ec684d021b439052d8163c0c3adffdf6fb27133fe4da2f6e95062150fbce26ea6086d268f4bced0e3000c0c2a5343a0446894094802c26f2ac12a05831c28fb04)).1
private def s147 : State := .scan 23876775 47682712 1321 2
private def z147 : Certificate := (decode 4096 (inflate 151 0x30319998bcd0072bc8d467d4cd754febc2fa6224b669c0322203b848e618e875133618a3f13114306476d406c1f831761ab062c761e35b61a609701a9f0a0c1be7702b41b94efe7600e1b1ac25de271acccd00d1d854533142a9e32f60393c9e271cbdc66e94e8bcaacbe69144e7d4db953ac9789303254c0896fb3be7a048aa60684c466191855240d850048a331f84c7a7520180334f668b8c0df00815a0bca97faec0000849873d02)).1
private def s148 : State := .scan 23876775 47682712 1297 2
private def z148 : Certificate := (decode 4096 (inflate 173 0x14e634d98d408c4b8196c90c7c0720cbcba19198efc00d1184c761939868c223589a42ac52388d3c190a9381a5f189568658189161c0dc3cdd9a8323035ab151f0057a3f35a18021b5aa9c4a8018c6d3beda6904c2314c01879550182c2f3ebd69bfcec188d612ef138d66668068ec2a2998a154f197b01c9e4f138e5ee3374a745e5565f348a273ea6dca9d64bc498192a6044b7d9df3d024553034262330c8c2a9206c280245198fc263d3a900c019a7b36662e1893bd609682b0e8feee61801bf3b)).1
private def s149 : State := .scan 23876775 47682712 1277 2
private def z149 : Certificate := (decode 4096 (inflate 64 0x31d7c192e904c26a63aa802bb5fb0683bbfffcf6be5f7b4cf6ad31c84cb2406afdfe13c98bd22cb14aed066b7ca4c721ac68f504c00cf3d577f72c6d15ab00825a1fc9f7dac5eb00)).1
private def s150 : State := .scan 23876775 47682712 1063 2
private def z150 : Certificate := (decode 4096 (inflate 148 0x3053fab2667bd601593a8ddfcec915ee3374a745e55650327dd4aa80c1d58ba7fb750dd0f4cb4087f5540e0eb335bfced333000e4f2789c72f719ba53a2f1560bfa0395622bdfad8180022ffaf5448667fdd1614aff5dc3a9396addce63792fb54ab067a17df6b099c761514cc50aa64f754060aab5f8fdee609ac863e03900c1fd05558bc7ef78fc43c1765fcee04b34fbed61328a4843eaa81ab438ff6ea02b6076ac020906)).1
private def s151 : State := .scan 23876775 47682712 997 2
private def z151 : Certificate := (decode 4096 (inflate 120 0xac71a4a0386c8a9152d4fdb0b54a15224b4a99d2accc08f00f1b0c6043a474b90df29b2cbbc4e54c38f0c2d418a76c23c60b2c6431498ae271b4586c723f6b87c37095f9b30181188a980001896c422b4131c624da40187a030585e7d66017fb75011f06429fcaa558ed7ef7adc6000193f2aa06b61dbfced7eead883f0382ac4b6ff3b00cfb04)).1
private def s152 : State := .scan 23876775 47682712 967 2
private def z152 : Certificate := (decode 4096 (inflate 171 0x43a65920357eff09e4c5e91658a5768335be526390d6347a82600679eabbfb963401190c4b21b1f94cd633909081a13239300f40068ed1624188644b7f096044f52030c48d80009861646c3937f2399a8b8c57b5983540ca437faef1f6231dd4c10da4d1e979da1c600181854a6874088d128129b5c7a9742910c2194c895ca41259b318190f0c452fd180c48c61bea0c800d0a8d4363f0f00639814d84d2b4f1e98b1b272f8848ab16101ccf2c0c184322b3a85625ab00815a0b8c07fbb98fbb)).1
private def s153 : State := .scan 24444526275 48864066944 1995 1
private def z153 : Certificate := (decode 4096 (inflate 86 0x18d669c0322203b848e618e875133618a3f13114306476d406c1f831761ab062c761e35b61a609701a9f0a95df2b430c631819a1a4c258006be446fd4e96c8a1e18d752f23099ac8c60000c48e871d01c8001320c44a31098f862210f9d4307bdf)).1
private def s154 : State := .scan 24592525425 49159615736 1979 1
private def z154 : Certificate := (decode 4096 (inflate 86 0xc13ea6dca9d64bc498192a6044b7d9df3d024553034262330c8c2a9206c280245198fc263d3a900c019a7b36662e18c730273258f52a7c000c46a6c1889782a938cc3018113a400e31350045e53110652f130c9143cc14386452746301eeeb368)).1
private def s155 : State := .scan 25184522025 50341810904 1973 1
private def z155 : Certificate := (decode 4096 (inflate 89 0x111a78321527034be312ad0cb03122c381b879bb35064606b562a3e00af47e6b4300436b55389500318da77db4d209846298038718e2152a2032be0301c740c06b6452840001d6b2e1888d263d15910322b3e005de240c8bc364d8fa100e811a31eeeb368)).1
private def s156 : State := .scan 25480520325 50932908488 1951 1
private def z156 : Certificate := (decode 4096 (inflate 89 0x10e97e9a230fc34764d389d5aab51ec064b872084b022a0387c7eaf09b3f26cf3e00438194c980000d189ab0e6b1abec41874c8e318076d87302610c897830b519680e8d4a63002314c01ef6880c98ceac31090d04c16086c3d8d0ec481abec6a20057bdf)).1
private def s157 : State := .scan 25924517775 51819554864 1933 1
private def z157 : Certificate := (decode 4096 (inflate 82 0x369368bdba54188543ef389ba9821b49a3d2f3b438c003030a94d0e8111a2502536b8f52e8522184329912b94824b36630321e188a5fa3018918c37d419001a151a86c7e1e00c73029b09a569e3d316364e5f1091562c20399e587bdf)).1
private def s158 : State := .scan 26220516075 52410652448 1921 1
private def z158 : Certificate := (decode 4096 (inflate 86 0x18dcf88d3c190a9381a5f189568658189161c0dc3cdd9a8323035ab151f0057a3f35a18021b5aa9c4a8018c6d3beda6904c2314c01c38c710a9510195f0180e3a06035b229420000eb5970c446931e8ac8819159f002ef120645e1b26c7b057bdf)).1
private def s159 : State := .scan 26812512675 53592847616 1889 1
private def z159 : Certificate := (decode 4096 (inflate 82 0x18165f348a273ea6dca9d64bc498192a6044b7d9df3d024553034262330c8c2a9206c280245198fc263d3a900c019a7b36662e18c730273258f52a7c000c46a6c1889782a938cc3018113a400e31350045e53110652f130c91019ebdf)).1
private def s160 : State := .scan 26960511825 53888396408 1863 1
private def z160 : Certificate := (decode 4096 (inflate 87 0x44187f8e7c565fa688c3f0d1d934e2756aad47b0192e1c8212c08a80e1f1fabc26cfc9b3cf8010e065326000034626ac39ac6afb1061d3238c601db61cc09843225e0c2d465a03a35298c008c53007bda2032633ab0c424341305821b0f630057bdf)).1
private def s161 : State := .scan 27700507575 55366140368 1731 1
private def z161 : Certificate := (decode 4096 (inflate 72 0x604b7a1e9af4eaa9b0bec622519605638d2501c364548a96a7ed85aa50a9125a54ce956660478078d863021d23a5c86f94d965de272a61c78616a0c53b611e305963218a4c57138da2c36391fb5f987bdf)).1
private def s162 : State := .scan 28440503325 56843884328 1625 1
private def z162 : Certificate := (decode 4096 (inflate 66 0x3f5eae87a6bd3aaa6c2fb18894658158e3494070d91522a5a9fb616a942a44969533a5599811e01e3618c08748e9721be536597789ca9871e185a8314ed8478c1658c8629315c4e341fdf)).1
private def s163 : State := .scan 28884500775 57730530704 1567 1
private def z163 : Certificate := (decode 4096 (inflate 76 0x652d8163c0c3adffdf6fb27133fe4da2f6e95062150fbce26ea6086d268f4bced0e3000c0c2a5343a0446894094dae3d4ba1488610ca644ae52092cd98c0c87862297e8c0624630df50640068546a1b1f0367ab368)).1
private def s164 : State := .scan 29624496525 59208274664 1479 1
private def z164 : Certificate := (decode 4096 (inflate 76 0x87b1a134086d0e414b6058f030eb7ff7dbec9c4cff9368bdba54188543ef389ba9821b49a3d2f3b438c003030a94d0e8111a2502536b8f52e8522184329912b94824b36630321e188a5fa3018918c37d417ac02b368)).1
private def s165 : State := .scan 29920494825 59799372248 1439 1
private def z165 : Certificate := (decode 4096 (inflate 79 0x636271acccd00d1d854533142a9e32f60393c9e271cbdc66e94e8bcaacbe69144e7d4db953ac9789303254c0896fb3be7a048aa60684c466191855240d850048a331f84c7a7520180334f66ccc5c318e604e64b1e1ec02b368)).1
private def s166 : State := .scan 24666525 49258132 1777 2
private def z166 : Certificate := (decode 4096 (inflate 89 0x1bf9cc346111ac4d2156291c469e0c8549c0c3d9dc2100c6d2eabe66f80422371eba53a2f2ab2f9a45139f536e41e5540f2b1991062e3f8e7c565fa60f60a0eb086832b1348558a4711a79e95507b975711096f41d60c69c4ce1b3a3d2aa02ac0037a01ba)).1
private def s167 : State := .scan 24666525 49258132 1693 2
private def z167 : Certificate := (decode 4096 (inflate 79 0x7aba1e9af4eaa9b0bec62251960562683781c1e16ab93d025f0ab9dfaa218b8fe39f1597e9a230fc34764cf5acc20ac0386c72f719ba53a2f2ab2f9a45139f536e54e0c0de0b0b564378faaf9d6cdf3b81420ac0c00bd60104)).1
private def s168 : State := .scan 24666525 49258132 1621 2
private def z168 : Certificate := (decode 4096 (inflate 83 0x4663bf003446131d864e61a3088d62690ab148e234f0642a4e0697c6255a1965d006d52ac0a2c80fffe7b5f2fbda67b7cddc58ad0dc24c6f20397c2ae77ea8862e3f8e7c565fa688c3f0d1d934e2740c37cee09068416060c60007cab04)).1
private def s169 : State := .scan 24666525 49258132 1543 2
private def z169 : Certificate := (decode 4096 (inflate 98 0x295e5ff7ebd5d0f4d7a7554d85f631128cb02b1c69280e1b22a454a78875565648ac8a5758163c0c3adffdf6fb27133fe4da2f6e95062150fbce26ea6086d2430015ecee0d162b0622803d97ebd5d0f4d7a7554d85f631128cb02b1c69280e1b220c1beb3162c1818c181bb54ab04)).1
private def s170 : State := .scan 24666525 49258132 1483 2
private def z170 : Certificate := (decode 4096 (inflate 80 0x8c44e68068ec2a2998a154f197b01c9e4f138e5ee3374a745e5565f348a273ea6dca9d64bc498192a6044b7d9df3d030cd52ac1211168dd9f734cd754febc2fa6224b669c0322203b848e618e87513377400af6b3068b2073d02)).1
private def s171 : State := .scan 24666525 49258132 1453 2
private def z171 : Certificate := (decode 4096 (inflate 92 0x9a00e5791a8cfa99aea9fd785f4c4496cd3806444077091cc31d0ea266c3147e2622860c03c060f0b922ae240ccccd00d1d854533142a9e32f60393c9e271cbdc66e94e8bcaacbe69144e7d4db953ac9789303254c0896fb3be7a048aa6067a956b3088b1806fbb)).1
private def s172 : State := .scan 24666525 49258132 1423 2
private def z172 : Certificate := (decode 4096 (inflate 104 0x31c2a5606d3cc80d7684dde2149cb56ee731bc80e5f0ab9dfaa218b8fe39f1597e9a230fc34764d389d5aab51ec064b872084b022a0387c7eaf098e1be7704834222c569901a313401caf23519f5335d53faf0be98892d9a700c8880ee1239863a1d44cd8628fc4c450c1807554060f0b922b06fbb)).1
private def s173 : State := .scan 24666525 49258132 1327 2
private def z173 : Certificate := (decode 4096 (inflate 123 0x595818cccc5e680395e46a33ea66baa7f5e17d31125b34e0191101dc24730c743a899b0c51f8988a18323b6a0360fc18bb0d583163060f6010483540b0000057a1cc095c2a5606d3cc80d7684dde2149cb56ee731bc80e5f0ab9dfaa218b8fe39f1597e9a230fc34764d389d5aab51ec064b872084b022a0387c7eaf09b3f26ce606f4173eac8f0c03f59)).1
private def s174 : State := .scan 24666525 49258132 1303 2
private def z174 : Certificate := (decode 4096 (inflate 141 0x1333000e9cc69b31a811897032d9218f80e419797432331df801a23098ec32730d18446b1348558a4711a78321527034be312ad0cb03122c381b879bb35064606b562a3e00af47e6b4300436b5538950031285e956d0f44fbed615d004740d56c35577f219945243bd9b58301ebfdf1f55f33044e6539a3caea361a5182f552bec421f1e6352a9e06b24240d64afcc61d608798000c1752aa0795cfaac3f3b)).1
private def s175 : State := .scan 24666525 49258132 1291 2
private def z175 : Certificate := (decode 4096 (inflate 139 0x326d0e604ae152b0369e6406bb426ef10a4e5ab77398de4072f855cefd510c5c7f1cf8acbf4d1187e1a3b269c4ead55a8f60325c390425811501c3e3f5784d9f93679f0021c0ca64c000068c4d587350db5601682b9c8feee600000d0a91464192e904c26a63aa802bb5fb0683bbfffcf6be5f7b4cf6ad31c84cb2406afdfe13c98bd22cb14aed066b7ca4c721ac68f504df00b416992ff5d835ea55)).1
private def s176 : State := .scan 24666525 49258132 1237 2
private def z176 : Certificate := (decode 4096 (inflate 75 0x43733179a00e5791a8cfa99aea9fd785f4c4496cd3806444077091cc31d0ea266c3147e2622860c8eda80d83f062ec3560c58ec3c6b6c34c12e0353e152bbe56860061ec0209682b9e8feee90c898c181bb560102)).1
private def s177 : State := .scan 24666525 49258132 1225 2
private def z177 : Certificate := (decode 4096 (inflate 81 0x11261d21876487b1a134086d0e414b6058f030eb7ff7dbec9c4cff9368bdba54188543ef389ba9821b49a3d2f3b438c003030a94d0e8111a2502536b8f52e8522184329912b94824b36630321e188a5f802bdacda1829f7dac5ea55)).1
private def s178 : State := .scan 24666525 49258132 1033 2
private def z178 : Certificate := (decode 4096 (inflate 139 0x5dbd35e9d03c7ed583158467f774718600e3eaa380d1fb54abba5d97df6b0ad6a36727850c43eea5560a0ead753fdba83007c00d1184c761939868c2235807e7a09063015dfceca5f07d5d0893ddea5582418ae393fbb98711067fbf52a18a15fa55831718aff5dc48191d854533142a993dd50182aad7e3f7bd6c015dafb01fd0576b3dfad8c7818028b7ac00b6597faec007e7633dfad83037e0906)).1
private def s179 : State := .scan 24666525 49258132 967 2
private def z179 : Certificate := (decode 4096 (inflate 126 0x2150fbce26ea6086d268f4bced0e3000c0c2a5343a0446894094dae3d4ba1488610ca644ae52092cd98c0c87862297e8c0624630df50640068546a1b1f878031cc0a6c2695a78f4c58d9397c424558b080e6796060c219159d42b12d5acda1c00f7f3b2cba460a3dd503713bdfad8da064fcaa81ab91cff6ea023f318bcaacbe6911f9558282af536ff3b00cfb04)).1
private def s180 : State := .scan 25227168525 50426883584 1955 1
private def z180 : Certificate := (decode 4096 (inflate 84 0x9b45edd2a0c42a1f79c4dd4c10da4d1e979da1c600181854a6874088d128129b5c7a9742910c2194c895ca41259b318190f0c452fd180c48c61bea0c800d0a8d4363f0f00639814d84d2b4f1e98b1b272f8848ab16101ccf2c0c18030dfdf)).1
private def s181 : State := .scan 25379906175 50731884896 1955 1
private def z181 : Certificate := (decode 4096 (inflate 84 0x9b45edd2a0c42a1f79c4dd4c10da4d1e979da1c600181854a6874088d128129b5c7a9742910c2194c895ca41259b318190f0c452fd180c48c61bea0c800d0a8d4363f0f00639814d84d2b4f1e98b1b272f8848ab16101ccf2c0c18030dfdf)).1
private def s182 : State := .scan 25990856775 51951890144 1933 1
private def z182 : Certificate := (decode 4096 (inflate 82 0x369368bdba54188543ef389ba9821b49a3d2f3b438c003030a94d0e8111a2502536b8f52e8522184329912b94824b36630321e188a5fa3018918c37d419001a151a86c7e1e00c73029b09a569e3d316364e5f1091562c20399e587bdf)).1
private def s183 : State := .scan 26296332075 52561892768 1921 1
private def z183 : Certificate := (decode 4096 (inflate 86 0x18dcf88d3c190a9381a5f189568658189161c0dc3cdd9a8323035ab151f0057a3f35a18021b5aa9c4a8018c6d3beda6904c2314c01c38c710a9510195f0180e3a06035b229420000eb5970c446931e8ac8819159f002ef120645e1b26c7b057bdf)).1
private def s184 : State := .scan 26754545025 53476896704 1879 1
private def z184 : Certificate := (decode 4096 (inflate 81 0x11999ff26d17b74a8310a87de71375304369347a5e768718006061529a1d022344a04a6d71ea5d0a4430865322572904966cc60643c3114bf4603123186fa83200342a350d8fc3c018e60536134ad3c7a62c6c9cbe2122ac585ebdf)).1
private def s185 : State := .scan 27060020325 54086899328 1823 1
private def z185 : Certificate := (decode 4096 (inflate 75 0x52f55f33044e6539a3caea361a5182f552bec421f1e6352a9e06b24240d64afcc61d60879826ba18a61a31c4a430e1338cc5722f35a450e623099d6c194485300012a61803526090c72f81887514318585450dfdf)).1
private def s186 : State := .scan 27670970925 55306904576 1699 1
private def z186 : Certificate := (decode 4096 (inflate 72 0x8730399d0f4d7a7554d85f631128cb02b1c69280e1b22a454b53f6c2d52854892d2a674ab33023c03c6c31810e91d2e437ca6cb2ef139530e3c30b50629db08f182cb190c5262b89c6d161b1c8f8007bdf)).1
private def s187 : State := .scan 27823708575 55611905888 1687 1
private def z187 : Certificate := (decode 4096 (inflate 70 0x187c2fa6224b669c0322203b848e618e875133618a3f13114306476d406c1f831761ab062c761e35b61a609701a9f0a95df2b430c631819a1a4c258006be446fd4e96c8a1e18d752e151019eeeb368)).1
private def s188 : State := .scan 28587396825 57136912448 1579 1
private def z188 : Certificate := (decode 4096 (inflate 64 0x61e03d7fbe3eabe66089cca734795d46c34a305eaa57d8843e3cc6a553c0d648481ac95f98c3ac10f304d74314c3463894861c267198ae45e6b48a1cc46133ad832890a6067ab368)).1
private def s189 : State := .scan 29351085075 58661919008 1483 1
private def z189 : Certificate := (decode 4096 (inflate 80 0xcccd00d1d854533142a9e32f60393c9e271cbdc66e94e8bcaacbe69144e7d4db953ac9789303254c0896fb3be7a048aa60684c466191855240d850048a331f84c7a7520180334f66ccc5c318e604e64b1ea54f8001b6ac02b368)).1
private def s190 : State := .scan 29809298025 59576922944 1435 1
private def z190 : Certificate := (decode 4096 (inflate 65 0x608bcd0072bc8d467d4cd754febc2fa6224b669c0322203b848e618e875133618a3f13114306476d406c1f831761ab062c761e35b61a609701a9f0a95df2b430c631819a11ec02b368)).1
private def s191 : State := .scan 25456275 50833552 1753 2
private def z191 : Certificate := (decode 4096 (inflate 89 0x122965faa218b8fe39f1597c4462bd805660c56b08322bd2f64e267fc0c0cdaa558241900c6d2eab591e6795609068dc7ae94e8bcaacbe60c005d50383ab00d0ea745e5565f31eb0505564d6db3d8e8181f3b8115807a296b5601028ffe03d8261861eb06)).1
private def s192 : State := .scan 25456275 50833552 1657 2
private def z192 : Certificate := (decode 4096 (inflate 71 0x30fdff9ed7cbb0c15ecee0d082c0c18c008c01a300688c263b0c9cc346111ac4d2156291c469e0c854306eaa80c1616ac8ac8641a8fa6224a183d2aa030b560180d1d0071f55c5a18dd5582caaac3f59)).1
private def s193 : State := .scan 25456275 50833552 1597 2
private def z193 : Certificate := (decode 4096 (inflate 69 0x142a9e32f60393c9e271cbdc66e94e8bcaacbe69144e7d4db953ac97807c022c86aa80e1d6ffefb7d93899ff26d17b74a8310a87b18063dacc1a1080fffe7b5f2f8c306eaa80e5616b00c0073d02)).1
private def s194 : State := .scan 25456275 50833552 1531 2
private def z194 : Certificate := (decode 4096 (inflate 102 0x27d4cd754febc2fa6224b669c0322203b848e618e00a3cab068b15a6377885272d5bb9cc6f20397c2ae77ea8862e3f8e7c565fa688c3f0d1d934e2756aad005d58282c91560684c832f2e864663bf003446131d864e61a3088d62690ab148e234f0642a4e0697c6255a16f60a48aca5b00fb04)).1
private def s195 : State := .scan 25456275 50833552 1471 2
private def z195 : Certificate := (decode 4096 (inflate 70 0x2651490ef66d60c07aff7c7d57ccc113994e68f2ba8d86946087d81aa5584458ac0387d9ee91189f97fdfaf5743d35e9d553617d8c44a32c0ac71a4a0386c8a915237c02b3068b15a6406871873d02)).1
private def s196 : State := .scan 25456275 50833552 1447 2
private def z196 : Certificate := (decode 4096 (inflate 68 0x86486651490ef66d60c07aff7c7d57ccc113994e68f2ba8d869460bd548c28782c2e48b060486651490ef66d60c07aff7c7d57ccc113994e68f2ba8d869460bd548c2875560a1724560603f3b)).1
private def s197 : State := .scan 25456275 50833552 1381 2
private def z197 : Certificate := (decode 4096 (inflate 78 0x2320c97482613531d54015dafd8341ddfffe7b5f2fbda67b5698e4265920357eff098e67a090684458c003875577f219945243bd9b58301ebfdf1f55f33044e6539a3caea361a5182f552bec421f9eacc222c5831c28fb04)).1
private def s198 : State := .scan 25456275 50833552 1321 2
private def z198 : Certificate := (decode 4096 (inflate 128 0x180023a06ab61aabbf90cca2921decdac180f5fef8faaf998227329cd1e5751b0d28c17aa95f6210f8f31a954f03592120684c8037bbacd40b000004ccc003a731a6cc6a04625c0cb64863e039065e5d0c8cc77e00688c263b0c9cc346111ac4d2156291c469e0c8549c0d2f8c4ab432c0c48b0e06e1e6ecd419181ad58a8f802bd1f3d2aa0305cfaac0000849873d02)).1
private def s199 : State := .scan 25456275 50833552 1297 2
private def z199 : Certificate := (decode 4096 (inflate 120 0x63570c00001c44191ecbb0e9967ac59ee91189f97fdfaf5743d35e9d553617d8c44a32c0ac71a4a0386c8a9152d4fdb0b54a15224b4a99d2accc08f00cf595cfaae150f3000007110647b2ec3a659eb167ba44627e5ff7ebd5d0f4d7a7554d85f631128cb02b1c69280e1b22a454b53f6c2d52854892d2a674ab33023c7a5560a0f9f61801bf3b)).1
private def s200 : State := .scan 25456275 50833552 1237 2
private def z200 : Certificate := (decode 4096 (inflate 145 0x1656063333179a00e5791a8cfa99aea9fd785f4c4496cd3806444077091cc31d0ea266c3147e2622860c8eda80d83f062ec3560c58ec3c6b6c34c2ea55406179f5ba4dfe76873021f378db026000004ccc003a731a6cc6a04625c0cb64863e039065e5d0c8cc77e00688c263b0c9cc346111ac4d2156291c469e0c8549c0d2f8c4ab432c0c48b0e06e1e6ecd419181ad58a8f802bd1f9ad0c010d0c1ea0395cfac73d02)).1
private def s201 : State := .scan 25456275 50833552 1213 2
private def z201 : Certificate := (decode 4096 (inflate 164 0xa5c39812b854ac0da79901aed09bbc429396addce637901cbe1573bf5443171fc73e2b2fd34461f868ec9a713ab556a3d80c970e410960454070f8fd5e1367e4d9e7c008703299300001a313561cd6357d88780f4aa81c2f3eab5a8fdef1f894b61b1ac25de271acccd00d1d854533142a9e32f60393c9e271cbdc66e94e8bcaacbe69144e7d4db953ac9789303254c0896fb3be7a048aa60684c466191855240d850048a331f84c7a7520180334e1bddda0b4297faec3f3b)).1
private def s202 : State := .scan 25456275 50833552 1171 2
private def z202 : Certificate := (decode 4096 (inflate 80 0x63f4d4677f3b00d0a8f65d874cb3d62cf7488c4fcbfefd7aba1e9af4eaa9b0bec622519605638d2501c364548a96a7ed85aa50a9125a54ce956660478078d863021d23a5c86f94d965de263143c16179f55ab47ef7301f4ab02)).1
private def s203 : State := .scan 25456275 50833552 997 2
private def z203 : Certificate := (decode 4096 (inflate 136 0x6054b9583d0b25fcaa83bd0defd6c01a1365f6fb2713301a3f3dba3635dfcec8843fa7edf64e2663f6a95609062b954feee8e30fe00688c263b0c9cc34611118a1d7eaa80e55be2f7eb6241d1f56e007283fcef7457749fddd1c885272d5bb9cc5cef580564b2457faec1830b0603d7c81faab05056e0bdfad830642bb5fb005dd50571b3dfad818002826019bd600586cbfd760143b54abba)).1
private def s204 : State := .scan 26009810775 51989700224 1933 1
private def z204 : Certificate := (decode 4096 (inflate 82 0x369368bdba54188543ef389ba9821b49a3d2f3b438c003030a94d0e8111a2502536b8f52e8522184329912b94824b36630321e188a5fa3018918c37d419001a151a86c7e1e00c73029b09a569e3d316364e5f1091562c20399e587bdf)).1
private def s205 : State := .scan 26635924575 53239953536 1893 1
private def z205 : Certificate := (decode 4096 (inflate 73 0x1daf97ded33dab4c72132c901abf7f84f262f48b2c52bb419adf2931c86b1a3d4130033cf55dfdcb1a008c862590d8fca66b19c84840d0991c9807a0034768b120c43225bf84b0227a90186246c0000c57bdf)).1
private def s206 : State := .scan 26948981475 53865080192 1823 1
private def z206 : Certificate := (decode 4096 (inflate 75 0x52f55f33044e6539a3caea361a5182f552bec421f1e6352a9e06b24240d64afcc61d60879826ba18a61a31c4a430e1338cc5722f35a450e623099d6c194485300012a61803526090c72f81887514318585450dfdf)).1
private def s207 : State := .scan 27418566825 54802770176 1747 1
private def z207 : Certificate := (decode 4096 (inflate 84 0xc7c761939868c223589a42ac52388d3c190a9381a5f189568658189161c0dc3cdd9a8323035ab151f0057a3f35a18021b5aa9c4a8018c6d3beda6904c2314c01c38c710a9510195f0180e3a06035b229420000eb5970c446931e8ac89ebdf)).1
private def s208 : State := .scan 27731623725 55427896832 1687 1
private def z208 : Certificate := (decode 4096 (inflate 70 0x187c2fa6224b669c0322203b848e618e875133618a3f13114306476d406c1f831761ab062c761e35b61a609701a9f0a95df2b430c631819a1a4c258006be446fd4e96c8a1e18d752e151019eeeb368)).1
private def s209 : State := .scan 28357737525 56678150144 1593 1
private def z209 : Certificate := (decode 4096 (inflate 85 0x11097432331df801a23098ec32730d18446b1348558a4711a78321527034be312ad0cb03122c381b879bb35064606b562a3e00af47e6b4300436b55389500318da77db4d209846298038718e2152a2032be0301c740c06b645284001eceeb368)).1
private def s210 : State := .scan 28514265975 56990713472 1579 1
private def z210 : Certificate := (decode 4096 (inflate 64 0x61e03d7fbe3eabe66089cca734795d46c34a305eaa57d8843e3cc6a553c0d648481ac95f98c3ac10f304d74314c3463894861c267198ae45e6b48a1cc46133ad832890a6067ab368)).1
private def s211 : State := .scan 29296908225 58553530112 1479 1
private def z211 : Certificate := (decode 4096 (inflate 76 0x87b1a134086d0e414b6058f030eb7ff7dbec9c4cff9368bdba54188543ef389ba9821b49a3d2f3b438c003030a94d0e8111a2502536b8f52e8522184329912b94824b36630321e188a5fa3018918c37d417ac02b368)).1
private def s212 : State := .scan 26088075 52093888 1723 2
private def z212 : Certificate := (decode 4096 (inflate 89 0x397c2ae77ea8862e3f8e7c543d82caaaea260607b7d9389980c30015e95609063048a597ea8862e3f8e78df2aab8944367bc3d2aa0eab8c6c7d32d03aaa0eac8af03951d0307b050555d1a3d4f93835d50558434192e18baa02b0991e955e07a9be7706)).1
private def s213 : State := .scan 26088075 52093888 1621 2
private def z213 : Certificate := (decode 4096 (inflate 71 0x632f60393c9e271cbdc66e94e8bcaacbe69144e7d4db90057bba8418225fbe3eabc6c6019e9550183c2d612206457fbedf64e267fc9b45c619e82420ac0c8ae261c63fcf6afe033d40e16ac950ddab59)).1
private def s214 : State := .scan 26088075 52093888 1543 2
private def z214 : Certificate := (decode 4096 (inflate 74 0x37d60c07aff7c7d57ccc113994e436d58040a2c56a50635d53faf0be98892d9a700c8880c36d58b21a2000a154f197b01c9e4f138e5ee3374a745e5565f348a273ea6dca9cf52ac120d082c1818c181bb54ab04)).1
private def s215 : State := .scan 26088075 52093888 1471 2
private def z215 : Certificate := (decode 4096 (inflate 95 0x43d8d09a04368720a5b02c781875bffbedf64e267fc9b45edd2a0c42a1f79c4dd4c0030f2ab2b248cb1a134086d0e414b6058f030eb7ff7dbec9c4cff9368bdba54188543ef389ba9801f3bdd45a3767dcd335d53faf0be98892d9a700c8880fa8036a95609162c07cab04)).1
private def s216 : State := .scan 26088075 52093888 1447 2
private def z216 : Certificate := (decode 4096 (inflate 61 0x1309a98eaa00aed7ec1a0eeffff3daf97ded33dab4c582bd9dd660d162b062680395e46a33ea66baa7f5e17d31125b34e0191101dc24730c743a880d7560b2b24560603f3b)).1
private def s217 : State := .scan 26088075 52093888 1381 2
private def z217 : Certificate := (decode 4096 (inflate 82 0x319998bcd0072bc8d467d4cd754febc2fa6224b669c0322203b848e618e875133618a3f1000de81c1e172460632654cb3d62cf7488c4fcbfefd7aba1e9af4eaa9b0bec622519605638d2501c364548a94f17b3b814222c5831c28fb04)).1
private def s218 : State := .scan 26088075 52093888 1321 2
private def z218 : Certificate := (decode 4096 (inflate 102 0x180000342a4519064ba41309a98eaa00aed7ec1a0eeffff3daf97ded33dab4c72132c901abf7f84f262e1837c020550300023d90ca30e90c3b243d8d09a04368720a5b02c781875bffbedf64e267fc9b45edd2a0c42a1f79c4dd4c10da4d1e979da1c600181854a58f03cfaac0000849873d02)).1
private def s219 : State := .scan 26088075 52093888 1297 2
private def z219 : Certificate := (decode 4096 (inflate 119 0x460610c600000d0a91464192e904c26a63aa802bb5fb0683bbfffcf6be5f7b4cf6ad31c84cb2406afdfe13c98bd22ca1833aab0505cfab226188e5ae6d0e604ae152b0369e6406bb426ef10a4e5ab77398de4072f855cefd510c5c7f1cf8acbf4d1187e1a3b269c4ead55a8f60325c390425811501c3e3f5784d9d82875540e0b9f61801bf3b)).1
private def s220 : State := .scan 26088075 52093888 1237 2
private def z220 : Certificate := (decode 4096 (inflate 115 0x32826389002cac0c66662f3401caf23519f5335d53faf0be98892d9a700c8880ee1239863a1d44cd8628fc4c450c191db501b07e0c5d86ac18b1830f4aa81e573eac223fdba80adc6227171843180000342a4519064ba41309a98eaa00aed7ec1a0eeffff3daf97ded33dab4c72132c901abf7f84f262f48b2860cf07cfac73d02)).1
private def s221 : State := .scan 26088075 52093888 1213 2
private def z221 : Certificate := (decode 4096 (inflate 144 0x910025b0d8d612ef138d66668068ec2a2998a154f197b01c9e4f138e5ee3374a745e5565f348a273ea6dca9d64bc498192a6044b7d9df3d024553034262330c8c2a9206c280245198fc263d3a06035d50bcfaacd23f7bc7e210f3000007110647b2ec3a659eb167ba44627e5ff7ebd5d0f4d7a7554d85f631128cb02b1c69280e1b22a454b53f6c2d52854892d2a674ab33023c03c6da9ab5983540b2897faec3f3b)).1
private def s222 : State := .scan 26088075 52093888 1171 2
private def z222 : Certificate := (decode 4096 (inflate 123 0x48a320c97482613531d54015dafd8341ddfffe7b5f2fbda67b5698e4265920357eff09e4c5e91658a5768335be526390d6347a82600679eabbf63c16179f7193dfad8c78000d0a91464192e904c26a63aa802bb5fb0683bbfffcf6be5f7b4cf6ad31c84cb2406afdfe13c98bd22cb14aed066b7ca4c721ac68f504c00d75406179f55ae47ef7301f4ab02)).1
private def s223 : State := .scan 26088075 52093888 1151 2
private def z223 : Certificate := (decode 4096 (inflate 83 0xe24c3a430ec90f63426810da1c8296c0b1e061d6ffefb7d93899ff26d17b74a8310a87de71375304369347a5e768718006061529a1d022344a04a6d71ea5d0a4430865322572904966cc60643c31ae1ec0209682b3e8feee60185eb00)).1
private def s224 : State := .scan 26797191525 53561969384 1863 1
private def z224 : Certificate := (decode 4096 (inflate 87 0x44187f8e7c565fa688c3f0d1d934e2756aad47b0192e1c8212c08a80e1f1fabc26cfc9b3cf8010e065326000034626ac39ac6afb1061d3238c601db61cc09843225e0c2d465a03a35298c008c53007bda2032633ab0c424341305821b0f630057bdf)).1
private def s225 : State := .scan 27112143825 54190877048 1789 1
private def z225 : Certificate := (decode 4096 (inflate 74 0x28176f4d7a7554d85f631128cb02b1c69280e1b22a454b53f6c2d52854892d2a674ab33023c03c6c31810e91d2e437ca6cb2ef139530e3c30b50629db08f182cb190c5262b89c6d161b1c8fdae1f0dc257debdf)).1
private def s226 : State := .scan 27584572275 55134238544 1699 1
private def z226 : Certificate := (decode 4096 (inflate 72 0x8730399d0f4d7a7554d85f631128cb02b1c69280e1b22a454b53f6c2d52854892d2a674ab33023c03c6c31810e91d2e437ca6cb2ef139530e3c30b50629db08f182cb190c5262b89c6d161b1c8f8007bdf)).1
private def s227 : State := .scan 27899524575 55763146208 1657 1
private def z227 : Certificate := (decode 4096 (inflate 79 0x5ec072793c4e397b8cdd29d1795597cd2289cfa9b72a7592f126064a98112df677cf409154c0d0988cc3230aa481b0a00914663f098f4ea40300669ecd998b8631cc09cc963d4a9f000311a9b06225e0aa4e330c06067ab368)).1
private def s228 : State := .scan 28529429175 57020961536 1571 1
private def z228 : Certificate := (decode 4096 (inflate 68 0xc6ffbf5eae87a6bd3aaa6c2fb18894658158e3494070d91522a5a9fb616a942a44969533a5599811e01e3618c08748e9721be536597789ca9871e185a8314ed8478c1658c86292315eceeb368)).1
private def s229 : State := .scan 28686905325 57335415368 1545 1
private def z229 : Certificate := (decode 4096 (inflate 58 0x290c3d0777fff9ed7cbef699ed5a6390996480d5fbfc279317a4596295da0cd6f9498e4358d1ea098019e7aaefee58d00464312c86c7e53358ce4180336ac02b368)).1
private def s230 : State := .scan 29474286075 58907684528 1125 1
private def z230 : Certificate := (decode 4096 (inflate 82 0x1876487b1a134086d0e414b6058f030eb7ff7dbec9c4cff9368bdba54188543ef389ba9821b49a3d2f3b438c003030a94d0e8111a2502536b8f52e8522184329912b94824b36630321e188a5fa3018918c03caa81c16179f55bcc7ef7)).1
private def s231 : State := .scan 26246025 52408972 1723 2
private def z231 : Certificate := (decode 4096 (inflate 79 0x3025bd0f4d7a740c30baa079555d44c0c0f6fb27133018603d95564378faa96b577458184c58da5d53050f0183b024719ba53a2f2a89b0dab062c48c0d510c5c6723dac95ad9ec0c31f04ab98d14306f801806eab06bbe7706)).1
private def s232 : State := .scan 26246025 52408972 1621 2
private def z232 : Certificate := (decode 4096 (inflate 76 0x1c3adffdf6fb27133fe4da2f6e18a3e77068415a3d1df801a23098ec32730d18446b1348558a4711a7832147a5541e16b0910322bfdf6fb27133fe4d8c28d754060b0b5845c0003e17d2c40d7540616ac950ddab59)).1
private def s233 : State := .scan 26246025 52408972 1543 2
private def z233 : Certificate := (decode 4096 (inflate 107 0x47c0720cbcba19198efc00d1184c761939868c223589a42ac52388d3c190a9381a5f188ab3e01028b20e154ca4e5ab77398de4072f855cefd510c5c7f1cf8acbf4d1187e1a3a006f4916160000625d0c8cc77e00688c263b0c9cc346111ac4d2156291c469e0c8549c0c3d2ac120d082c1818c181bb54ab04)).1
private def s234 : State := .scan 26246025 52408972 1471 2
private def z234 : Certificate := (decode 4096 (inflate 84 0x9945243bd9b58301ebfdf1f55f33044e6539a3caea23d8241a2c60a9e46a33ea66baa7f5e17d31125b34e0191101dc2473006185d50183c9157550048401439052d8163c0c3adffdf6fb27133fe4da2f6e95062150fbcbd609162c07cab04)).1
private def s235 : State := .scan 26246025 52408972 1447 2
private def z235 : Certificate := (decode 4096 (inflate 59 0x43243328a4877b36b0603d7fbe3eabe66089cca734795d46c20c1baab0595922c181219945243bd9b58301ebfdf1f55f33044e6539a3caea20c03c0f2b24560603f3b)).1
private def s236 : State := .scan 26246025 52408972 1381 2
private def z236 : Certificate := (decode 4096 (inflate 70 0x2320c97482613531d54015dafd8341ddfffe7b5f2fbda67b5698e426592033d60d088b180070eaaefe43328a4877b36b0603d7fbe3eabe66089cca734795d46c34a30019ea55814222c5831c28fb04)).1
private def s237 : State := .scan 26246025 52408972 1321 2
private def z237 : Certificate := (decode 4096 (inflate 115 0x1800003888323d9761d32cf58b3dd22313f2ffbf5eae87a6bd3aaa6c2fb18894658158e3494070d91522a5a9fb616a942a4425bd03cfab0016b9b439812b854ac0da79901aed09bbc429396addce637901cbe1573bf5443171fc73e2b2fd34461f868ec9a713ab556a3d80c970e410960454070f8f805d4aacfaac0000849873d02)).1
private def s238 : State := .scan 26246025 52408972 1297 2
private def z238 : Certificate := (decode 4096 (inflate 122 0x2f53000002666001d398d3663502312e065b2431f01c832f2e864663bf003446131d864e61a3088d62690ab148e234f0642a4e0697c6255a19606245870370f3766a0c8c0d6ac547c00c15ed66a086a0424011d0355b0d55dfc86651490ef66d60c07aff7c7d57ccc113994e68f2ba8d869460bd54afb1087c798d4aa781a120d754060b9f61801bf3b)).1
private def s239 : State := .scan 26246025 52408972 1237 2
private def z239 : Certificate := (decode 4096 (inflate 134 0x18c0c97462440096c363584bbc4e35999a01a3b0a8a6628553c65ec072793c4e397b8cdd29d1795597cd2289cfa9b72a7592f126064a98112df677cf409154c0d0988cc3230aa481b0a009130dab008241aa07813bf9d80387556db4131c4801656063333179a00e5791a8cfa99aea9fd785f4c4496cd3806444077091cc31d0ea266c3147e2622860c8eda80d836f2ab0505cfac73d02)).1
private def s240 : State := .scan 26246025 52408972 1213 2
private def z240 : Certificate := (decode 4096 (inflate 141 0x118910025b0d8d612ef138d66668068ec2a2998a154f197b01c9e4f138e5ee3374a745e5565f348a273ea6dca9d64bc498192a6044b7d9df3d024553034262330c8c2a9206c280245198fc263c1b6ac02b306a815c247f777829f40848023a06ab61aabbf90cca2921decdac180f5fef8faaf998227329cd1e5751b0d28c17aa95f6210f8f31a954f035921206b257e630eb0019eb5983540b6097faec3f3b)).1
private def s241 : State := .scan 26246025 52408972 1171 2
private def z241 : Certificate := (decode 4096 (inflate 139 0x4823d9761d32cf58b3dd22313f2ffbf5eae87a6bd3aaa6c2fb18894658158e3494070d91522a5a9fb616a942a44969533a5599811e01e3618c08748e9721be53658c14f60a179f57951fedd405780003888323d9761d32cf58b3dd22313f2ffbf5eae87a6bd3aaa6c2fb18894658158e3494070d91522a5a9fb616a942a44969533a5599811e01e3618c08748e96c1752aa179f558647ef7301f4ab02)).1
private def s242 : State := .scan 26246025 52408972 1129 2
private def z242 : Certificate := (decode 4096 (inflate 71 0x4340d8cccc5e680395e46a33ea66baa7f5e17d31125b34e0191101dc24730c743a899b0c51f8988a18323b6a0360fc18bb0d583163b0f1adb0d304b80d4f854aef91a1e95609684727df6b00c1f4ab02)).1
private def s243 : State := .scan 27764793225 55494064472 1683 1
private def z243 : Certificate := (decode 4096 (inflate 74 0x3fbedf64e267fc9b45edd2a0c42a1f79c4dd4c10da4d1e979da1c600181854a6874088d128129b5c7a9742910c2194c895ca41259b318190f0c452fd180c48c61bea0c800d0a8d4363f0f00639814db20c0dfdf)).1
private def s244 : State := .scan 28248594075 56460112016 1609 1
private def z244 : Certificate := (decode 4096 (inflate 83 0x65ab77398de4072f855cefd510c5c7f1cf8acbf4d1187e1a3b269c4ead55a8f60325c390425811501c3e3f5784d9f93679f0021c0ca64c000068c4d587358d5f620c3a64718c03b6c3981308644bc185a8cb40746a531801180367ab368)).1
private def s245 : State := .scan 28571127975 57104143712 1545 1
private def z245 : Certificate := (decode 4096 (inflate 58 0x290c3d0777fff9ed7cbef699ed5a6390996480d5fbfc279317a4596295da0cd6f9498e4358d1ea098019e7aaefee58d00464312c86c7e53358ce4180336ac02b368)).1
private def s246 : State := .scan 29216195775 58392207104 1479 1
private def z246 : Certificate := (decode 4096 (inflate 76 0x87b1a134086d0e414b6058f030eb7ff7dbec9c4cff9368bdba54188543ef389ba9821b49a3d2f3b438c003030a94d0e8111a2502536b8f52e8522184329912b94824b36630321e188a5fa3018918c37d417ac02b368)).1
private def s247 : State := .scan 29377462725 58714222952 1453 1
private def z247 : Certificate := (decode 4096 (inflate 64 0x30486651490ef66d60c07aff7c7d57ccc113994e68f2ba8d869460bd54afb1087c798d4aa781ac90903592bf31875821e609ae8629868c71290c384ce3315c8bcd628c36ac02b368)).1
private def s248 : State := .scan 26877825 53669308 1657 2
private def z248 : Certificate := (decode 4096 (inflate 99 0x322bfdf6fb2713301d1c7a5581420b0306300230068c01a23098ec32730d18446b134850f6b3062c18e8dd3f6fb270197560a0f19304263b0c9cc346111ac4d33d064018253b30618f77592b5841915e97b036d5aca018da5ce060df598dc7ae90ecf4090121000cdaa552b03e77ba)).1
private def s249 : State := .scan 26877825 53669308 1567 2
private def z249 : Certificate := (decode 4096 (inflate 85 0x3d0777fff9ed5fee32f0f2ab2b0b61db63cc6c0c3adffdf6fb27133fe4d8c28d752aa0f0b55c2bc18cbd80e4f2789c72f719ba53a2f2ab2f9a443033aaa070585ac21b7b01c9e4f138e5ee3374a745e5565f3488606781c1616ac891f67704)).1
private def s250 : State := .scan 26877825 53669308 1483 2
private def z250 : Certificate := (decode 4096 (inflate 94 0xc791a8cfa99aea9fd785f4c4496cd3806444077037c02b3162b4c80d468ec2a2998a154f197b01c9e4f138e5ee3374a745e5565f348a273ea6dca9cf52ac58ad31bbc429396addce637901cbe1573bf5443171fc73e2b2fd34461e1807ceeb30684158183030bd60104)).1
private def s251 : State := .scan 26877825 53669308 1447 2
private def z251 : Certificate := (decode 4096 (inflate 90 0x2313401caf23519f5335d53faf0be98892d9a700c8880ee12318af4abba8b160c0608d66668068ec2a2998a154f197b01c9e4f138e5ee3374a745e5565f348a273ea6dca9d64bc499ebba8b1606189aa802bb5fb0683bbfffcf6be5f7061be0d162c035eb02)).1
private def s252 : State := .scan 26877825 53669308 1381 2
private def z252 : Certificate := (decode 4096 (inflate 89 0x19461d21876487b1a134086d0e414b6058f030eb7ff7dbec9c4cff9368bdba54188543ef389ba9821b490db5609088b160011901d21876487b1a134086d0e414b6058f030eb7ff7dbec9c4cff9368bdba54188543ef389ba9801f00acc1a2c5831c28fb04)).1
private def s253 : State := .scan 26877825 53669308 1321 2
private def z253 : Certificate := (decode 4096 (inflate 106 0x2440096c363584bbc4e35999a01a3b0a8a6628553c65ec072793c4e397b8cdd29d1795597cd2289cfa9b72a7592f126064a98112df677cf400c1ea079585c91600000595818cccc5e680395e46a33ea66baa7f5e17d31125b34e0191101dc24730c743a899b0c51f88006f4072b0b922ac0000849873d02)).1
private def s254 : State := .scan 26877825 53669308 1297 2
private def z254 : Certificate := (decode 4096 (inflate 113 0x17a9800001333000e9cc69b31a811897032d9218f80e419797432331df801a23098ec32730d18446b1348558a4711a78321527034be312ad0cb03122c381b879bb35064606b50f605504350212008e81aad86aaefe43328a4877b36b0603d7fbe3eabe66089cca734795d46c34a305eaa57d8843e3cc606baa039f61801bf3b)).1
private def s255 : State := .scan 26877825 53669308 1237 2
private def z255 : Certificate := (decode 4096 (inflate 104 0x86cca1f171843180000342a4519064ba41309a98eaa00aed7ec1a0eeffff3daf97ded33dab4c72132c901abf7f84f262f48b2c51bcaa81c1f3eac1c3fdba80adc6227171843180000342a4519064ba41309a98eaa00aed7ec1a0eeffff3daf97ded33dab4c72132c901abf7f84b050f82cfac73d02)).1
private def s256 : State := .scan 26877825 53669308 1213 2
private def z256 : Certificate := (decode 4096 (inflate 117 0x13287c5c610c600000d0a91464192e904c26a63aa802bb5fb0683bbfffcf6be5f7b4cf6ad31c84cb2406afdfe13c98bd22cb14aed066a1e554072b9f5db8dfe76e76ca5740848023a06ab61aabbf90cca2921decdac180f5fef8faaf998227329cd1e5751b0d28c17aa95f6210f8f31a954f03592120684c8037bbdd540bc717faec3f3b)).1
private def s257 : State := .scan 26877825 53669308 1171 2
private def z257 : Certificate := (decode 4096 (inflate 146 0x21a0099980074e634d98d408c4b8196c90c7c0720cbcba19198efc00d1184c761939868c223589a42ac52388d3c190a9381a5f189568658189161c0dc3cdd9a8323035ab151f0057a3f35a18021b5aa9c4a8018942f4ab683689dfcec0342a9f40848023a06ab61aabbf90cca2921decdac180f5fef8faaf998227329cd1e5751b0d28c17aa95f6210f8f31a954f035921206b257e620143c072b9f558847ef7301f4ab02)).1
private def s258 : State := .scan 26877825 53669308 1123 2
private def z258 : Certificate := (decode 4096 (inflate 132 0x8c8325d20984d4c75500576bf60d0777fff9ed7cbef699ed5a6390996480d5fbfc279317a4596295da0cd6f9498e4358d1ea098019e7aaefee40143aaa0b0bcfac5a6ff3b5870d110647b2ec3a659eb167ba44627e5ff7ebd5d0f4d7a7554d85f631128cb02b1c69280e1b22a454b53f6c2d52854892d2a674ab33023c03c6c31810e91d2e437c0c1be05683429dfcec0307e0102)).1
private def s259 : State := .scan 28580604975 57123048752 1545 1
private def z259 : Certificate := (decode 4096 (inflate 58 0x290c3d0777fff9ed7cbef699ed5a6390996480d5fbfc279317a4596295da0cd6f9498e4358d1ea098019e7aaefee58d00464312c86c7e53358ce4180336ac02b368)).1
private def s260 : State := .scan 28906929675 57774642464 1511 1
private def z260 : Certificate := (decode 4096 (inflate 63 0xc37b36b0603d7fbe3eabe66089cca734795d46c34a305eaa57d8843e3cc6a553c0d648481ac95f98c3ac10f304d74314c3463894861c267198ae45e6b48a1cc4610937ceeb368)).1
private def s261 : State := .scan 29559579075 59077829888 1435 1
private def z261 : Certificate := (decode 4096 (inflate 65 0x608bcd0072bc8d467d4cd754febc2fa6224b669c0322203b848e618e875133618a3f13114306476d406c1f831761ab062c761e35b61a609701a9f0a95df2b430c631819a11ec02b368)).1
private def s262 : State := .scan 27193725 54299476 1657 2
private def z262 : Certificate := (decode 4096 (inflate 79 0xfe00688c263b0c9cc346111ac4d2143d2ac2107549c76f8f9cb819e0395564564320d46cc1863ddc18b12001f4314de83ac019cb8e835d58282ac0c0008bec40c7a82aae31b1031ea0ac3910c240006f2aa06aba33da01ba)).1
private def s263 : State := .scan 27193725 54299476 1567 2
private def z263 : Certificate := (decode 4096 (inflate 77 0x160c07aff7c7d57168637c141e16b0b0000312e864663bf003446131d864e61a3088d62690ab148e239eacc20ac189748225fbe3eab581e80c1616ab98dce637901cbe1573bf5443171fc73c62875541616ac891f67704)).1
private def s264 : State := .scan 27193725 54299476 1483 2
private def z264 : Certificate := (decode 4096 (inflate 77 0x11889cd00d1d854533142a9e32f60393c9e271cbdc66e94e8bcaacbe69144e7d4db953a120d754060b245831ac90dafd8341ddfffe7b5f20c3d6015983420b145a66baa7f5e17d31125b367a090684158183030bd60104)).1
private def s265 : State := .scan 27193725 54299476 1447 2
private def z265 : Certificate := (decode 4096 (inflate 101 0x3b243d8d09a04368720a5b02c781875bffbedf64e267fc9b45edd2a0c42a1f79cf41a2c860369e6406bb426ef10a4e5ab77398de4072f855cefd510c5c7f1cf8acbf4d1187e1a3b269c061bd0183c915922ac59ee91189f97fdfaf5743d35e9d553617d8c44a32c018af6b3162c035eb02)).1
private def s266 : State := .scan 27193725 54299476 1381 2
private def z266 : Certificate := (decode 4096 (inflate 67 0xc30d55dfc86651490ef66d60c07aff7c7d57ccc113994e68f2ba88300eaa81c2e48ac8f0c231138bcd0072bc8d467d4cd754febc2fa6224b669c0322203b848c62bd8241a2c5831c28fb04)).1
private def s267 : State := .scan 27193725 54299476 1321 2
private def z267 : Certificate := (decode 4096 (inflate 109 0x11200595818cccc5e680395e46a33ea66baa7f5e17d31125b34e0191101dc24730c743a899b0c51c619edd4222c5800002666001d398d3663502312e065b2431f01c832f2e864663bf003446131d864e61a3088d62690ab148e234f0642a4e0697c6255a19606245870370f36183d60a0f0b922ac0000849873d02)).1
private def s268 : State := .scan 27193725 54299476 1297 2
private def z268 : Certificate := (decode 4096 (inflate 88 0x8c0c218c00001a15228c8325d20984d4c75500576bf60d0777fff9ed7cbef699ed5a6390996480d5f9d67ab30684458ad098630000068548a320c97482613531d54015dafd8341ddfffe7b5f2fbda67b5698e4265920357c30dec1656172461801bf3b)).1
private def s269 : State := .scan 27193725 54299476 1237 2
private def z269 : Certificate := (decode 4096 (inflate 123 0x43981b295d0212008e81aad86aaefe43328a4877b36b0603d7fbe3eabe66089cca734795d46c34a305eaa57d8843e3cc6a553c0d6484bd775502b439810f9bc6d813000002666001d398d3663502312e065b2431f01c832f2e864663bf003446131d864e61a3088d62690ab148e234f0642a4e0697c6255a19606245870370f3766a0c8cf4aacfac73d02)).1
private def s270 : State := .scan 27193725 54299476 1213 2
private def z270 : Certificate := (decode 4096 (inflate 122 0x21d5592d70c00001c44191ecbb0e9967ac59ee91189f97fdfaf5743d35e9d553617d8c44a32c0ac71a4a0386c8a9152d4fdb0b54a15224b4a99d2ae837cae7d968f7eb60c1c99131b020ca098e2400b2b0319998bcd0072bc8d467d4cd754febc2fa6224b669c0322203b848e618e875133618a3f13114306476d406c1b0c7b00dd540b4b17faec3f3b)).1
private def s271 : State := .scan 27193725 54299476 1171 2
private def z271 : Certificate := (decode 4096 (inflate 137 0x10d635863d90ca30e90c3b243d8d09a04368720a5b02c781875bffbedf64e267fc9b45edd2a0c42a1f79c4dd4c10da4d1e979da1c600181854a6874088d128129b5c7a9742910dd5582cae7d66137f9d8071193604194131c4801656063333179a00e5791a8cfa99aea9fd785f4c4496cd3806444077091cc31d0ea266c3147e2622860c8eda80d83f062ec2060f4072b9f559787ef7301f4ab02)).1
private def s272 : State := .scan 27193725 54299476 1123 2
private def z272 : Certificate := (decode 4096 (inflate 167 0x52e1cc095c2a5606d3cc80d7684dde2149cb56ee731bc80e5f0ab9dfaa218b8fe39f1597e9a230fc34764d389d5aab51ec064b872084b022a0387c7eaf09b3f26cf3e00438194c980000d189ab0e6b1abec43c07a5540e179f55ad47ef7303021d6b9b439812b854ac0da79901aed09bbc429396addce637901cbe1573bf5443171fc73e2b2fd34461f868ec9a713ab556a3d80c970e410960454070f8fd5e1367e4d9e7c008703299300001a31356183e01683189dfcec0307e0102)).1
private def s273 : State := .scan 27193725 54299476 1093 2
private def z273 : Certificate := (decode 4096 (inflate 74 0x220c3a659eb167ba44627e5ff7ebd5d0f4d7a7554d85f631128cb02b1c69280e1b22a454b53f6c2d52854892d2a674ab33023c03c6c31810e91d2e437ca6cb2ef139530e3c30b506dab59b41d0cefe765958fbb)).1
private def s274 : State := .scan 29410632225 58780390592 1439 1
private def z274 : Certificate := (decode 4096 (inflate 79 0x636271acccd00d1d854533142a9e32f60393c9e271cbdc66e94e8bcaacbe69144e7d4db953ac9789303254c0896fb3be7a048aa60684c466191855240d850048a331f84c7a7520180334f66ccc5c318e604e64b1e1ec02b368)).1
private def s275 : State := .scan 27667575 55244728 1627 2
private def z275 : Certificate := (decode 4096 (inflate 84 0x6747d5d0f4cb41f028415a1b8498de4072f855cefd510c5c6727ac165561170000f85b306bab0507564564320d46ac7a558320180c089ca7471237d64ad0ebdc66e8015ecee0856b08322b5b06035d5825806242183d40d8618079be01ba)).1
private def s276 : State := .scan 27667575 55244728 1543 2
private def z276 : Certificate := (decode 4096 (inflate 72 0xa5797fdfaf5743d35e9d5526ebd9deea10581859f3142a9e32f60393c9e271cbdc66e94e8bcaacbe60c005d4aa83c2d572018477d7fbe3eaa390c3d2aa030585e5b21d6c3f0b67bc3d2aa070b58bd60104)).1
private def s277 : State := .scan 27667575 55244728 1471 2
private def z277 : Certificate := (decode 4096 (inflate 75 0x4ca2921decdac180f5fef8faaf998dab048b158070fb3dd22313f2ffbf5eae87a6bd3aaa6c2fb18033d4ab028b664311284dde2149cb56ee731bc80e5f0ab9dfaa218b8fe39f1597c4462bd804120d082c07cab04)).1
private def s278 : State := .scan 27667575 55244728 1423 2
private def z278 : Certificate := (decode 4096 (inflate 98 0x18d3663502312e065b2431f01c832f2e864663bf003446131d864e61a3088d62690ab148e234f0642a4e0697c625437c141e48b06342619219945243bd9b58301ebfdf1f55f33044c36d5805662c560c4d0072bc8d467d4cd754febc2fa6224b669c5f81aea81c1648ac0c07e0102)).1
private def s279 : State := .scan 27667575 55244728 1327 2
private def z279 : Certificate := (decode 4096 (inflate 86 0xc190ca30e90c3b243d8d09a04368720a5b02c781875bffbedf64e267fc9b45edd2a0c42a1f79c4dd4c10da486f775984458c00001c44018cccc5e680395e46a33ea66baa7f5e17d31125b34e0191101dc2473006185d4aac165648ac8f0c03f59)).1
private def s280 : State := .scan 27667575 55244728 1303 2
private def z280 : Certificate := (decode 4096 (inflate 79 0x50212008e81aad86aaefe43328a4877b36b0603d7fbe3eabe66089cca734795d46c34a305e9800d75656172461cd580000342a4519064ba41309a98eaa00aed7ec1a0eeffff3daf97ded33dab4c720186f4060f0b922ac3f3b)).1
private def s281 : State := .scan 27667575 55244728 1291 2
private def z281 : Certificate := (decode 4096 (inflate 102 0x192e8c488012d86c6b097789c6b3334034761514cc50aa78cbd80e4f2789c72f719ba53a2f2ab2f9a45139f536e54eb25e24c0c9530225becede9bcaa80e56172455c60610c600000d0a91464192e904c26a63aa802bb5fb0683bbfffcf6be5f7b4cf6ad31c84cb241e80e56172455835ea55)).1
private def s282 : State := .scan 27667575 55244728 1231 2
private def z282 : Certificate := (decode 4096 (inflate 127 0x5021d5592d70c00001c44191ecbb0e9967ac59ee91189f97fdfaf5743d35e9d553617d8c44a32c0ac71a4a0386c8a9152d4fdb0b54a15224a3d83540b0008c80ec60c97462440096c363584bbc4e35999a01a3b0a8a6628553c65ec072793c4e397b8cdd29d1795597cd2289cfa9b72a7592f126064a98112df677cf409154c0d09888dd558282e7d6194970373d02)).1
private def s283 : State := .scan 27667575 55244728 1201 2
private def z283 : Certificate := (decode 4096 (inflate 129 0x309131b020ca098e2400b2b0319998bcd0072bc8d467d4cd754febc2fa6224b669c0322203b848e618e875133618a3f13114306476d406c1f81eb00dd541b61f7dac28c308c54e20c3935863d90ca30e90c3b243d8d09a04368720a5b02c781875bffbedf64e267fc9b45edd2a0c42a1f79c4dd4c10da4d1e979da1c600181854a68740888f4abbaa817c62ff5dc286fbb)).1
private def s284 : State := .scan 27667575 55244728 1153 2
private def z284 : Certificate := (decode 4096 (inflate 154 0x7140c472d73687302570a9581b4f32035da1377885272d5bb9cc6f20397c2ae77ea8862e3f8e7c565fa688c3f0d1d934e2756aad47b0192e1c8212c08a80e1f1fabc26cfc9b3cf8010e06532600f805660d506427df6b08d54e20c3935863d90ca30e90c3b243d8d09a04368720a5b02c781875bffbedf64e267fc9b45edd2a0c42a1f79c4dd4c10da4d1e979da1c600181854a6874088d12812900584df3b8241aa05b78bfd771d0307e0102)).1
private def s285 : State := .scan 27667575 55244728 1093 2
private def z285 : Certificate := (decode 4096 (inflate 151 0x63333179a00e5791a8cfa99aea9fd785f4c4496cd3806444077091cc31d0ea266c3147e2622860c8eda80d83f062ec3560c58ec3c6b6c34c12e0353e152bbe060f50585e7d58b47fb750d0a910326d0e604ae152b0369e6406bb426ef10a4e5ab77398de4072f855cefd510c5c7f1cf8acbf4d1187e1a3b269c4ead55a8f60325c390425811501c3e3f5784d9f93679f0021c0ca64c000068c4d587350db5601682db25febb890373d02)).1
private def s286 : State := .scan 27667575 55244728 1067 2
private def z286 : Certificate := (decode 4096 (inflate 65 0x6000464192e904c26a63aa802bb5fb0683bbfffcf6be5f7b4cf6ad31c84cb2406afdfe13c98bd22cb14aed066b7ca4c721ac68f504c00cf3d577f72c683e0104b415c747f7730cfb3b)).1
private def s287 : State := .scan 27983475 55874896 1621 2
private def z287 : Certificate := (decode 4096 (inflate 86 0x2331df801a23098ec32730d18446b1343d2aa030ba9747d5d0f4b7a030b584881915fefb7d81bddc120c83aa4e3b7c701805d50383ac27f2189c72f719ba03e77593052e1573bf07a0aab9adbeb79e8115ac20c8a9be76608a9be00583183e01ba)).1
private def s288 : State := .scan 27983475 55874896 1531 2
private def z288 : Certificate := (decode 4096 (inflate 54 0x25f36b0603d7fbe3eab591e67c120d082c51699aea9fd785f4b11e9550383c2e8740d0777fff9ed06f7759847966263faf0b67bc7ac121086aa9f67704)).1
private def s289 : State := .scan 27983475 55874896 1453 2
private def z289 : Certificate := (decode 4096 (inflate 76 0x9a00e5791a8cfa99aea9fd785f4c4496cd3806baa0305922b24558b3dd22313f2ffbf5eae87a6bd3aaa6c2fb183d60a491963426810da1c8296c0b1e061d6ffefb7d93899ff26d17183d4ab162c18f220143b54ab04)).1
private def s290 : State := .scan 27983475 55874896 1381 2
private def z290 : Certificate := (decode 4096 (inflate 102 0x328c3a430ec90f63426810da1c8296c0b1e061d6ffefb7d93899ff26d17b74a8310a87de40eaa81e5648c0c64ca9967ac59ee91189f97fdfaf5743d35e9d553617d8c44a32c01bc060f24564ba816487b1a134086d0e414b6058f030eb7ff7dbec9c4cff9368bdba54183d40e0b245837cab04)).1
private def s291 : State := .scan 27983475 55874896 1321 2
private def z291 : Certificate := (decode 4096 (inflate 100 0x600000d0a91464192e904c26a63aa802bb5fb0683bbfffcf6be5f7b4cf6ad3160af6775984458b000004ccc003a731a6cc6a04625c0cb64863e039065e5d0c8cc77e00688c263b0c9cc346111ac4d2156291c469e0c8549c0d2f8c4ab432c0c48b0e7a5540e0b0b922ac0000849873d02)).1
private def s292 : State := .scan 27983475 55874896 1297 2
private def z292 : Certificate := (decode 4096 (inflate 86 0x194131c4801656063333179a00e5791a8cfa99aea9fd785f4c4496cd3806444077091cc31d0ea266c301b6ac0375088b15a130c600000d0a91464192e904c26a63aa802bb5fb0683bbfffcf6be5f7b4cf6ad31c8061bcaa81c1e172461801bf3b)).1
private def s293 : State := .scan 27983475 55874896 1237 2
private def z293 : Certificate := (decode 4096 (inflate 113 0x309131b020ca098e2400b2b0319998bcd0072bc8d467d4cd754febc2fa6224b669c0322203b848e618e875133618a3f1311433d2aa0305cfac3292e904ba3122004b61b1ac25de271acccd00d1d854533142a9e32f60393c9e271cbdc66e94e8bcaacbe69144e7d4db953ac9789303254c0896f8071430bab2b0b922c73d02)).1
private def s294 : State := .scan 27983475 55874896 1213 2
private def z294 : Certificate := (decode 4096 (inflate 127 0x42a60008c80ec60c97462440096c363584bbc4e35999a01a3b0a8a6628553c65ec072793c4e397b8cdd29d1795597cd2289cfa9b72a7592f126064a98112df677cf409154c0d0988cc01aea80c1f3eaf743fdba86854d21b3287c5c610c600000d0a91464192e904c26a63aa802bb5fb0683bbfffcf6be5f7b4cf6ad31c84cb2406afdfe12c143aaa0705cfaac3f3b)).1
private def s295 : State := .scan 27983475 55874896 1171 2
private def z295 : Certificate := (decode 4096 (inflate 125 0x1b295d0212008e81aad86aaefe43328a4877b36b0603d7fbe3eabe66089cca734795d46c34a305eaa57d8843e3cc6a553c0d648481a13200db5601baa8159b87f7746638c6a043aab25ae1800003888323d9761d32cf58b3dd22313f2ffbf5eae87a6bd3aaa6c2fb18894658158e3494070d91522a5a9fb616a942a449694181bc0e0f9f55a987ef7301f4ab02)).1
private def s296 : State := .scan 27983475 55874896 1123 2
private def z296 : Certificate := (decode 4096 (inflate 163 0x488012d86c6b097789c6b3334034761514cc50aa78cbd80e4f2789c72f719ba53a2f2ab2f9a45139f536e54eb25e24c0c9530225becef9e8122a981a13119864615490361401228cc7e131e9d67ab306a8158a47f7747293b59800001333000e9cc69b31a811897032d9218f80e419797432331df801a23098ec32730d18446b1348558a4711a78321527034be312ad0cb03122c381b879bb35064606b562a3e00af47e6b430043436d5804120d503009dfcec0307e0102)).1
private def s297 : State := .scan 27983475 55874896 1087 2
private def z297 : Certificate := (decode 4096 (inflate 133 0x1228c8325d20984d4c75500576bf60d0777fff9ed7cbef699ed5a6390996480d5fbfc279317a4596295da0cd6f9498e4358d1ea098019e7aaefdbcaac142f3eab7a8fdee61434823d9761d32cf58b3dd22313f2ffbf5eae87a6bd3aaa6c2fb18894658158e3494070d91522a5a9fb616a942a44969533a5599811e01e3618c08748e9721be53658c15ec0205682d2a5febbc78c5eb02)).1
private def s298 : State := .scan 28615275 57135232 1597 2
private def z298 : Certificate := (decode 4096 (inflate 80 0xc4ba19198efc00d1184c761939868c34cf580420ac189748225fbe3e70f4aac1656a5d1f5742f8d5acc18b1618861f85a3891be090641d5271db92c3987bbacc6e69b7db3d4ab042c48007b83d2aa06ac868633c60600f601ba)).1
private def s299 : State := .scan 28615275 57135232 1483 2
private def z299 : Certificate := (decode 4096 (inflate 72 0x87d9ee91189f97fdfaf5743d35e9d551829ec165616b0635921b5fb0683bbfffcc740c0f2ac1a1080a5797fdfaf5743d32d03aab050585ab2295d6058f030eb7ff7dbec9c065d4aa82c2d594b601f60159)).1
private def s300 : State := .scan 28615275 57135232 1447 2
private def z300 : Certificate := (decode 4096 (inflate 73 0x630369e6406bb426ef10a4e5ab77398de4072f855cefd510c5c7f1cf8acbf4c1ec149160c090cca2921decdac180f5fef8faae2d0c6f03922b24558b3dd22313f2ffbf5eae87a6bd3aaa4dd7b162c035eb02)).1
private def s301 : State := .scan 28615275 57135232 1381 2
private def z301 : Certificate := (decode 4096 (inflate 78 0x21cc095c2a5606d3cc80d7684dde2149cb56ee731bc80e5f0ab9dfaa218b8fe39f1597e9a230fc34764d9edd458b0008c80e90c3b243d8d09a04368720a5b02c781875bffbedf64e267fc9b45edc3147d662c5831c28fb04)).1
private def s302 : State := .scan 28615275 57135232 1321 2
private def z302 : Certificate := (decode 4096 (inflate 70 0x60008e81aad86aaefe43328a4877b36b0603d7fbe3eabe66089cca73479583e770284458ac000001a15228c8325d20984d4c75500576bf60d0777fff9ed7cbef0c030de070b922ac0000849873d02)).1
private def s303 : State := .scan 28615275 57135232 1297 2
private def z303 : Certificate := (decode 4096 (inflate 102 0x25d18910025b0d8d612ef138d66668068ec2a2998a154f197b01c9e4f138e5ee3374a745e5565f348a273ea6dca9d64bc498192a605f377598445a3f26b0c7b219461d21876487b1a134086d0e414b6058f030eb7ff7dbec9c4cff9368bdba54188543ef389ba980061ec1416172461801bf3b)).1
private def s304 : State := .scan 28615275 57135232 1237 2
private def z304 : Certificate := (decode 4096 (inflate 110 0x70eaac96b8600000e220c8f65d874cb3d62cf7488c4fcbfefd7aba1e9af4eaa9b0bec622519605638d2501c364548a96a7ec7a80e7d6194974825d18910025b0d8d612ef138d66668068ec2a2998a154f197b01c9e4f138e5ee3374a745e5565f348a273ea6dca9d64bc498192a604480c19754060f0b922c73d02)).1
private def s305 : State := .scan 28615275 57135232 1213 2
private def z305 : Certificate := (decode 4096 (inflate 101 0x1093181a1cc0d94ae8109004740d56c35577f219945243bd9b58301ebfdf1f55f33044e6539a3caea361a5182f552bec421e07554060b9f56596432263604194131c4801656063333179a00e5791a8cfa99aea9fd785f4c4496cd3806444077091cc31d0ea266c3147e2001bd82cfaac3f3b)).1
private def s306 : State := .scan 28615275 57135232 1171 2
private def z306 : Certificate := (decode 4096 (inflate 117 0x6090c898d8106504c71200595818cccc5e680395e46a33ea66baa7f5e17d31125b34e0191101dc24730c743a899b0c51f8988a18323b6a03474f50383e7db28f7eb631f4503432432263604194131c4801656063333179a00e5791a8cfa99aea9fd785f4c4496cd3806444077091cc31d0ea266c3147e2622860c1e9560d50301f4ab02)).1
private def s307 : State := .scan 28615275 57135232 1123 2
private def z307 : Certificate := (decode 4096 (inflate 121 0x10f8b8c218c00001a15228c8325d20984d4c75500576bf60d0777fff9ed7cbef699ed5a6390996480d5fbfc279317a4596295da0cd40c1e554072b9f6813dfad81847a44c6c0832826389002cac0c66662f3401caf23519f5335d53faf0be98892d9a700c8880ee1239863a1d44cd8628fc4c450c191db501b07e07a957755030b1dfcec0307e0102)).1
private def s308 : State := .scan 28773225 57450316 1597 2
private def z308 : Certificate := (decode 4096 (inflate 87 0x42b2d5bb9cc6f20397c2ae77ea8862e27a80c2d570af0632f60393c9e271cbdc66e90e7a956b3062c43adffdf68019f59832018000e0faba07ac141d571060003d5b8019e9550382ac27f2189c729e1e82aaea260600187b02300601f002c0cdabba)).1
private def s309 : State := .scan 28773225 57450316 1483 2
private def z309 : Certificate := (decode 4096 (inflate 99 0x43ecf7488c4fcbfefd7aba1e9af4ea18075540f2b0b61c52420c98c7c0720cbcba19198efc00d1184c761939868c223589a4287b068415a6377885272d5bb9cc6f20397c2ae77ea8862e3f81eceeb30841c2a9949cb56ee731bc80e5f0ab9dfaa218b8ce4f4aa82c2d594b601f60159)).1
private def s310 : State := .scan 28773225 57450316 1447 2
private def z310 : Certificate := (decode 4096 (inflate 110 0x18d408c4b8196c90c7c0720cbcba19198efc00d1184c761939868c223589a42ac52388d3cf503922ae40038c4b8196c90c7c0720cbcba19198efc00d1184c761939868c223589a42ac52388c28df028b181811897032d9218f80e419797432331df801a23098ec32730d18446b1348558a4711cf5660d082c035eb02)).1
private def s311 : State := .scan 28773225 57450316 1375 2
private def z311 : Certificate := (decode 4096 (inflate 57 0x18cccc5e680395e46a33ea66baa7f5e17d31125b34e2fc0d752aa0707922b23c308c44e2f3401caf23519f5335d53faf0be98892d99eb0082458ad320307cab04)).1
private def s312 : State := .scan 28773225 57450316 1321 2
private def z312 : Certificate := (decode 4096 (inflate 77 0x30004740d56c35577f219945243bd9b58301ebfdf1f55f33044e65390c0051aea81c2e48ab0000007110647b2ec3a659eb167ba44627e5ff7ebd5d0f4d7a7554d85f631128cb02b1c60db5605088b200010a1bb560102)).1
private def s313 : State := .scan 28773225 57450316 1297 2
private def z313 : Certificate := (decode 4096 (inflate 94 0x26526b0c7b219461d21876487b1a134086d0e414b6058f030eb7ff7dbec9c4cff9368bdba54188543ef389ba980061ec1416172455c2a1e600000e220c8f65d874cb3d62cf7488c4fcbfefd7aba1e9af4eaa9b0bec622519605638d2501c34f4aa81c16172461801bf3b)).1
private def s314 : State := .scan 28773225 57450316 1237 2
private def z314 : Certificate := (decode 4096 (inflate 101 0x194975aa28188e5ae6d0e604ae152b0369e6406bb426ef10a4e5ab77398de4072f855cefd510c5c7f1cf8acbf4d1187e1a3b269c4ead55a8f60325c3060f601503046b130a95d0212008e81aad86aaefe43328a4877b36b0603d7fbe3eabe66089cca734795d44187a5560a0b0b922c73d02)).1
private def s315 : State := .scan 28773225 57450316 1213 2
private def z315 : Certificate := (decode 4096 (inflate 114 0x25f0c90c898d8106504c71200595818cccc5e680395e46a33ea66baa7f5e17d31125b34e0191101dc24730c743a899b0c51f892603c060b9f558326d94975aa28188e5ae6d0e604ae152b0369e6406bb426ef10a4e5ab77398de4072f855cefd510c5c7f1cf8acbf4d1187e1a3b269c4ead55a8f60325c306035d501cfaac3f3b)).1
private def s316 : State := .scan 28773225 57450316 1171 2
private def z316 : Certificate := (decode 4096 (inflate 126 0x2853486cca1f171843180000342a4519064ba41309a98eaa00aed7ec1a0eeffff3daf97ded33dab4c72132c901abf7f84f262f481bc0e0f9f559187ef7305969330004640763064ba3122004b61b1ac25de271acccd00d1d854533142a9e32f60393c9e271cbdc66e94e8bcaacbe69144e7d4db953ac9789303254c0896fb3be7a048aa6060deeeb350301f4ab02)).1
private def s317 : State := .scan 28773225 57450316 1123 2
private def z317 : Certificate := (decode 4096 (inflate 154 0x2c60c97462440096c363584bbc4e35999a01a3b0a8a6628553c65ec072793c4e397b8cdd29d1795597cd2289cfa9b72a7592f126064a98112df677cf409154c0d0988cc3230aa481b0a00913795501cae7d6ee37f9dac31a894bad5140c472d73687302570a9581b4f32035da1377885272d5bb9cc6f20397c2ae77ea8862e3f8e7c565fa688c3f0d1d934e2756aad47b0192e1c8212c08a80e1f1fabc26cfc967c0375503331dfcec0307e0102)).1
private def s318 : State := .scan 29562975 59025736 1567 2
private def z318 : Certificate := (decode 4096 (inflate 79 0x52d8163c0c3adffdf68019f3b84160c1418565ab77398de4072f855cefd285e956b3068fd22331df801a23098ec3036d5806e901ffdbed9ea55dd162c310c3f098eaa83ac22e0001eb6663d2ac10ad389a01a14f58120dabba)).1
private def s319 : State := .scan 29562975 59025736 1471 2
private def z319 : Certificate := (decode 4096 (inflate 66 0x2b167ba44627e5ff7ebd5d0f4cb40f9585ab2231f00576bf60d0777fff98e8183d8283c2d592e065b25f36b0603d7fbe3e70306f9dc121058a2d335d53faf0b570a3795609089f0183f59)).1
private def s320 : State := .scan 29562975 59025736 1423 2
private def z320 : Certificate := (decode 4096 (inflate 80 0x87dde271acccd00d1d854533142a9e32f60393c9e271cbdc66e94e8bcaacbe6910dd55039230e91309a98eaa00aed7ec1a0eeffff3da0db560159834235260ac59ee91189f97fdfaf5743d35e9d035d4aa81e5616ac0c07e0102)).1
private def s321 : State := .scan 29562975 59025736 1327 2
private def z321 : Certificate := (decode 4096 (inflate 79 0xe220c8f65d874cb3d62cf7488c4fcbfefd7aba1e9af4eaa9b0bec622519600c57b00acc1a2c5800002bd0e604ae152b0369e6406bb426ef10a4e5ab77398de4072f855cefd510c5c7f1cf8acbf4c1ec141648ac8f0c03f59)).1
private def s322 : State := .scan 29562975 59025736 1303 2
private def z322 : Certificate := (decode 4096 (inflate 105 0x68c488012d86c6b097789c6b3334034761514cc50aa78cbd80e4f2789c72f719ba53a2f2ab2f9a45139f536e54eb24f4028d7540e172455d021a0099980074e634d98d408c4b8196c90c7c0720cbcba19198efc00d1184c761939868c223589a42ac52388d3c190a9381a5e0146bab0595922ac3f3b)).1
private def s323 : State := .scan 29562975 59025736 1291 2
private def z323 : Certificate := (decode 4096 (inflate 117 0x184604c0000099980074e634d98d408c4b8196c90c7c0720cbcba19198efc00d1184c761939868c223589a42ac52388d3c190a9381a5f18950c502ea5560a1724565ea6000004ccc003a731a6cc6a04625c0cb64863e039065e5d0c8cc77e00688c263b0c9cc346111ac4d2156291c469e0c8549c0d2f8c4a862817560a172455835ea55)).1
private def s324 : State := .scan 29562975 59025736 1231 2
private def z324 : Certificate := (decode 4096 (inflate 131 0x1823589856d66000004ccc003a731a6cc6a04625c0cb64863e039065e5d0c8cc77e00688c263b0c9cc346111ac4d2156291c469e0c8549c0d2f8c4ab432c0c48b0e060367a090684458b0008c80ec60c97462440096c363584bbc4e35999a01a3b0a8a6628553c65ec072793c4e397b8cdd29d1795597cd2289cfa9b72a7592f126064a98112880de039585c916194970373d02)).1
private def s325 : State := .scan 29562975 59025736 1201 2
private def z325 : Certificate := (decode 4096 (inflate 98 0x229429a436650f8b8c218c00001a15228c8325d20984d4c75500576bf60d0777fff9ed7cbef699ed5a6390996483d82cfaac0113635021d5592d70c00001c44191ecbb0e9967ac59ee91189f97fdfaf5743d35e9d553617d8c44a32c0ac71a4a0386c8a91529e21e039f55c286fbb)).1
private def s326 : State := .scan 29562975 59025736 1153 2
private def z326 : Certificate := (decode 4096 (inflate 132 0xf0432432263604194131c4801656063333179a00e5791a8cfa99aea9fd785f4c4496cd3806444077091cc31d0ea266c3147e2622860c03aaa0f9f569a1fedd40465812196d92252eb5450311cb5cda1cc095c2a5606d3cc80d7684dde2149cb56ee731bc80e5f0ab9dfaa218b8fe39f1597e9a230fc34764d389d5aab51ec064b872084b022a3d80566a05828bfd771d0307e0102)).1
private def s327 : State := .scan 30352725 60601156 1543 2
private def z327 : Certificate := (decode 4096 (inflate 81 0xc3a66baa7f5e168c0d9e8415a9418d754febc2600dd5503caab296c088c7e13ffdbd5c30f58241a3f488cc77e00688c243d0183aae637398de4072f8503e0106ad800312301c9e4f1363c0e0aab88300012a18a1e06ab938f601ba)).1
private def s328 : State := .scan 30352725 60601156 1453 2
private def z328 : Certificate := (decode 4096 (inflate 96 0x90cca2921decdac180f5fef8f9cb81be090684181811897032d9218f80e419797432331df801a23098ec32730d1869862ea554060f0b8cb1a134086d0e414b6058f030eb7ff7dbec0db560d082b4c80d468ec2a2998a154f197b01c9e4f138e5ee337407cee0508301f67704)).1
private def s329 : State := .scan 30352725 60601156 1381 2
private def z329 : Certificate := (decode 4096 (inflate 93 0x10e604ae152b0369e6406bb426ef10a4e5ab77398de4072f855cefd510c5c7f1cf8a80cf4aa82c9156008d626152b0369e6406bb426ef10a4e5ab77398de4072f855cefd510c5c7f01ec165616b06342619219945243bd9b58301ebfdf1f397033aab2b0b5837cab04)).1
private def s330 : State := .scan 30352725 60601156 1321 2
private def z330 : Certificate := (decode 4096 (inflate 78 0x60008e81aad86aaefe43328a4877b36b0603d7fbe3eabc6c6019e95595922b0016b9b439812b854ac0da79901aed09bbc429396addce637901cbe1573bf5443171fc73e2b2fd34440c31752ab0507922ac0000849873d02)).1
private def s331 : State := .scan 30352725 60601156 1297 2
private def z331 : Certificate := (decode 4096 (inflate 70 0x26526b0c7b219461d21876487b1a134086d0e414b6058f030eb7ff7dbec9c4cff9368bdba551a0db5611164350212008e81aad86aaefe43328a4877b36b0603d7fbe3eabe6617560b2b2461801bf3b)).1
private def s332 : State := .scan 30352725 60601156 1237 2
private def z332 : Certificate := (decode 4096 (inflate 109 0x11901d8c192e8c488012d86c6b097789c6b3334034761514cc50aa78cbd80e4f2789c72f719ba53a2f2ab2f9a45139f536e54eb25e24c0c18a1e030785c916194974825d18910025b0d8d612ef138d66668068ec2a2998a154f197b01c9e4f138e5ee3374a745e5565f348a273ea6dca9d0906baa030b922c73d02)).1
private def s333 : State := .scan 30352725 60601156 1213 2
private def z333 : Certificate := (decode 4096 (inflate 113 0x11d879823589856d66000004ccc003a731a6cc6a04625c0cb64863e039065e5d0c8cc77e00688c263b0c9cc346111ac4d2156291c469e0c8549c0d2f8c4ab432c0c489807a80e56172461c46810eaac96b8600000e220c8f65d874cb3d62cf7488c4fcbfefd7aba1e9af4eaa9b0bec622519605638d250f4060f0b922ac3f3b)).1
private def s334 : State := .scan 30352725 60601156 1171 2
private def z334 : Certificate := (decode 4096 (inflate 120 0x9998229429a436650f8b8c218c00001a15228c8325d20984d4c75500576bf60d0777fff9ed7cbef699ed5a6390996483d0182e7d5806856021e608d62615b59800001333000e9cc69b31a811897032d9218f80e419797432331df801a23098ec32730d18446b1348558a4711a78321527034be312ad0cb03122c3819eb00acc1a1116301f4ab02)).1
private def s335 : State := .scan 30826575 61546408 1531 2
private def z335 : Certificate := (decode 4096 (inflate 99 0x426ef10a4e5ab77398de4072f855cc1aea5542d61449052d8163c0c3adffdb79be10581859f3142a9e32f60393c9e271ca787a079558580001897432331df801a23090f2aa070755c2bc18cbd80e4f2789b1d550758436f60393c9e26c783ab22403f80f4ab0441d5270f580159ebba)).1
private def s336 : State := .scan 30826575 61546408 1447 2
private def z336 : Certificate := (decode 4096 (inflate 90 0xc606d3cc80d7684dde2149cb56ee731bc80e5f0ab9dfaa218b89e9550383c2d594b0643d8d09a04368720a5b02c781875bffbedf606dabba841606189aa802bb5fb0683bbfff201e0f0b55c762921decdac180f5fef8e031e956b3082b4c80d0e30bd60104)).1
private def s337 : State := .scan 30826575 61546408 1327 2
private def z337 : Certificate := (decode 4096 (inflate 93 0x11d0355b0d55dfc86651490ef66d60c07aff7c7d5716863781c1e48b00060c074e634d98d408c4b8196c90c7c0720cbcba19198efc00d1184c761939868c223589a42a4c07c1491591e1846227179a00e5791a8cfa99aea9fd785b3938333d0483420ad320307e7759)).1
private def s338 : State := .scan 30826575 61546408 1303 2
private def z338 : Certificate := (decode 4096 (inflate 83 0x3026000004ccc003a731a6cc6a04625c0cb64863e039065e5d0c8cc77e00688c263b0c9cc346111ac4d2156291c469e0c85030c6d5804120d162b4d22400b2b0319998bcd0072bc8d467d4cd754febc2fa6224a183d2aa0707922ac3f3b)).1
private def s339 : State := .scan 30826575 61546408 1291 2
private def z339 : Certificate := (decode 4096 (inflate 78 0x60c6ae1800003888323d9761d32cf58b3dd22313f2ffbf5eae87a6bd3aaa6c2fb18893795582cac916132935863d90ca30e90c3b243d8d09a04368720a5b02c781875bffbedf64e267fc9b45edd156f40f2b2455835ea55)).1
private def s340 : State := .scan 30826575 61546408 1231 2
private def z340 : Certificate := (decode 4096 (inflate 104 0x9a436650f8b8c218c00001a15228c8325d20984d4c75500576bf60d0777fff9ed7cbef0c030de0f0b922ac011ac4c2b6b3000002666001d398d3663502312e065b2431f01c832f2e864663bf003446131d864e61a3088d62690ab148e234f0642a4e0697c62543140bab050585c916194970373d02)).1
private def s341 : State := .scan 30826575 61546408 1201 2
private def z341 : Certificate := (decode 4096 (inflate 105 0x68498c0d0e606ca5740848023a06ab61aabbf90cca2921decdac180f5fef8faaf998227329cd1e5751061ea039585c91580096d92252eb5450311cb5cda1cc095c2a5606d3cc80d7684dde2149cb56ee731bc80e5f0ab9dfaa218b8fe39f1597e9a230fc34764d389d5a8307a81c1e172455c286fbb)).1
private def s342 : State := .scan 31616325 63121828 1531 2
private def z342 : Certificate := (decode 4096 (inflate 82 0x25f36b0603d7dce6cb402ea5540f2aacc000e419797432331df801a23090f40f2aac8a5758163c0c3adf84ae598c7bbdd7966263face4307a83ac28513addce63797ad64b10eb7e10303d9dc12b6000c48eda636a956053e0c03e7706)).1
private def s343 : State := .scan 31616325 63121828 1447 2
private def z343 : Certificate := (decode 4096 (inflate 93 0xc6a04625c0cb64863e039065e5d0c8cc77e00688c263b0c9cc346f0183c2d60c090cca2921decdac180f5fef8e1e83c2d57120666668068ec2a2998a154f197b01c9e4f138e5ed8061754060b0b55c762921decdac180f5fee4a015ecee05082b4c80d0e30bd60104)).1
private def s344 : State := .scan 31616325 63121828 1327 2
private def z344 : Certificate := (decode 4096 (inflate 91 0x1a15228c8325d20984d4c75500576bf60d0777fff9ed4e83d07923000006855ae24c3a430ec90f63426810da1c8296c0b1e061d6ffefb7d9380cbaa48ab0046b130a9581b4f32035da1377885272d5bb9cc6f20397c2ae77ea88601f00dd420ad320307e7759)).1
private def s345 : State := .scan 31616325 63121828 1297 2
private def z345 : Certificate := (decode 4096 (inflate 104 0x9949ac31ec8651874861d921ec684d021b439052d8163c0c3adffdf6fb27133fe4d8c28d752ab0507922c3c31200595818cccc5e680395e46a33ea66baa7f5e17d3101b6a957751643546d73687302570a9581b4f32035da1377885272d5bb9cc6f20397c2ae77ea8862e3f8e7c543caa83c918fbb)).1
private def s346 : State := .scan 31616325 63121828 1237 2
private def z346 : Certificate := (decode 4096 (inflate 90 0x3193287c5c610c600000d0a91464192e904c26a63aa802bb5fb0683bbfffcf6be5d88e1bcab0484458ad0e6043e6f1b604c0000099980074e634d98d408c4b8196c90c7c0720cbcba19198efc00d1184c761939868c223589a42ac52388d3cf595922c73d02)).1
private def s347 : State := .scan 31616325 63121828 1213 2
private def z347 : Certificate := (decode 4096 (inflate 110 0x23b0f3046b130adacc0000099980074e634d98d408c4b8196c90c7c0720cbcba19198efc00d1184c761939868c223589a42ac52388d3c190a9381a5f18950c57b0684458b060c856e31538830e4d618f64328c3a430ec90f63426810da1c8296c0b1e061d6ffefb7d93899ff26d17b74a831911bc060b0b922ac3f3b)).1
private def s348 : State := .scan 31932225 63751996 1483 2
private def z348 : Certificate := (decode 4096 (inflate 102 0x2aa00aed7ec1a0eefff6f570c3d6010284160c7918744627e5ff7ebd4067ad660c60a4c533142a9e32f60393c9e26c15ecee090641c2a9949cb56ee731bc87a070758580001897432331daa4f4028d752ab05055850a275bb9cc58c031ecee08608972220c755415570ea2c88f503a18cf77ba)).1
private def s349 : State := .scan 31932225 63751996 1423 2
private def z349 : Certificate := (decode 4096 (inflate 93 0x10fbbc4e35999a01a3b0a8a6628553c65ec072793c4e397b8cdd0029e5540e0f0b5831a130c90cca2921decdac180f5fee4b0e908de0f0b5830243328a4877b36b0603d7fb92c3986d52ad6610830043d8d09a04368720a5b02c781875bffb6f3795609082c0373d02)).1
private def s350 : State := .scan 31932225 63751996 1321 2
private def z350 : Certificate := (decode 4096 (inflate 84 0x600000d0a91464192e904c26a63aa802bb5fb0683bbfffcf6836d5805662c80004740d56c35577f219945243bd9b58301ebfdf1f551c861ea0705922ac000099cc70d55dfc86651490ef66d60c07aff7c7ce4ac3d82cac2d56008d01dab59)).1
private def s351 : State := .scan 31932225 63751996 1297 2
private def z351 : Certificate := (decode 4096 (inflate 74 0x194131c4801656063333179a00e5791a8cfa99aea9fd785f4b103032ea5540e0f24f0462440096c363584bbc4e35999a01a3b0a8a6628553c65ec072793c4e397b8cdd29d1795597cd221bc0e0f2461801bf3b)).1
private def s352 : State := .scan 31932225 63751996 1237 2
private def z352 : Certificate := (decode 4096 (inflate 92 0x8c80ec60c97462440096c363584bbc4e35999a01a3b0a8a6628553c65ec072793c4e397b8cdd29d1795597cd2289cfa9b72a73d6010284458b18c995318726b0c7b219461d21876487b1a134086d0e414b6058f030eb7ff7dbec9c4cff9091baab0507922c73d02)).1
private def s353 : State := .scan 32406075 64697248 1483 2
private def z353 : Certificate := (decode 4096 (inflate 98 0x231139a01a3b0a8a6628553c65ec072793c4e380c3d2aa070b61c52420c98c7c0720cbcba19198efc00c0606baa0395566000720cbcba19198efc07b3bdd4f80d8dff7ea54315ecee0c58305061596addce62c61e956b31fa44663b54379560860897203d058ccc58cf52a9be01ba)).1
private def s354 : State := .scan 32406075 64697248 1423 2
private def z354 : Certificate := (decode 4096 (inflate 104 0x31c2a5606d3cc80d7684dde2149cb56ee731bc80e5f0ab9dfa50bd9dc1a111bf081b4f32035da1377885272d5bb9cc6f20397c2ae60d752aa030585aae40038c4b8196c90c7c0720cbcba19198efc00d1184c76181bddc1210830043d8d09a04368720a5b02c781875bffb1118a3e09082c0373d02)).1
private def s355 : State := .scan 32406075 64697248 1321 2
private def z355 : Certificate := (decode 4096 (inflate 92 0x600000d0a91464192e904c26a63aa802bb5fb0683bbfffcc740c0f9dc122c600047b219461d21876487b1a134086d0e414b6058f030eb7ff7dbec9c424c2ea5541648ac0047a38008c8325d20984d4c75500576bf60d0777ffe48e835d503cac2d56008d01dab59)).1
private def s356 : State := .scan 32406075 64697248 1291 2
private def z356 : Certificate := (decode 4096 (inflate 105 0x3063570c00001c44191ecbb0e9967ac59ee91189f97fdfaf5743d35e9d4301fba8b15807140c472d73687302570a9581b4f32035da1377885272d5bb9cc6f20397c2ae77ea8862e3f8e78c50f0183c91570a879800003888323d9761d32cf58b3dd22313f2ffbf5eae87a6bd3a06baa0f24583006fbb)).1
private def s357 : State := .scan 32564025 65012332 1483 2
private def z357 : Certificate := (decode 4096 (inflate 82 0xc791a8cfa99aea9fd75b331ec0a111bb3ee699aea9fd672183d655598001c832f2e864663bf01ecef753e03637fdfa8ab05d50183ac2c0000c4ba19198ed50df598fd22331d86005d505584369e036ac02048060000c2bd2a9be01ba)).1
private def s358 : State := .scan 32564025 65012332 1423 2
private def z358 : Certificate := (decode 4096 (inflate 81 0x155dfc86651490ef66d60c07aff7258730dab068415a64068c4d0072bc8d467d4cd754febc2600de070585ab2960c87b1a134086d0e414b6058f030eb7ff6223147c0209082b586651490ef66d60c07aff6187ac0205082c0373d02)).1
private def s359 : State := .scan 32564025 65012332 1321 2
private def z359 : Certificate := (decode 4096 (inflate 93 0x600000e220c8f65d874cb3d62cf7488c4fcbfefd7aba1e99683e77048b200011d0355b0d55dfc86651490ef66d60c07aff7c7d53050f0182c916000c180e9cc69b31a811897032d9218f80e419797432331df801a23098ec32730d180795501cac2d56008d01dab59)).1
private def s360 : State := .scan 32564025 65012332 1291 2
private def z360 : Certificate := (decode 4096 (inflate 112 0xb6d04c71200595818cccc5e680395e46a33ea66baa7f5e17d24c1e554060f24584ca4d618f64328c3a430ec90f63426810da1c8296c0b1e061d6ffefb7d9389980c30015e9560d162c181813000002666001d398d3663502312e065b2431f01c832f2e864663bf003446131d864e61a3088d62690a9301e0f24583006fbb)).1
private def s361 : State := .scan 33985575 67848088 1453 2
private def z361 : Certificate := (decode 4096 (inflate 110 0xc11acccd00d1d854533142a9e32f60393830c2ea80c2e380395e46a33ea66baa7f59c86f77598320285139a01a3b0a8a6628553c65ec0727061be015983664311284dde2149cb56ee600cf418ad31bbc429396addcc7a558320e154ca4e5ab600a1bd6b3e59898faecf2ac08b060634d836d52a96002bd2a9be01ba)).1
private def s362 : State := .scan 33985575 67848088 1327 2
private def z362 : Certificate := (decode 4096 (inflate 103 0xe220c8f65d874cb3d62cf7488c4fcbfefd7aba0063d2aa48c00001a156b8930e90c3b243d8d09a04368720a5b02c781875bffb1118a3e77068415a6322634d98d408c4b8196c90c7c0720cbcba19198efc00c06850de030585ac18d0986486651490ef66d60c07afb9cd6f2aa070b560df7759)).1
private def s363 : State := .scan 33985575 67848088 1297 2
private def z363 : Certificate := (decode 4096 (inflate 96 0x63570c00001c44191ecbb0e9967ac59ee91189f97fdfaf574314de82c9159130c472d73687302570a9581b4f32035da1377885272d5bb9cc6f20397c2ae77ea8862e27a5560a48ac18480011ec8651874861d921ec684d021b439052d8163c0c3adffdf6cd4f4aa80c918fbb)).1
private def s364 : State := .scan 34143525 68163172 1453 2
private def z364 : Certificate := (decode 4096 (inflate 105 0x6d3cc80d7684dde2149cb56ee731bc87a030b5648ab167ba44627e5ff7ea54315eceeb3062c42bc17684dde2149cb56ee7316300c0eaa81e55592e065b25f36b0603d72503c060eab0052187a0eeee437bbaccf80d8dff46a62615ed64b060a0c2b2c6019b5604560c4ba40067a954ac036a9be01ba)).1
private def s365 : State := .scan 34143525 68163172 1327 2
private def z365 : Certificate := (decode 4096 (inflate 104 0x96c363584bbc4e35999a01a3b0a8a6628553c65ec072793c4e397b8cdd002bd2ac59016b848023584bbc4e35999a01a3b0a8a6628553c65ec072793c4e394f0f2aa030785ab23c308c44e2f3401caf23519f5335d53faeb6126f8041211990c59eb167ba44627e5ff7ea543143aaa030b560df7759)).1
private def s366 : State := .scan 34301475 68478256 1453 2
private def z366 : Certificate := (decode 4096 (inflate 104 0x90cca2921decdac180f5f7264d580421060087b1a134086d0e414b6058f030eb7e10303d805660c5601c3ecf7488c4fcbfefd4559f598315a6406a34761514cc50aa78ca780dab008320295e5ff46a626146ba9558282ac23f3561e02c77e3d415572018476c77e7ac08ac18970301aea583da01ba)).1
private def s367 : State := .scan 34301475 68478256 1327 2
private def z367 : Certificate := (decode 4096 (inflate 94 0x23a06ab61aabbf90cca2921decdac180f5fef8e1e922b0011e8e002320c97482613531d54015dafd8341ddffedf12d52ac1a105800464074861d921ec684d021b439052d8163c0c3adf84ae598c6d52ac1211990c59eb167ba44627e5ff7ea543143aaa030b560df7759)).1
private def s368 : State := .scan 34775325 69423508 1453 2
private def z368 : Certificate := (decode 4096 (inflate 84 0xa3562cf7488c4fcbfefd45582ea85ab24558b3dd22313f2ffbf43147956b3063054f23519f5335d53ef30000de80e5560c6b2436bf60d0777727a83aac014861e83ba19752aa030556452bac0b1e0402bd82158311401ec837bb8f86f7706)).1
private def s369 : State := .scan 34775325 69423508 1327 2
private def z369 : Certificate := (decode 4096 (inflate 105 0xc9b439812b854ac0da79901aed09bbc429396addce637901cbe1573bf0795503cac2d6000c180e9cc69b31a811897032d9218f80e419797432331df801a23090f41e16ab0046b130a9581b4f32035da1377885272d5bb9cc6f21ec142d60c684c3243328a4877b36b0603d7dc0c37a030b560df7759)).1
private def s370 : State := .scan 34933275 69738592 1447 2
private def z370 : Certificate := (decode 4096 (inflate 102 0x2613531d54015dafd8341dddcc8a571d6a95611a930562cf7488c4fcbfefd4559f082c0c3135500576bf60d077773220deee09063054f23519f5335d53ef30006d52ac120c5831e461d1189f97fd1a989be0c5698dde2149cb18067bb821606167cc50aa77c3d415594b600181aea558f67706)).1
private def s371 : State := .scan 36354825 72574348 1423 2
private def z371 : Certificate := (decode 4096 (inflate 111 0x43eef138d66668068ec2a2998a154f197b0795610569901a313401caf23519f5335d53ef3795501caaae40038c4b8196c90c7c0720cbcba19198e835d501caac0c1269901aed09bbc429396300cdabba2c42bc17684dde2149cb18067bb8346ecfb9a66b8606f2ac10ad31bbc42da1bddc08b030b3d046f0361db5ebba)).1
private def s372 : State := .scan 26325 52514 1447 3
private def z372 : Certificate := (decode 4096 (inflate 145 0x60369e6406bb426ef10b686dab008315ac3328a4877b36b0000df064050a2734034761514a08df0505564b8196c97cd986d52ac08c1490db5600581833cab592b0624558b3dd22313f2801bcaac1415571d8a4877b36b0000df00ac960c7918744626615e9560480a51be766067d64b0308f31a134086d0e414b61b56b2569901a8d1d06baa02b000af4acf582158070fb38623cde80ac002bd2b67a05999a0f60104)).1
private def s373 : State := .scan 26325 52514 1327 3
private def z373 : Certificate := (decode 4096 (inflate 156 0xaf439812b854ac0da79901aed09bbc429396addce63790180e221b6ac02b3082b4c644c69b31a811897032d9218f80e419797432331df80f601028445c60627ec02b25600002cb1e1803dab022c0023203a44c26a63aa802bb5fb0683ba1bddeeb5260ac59ee91189f97fc1806bab05075648ab167ba44627e5ff06f77064050a2734034761514cc3057b3bac960c7918744627e507cee045698ddc0c1b6ac08b0308e1bcacf52ac18ad320307e7759)).1
private def s374 : State := .scan 26325 52514 1297 3
private def z374 : Certificate := (decode 4096 (inflate 103 0x181813000002666001d398d3663502312e065b2431f01c832f2e864663bf003446131d864e61a30888dd5582922c2ba008e81aad86aaefe43328a4877b36b0603d7fbe380c7b008b20df4aa80ac2ce600000e220c8f65d874cb3d62cf7488c4fcbfefd7aba0067a9562c593f405574003ba98fbb)).1
private def s375 : State := .scan 26325 52514 1213 3
private def z375 : Certificate := (decode 4096 (inflate 104 0x342a690d9943e2e308630000068548a320c97482613531d54015dafd8341ddfffe7b5f28d0050eaac142e48ab13bd6005830473193287c5c610c600000d0a91464192e904c26a63aa802bb5fb0683bbfffcf6be418cf4222c608d62614fe55609610e6043d82dfc12ac011901c5182fa58bd60104)).1
private def s376 : State := .scan 26325 52514 1087 3
private def z376 : Certificate := (decode 4096 (inflate 106 0xc0008e81aad86aaefe43328a4877b36b0603d7fbe3eabe66089cca734795d46c34a305eaa57d8843e3cc6a553c0d648481ac95f98c3ac10f304d62b7430ba9550bcfaadd23f7bc7c0c0637ba955015583266627f2aa02acb2c8400737d2aa02b030002423f80ac2452d0bba955018cc701ed52b01f7759)).1
private def s377 : State := .scan 26325 52514 997 3
private def z377 : Certificate := (decode 4096 (inflate 218 0x37dc1f574224d97fc02090639a5dfcec03632f60393c9e271c851d1ff0383aaca8bf7b98232c0b1e061d6fa213df58282ae916ff3b00c06039065e5d0c8c830fed5aca20befb5818263bd848c87eea556095edc7fb750c06bb0707eea5540d5a5c7fb750d0a0c01dfa9d7f41d614a0c4533142a9e329e015fb5601593305dfcec8d52ebf60d00397ed5804111e9f7dac22934030052efa5540d66737f9dac3400cbfa02ab358fdefe54fba9582c7fb750d0a0c87dd50382c64c1139a01802877d2aa06af2e3fdba80b95540cfe81ac0e6ff3b58434fe5a8cdfe760e3f955825856c183f6e33dfada7e954ac03868fe7683001f67704)).1
private def s378 : State := .scan 26325 52514 937 3
private def z378 : Certificate := (decode 4096 (inflate 142 0x2caafcf47e2565d54721806189ff050555aa57ef7331fd550155e3e3b11e5f2b06347fc120c646bbf9d949b5faba18a6300c8efa554072ab415bfced0db7ff6df5b03beb0507568c9fedd41c761596addce63790180c6ef580418b2c57faee3ba0eeee430027f60a0aaf613fdba830000e1b439052d847f2ac10dae77f3b297bd9b301fd055583c7ef78f8180d0e313f600566b1fddd1c03ba9550183ac73d02)).1
private def s379 : State := .scan 26325 52514 877 3
private def z379 : Certificate := (decode 4096 (inflate 147 0x31a450a8d4363f0f00639814d84d2b4f1e98b1b272f8848ab16101ccf2c0c184322b3a8547a98c39152e15dd0c48430c7c141e48b12cbfdba86be05dd5825583283518cb02cb14aed066b7ca4c721ac68f504c00cf3d577f72c68023218964363f299ac67212103426472601e800d1da2c48310c896fe12c089ea4061891b000130c2c8d8726fe47335178a80e1ade554060b9f55b543efd6c182387e5560960c0601873d02)).1
private def s380 : State := .scan 26325 52514 811 3
private def z380 : Certificate := (decode 4096 (inflate 187 0x19e0c601805c28c1807a64001e52e454b8577431219c57d812d3d40e0eb51abfdba868543a440c8acf80177890322f0d9363e8403a0062d20389062511b630037a03b18321e0c87e18f503cac2d5ea13fbde3e0603bd601ba4050af8c38a0f25c003c182b6008c4263e188843e750c88cc4076d8b802e911d90621818938181aea5541616ab1317dfad8304dcfcaa83aae4f1818476627a5540556186fbf5b063b0cbe2122ac5840733cb030610c8acea151ea630e454b8577431219c03037bb83420bae27fbb986038ebd601048db00fb04)).1
private def s381 : State := .scan 26325 52514 811 3
private def z381 : Certificate := (decode 4096 (inflate 1 0x1f)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s381.Closed := by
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
    checkCertificate_sound z16 s16 [s15] ⟨h15,True.intro⟩ (by decide +kernel)
  have h17 :=
    checkCertificate_sound z17 s17 [s16] ⟨h16,True.intro⟩ (by decide +kernel)
  have h18 :=
    checkCertificate_sound z18 s18 [s17] ⟨h17,True.intro⟩ (by decide +kernel)
  have h19 :=
    checkCertificate_sound z19 s19 [s18] ⟨h18,True.intro⟩ (by decide +kernel)
  have h20 :=
    checkCertificate_sound z20 s20 [s19] ⟨h19,True.intro⟩ (by decide +kernel)
  have h21 :=
    checkCertificate_sound z21 s21 [s20] ⟨h20,True.intro⟩ (by decide +kernel)
  have h22 :=
    checkCertificate_sound z22 s22 [s21] ⟨h21,True.intro⟩ (by decide +kernel)
  have h23 :=
    checkCertificate_sound z23 s23 [s22] ⟨h22,True.intro⟩ (by decide +kernel)
  have h24 :=
    checkCertificate_sound z24 s24 [s23,s14,s13] ⟨h23,⟨h14,⟨h13,True.intro⟩⟩⟩ (by decide +kernel)
  have h25 :=
    checkCertificate_sound z25 s25 [s24,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2] ⟨h24,⟨h12,⟨h11,⟨h10,⟨h9,⟨h8,⟨h7,⟨h6,⟨h5,⟨h4,⟨h3,⟨h2,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h26 :=
    checkCertificate_sound z26 s26 [s25,s1,s0] ⟨h25,⟨h1,⟨h0,True.intro⟩⟩⟩ (by decide +kernel)
  have h27 :=
    checkCertificate_sound z27 s27 [s26] ⟨h26,True.intro⟩ (by decide +kernel)
  have h28 :=
    checkCertificate_sound z28 s28 [s27] ⟨h27,True.intro⟩ (by decide +kernel)
  have h29 :=
    checkCertificate_sound z29 s29 [s28] ⟨h28,True.intro⟩ (by decide +kernel)
  have h30 :=
    checkCertificate_sound z30 s30 [s29] ⟨h29,True.intro⟩ (by decide +kernel)
  have h31 :=
    checkCertificate_sound z31 s31 [s30] ⟨h30,True.intro⟩ (by decide +kernel)
  have h32 :=
    checkCertificate_sound z32 s32 [] True.intro (by decide +kernel)
  have h33 :=
    checkCertificate_sound z33 s33 [] True.intro (by decide +kernel)
  have h34 :=
    checkCertificate_sound z34 s34 [] True.intro (by decide +kernel)
  have h35 :=
    checkCertificate_sound z35 s35 [] True.intro (by decide +kernel)
  have h36 :=
    checkCertificate_sound z36 s36 [] True.intro (by decide +kernel)
  have h37 :=
    checkCertificate_sound z37 s37 [] True.intro (by decide +kernel)
  have h38 :=
    checkCertificate_sound z38 s38 [] True.intro (by decide +kernel)
  have h39 :=
    checkCertificate_sound z39 s39 [] True.intro (by decide +kernel)
  have h40 :=
    checkCertificate_sound z40 s40 [] True.intro (by decide +kernel)
  have h41 :=
    checkCertificate_sound z41 s41 [] True.intro (by decide +kernel)
  have h42 :=
    checkCertificate_sound z42 s42 [] True.intro (by decide +kernel)
  have h43 :=
    checkCertificate_sound z43 s43 [] True.intro (by decide +kernel)
  have h44 :=
    checkCertificate_sound z44 s44 [] True.intro (by decide +kernel)
  have h45 :=
    checkCertificate_sound z45 s45 [] True.intro (by decide +kernel)
  have h46 :=
    checkCertificate_sound z46 s46 [] True.intro (by decide +kernel)
  have h47 :=
    checkCertificate_sound z47 s47 [s46] ⟨h46,True.intro⟩ (by decide +kernel)
  have h48 :=
    checkCertificate_sound z48 s48 [s47] ⟨h47,True.intro⟩ (by decide +kernel)
  have h49 :=
    checkCertificate_sound z49 s49 [s48] ⟨h48,True.intro⟩ (by decide +kernel)
  have h50 :=
    checkCertificate_sound z50 s50 [s49] ⟨h49,True.intro⟩ (by decide +kernel)
  have h51 :=
    checkCertificate_sound z51 s51 [s50] ⟨h50,True.intro⟩ (by decide +kernel)
  have h52 :=
    checkCertificate_sound z52 s52 [s51] ⟨h51,True.intro⟩ (by decide +kernel)
  have h53 :=
    checkCertificate_sound z53 s53 [s52] ⟨h52,True.intro⟩ (by decide +kernel)
  have h54 :=
    checkCertificate_sound z54 s54 [s53] ⟨h53,True.intro⟩ (by decide +kernel)
  have h55 :=
    checkCertificate_sound z55 s55 [s54] ⟨h54,True.intro⟩ (by decide +kernel)
  have h56 :=
    checkCertificate_sound z56 s56 [s55] ⟨h55,True.intro⟩ (by decide +kernel)
  have h57 :=
    checkCertificate_sound z57 s57 [s56,s45,s44,s43,s42,s41,s40,s39,s38,s37,s36,s35] ⟨h56,⟨h45,⟨h44,⟨h43,⟨h42,⟨h41,⟨h40,⟨h39,⟨h38,⟨h37,⟨h36,⟨h35,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h58 :=
    checkCertificate_sound z58 s58 [s57,s34,s33,s32] ⟨h57,⟨h34,⟨h33,⟨h32,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h59 :=
    checkCertificate_sound z59 s59 [s58] ⟨h58,True.intro⟩ (by decide +kernel)
  have h60 :=
    checkCertificate_sound z60 s60 [s59] ⟨h59,True.intro⟩ (by decide +kernel)
  have h61 :=
    checkCertificate_sound z61 s61 [s60] ⟨h60,True.intro⟩ (by decide +kernel)
  have h62 :=
    checkCertificate_sound z62 s62 [s61] ⟨h61,True.intro⟩ (by decide +kernel)
  have h63 :=
    checkCertificate_sound z63 s63 [s62] ⟨h62,True.intro⟩ (by decide +kernel)
  have h64 :=
    checkCertificate_sound z64 s64 [] True.intro (by decide +kernel)
  have h65 :=
    checkCertificate_sound z65 s65 [] True.intro (by decide +kernel)
  have h66 :=
    checkCertificate_sound z66 s66 [] True.intro (by decide +kernel)
  have h67 :=
    checkCertificate_sound z67 s67 [] True.intro (by decide +kernel)
  have h68 :=
    checkCertificate_sound z68 s68 [] True.intro (by decide +kernel)
  have h69 :=
    checkCertificate_sound z69 s69 [] True.intro (by decide +kernel)
  have h70 :=
    checkCertificate_sound z70 s70 [] True.intro (by decide +kernel)
  have h71 :=
    checkCertificate_sound z71 s71 [] True.intro (by decide +kernel)
  have h72 :=
    checkCertificate_sound z72 s72 [] True.intro (by decide +kernel)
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
    checkCertificate_sound z79 s79 [s78] ⟨h78,True.intro⟩ (by decide +kernel)
  have h80 :=
    checkCertificate_sound z80 s80 [s79] ⟨h79,True.intro⟩ (by decide +kernel)
  have h81 :=
    checkCertificate_sound z81 s81 [s80] ⟨h80,True.intro⟩ (by decide +kernel)
  have h82 :=
    checkCertificate_sound z82 s82 [s81] ⟨h81,True.intro⟩ (by decide +kernel)
  have h83 :=
    checkCertificate_sound z83 s83 [s82] ⟨h82,True.intro⟩ (by decide +kernel)
  have h84 :=
    checkCertificate_sound z84 s84 [s83] ⟨h83,True.intro⟩ (by decide +kernel)
  have h85 :=
    checkCertificate_sound z85 s85 [s84] ⟨h84,True.intro⟩ (by decide +kernel)
  have h86 :=
    checkCertificate_sound z86 s86 [s85] ⟨h85,True.intro⟩ (by decide +kernel)
  have h87 :=
    checkCertificate_sound z87 s87 [s86] ⟨h86,True.intro⟩ (by decide +kernel)
  have h88 :=
    checkCertificate_sound z88 s88 [s87,s76,s75,s74,s73,s72,s71,s70,s69,s68,s67] ⟨h87,⟨h76,⟨h75,⟨h74,⟨h73,⟨h72,⟨h71,⟨h70,⟨h69,⟨h68,⟨h67,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h89 :=
    checkCertificate_sound z89 s89 [s88,s66,s65,s64] ⟨h88,⟨h66,⟨h65,⟨h64,True.intro⟩⟩⟩⟩ (by decide +kernel)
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
    checkCertificate_sound z95 s95 [] True.intro (by decide +kernel)
  have h96 :=
    checkCertificate_sound z96 s96 [] True.intro (by decide +kernel)
  have h97 :=
    checkCertificate_sound z97 s97 [] True.intro (by decide +kernel)
  have h98 :=
    checkCertificate_sound z98 s98 [] True.intro (by decide +kernel)
  have h99 :=
    checkCertificate_sound z99 s99 [] True.intro (by decide +kernel)
  have h100 :=
    checkCertificate_sound z100 s100 [] True.intro (by decide +kernel)
  have h101 :=
    checkCertificate_sound z101 s101 [] True.intro (by decide +kernel)
  have h102 :=
    checkCertificate_sound z102 s102 [] True.intro (by decide +kernel)
  have h103 :=
    checkCertificate_sound z103 s103 [] True.intro (by decide +kernel)
  have h104 :=
    checkCertificate_sound z104 s104 [] True.intro (by decide +kernel)
  have h105 :=
    checkCertificate_sound z105 s105 [] True.intro (by decide +kernel)
  have h106 :=
    checkCertificate_sound z106 s106 [] True.intro (by decide +kernel)
  have h107 :=
    checkCertificate_sound z107 s107 [] True.intro (by decide +kernel)
  have h108 :=
    checkCertificate_sound z108 s108 [] True.intro (by decide +kernel)
  have h109 :=
    checkCertificate_sound z109 s109 [] True.intro (by decide +kernel)
  have h110 :=
    checkCertificate_sound z110 s110 [] True.intro (by decide +kernel)
  have h111 :=
    checkCertificate_sound z111 s111 [s110] ⟨h110,True.intro⟩ (by decide +kernel)
  have h112 :=
    checkCertificate_sound z112 s112 [s111] ⟨h111,True.intro⟩ (by decide +kernel)
  have h113 :=
    checkCertificate_sound z113 s113 [s112] ⟨h112,True.intro⟩ (by decide +kernel)
  have h114 :=
    checkCertificate_sound z114 s114 [s113] ⟨h113,True.intro⟩ (by decide +kernel)
  have h115 :=
    checkCertificate_sound z115 s115 [s114] ⟨h114,True.intro⟩ (by decide +kernel)
  have h116 :=
    checkCertificate_sound z116 s116 [s115] ⟨h115,True.intro⟩ (by decide +kernel)
  have h117 :=
    checkCertificate_sound z117 s117 [s116] ⟨h116,True.intro⟩ (by decide +kernel)
  have h118 :=
    checkCertificate_sound z118 s118 [s117] ⟨h117,True.intro⟩ (by decide +kernel)
  have h119 :=
    checkCertificate_sound z119 s119 [s118] ⟨h118,True.intro⟩ (by decide +kernel)
  have h120 :=
    checkCertificate_sound z120 s120 [s119,s109,s108,s107,s106,s105,s104,s103,s102,s101,s100,s99,s98] ⟨h119,⟨h109,⟨h108,⟨h107,⟨h106,⟨h105,⟨h104,⟨h103,⟨h102,⟨h101,⟨h100,⟨h99,⟨h98,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h121 :=
    checkCertificate_sound z121 s121 [s120,s97,s96,s95] ⟨h120,⟨h97,⟨h96,⟨h95,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h122 :=
    checkCertificate_sound z122 s122 [s121] ⟨h121,True.intro⟩ (by decide +kernel)
  have h123 :=
    checkCertificate_sound z123 s123 [s122] ⟨h122,True.intro⟩ (by decide +kernel)
  have h124 :=
    checkCertificate_sound z124 s124 [s123] ⟨h123,True.intro⟩ (by decide +kernel)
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
    checkCertificate_sound z130 s130 [] True.intro (by decide +kernel)
  have h131 :=
    checkCertificate_sound z131 s131 [] True.intro (by decide +kernel)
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
    checkCertificate_sound z137 s137 [] True.intro (by decide +kernel)
  have h138 :=
    checkCertificate_sound z138 s138 [] True.intro (by decide +kernel)
  have h139 :=
    checkCertificate_sound z139 s139 [s138] ⟨h138,True.intro⟩ (by decide +kernel)
  have h140 :=
    checkCertificate_sound z140 s140 [s139] ⟨h139,True.intro⟩ (by decide +kernel)
  have h141 :=
    checkCertificate_sound z141 s141 [s140] ⟨h140,True.intro⟩ (by decide +kernel)
  have h142 :=
    checkCertificate_sound z142 s142 [s141] ⟨h141,True.intro⟩ (by decide +kernel)
  have h143 :=
    checkCertificate_sound z143 s143 [s142] ⟨h142,True.intro⟩ (by decide +kernel)
  have h144 :=
    checkCertificate_sound z144 s144 [s143] ⟨h143,True.intro⟩ (by decide +kernel)
  have h145 :=
    checkCertificate_sound z145 s145 [s144] ⟨h144,True.intro⟩ (by decide +kernel)
  have h146 :=
    checkCertificate_sound z146 s146 [s145] ⟨h145,True.intro⟩ (by decide +kernel)
  have h147 :=
    checkCertificate_sound z147 s147 [s146] ⟨h146,True.intro⟩ (by decide +kernel)
  have h148 :=
    checkCertificate_sound z148 s148 [s147] ⟨h147,True.intro⟩ (by decide +kernel)
  have h149 :=
    checkCertificate_sound z149 s149 [s148] ⟨h148,True.intro⟩ (by decide +kernel)
  have h150 :=
    checkCertificate_sound z150 s150 [s149,s137,s136,s135,s134,s133,s132,s131,s130,s129,s128] ⟨h149,⟨h137,⟨h136,⟨h135,⟨h134,⟨h133,⟨h132,⟨h131,⟨h130,⟨h129,⟨h128,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h151 :=
    checkCertificate_sound z151 s151 [s150,s127,s126,s125] ⟨h150,⟨h127,⟨h126,⟨h125,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h152 :=
    checkCertificate_sound z152 s152 [s151] ⟨h151,True.intro⟩ (by decide +kernel)
  have h153 :=
    checkCertificate_sound z153 s153 [] True.intro (by decide +kernel)
  have h154 :=
    checkCertificate_sound z154 s154 [] True.intro (by decide +kernel)
  have h155 :=
    checkCertificate_sound z155 s155 [] True.intro (by decide +kernel)
  have h156 :=
    checkCertificate_sound z156 s156 [] True.intro (by decide +kernel)
  have h157 :=
    checkCertificate_sound z157 s157 [] True.intro (by decide +kernel)
  have h158 :=
    checkCertificate_sound z158 s158 [] True.intro (by decide +kernel)
  have h159 :=
    checkCertificate_sound z159 s159 [] True.intro (by decide +kernel)
  have h160 :=
    checkCertificate_sound z160 s160 [] True.intro (by decide +kernel)
  have h161 :=
    checkCertificate_sound z161 s161 [] True.intro (by decide +kernel)
  have h162 :=
    checkCertificate_sound z162 s162 [] True.intro (by decide +kernel)
  have h163 :=
    checkCertificate_sound z163 s163 [] True.intro (by decide +kernel)
  have h164 :=
    checkCertificate_sound z164 s164 [] True.intro (by decide +kernel)
  have h165 :=
    checkCertificate_sound z165 s165 [] True.intro (by decide +kernel)
  have h166 :=
    checkCertificate_sound z166 s166 [] True.intro (by decide +kernel)
  have h167 :=
    checkCertificate_sound z167 s167 [s166] ⟨h166,True.intro⟩ (by decide +kernel)
  have h168 :=
    checkCertificate_sound z168 s168 [s167] ⟨h167,True.intro⟩ (by decide +kernel)
  have h169 :=
    checkCertificate_sound z169 s169 [s168] ⟨h168,True.intro⟩ (by decide +kernel)
  have h170 :=
    checkCertificate_sound z170 s170 [s169] ⟨h169,True.intro⟩ (by decide +kernel)
  have h171 :=
    checkCertificate_sound z171 s171 [s170] ⟨h170,True.intro⟩ (by decide +kernel)
  have h172 :=
    checkCertificate_sound z172 s172 [s171] ⟨h171,True.intro⟩ (by decide +kernel)
  have h173 :=
    checkCertificate_sound z173 s173 [s172] ⟨h172,True.intro⟩ (by decide +kernel)
  have h174 :=
    checkCertificate_sound z174 s174 [s173] ⟨h173,True.intro⟩ (by decide +kernel)
  have h175 :=
    checkCertificate_sound z175 s175 [s174] ⟨h174,True.intro⟩ (by decide +kernel)
  have h176 :=
    checkCertificate_sound z176 s176 [s175] ⟨h175,True.intro⟩ (by decide +kernel)
  have h177 :=
    checkCertificate_sound z177 s177 [s176] ⟨h176,True.intro⟩ (by decide +kernel)
  have h178 :=
    checkCertificate_sound z178 s178 [s177,s165,s164,s163,s162,s161,s160,s159,s158,s157,s156] ⟨h177,⟨h165,⟨h164,⟨h163,⟨h162,⟨h161,⟨h160,⟨h159,⟨h158,⟨h157,⟨h156,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h179 :=
    checkCertificate_sound z179 s179 [s178,s155,s154,s153] ⟨h178,⟨h155,⟨h154,⟨h153,True.intro⟩⟩⟩⟩ (by decide +kernel)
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
    checkCertificate_sound z192 s192 [s191] ⟨h191,True.intro⟩ (by decide +kernel)
  have h193 :=
    checkCertificate_sound z193 s193 [s192] ⟨h192,True.intro⟩ (by decide +kernel)
  have h194 :=
    checkCertificate_sound z194 s194 [s193] ⟨h193,True.intro⟩ (by decide +kernel)
  have h195 :=
    checkCertificate_sound z195 s195 [s194] ⟨h194,True.intro⟩ (by decide +kernel)
  have h196 :=
    checkCertificate_sound z196 s196 [s195] ⟨h195,True.intro⟩ (by decide +kernel)
  have h197 :=
    checkCertificate_sound z197 s197 [s196] ⟨h196,True.intro⟩ (by decide +kernel)
  have h198 :=
    checkCertificate_sound z198 s198 [s197] ⟨h197,True.intro⟩ (by decide +kernel)
  have h199 :=
    checkCertificate_sound z199 s199 [s198] ⟨h198,True.intro⟩ (by decide +kernel)
  have h200 :=
    checkCertificate_sound z200 s200 [s199] ⟨h199,True.intro⟩ (by decide +kernel)
  have h201 :=
    checkCertificate_sound z201 s201 [s200] ⟨h200,True.intro⟩ (by decide +kernel)
  have h202 :=
    checkCertificate_sound z202 s202 [s201,s190] ⟨h201,⟨h190,True.intro⟩⟩ (by decide +kernel)
  have h203 :=
    checkCertificate_sound z203 s203 [s202,s189,s188,s187,s186,s185,s184,s183,s182,s181] ⟨h202,⟨h189,⟨h188,⟨h187,⟨h186,⟨h185,⟨h184,⟨h183,⟨h182,⟨h181,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h204 :=
    checkCertificate_sound z204 s204 [] True.intro (by decide +kernel)
  have h205 :=
    checkCertificate_sound z205 s205 [] True.intro (by decide +kernel)
  have h206 :=
    checkCertificate_sound z206 s206 [] True.intro (by decide +kernel)
  have h207 :=
    checkCertificate_sound z207 s207 [] True.intro (by decide +kernel)
  have h208 :=
    checkCertificate_sound z208 s208 [] True.intro (by decide +kernel)
  have h209 :=
    checkCertificate_sound z209 s209 [] True.intro (by decide +kernel)
  have h210 :=
    checkCertificate_sound z210 s210 [] True.intro (by decide +kernel)
  have h211 :=
    checkCertificate_sound z211 s211 [] True.intro (by decide +kernel)
  have h212 :=
    checkCertificate_sound z212 s212 [] True.intro (by decide +kernel)
  have h213 :=
    checkCertificate_sound z213 s213 [s212] ⟨h212,True.intro⟩ (by decide +kernel)
  have h214 :=
    checkCertificate_sound z214 s214 [s213] ⟨h213,True.intro⟩ (by decide +kernel)
  have h215 :=
    checkCertificate_sound z215 s215 [s214] ⟨h214,True.intro⟩ (by decide +kernel)
  have h216 :=
    checkCertificate_sound z216 s216 [s215] ⟨h215,True.intro⟩ (by decide +kernel)
  have h217 :=
    checkCertificate_sound z217 s217 [s216] ⟨h216,True.intro⟩ (by decide +kernel)
  have h218 :=
    checkCertificate_sound z218 s218 [s217] ⟨h217,True.intro⟩ (by decide +kernel)
  have h219 :=
    checkCertificate_sound z219 s219 [s218] ⟨h218,True.intro⟩ (by decide +kernel)
  have h220 :=
    checkCertificate_sound z220 s220 [s219] ⟨h219,True.intro⟩ (by decide +kernel)
  have h221 :=
    checkCertificate_sound z221 s221 [s220] ⟨h220,True.intro⟩ (by decide +kernel)
  have h222 :=
    checkCertificate_sound z222 s222 [s221] ⟨h221,True.intro⟩ (by decide +kernel)
  have h223 :=
    checkCertificate_sound z223 s223 [s222] ⟨h222,True.intro⟩ (by decide +kernel)
  have h224 :=
    checkCertificate_sound z224 s224 [] True.intro (by decide +kernel)
  have h225 :=
    checkCertificate_sound z225 s225 [] True.intro (by decide +kernel)
  have h226 :=
    checkCertificate_sound z226 s226 [] True.intro (by decide +kernel)
  have h227 :=
    checkCertificate_sound z227 s227 [] True.intro (by decide +kernel)
  have h228 :=
    checkCertificate_sound z228 s228 [] True.intro (by decide +kernel)
  have h229 :=
    checkCertificate_sound z229 s229 [] True.intro (by decide +kernel)
  have h230 :=
    checkCertificate_sound z230 s230 [] True.intro (by decide +kernel)
  have h231 :=
    checkCertificate_sound z231 s231 [] True.intro (by decide +kernel)
  have h232 :=
    checkCertificate_sound z232 s232 [s231] ⟨h231,True.intro⟩ (by decide +kernel)
  have h233 :=
    checkCertificate_sound z233 s233 [s232] ⟨h232,True.intro⟩ (by decide +kernel)
  have h234 :=
    checkCertificate_sound z234 s234 [s233] ⟨h233,True.intro⟩ (by decide +kernel)
  have h235 :=
    checkCertificate_sound z235 s235 [s234] ⟨h234,True.intro⟩ (by decide +kernel)
  have h236 :=
    checkCertificate_sound z236 s236 [s235] ⟨h235,True.intro⟩ (by decide +kernel)
  have h237 :=
    checkCertificate_sound z237 s237 [s236] ⟨h236,True.intro⟩ (by decide +kernel)
  have h238 :=
    checkCertificate_sound z238 s238 [s237] ⟨h237,True.intro⟩ (by decide +kernel)
  have h239 :=
    checkCertificate_sound z239 s239 [s238] ⟨h238,True.intro⟩ (by decide +kernel)
  have h240 :=
    checkCertificate_sound z240 s240 [s239] ⟨h239,True.intro⟩ (by decide +kernel)
  have h241 :=
    checkCertificate_sound z241 s241 [s240] ⟨h240,True.intro⟩ (by decide +kernel)
  have h242 :=
    checkCertificate_sound z242 s242 [s241] ⟨h241,True.intro⟩ (by decide +kernel)
  have h243 :=
    checkCertificate_sound z243 s243 [] True.intro (by decide +kernel)
  have h244 :=
    checkCertificate_sound z244 s244 [] True.intro (by decide +kernel)
  have h245 :=
    checkCertificate_sound z245 s245 [] True.intro (by decide +kernel)
  have h246 :=
    checkCertificate_sound z246 s246 [] True.intro (by decide +kernel)
  have h247 :=
    checkCertificate_sound z247 s247 [] True.intro (by decide +kernel)
  have h248 :=
    checkCertificate_sound z248 s248 [] True.intro (by decide +kernel)
  have h249 :=
    checkCertificate_sound z249 s249 [s248] ⟨h248,True.intro⟩ (by decide +kernel)
  have h250 :=
    checkCertificate_sound z250 s250 [s249] ⟨h249,True.intro⟩ (by decide +kernel)
  have h251 :=
    checkCertificate_sound z251 s251 [s250] ⟨h250,True.intro⟩ (by decide +kernel)
  have h252 :=
    checkCertificate_sound z252 s252 [s251] ⟨h251,True.intro⟩ (by decide +kernel)
  have h253 :=
    checkCertificate_sound z253 s253 [s252] ⟨h252,True.intro⟩ (by decide +kernel)
  have h254 :=
    checkCertificate_sound z254 s254 [s253] ⟨h253,True.intro⟩ (by decide +kernel)
  have h255 :=
    checkCertificate_sound z255 s255 [s254] ⟨h254,True.intro⟩ (by decide +kernel)
  have h256 :=
    checkCertificate_sound z256 s256 [s255] ⟨h255,True.intro⟩ (by decide +kernel)
  have h257 :=
    checkCertificate_sound z257 s257 [s256] ⟨h256,True.intro⟩ (by decide +kernel)
  have h258 :=
    checkCertificate_sound z258 s258 [s257] ⟨h257,True.intro⟩ (by decide +kernel)
  have h259 :=
    checkCertificate_sound z259 s259 [] True.intro (by decide +kernel)
  have h260 :=
    checkCertificate_sound z260 s260 [] True.intro (by decide +kernel)
  have h261 :=
    checkCertificate_sound z261 s261 [] True.intro (by decide +kernel)
  have h262 :=
    checkCertificate_sound z262 s262 [] True.intro (by decide +kernel)
  have h263 :=
    checkCertificate_sound z263 s263 [s262] ⟨h262,True.intro⟩ (by decide +kernel)
  have h264 :=
    checkCertificate_sound z264 s264 [s263] ⟨h263,True.intro⟩ (by decide +kernel)
  have h265 :=
    checkCertificate_sound z265 s265 [s264] ⟨h264,True.intro⟩ (by decide +kernel)
  have h266 :=
    checkCertificate_sound z266 s266 [s265] ⟨h265,True.intro⟩ (by decide +kernel)
  have h267 :=
    checkCertificate_sound z267 s267 [s266] ⟨h266,True.intro⟩ (by decide +kernel)
  have h268 :=
    checkCertificate_sound z268 s268 [s267] ⟨h267,True.intro⟩ (by decide +kernel)
  have h269 :=
    checkCertificate_sound z269 s269 [s268] ⟨h268,True.intro⟩ (by decide +kernel)
  have h270 :=
    checkCertificate_sound z270 s270 [s269] ⟨h269,True.intro⟩ (by decide +kernel)
  have h271 :=
    checkCertificate_sound z271 s271 [s270] ⟨h270,True.intro⟩ (by decide +kernel)
  have h272 :=
    checkCertificate_sound z272 s272 [s271] ⟨h271,True.intro⟩ (by decide +kernel)
  have h273 :=
    checkCertificate_sound z273 s273 [s272] ⟨h272,True.intro⟩ (by decide +kernel)
  have h274 :=
    checkCertificate_sound z274 s274 [] True.intro (by decide +kernel)
  have h275 :=
    checkCertificate_sound z275 s275 [] True.intro (by decide +kernel)
  have h276 :=
    checkCertificate_sound z276 s276 [s275] ⟨h275,True.intro⟩ (by decide +kernel)
  have h277 :=
    checkCertificate_sound z277 s277 [s276] ⟨h276,True.intro⟩ (by decide +kernel)
  have h278 :=
    checkCertificate_sound z278 s278 [s277] ⟨h277,True.intro⟩ (by decide +kernel)
  have h279 :=
    checkCertificate_sound z279 s279 [s278] ⟨h278,True.intro⟩ (by decide +kernel)
  have h280 :=
    checkCertificate_sound z280 s280 [s279] ⟨h279,True.intro⟩ (by decide +kernel)
  have h281 :=
    checkCertificate_sound z281 s281 [s280] ⟨h280,True.intro⟩ (by decide +kernel)
  have h282 :=
    checkCertificate_sound z282 s282 [s281] ⟨h281,True.intro⟩ (by decide +kernel)
  have h283 :=
    checkCertificate_sound z283 s283 [s282] ⟨h282,True.intro⟩ (by decide +kernel)
  have h284 :=
    checkCertificate_sound z284 s284 [s283] ⟨h283,True.intro⟩ (by decide +kernel)
  have h285 :=
    checkCertificate_sound z285 s285 [s284] ⟨h284,True.intro⟩ (by decide +kernel)
  have h286 :=
    checkCertificate_sound z286 s286 [s285] ⟨h285,True.intro⟩ (by decide +kernel)
  have h287 :=
    checkCertificate_sound z287 s287 [] True.intro (by decide +kernel)
  have h288 :=
    checkCertificate_sound z288 s288 [s287] ⟨h287,True.intro⟩ (by decide +kernel)
  have h289 :=
    checkCertificate_sound z289 s289 [s288] ⟨h288,True.intro⟩ (by decide +kernel)
  have h290 :=
    checkCertificate_sound z290 s290 [s289] ⟨h289,True.intro⟩ (by decide +kernel)
  have h291 :=
    checkCertificate_sound z291 s291 [s290] ⟨h290,True.intro⟩ (by decide +kernel)
  have h292 :=
    checkCertificate_sound z292 s292 [s291] ⟨h291,True.intro⟩ (by decide +kernel)
  have h293 :=
    checkCertificate_sound z293 s293 [s292] ⟨h292,True.intro⟩ (by decide +kernel)
  have h294 :=
    checkCertificate_sound z294 s294 [s293] ⟨h293,True.intro⟩ (by decide +kernel)
  have h295 :=
    checkCertificate_sound z295 s295 [s294] ⟨h294,True.intro⟩ (by decide +kernel)
  have h296 :=
    checkCertificate_sound z296 s296 [s295] ⟨h295,True.intro⟩ (by decide +kernel)
  have h297 :=
    checkCertificate_sound z297 s297 [s296] ⟨h296,True.intro⟩ (by decide +kernel)
  have h298 :=
    checkCertificate_sound z298 s298 [] True.intro (by decide +kernel)
  have h299 :=
    checkCertificate_sound z299 s299 [s298] ⟨h298,True.intro⟩ (by decide +kernel)
  have h300 :=
    checkCertificate_sound z300 s300 [s299] ⟨h299,True.intro⟩ (by decide +kernel)
  have h301 :=
    checkCertificate_sound z301 s301 [s300] ⟨h300,True.intro⟩ (by decide +kernel)
  have h302 :=
    checkCertificate_sound z302 s302 [s301] ⟨h301,True.intro⟩ (by decide +kernel)
  have h303 :=
    checkCertificate_sound z303 s303 [s302] ⟨h302,True.intro⟩ (by decide +kernel)
  have h304 :=
    checkCertificate_sound z304 s304 [s303] ⟨h303,True.intro⟩ (by decide +kernel)
  have h305 :=
    checkCertificate_sound z305 s305 [s304] ⟨h304,True.intro⟩ (by decide +kernel)
  have h306 :=
    checkCertificate_sound z306 s306 [s305] ⟨h305,True.intro⟩ (by decide +kernel)
  have h307 :=
    checkCertificate_sound z307 s307 [s306] ⟨h306,True.intro⟩ (by decide +kernel)
  have h308 :=
    checkCertificate_sound z308 s308 [] True.intro (by decide +kernel)
  have h309 :=
    checkCertificate_sound z309 s309 [s308] ⟨h308,True.intro⟩ (by decide +kernel)
  have h310 :=
    checkCertificate_sound z310 s310 [s309] ⟨h309,True.intro⟩ (by decide +kernel)
  have h311 :=
    checkCertificate_sound z311 s311 [s310] ⟨h310,True.intro⟩ (by decide +kernel)
  have h312 :=
    checkCertificate_sound z312 s312 [s311] ⟨h311,True.intro⟩ (by decide +kernel)
  have h313 :=
    checkCertificate_sound z313 s313 [s312] ⟨h312,True.intro⟩ (by decide +kernel)
  have h314 :=
    checkCertificate_sound z314 s314 [s313] ⟨h313,True.intro⟩ (by decide +kernel)
  have h315 :=
    checkCertificate_sound z315 s315 [s314] ⟨h314,True.intro⟩ (by decide +kernel)
  have h316 :=
    checkCertificate_sound z316 s316 [s315] ⟨h315,True.intro⟩ (by decide +kernel)
  have h317 :=
    checkCertificate_sound z317 s317 [s316] ⟨h316,True.intro⟩ (by decide +kernel)
  have h318 :=
    checkCertificate_sound z318 s318 [] True.intro (by decide +kernel)
  have h319 :=
    checkCertificate_sound z319 s319 [s318] ⟨h318,True.intro⟩ (by decide +kernel)
  have h320 :=
    checkCertificate_sound z320 s320 [s319] ⟨h319,True.intro⟩ (by decide +kernel)
  have h321 :=
    checkCertificate_sound z321 s321 [s320] ⟨h320,True.intro⟩ (by decide +kernel)
  have h322 :=
    checkCertificate_sound z322 s322 [s321] ⟨h321,True.intro⟩ (by decide +kernel)
  have h323 :=
    checkCertificate_sound z323 s323 [s322] ⟨h322,True.intro⟩ (by decide +kernel)
  have h324 :=
    checkCertificate_sound z324 s324 [s323] ⟨h323,True.intro⟩ (by decide +kernel)
  have h325 :=
    checkCertificate_sound z325 s325 [s324] ⟨h324,True.intro⟩ (by decide +kernel)
  have h326 :=
    checkCertificate_sound z326 s326 [s325] ⟨h325,True.intro⟩ (by decide +kernel)
  have h327 :=
    checkCertificate_sound z327 s327 [] True.intro (by decide +kernel)
  have h328 :=
    checkCertificate_sound z328 s328 [s327] ⟨h327,True.intro⟩ (by decide +kernel)
  have h329 :=
    checkCertificate_sound z329 s329 [s328] ⟨h328,True.intro⟩ (by decide +kernel)
  have h330 :=
    checkCertificate_sound z330 s330 [s329] ⟨h329,True.intro⟩ (by decide +kernel)
  have h331 :=
    checkCertificate_sound z331 s331 [s330] ⟨h330,True.intro⟩ (by decide +kernel)
  have h332 :=
    checkCertificate_sound z332 s332 [s331] ⟨h331,True.intro⟩ (by decide +kernel)
  have h333 :=
    checkCertificate_sound z333 s333 [s332] ⟨h332,True.intro⟩ (by decide +kernel)
  have h334 :=
    checkCertificate_sound z334 s334 [s333] ⟨h333,True.intro⟩ (by decide +kernel)
  have h335 :=
    checkCertificate_sound z335 s335 [] True.intro (by decide +kernel)
  have h336 :=
    checkCertificate_sound z336 s336 [s335] ⟨h335,True.intro⟩ (by decide +kernel)
  have h337 :=
    checkCertificate_sound z337 s337 [s336] ⟨h336,True.intro⟩ (by decide +kernel)
  have h338 :=
    checkCertificate_sound z338 s338 [s337] ⟨h337,True.intro⟩ (by decide +kernel)
  have h339 :=
    checkCertificate_sound z339 s339 [s338] ⟨h338,True.intro⟩ (by decide +kernel)
  have h340 :=
    checkCertificate_sound z340 s340 [s339] ⟨h339,True.intro⟩ (by decide +kernel)
  have h341 :=
    checkCertificate_sound z341 s341 [s340] ⟨h340,True.intro⟩ (by decide +kernel)
  have h342 :=
    checkCertificate_sound z342 s342 [] True.intro (by decide +kernel)
  have h343 :=
    checkCertificate_sound z343 s343 [s342] ⟨h342,True.intro⟩ (by decide +kernel)
  have h344 :=
    checkCertificate_sound z344 s344 [s343] ⟨h343,True.intro⟩ (by decide +kernel)
  have h345 :=
    checkCertificate_sound z345 s345 [s344] ⟨h344,True.intro⟩ (by decide +kernel)
  have h346 :=
    checkCertificate_sound z346 s346 [s345] ⟨h345,True.intro⟩ (by decide +kernel)
  have h347 :=
    checkCertificate_sound z347 s347 [s346] ⟨h346,True.intro⟩ (by decide +kernel)
  have h348 :=
    checkCertificate_sound z348 s348 [] True.intro (by decide +kernel)
  have h349 :=
    checkCertificate_sound z349 s349 [s348] ⟨h348,True.intro⟩ (by decide +kernel)
  have h350 :=
    checkCertificate_sound z350 s350 [s349] ⟨h349,True.intro⟩ (by decide +kernel)
  have h351 :=
    checkCertificate_sound z351 s351 [s350] ⟨h350,True.intro⟩ (by decide +kernel)
  have h352 :=
    checkCertificate_sound z352 s352 [s351] ⟨h351,True.intro⟩ (by decide +kernel)
  have h353 :=
    checkCertificate_sound z353 s353 [] True.intro (by decide +kernel)
  have h354 :=
    checkCertificate_sound z354 s354 [s353] ⟨h353,True.intro⟩ (by decide +kernel)
  have h355 :=
    checkCertificate_sound z355 s355 [s354] ⟨h354,True.intro⟩ (by decide +kernel)
  have h356 :=
    checkCertificate_sound z356 s356 [s355] ⟨h355,True.intro⟩ (by decide +kernel)
  have h357 :=
    checkCertificate_sound z357 s357 [] True.intro (by decide +kernel)
  have h358 :=
    checkCertificate_sound z358 s358 [s357] ⟨h357,True.intro⟩ (by decide +kernel)
  have h359 :=
    checkCertificate_sound z359 s359 [s358] ⟨h358,True.intro⟩ (by decide +kernel)
  have h360 :=
    checkCertificate_sound z360 s360 [s359] ⟨h359,True.intro⟩ (by decide +kernel)
  have h361 :=
    checkCertificate_sound z361 s361 [] True.intro (by decide +kernel)
  have h362 :=
    checkCertificate_sound z362 s362 [s361] ⟨h361,True.intro⟩ (by decide +kernel)
  have h363 :=
    checkCertificate_sound z363 s363 [s362] ⟨h362,True.intro⟩ (by decide +kernel)
  have h364 :=
    checkCertificate_sound z364 s364 [] True.intro (by decide +kernel)
  have h365 :=
    checkCertificate_sound z365 s365 [s364] ⟨h364,True.intro⟩ (by decide +kernel)
  have h366 :=
    checkCertificate_sound z366 s366 [] True.intro (by decide +kernel)
  have h367 :=
    checkCertificate_sound z367 s367 [s366] ⟨h366,True.intro⟩ (by decide +kernel)
  have h368 :=
    checkCertificate_sound z368 s368 [] True.intro (by decide +kernel)
  have h369 :=
    checkCertificate_sound z369 s369 [s368] ⟨h368,True.intro⟩ (by decide +kernel)
  have h370 :=
    checkCertificate_sound z370 s370 [] True.intro (by decide +kernel)
  have h371 :=
    checkCertificate_sound z371 s371 [] True.intro (by decide +kernel)
  have h372 :=
    checkCertificate_sound z372 s372 [] True.intro (by decide +kernel)
  have h373 :=
    checkCertificate_sound z373 s373 [s372,s371,s370] ⟨h372,⟨h371,⟨h370,True.intro⟩⟩⟩ (by decide +kernel)
  have h374 :=
    checkCertificate_sound z374 s374 [s373,s369,s367,s365] ⟨h373,⟨h369,⟨h367,⟨h365,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h375 :=
    checkCertificate_sound z375 s375 [s374,s363,s360,s356,s352] ⟨h374,⟨h363,⟨h360,⟨h356,⟨h352,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h376 :=
    checkCertificate_sound z376 s376 [s375,s347,s341,s334,s326,s317,s307] ⟨h375,⟨h347,⟨h341,⟨h334,⟨h326,⟨h317,⟨h307,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h377 :=
    checkCertificate_sound z377 s377 [s376,s297,s286,s274,s273,s261,s260,s259,s258,s247,s246,s245,s244,s243,s242,s230,s229,s228,s227,s226,s225,s224] ⟨h376,⟨h297,⟨h286,⟨h274,⟨h273,⟨h261,⟨h260,⟨h259,⟨h258,⟨h247,⟨h246,⟨h245,⟨h244,⟨h243,⟨h242,⟨h230,⟨h229,⟨h228,⟨h227,⟨h226,⟨h225,⟨h224,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h378 :=
    checkCertificate_sound z378 s378 [s377,s223,s211,s210,s209,s208,s207,s206,s205,s204,s203,s180,s179] ⟨h377,⟨h223,⟨h211,⟨h210,⟨h209,⟨h208,⟨h207,⟨h206,⟨h205,⟨h204,⟨h203,⟨h180,⟨h179,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h379 :=
    checkCertificate_sound z379 s379 [s378,s152,s124] ⟨h378,⟨h152,⟨h124,True.intro⟩⟩⟩ (by decide +kernel)
  have h380 :=
    checkCertificate_sound z380 s380 [s379,s94,s63,s31] ⟨h379,⟨h94,⟨h63,⟨h31,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h381 :=
    checkCertificate_sound z381 s381 [s380] ⟨h380,True.intro⟩ (by decide +kernel)
  exact h381

private theorem close0 : (State.scan 26325 52514 811 3).Closed := allRoots

end OddWeirdFourCertificateArithmetic

open OddWeirdFourCertificateArithmetic OddWeirdFourCertificateCoordinates in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro b q j value twoFive evenFive split base prime coprime largest
  dsimp only
  intro bound odd abundant primitive many count deficiency remainder primeEq before after divides positive cases
  have rep : 2 ≤ j+2 := by omega
  obtain ⟨ys,coords,length,fit,_,candidate⟩ := candidateCoordinates value twoFive base prime coprime largest
    rep odd primitive many count deficiency primeEq bound divides positive cases
  have bPos : 0 < b := by omega
  obtain ⟨seven,eleven,exp⟩ := smallPrimesAtFour bPos prime rep primitive value twoFive
  obtain ⟨fiveExp,thirteenExp⟩ := exp split.1
  cases ys with
  | nil => simp at length
  | cons pa rest =>
    rcases pa with ⟨p,a⟩
    obtain ⟨rfl,rfl⟩ := thirteenIsFirst bPos coords (firstAfterFive coords fit seven eleven) split.1 thirteenExp
    have tail : TailFits 15 (rest++[(q,j+2)]) := fit.2.2.2.2.2
    cases rest with
    | nil => simp at length
    | cons sc xs =>
      rcases sc with ⟨s,c⟩
      have low : 811 ≤ s := by
        by_contra! h
        have start : 15 ≤ s := tail.1
        apply split.2
        exact ⟨s,baseFactor (a:=c) coords (by simp),by omega,h⟩
      have tailFits : TailFits 811 (((s,c)::xs)++[(q,j+2)]) := ⟨low,tail.2⟩
      have slots : ((s,c)::xs).length=3 := by simp at length ⊢; omega
      apply close0 ((s,c)::xs) slots q (j+2) rep tailFits
      exact candidateAfterThirteen fiveExp candidate
