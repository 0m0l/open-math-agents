import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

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
    · exact (by decide +kernel : ¬ (3^4*25*7:ℕ).Deficient) defic
    · exact (by decide +kernel : ¬ (3^4*25*11:ℕ).Deficient) defic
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

theorem tinyImpossible {allowed : ℕ → Prop}
    (branches : ∀ r : ℕ, 3 ≤ r → r ≤ 10 → allowed (r+3) → Power (3^4) (powerSum 3 4) 5 2 r)
    {b q e : ℕ} (value : b.factorization 3=4)
    (twoFive : 2 ≤ b.factorization 5) (base : 1 < b) (prime : q.Prime) (coprime : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q) (repeatPower : 2 ≤ e)
    (odd : Odd (b*q^e)) (primitive : ∀ d∈(b*q^e).properDivisors,d.Deficient)
    (many : 5 < (b*q^e).primeFactors.card) (count : allowed (b*q^e).primeFactors.card)
    (smallDeficiency : 0 < (b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ))
    (primeEq : (q : ℤ) = 2*(∑ d ∈ b.properDivisors, (d : ℤ))/
      ((b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ))+2)
    (bound : b*q^e < 10^21)
    (gcdDivides : (Nat.gcd (sigma 1 b) (2*b) : ℤ) ∣ (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ))
    (excessPositive : 0 < (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ))
    (excessValues : let E : ℤ := (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ)
      E=2 ∨ E=7 ∨ E=11 ∨ E=22) : False := by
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
  have slotsLo : 3 ≤ ys.length := by simp only [List.length_cons] at baseCard; omega
  have numCoordinates : number (primeCoordinates b) = b := primeCoordinates_prod bPos.ne'
  have num : 3^b.factorization 3*(5^b.factorization 5*number ys) = b := by
    simpa only [coords,number_cons] using numCoordinates
  have numLeft : (3^b.factorization 3*5^b.factorization 5)*number ys = b := by
    rw [Nat.mul_assoc,num]
  have enoughFactors : (b*q^e).primeFactors.card = ys.length+3 := by
    simp only [List.length_cons] at baseCard
    omega
  have slotsHi : ys.length ≤ 10 := by
    by_contra! above
    have right := minimum_le fits (last_repeated ys repeatPower)
    simp only [List.length_append,List.length_singleton,totalNumber] at right
    have minTail := (minimum_mono_length (p:=7) (by decide)) (show 12 ≤ ys.length+1 by omega)
    have minFive : 25 ≤ 5^b.factorization 5 := Nat.pow_le_pow_right (by decide : 0 < 5) twoFive
    have huge : 10^21 ≤ (3^4*25)*minimum 7 12 := by decide +kernel
    have lower := Nat.mul_le_mul (Nat.mul_le_mul_left (3^4) minFive) (minTail.trans right)
    have final : (3^4*25)*minimum 7 12 ≤ b*q^e := by
      simpa only [← value,← Nat.mul_assoc,numLeft] using lower
    exact bound.not_ge (huge.trans final)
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
  have selected : allowed (ys.length+3) := enoughFactors ▸ count
  apply branches _ slotsLo slotsHi selected _ twoFive ys rfl q e repeatPower fits
  simpa only [← value,Nat.mul_assoc,num,sumB] using candidate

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
  #[(0x5555,2), (0xaaaa,2), (0x55555555,4), (0xaaaaaaaa,4), (0x5555555555555555,8), (0xaaaaaaaaaaaaaaaa,8), (0x55555555555555555555555555555555,16), (0xc18,2), (0x1830,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16), (0x3060,2), (0xc60,2), (0x1860,2), (0x630,2), (0x6183,2), (0x5555555555555555555555555555555555555555555555555555555555555555,32)],
  #[(0x555555,3), (0xc306,2), (0x618,2), (0x18c,2), (0x3180,2), (0xc183,2), (0x3186,2), (0xc0c,2), (0xaaaaaa,3), (0x306,2), (0xc186,2), (0x618c,2), (0xc063,2), (0xc180,2), (0xc060,2), (0x183,2)],
  #[(0xc18c,2), (0x3030,2), (0xc618,2), (0x1863,2), (0x180,2), (0x555555555555555555555555,12), (0x61830,3), (0x8186,2), (0x60c,2), (0x180c,2), (0x60,2), (0xc603,2), (0x186,2), (0x3183,2), (0x6180,2), (0x30c0,2)],
  #[(0x60c18,3), (0xaaaaaaaaaaaaaaaaaaaaaaaa,12), (0x1860c0,3), (0x1bd5,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,32), (0x30c,2), (0x603,2), (0x5555555555,5), (0x63018,3), (0xc31860,3), (0x3063,2), (0x55555555555555,7), (0xc3060,3), (0xc030,2), (0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555,64), (0x600,2)],
  #[(0xc03,2), (0x618c3,3), (0x8180,2), (0xdea,2), (0x555555555555,6), (0x18c306,3), (0x180c60,3), (0xaaaaaaaaaa,5), (0xc0c3,2), (0x7aaaaa,3), (0xfeec,2), (0x618c30,3), (0xfdd8,2), (0xfbb0,2), (0xaaaaaaaaaaaaaa,7), (0xf555,2)],
  #[(0x183063,3), (0x300,2), (0x30c18,3), (0xc3186,3), (0x1800,2), (0xc18186,3), (0xc1860c0c,4), (0x8183,2), (0x18306,3), (0x3018,2), (0x183060,3), (0xc6183,3), (0x30c618,3), (0x3018c,3), (0x30c0c,3), (0xc318,2)],
  #[(0x30c6180,4), (0x3c78,2), (0xaaaaaaaaaaaa,6), (0x7aaa,2), (0xc60c,2), (0x6300,2), (0xf55555,3), (0xc1831830,4), (0xc1830,3), (0xc0630c18,4), (0xc61830,3), (0x303018,3), (0xc300,2), (0xd555,2), (0x3060c60,4), (0x5555555555555555555555,11)],
  #[(0x18630c,3), (0x3180c0,3), (0x79ef,2), (0x300c,2), (0x3180c6,3), (0xff76,2), (0x18186,3), (0x318060,3), (0x618180,3), (0x31860c,3), (0xc1830c18,4), (0x180c18,3), (0x60c1860,4), (0x555555555555555555555555555555,15), (0xc6030,3), (0xeaaa,2)],
  #[(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab,17), (0x7aaaaaaa,4), (0x18306183,4), (0x5618,2), (0x5860,2), (0x618186,3), (0xc1860,3), (0x78f0,2), (0xd55555,3), (0x618300,3), (0xc00,2), (0x78f1,2), (0x3de0,2), (0x7bcf,2), (0xc18183,3), (0x8f1e,2)],
  #[(0x3de7,2), (0xc1bd,2), (0x6306183,4), (0x6f55,2), (0x3060c306,4), (0xc060c18c,4), (0x18630,3), (0xf3de,2), (0xc6031830,4), (0x18c306060c1860,7), (0xc1860c0c3186,6), (0x555555555555555555555555555555555555555555555555,24), (0x186060,3), (0x7f76,2), (0x618c300,4), (0x18c3060,4)],
  #[(0xc6180,3), (0x31860c0,4), (0x7fbb,2), (0xc0c303018c,5), (0x30c0c063018,6), (0x3030c0,3), (0xaaaaaaaaaaaaaaaaaaaa,10), (0x7aaaaaaaaa,5), (0x18630c0,4), (0xc18c06,3), (0xeaaaaaaa,4), (0xdeaaaaaa,4), (0xf783,2), (0x1e3c,2), (0xf79e,2), (0x79e3,2)],
  #[(0xfbb3,2), (0x61bd,2), (0xc180,3), (0xc600,2), (0xc306018c,4), (0x3030c180,4), (0xf55555555555,6), (0x3060c18,4), (0xc60180,3), (0x31830c18,4), (0xf1e3,2), (0xde3c,2), (0x33d5,2), (0x30603060,4), (0x600c31860,5), (0x31bd,2)],
  #[(0xc0630c1818306183,8), (0xc180c1831830,6), (0xc0,2), (0x630c,2), (0xc0600c3186,5), (0x303018c063,5), (0x306018,3), (0xc61830306,5), (0x7bc7,2), (0xc618303060c306,7), (0x6181860c03,5), (0xc60300,3), (0xf1e0,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac,17), (0x183018c306060c1860,9), (0x8dea,2)],
  #[(0x3d55,2), (0xc063018c,4), (0xf760,2), (0x6306183030c6180,8), (0x55555555555555555555555555555555555555555555555555555555,28), (0x60618,3), (0x7bc,2), (0xd5555555,4), (0x18030c618,5), (0xc06f,2), (0xfdd860,3), (0x618c300c0c,5), (0x30c0c063018c1860c0c3186,12), (0x3180c60c3060,6), (0xc06060,3), (0xf3c7,2)],
  #[(0xf766,2), (0x1bd,2), (0x31860c0c1830,6), (0x37aa,2), (0x618c30060,5), (0xc3060618180,6), (0x618180c60,5), (0xc3,2), (0x79e,2), (0xfdd9,2), (0x6183030c0,5), (0x19ea,2), (0x630c18183,5), (0x3030c1806300,6), (0x618300c60,5), (0x1ef0,2)],
  #[(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,64), (0xdd80,2), (0x18306306,4), (0x6306183030c618060,9), (0x180c018630c0,6), (0xf555555555555555,8), (0x306031860c0,6), (0xaaaaaaaaaaaaaaaaab,9), (0x600c318600c18,7), (0xc6031830c18186,7), (0x6181860c031800,7), (0x303018c063061830,8), (0xc18060,3), (0xc18c0630,4), (0xc0c06,3), (0x6f5555,3)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .scan 10451025 20900572 26765 1
private def z0 : Certificate := (decode 4096 (inflate 100 0x8f80030060347e49658a72e11e7844aa3b07a8b02171a004f76630a88001919e1002ef3d8df080018aa4200136aa444034201c225403a30c0010d0041ea30a9206234000046e740088d02118ec54bc000c034fecbec000c22400a40020e068fc4e1b8aa8b021b2460478076dcdc3e7d3e)).1
private def s1 : State := .scan 10451025 20900572 25263 1
private def z1 : Certificate := (decode 4096 (inflate 104 0x89ddea57be143714c08d41d8000005465d3f31c1c0dc6940c00d1906491801800d5fcf510342ea20685c66540c9400e10c06001a4818b65e0c154a8c86c8000c0180db78c802b338b64b2ec00b5d4614c08f303f8300047a5c60000c25924838023328000621b1594c380d0a0031dab6f8343e7d3e)).1
private def s2 : State := .scan 10451025 20900572 23755 1
private def z2 : Certificate := (decode 4096 (inflate 104 0x853028000aa8c000309e1823ac6a000385089ec2a6508064c2111b90830613facb020f2a8f4b800300070a432a0c7f260c0890001921923023cc086492a218034fe4860c770b840c9670a1573000c2f140004a65d360043a5200c518f143001ca861288547e3e189400248c08d0301af5ea43e7d3e)).1
private def s3 : State := .scan 10451025 20900572 22257 1
private def z3 : Certificate := (decode 4096 (inflate 101 0x1886c883112004a9810d064a2a2038ce298114064fe8cc08930000009000245548f062e3b49fc865d260000241280041ea30a01ca40159847f6a6068cc9019243001a5000a442249240601a2630036df85149500e5406920c0017300062e33906466119e955921a009fd6cfb6f8343e7d3e)).1
private def s4 : State := .scan 10451025 20900572 20761 1
private def z4 : Certificate := (decode 4096 (inflate 106 0x6189242c012a3001a2f0d6001a6d51b6061813691c5c0003844aa113f1863a6c038580e3e00c50621000cf420010d6046a812a0000e54c384302473fcf982292b8600216189b000313f8e6ca3b7318448012baf01a480c9518180069541eb3529ecf181140c4f65c308dd461800920303f6f8343e7d3e)).1
private def s5 : State := .scan 10451025 20900572 19269 1
private def z5 : Certificate := (decode 4096 (inflate 103 0x1800c01a1302a8000c4b680008dc5a51308a81a3e00aeca2320c8fcfc00000c4aa3801a14f616c3950180d1f004e21000b281bfd2431c7c0122aed52d8c06001a3f2630032ef329f8c2160600d08193fa9422373f995b0190d0044c6000bbdee7a0094544610be101a49599ed4c1b66cdc3e7d3e)).1
private def s6 : State := .scan 10451025 20900572 17761 1
private def z6 : Certificate := (decode 4096 (inflate 106 0x2a93a000c0011c004f648c09d44e5200b2c6a172a0006187460300684038431a32000c4daa31589002453fbbd7e48600c578012e3041e5f1a000626c008d803700018476493f9b5463d08064640d2ac33000151064ff851618002812a605d8010ac543a10009242e5000b280e16c0854a41af5ea43e7d3e)).1
private def s7 : State := .scan 10451025 20900572 16259 1
private def z7 : Certificate := (decode 4096 (inflate 100 0x8eca8072a8f063f800c347461b3931800030aa63a7e00b630228188d492176c92181812fe170a75c2007b61115006298d070047a455a9501a2f289200ea33af3d5243240042d812630182431f065e0313d838022307fe0c0013d9642e71350044c0d130041c03426301dab6f8343e7d3e)).1
private def s8 : State := .scan 10451025 20900572 14775 1
private def z8 : Certificate := (decode 4096 (inflate 98 0x2255190cb8c0609c4ca551ec4b02a9359200ea31103464011ee5cf660008f301811296c4c0d3085d76a52901cab390a604d648180180684c08a41e6c00914f70a000065b97150043a5107004aaa4c08546b8524b2dec018aa9cbe18c1a10621a00005c001078a030634fcdc3e7d3e)).1
private def s9 : State := .scan 11082825 22160908 7873 1
private def z9 : Certificate := (decode 4096 (inflate 107 0x6a2500301c4a1b8a920623a0395478311603467140c8fc5ea346bc800612eae466492460d0b67e7868306128004a831080c5b018069f98e48306347c010ac2832d18660d081830005b2573886b0232000046a6c00900000708634a8311d60303850a01c480712034a2a5280186249128f00c7b028343e7d3e)).1
private def s10 : State := .scan 11082825 22160908 6393 1
private def z10 : Certificate := (decode 4096 (inflate 99 0x5521000b2e706000034fc612b86cba2f510c47c31289c475810c0059629cba981a5520a8ed401dd6046a3f5161caa52008381a17c26001a33e784062111d000c26c189b062272a95466540386cb21721ad43a8d0c904d6493c964a34b086006224c00043255fc0c00c3e55cdc3e7d3e)).1
private def s11 : State := .scan 11082825 22160908 4939 1
private def z11 : Certificate := (decode 4096 (inflate 103 0xe3203865a3fb5160303dd15006ca5fdeaa4e654188a568193fb64aa2a03894f637549d628c74084302551a9b000003001c22451ec3182152c850001921ad1827b20864ac311f00032e724953026b2a30444011589818034295d463c00e1e18c003ac428610b8563a3f5a6019dab378343e7d3e)).1
private def s12 : State := .scan 4890158325 9777739202 4425 1
private def z12 : Certificate := (decode 4096 (inflate 98 0x21115000623d0731e2a170801c64192a86c821108a0000311a00484015c8a4b8600003466490a1871c070cb47f6a2c0607ba2a00d94bfbd549cca83114ad0327f6c9545407129ec6ea93ac518e8108604aa35360000060038448a3d863042a590a00032435a304f723008343e7d3e)).1
private def s13 : State := .scan 11398725 22791076 5667 1
private def z13 : Certificate := (decode 4096 (inflate 102 0x191f8bca00030b200258068c8320f12dcc70010a964906000838025c0cc3302b571b5f7a520006186af179542ac80689cc0610a9d4c22e0083802280c90d50075191c7e10c00301a498a9046407468f03060008a0623924a0d4615b80c4c800188e498c060b6306852eb9cfc7b108343e7d3e)).1
private def s14 : State := .scan 11398725 22791076 4209 1
private def z14 : Certificate := (decode 4096 (inflate 102 0x23f468a7f61030004da5307064aa7b0b8cd6807298fe822719951823b8a914b40d199218007086001a7f4186830613f0047a7b280367cc11c0647e257495062a9b4ad00211120c45ea370005021b1906491810c0041e1460afca25a00944bb4063890020f2f8f0027e63a0860fb448343e7d3e)).1
private def s15 : State := .scan 5166254925 10329136202 4317 1
private def z15 : Certificate := (decode 4096 (inflate 99 0x47003579241c0d13954471463920c29600bbb00196892516151e9ee28c712e13000139634b38400bdcfe3ac0bcc1f410a61ce18140a8cca5b2800467ce0300d08c160921818d2a8ed666a008fca20f658d42801201844c610bb647e25290070a16c391c9061788ec4b23108343e7d3e)).1
private def s16 : State := .scan 5307146325 10610506214 4125 1
private def z16 : Certificate := (decode 4096 (inflate 99 0x18e0e0385d44071fa3453fb08180026d2983832553d85c66b40394c7f41138cca8c11dc548a5a068cc90c003843000d3fa0c3418309f8023d3d9401b3e608e0323f12ba4a83154da5680108890622f51b8002810d8c83248c0860020f0a3057e512d004a25da031c4801668343e7d3e)).1
private def s17 : State := .scan 12030525 24051412 3535 1
private def z17 : Certificate := (decode 4096 (inflate 97 0x10b8e00239241843a338a60458011a9b4671418b8cca7003bf44aa8c386c826a00184aa8b0b6044c311f0031a8000bce5a4924904e23d2bbdd52ba06944ff8d0d8fda2273f8d4bc00c68f800610a604fcc7078ac7c013d89c3007519ac383112a8cab8d19a8da861ff8343e7d3e)).1
private def s18 : State := .scan 5594615325 11184589262 3363 1
private def z18 : Certificate := (decode 4096 (inflate 101 0x10d018623e00c552246000301a3f139d4d8313694c7e0f5a0344c6128b5d6801209fc44017191c925ec08945a170c925458d509fc2d81070371b3e0c8a628180685c5257388f3018000a30c214308ff0a29868edfa5116004360e01abcfc60038631a0f0703492176c0c55266558343e7d3e)).1
private def s19 : State := .scan 12188475 24366496 3211 1
private def z19 : Certificate := (decode 4096 (inflate 97 0x12f6044eee000c45625149718e2600634a9815190c898001a1182d31ddc4ae551198493871fff4c0013a920c23b7e8947819219656c31129570a2d078e80e1119898627e638380e175101c7e8d14fec2060009b4a60e0c954f61719ad00e531fd044e332a3047419d08343e7d3e)).1
private def s20 : State := .scan 5741192925 11477302298 3063 1
private def z20 : Certificate := (decode 4096 (inflate 97 0x124c48321b51cb61a112f6044eee000c45625149718e2600634a9815190c898001a1182d31ddc4ae551198493871fff4c0013a920c23b7e8947819219656c31129570a2d078e80e1119898627e638380e175101c7e8d14fec2060009b4a60e0c954f61719ad00e66558343e7d3e)).1
private def s21 : State := .scan 6040034325 12074071394 2583 1
private def z21 : Certificate := (decode 4096 (inflate 100 0x8980291c294986af1288c4a3b2b9ac91812d85cfe232818006851501c90c13cd9c4fab5e8ccb315596062a253d97182915186ee00063be31a59138680c311f0062a9123000180d1f89cea6c189b4a63f07ad01a2630945aeb400904fe2200b8c8e492f6044a2d0b86490063d8343e7d3e)).1
private def s22 : State := .scan 12820275 25626832 2405 1
private def z22 : Certificate := (decode 4096 (inflate 115 0x62dc03ce61e0f0f360005c00f03a1d3c3d71b000e8177801e0f3603c03c0f3cb85c6c74f77d0e9ee66b186cf00b81e03d71b3cf0074077d0e8f1e005c2e0dd30d82e03c03ec2f140000c776f3d463b8906436a396c34225ec089ddc00188ac4a292e31c4c00c695302a321913000342305a63bb895caa23309270e3e0cb343e7d3e)).1
private def s23 : State := .scan 6346457325 12685964522 2207 1
private def z23 : Certificate := (decode 4096 (inflate 103 0x428c10d603001861abc4a1b2a634f20e63935a24c0cc300061246044615c28a0621818ae8c214c39930e10188f4bab30d8df0a651a00486b460b9cb20ec0004529000bc1827b1d9b0624800afca06107ce002453d0042ef4c097dd0016585490312385f09810a8b42e38008e490606f8343e7d3e)).1
private def s24 : State := .scan 6820307325 13632161774 1783 1
private def z24 : Certificate := (decode 4096 (inflate 100 0x965cc0c01a1060074194c6715658a4665116944e0071f0048a3c186042ebf17950021d518b4ff870797c5007929530e11fc8e8c3f860b649019d5968000d1300523852930d5e2511894765735923025b0b9fc46503000d0a2a039218279b389f56bd199662ab2c0c544a7bb18343e7d3e)).1
private def s25 : State := .scan 7145684325 14281864982 1571 1
private def z25 : Certificate := (decode 4096 (inflate 104 0xbb79e1b2094800611b00032e3718acfc611b01c90c0609fc6861cb8a80030c0858031c0c30d5e273f8f3022d598680e112ba8d5264c0065e030c38c830610b004826508634f2b53c0c421812a01dda16c092596433d9b6723430aac2a2948950c2175f920c31c0c9518214c08f062a5bfbec3e7d3e)).1
private def s26 : State := .scan 13767975 27517336 1755 1
private def z26 : Certificate := (decode 4096 (inflate 127 0x5c00f0f1ed80f03c0783c01700f2e58c78585e1d601b7801613c65cf1873db05c03cd683ee40740bbc00f747e31e0f003a03d03c1e00dbc783c759e1ba6780dbc001e7213c3c03a3c7ae3678780f8f01b3c3c0743a3c78000f001e078d7eec0078f783c1e3c07805c1aed6dcac3720f03cf03c1e3c03c0f01eedee803c03ec27879b003c1e07eb4183d8041a7d3e)).1
private def s27 : State := .scan 14241825 28462588 1513 1
private def z27 : Certificate := (decode 4096 (inflate 128 0x3c1e35af170b9d0e9e01b3c3ddf5e1e0780078b9d78001e6b181ac61b1f1e0078b9d780f03a05c2e00f00d8e9ecb83c06c747800f6c0c600d8e8747e410e8feb07806c171b035cf03c7bc1e78cb83c1e003c0035ec3606410e80c683f5af0c600d8ebcd7b00f1971e73316e01e730f07879b0002e00781d0e9e1eb8d800740bbc00f079b01e01e079e5c2ef2ac1a7d3e)).1
private def s28 : State := .scan 14399775 28777672 1439 1
private def z28 : Certificate := (decode 4096 (inflate 131 0xf078f74780d82efc823c06c0783c079af61b3c1e3cf46411f873c005c6cf3c002e40740bbc0e87c78f002e3679e03c0f01b0d803c03a3f20bc0f01f1e007ba00f6c003a3c1e1ec683c3c0f3c0f00e8363a05df8c786303cf173af03c1e003c001df43a031a0f006bb5a79701ed8007479e3be8078b9d79af606e981af603c1e2e74000d801e0783c79c84003c06de7ac1a7d3e)).1
private def s29 : State := .scan 26325 52514 1033 2
private def z29 : Certificate := (decode 4096 (inflate 129 0x30f03cf03d71b003d8dd6d85e0017781d0e8363a3c1e3d9bc18c6c171f58f00367ebd8e87c780318f0781e1e6d58315a3e0091da214c08981a6c3dbe99862e007e431e1eb080358c360b8f11252b0f000675e6e986c747803de79bfc15610e034c001146f2aa0acc33e3c3d61003dd0f05564a2d0003187a9cac9ec298113a4c0d58c0ad001bd475983c0c3c01e211f25)).1
private def s30 : State := .scan 26325 52514 991 2
private def z30 : Certificate := (decode 4096 (inflate 127 0x30f01e3c6b377efe420079aeb0e2dc0036f03c1e07c787bd03c3db7a033184b0502e7479e07ae360bbfac7801b3f5ec743e3c018c783c316e1706bdab6f831603c03a3746a939c74fe1721ad185d54ec05ae3b98cb456338a0c77a15486acee0c9860bbc3c0f3c0f5c6c00f6375b6178005de0743a0d8e8f0781e9d80d96632d158ce2831de85301bd4784accfb37)).1
private def s31 : State := .scan 26325 52514 947 2
private def z31 : Certificate := (decode 4096 (inflate 131 0x5461c069454a3936a33022511065a0006300d0a2b5188c2e7a1803aaa0b346600061158ccb2172d8981a15358701a6000b8c7983428701a152903c1668cc00a7ac3871e3c5dfd63c631ee8f005cac2f0dd303ac1e0f03f5a3c07d85ee8f01b0faf0f2cb803108064ea2746968024768853022606034662f529680edb0f336ca1d46e8d52738e9fc2e435a304332300ea158c3b6)).1
private def s32 : State := .scan 26325 52514 911 2
private def z32 : Certificate := (decode 4096 (inflate 133 0x11e874fe220c83c4a29649c476a707ad0025603ac01a5907fe0c2273a033d60d0f4c1e00111064b20f08064ea2746968024768853022606034662f52968023c038631a9f2587a6032e363a03be8f0787bd18c7ba3fac1ee603f218f0f58401ac61b05c6c743a05cf8fe61e0780177d260b34564a25907840327513a34b40123b442981130301a3317a94b4011e01d8e0b34558c5eb02)).1
private def s33 : State := .scan 26325 52514 877 2
private def z33 : Certificate := (decode 4096 (inflate 138 0x32ef1e001e6c360b85cf8f01b3f5b610f1e359bbf7f21003cd758716e001b781e0f03e3c3de81e72102e078759e2ef0f63407bb0059b370f305b0196b8647461158ccb2172d8981a15358701a6000b8c7983428701a15290018e0f1a97cb4016382c2668ac6f1e0006743a0d86cfd6fa2c3871e3c5dfd63c631ee8f005cac2f0dd303ac1e0f03f5a3c07d85ee8f01b05c00fd7eedeb0687958fb02)).1
private def s34 : State := .scan 26325 52514 853 2
private def z34 : Certificate := (decode 4096 (inflate 143 0x335c03679e5c1e80f03c1f617807b16e171b03bebc0f73359bb00b9d79ba61b1d1e00f79e0f161783c079badd83c0e80c823cf1973c07b9800078787b3e2b030619e065ae191d18456332c85cb62606854d61c0698002e31e60d0a1c06854a4006383c6a5f2d0000031bcbec1a1e595e00297e701dda0f521842a19980c4727e3063568c11d018622f300c498c606923021b2091d0210003d4c61334558c03f10)).1
private def s35 : State := .scan 26325 52514 823 2
private def z35 : Certificate := (decode 4096 (inflate 152 0x1e31e01ec6805cebc7800d9e0f03a1d3d6107d85e1ccd7b781f873db05de1e0065f16e171b1d000f3c0f0781eb09e03d8b778780e836007bbebcb90f01f870001f1e1e003c0f00f1edbe7c60e2002732c9b5486126301827ba985452c8008dc298115004e2f7219e31a8124adc224406850023317950c03da6f82ccf000b86a2bc069318278c08ec3a8dd1aa4e71d3f85c86b46086480313600061870da5c2d800098551bd62f83300fd7)).1
private def s36 : State := .scan 26325 52514 811 2
private def z36 : Certificate := (decode 4096 (inflate 117 0xc0f65c1e0173af1e01ec680078f0781e35ec74077d1e0f0f7a318f747f583dcc07e431e1eb080358c360b8d8e8740b9f1fcc3c0f002ef1e7213cf3603dd1e000062dc2e00781d0197c5baa0331f82b0077ecf52fce03bb41ea4308543330188e4fc60c6ad1823a030c45e60189318c0d24604364123a042001589fd64078182fc19b4f)).1
private def s37 : State := .scan 26325 52514 787 2
private def z37 : Certificate := (decode 4096 (inflate 124 0x181e3df8d3c0f3d0f3605c8780079b0d82e173e3c06cfd6d843c78d66efdfc8400f35d61c5b8006de0783c0f8f0f7a079c840b81e1d678bbc3d8d01eec000171b1d0e801e07806cfd7b0d9f871e079ef4e84fc1600031c4ee370d45780d26304f1811d8751ba3549ce3a7f0b90d68c10c900626c000c30e1b4b85b000130aa7122f2d0f46213f05980dbf10)).1
private def s38 : State := .scan 26325 52514 761 2
private def z38 : Certificate := (decode 4096 (inflate 110 0x72431c4ee370d45780d26304f1811d8751ba3549ce3a7f0b90d68c10c900626c000c30e1b4b85b000130aa7122f2d00472b7c290d3fa93e2c22e94c3604d8012b91f62c1120c45e14c08663bcf388ee632d158ce2831de853027b67064fe2d0b9c8623a0083c8648c091c1e46069248a22014f4c613f056300fb10)).1
private def s39 : State := .scan 26325 52514 751 2
private def z39 : Certificate := (decode 4096 (inflate 181 0x6f01b781f7203a032e7807e41001e3c1e0783cdd3035ec743a3c06cff7f2106de07e1fd1df4783f5a003db05c2e0dd30d81df47e1c781e006b87ae3679e5c1c840002c2f07801d06c0b9586e41e03a0dbd8d0f01d02e1701e1e6cfbec1a7cd85fbb9828740bbfadac605c879e879b001e3c1e0783d8b700f374c363a05ce8f3c0f5c6c177f58f00367ebd8e87c780318f07862dc2e0d7b1d78780f03c018d0f3c5cebc780f5c6c00007ac27801b05c03cd70f078f74780d82efc823c06c0783c07b7f98c27e0ad22dd4fa55)).1
private def s40 : State := .scan 26325 52514 733 2
private def z40 : Certificate := (decode 4096 (inflate 151 0xcdbc7b60b8079ae01b3cf2e0f40781e0fb0bc03d8b70b8d81df5e07b99acdd805cebcdd30d8e8f007bcf078b0bc1e03cdd6ec1e07406411e78cb9e03dcc0003f5a3c00b81e01ec68783dc840b835ddf40b80f078d6bc5c2e743a7806cf2ac3e7c56193fd761e9c30fe970004be3d0e9fc44190789452c9388ed4e0f5a004ac0758034b20ffc1844e759eb200254c1a10327ec39930e100c86daa8151ab0c06f34f82ac927f6ea60fb00)).1
private def s41 : State := .scan 26325 52514 701 2
private def z41 : Certificate := (decode 4096 (inflate 131 0x302e00097c7a1d3f888320f128a592711da9c1eb4009580eb0069641ff83089ceb3d64004a98342064fd873261c20190db5502a356d2c32452d924a22807a74d3e0ab3a9fdba983c546979e065ae191d18456332c85cb62606854d61c0698002e31e60d0a1c06854a4006383c6a5f2d00002b46001c90616a1831a81138b503853d8757861128b42fb30287cf8e0afd803c3f02)).1
private def s42 : State := .scan 26325 52514 683 2
private def z42 : Certificate := (decode 4096 (inflate 159 0x4be3d0e9fc44190789452c9388ed4e0f5a004ac0758034b20ffc1844e759eb200254c1a10327ec39930e100c86daa8151ab696192296c9251149656670181bc620b34f83bcbfe0030cdbc7800b9d0e8361b3f5be8b0e1c78f177f58f18c7ba3c0172b0bc374c0eb0783c0fd68f01f617ba3c06c17003f5fbbd7758f00001b1d1e0f001e079e8efa1d3dcc3c64179cc3c0783c0747d84f2e173a03bebc78bbc3c0f000f2e40007e31e1d08243e7c7557d34fb00)).1
private def s43 : State := .scan 26325 52514 673 2
private def z43 : Certificate := (decode 4096 (inflate 166 0x66c360b85cf8f01b3f5b610f1e359bbf7f21003cd758716e001b781e0f03e3c3de81e72102e078759e2ef0f63407bb00005c6c743a00781e01b3f5ec367e1c781ecbe1c780f0780d8e9e1e0f1e0f3606bdbc787ba3c0e80d6bdd01e8781e3de78c5b8d803d92c3e7cd15fbb9817860444192c83c20193a89d1a5a0091da214c0898180d198bd4a5a008f00e18c6a9c4ea8008ad465396aac2a531be30180d1f83c325c30904ea6c0083d94077ebf42b236f87cf942bf77330fa55)).1
private def s44 : State := .scan 26325 52514 647 2
private def z44 : Certificate := (decode 4096 (inflate 183 0x4380d28a94726d466044a220cb4000c601a1456a31185cf6a92296e80c73f0042980c09b002370a8d8626d2383818034230446250c064ea0f1d6000e24c0f3ca4072983c2807129e8600c069541f8663c441a1f3e2c0ee94c7478635ec74077d1e0f0f7a318f747f583dcc07e431e1eb080358c360b8d8e8740b9f1fcc3c0f002ef1e7213cf3603dd1e000062dc2e00781d0197c3e5c780feb6b8780f01b0d80f173a3c1e3c1e3c03c78d70f5c6c17001d1f8c00b9d781eeb0783d617801d1f8c3c0f03d1898cd3e0c26ff48fb10)).1
private def s45 : State := .scan 26325 52514 641 2
private def z45 : Certificate := (decode 4096 (inflate 181 0x12883c4a29649c476a707ad0025603ac01a5907fe0c2273acf590012a60d08193f61cc9870806436d540a8d5b4b0c914b649288a4b2b338ad30251771845f85089147a10617551e1334f82b53b7531d85e1ccd7b781f873db05de1e0065f16e171b1d000f3c0f0781eb09e03d8b778780e836007bbebcb90f01f870001f1e1e003c0f00fc823c1e3d71b01e18dd7b01e03c1e03c3d8779b0d9e0173a3f5fbb0f000f19700078f6c1701ed82e171b1d1e003c65c0e83603c1e00f00b8d9f7203a05cf4784cd3e0f16fbdcced5)).1
private def s46 : State := .scan 26325 52514 617 2
private def z46 : Certificate := (decode 4096 (inflate 196 0xe8d52738e9fc2e435a3043240189b00030c386d2e16c0004c2a9c48bcb4011cadf0a4386a44d6595b8406254c3aa48e486300d5e512aafcdb84c00647c191b0347e7f140c3023e03a0c6406187af521f3e3a01e94de8983c787b60bbc3c0f3c0f5c6c00f6375b6178005de0743a0d8e8f0780d9e1e1eb8d80f03c00dbc787ba3f2081778780000dd30d801e07805cebc78b85cebc3c0781f72b08780e8740b8d9e1e0f1e0f2e01e3c5de3ce420d800f0f1ed8003679e0780f3c0f2c3cc07878f6c0781e03c1e00b807972c63c2c2f0eb00dbc0fcdc3e7c5c3dd283f10)).1
private def s47 : State := .scan 26325 52514 607 2
private def z47 : Certificate := (decode 4096 (inflate 239 0x44cf00367ebd8e87c780318f07862dc2e0d7b1d78780f03c018d0f3c5cebc780f5c6c00007ac27801b05c03cd70f078f74780d82efc823c06c0783c079af61b3c1e3cf46411f873c005c6cf3c002e40740bbc0e87c78f002e3679e03c0f01b0d803c03a3f20bc0f01f1e007ba00f6c003a3c1e1ec683c3c0f3c0f00e8363a05de3dbec1a1f3e2b240feee60a79e1c8400f35d61c5b8006de0783c0f8f0f7a079c840b81e1d678bbc3d8d01eec000171b1d0e801e07806cfd7b0d9f871e07b2f871e03c1e0363a78783c783cd81af6f1e1ee8f03a035af7407a1e078f79e316e3606b5ee81703c0783c01b00f1973db05c18b7003cf1d60061de2e75e3c399ac601e2933184cd3e0b501dd4fa55)).1
private def s48 : State := .scan 26325 52514 599 2
private def z48 : Certificate := (decode 4096 (inflate 204 0x18456338a0c77a14c09ed9c193f8b42e72188e8020f219230247079181a492288c90c06084556255288c2860008d0c00030e5caf6e008d5cc0c01a1060074194c6715658a4665116944e0071f0048a3c1860033ff3e9f3083fb00c65f16e171b1d000f3c0f0781eb09e03d8b778780e836007bbebcb90f01f870001f1e1e003c0f00fc823c1e3d71b01e18dd7b01e03c1e03c3d8779b0d9e0173a3f5fbb0f000f19700078f6c1701ed82e171b1d1e003c65c0e83603c1e00f00b8d9f7203a05c6c740633de0171b0d8e9e79b0d8e836f03c02e0e6634f03c079e01f009f4f8b2c17faec3e55)).1
private def s49 : State := .scan 26325 52514 587 2
private def z49 : Certificate := (decode 4096 (inflate 170 0x2e31e60d0a1c06854a4006383c6a5f2d00002b46001c90616a1831a81138b503853d8757861128b42e3d1f8580236068981a60308fc2e5203a88c25116accc001b3b2ca20fc383df80d1989dc628188d566a8c0004467fff824fa7cb60fec00115004e2f7219e31a8124adc224406850023317950c22511897f22c30fe060312885617cf0d904a400308d8001971b8c567e308d80e4860304fe3430e5c5400186042c018e06186af139fc798116acc34070895d4431b69f4f8bca17faec634f)).1
private def s50 : State := .scan 26325 52514 577 2
private def z50 : Certificate := (decode 4096 (inflate 130 0x1bc0fd68f01f617ba3c06c17003f5fbbd7758f00001b1d1e0f001e079e8efa1d3dcc3c64179cc3c0783c0747d84f2e173a03bebc78bbc3c0f000f2e40007e31e18c786e98e801e5c806c1701e0f007403c5cebcd630374c0f783cf00078b85c6cf3cb85c6c17781d00f0c3e41781eeb00f77ac61b003c000f61de00f3cb85c01e79b0d8e8f1e03cf78892cfa7c890fd34fa55)).1
private def s51 : State := .scan 26325 52514 563 2
private def z51 : Certificate := (decode 4096 (inflate 183 0x5dc61139d67ac80095306840c9fb0e64c3840321b6aa0546ada58648a5b249445259599c5698128bb8c22fc28448a3d5a018622600840c2970ab8dee1bcbd998e25dea8d4831139080f391a8980031b901c4a340c8c833c344834fa7ccb0fec2510a63502495b844880d0a004662f2a1844a2312fe45861fc0c062510ac2f9e1b2094800611b00032e3718acfc611b01c90c0609fc6861cb8a80030c0858031c0c30d5e273f8f3022d598680e112ba8d5264c0065e030c38c830610b0048265086f40613f0f82bcd0ff6ea6d8f6d)).1
private def s52 : State := .scan 26325 52514 541 2
private def z52 : Certificate := (decode 4096 (inflate 135 0x781fad1e005c0f00f6343c1ee4205c1aeefa05efaa84af0a7751e3dd1e000062dc2e00781d01973c1fa31317113e99408631aa713aa0022b5194e5aab0a94c6f8c060347e0f0c970c2413a9b0020f6501dfafd0a8ec1ecb1e0c06248308ddc614c08680ea90a304e4c11c920c2100c8d81a2600b25c5813f930c0079c86b022b40aa4ea4d28dccc2a406940c01e55cdcfa7c6363d298f88)).1
private def s53 : State := .scan 26325 52514 487 2
private def z53 : Certificate := (decode 4096 (inflate 178 0x2e75e6b181ba607bc1e78003c5c2e3679e5c2e360bbc0e807861f20bc0f75807bbd630d801e0007b0ef0079e5c2e00f3cd86c7478f01e78003c5de1ec3eb5ee8fb0afe31f0749bfb4c00647c191b0347e7f140c3023e03a0c64072992474c77e85c3636069f8c000347f46263345826eea6173a0c312d924a2292cacce2b4c00303dd50384ab924ff6ea626dc29ec38065f82ab5b8ff6ea6d9f72b08780e8740b8d9e1e0f1e0f2e01e3c5de3ce420d800f0f1ed8003679e0780f3c0f2c2f3b343d469fa681dab44)).1
private def s54 : State := .scan 26325 52514 463 2
private def z54 : Certificate := (decode 4096 (inflate 221 0x173a3cf1df403c5cebcd7b0374c0d7b01e0f173a0006c00f03c1e3ce42001e036f005c2e740b80781e79b0d8e8fc823c1e3d71b05de0743a7806c1707213cf007805ce8f07878f00361b05c6c743a0d80f00f62dde0001b7807359601a3e00888028d3f01c2e10c09d3e955319a7c158c43fbde5d22844baca0685c44011a186262a00c4b023400a88622f3a9fd003176925658719a9c5e5b13ea80e486389300192c066180603ac4db850c9000006188b8c22418039fa0734f82c4c2ff6ea62257e0346627718a0623559aa30001119f98e2e00914225d650342e22008d0c3131500625811a0054431179d4fc187eb17c156775ff803f10)).1
private def s55 : State := .scan 26325 52514 457 2
private def z55 : Certificate := (decode 4096 (inflate 182 0xf07801b05c2e747e1c02e03db00783c780f00e836f1e316e75e3c5c2e75e1e318f079b00f03c079e32e01700f1e2e171b3c00783c585e0f03c07806cf0f630007b60b825d2f6042a655de100236038901a2f210018e17540342a350b8606238008a42385178b0c254608406186bf2acfa7c577b0fe9ac683d480d2818002a91e8742254186045ee72491422370a8dd1b4b2901c218d2a9e182d818bddae7f1185800311e974bd810a9957784008d80e24068bc84006385d500d0a8d42e181867b56890687cf8caa37faec6ed5)).1
private def s56 : State := .scan 26325 52514 443 2
private def z56 : Certificate := (decode 4096 (inflate 192 0x83c98011c000c001230046a3f5e00062bf3f89e0831129c3021728000c007358d8003018944364146a30c2510a30474310d6042181de8e80e71520072e373f61d4619228a4ba7f4086482a92d0071bf90d8e8c3663000566292bbdc723f512fcc613f0f82acbe9ff4a0c312418638192a30429811e0c54a280031ddbcf518ee24190da8e5b0d0897b022777000622b128a4b8c7130031a54c0a8c8644c000d08c1698eee2572a88cc249c38fffa60009d490611dbf44a3c0c90cb2b618894ab851683c7407088cc4c300600bea0734f87c1561e4ffa50f6d)).1
private def s57 : State := .scan 26325 52514 421 2
private def z57 : Certificate := (decode 4096 (inflate 131 0x5c13dc518e25c26000272c696708017b9fc7581161faaa68c111bffe311005c6472497b02251685c324951635427f0b6041c0dc6cf832298a0601a171495ce23cc0600028c30850c23fc218b7e0331f82ac2cdff4af0311ec33022a00b9cb86178604540006bf49a273f61ca6593f184827400b6628310db3800c606953025bc2ad802372a953f601259f15d7cbf7dac5cf88)).1
private def s58 : State := .scan 585225 1151557 109 2
private def z58 : Certificate := (decode 4096 (inflate 101 0xc6c37f5bd6255987d29940a300d0a618f604681faec66de07e2dcf8f78634f01ef477d7aea98aac83e94041fb3104ca7b18f7c7e2ddfd6d65b6085971b781f8b73e3de18d3cbaa0ab3f7f211f61d751d56374c035c6c74f0f6005630181863d8019879af6f40557ad78dfd62e75e965cdf5)).1
private def s59 : State := .scan 585225 1151557 89 2
private def z59 : Certificate := (decode 4096 (inflate 149 0x30a9c2f79447152980f01e6bb19ba63af2e4074065cf00f0f03f5ec367cde0c785faec600685c5ae735d8c11c94a66b8d8ebc0f65c0e8173af1e2ef03e3c7ae3679e07b7d2d13ddccf0f62ddfd67ba05c1721e1ed82e363a3cf197c0cc55ac7f04a2152b9180dab442f23ddccc630f35ec75e07b2e0740b9d78f17781f1e3d80494b48f77472510a95c8e930357a1fc03d71b1d3c3c3db05df8c3c07b1bef3c53e4a5f07bb99b66)).1
private def s60 : State := .scan 585225 1151557 71 2
private def z60 : Certificate := (decode 4096 (inflate 141 0x7b61b3c1f61f781d1e07c7f3375bbb900d82efb0bdd02e74783c0e8741b0d8e8f1e584c12eacce187f4b800060c36ad120d0f3737ddccd71b3c3c1e3c1e318f747d86e43c0783c783ce61ed81add6f2106c747e2dcebc07f5b74def40f0781e0f07b4d34569ce9929cb33e045630d29991d8ac36367aa3abd6fe01862dc7bbd6302e43c03a3facf170b8d8e9e1e0f1e0f03db05de1e7ae6cbe6f77330fb00)).1
private def s61 : State := .scan 169130025 332867491 101 2
private def z61 : Certificate := (decode 4096 (inflate 109 0x10d8aca637519cb1b6f1a18eaa62c2ce9bcf1df479e320bc0780d9faf6f03f5bc84f3de12ecce862f514914f6a70bde494d43f5d8dd0d59bd452453da983327254852981af6f03f16e7c7bc31a780f59a0860ba61bfac6e841131468d41e3943a7335c10830a7a02ac630f35f8841878f14f2c0cd9e5547999eb04)).1
private def s62 : State := .scan 169130025 332867491 71 2
private def z62 : Certificate := (decode 4096 (inflate 131 0x1820f0796d62155f9b43241520c7faf86061cd648c08a48b88009ccb26d5218498c0609ee44abd4879f01fb03cb8359bb78b85cebc780f078f0efa05de00847cadd1ab9c362a1893566530797c6a254998cd16a2f7b98e23078d566c10af15566d4688d041f6f8315cf7b086d4e170a9048fb1f68ae9f0015f4a1d787b60bbf18780f637df8b71eef58c03cbaa12ae53bdccfd7)).1
private def s63 : State := .scan 263900025 515991311 59 2
private def z63 : Certificate := (decode 4096 (inflate 123 0xf0c116b9cd61d7b9d44b881e5560133e94181a1716b983e76711faec628fb0eb1bc7b603c079aec66e98ebcb960662ae63bdcc6cff7f211f61d6378f6c0780f755055fafcec181e3c5dfd6c3c56531ba4c156abf3b1bc79e8c63df1f8b77f4208b57dac5ce8307e4178f00f1e1ee8f9da62e590403cfae5837e4107884db3cf2e0a4ac1bc78b1acee53b)).1
private def s64 : State := .scan 1071225 2074303 43 2
private def z64 : Certificate := (decode 4096 (inflate 130 0x1e008751a35078e58e0aac37b75328d73a03bebc0f6e99e1e7ac112b4d63a7b2e18a976676763f3b18e9ecb9e01e3c3db05de3d9d9753ebb9d33c3c1e3c57cc2eaa3b23d28fb0dcb20817551d588f6ea606e9e78b9d1e03c0ab01edd4db3cf1df43a79eb0240ec0f1971e3cf1059478f5c6cf0f3d62060679e1eeaa558cc7ae3678f600675e1e5d4ab183d4cc636f2ac7b02)).1
private def s65 : State := .power 2025 3751 23 4 2
private def z65 : Certificate := (decode 4096 (inflate 165 0xf141862390b0c5061b5ab25c6e03d80419194a78a306112ba41ccf4e55aadee6743acc3c3173af2e510418f5c6de552b1e2bd5ecdcdaee6618d8cf0c69e03de8efaf03d617ba3f18f00f6340f01e699dee67479e07ae363a7ac31c858600d33b79c07ebb1baf1e01e3c6b377af6acecea7e763c5cebcd700d9fef3db7a9cbb1f9d8c6cfb0dcb20836acdda3b00365c78f170b9e06b01f9d8c0c38437a02bf3eb651e3d71b3c3d1858b9d7972801857879752ac6e8f2b6d96ebb)).1
private def s66 : State := .power 2025 3751 29 2 2
private def z66 : Certificate := (decode 4096 (inflate 138 0x1bc0c8dcc987a7607a5c7ef30a36feab2bb753d0166b8d8dc84f0f078f75ec08b01f5d8f0de1ee427a02ab1bb7536c75e5c83d015595dba863c3dd1e3d8018b60063d331eb104db1d7ae3678783d8dd3ad07e76330cf76f170b9d78f7a3ac07e763c6edee8f1ebaa02ac6f9d8c61e78b9d787bc41697cec667213cf177c40d54d67879e2e780ab0be7633a3cf19780ab0be763033cb28f2b18f56ab)).1
private def s67 : State := .scan 2025 3751 23 3
private def z67 : Certificate := (decode 4096 (inflate 104 0x2be51878064d61d7b9d44b89b2b50c5d503e6a5fc0675e07b2e0740b9d78f17781f1e3d71b3cf03cf43cd876d8315da7b063631ef8fc5bbfacf740b82e47a98b033a67752acde7631b99e0674f37956336f1edaabd2b1981aeb198dd3c7a558cdb29e7a998ce9e558f1bcaa59b78cead758dd2b00)).1
private def s68 : State := .scan 2025 3751 17 3
private def z68 : Certificate := (decode 4096 (inflate 203 0x6b5e28601d1a239ea454a1b1fac6f58d07ffe6cb4977dac5ce8f0186229229ed4e170a9048e49e384bab3a78634f25723004f645148ac37637d2ea3ddccf8600e717a8a48981668221a172130a7a02b0060ceda806f2b5d5316ef80783f55377c0f175bd4ae6f5d8dd3d61634f25723004f645148ac37637d2ea3ddd1a85cb64c6389ddf03055fafcec78b643a8d1a83b7bee6b7b98d9e1e894e687185848061496f539747d6ca7aa97860444192c83c20193a89d1a5a0091da214c089d8e68ab4e9fdba987872e9728f67aba3329c862190e03c0663096a0fdba983f2a95c9f3b198ced5)).1
private def s69 : State := .scan 14630625 29011807 251 2
private def z69 : Certificate := (decode 4096 (inflate 97 0x1508971365c9037ae03cd604ea25c4d9724f5cd604b6fde4e060662ac6046ab360855e60e3780cc59ae0679e079e879b030f8d0f07b03055818061e4b4cce0104330c0f00fc820399ae1e53e0858005c23f131bd3956300f0306006a1c0556314f00d8e9e8c2c23f495980edb04)).1
private def s70 : State := .scan 14630625 29011807 211 2
private def z70 : Certificate := (decode 4096 (inflate 133 0x1971eef58c0b90f00e8feb3c5c2e363a78783c783c0f6c17787b0f973c0783c79754c612ae01d300c1eb0bdd1f8c7807b1a0171b05df61c5b9d1e0f1e0f3dfc84f0f07966cd971deee8ec561b1bfc71fcb2b0c3d7367d5faec6e80636de3559b042bc5559b4a7279b3301b6f1aacd8215e2aacda930384acc316178bbc3c7b60b8079ae01b1d06dec3ee99e1e0f1e0f07aa3f343f37)).1
private def s71 : State := .scan 14630625 29011807 181 2
private def z71 : Certificate := (decode 4096 (inflate 106 0x79ccd70f2c3df43a783c0f3c0f5c6cf0f07b1a0361b3c1f61f781d1e07c7f3375bbb969e68f11ffc6352fe768fe7fa8ec56665587ad344374065cf00f0f03f5ec363a3ec27970b8359bb78b85cebc780f078f0efa05de003c3cdab7d831a43eee888027307e3f97f32fd2ed0006fbec18aee1a53780fd7)).1
private def s72 : State := .scan 14630625 29011807 163 2
private def z72 : Certificate := (decode 4096 (inflate 123 0x1d19efe4278783cd701d0e9e0f61f180f0f03c3c3d71b05c6c75e1e32e0741b7b16ef01b3c3c1e0783c0e87c79e0f0f361b3c0f0198cd156d2ba86339ddedfb611f2b746ae70d8a8624d5994da1bd319a3417edd4c42aadfbae756651483c1e5b588557e6d0c90548f5059a2b167e941e7cc156fdd73ab328a41e0f2dac42abf3699cde1e5853ec0fb00)).1
private def s73 : State := .scan 14630625 29011807 149 2
private def z73 : Certificate := (decode 4096 (inflate 143 0x31add95846e18d50004466c0300d5e2508a44a8610b8b566c15c005e18111064b20f08064ea27461bfc15821ba9bc06de0073375bbd6f211f8c3c6431ef01e3c5c2e0783c0f18b73a1d1e3c1e3c03c0f01b780723ec58224188bc29810c60a1e63099a37d7eddc7e3406c36783ec3ef03a3c0f8fe66eb777201b05df617ba05ce8f0781d0e8361b1d1e3c1e1e5c2e7403c0f01eacb0e532cb341a1e706fbb98f6d)).1
private def s74 : State := .scan 14630625 29011807 127 2
private def z74 : Certificate := (decode 4096 (inflate 194 0xf129cb55615298df180c068fc1e192e1848275360041eca03bf5fa151d83d963c180c490611bb8c29810d01d5214609c982392418420191b0344c0164b8b027f261800f390d6045681549d49a51b9985480d2818002a91e8742254186045ee72491422370a8dd18614f8243e7d3e7b27e9b159fc2e435a3043240189b00030c386d2e16c0004c2a9c48bcb4011cadf0a420c99d120d0f7507f60068a48b88009ccb26d5218498c0609eea61514b2002370a604540138bdc8678c6a0492b7089101a14008cc5e54308944625fc8b0c1bd4784fc15e25ba9bc0f88)).1
private def s75 : State := .scan 4228250625 8386113241 211 2
private def z75 : Certificate := (decode 4096 (inflate 72 0x91f63ed7ace777b72160a795531e690e996e61fd39da3e99bfa8fea55e76f1aacd8215e2aacda52636ae6d01159c71365c9a7c9707f8e3d0e3105564fe2db2634ce6f0e954728703560c000de5583cdf06)).1
private def s76 : State := .scan 4228250625 8386113241 157 2
private def z76 : Certificate := (decode 4096 (inflate 107 0x67c30c0944c3831baec298d2cff4da320c90e14011e0c472fd9ea5f9c077683f43370f2b0f6950cedfb611f2b746ae70d8a8624d5994c1e5f1a8900e486389dc667008343cde5f7733f5b0e8cf97f32fd2ed25595bdcb6253da2830df3b87aeb452c0c7daf59ceef6fdb08a84d87b00879798f4d6301dab44)).1
private def s77 : State := .scan 6597500625 12999652061 73 2
private def z77 : Certificate := (decode 4096 (inflate 146 0x310c0601a270de5d2f3c0cb5c323a308ac66590b96c4c0d0a9ac380d30005c63cc1a14380d66cdc3d3e3f7731d3c3c065061b5ab25c6e11fcf982340cdb418acaba683caa785faef7ee14654672c6dbc6ab360856fe21062b3ce9a608b0de02ae33f81e060d48de30ad13f8000c177eb7752b918027b228a379553155a8699598ad0e30c8ce980c12d034ce206678035d6374187b0e6389efe6e606781a17bf8860deb25)).1
private def s78 : State := .scan 26780625 52259053 53 2
private def z78 : Certificate := (decode 4096 (inflate 123 0x5c678c82f01e0367ebdbc0fd6f213cf03c03f208780c25629f6ea61e2efeb1e3be8f3c641780f01b3cf2e7554c5c19de1cea27088aca63603a4c155cef6ea635ede07e2dcf8f78634f14982af57e76c82f1e01e3c6b377af6ac114bb06f07b1a79700f1e2efeb7d4b29f5d87830f0cbe3402e7b13303172c820fae5943a7b2f63560dd7a6679b59eb44)).1
private def s79 : State := .scan 14166950625 27647307061 43 2
private def z79 : Certificate := (decode 4096 (inflate 125 0x1e83cf583426077a3528d2ca407298defaa600ce4862a008701a51528e4da8cc08944419680f2aa63099a2bc13753c566be06cb6a4f5055699fc00cba61bfbb88d8de62ad03f8061df5e07b74cfd69822c301edbddb4d31e4101df5e07b74cf1ec10d27e763c51f905e3c03c78d637a9ceca63c03170970de8eab185043061d52cc07905edfd8eb30db6dab3b)).1
private def s80 : State := .scan 42575625 82310371 37 2
private def z80 : Certificate := (decode 4096 (inflate 124 0xbd45244dea3aada3e94db05dfaddd3781f7201b032e78d72aa62c8cee3402e7479e07ae363a787b3b2b95ddccce1d2e25747ad10be9f5d8cc1f905e3c03c78d6378f54e5633dbb579ad2c0db62f87d763363a1d3d973c03c7b4478ec0070b8881a67102b01ddccc33af35ec3679edab0240ec00712c8c00b2bcb907a92ac630f1ee8fa4b32e41e3de20c7d7)).1
private def s81 : State := .power 50625 94501 29 2 2
private def z81 : Certificate := (decode 4096 (inflate 172 0x3a3c1ae147c4136c6bb7ba336ecac2370c6a8002233601806af1284522543085c5ab360ae03e890687989beee63af03dba88c2e2d739ac3a6725320fd77a0186a7280cc9c10ea7e766ef5cf3606bdbc0fa4c0d56b37b9850d178b4be67373e1f9d94884555eb0240ec00712c8c00b28cb907a92b033af1ea563db56045637833c6cb2ff831a0361b3c1f61f781d1e07c7f3375bbb900d82efb0bdd02e74783c0e8741b0d8e8f1e0f0f2e173a01e078f7e34f03cf43cd8172d3c2668ab135d47cab)).1
private def s82 : State := .power 50625 94501 31 1 2
private def z82 : Certificate := (decode 4096 (inflate 148 0x3acc62e74f07b1a79700f1e2efa21693ebb1ba7b0f97c681e8eab51bdcc29e78b9d1e0f1eea95c0f6ea606ebcb907a92ac6f9d8c1bbd74059ae3eb958c6dec6805ce83a346bea564bbb998cfc82f1e01e3c6b1bc3d9d96d3ebb1e3c5c2e75e6b806d59bbc7601863a78783cd73de06ab61f80de78efa1d3d973db56045643bb99e3c7ba3c794957b7cec6063af2e41e8c333909e78b9e30ab181bc3cf52b1bc3c7bb6a6f56ab)).1
private def s83 : State := .scan 50625 94501 37 3
private def z83 : Certificate := (decode 4096 (inflate 94 0x6cf3c3dd1e3d71eadaaf733a1d6763558cc78f7478f5c6cfc0bd7c031479e32f495717cec6678bbc3dc88c2e4fad831b1d7b7f598cc0c7a661e96763558f019332bb3d76330c3c5de3d802cddcc0c9a61e2ea558c5d4ab18a1d58de5633062ea661edaa66e8278ca55)).1
private def s84 : State := .scan 50625 94501 17 3
private def z84 : Certificate := (decode 4096 (inflate 195 0x783c18a7979bebb1877d781e18a32f72d894f68b0b99778610a6180e250c0601a270de5d2f3c0cb5c323a308ac66590b96c4c0d0a9ae4e7c57583fd76037ec08f67e763057eaa5cafcec6f3c1be4cf06f40d603f3b1bc7a7f2b01ddccc660c5790add8dd07a75787cec634fb787cec633dd780feb6e9bde81e0f03c1e0783f5af078b9d0e9e01b05c07b60bbf18f00f63402e75e3c006cf0781d0e9eb0d48610a86660311c9f8c18d5a3047406188bcc0f505f82bc63753c6b43cf3c77aba3329c8621989d9ef6c93060a3e050f2fb1f6007a7b8ddccc5f8cde366)).1
private def s85 : State := .scan 365765625 725518057 233 2
private def z85 : Certificate := (decode 4096 (inflate 110 0x2611aacd829f043bafd763083cea25c40f2aa0aad3bf80618b71eef58c0b90f23f9f3055b8b121be9a12b0b730e53966f41566009048e4837b12b1812dbf69d58c08d5647b024db053cf03c03c7ae14042bc4c14f40662b037965181e01b3e1907e3830619392960792c0647e263037d110c0094ffcb00f2aaf4ab25)).1
private def s86 : State := .scan 365765625 725518057 181 2
private def z86 : Certificate := (decode 4096 (inflate 107 0x432adfbae756651483c1e5b588557e6d0c90548f5059a2e99fd29b4ca2a0c99d10ba27d80630f99d1fcff5c1f950e31345704e983094435828147cedb9a21ba00c0f00f63402e0e0772edeea4cc700b0ba8051e78cb83c02e75e3c251ecf574665390c060dfd42f01e9b3a8971001912ac10b807d81e5eb44)).1
private def s87 : State := .scan 365765625 725518057 151 2
private def z87 : Certificate := (decode 4096 (inflate 129 0x10e85ca61d0d9e182d70830d5e2e309b0025723ec58224188bc29810cc779e711dcc65a2b19c50623c6f9dcf9b43f774760f0796d62155f9b43241520c7faf86061cd648c08a48b88009ccb26d5218498c0609ee44abd48795c80ff5d81aedee8cdbb2b08dc31aa00088cd80601abc4a1148950c21716acd82b80fa241a1ecbd10f00c3d2b29694c0874d5eb10776886fd7)).1
private def s88 : State := .scan 669515625 1306877803 53 2
private def z88 : Certificate := (decode 4096 (inflate 114 0x628cbbc8e0f1eb3f2e97281ec420cbca56a7290b8b5ce6b0e99c94c83f5dc2a57495fafcec674f631ef8fc5bbfacf740b9e31055dafcec3cd700d9fefe423c787a82bca98675e6b806c39c4568705617a57972c8203bebc0f3cdab3b6cbed62e14783f20bc7801b6c66060f35cf060ea958c367dcac6b06f1edaa667bacdab44)).1
private def s89 : State := .power 1265625 2363251 23 2 2
private def z89 : Certificate := (decode 4096 (inflate 128 0x78af374c6186a7290b8b0c287a66f530628c1844ae90733c1595e97030ee12c85efe76b9a6e258d332b06dbd4e55b1dba986f696520394c6f7d53006724315004380d28a94726d466044a220cb4000c601a1456a31185cf6a92296e80c73f0042980c09b002370a8d8626d6382c27e0ab6f1fdba9e0c60bb976f7466dd95846e18d5001b56890f2b86694c76a95d1ebb)).1
private def s90 : State := .scan 1064390625 2058391621 31 2
private def z90 : Certificate := (decode 4096 (inflate 125 0x740706a128bbc5a0f3d60d0981de8d4a34b2901ca637bea980339218a8021c069454a394998c2668b903d31e2efd6ee9bc0fb900d81973c6b18f0198be33a7b606bdbc0fc10186ff775f81e6cfb90f3d18cd75396e3f3b7210e9ecb9e01e3c7ad1113b0037213c3c1e3dd7b02381f9d8c15e5c83c797540557216350d54ab18b9d7879754058e867bab1bdb6)).1
private def s91 : State := .power 1265625 2363251 31 1 2
private def z91 : Certificate := (decode 4096 (inflate 138 0x1e1e0c522e12c0618dab443d1f9d8deefa1d3d973c07a8ead47b750c18cd3d6045c0faec612d85b7a02ac6f9d8c06061cccaa6679f5cb283d00c3530a618f608e5d80c53d973c03c787b60bbf5af755415f9e9778783d8d3cb8079b62c27d77b9b81be04590faec6678efa1d3d973db56045e0faec79971e3c5c2e781abdbe76304b616de80aadaedd4cbbc3dc84f461ebe00350d59bba7a6f56ab)).1
private def s92 : State := .scan 1265625 2363251 29 3
private def z92 : Certificate := (decode 4096 (inflate 112 0x33c0c0c6c37f7711b9d0053caa98abd0ef733a32b96c874a4df3b371f9d9baa40606f015601bc6cf9b998fccd7819d18188d0c5d5015a9f5b2ea56331eebcb907a92ac6f9d8c70d8dd255a5f3b19862ef0f72230b93eb6019332aa65307b18ba99b7f563df1ef3b69f29ac74f2a998f52b1bc60f54c3dd54cc7a965cb00)).1
private def s93 : State := .scan 1265625 2363251 17 3
private def z93 : Certificate := (decode 4096 (inflate 154 0x6cf83f675b0a6f00cf165a9d25d43ff8dc6474381bd07edd430c235078d5647b372fbbddd1e8aca726863de0612ae77b753018c4b023400a88622f3a9fd003176925658719a9c5e5b131ecde1e56030ff60c75e07cfd18579bdba9b679e1e7fc636de3559b042a2d438c4c55a377bcb8c12383c7acfcba5ca21ade80e004b4c31e298d86feee2373a00a7955317267431749641e390ba4c0d6150898c51f3787018f76398aad07e0330fc634f)).1
private def s94 : State := .scan 9144140625 18138174307 207 2
private def z94 : Certificate := (decode 4096 (inflate 75 0x7e38fe5fccbf4bb407df60c760fbb9810d8dfe38fe5fccbe42de98c25780f7bc6f7b2091f63ed7ace452c830c9e6cae3ba6d6a57f4e733e0125c2062c10af1644ab25300c24d2886e466f83956fe00601e959eb06)).1
private def s95 : State := .scan 9144140625 18138174307 157 2
private def z95 : Certificate := (decode 4096 (inflate 98 0x25130e0c6ebb0a634b3fd368c832438500478311cbf019eb04879f01f4d01d7b8cc0944c3831baec298d2cff4da320c90e14011e0c47018636ac961e5656d2b29e5fccbf4bb495656f72d894f68b0b9930dab0487959b34a037daf59ceef6fdb08f95ba34f58143ce09f7757cfb44)).1
private def s96 : State := .scan 16737890625 32672346553 43 2
private def z96 : Certificate := (decode 4096 (inflate 129 0x1e860300d1386f2e979e065ae191d18456332c85cb62606855260734559f8fedd4f030c70b0c44a2237b12b5cfe085cb64c6389dde930564674c63c78bbfac78efa0e531b01d260aae77b75078d00b9d1e781eb8d8e9e3d53958af6ea051916f3ce22b4382b0bd28ccbe3402e7479e07aef9d9b8fcec3c45e2d2f99cdd3135a5e05563019b78f6de552b031934c3799f04)).1
private def s97 : State := .scan 31640625 59082001 29 3
private def z97 : Certificate := (decode 4096 (inflate 127 0x18d86783033e20595e1e1ef8fc398e277791c1d8067554c556e1a65961d468d41dbd0557abdba9b67e4178f00f1e358de7ad10ace77730e115cb61853d62588fcec6061c22aaf58815c0eee6641cc60699c00b28cb907a92b171b657b37333c5cc675eb8d9e7879e20cdb03c31d79720f461caf733a0c7a66a795b908f3ddb5e6ee6064d36d5333c18eab1baac7b00)).1
private def s98 : State := .scan 791015625 1477050751 29 3
private def z98 : Certificate := (decode 4096 (inflate 131 0x5781896c98c713bbc8e0ec033aaa62ab70fa5c75397c325733a216d3ebbb0bc51f0b6f4056067a3acc060d70a3e005631b3ee43cf4631ef8ffa9582eee61c22b96c37cdcac2777335de1ec3e5f1b3770d35870b88819eb102bbbd763033a324606b31797cec60644aa9beba3c1aef8964600595f3b1bc317787b1b1065bb99e067b7fe36787baa95e9f3b3d536c31e999ebff)).1
private def s99 : State := .power 81 121 5 10 3
private def z99 : Certificate := (decode 4096 (inflate 155 0x65f168061c34c3cf80b95ee67552de30d73b19d78315e429bd663c6c00cf170af214de7ac40ac63894e4193a898606f05582fcec786f4f237bf811783ebb1e1e5d50156065cc31479e1e6c6b31cb60de552c286f97b9bcb28c7baaf02b56ea65c2e1418601ae363a18181becc2cf01e0c3795531579bdba9b6786d9fad30a1a172d9318e271437dbdbb4d31c30193a89c219f044aec2355ca94729303559cfa5b4f1ab06ebd9d95d1ebb18d3cd6bb)).1
private def s100 : State := .power 81 121 5 2 3
private def z100 : Certificate := (decode 4096 (inflate 128 0x8bf8ce874f631e28385ca61d0d9e182d70830d5e2e309b0025723920de0331c03d0fedd40bfa06bd5f9d8de0c37c1c6e8f06bbe0478d8079fcf1f00befed73b1a5faae7630df65d6ca3c1f088ecbc0724184ab66009ed5245190062acb1a89420313d9230031241859f67130000e1b1d978c00d2a9e18223070c1aecd259f16d9cbfa53c1e0797d4615602ba9f4e6bb)).1
private def s101 : State := .scan 74323575 147399296 313 3
private def z101 : Certificate := (decode 4096 (inflate 102 0x31570b320f4552b83d6205a6bd368ba48d50ec4e85fb7507268bce18f47583023c186f2a958067bc6262b06049330c140af688e9d167e11559b4a4c6d59d958734a847f0c1747ac0af0de7adbd01450055b8a1efbca38d461bc0d59210db7b4cac86c7461896031e02b06033e6e56c333e0104)).1
private def s102 : State := .scan 74323575 147399296 223 3
private def z102 : Certificate := (decode 4096 (inflate 127 0x41c628f06b8060060db0c02e3b49e0610e07ff9e01b8d030794fcd975deee61cca15203c1be48306f0601e1e01c31877a3c180c03740378183030bbedf063042b52f00c00c1ae140732f21f1b5d70d1e8881a67107ae8bfd13866ad58060f2b1eb1083610300306b8501cc8b5003067552b1374c1843a279201e9d582bed182e663b6960183d2cbaa03cd9fb0cfb6f)).1
private def s103 : State := .scan 88368975 175036664 283 3
private def z103 : Certificate := (decode 4096 (inflate 127 0x3021999d1e4a6a614f425624f7bcba6d32bd673ba6f8320333a3c900e933155e7f0da3030c5d505581822201a14af4ec301f85d580920c23b36995eb3974e8494c1ecf5744f531585140156b5b0dab3b41c9a2f63558330305583000199d18186f31585140156180c5d5475818222014f2ac18f582158006383c66112f63d8af4063d2b5d54eb480e2433c416f1104)).1
private def s104 : State := .scan 88368975 175036664 241 3
private def z104 : Certificate := (decode 4096 (inflate 123 0x4540c3170a183033b6a3f452497b1a79db1bc1564af7bcba2f38cd786010458e8807dcf0dbce05f775a6330897f46655f33aaa637a034da8d11037d6f0c018a3e0060183d4cf05e6cc229a3f9ec64a782fbba3c0c18727cdb9b80f6fa5634d286000e0692ac37e680393e6dccce01252c56e5511f30c51e558220e4d179c37a06ac9086dbd0184b0cfb37)).1
private def s105 : State := .scan 88368975 175036664 211 3
private def z105 : Certificate := (decode 4096 (inflate 122 0x1e1221ba022a0618b85793f619e0c161ad802b806034ce04581bd34c1110018e2732af985d54e762fdba869b0622f0ad8c40b03060a7a033184b02b67883ce83c1b8f0306111b1ac5def797680c0614f40d646fe94864406034ce6ebdd167c1938cd784ab043917ddd7a034da8d11a0f4208869b0018d3c37c08ac039acccaa581bc620b09584886fd7)).1
private def s106 : State := .scan 91880325 181946006 277 3
private def z106 : Certificate := (decode 4096 (inflate 129 0x61abfaba3329ccce01252d19e9a18b04da657ace774df06406674792b1cc5579fc368c0c3782ab211fc30451bd0358521ab06c1efa49c9f34b4193380494c1ecf574618de80cc6d319844be3801e7d395728e3062870158521ab0640302e000cf982ad6b61e220856d0c22aa061ecdcad86600dd567a82b02b72a88c4a67022b6198037559ea9cb0a2802340cb3159eb6f)).1
private def s107 : State := .scan 91880325 181946006 223 3
private def z107 : Certificate := (decode 4096 (inflate 133 0x1221ba022a0618b853dc4004e33576a7c10ac65a5493f32f90eae0ac45ffc6d528855e3f23061b564a56c3303f6306f41586039218e24378c2ac0287558f6019b2c18e0f308a48bab0c67d10ac4da50c2ab2f90b3e88596bd3431608cf97f23061db64a5e33d341968aacda8d11a083efa86d167f0da3c900e871882ac0c11100d0b3191a2610c17331db4b00c7b7d60c56dbb1dab44)).1
private def s108 : State := .scan 91880325 181946006 181 3
private def z108 : Certificate := (decode 4096 (inflate 146 0x70c6f6dd8e8678062c1ccbc8f210c143a1a6c0d762ee980ca1b357edd41c1e1ac3b6e119e555e957a85837bb9806740b85183037c7e5063619e019a8c3d14063d32b7ddd7a03679bd036f2fdba869b0018d3ca5bd6886090d5460cf8115a79334f462630962e7430c001ce5bdb763a19e018b0680c0614f40d646fe9183b637a3abdd74cadcabbb4ba1fdd2575c3303f630637ae0aacb5c7a1c03a4aac0cf5ea180fb37)).1
private def s109 : State := .scan 95391675 188855348 283 3
private def z109 : Certificate := (decode 4096 (inflate 109 0x609e41f8fe5cc30502bd804190c0094c3a33e5958629f2540667460618baa63698cc225f1cf0c1107268bd8d57177adf4ad51c4833d9ea8e0079f3158686f59c8a6afef9fc3520061ea3aae510af5adf4cabc567cc15690cccab042b6861155036d9071218baa9cb0d0c22aba758182223d9da02d4067a96f1104)).1
private def s110 : State := .scan 95391675 188855348 241 3
private def z110 : Certificate := (decode 4096 (inflate 128 0xdbb03bbdb19db6086e2fbb98724fccbe42cfb79612f4d0c57ad1559b51a239ed5cc55833ed49393e6dcdc3a1062b000c707c1770f509585140156fd8de310556423f860ba0f66e869b0018d4f300dd7b9b404561b0ce07703caac0092eb51874ab81a48d03286aae68c001c0d246a870198ac3437ace5d07b252c56e5511f36fe08608d50007e18060c316384b0cfb37)).1
private def s111 : State := .scan 95391675 188855348 211 3
private def z111 : Certificate := (decode 4096 (inflate 146 0x1f5b3c41e741e0dc7a79dbde4dcde5f775b217b991d00074355415b8bff8f4665390c063ff042b296950d8e8c21ddc0f2aa62b0304440342fcfd7074690e4600833d4c612b001c31bdb7604321c0781aaded758445e42c14f51d56e6bad44c2869b51a239ea46060af85fb750c009930ebbd3c9c94d69f774f61ddcf09564a576cd2a1b1d1843bb87a98ab211fc30774df3bc1ca40618a7958060f2b5260b09584886fd7)).1
private def s112 : State := .scan 23621436675 46946675776 235 2
private def z112 : Certificate := (decode 4096 (inflate 89 0x12801d7a14f5a21f1beee8f4543108aacda8d11cf5229331571cfb460ab7eeb806034cefa5933d343135fb5eb39dda5d9a0c5813d35815d85182adfb1831bd7800078aab36a34440d33bea02d528855e3319180410c11aa05740c3781aaffde12a981eb9b)).1
private def s113 : State := .scan 105925725 209583374 277 3
private def z113 : Certificate := (decode 4096 (inflate 121 0x6ec7daf59cee9be89064030265ced181863aa98db019ecf547003cf98ac3437ace5d1eb6f2b6861155030f66e56c331e033155d00010e9570349ab98db019ecf5473c3252c67cc156b5f664a80b54a2146140af66e608d0329f25300c24c00e04d5eb042b000c707c100e874e564363af537ced0c00005aa14dea3ac28b81560024433c416dab3b)).1
private def s114 : State := .scan 105925725 209583374 211 3
private def z114 : Certificate := (decode 4096 (inflate 158 0x1f5b0053de03f7747a2a1889fccc29ed32cc5ef787577e6614f463ee62bad461c06be68fe7b12ac18b6a7a6b02bb0a3055bf75cb1f3401c9f36e6e1d083202d528855e330c140af6de608d502ba0618baa06acb5b00ceb798c25800c30a7d54acbcedd811de4f9b7323a052612b227bde5c60e0773c310831604f4d0c54bed7ace77763008361249c9f36e6677d307b3d5d18637a0331b4c66112f8e0079f4e55ca38d2930ea961486acde0c6085480fb04)).1
private def s115 : State := .scan 23832117675 47361236296 237 2
private def z115 : Certificate := (decode 4096 (inflate 82 0x20f23a057a14f58216daf4dad6cef59ceef6c6f09578cfb58ef574665390c06327062b3a6953f88ecb93e6dcdc07b0283218012987467cbf91833cab062c67cc156fd8c35731564363a30876923543557de51c6a36fe0584306fe7706)).1
private def s116 : State := .scan 25187498775 50042060992 241 2
private def z116 : Certificate := (decode 4096 (inflate 93 0x1598e49ab9d58633cab252b096953018d5f3e60ab7eeb806034ce21062c89e9ac08578aab36a34473dabe684e980c960323f9f3055bf630630675509b6033d9eae8ccb573155803c5559b51a2206b3494ada1845566d2931b5608608d502ba067ac090d363db568906)).1
private def s117 : State := .scan 112948425 223402058 277 3
private def z117 : Certificate := (decode 4096 (inflate 98 0x2e7a8e768c0c317540701241847615e2aacd8314380cc560c0aec28c156180c6fff70078aaa067ac10ada10c78d578182db18132e752007e12ac965d36995e830675541561a1bd060df04305e40eaba4c156018a94aa2d17d3aac0179a1c61601867cdd0c000031a66552db54df3b)).1
private def s118 : State := .scan 112948425 223402058 195 3
private def z118 : Certificate := (decode 4096 (inflate 88 0x89800001e552ad407f6ea1860d7754055800910ce9e56a2d6217e4e07703d47c00a2eb08f2703b94981c25843ff8b0265ced1e48f580c50c333a3030c5d53155803c5559b4a4c6d592a02d528855e2567aa72ae51c60c53f06f581418c10a901f60104)).1
private def s119 : State := .scan 27536591925 54685138816 241 2
private def z119 : Certificate := (decode 4096 (inflate 74 0xc707c1772ed66831714f4dad6e2b9f6bd673bb4b7ad120c5770d2ae7a8e768f253530a7a9d0958062a5f6bd67229641864e0d2e9b4caf59cba7424a60f67aba27a98ac28a00ab5ad86d59da0e4c0c7a96faf06)).1
private def s120 : State := .scan 123482475 244130084 241 3
private def z120 : Certificate := (decode 4096 (inflate 110 0x22b38e26cb93e6dccce890643763ed7ace774df44832018132e768c0c31d54c6d80cf67abb36f307b3d4c7557df3f8667c40c0dee6cc2293df2702bc067ac18ad51874ab816382ac1815d8518dab022c67cdf024031ac705b63026508a2ca2673bc1caaf34381b02b7495607a9cab920c23a067a960f749558301f6f)).1
private def s121 : State := .scan 130505175 257948768 241 3
private def z121 : Certificate := (decode 4096 (inflate 95 0x56a57f4e768f247aa3c25613df270348c78c7367f11d972624187ac965d369945419eba73038e0c1819e9d6907959eb7d2c41e75243054f65c9b1cc56018a97d9bd6255e2ab2c3a4ab000c6a79be77839fc4765221bd8ad80c030de02ac03aa9bd6255c906115b6af4ab04)).1
private def s122 : State := .scan 585225 1151557 181 4
private def z122 : Certificate := (decode 4096 (inflate 146 0x70d1e03eb67883cea3313a4aacbd750c4321c0781ab0774c064b217b991d026b4f821f8beeeb6697a3329c860319392b07451fee5da9f252eb9e9b450055bf75cb1cc6f4069b51a220699cef08601842e22f58818060f533c0663cd18a08ff102b00c1eec8a003861d7d2a9575b1fc40ac00e186efeacbcede3c18b042af343d347a780c99c03083d75589613d9307a02c303d1d583da22022b380301e02ab3d2b1eb25)).1
private def s123 : State := .scan 585225 1151557 157 4
private def z123 : Certificate := (decode 4096 (inflate 158 0x303147835c030a0805c7693c0c21c0fff3c0371a060f06e86b1c1612ad01f6982df8c479828170a30606f8fca0c6c33c03258f06061e8a1ec33000603a1c05726f7bde22b3530a1e06bd57f4a43551830dab022c0c23bc3a7ec5d50198c255a57e90c03c07430c182bc980c51e0d700c00c1bb67ad9ebf6ea1db6bff8daa0f23a000e874755b6aeb866051b73701ec10b897a6b023c18cd1ea8eabbb45c6f1855c98f78198e018b4c31805f54756429bf10)).1
private def s124 : State := .scan 585225 1151557 127 4
private def z124 : Certificate := (decode 4096 (inflate 242 0x66c75e019e01e0c53cbeb7a6bc21c0f06b85006170af6767d2fbba23178703e503030b8684de019e060c143a19e0c0f1c256a4fe90c1867830586b60f940c0c2e1a13780678183050e867830dab028318c3eeeaf80c3c1b8f0306e8601b1d016a78182221e0c5186e83839e0df9b586880afa8c41559ba925c00e8f898c0c2e08d03079210df664cf06f060f54784ae91fd237c9060de0c03c3c038630ef478301806e806f030606170af3793b833a3450719c7a2a187837aa2615e0c35b0d60a1d072678303b2015e43186c33c18dabd43eafd76014f515e15a630f06e8060060de0c03a3e263030b82340c1e5ac076372affe31a1830eda5646d2a6516b1ac1829e55d8e63803ad30c6017d5398fd7)).1
private def s125 : State := .scan 585225 1151557 103 4
private def z125 : Certificate := (decode 4096 (inflate 127 0xdf1f0837805783140b8001932e2de9b6a1806fb3267837bd74e5712e99079d00ed278184381ffe7806e340c1e3d6fa5d13d3582e3b49e0610e07ff9e01b8d50e3131708ffe2c09961e8a1ec330d860300af00cf3c44970601705e4790860a1d0d363c035ceaa98ac0070c61de8f060300dd01abfbe7f0cc36180c02bc0f5395728e30629f83f5cd1a99dc68c03f10)).1
private def s126 : State := .scan 9719224425 19349098384 229 2
private def z126 : Certificate := (decode 4096 (inflate 97 0x10e3c5a0de1e0dc78783743002b2de552ad387ff8c6c074957b46eba18e00211f2b7646de56403fd77260c43313b3ded900d6398ab5b7da305c6239ea454a1b1fac4286f18e6cca2d76f7466320cffc9708c0d2ed2551e60a36ff31b6303db0899c139400a1aa956001eaf6770f)).1
private def s127 : State := .scan 10271976525 20444330368 337 2
private def z127 : Certificate := (decode 4096 (inflate 85 0x1c1a84a06281754c56c07a656eba308bfb611f28c833ff0649e8a4df3fd706671083164af4d60478319abb7ba336ed5f340d26ae756651483c1f7e558318368308bfb61018f1cc559c686627670a1bcc6d8c0f68606f4e55c5f8c01bfab07b9b)).1
private def s128 : State := .scan 11101104675 22087178344 337 2
private def z128 : Certificate := (decode 4096 (inflate 88 0xc48e815ee330251308ec543031d5601f575d0e8fe7fae0cce77063a17ddd1aa0577e7fa8ec566737835e181b991d02bdc6604a00d43554256018994e4310cc4ece14378c4c55726d0183f4ded32b38d0cc4ecc6fa6b63036a6301b566f850603e7706)).1
private def s129 : State := .scan 12482984925 24825258304 331 2
private def z129 : Certificate := (decode 4096 (inflate 104 0x88f9b7323a057b8cc0944c23aded34259e3f6ed5e0f9ceef6fdb08a84da930584ab8e74cadd4623e6dcc8e815ee33025006a1d3a12b0c4b03a3329c8621989d98c0df108321a6c00634f3b7ed99c024a588bc2bb7b53180dab2541c1e1ac0d2c441f3b2b4222f218ab56892e3006218cf886c60506)).1
private def s130 : State := .scan 12759360975 25372874296 331 2
private def z130 : Certificate := (decode 4096 (inflate 92 0xab7eeb9d5994520f0796f86df063ea7ddcc0c1772edee8cdbb570584bcc7ff1b50c3cbf997e97692aeccee0c608880685f997e976800ffc1af0c0dcc8e815ee33003d0198aaeed178b5da4c0c31b56de60da0c22f218ab567686a05786067b12c27a0c7a96faf06)).1
private def s131 : State := .scan 13035737025 25920490288 331 2
private def z131 : Certificate := (decode 4096 (inflate 92 0x1c67cbf997e97692acacce019b2b2669528b45566d4688e7a915286c7eb0378c4170074bae867b559b51a239ea454a1b1f3d51f9b32fdd73ab328a50d55cdb5fcf9418a7c9500c088e7a9152030c755055862645d58633e7686a05786067b12c27a0c7a96faf06)).1
private def s132 : State := .scan 14141241225 28110954256 313 2
private def z132 : Certificate := (decode 4096 (inflate 86 0x33e60ab7eeb9d5994520f07dff5135a2c50c333a3f9fea3b912af510199d1fcff51dd5c179b0d60d0a1ddcbb7b81f378320e0e069b51a239ea45480c31d54c557fe89cca72180c19d55055806265390c060df3b2c0c23bc31ec010c0ce81be2106)).1
private def s133 : State := .scan 46062675 91269332 331 3
private def z133 : Certificate := (decode 4096 (inflate 100 0xcce8fe7fa6f2aa0bcd86b06850eee5da25bc8315a7818a36e6474001d0e3105583023c18cd07ac4ac0349861ab564319f7d30435834287772ed4998aae4d179c66bc300825e181b90c1be6e6090b0502bd8820cf531564358342c4b03a30c6f589596b0378d5607a72c31348b6959eb04)).1
private def s134 : State := .scan 46062675 91269332 283 3
private def z134 : Certificate := (decode 4096 (inflate 111 0xc00178fccbf4bb49565652f5cd9682f4d88f9b7323a057b8cc0944c23ade5541612ad79f68bf628f00c7e568400381dcbb7ba32033d4c612c0e3f97f32fd2ed254ded34256145034b22ffbae75665141ec0a0c569e0628db991d02bc3033c0662acb5fcf63042b00ea523a01ea8eac9945ac6b060a795749e68c03f44)).1
private def s135 : State := .scan 46062675 91269332 271 3
private def z135 : Certificate := (decode 4096 (inflate 112 0xc4ca290783cb6b10aaf8795509578efb4188662767bdb24c22b4355600ad75a88623926ae756651483c1e5b581bd3a12bf17bde1d13f9feb83ebb14256a2f7b985027ea72c21122eacca290783cb6b10a61e9e12d15ffc58124fccbf4bb49565653f5832274517fdd73ab328a41e0f2d00a7a0b095782fb41fb12ac1b4f)).1
private def s136 : State := .scan 46062675 91269332 193 3
private def z136 : Certificate := (decode 4096 (inflate 210 0x3d190606d8e86780601e0d70a0399168b9e061fc61d8d7647ed1806167f90f68857283fd7601abd637ac6fa95d40ff5dc980d13956543143557ddbd750c62767bdb201acd042b0f69430a054a1b1f8fc34df6fc262581198cbd60456004dac6ab079be890f2f9bddd5f00b851eea55b569913181beb00d71b0cf18a0643756db0fbdcc2868557e6d339baa87eeeb603261c18d83edeb81fbb9974f9295a8b5806b82b2c3a4b9c3ef730a1a0f658e50e8ebd23d331418604a261c18d83e01252c00e9430da4ab2b7b96c498f1898aac3d75aa48bab328a41e0f2dac42b5709591bdee617d4620aac980dedb04)).1
private def s137 : State := .scan 46062675 91269332 151 3
private def z137 : Certificate := (decode 4096 (inflate 157 0x30c3c21c0fff3c0371a060f06e8600a1d0d2606b801e1e8c835c6cf8066cacd9a5065c1168b9e060c143a1a6c7806b82221e0ddb186c3a9019e00747d61eeaa98e00c975033c18187a2818790c61b0c06015e019e10e07835c28030b864f403c00d8e808a9ea68d61fb750d6837878371e1e0dd0c0363a02d431704443c180c035c03741c1cf06fa0000c736a4ab8c3750c4c861b28a8606f4e600023cc146ea96119a1c0561eb81cd15680ba80cfb37)).1
private def s138 : State := .scan 6338438325 12603465028 337 2
private def z138 : Certificate := (decode 4096 (inflate 88 0x945a2ab36a34473d48a94363f58deb1a0f65b4efe890f2fa9e9b45034b22ffbae756651483c1e5b581bcc701268bce33576f7466320c37d120c869b0018d3cedfb4303784c7a1d603072830036ac94ad3c0c5b291521ecef08c0d2c44f54755833a106)).1
private def s139 : State := .scan 6338438325 12603465028 283 2
private def z139 : Certificate := (decode 4096 (inflate 95 0x43ac060fd706a128bbc5a0f3d60d0981de8d4a34a187adbe1e565ad2a7e0cfdd73ab328a41e0f2dac42abf3686482a418ff4c0df25879a0beee61c1f39ddedfb611f2b746ae70d8a8624d5994d0f4d3456bcfb406be68fe7fae0d4251778b41e7acf8243cd29f7731dab44)).1
private def s140 : State := .scan 6730506675 13375105744 307 2
private def z140 : Certificate := (decode 4096 (inflate 79 0xe55c0ee5dbdd19b7300cf019a2ed1ef7874ab81dcbb7ba336eecc021f8492727cdb991d02bdc6604a00cf5ea20333a3f9feb2300cd9822d17a9673bbdb19e224a58187f0c1dda5d0d55f7ff44e64c3d3aaeed43552b26706)).1
private def s141 : State := .scan 6730506675 13375105744 241 2
private def z141 : Certificate := (decode 4096 (inflate 92 0x8576fdb08f95ba357386c543126acca60f2f8d4480724ffc961e9dd147e5186d1fcff5c1a84a2ef1683cf5834267c02090f7b6880357f574665390c43313b3ded92611585ca61d0d066f2770f2b866943088df347f3fd706a128bbc5a0edea74d1da3ff8b00fb04)).1
private def s142 : State := .scan 8298780075 16461668608 211 2
private def z142 : Certificate := (decode 4096 (inflate 95 0x763ed7ace777b7edc0cc612b707f4a1b1bfc71fcbf997c859fd42c81e9b6aad592e3708fe7cc156fd8df4d804ed320f0a8dfe38f3c30a057a5583182e3708fe7cc1561bc6262aba00029728f6448676d92a01810d604228a06fac3a551c064ce6f2e9b4ccaa5601b54df06)).1
private def s143 : State := .scan 8298780075 16461668608 157 2
private def z143 : Certificate := (decode 4096 (inflate 101 0x1abd637ac683d96d3148700c03426045419869756670c3fa4ce0104879a81f4d8bfb611f2b746ae70d8a8624d5994c1e5f1a8900e486389dc4306f8343d37a283c861ddcbb7ba336ecac2370c6a80022336e84121e576cd2a61c7f2fe65fa5da4ab2b7b9681a6710879784f4d6301dab44)).1
private def s144 : State := .scan 9867053475 19548231472 163 2
private def z144 : Certificate := (decode 4096 (inflate 99 0x573ed7ace777b7ed84063c7345923def0e034c23559b042bc5559b51a234107dbe0c573dd3618c6dbc6ab3608578aab3694e4f36795faee16008dceab10b61fd39cdeb142560038631b6f1aacd821579a1aab9b79dbc6ab36018185d5315856a9129f0c08b17ea4aae800780ab1eb7d)).1
private def s145 : State := .scan 10259121825 20319872188 163 2
private def z145 : Certificate := (decode 4096 (inflate 92 0x9c58215e2aacda8d11cf522a5d0ea159434a8557e0f3a8971365c9f30c51e55cdada95288b42e152091f63ed7a0c19e9d0976e7430c0004e58db78d566c10abcd0e31096056ef73a8971364c67adf4b06383cc25b7ea083e01042c41e151bb1aae2763618f57b7d)).1
private def s146 : State := .scan 65344725 128606786 163 3
private def z146 : Certificate := (decode 4096 (inflate 158 0x22b0d904c25b7ef2702bc7aa74257e5ff8c76373aac42d87f484516513381418aecba6ece830dad592e3708f8079f800045a170a9048fb00f2ac94b06383cc25b7e033d608808af55bcaa5601bc6cf80494ad5a0c5de47078f59f974b0350d55cd8a65a413096df80cf5b7958006383c7acec61ec110c30fe59dbd478e356085601c34015c8a4561b1bb1c1560038631b6f91a215a8a014f2a95aeaa3ab2280031c1d806781ce59e6f8120030c3e816dab3b)).1
private def s147 : State := .scan 65344725 128606786 103 3
private def z147 : Certificate := (decode 4096 (inflate 144 0xddc29bd3586f2e960699c10ca2fa6eccc728bbc5a0f3d60d0981de8d4a34b2901ca6373f6f4d1ca1fe94363f58deb1a0f65b4c521c0300d0981150661a5d599c57feb0f500fddd3973d9a08d8a51e5d651f4af0314355887d28019b1d781e18a32bb0a634b3fd368c832438500478311cbf67a3633b6c3cbc63a507fae836aa61e6781e00215e2aacda8d11cf522a50d8fd637b64d3cd1fc3f6ea5dd4ab00be963f5)).1
private def s148 : State := .scan 65344725 128606786 73 3
private def z148 : Certificate := (decode 4096 (inflate 135 0x4481ae01ba0e0e7837d02bd0a0db035b280db1d0115c5b85180f1ef50d45f7731d3c3c85b78072301b021148950c21716ac80cf53156ae6eb458446ebb0a634b3fd368c832438500478311c061bfa857543fd771f9400ebdc6604a261c18dd7614c6967fa6d19064870bc2c9c121eabd16a34bb495656f72d894f68b0b99778610a6180e250c0601acd04879686f4d67db64ad4a51ec6fd7)).1
private def s149 : State := .scan 5239361475 10437892696 463 2
private def z149 : Certificate := (decode 4096 (inflate 107 0x492cf1baec298d2cff019eb062b9c1febba047eb1bd6341ecb698a438060f88418ae607faee2fc695656f72d894f68b0ba4c256000187cadd1ab9c362a180f425616ecac2370c6a8526631e60d0acf1bae8c3ff042c562155f9b431bcaa82ab26108dc31a67373048c011cd3ac0313d0c6ad570b1eaf66f06)).1
private def s150 : State := .scan 6961891275 13823155192 271 2
private def z150 : Certificate := (decode 4096 (inflate 88 0xe5d2e51ecf574665390c43312c61ec03a85750d2a71608578aab36a34473d489afae6380a00029728f67aba3329c8603067d37367f16d9727cdb90c1be2106c23039da3c900ec780c50c333a30378e62c0e3f965733b7962b7518881833aa584387b7d)).1
private def s151 : State := .scan 6961891275 13823155192 181 2
private def z151 : Certificate := (decode 4096 (inflate 95 0x5ee5b129ed161732ef0c214c301c4a180c0344e1bcba5d047b3b879bc1f4d0c57fb976f7466dd95846e18d50004466c0300d5e2418f1cc668ba17f4a3feae8cca72188662767bdb24c22b0b94c3a1a0cde4ee1e794fbb98732e768fe7fae0fc87b02879fc3eee8f454fb6f)).1
private def s152 : State := .scan 7392523725 14669470816 223 2
private def z152 : Certificate := (decode 4096 (inflate 84 0xae7daf59ceef6fdb0899c3dc9a2adc1cc7d8fb5eb39ddedef2df063607ddd1e8a80efde4e06918f4784c73b1f6bd672e8f58841a5c60a9ecb93e61bc070124d042bc5557adbf08c0e733e010443002530e8cd0e8eac005a863aa55c4f7906)).1
private def s153 : State := .scan 7392523725 14669470816 163 2
private def z153 : Certificate := (decode 4096 (inflate 104 0x89cc22b0b94c3a1b3c305ae1061abc5c6136004ae47d8b001a9f0487bf07eee88c1f3576f7466dd95846e18d50004466c0300d5e2508a44a8610bdf9560d0f3a97ddcc08741f39ddedfb611f2b746ae70d8a8624d5999956090f2e39e9bb3947b3d5d1994e4310cc4ecf7b64986ae68fe1fb7503f5)).1
private def s154 : State := .scan 9115053525 18054733312 163 2
private def z154 : Certificate := (decode 4096 (inflate 97 0x124605c23f9f3055bf75ceacc8628f80750ac61a5429875885b0fe9ced181862ea82c25f79d9ac5a170a9048fb1f6bd430df3b8316d5eee61d5247078f59f974b94435828147c0a0c6086c82612dbf792398198ab2f3b78d5666a6143e99593090cac0f038e07954b061b557b7d)).1
private def s155 : State := .scan 71772075 141052604 157 3
private def z155 : Certificate := (decode 4096 (inflate 140 0x30062830dad592e3708fc4c606f81418d0bf5dda0191ba8ce58db78d5666a614f2aa12b00c5de47078f59e5607554c5570b0046e755885b7a0ab001c32563d8815a8be12affe08568cd0246009ec8a291586c6c0c0fbe98274009ec8a2915869879fa655c2c011b9d561eb44304375381565e5ed4f82613f9b88dce8029ea72b2299660a3754b001863265b6ac08ac038680060de80b01ef03af83cdf3b)).1
private def s156 : State := .scan 71772075 141052604 127 3
private def z156 : Certificate := (decode 4096 (inflate 126 0x66c75e07a15c0ee5dbdd19b765610de81cd1684fe954f65c9f36e64740af7198128944ccab0f6a6881fd72b1e51e780665a413096dfbc9c09abd689062b1ae9a18a0c36b564b8dc23f9f306466f063e2fd7707acd7c0d96904c25b7ef26ae12f6ce80e1a0c9ac3af73a89711eb7d8d802a70b85482461e554155800914522b0d37ced0c308e99d54abc0c158fd7)).1
private def s157 : State := .scan 71772075 141052604 73 3
private def z157 : Certificate := (decode 4096 (inflate 168 0x85b05787837c91e0de0c03c3da163a0e0f5899c00f8cfa6b01810e0c49ab2188bd8e0aae44dd4075d8531a59fe9b00cf53158b1e98308ec298d07b2da6290e0180502bdbe95910ff5d830fe55cd95df6fb58b9d06c33d2bd8fe0033c39083d044b4ead5add610777540d5887e9451bd495c07dba986f1e358c69c30fe970004bd8f1898ac12f4c90b0684c0ef46a51a59480e531bdf54c001830baa0331c00c8fedd43ea9567be90c352f588277607803a181863c415c6eee6601dab44)).1
private def s158 : State := .scan 7585344225 15042845356 211 2
private def z158 : Certificate := (decode 4096 (inflate 74 0x22723ec7daf59ceef6f796f831740f4d984b6fde4e0773030584b3f3b45ac42d87f4e768c0df5831620f0a8dfe38f43554c639d8fb31e636c605c23f9f31e220858c570e3e01e7c0d57078c87a30ab0601d7b7d)).1
private def s159 : State := .scan 7585344225 15042845356 151 2
private def z159 : Certificate := (decode 4096 (inflate 112 0xad42ac9308ac2e530e86cf0c16b84186af17184d8012b91f62c112c0cc668bd03d3061a5da4ab2b7b96c4a7b4585ccbbc308530c0712860300d1386f2e979ea1d1e133455b5aeb13994e4310cc4ecf7b64984561729874367860b5c20c3578b8c26c00d5cc668ab155d6b599d1fcff5c1a84a2efbfa243d15a2898c503f5)).1
private def s160 : State := .scan 8054540775 15963835888 181 2
private def z160 : Certificate := (decode 4096 (inflate 90 0x3e9ced1fcf9418b3750cc1f773021d0d8dfe38fe5fc8c18788cd97ddeeeafc7ef73a8971365c9f378e0b095a37fe21861c36b564b8dc23f9f3055b79448321861fcb3f2e972886b05028f831620f0a8def819339d95807f4a4c0d613da083e6e601803cdf06)).1
private def s161 : State := .scan 9931326975 19647798016 151 2
private def z161 : Certificate := (decode 4096 (inflate 98 0x20f1eb3f2e9728f67aa3801e7c1612b26ffc672c6dbc6ab3608578aaa06fac18ecbf5dd4672c6dbc6ab3608578b2344831897ebbb445ae735875ee7512e2003230083158e74d0c5de47078f59f971b1bc6262ab85802373aac42ebf4f821821b20984b6876255d6c00cf2a959eb6f)).1
private def s162 : State := .scan 78199425 153498422 151 3
private def z162 : Certificate := (decode 4096 (inflate 122 0xc12b918027b228a4561b1b9fb7b00a9a6542277791c1e3d67630f6faa4a54298116b9cd61d7b1be99580685862830df5d398754b84ce208099af4ab0440542277791c1e3d676359a4a56ad062be06cb6a4f5f78f8600d9660f3e8eac8a4b29e56a4c0d575889dde47076064e088090546be6f9bc6c01d033d89590a604e800de80ac18c1e8c471adb6)).1
private def s163 : State := .scan 78199425 153498422 103 3
private def z163 : Certificate := (decode 4096 (inflate 123 0xcd8123ec58224188bc29bd097b17dee67479e0792efccbf4bb495656f72d894f68b0b99778610a6180e241830baa03319a3517edd41ca21578fccbf4bb495656f72d894f68b0b99300cfa69a3ec7ff1f15566d4688e7a915286c7eb1bd6341ecb1ca1d1e68ab4a5d6107775415b54c97c318c3d81165780170a0e92ab18018f1ac67e20ce987ba01bf44)).1
private def s164 : State := .scan 103908825 203281694 103 3
private def z164 : Certificate := (decode 4096 (inflate 143 0x1b1b2a9cb1b6f1aacd8215e2aad2607801afa5c6de07c1e390b0c5061b5ab25c667063a8fd771f9c57c0d96904c25a0c31e224a5709d36a113bbc8e0f1eb3b1acd252b568315f0365b527afbc4e292ca795ac73156430193ac0aac6e801e0c5d50159800ce8f3c0330dfddc6c4ab042c498c713bb9ea9cab8fce2be06db15ab41861d8d574981ab375241845667002c031ea5833c055800679553caa61b6dab3b)).1
private def s165 : State := .scan 1071225 2074303 89 4
private def z165 : Certificate := (decode 4096 (inflate 119 0x19e12207c1fb344c1c58071118baa06ac8b00275e175405583037d10cc061e45806c386ed8ccfa58061860170a0c307aa3ce4061e556ad6708604318cf588158de003c18f10660033fde1884456531b07cecb12631c4c628fa22022b29d8c08c28f9b95b168060060ceaa55f84b76d403d9ea5b6ad10c0de599e01e55330019e0619db4df37)).1
private def s166 : State := .scan 1071225 2074303 59 4
private def z166 : Certificate := (decode 4096 (inflate 154 0xdf8c88878306f1e9619eee9c80c300d71b1d0da768674311461b1d0d4f2b7a154c175e07ee03f03c5cecf752ac3c787f2b0f0308ab0e1a1b63a3e870356bbdba8603a1a1637c7cce6e5a6faef4107ec8787b02870601ae3c441130c741b1d0d4f2f23ddccc8686d8e8f1ec40ac83d800fd18c7dbd6205a6faec0078304af4ec6f4a7e30ab0f00c02bc8b00d870d0db3e88570bbb9870d601e0c12b3cbaa8eabd041fb34955c1d82eaa72b18fd7)).1
private def s167 : State := .scan 1071225 2074303 37 4
private def z167 : Certificate := (decode 4096 (inflate 206 0x78374037830c0780f22c0d7042a2a3d2cbde9af063aa968ef7bcb8c2e147c40d4df77478067806b82221e0ddb186c3b1c15f8bf6ea1a6c7806b82221e0ddb186c3a4c155c4bed499e0c0ec805790c61b0cf06099c953da203a0e0e78301806e806f030606170af06143554c58e3ff8daae63030b8684de019e060c143a19e0cf929822201a13780678183050e86fae0e52033c0c182874f40d5776a1aa95933879f47ebb85caf0e614f40d5601f4af0de3cf4631e7b64ad358e86784881f07eceb4637f82aec7e7630468183c1ba1a5e3d435f9e2e14f405603c19db500de566f2de643f3b18f88)).1
private def s168 : State := .scan 6112156725 12166758604 433 2
private def z168 : Certificate := (decode 4096 (inflate 103 0xc2ab2fd2ed25595bdcb6253da2c2c30678c4c6131aa0430310cc4ecf7b64984561729874347b00cde0ed8c0f6c23e56e8d5ce1b918141b0732186cacf50945df7f7d40492cf5094450df6f2c5637ac68398c076d8215a33179845418636ad110150940de8eb0ad181bcaa5600cf4ac3db568906)).1
private def s169 : State := .scan 6112156725 12166758604 337 2
private def z169 : Certificate := (decode 4096 (inflate 97 0x10bcac2370c6a8002233601806ae0699cde0c7b07d368b1f006cf7b64984561729874367860b5ccedf062b8f69517e33025130e0c6ebb0a634b3fd3601d8e6309593bfa511d4697692acadee5b129ed1617328f1be1ea3d17fbe7fae0d4251778b41e7ac143aaa68ca5ffc5bf25)).1
private def s170 : State := .scan 6490228275 12911662192 383 2
private def z170 : Certificate := (decode 4096 (inflate 79 0x7f0c1ddedfb611f2b746ae70d8a8600deb80cd157fe89cca72188662767bdb24c22b0b94ec7a86090d565fa5da4ab2b7b96c4980f5cd98368308bfb611f28c833ff06a5d02a50d8fc7e1a6fb7e1312c08cd98ac003d8f60506)).1
private def s171 : State := .scan 6490228275 12911662192 331 2
private def z171 : Certificate := (decode 4096 (inflate 99 0x4ca72188662767bdb24c22b0b94c3a1b3c305ae106fa243cc65f77300319abb7ba336ecac2370c6a8002233601805028fa243cbc57a6d16ed36a34473d48a94363f58deb1a0f65b4c521c0300a051e558243d03a2a9673bbdbf6c23e56e8d5ce1b150c49ab3338243cac79a5065eb44)).1
private def s172 : State := .scan 6490228275 12911662192 267 2
private def z172 : Certificate := (decode 4096 (inflate 109 0xc186e18d50004466c0300d5e2508a44a86f4e84ae18f4c83cb6253da2c2e65de18429860389430196382c255e11bafcadd1ab9c362a1893566530797c6a258182c25f41fe90c259ee8cdbb2b08dc31aa00088cd80601abc48303780cd170ef7bcb8c1fae0d4251778b41e7ac1a1303bd1aa7c3cacada50c03f04)).1
private def s173 : State := .scan 8002514475 15891276544 277 2
private def z173 : Certificate := (decode 4096 (inflate 81 0x601879381dcbb7bb033184b307edd43763ed7ace777b7218ab57a856a8861872ae0773c3378361181ced1e4a6a6143c0e12b0605761460ab71624378c4c581c7f2cac30f592982f31f83e706f625580223120c3d604569e4cd7b7d)).1
private def s174 : State := .scan 8002514475 15891276544 211 2
private def z174 : Certificate := (decode 4096 (inflate 94 0x311c93573ab328a41e0f2dac42abf3686482a418ff5f0c0c39ac9357319a2bd974c9645ff75ceacca290783cb6b10aafcda1920a90622f6382cd156dcbad1419ecf574665390c43313b3ded92611585cce050f2d89e9b5a8ed73ed7ace777b7ed99c03a85608d28fb04)).1
private def s175 : State := .scan 9514800675 18870890896 211 2
private def z175 : Certificate := (decode 4096 (inflate 94 0x225c4d9727cdb991d02bc3033aaa6380085d40167e5d2e51ecf5746655f30bab4d0957bddef1b8556ac971b847f3e60ab714f54ec05622f71b847f3e608d032cd252b00fe908a2ca2672597182a7b2b50c5d5a6564fe2db2634ce6f0e954728703560c000de5583cdf06)).1
private def s176 : State := .scan 9514800675 18870890896 157 2
private def z176 : Certificate := (decode 4096 (inflate 103 0xc23b65847cadd1ab9c362a1893566530797c6a24039218e263147c02090f2d9de9b0aedfb611f2b746ae70d8a8624d5994c1e5f1a8900e486389efe0d0f3397ddd11060c31deae8cca72188662767bdb24c22b0b94c380c37a74d1764fe90c1872ae0772edee8cdbbb300879798f4d6301dab44)).1
private def s177 : State := .scan 9892872225 19615794484 193 2
private def z177 : Certificate := (decode 4096 (inflate 90 0x31608578aab36a34473d48a9437c37d8317d0f4dd9d9f974b947b3d5d19957cc2ead34255ef7e9032612dbf79381a463c1700eda618e0f3096dfbc9c0af1ea8f095856a91f4845140c3d92962fde48e03266558260ff00cd8c10ad510c30e55ab55d6dab06)).1
private def s178 : State := .scan 10270943775 20360698072 193 2
private def z178 : Certificate := (decode 4096 (inflate 80 0x1846ff1c7f2fe65f2167f5161a2858022b0d8dfe38fe5cc644ab9b2b0ee9b128a4561b1bfc71fcadea76011b4c31c1e612dbf793814984ac2b548fa42030c3a4c1639d88c80e6704c2062c03037ced00c086b0edb84679557b7d)).1
private def s179 : State := .scan 63011925 124150598 181 3
private def z179 : Certificate := (decode 4096 (inflate 152 0x894522b0d8dfe38fe595ccf365e37bb9875491c1e3d67e5d2e51ec890dec5cd0048a291586c6ff15b01d8f015b004561b1bfc1ea62ac98487966f8115807290f462d8c1bfaafa12540480015385c2a4123ec464070c6f4079a00914522b0d8def819332ac94ad45ac42d8729cb33e010440457aac780ac030de55831ecf5b7a186000addee75128f50f4cc39942a41230f51d5758a4c0d5800b541e740699c08b00cc0aaeb6036a96dab3b)).1
private def s180 : State := .scan 63011925 124150598 127 3
private def z180 : Certificate := (decode 4096 (inflate 134 0xc0fc5b8507129ed161732ef0c214c301c4a180c0344e1b2b00baa6380661ffe36cd9ef6c9308ac2e530e86cf0c16b84186af17184d8012b919ea9d3455afaea18608ffeea1a63f81eee661ed82e03f95a5460eef6fdb08f95ba357386c543126acca60f2fc8c961e5662d2a14c0e768fe7fae0fc87b02879fc3eee601df54abac6a39da3f9fea3b912ac3d29a200a7e30ab838ddab44)).1
private def s181 : State := .scan 5345795475 10637745976 421 2
private def z181 : Certificate := (decode 4096 (inflate 91 0xe115597e97692acadee5b129ed1617328f18dab0287a018111cf522a50d8fd637ac683d96d3148703e1e60da0c22fed847cadd1ab9c362b332ae6d0d2f1845f8cc0944c3831b01d8f0117e34ab2b7bdf95608560001adcc033d89616eeccdcc10a679be2106)).1
private def s182 : State := .scan 5345795475 10637745976 337 2
private def z182 : Certificate := (decode 4096 (inflate 108 0xa454a1b1fac6f58d07b2da6290e0180684c08a8330d0e6acde1e6e6fbbad30b88e7a915286c7eb1bd6341ecb698a4380601a13022b1799c121e6d2fbb9810b88e7a915286c7eb1bd6341ecb698a4380601a13022b1799956090f3497ddd1aa0577e7fae0d4251778b41e7ac1a1303bd91804121f830c036cd04)).1
private def s183 : State := .scan 5345795475 10637745976 271 2
private def z183 : Certificate := (decode 4096 (inflate 126 0x25121c28023c188e5f83d0198aad6c7ff8862530797c6a24039218e2631479560c571a3fd77079eb0684c0ef46a51a59480e5261e7d1e12f84ff48616ecac2370c6a8002233601806af12845225433b6f50ae507faeed1f2b746ae70d8a8624d5994c1e5f1a8900c029e9a2b18375aa0c23b65847cadd1ab9c362a1893566530797c6a240307cde1e572ed28fb04)).1
private def s184 : State := .scan 7103317275 14087825752 211 2
private def z184 : Certificate := (decode 4096 (inflate 85 0x3bf79381dcbb448676dea1f03eee6041e5b7ef2703b81e8c41612b76fb750c30fe59f974b947b3d51c00f3e9dcd98487974b947b224378c4c639d8fb454f531565cf5108a28187b6f403021ac084061867aa3ab21507061be0456aa64d7b7d)).1
private def s185 : State := .scan 7103317275 14087825752 151 2
private def z185 : Certificate := (decode 4096 (inflate 120 0x6341f831baec298d2cff4da320c90e14011e0c472fd9ea5f9c07767adf61e57283fd7712994520f0796d62155f9b43241520c7faf86061cd648c08a48b88009ccb00c3da241a1e796fbba410aedfb611f2b746ae70d8a8624d5994c1e5f1a8900e4863898c51e558343cb4d7a6c578fe5fccbf4bb495656f72d894f68af5a243d35a2898c503f5)).1
private def s186 : State := .scan 7542697725 14950345696 181 2
private def z186 : Certificate := (decode 4096 (inflate 89 0x30f2703b976f700f033184ab5874c83cb6fde4e0772ecf5ea1700f4dd9c522b0d8dfe38fe595ccf36655faec011685c2a4123ec7daf50c37cee0c5831c1e612dbf792d2187ac190115eaf1000c143aaa0ab00c71001919de103160db1631463a1aac7b06)).1
private def s187 : State := .scan 9300219525 18400425472 151 2
private def z187 : Certificate := (decode 4096 (inflate 94 0x70b8548247d8fb5eb3974e866dad4a86c82612dbf793815e3d53a12bf2ffc6a70b8548247d8fb45419eba3e012bda8ac8c013d914522b0d8dfe3030977674070d064d61d7b9d44b898198ab22996904c25a0c31db608800c30e1b5ab26fe765831c1e513380181eb25)).1
private def s188 : State := .scan 73230075 143753324 151 3
private def z188 : Certificate := (decode 4096 (inflate 131 0x62390b0c5061b5ab25c6e14f83159a74d83c721618a0c36b5648a305d50979676b418af81b2d20944ccab042b00e1a0c9ac3a53f58d802a7438c30286de5541581078a48a7b5385c2a4123a4cc557680646ea33995f4208809054672c60f589570b006c6008177c10b1680646ea339959ea0aac0342c311288ed8b16507954b2eaa3aaed107600de02ac18a1e30b00c6fcadb6)).1
private def s189 : State := .scan 73230075 143753324 103 3
private def z189 : Certificate := (decode 4096 (inflate 115 0x19d012191002f0c088832580ca7c94d2afd831d781e18a33e7fae0d4251778b41e7ac1a1303bd1a9469652f5bec3cc25f774821578fccbf4bb495656f72d894f68b0b9977867888243cce9f77302237cd1fcff5c1a84a2ef16a1d1e68ae69f6982dffb9afa56c870628703558dd003c9d07a30ab18018f1ac67e20ce987ba01bf44)).1
private def s190 : State := .scan 4783797225 9353767423 73 3
private def z190 : Certificate := (decode 4096 (inflate 118 0x601e0c451bd613030578067831b03056d530611d37e80fad77bc3a530b8b0c07b02368fd776e8b0c5d50369676dd161bc0d5768066c600bd8041309228980ec6ae0bbde1c188bc2a57230f51d5ac7e9433fac6db2022b2930f3e0711063dac7f7d041fbd11061be048030a7954ac031e958317551d873801d0d57e12ddb500f67a96f1104)).1
private def s191 : State := .scan 5928230025 11568875461 61 3
private def z191 : Certificate := (decode 4096 (inflate 118 0x3078304af16e141819e01b67956085e6faec3c181e0dd0d2f3c18257871e9b17ebb83d6587332a9ec7ebb8f9e96eaa98b329830fe3d4f4bf5de830dfd630f68898a54e8035783dd36c80870186f185854292c30f2aa0ab0900c000639442a5723a4c0d5661ed4ae3350c0ab26b4f306f0c28f8260ed818b8c6a9e5603aaf02ac9d0f60104)).1
private def s192 : State := .scan 7583570325 14989551148 103 2
private def z192 : Certificate := (decode 4096 (inflate 135 0x302915286c7eb1bd6341ecb698a4380601a13022a0cc34bab33861fd2e0001837ac5099a2adad75c68021d0d8dfe38fe5fc8c18788cd959f7b063af03d16b9cd61d7b9d44b89b2634ce21062fb3ddcc140a32ef2383c7acfcba587a03097b67407298dd4672c6dbc6ab33530a79558074f6a3a6385862830dad5937f252b00e1a0c9ac3af7e382b0ea92383f666e6086b051b7f55830df06)).1
private def s193 : State := .scan 103884525 202561502 97 3
private def z193 : Certificate := (decode 4096 (inflate 157 0xc78a02453da9c2e152091f601f00831699eee679e036d771ec000633c0f5c6c74341e390b0c44a23e398af03edd40a30f4ab20fa50eb33c0f0c71a83c70186fa218219fd6f51e3cc146dfd560cb1c1586d831e2a2964c0ae03edd4342c6ebda219ab393370fd763740a30314f2c23ddccc00a7b18f747c98c713bbe060aac033d4b28f3c0f30cc146ea9600c19db500cf2aa7a9cab8954986d581199e12a95d25583175405660033a3cf00d77c40df02)).1
private def s194 : State := .scan 124320825 241766954 97 3
private def z194 : Certificate := (decode 4096 (inflate 108 0x301a172d034ce047f3f3b18c3c78bbfad878aca63603a4fdc77d2064ea2618db2b76078f3c3667024c00c787b60bbe5037a3ac1ea987ba1ec4b0a94700d43a3b5a99c3954ae92ac9d69d58c69fb0e70dea3b6bd2bc00438314381b30029ec63dd7b1043ab18ebd7540e35e70f46158de00031ea5bb699807d7)).1
private def s195 : State := .scan 1703025 3267121 73 4
private def z195 : Certificate := (decode 4096 (inflate 138 0xc71e0c47287017d676111599c01f14a8b00275138433e6f8495c669e603d2c5df0082198003030a7954ab18f683115063d620741faef41078e4a06f47586a4f67aa72b186ea80ac5c03083db21d468d7d7076c0c78d5baa5848060014f2ae92aba4acc00188b79e70c147cecb063a036faf0e865256f01660321ac08637a06b06358d9860b67fcac6f00ba958de552cdbcaa58061bcab3d335df02)).1
private def s196 : State := .scan 1703025 3267121 61 4
private def z196 : Certificate := (decode 4096 (inflate 174 0x398c3619e386074342c6e8f07c380c7bc0c157a3f3b18c3d129eb0684c0ef46a51a59480e531bdf54c019c90c54010e034a2a51c9b5198f0384cd17c27f4bdefeae27b751e0143a19e12203ac3532819db4ad2cb1ac2669ed32cc02e15e458003067954fc3f5dc1fbcc3b1aac00de5587a9f044c0fe045878030606170af22d2afeb19eb102b24e9ba9944298cf5881600c19bfb00ceaa618f64a838381a717aba7d4e03f5de820f1c946f205838a33cdf3b436820f1c940de8eb0900f66f4ba4c0d9b4f)).1
private def s197 : State := .scan 1703025 3267121 47 4
private def z197 : Certificate := (decode 4096 (inflate 130 0x18f177878f1878a9e01ae14603e767a1faee4c1b9c8f274015e61e2a780646deb25389f9d93a0601d0d0b1be3eb5d07152a50636ae0dbd319c80e70188e030c7d75a5280738afbd604e4a54c2380c37c08ad5a0c37954ac7ad130771863079f01564c1bd015831e02ab006f0c28f802018eaa5bc0662b13eb65061e18b8506067806ebfb6370fd761e3ebea02cc0cbec6f6d)).1
private def s198 : State := .scan 1703025 3267121 41 4
private def z198 : Certificate := (decode 4096 (inflate 163 0xc36c74f3c21c015e1e061153c032374981ab88ef730a18601b63a0e0e374037830c782abc0ef7a5c7c300d71c68181bec8332704874a4790c60af00d436f51d613c619ed0b4c063d9eb0230446cd254dbb99ae36f0dd00de060c0c2e1460c22fb5378030f083787a320c31b1d0c301e019e0de98f34574c79b18603c07d6cf1079d3ea0aad0bbdcc6c171b0ec6af23f821a1b63a3c7b102f03ddccc06078f1ac77f5cd67e76005c2830c035cf47637a53f626abdcced5)).1
private def s199 : State := .scan 7682884425 15226764388 181 2
private def z199 : Certificate := (decode 4096 (inflate 92 0xb8dc23f9f3055bf75ceac31837f98c256a0fe942a4123ec7daf59ceed2deb6f832fa951418482612dbf793815e86bd7365c37bb9815bbdcea25c4d97240d339bc18ad45ac42d87f4845140cf5be9620f0a8def819339d95807f4a4c0d613da083e6e601803cdf06)).1
private def s200 : State := .scan 8438577975 16700322232 127 2
private def z200 : Certificate := (decode 4096 (inflate 112 0xc9772edee8cdbb2b08dc31aa00088cd8076382cd1569cba9e358c6a844b89b2e4f9b73701edbe0c6f5faec0d148ac3637f8e3f9656187ae6cb66f7746b0c18a0c36b564b8dc23f13181be0506342fd771f0c01b2d20984b6fde46f40612c3aa48e0f1eb3f2cdf2530436413096830c6d59d960c707984b68703560187b06)).1
private def s201 : State := .scan 125948925 245592974 97 3
private def z201 : Certificate := (decode 4096 (inflate 121 0xc78a05197791c1e3d67e5d2c3d0184bdb3b8d001bfad088aca637519cb19eb252c83ddcc768674c6de01c66a11318a3e88569641e394381ab246d582158791600063b300380fd77076f40d56314f3c06eac23f8000cff79eef514914f47b6f2b1e1ee806046a0fab55f9fa058de4ecc16c30a3e2056378000c7a56dfd660033a3c300d77c40df02)).1
private def s202 : State := .scan 125948925 245592974 61 3
private def z202 : Certificate := (decode 4096 (inflate 141 0x1e3c00e70c3fa5c0012f8f43a7ede81c257097f4b8dbc0f0c51b7323a057b8cc0944c3831baec298d2cff4da320c909850eaa98cd15612bacf223e6dcc8e815ee33025130e0c6ebb0a634b22fd08243cba67a6c380e7e82ab55edd418f35cf3600fe04b9a68f06e86979e0c12bc39853caafb8cfc1cc183c1bc1861805c2830c45e665540ba9bcaa82acc02e15e45800306f2ade3da958f57b3b2b185eb02)).1
private def s203 : State := .scan 9049965975 17955796936 223 2
private def z203 : Certificate := (decode 4096 (inflate 81 0x30f2703b976f75266380585d68a0685b0fe9ced1f4cdf6f83158034a98487974b947b3d51cf0c0a0c80e5d2e51ecf5766010643763ed7a8618dab7d2b54430c395702930588ecad50a6f41560c0aec28df022b003873380181eb7d)).1
private def s204 : State := .scan 9049965975 17955796936 157 2
private def z204 : Certificate := (decode 4096 (inflate 100 0x8dd7614c6967fa6d19064870a008f062397e0359ba87e47d36336ecac2370c6a8002233601806af1284522543085c5862eaa3cd1c81f7bc3a6d13f9feb8350945de2d079eb0684c0ef46a5030a7c961e622fbbbbc60ab7eeb9d5994520f0796d62155f9b432400f9dc3cac19a55dcfb04)).1
private def s205 : State := .scan 11214998775 22207990552 157 2
private def z205 : Certificate := (decode 4096 (inflate 95 0x4e2c10af15566d4688e7a9152e8750aca1a501a16c3fa73b47f3d8f50ae01a542a413aac42d87f4e7520061ea74255ed7e942a47078f59f974b947b00db6833ca9514cb482612dbf792396384b02b77b9d44b88036ac94ad45ac42d8729f0c10c10aaaf8d5601e7ac1bd06)).1
private def s206 : State := .scan 19063242675 38106679072 2295 1
private def z206 : Certificate := (decode 4096 (inflate 98 0x281549d49a51b9985480d2818002a91e8742254186045ee72491422370a8dd1b4b2901c218d2a9e182d818bddae7f1185800311e974bd810a9957784008d80e24068bc84006385d500d0a8d42e18188e0022908e145e2c30951821145855dee308c701a541861ca9863d8343e7d3e)).1
private def s207 : State := .scan 196528275 388843664 181 2
private def z207 : Certificate := (decode 4096 (inflate 120 0xf0b9d780f01b3f5ede07eb7909e781e01f9040731eb10832f2940385862830dad592e3701ec18b28c7ba05c1721e1ed82e363a3cf19707805cebc781ea12b030062830dad592e3707adf5373d1e6bb19ba63af2e40f8041100675e3c5de07c78f5c6cf3cbaa9cb0875ee740699d10ccf00c47a2a181bd1d5721841be20661862dcf18581e29f04)).1
private def s208 : State := .scan 196528275 388843664 151 2
private def z208 : Certificate := (decode 4096 (inflate 134 0x30de07eb7909e781e01f90407335c3cb0f7d0e9e0f03cf00c31b57366d5faec0daec66e98ebcb901d01973c03c3c0fd7b0d8e8fb09e5c2e36ad120c560dd34c1973c6b18f8f78b9d781e01b3cf2e0b0e411e0fd6bc5cf6284ad4bedd4180272c6dbc6ab360855e60e37a3c25625f6ea60013d914522b0d8dfe2b603d3c255e17f044a7b5385c2a4123ec464061837c0a0c7f1faec6fd7)).1
private def s209 : State := .scan 196528275 388843664 103 2
private def z209 : Certificate := (decode 4096 (inflate 155 0x1d017860444192c83c20193a89d1a5a0091da214c0898180d198bd4a5a008f00e18c6a9c4ea8008ad465396aac2a531be30180d1f83c325c30904ea6c0083d94077ebf42b236f87cf8aefa7faec19435f19fd2bc1841e0f2dac42abf3686482a418d3f348375300f3208f07eb5e2e173a1d06de079e1e75597e97692acadee5b129e861874981cd1ca3ff8f3b47f3fd707e43d8143cfe1f77330f6c083cea25c4d9727cdb90c1bedf0657529bf44)).1
private def s210 : State := .scan 215858925 426473696 157 2
private def z210 : Certificate := (decode 4096 (inflate 121 0x31e1ed82efc61e03d8df7e2dc7bbd6301eb06328fd7606c5bbfacf740b82e43c3db05c6c7479e32e1e8c4c5571f94c6ea339636de343780cc5563085c5ae735875ee74067ac94ac603045ae735875ec6fa655cb5bc7b603c079aec63c5d5f70057c0d96d4fd4cc336f01d02e75e3c5dfe8a72b03006cb4807b44333c0180fc827a30c01bacdab04)).1
private def s211 : State := .scan 215858925 426473696 107 2
private def z211 : Certificate := (decode 4096 (inflate 125 0x10b605eb39ddedfb611f2b746ae70d8a8603d4e9a2ade97537c5e2db2e4f9b7323a057b8cc0944a2665587b5344300377d781eb0bdd1f8c7807b1a0171b05df61c5b9d1e0f1e0f03df583170deee6046e755885b0fe9cea40f677064d5298ebc0045ae735875ee7512e200edb062b2cf601b6f03ee4036065cf1ac63e3de2e75e07806cf3cb82cd0646528fb44)).1
private def s212 : State := .scan 16240967775 32067058936 97 2
private def z212 : Certificate := (decode 4096 (inflate 106 0x23fdcbb7ba336ecac2370c6a8002233601805028fb7c3cbee7d831a5fced1fcff5c1f5c0668f61fb753cf3600600d96904c25b7ef25a66702831e17ebbb0c7a230b8b5ce6b0ebdcea25ab98afc3ff1874e2be06cb48251339295add16b9cd61d297adbd0d0786ee2966f9d9620f3d060de06ac8a3dacd25)).1
private def s213 : State := .scan 3221775 6271672 101 3
private def z213 : Certificate := (decode 4096 (inflate 106 0x21b2bc14e2be06cb37a62b40fb753cf36001a172d9318e9303564e8029e67d10ac6f060c3539485c586143d32ed7e76378021d468d41e380c31e2208add8000ce8f3c0f5c6c74f0f66e5885cb40deb81acfde7867965d54755835c280186a5ef47558dd00039c3051f02c2319eb104c00fc25637959eb10)).1
private def s214 : State := .scan 3221775 6271672 89 3
private def z214 : Certificate := (decode 4096 (inflate 145 0x16baf81b2d20984b6fd4100dff0059f4b8e0f14914f6a70b85482461e8c4c5709f6ea79e6c00342e5b2631c4e29ff8260ee31a83ead57e7e816018f52cdfe0acc1e0c18d86feee2373a00a7955315887dba9b60bbf5bba6f03ee4036065cf1acb6c95a14a184af0538af81b2d912ac95414a6f0618738bd45244c01be99567bf00019fefe423ec3aea7746111599cdcac636f56266552b18f5b4f2c0c5de555ececb34f)).1
private def s215 : State := .scan 3221775 6271672 67 3
private def z215 : Certificate := (decode 4096 (inflate 187 0xf5c6c36344e5595bdcb6253da2c2e65de18429860389430180689c37974bcf032d70c8e8c22b8182c2668ef5fb750d08ae756651483c1e5b588557e6d0c9054831fe030f6050f3d97ddccd70b9d0e836f03cf1df43a1a5fa5da4ab2b7b96c4a7b4585ccbbc308530f03059a2ac85755fc41134d6f61cfd016c7a5787831b01811b9d56216c3fa7399f44831a97ebb1e18e46009ec8a291586c6ff00c37c0a0cbca56b8011c9442a5723004f645146f2aa62ab50f6a5719a844c628175589560088c2e2c37a3ab2611cc0ab062ead32b18f88)).1
private def s216 : State := .scan 3221775 6271672 53 3
private def z216 : Certificate := (decode 4096 (inflate 139 0xd9e3c3db05c60c83cbe351201c90c713b886327062b931febb13bd6205d6faec62e3b90f23f5ee33025130e0c6ebb0a634b3fd368c832438500478311cbf019eb7d87a6f443c3db05c1708fe7cc156fdd73ab328a41c1933879648f4d3fced8bb00f06e723c9d00579f55cec03d0d01d5214609c982392418420191b0344c0164b8b027f261800f390d604557f0092c3ce077a53cdea5733bb98f6d)).1
private def s217 : State := .scan 210464325 408086294 71 3
private def z217 : Certificate := (decode 4096 (inflate 121 0x11a0647c194f2ba8e9ac09681833aa74674316c0c452c9a761c3436ded3335c71e9642f7f02399f9d830b643a526f9b974bebbd003266563d51d58c0d00c353b64ad364030890c51f37a58053cabd3ab1811a97860cf0359865de3cf46306f628d001bd015637806d52ca05d50155c4c6006b360d860780aae5a0c0f2a9563740ba96763679e5cb37)).1
private def s218 : State := .scan 210464325 408086294 61 3
private def z218 : Certificate := (decode 4096 (inflate 154 0x18f747d8647078f59f974b947b3d4c7a7601ebe9718600d96904c25b7ef2470193388418b42f7733cf2e0061eef514914f6a70b19db64af0a53c5de01abc1e2922600de9cab00446171618baa8eb0a844f7f02c23053cde80cc5c14c19eef9860feee2373aac42d87290f4255e277b99d18f0874e2be06cb48251332ac95314a06bac23e95e0618eaa78674c00c78bbc0e8c84456531b07c02085971b7807190cdfd57e7b1f64acf5b7958fa55)).1
private def s219 : State := .scan 260813925 504727058 67 3
private def z219 : Certificate := (decode 4096 (inflate 164 0x18f5c7915252a3806e815847b001865c6de079e0610e9c57c0c0798b7a980c9d07a02ac77b7530c173a3cf03c3046a0f1c0618f110456d36594380ac57e76378026655330019fef0c4574eb360f3e0aac84474193a89c21bd626b769810c9586062eaa3aacd6f7a5c7c314380ac18f0559e1c310d915498f6261c35810c6f40d61220f51d980031e8060cf8160e2de71ec4306cf8826211221ec00b28cd703e00581830eda9b67d8d57131853cacf54c644ccf36a96dab02)).1
private def s220 : State := .scan 4570425 8837356 71 3
private def z220 : Certificate := (decode 4096 (inflate 133 0xd71b0257635681fc00088d3caeb777330186f1e7a3192d037ae9cb25f9da1ac099c00f27e7631b1a0173a3e8d1afa9581830b1ab1bc0755330029ea1aae9303558dd1f178b0c182ea80abd9edd4c065df90403ce407aa3ab2467a558c53cf3601e0cf0363accf3aa6606032efc8201ef038d3d4b28cd703e005bb69983c1b679edaa595e6b954c33df8d58314f3d4de595e3d57b02)).1
private def s221 : State := .power 74925 142538 61 1 3
private def z221 : Certificate := (decode 4096 (inflate 153 0x188d62a1d468d52606d6ed3021998d8ced6b4d9100353662c18dab04430c312c1e7add54de81ab18e861854e170a9048fb1f68ae9f0015f4af0f11b84456531ba8ce657d0929887ebb9d07ab37a8a48a7a0c1bcc5601f6ea60f00f1e1ed82efd6ee9bc0fb95260ab15f9d832e01e4ea27088acce086d3f3b1bcf3606bdbc0fc5b9d1f046ad35bc7807c1e3928de4ecccf06043331b1a2158c00c78bbc0ebd75405580618dfd9aeaa72b1f4ab)).1
private def s222 : State := .scan 74925 142538 67 4
private def z222 : Certificate := (decode 4096 (inflate 117 0x170af0f030890c51f027aec2c03067c094bb001e4178f00f62d00c67ad10b15c1ec00b28cd700d9e1e18baa06ac0c186fecd73a0dab372b1bc3c189ad2deb102ca053d973c0f62083a1acc32ef3d2b2cc594180f20bdbfb1d66197795a9e5943a79ea6f8121b997330a36ff117affcac6001863265837d8d58de80acf0ec75e958c788)).1
private def s223 : State := .scan 74925 142538 53 4
private def z223 : Certificate := (decode 4096 (inflate 136 0x1e062340c1e0dd0d2f9837a02e2ce862e31aa4cf5bcaa584cd3d1882abc1edd4c3f9573a9841e5b588557e6d0c9054831febe1818735923022922e2002732c9b00e870184cd1e81f7b99d79af6031a792b918027b228a4561bb1be9751eeec8b2294c6f7982230b8b5ce6b0e0c50d55316c6741aef03f81e1bc7eec00067479e2171a83c70f5056787ab3086f40580f537c94cafa5633d8f6d)).1
private def s224 : State := .scan 8928757575 17630990344 97 2
private def z224 : Certificate := (decode 4096 (inflate 103 0x772edee8cdbb2b08dc31aa00088cd80601abc4831e398cd1b0bf6ea7861ced1fcff5c1f90f6050f4168b2080acd061b5ab25c6e11fcf98dab02831645eee67fbcf0dea844eef2383c7acec61edf4b04f774f62b298dd4672c6dbc69eb7d304468123004f645bf9d9620f3d060de06ac8a3dacd25)).1
private def s225 : State := .scan 146373075 284370812 89 3
private def z225 : Certificate := (decode 4096 (inflate 116 0x85cb40c19d52ac83da61ce22b4381aad76f7a5c7e526f88438314981aac610a064e803cf81af97e76318f3d18c7ba3e4c633d4155aaf6ea0c192c858de8eac6f000619188260063c3db05df104f40d8122a97666e592faef400c9995b02b38430218c61ec08b2bc0043a92ab18018f0f7552b5d50156060c37f66b800eb780b31eb10)).1
private def s226 : State := .scan 146373075 284370812 71 3
private def z226 : Certificate := (decode 4096 (inflate 140 0xb82221e0c1879ebf4fb750d2f89c222b33811b07ebb83f79863d8018031932c0de31f718a3ec323004f645148ac3637f8066c621062b02f60c685c5ae735875ee75128f50e12dace835da27f03c030f52ba8f600031b781f87874e2be06963d6de5c07bb981934c6b1811a83c70f5479ec5667002c0c19f2531c7a14c31ec00d43f5d832b315063d6205907bba72039c4568703564ebc2ea82b30fb00)).1
private def s227 : State := .scan 146373075 284370812 59 3
private def z227 : Certificate := (decode 4096 (inflate 121 0x1087837830c300b8506188b9851b7f6767670c399c01194a863053cde98b93d2bd73a3c0f7f56a3dba83e427879079d44b89b2e4f9b73701edbe0c5d77bb99e188dceab10b61fd39d481ed120c5735ec1bc7801861e11594c6ea339636de34f5be9d87ebb0f330f6c17187a792b918027ade5541559528a48a7a3d8220ed00cd8c013d0198b43d34f)).1
private def s228 : State := .scan 9561906225 18503491699 61 3
private def z228 : Certificate := (decode 4096 (inflate 119 0xc5c2bc990c21d38af8180f055631def2e6361bfac600a06ff055b07dba869781a172d9318c03cfa72ae0fde61d8d56036aaf64a808d0c183cf80bb73b3c186a7290b8b0c287a66f76a192bc14e187332ac10b4df5de820f1c030f6050e99c1309896043257820378e0adaed48aa51c946f27783b6063c6ad755896189900c29e567a96dab02)).1
private def s229 : State := .scan 207645525 400704326 67 3
private def z229 : Certificate := (decode 4096 (inflate 182 0x241088aca6360f9d95c47b00db781f8b73a3e715f0365b23252ba0df6b170302199830a7a9cfaf4a0245528e4a3793b2f17d763019b7b1a0173a3cf03d77ced07a0186a76c5631e4101df5e69d57129acce2066784b292b301b568858064ea27088aca4c3cffbaefa5b48b00222317551d61201801833aa5831b4eab18a3e1b22a9472503782ab85edd4c44a720c9d78676d9d800f20bc78078f2ea81c6a5f3380158c790403de30b0875b4ccf01e958df3731c7830c3999550d436f40558c086b7954b06f53cb2814f3d4df02)).1
private def s230 : State := .scan 3404025 6462973 59 4
private def z230 : Certificate := (decode 4096 (inflate 177 0xf0b64f756ad0bf4a2200186a7290b8b0c5d5a66b769810c95e080de382b6a99c3954ae92ac18babef1f9318e27773d415999d9e45a5f0ccc6c608713f3b2740c9642f7f44434bc7abd9de131322b64383143b130e1ac08637a06b06369d59327aaf604563187cad17970c3530a618f676562bbba3540b807a30c386b0eda5beb96518780c5c25c30c8d10d47e76302e12e1bd1d980cd73cd82ea80ab2467a558c53cf36a961ec6f81161e018033d4cf015987acc58930336255d8ea961b12a96518783d3329fff)).1
private def s231 : State := .scan 3404025 6462973 47 4
private def z231 : Certificate := (decode 4096 (inflate 119 0x31d1e7806b82220031c2c311288bd6885e67bba23078e42c31413d415709f6ea1a5e0685cb64c6389c53ff04c1dc63507d5aafcfd02c6f2df838647a35078e42c30069995608a8a50c23928854ae47c2b3411214a8b0027513844566744870622f6367c02086088c7e180c9d0079f475645802edd52c240301ec00b6d5a2165061e3f2ac634f)).1
private def s232 : State := .scan 192348675 372504308 73 3
private def z232 : Certificate := (decode 4096 (inflate 151 0x18790733c05999d3018e270867c08f03f5dc87bebc0f732230b8b0c07b6f76d36a51cd3b9bd28d700f1e2efeb1e0611599c11eb4d970c353b64db02243147c0930031e1ed82e3a4aac787aa72b0f00ccf43a8d919d968bebb83db21d4663d39591600bb5d54766000c7a0186a46f4e61c35810c630f66e861830754ac6046a5e1833c0d6619778f00ebd8820c181e552ac6e81752cec6ab898c292c399965181830dfd9ae75e954df02)).1
private def s233 : State := .scan 192348675 372504308 67 3
private def z233 : Certificate := (decode 4096 (inflate 120 0xa7a7512e26cb93e6dcc8e8003a1c620b80605d478f0f5b8b3a60303df1f5089dde470761b564a5721d36296499c41414a631e358deb0983fac600a0755057f532192b99c00ae7777335c00c9d78620565bbb998014f6335806f5c0d563c3df66930558b82231fa346a0edeb12bddedd4354a3928de4dcbcdf5de820f1c0350e07111bfdc6ed5)).1
private def s234 : State := .scan 244593675 472520972 71 3
private def z234 : Certificate := (decode 4096 (inflate 112 0x6361983cf81be33b3c0c4e4193a898606f05564e8192c858dec539a4c0d661878180193a89c21bd6255bafc19e874a4df44349f9d8c067dc879e8c63dec4abcf43b4eb30cbbc79e81eb8dab022c4bc30678c2b1bc001bc05981eb131d00c08b4be671087432ccbd80165000ca5d9b08c67a96eda669478d986fc9a78df02)).1
private def s235 : State := .scan 244593675 472520972 61 3
private def z235 : Certificate := (decode 4096 (inflate 198 0x611bfc71fcbf997e96220f8075151a21e4ba373aac42d87f484516513381418aecb7dac5c03067954b68f7733000c6839be205d07bb9980cd7b781f87874e2be06b3410ac7777302192bc0ab4dedd4c3035ede079e0610e9c30e930563530315263c0d6cbf3b1bc010cd5b30029ec63c57b104f0f5df008220c0729d8c00be4f77330ce9e83c721618a0c36b564dfdf4fc3f5d8780d0b9681a67023f9f9d8c089452c9339b9ccfcec6033cf2e01e3c5dfd68433e08793f3b2e12c858dec4b30cbbc79e8c66b00df5305b21d8156378003067c00ac60063cdaa6f9d958fa55)).1
private def s236 : State := .scan 303108075 584420804 67 3
private def z236 : Certificate := (decode 4096 (inflate 150 0x2dd2d037ae06b00fb7530c74f631ee8f9318e263140bab4cb35f9d879709642e5a1ea72d17e7630572d90e0c50ec4b71f9d8c0675e6b806cf0f3d60456a9f9c7b024c33cf2e01e3cfae60b67fcac6f00ba958dea3aaea30ea346a930355bafa5b48b00356ab83b0c0f0156ea958c61e44a720c9d78676d9d80023716004476c563019d79ae07c40c15f30dfd56314f3cd876d2c0dd58ded3ab0f1400c64cb06fa4acc00f67a958df10)).1
private def s237 : State := .scan 5311575 10232728 71 3
private def z237 : Certificate := (decode 4096 (inflate 96 0x18a79e6c0d7b781f0830a7a0af2a63c2a72f8637a8eab19f83cf70961ea8eb301e4178f0a4aae820f8016518f75e9581aeb1ba7a8ecd71b0c3c1ec69e5c03c78bbe76981865f1a0177cdd3172c840587723d2ac6e9e7baa9867b1bc0d58783054ecc980cbac7b7f558c5cd66)).1
private def s238 : State := .power 87075 165044 61 1 3
private def z238 : Certificate := (decode 4096 (inflate 115 0x492199830a7ac4ab0df4b6916f38f60584910f60061e7c0d5717e357cc2ea80ac183cf5bc0e35662ca3c181e3c6b18d86feb187b0082169bebb1ba7806cff7f211f61d72aa0adaa63c19f905e3c03d8b40319eb442b39ddccc0c5cb208079c8293035630d9f721e7a206c3b90f03d015637b1a03c4219e6c3b6a6d9e7aa3ab1f4ab)).1
private def s239 : State := .scan 87075 165044 67 4
private def z239 : Certificate := (decode 4096 (inflate 88 0xf06186cfb90f3d18c1bd3958cf6ea3eed5c1ec08ac60a98de02ab180cdbc7b6a9587a9beb999e2e14783f20bc783d60466060f35d664c1e5d63dd531d0c006f2a99aea5987a02ac18a3eec30633d6209801d0d54cdbfab0f2e6b1ab37631753329f93)).1
private def s240 : State := .scan 87075 165044 53 4
private def z240 : Certificate := (decode 4096 (inflate 139 0xd86c7433c21d13036521716fa9e07ebb060c35394061be76bda6c8801a98530c7b37870601aefb7958c6fa56480311c85862830dad592e370e8418ae33a6c380c3780ab04fe01baf0f0308aca637519ccafa12564528f112ba41cdf4476ec24830d48de8eb65f9d8c0675e6b806cff79e22b4382ac297121bc0d56314f3cd81af6f03e67372c4bc30678c2b1bc001bc0599e15ec10cafa5633d8f6d)).1
private def s241 : State := .scan 4473225 8466007 53 4
private def z241 : Certificate := (decode 4096 (inflate 117 0x1878a022b468d41e390b9995608577bbba3540b84b21637b12ae0f6c8769d87eba3b0ea50d9100f02ac9d0303d015bc0e343d811980d358b79e7115063d608a5a6e2644c307c410c0cc9af60584c4b1a66560dead5606a4ab1bd178546e2c0f9b96c3ebb03066feb30c3c03018ff96501e359d8d561e3caf6008033aa96eac630f4b788)).1
private def s242 : State := .scan 5688225 10739113 59 4
private def z242 : Certificate := (decode 4096 (inflate 116 0x9154a3928de4ecbc5f5dc5e2d2f864ae67442b99ddd1aa00632658379ea8ec0874d69606f5d1d5613e94441e6f812180c19bfb7954ab96c662539a1d1d7c3f3b18c78f170b9d79ae03d89d14c78062474380ab181332caf600569645e2c3781aac0d636618d8eb30f2a9561eb320c011103598ad435631878f7552b5d4b07b3d5376d)).1
private def s243 : State := .scan 2025 3751 43 5
private def z243 : Certificate := (decode 4096 (inflate 156 0x3d3319e068630d867831e28c70ba4aed3edd4342e430e9c30cf5475654ae8f58118214c6b32187b6f2b91ddccc0db0cf0308e8dd5665ed062be1e8c2d53edd434be172d9318c03cfb12bc0ef7874a60e6780ab26b4f306f0c29e98aac07e0781fe00594bba958f07e965061f2b1818d68aa8c1bd035631878f170b9d7baa58b8db2bd802021c03a4aac7a59465c8aa5bb6a0c00de559e998636aaf4acf52b1bc3c1863a7954cf2b1bcf67a563d4ad66)).1
private def s244 : State := .scan 2025 3751 29 5
private def z244 : Certificate := (decode 4096 (inflate 246 0x1ae06f0619e55301f9d8f01ba3c1ae780aacaedd4341cf1932c031fa1f5d9e95aea81acf169e78b9d1e0301ce5bd190606d8e867806003426077a352890b0dab6f2c94e94308a4380601a13022a0c83986ff3156a26ea18ac42abf3686482a418ff4c0df108315890ff5d84dfb7d392fd763c30af06281701e3861b8f30546fd2ac10bacf7733cf2e003bea9cc07eb6cfe552caf250f5c237a02cc679e0371a060f06e8600a1d0d2606b801e1e8c835c795c3b7a0b09792fdba9ec330578067837a06ab38fa5060f83f643c0cde4dcbcdf5d8d5fb00331ec663c4fb54b2e6303f954ab1eb85061806b8e340c0df64186f821701eee66061bc1861805c2830c035c71a0606d82ead32b85edd4c9f954ab0faac6f6d)).1
private def s245 : State := .scan 2025 3751 17 5
private def z245 : Certificate := (decode 4096 (inflate 174 0x1e060dc6acc6ed81e1e76418185c3426f00e930355972ea3ce618c0c0d70458603c07d6cf1079d001bc033c0c18287436d8b697a6c786e806f030606170af676622fbba3c0c90bc0c1110f060300d700dd060c99dbcc29f775b0790d60a1d072678303b2015e58e62c0ad83e503030b8684de019e755f7cfe1986c3018057806fa95b0cc090cce006140a1e313184ad13edd4f9fa8eedf077d07876f03379022e8f9d8cc678632f0830b8579332a9580678a7a183cacf5d1d566f3b18c1ed55baec634f)).1
private def s246 : State := .scan 26780625 52259053 73 4
private def z246 : Certificate := (decode 4096 (inflate 120 0xc1e0dfa0786a77511a01e3fe636adbccc7e764c866d8e1805c71106b822db64c52a740143a3e0e374f40d80f08a9e5d501558053cab0658e0ac386b0000deb098182bc033c1bd4e74674311461b1d0d49603c19e552b00c7a56f5d3957a083b00c2e361d8d56036187954ab00a3caa6147cdf07713c19d54ab00a7957635800c7a567a96f1104)).1
private def s247 : State := .scan 3108020625 6090967454 103 3
private def z247 : Certificate := (decode 4096 (inflate 111 0x4881f07ecc65ea5e37bb9811bf1aad6bda8a8600c078c2b02fd29d001bd01583180ebd2ac94b1c39531add16b983e885927bb9811185c586143a3ab04fd2854ae46006f58a23409180fae8060f3d60c67ac130771867f58c3d9b95add161bc0d57680664cad8155802152b91e9d61151ea7a30b08419d6f01560c32704)).1
private def s248 : State := .scan 42575625 82310371 73 4
private def z248 : Certificate := (decode 4096 (inflate 108 0x93035c28c1807831146f584c1557a958d74d0c57c1fff92960df1855c9a0f6c18456531ba8b0cf54e55827b52b8cd42271437cecad2c83c72174981ac2a11318a05d5475845401226f4056fa69c80e71088acce20600c19d54ab00a7957a7586a47a6f9da1b4107ef30ec6abf3d8d8ebd816118c0f9be0d9f37)).1
private def s249 : State := .scan 42575625 82310371 43 4
private def z249 : Certificate := (decode 4096 (inflate 131 0xc1e0d70a30601e0c453763d4341c1ae15e954bccf77479bcad754c5663f3b62dc61e3dc6a801806b8d8e860606e390bb1c15a19d0c3c353ba88835c037430c07b0082175bebbd041fb3ad85378063d430c07aead330e703f15d34067a55897b51d31c2f02b00c6ff06deb13024603b697d9eee88d02461e80aae3f3333d1e3d1de1ffcb00c99af62056a835acd252b0f1efd7)).1
private def s250 : State := .scan 10510104375 20914205312 337 2
private def z250 : Certificate := (decode 4096 (inflate 92 0x307eb83509478e12ad6dd32b600634f3b7ed845426c3d81419aba2aecca72188662767bdb201b4f80455d67818a36e64740af719812898475bd4ec07fa27329c8621989d9ef58d668316217b41845fdb0899c950d40af7198006a1e9ad8c0f6cce89ca0795beb06)).1
private def s251 : State := .scan 11206906875 22293163904 337 2
private def z251 : Certificate := (decode 4096 (inflate 93 0x3a34473d48a94363f58deb1beb062ca5e9b4500447cdb991d02bdc6604a2611d6f69a12ad39d33d5d1994e4310cc4ecf7b640359b3658187f0c1ddedfb611503d51f9b6bf9fea3ade554263926d0183f4ded32b38d0cc4ecc6fa6b63036a6301b566f850603e7706)).1
private def s252 : State := .scan 12252110625 24361601792 331 2
private def z252 : Certificate := (decode 4096 (inflate 89 0xcb45566d4688e7a915286c7eb10ade750ac19a54f0c156fdd73ab328a41e0f2df0957a85734d2a1b1d1843bb976f7466320cc9e6cad2c8bfeeb9d5994520f071bc1701268bce33576f7466cd06c2183ba18b65226bebb12c3f985066db0606f096faf06)).1
private def s253 : State := .scan 12252110625 24361601792 221 2
private def z253 : Certificate := (decode 4096 (inflate 96 0xf5140d0b8d5ce1b91823487eee8f4540d76f7466dd958431bc3028315d9b4a8bc5aedee8cdbb2b086301ec5807d5d61911cf522a50d8fd637ac68398c06d5cdbd745248bfeeb9d5994520f0796c7e1a636adbe0c580bd358707ce777b7ed847ca320c37f513da20601edb25)).1
private def s254 : State := .scan 12948913125 25740560384 331 2
private def z254 : Certificate := (decode 4096 (inflate 81 0x15d85182adfbae756651483c1e5b4998f3401c9f36e64740af71981289864601d4405aa510abc7e65fa5da4abb39b4043bb976f74676d062c0c3f860eef6e4315c449708601842e239ea47420880634f030c307c021c0f2a96dab06)).1
private def s255 : State := .scan 12948913125 25740560384 259 2
private def z255 : Certificate := (decode 4096 (inflate 88 0x30303f32fd2ed25595bdcb624c7d34256e2fe9032719abb7ba336ecac21bda6c004aeb29fdd73ab328a41e0f2dac42b5705c010aeb5185182adfbae756651483c1e5a014f2aa630957b4fb5c9f36e64740af7198128984759f00ea15d534a1807cab04)).1
private def s256 : State := .scan 13994116875 27808998272 313 2
private def z256 : Certificate := (decode 4096 (inflate 80 0xc7daf59ceef6fdb08f93d61f839578aab36a34473d48a94363f4982e0001e2aacda8d11cf522a50df09573658adcaa23e6dcc8e81357adf4b1eae8cca72180c19e31315862581d19957cc37f82b0c072431c986f0355c4deb7d)).1
private def s257 : State := .scan 15736123125 31256394752 283 2
private def z257 : Certificate := (decode 4096 (inflate 79 0x4e60fc7f2fe65fa5da4aa3cde554d1943ff8b021ac0e768fe7850653f370e95703b976a4c0e12b0605761460ab7eeb806b3418c1ecf5746655f30bab9b0d8e8c21da463aaa0b3daacda52636acecb030fe1806f186180c7b06)).1
private def s258 : State := .scan 16084524375 31945874048 283 2
private def z258 : Certificate := (decode 4096 (inflate 71 0x3351ced1fcff59187a134524d042bc5559b51a239ea40f67706874ab81dcbb3d6890643002530e8cf97f23061db60c60f67aba33261e0662b0a2802adc53d4167b559b4a4df3b2b4f03018a7e0deb7d)).1
private def s259 : State := .scan 58066875 114913216 307 3
private def z259 : Certificate := (decode 4096 (inflate 91 0x46765c9f34b419338361249c9f36fe4a560018e0f82af435eb6f405aa510a30a7a06ac9a866feab0358e0b11004a61d19f2b183d316071fcaded32c28a008d032cc5696032ccbd9de1001c79e1853d055851401912a961ef4756002d41e561edab0240489eb44)).1
private def s260 : State := .scan 58066875 114913216 271 3
private def z260 : Certificate := (decode 4096 (inflate 86 0x351ced1fcff51d8a8606f019a2f91ef730b7d54ac031f959730070e3f9f3055bf75c0301a67448361181ced1f4cdf3783218012987467cbf97ac190199d1e48074998aaf3f86d181bea569645ed6c36ad10c11100a057a552ddb64a5601805eb02)).1
private def s261 : State := .scan 58066875 114913216 223 3
private def z261 : Certificate := (decode 4096 (inflate 95 0x56c01b3ded92611585ca763062bbf69406073f6051b8556a2beae8cca72188662767bdb24c1bcaa98c255cb3a601af9a3f9feb83eb98e0019750c78aab36a34473d48a94363f58850cf11d47568a480c8fe7cc156fdd73ab328a41e0f2d3d4d158e3a619dd50558569bf44)).1
private def s262 : State := .scan 58066875 114913216 181 3
private def z262 : Certificate := (decode 4096 (inflate 142 0xc0780f515e15add8cdd84fa6d52cf50945df7f6f4a0fddcc38cdbb2b0863786de57503fd778a606d25595bdcb624c7c00baea0f754255a17e94e806c0784886e808a81a611585ca61c7a82ab4237598706375d1bc620aae50dd6f70796d62155f9b4ccab25540fddd1e035dbdd19b765610c603c0f9a5bed76fdb08f95ba34317540f0086ba86248c69e76fdb08f95bb239b62e885f6d8346c003f2a980fb37)).1
private def s263 : State := .scan 58066875 114913216 157 3
private def z263 : Certificate := (decode 4096 (inflate 177 0x15e4c06e8f06b80601e0c30c02e3b4e1e1d2a6341cdf102b921febbff01add1e60f3ec4ab381ffe2c69e7ba336eecc95afa2064bf692aca862873169afdba869218313b3deb1acd04e50020f438c2ac00033d2b07abda243cae5ba6d15e15add8dd00c03c1bc180747e7edd1a18baa8ec10ff4831c1d8d10b8c3a54c830c0944c23b150c0c755055c01fb460d2ed2559594d3e4a87d144e6516bb7ba336ed5cc62376f7466dcde80cc5613d8bf198128944ccab04c1cc86000c8c41001e67c121efaa5429bf10)).1
private def s264 : State := .scan 6545863125 13039625984 307 2
private def z264 : Certificate := (decode 4096 (inflate 103 0x7836c300b8ed387c4985d4ab251fdba86034d6bb0a6301ec4ab161ffe2c69e7cadd1ab9c3723253283e9ac3ac6f58d07b2c7019339295820ff5dd000165847cadd1ab98186f097007defca0041e0f2dac42abe1e554c56000187cadd1aa7c10c130e0ec608568cc5e60c147cdcc130d5c73af0f)).1
private def s265 : State := .scan 6950761875 13837970432 421 2
private def z265 : Certificate := (decode 4096 (inflate 98 0x2b9d5994520f0796d62155f9b431828dbfc1612ae0dd3217b41845fdb08f95ba3573030de9dcde343313b3ded92611585ca4df448360c0d76a05538350940c5037f84ac18111924a261c137dbcb000bdcb63f0d31b560860984762b33a218214c06019e02ac0033caa56018f66f06)).1
private def s266 : State := .scan 8570356875 17031348224 313 2
private def z266 : Certificate := (decode 4096 (inflate 74 0x181ced1fcff5c1999561f839578aab36a34473d48a94363fe1ea183d9eae8cca7218866276630ffe6cb15b95447cdb991d02bc3033c0612b0f2fe65f2167df4c11100d0bf32f1be99596bc900e870356434df06)).1
private def s267 : State := .scan 8570356875 17031348224 271 2
private def z267 : Certificate := (decode 4096 (inflate 86 0x30da3f9feb8350945de2d079eb0684cf804121ef6d1006afeae8cca72188662767bdb24c22b0b94c3a1a0cde4ee1e570cd286111be68fe7fae0d4251778b41dbd4e9a3b47ff16000215e2aacda8d11cf522a50d8fd621433b6c3cde1f7730cfb37)).1
private def s268 : State := .scan 10189951875 20224726016 241 2
private def z268 : Certificate := (decode 4096 (inflate 76 0xfc71fcbf997e976801d54c612dc1ffc62bd5e26cb93e6dcdc1eb9b2c5fbc9c0d25586f4e84ac27be4e0692354381c256154917daf59c1bc0662b08ec2bc555030f64b84927240d3382183d912de510c17903aac7b06)).1
private def s269 : State := .scan 10189951875 20224726016 181 2
private def z269 : Certificate := (decode 4096 (inflate 95 0x522a50d8fd637ac683d96d3148700c034260454198630a1e9d3472affe2c0e8cca72188662767bdb24c22b0b94c3a1b3c305ae1061abe060b3455a4aea18607b3d5d1994e4310cc4ecf7b64984561729d8d121eaad14aa0fc7f2fe65fa5da4ab2b29a7c3cae71a54581bf5)).1
private def s270 : State := .scan 10594850625 21023070464 223 2
private def z270 : Certificate := (decode 4096 (inflate 78 0x61e4e0772edee8cbd6fb062e11e9ac6a844b89b2e4f9b7323a04d5ebd44868ab117b8dc23f9f3055b8a1e81e0227f8e3f965733884190dd8fb5eb39e384ac2a922fb45419ebd34e6496a18baa06ac005a863aa55c4f7906)).1
private def s271 : State := .scan 10594850625 21023070464 161 2
private def z271 : Certificate := (decode 4096 (inflate 97 0x11f8454251778b41e7ac1a1303bd1a94694314398e00307f6ea1a0e6389cca72188662767bdb24c22b0b94c3a1b3c305ae1061abd260b34612ffe311f2fe65fa5da4ab2b7b96c4a7b4585cc986d58243cacd9a54506128f67aba3329c8621989d9ef6c806b1cd156b8ba81dab3b)).1
private def s272 : State := .scan 10999749375 21821414912 223 2
private def z272 : Certificate := (decode 4096 (inflate 83 0x48fb1f6bd673bbdb90b053caa98f34874c31e1acfcba5ca3d9eae8ccabe678c4179af7e942aab59b042bc555037420c5601fd39d48019ea12b09ef938003a1c0662b0aa48becc782ac23b0a8b45cf54eb60321ade80aac0116a795acd25)).1
private def s273 : State := .scan 12214445625 24216448256 193 2
private def z273 : Certificate := (decode 4096 (inflate 93 0x138b042bc5559b51a239ea45480c317540663095e83def1bac42d87f4e768f2403a1aaa0b801ed3000c6dbc6ab3608578aab3694e4f3696a55e76f1aacd8215e2aabd621062b6de47d88c80e19ab82c73b119018632704c1fe0186f8216315c303c62221e552c19f06)).1
private def s274 : State := .scan 67483125 133057408 193 3
private def z274 : Certificate := (decode 4096 (inflate 139 0x434070dad592e3708fe7cc156b5b0dab9b5352801228a4561b1bfc71e79b1a241a370aad592e3708fe7cc6d5be95b6f23ec465eb044072e961eb12b2e79661b560458a036edb25c1b00011685c2a4123ec464070c6f2aa12c39942a4123ec465eb6f2b6de47241bc0d57130303e212e305993caa82ac3430a9048e483063066ff055856a9018a79580618a7a18f67aa72c2d507856c4aa6f812032304)).1
private def s275 : State := .scan 67483125 133057408 151 3
private def z275 : Certificate := (decode 4096 (inflate 100 0x925640cf5811c05f4d85ccbbc308530c0712860300d63c0188fedd4303038fe8c2b00ef5405eb39ddedfb611f2b746ae70d8a8624d5994d0f4d3456bce9940995eb39ddedfb611f2b746ae6061bd8a68b127bde3600f2703b976f7465eb7d831a43eee609fa9cb08a8019ed52b00cfb37)).1
private def s276 : State := .scan 67483125 133057408 103 3
private def z276 : Certificate := (decode 4096 (inflate 182 0x28fad9e2d06f0f06e3c3c97c5692b633f68070c9054831fea4c15be1fe9182530e86cf0c03018eaa0ab263d32b72acadee5b129ed16173261f5e0c5e41d28010783cb6b10aafcda1920a969e12ba03d30611dfd706a128bbc5a0ec0fac198fa28b81cfcaa82c259b9dc6800de1e841bc02bc8a4b6253da2c2e65de18429860389431eb4483169474a006cf7b64984561729874367860b5c20c357060f6fb06500fddd3988e7a915286c7eb1bd6341ecb698a4380601a13022b43a3cd19cbff8c540c7e80cc5d99d3c6b1bf44)).1
private def s277 : State := .scan 7675813125 15216929024 193 2
private def z277 : Certificate := (decode 4096 (inflate 86 0x77ef2703b976890cedbd44468a175885b0fe9ced1e48074982c2572dff8862291586c6ff1c7f2b183d0584ab46ef78dc2ab564b8dc23f9f304681966831620f0a8dfe019b180410c171b847c03cf82ab2e7a8847d4c030898c29e568453d7b7d)).1
private def s278 : State := .scan 7675813125 15216929024 151 2
private def z278 : Certificate := (decode 4096 (inflate 107 0x4a22d76f7466dd95846e18d50004466c0300d5e2508a44a8610b8b564074380c2668e15fb75060c9c66aedee8cdbb2b08dc31aa00088cd80601abc4a114807c024b0f2b2969528855e3f32fd2ed25595bdcb6253da2c2e651effc121e5873d362b608578aab36a34473d48a94363f58f1cd15668ba80cfb37)).1
private def s279 : State := .scan 10199368125 20152149248 103 2
private def z279 : Certificate := (decode 4096 (inflate 106 0x18d36a34473d48a94363f58deb1a0f65b4c521c0300d0981158bcce4b0f78e8b208096dee7512e26cb93e6f1c1612f3ce9e358c6acd7c0d96904c25b7ea083e01066652a0f1c85862830dad592e333831d47ebb8fce2be06cb482612d0618dab7d4341e1bb88dceab1668220244c00057cdf10404cd7b7d)).1
private def s280 : State := .scan 105148125 205634176 103 3
private def z280 : Certificate := (decode 4096 (inflate 138 0x66de3c00ea339636de3559b042a2d17d3c255c977b99d1e781e0c22b298dd4672c6dbc6863aa98b0b3b2c83c721618a0c36b5641bc6262ab8fce2be06cb482513392a1a0f0ddc46e747aa72c031770c1be045831805db7f98c6801111bc0d667801b0c3d01558c00c787ba01811a83c7217339da021d38af87ac4ac9847018636ac0b08c14f37ac4abb0c781833b6a019e555e954b1e12db54df3b)).1
private def s281 : State := .scan 114564375 223778368 97 3
private def z281 : Certificate := (decode 4096 (inflate 171 0x18f164b8dc23f9f3055bf75c0301833aa82c256c0f7b99d78f09c57c0d96904c25b7ea083e010666529e2ef03d5e0f14914f6a70bde494c10cfeee2373af0dbcad6e8b5ce6b0e99956090e0344eefa755c4c629e554c58e86979e0c0c60f51d58c6c6800c7078a48a7b5385c2a41230f46262ac13bdcce8f3c0f30dfddc52cdf6f30433fbb8d8c10ad6e8b5cc1f3bc24778663c418066dbc4410ac0c1844b7f024db003d63558c00c787ba01811a83ead57e7e816018f52cbaa06b3d48f4df3b)).1
private def s282 : State := .scan 1569375 3024032 89 4
private def z282 : Certificate := (decode 4096 (inflate 107 0xc1bcd2ce862d8188a37a02ab83b7a8eb0900c23e18a1c0560c1e7c0e720f2db5604660343666557052a2c001864cb3aa661822231bfab5dedd4db00306780b5bd28019b1d78068530c7b3733a3e52f6db1581830a7999e00f2a96500336b3d62058d0031ea5bc4160c7d0330c0de595e00daa56305993d66)).1
private def s283 : State := .scan 1569375 3024032 59 4
private def z283 : Certificate := (decode 4096 (inflate 187 0x1bc0c1b67955b94a183c5c283033cfae7a1faee4c1b9c8f274015e61dbd055c2fcec188b00d870d0db1d1e0c3d4156122006a5e07b64d3286c31ecde1d29f09587b7f603dd54de98accf033630c03c78d639deb023e9f9d9876f061860170a0c300d73d397e3f3b1807837434bcf060959ea9cb3018f0fe561e45806c386cce6e596fc0d58f14780c1e0d70a30601e0c451bd4e5594fc003619e386074342c6e9e82b303f1863a018037434be26181bc055661ed4acf6d5a243a180685efe005807bb9870d0db7ac5390187954dea3ab18fd7)).1
private def s284 : State := .scan 1569375 3024032 41 4
private def z284 : Certificate := (decode 4096 (inflate 138 0x218c3619e386074342e426fe815d274d0c19d54bf0fb75060cc0c15f1e95ebbc3d87968181ae3619e0180b7ad10b2ef7733c7f0250d359f8c888022d4f2d33ddd110606fb23d8815c274d9100353ba618f66f0e94d87fe603c64cb143619ea62af6f9d8c0c75e5ca4c78304af16e14f51d6ebf3b0601f07eceb7794466d364400d4ee9861ea3ab2740143a3c196640b853caa560796f0198b30fb00)).1
private def s285 : State := .scan 5396473125 10744385696 463 2
private def z285 : Certificate := (decode 4096 (inflate 96 0x60697692acadee5b129ed16173261b57a983035da8154e0d4251778b41e7ac143aaa0bcdda9823f58deb1a0f65b48c502ea80c258000cadee5b129ed14186fbe98261c18dd746193929620f21a84a2ef16a7c10c1308ac2e53b18215add23006ae38006f40560c603af66f06)).1
private def s286 : State := .scan 5396473125 10744385696 373 2
private def z286 : Certificate := (decode 4096 (inflate 103 0xc3e56e8d5ce1b150c49ab329b437a0bcd10dd679c6604a261c18dd7614c6967fa6d19a1aaa63096bafdba869b4abf5c1a84a2ef1683cf5834260478df0f2e2de9b0891756651483c1e5b588557e6d0c9054831173d4d1a2bf6ea0e0f0d60697692acadee5b129ed1617326019e313184b0cfb6f)).1
private def s287 : State := .scan 7812804375 15484555856 163 2
private def z287 : Certificate := (decode 4096 (inflate 99 0x71fcbf997e97692acadee5b129e861bd629a3147edd4341cc7d8fb5eb39ddeded4c61e80cc700d0ba80e46009d56216c3fa73b463dcd968deee6056ef73a8971365c9034ce6f062b516b10b61fd21145030f60c6085556b360181be0858bf50402eab15b181701ecdd00c01eaf60106)).1
private def s288 : State := .scan 8296070625 16432589888 163 2
private def z288 : Certificate := (decode 4096 (inflate 97 0x1360052e51ecf574665390c43312c61ec03a85943d362a0c984b6fde4e06918f05c03b6980cae4522b0d8dfe38f3c30a057b3b831b97ebb85802373aac42d87f4845140c3d81419001861c36b564b8dc23f131bf36f3b78d5666a6143e99593090cac0f038e07954b061b557b7d)).1
private def s289 : State := .scan 80544375 158005672 127 3
private def z289 : Certificate := (decode 4096 (inflate 191 0x19d1e781e180c12383c7acfcba5ca21ac140a3e6f066952a1a0c9ac3af73a8971364c699c420c605faec01229ed4e170a9048fb119b3418b2cf774468123004f645148ac36360607df4c13a004f645148ac34c3cfd32ae16008dce8029ea3ac0070c95e0561221baf6012533a61ee8060433fbb88dceab10b61e0662b0a844eef2383c7b2325c2474c70b0c44a2237a72ae3e18034b1eb02430c03cdea72b0011594c6ea339958f6df0e0344eef23a1d8a3cc600a07555f0f3d68858b40323751619ea8eac0342e6655c1b0dab022b56831bf2b53cdf3b)).1
private def s290 : State := .scan 80544375 158005672 101 3
private def z290 : Certificate := (decode 4096 (inflate 108 0x898c03c188a37a8eb25f9d8c790400c21564984561729874367860b5c20c3578b8c26c0095c8fb160890622e30c9c1a1e56483fd763c3db05c728f67aba3329c8621989d9ef6c9308ad0e313455912eb07e1c7f3e60ab7eeb9d5994520f07df9561e5b23d35fb3b305b21c187ac08ccf003a1a870156300fb10)).1
private def s291 : State := .scan 80544375 158005672 67 3
private def z291 : Certificate := (decode 4096 (inflate 178 0xf7396f464181b63a19e15467958c4ff5dc1e180c0369d565e3fb750c001830684c0ef46a51a50c59a4a56723fd776e99778610a6180e250c7ac18b413a54363b3a035ba357386c543126acca60f2fc8e6cacd07faec5f88832ea94f747cdb16e15ec40b20f773303c188a6ecf2ea81ab9dedd4c065c10761fd2e00097c7a1c0607c020c7d17ec18ebc0f42bbbdbf6c23e56e8d5ce1b150c49ab32983cbe3512a4cc668ae25d3329e6dcc8e815ee33025130e0c6ebb0a634b3fd6382cd15eb3a61fac4b65f9d8fb02)).1
private def s292 : State := .scan 5261608125 10281141794 61 3
private def z292 : Certificate := (decode 4096 (inflate 117 0xc06b8d8e860606fb20c37cecd83f5d8181f07eceb614de019e3ff0456d358d3c0dce624c01bc055ee77bc3a5230874e187338115cc74d9e4ae467aa3e561ade81ac22a3d5ec0209849147e531b07c08ae53a6ea6510a95860df444043a70de81ab260de80ac18ff7d041fbcc31ec00c01833aa956014f2ac19b6435f83cad752cdab6f)).1
private def s293 : State := .scan 7655461875 15139816208 127 2
private def z293 : Certificate := (decode 4096 (inflate 102 0x61e4e0772edee8cbd6fb063487ddccff79e18139636de3559b042bc4c14f51f00d5a6486a70b8548247d8fb31e8f0974e7406180365a413096dfbc91ca1c6212b02fb750d0786ee2373aac42d8729cb37955098f6e2373aac42ebef5b7962cb35875ec6f62558022d0bde442370a9995acd25)).1
private def s294 : State := .scan 114260625 222644356 97 3
private def z294 : Certificate := (decode 4096 (inflate 138 0x28f330c53d078e42c314186d6ac83147df4ac13a6981876376674de01e7af83edd4c00c787b60bbc3d3c95c8c00ded32b00cf52ca3cf03cc33051baa58030676d4033caabd8218061b12a9651eee9c80e71ab61c376c661842d8f0156a1fc0f00c47292e0ce98018f177f58f0308aca4c3cf82ab07a66c63c061b180203625530bb5d54e8d002223781accf0001864cb37f5630032e36f53cdf02)).1
private def s295 : State := .scan 125499375 244190584 97 3
private def z295 : Certificate := (decode 4096 (inflate 116 0x1ce22b438c2f03edd4c31d781edd446171618502871882ae03edd41c1e38061ec08de7e7637a590b1bc6156dbf00019fef3dc5419b643ab18ebc031ee93035603275130c0de06ab3dbde971f0c50e02b060f3e06b30c54a39815596fc0f09642c6f03558c00c78d637a0e6f9b99d1e783d51e35e70f46158de00031ea5bb699807d7)).1
private def s296 : State := .scan 1873125 3591038 67 4
private def z296 : Certificate := (decode 4096 (inflate 125 0xc7ba3e486f2c0bddcc301cccda3f5de827115063d604701faee0fde6f2a9580f2b53e089801b789eee61c64337f5791def4b8fd1a34f58160e28cf37c11307d88165de1ea8c8061128a592673b434bc0c7a56ea96120180f6005bc426001201844a28dea3aac186140baa02ab83b3cabff4c4a65c378c2c18cf52b18e25d02b1bc7aea559e9583d5e999eb02)).1
private def s297 : State := .scan 1873125 3591038 59 4
private def z297 : Certificate := (decode 4096 (inflate 202 0x618601e0c12bc5b85060679b56087d3f3b036c33c70c0e86858df1f08378053cde98bf298639341ebe06b31759eee9c800c728854ae467aa73a33a18b8c6a933d67954ac031e95bd705564eb15a9ca42f7f3b2b00e9ba9940ceda569658d61eb5833e0858e1caa563d5ec417b042caf030c0635663b2b0c6d8ac7e7faec786031c1e290e0180684c08a8330d2eacce187f4b80025f1e874fe220c83c4ae94380c2668cf0fbdccebc780bdab0274ec376060f06e72031e9709eee61ce210de80cf5bcaa583da9f042b1807837434bc0708d8c00aec3a6ea40dd033c156607d52ac3e55)).1
private def s298 : State := .scan 3659326875 7164309812 73 3
private def z298 : Certificate := (decode 4096 (inflate 111 0x41fb21e9e37806783180edb04300fd772606b8518300f06229913f2fd76000c7fd954a86474c70b99c40c1161853e4b0e860f2752c00a05d5015a17fe3229e8f604dca54323a6385e05601818a3caa58318f64b4b8fca70dfd6301e9caca945244c7b146a0e06f1aac7b3b435fa4c6300f3e071a1ec00b112a796f1104)).1
private def s299 : State := .scan 5191138125 10095163826 67 3
private def z299 : Certificate := (decode 4096 (inflate 139 0x30e0e7837e821bb88dcebc3044e52a7401abc1e29229ed4ecd044043a715f034b1eb042c0c22a00913006f038f3180f015831b03315d0fcec1886470029e552acdbda9ec8a28cf9b95d974d914aa230b8b5ce6b0ea4c155e477bc3a5386feb18028175415613c95c8c00deb12ae4c675baaa62ab9345e751384456531b01d27ee3b7bd2e3f468d3d6058318a1ec4b0900c23f2937c421d338121b7937)).1
private def s300 : State := .scan 85100625 162825223 43 4
private def z300 : Certificate := (decode 4096 (inflate 122 0x2278b4603c0788342fd76063c0c22a7806b85180f1ececcc3f5d8f1fb1059bb99e3171b187cac03498311c85862830df5fdc33da88c2e2d739ac383143d32ade34ce1caa57829c57c0d668243a530733c055935a79835705586264030895d20e6782ab22c009d07a03ab55c1ed9eb5bc616f0355c5f8d16f3ce1bd629ce05870d60dfd57815648dab37)).1
private def s301 : State := .scan 4808716875 9384705308 73 3
private def z301 : Certificate := (decode 4096 (inflate 127 0x1e0dfa0786a5e018c9b6a940603aa956e5ed305028c8a1be20671faee3e180f406bf6398aad67d288dd860c1e7c05665f6ea1a5f86feb180281755395cc77bc3a5386feb180f4e5654a292263d8b2b0d633d6050e030051b7f6f699593ac5062f514913006ff730f6a5719a844c628fa215a59078e030df372c41ee9338860deb04a5c7e5307ff980f4b781c477904)).1
private def s302 : State := .scan 6114841875 11904479972 67 3
private def z302 : Certificate := (decode 4096 (inflate 134 0x216c3619e0c78a6f3cf3a188a30e271437c09994a83c721733811d47ebbb7458603d9b9a47ebbb40323749564a326bd2ac94ac277730ea47837e822777d3ab4cef7874a70dfd6301e9caca945244c07ad10c10a95c8c3d4788d0031ff300cdb7889296061fc96c98c7138a1be085661d364400d4e5217bf8243a5307ff980f4b7a72ae0f6c0c5d20e67a3ab274014f37ac5390796dab3b)).1
private def s303 : State := .scan 7577701875 14723633804 67 3
private def z303 : Certificate := (decode 4096 (inflate 129 0x1b8d0307830634ccc2bf5de82792b91801bd625f87dba8685c861d3861cce6e589318e27bf9b982152b0c1be058460a79bcaa98aac86f7c28300d24d8c40b42f7730e715f0301e8eab74d30c78a31c4e111594c6c1e55821681eee61ce2111594ec66e569641f571e60a36feab061ea631a06467cf38bd6fe08566bbba720386cce006147cdd0da083b1e02b78c2c18db6)).1
private def s304 : State := .scan 8896888125 17530313504 73 2
private def z304 : Certificate := (decode 4096 (inflate 114 0xc12eacce187f4b80025f1e874fe220c83c4a29649c476a7070c3d64b0f2cbce95af60302373aac42d87f4e733e8906352fd763c31c8c013d914522b0d8dfe0186f81419794ad61ec93e9400c3908f1e06229229ed4e163780cc5d19d0601a9e90a530181932b1bc0e8cc3c56531b07cecb030874e187338115addbf8860deb25)).1
private def s305 : State := .scan 132789375 257798728 89 3
private def z305 : Certificate := (decode 4096 (inflate 108 0x9642e5a06f5d1d66bf3b062590b9681bd76258afcec18b6062e966c1ed8b28140a3061128a59267442ba5ddccc33af1e01e3c6b1bd6137c10c16c874a4df372b1bc010c95e9d660033a3ec6cfd3c70192c85cb43d4e5848800cf2aaf62066184b861a9db26d811218a3e0498019ec7baac8999e00f2a9657b10)).1
private def s306 : State := .scan 132789375 257798728 73 3
private def z306 : Certificate := (decode 4096 (inflate 118 0xc6cf0f01b1680914f6a70b85482471f6adf4ac53a69853cab04fa518f173a3e715f0365a413096e0662cccec2e35495c87dba9b8eb1a0e6f8815887b00019d1e781eb8d8e8683c72174982c73c30033631e28f03066feabf3f40b143d5c1562e0acc72510a636d8f03f5d83061a9ca030df3b5ed364400d4c2987a755c1fb27a82acc3f00)).1
private def s307 : State := .scan 145850625 282746992 83 3
private def z307 : Certificate := (decode 4096 (inflate 104 0x604b2172d037aec4b15f9dae12c85cb40deba72c97e760c5b0303147c00cf6266003872c85cb40deba72bc5edd4368061a98537a9cac8b003786f9ba621122a9766886619b78f00f1e7228eb0970c323102b1bc001833c0556301ec40c11600445eb02436f0ac63894d5eb104db00f4abf1ab35d02)).1
private def s308 : State := .scan 2176875 4158044 67 4
private def z308 : Certificate := (decode 4096 (inflate 190 0xce8c3c00e461e80ab4cfe09641e39a76e674c0633c0f5c6c74f0f0311c8586225117ac94bc0f774568d1ad3ab00fe01ba7b18f7c79e275138a7fe08567bbb9810ea346b6c673f3b1bc00187f4c6d59b965003363af03dcc618f66e60f1b30f6c177d8e0aac3cd3cb2e30f5762de79c456874e55a2def0e860327401e7d1d591600bb5d54766000c7a0186a5eb4487430183037c08b1c30f40d9907e1f86206619b78f00fa4aae25d02b1bc06d53353cac03865997a66181850eaa558dd3d4f5ec40ac3c0347cf4b75537954ab18785d4b7552cc7b10)).1
private def s309 : State := .scan 50625 94501 59 5
private def z309 : Certificate := (decode 4096 (inflate 121 0x12c01e0a715f034b2cd042b10e9b89915b21d2937ced0da0184834eab0618502eab12b36a63d00c32337436806f1858319eb023030c3d185806265161830f110e999be0483a1aa95830de16eda661819d18788bc5a5f339ba626b4bc0aac60336f1edbcaa5606326986f33e04638f3da9e5947d2558f14783cb29e552b6fec14f0c5cebd2ae4d7a55)).1
private def s310 : State := .scan 50625 94501 47 5
private def z310 : Certificate := (decode 4096 (inflate 149 0xc7479e22f0af3ce2f574a7c10b0df5dd4fcf388a833ea592faef410763c0566d5a216061fc910f601935ec430732181bcacf52de20b3aa66061e153b9cd61c18a1d39bd9d9e4b2172d9318e27bf80410e67e760c2d90ea346a0ede55415d54ce1caa5749567d7090ed443331b1822969b201844a29643d53a721e6f589572683b79567a56baa071ec4c8ad90e0c6db09229abd62058318f604569e1eb56ab8b8c6feb780aac634f)).1
private def s311 : State := .scan 50625 94501 37 5
private def z311 : Certificate := (decode 4096 (inflate 244 0xf065de1e3dc68190d0db1d07071ba0244c782abc0ef730a3e0fd90f4f1bc033c18ec70577533872a95e1e1c067806d9f04c1c51871a8381bc6ab1ec09010e031ee92ab890de033155b5dba9b6f0f5c6c7405ab99110f060300d700dd07073c1be815e8506d81ad9406d8e808a861e2e14603c7b44879a13eee663fcaa5717aec78187a3fcaa990fbaa02c307bd8de0c3c6b0f1c303a1a1637c7c20de015e0c502ef2ac94ac977733dbf882ca0c3c33619e386074342c6f8f841850c301ec01f94a0342ec6ab0664e4a6e3f3b0bf6d4c0c5183030b857916000c3a05f17bb9870d867f58c07a3ab44fd2867f58c3d9b95add161bc0d5768066c6009e554c5b1e91faa998606787daa9f3f2a960fd80158fa55)).1
private def s312 : State := .scan 50625 94501 23 5
private def z312 : Certificate := (decode 4096 (inflate 175 0x1d1ae7c78c1e1a9dd4441ae782bda9837434bcf06095e2dc2830353e08693f3b1f2fd8815d1ebb18bbc3c300db1d1f071ba01bd4981aac43e971be954b30c3cd9ed1a6c566710330f32f8d001bc3c0c18185c3426f00e10c143a19e13d7830222015e005c71ec8957366d4fbb99fef3c4540cf170af26cc33c182c35b07878183030b8684de01c223b2094bd6208c1fbb9876eecc08bc43a55ce7fbdb20f6765901d2b6a608fd636c580006286aa56001bcaa59b56050f2ebbddccbfa9b8fcec3f2a98f6d)).1
private def s313 : State := .scan 2628703125 5142434176 103 3
private def z313 : Certificate := (decode 4096 (inflate 117 0x10d6065a412899cdcf4bf5dc1f2b0ddc46e74014f699649ff8c56531ba8ce6574982ab84fd2854ae46009ec8a29ab82c468123004f64437a72b00d0b0c5074eab85805d4abe8497076c0c5c635078e42c3006999560880874e2be067ad10b1078a48981b6c2474c743552b1eb44c1dc618c1e7c0558063d2b0676d2b000ceaa67954df3b)).1
private def s314 : State := .scan 2864109375 5596178368 97 3
private def z314 : Certificate := (decode 4096 (inflate 140 0x6b85183001c2c314186c2327047e52a751f9318e277791c1fb325330fd760088c2e2d739ac3831438c415615089dde470761e22088683c3771b19b958072301b7a03315848060039c57c0d96d4d8feea9ed4ae335089dde470761b56de589318e277791c1dbda6564c2390b0c01a673bc2474c70b99c40c13a0f2a96f1882ab22c009d006af07ba6d9010e030de30b0f5ac19f37c24ac02ea6f2ac7b3b)).1
private def s315 : State := .scan 39234375 75624032 67 4
private def z315 : Certificate := (decode 4096 (inflate 125 0xc78a0d870d0db1d1f071ba01bc18603c0067a7be768a7bc0cc5ad4c18474dfa083ce80d3388179deee61c36470b0c5061beba72dd3ff10c57c0d96d49ea0aad33f48311c85862830d9995608b4a54298116b9cd61d339da0244c0f3d8d5603d5cc5560c7ec08cf27060fa02ab9341ed818ba61983cfb12c35206e819ec4ac8b001eabd8860e2c0f8016dab02)).1
private def s316 : State := .scan 2013609375 3951355672 127 3
private def z316 : Certificate := (decode 4096 (inflate 138 0x23e188bc5a17bc88158d74d064d61d29db16c5eee604f6a70b1bd895645ed474c70b0c44a2237a72ae3e180365b2337c1b03cf635580dbd3161ce2611c858622511f1fdd134c83c52453da9d0d550588d0246009eb7a8eab8f8600c078c2ae163d5ececb11f9c57c0d966f7ded00c8d80c06d5811620ec01bc05583140bbe76808a802453d1ecdd012001d26be1edb15ab41818a06feacdfc00df3b)).1
private def s317 : State := .scan 2856515625 5567819356 67 3
private def z317 : Certificate := (decode 4096 (inflate 155 0x183c1b9c8f2751f86d6ac9bfa2168deee9ec8a2915869879f4e5635fa430a9c2e152091d8e0af9ced6a2d739ac3af637d33db3a03868326b0e94fd63600a9c2f79022b000c707ecc40ad453dd279acf6ea79e18961ce2be06cb482612d0618edb252b94e9b228fd1a35078e42c300699dbcb00f7730e71088aca4df372c498c749558053cab063d609838b002751384456531b07c02098495c64337f55f9fa058a1b7a9cac8b002740f8016dab3b)).1
private def s318 : State := .scan 46828125 89803538 43 4
private def z318 : Certificate := (decode 4096 (inflate 146 0x2267b60a35c1e3559b7d2ef0f42002e1418601ae363a18181b8e42c0cf57752a3e18a1aa956cda670c32edd54c562bf3b5c00e86858df1f0837e58337f5b37dba8618002732bd3bd73a0031c1dbd01584886ebd83158aeee9c87d55055c9f5b2e17631d187d2c0cdbd3c91c4e111594c6ea339633d64a5741d364400d4e50186f9da1afc31752ac7b3b436820f1c946f205838a37b6d836181e9ccf847f18cf52db54df3b)).1
private def s319 : State := .scan 3319734375 6446948728 67 3
private def z319 : Certificate := (decode 4096 (inflate 150 0x19f87fe31b6f1aaccd4c2878c7dc9bda0c5061b5ab25c6e166929917ebbd0062f514914f6a70bde494b88f7730e71088aca636033d539613c95c8c06d5a22022b298de9d570719b6edb252b1e18e86064da46009ec8a291586c6e7f5fc9c18e63f5d830611594c6ea339636de3431d54c5859d0c5b03174c37f58de180413092b8cd4302ac9ad3cc1bc37dbcb030fe48aa51c946f27783b6060628f801be0486d0031ea5bc416dab02)).1
private def s320 : State := .scan 1265625 2363251 43 5
private def z320 : Certificate := (decode 4096 (inflate 108 0x6064d30067baa9661e18bd4c0cfa944e111594c6ea33995d8e62b60fb750d38bd452453d060de62e0ce862d818ba41ccf47564e8029e6f2abef2683db21c18a1d1d61220f461612018525bd03566d4c12201d25560cc995832edd52c363374031d54ac61b651f08606d37e55c23795baa586c600863dd8d6788)).1
private def s321 : State := .scan 1265625 2363251 31 5
private def z321 : Certificate := (decode 4096 (inflate 130 0x2e36f06e723c9d00579878a8f8574d918795685a618c1e559295dceee6786d8e86060f06037558b699c3953057806783180e81755895c277bc3a5361303057806783180f4e5603e0e374037830c07ad10c10a6f00cf06301b566f0e03005783147c4100c1e7ac18c3d831e0fcec7983ccc3d72bea06c7419e1e6d52b1bd76337a98031e357a7ced0830b857a5533c619b4f)).1
private def s322 : State := .power 81 121 5 2 5
private def z322 : Certificate := (decode 4096 (inflate 127 0x5cebd7535cec675e3c5de063c183772dc0b95ef0e0307830c780ac030c7552b754b08a81802bcb1b0c1e56a798060f5c9af6208683818f67a56ba96f626b9d8cebc78af215bb1ba3e045747aec606f0f1ee23171ba7954ab893d57b372cb7e02d73b19d02e1418601ae363d1d569bf03c5f4ad3b998183c9086fb3267837830060f062643740dff0002ba9f4e6bb)).1
private def s323 : State := .scan 196528275 388843664 271 3
private def z323 : Certificate := (decode 4096 (inflate 109 0xc0b847f3e63c441171a2a0002972886b0502bd80410b18ae1c7e2637b144764c699c0b09246359900186f2a95aeaa72ae4860a9ecad437d32ae49a08545b6d846042030c3d3aaf1430a79807a56facb8c0038641c19b19b95a1128030de06abc50c29e6176baac4b0aa474606f884b9ef1858475ef01560c07b3b)).1
private def s324 : State := .scan 196528275 388843664 223 3
private def z324 : Certificate := (decode 4096 (inflate 121 0x1221ba022b261833e00567cd2a510ad8c40ac39a50c3043d8815d334a9fc2bc5919d9784f4d604228b2899d10aef1a50c001690c3d604560018e0e187ac090122de418ad458fca34315064ce6e5614d2a0fc7060c0df3b2c89e9ac08578b23043027ddd1e01c320f5b0187a0b11d95a862eab12af1430a2bd6206086e46005601866ff3158569bf44)).1
private def s325 : State := .scan 196528275 388843664 163 3
private def z325 : Certificate := (decode 4096 (inflate 141 0x39cb7a320c0db1d0cf00c03c1ae140732f3611bc0f0055ed469e0c603a05c28c181beb00d71b0cf00c03a19e0c0c3d141e601bab016fd6db568906378fd771f0c0780e861830579301ba3c1ae018078376cf5b017edd938329e674fbbad319a798dbd62e6c500e861830579301ba057ae9d103060cf2ab4745240c6087b025368ad1947ac08b6a7a6b02bb0a306468880a28187b02305e43ccf8141903f5)).1
private def s326 : State := .scan 215858925 426473696 241 3
private def z326 : Certificate := (decode 4096 (inflate 121 0x10aaad66c10a8b45cf5315806389b2b50c75505584f7c9690c59a0856a8861872a8e0326744430323f13181be8886004a763002b000c7635bcc5615a605c6e11f898c3ff04c2062c10a8b3d60858c570e3e0f8115a1006a1c055830a4c0d5806ec4640618c9c1100c086b00303781c44076dc26db073f8b00f110e00dfd58317540d601801b59eb04)).1
private def s327 : State := .scan 215858925 426473696 211 3
private def z327 : Certificate := (decode 4096 (inflate 144 0xfb5eb383143cc5644f7bc6e15708fe7cc156180c6ff31558a2ebb791f63ed7a0c1be0c58bf793803d804965c60a9ecb934f92a01810d604228a061ec110c0c8fe7cc6d5a260e5579a1c0d815b01e05590d67c020c6086c6831c4d972625338332345588bdc6e11fcf982354380cc56018e26cb934f92e0ff1c7a1c620aac9fc5b656a18baa9cac8541eb603a4c0d5830004701933882028b662c030cf09584886fd7)).1
private def s328 : State := .scan 215858925 426473696 181 3
private def z328 : Certificate := (decode 4096 (inflate 168 0x19e0c60360035d67abad14319cba6d8e05f7747af5c7f2eae0ac91ffc79d480187a31055813def0e95702bc7a98b387ff16043581cea46060aac8541f8f3cd8dbd0c0094c3a320c181be7658cf9823543b15a41e561ebaa9dcd0342e1711b32d7452abc4ac31b62b81695168bc3a33e595d27ee54baedec10af15540d4f9295d234afc71e786140af601252b0469573d473a903dbea01810d60739bda65847615e2c89560984925aa14deb1302b6030f40d61450799ec509583180fd7)).1
private def s329 : State := .scan 215858925 426473696 157 3
private def z329 : Certificate := (decode 4096 (inflate 147 0x3057806783180e8170a30606fac035c6c301cccca5f774780d1790cce04bed16820f829ad0ec4ab3a5d7437a861be087a4fbbad203890cf1058890ceda56060c0cf1882e00534c838dd00de0c301e03c8b035c10a8ecae67006ce88075d030de06be17bdcc286f30de8eae05d30192a605ea18636acecdc9f7730f437a8618dab043527ddd6c067b24c30679560860f649860cf82162b72a88d98b1121bc056fa6e6c29bf10)).1
private def s330 : State := .scan 32188754025 63920881024 271 2
private def z330 : Certificate := (decode 4096 (inflate 81 0x151a5ca3d9eae8c335780045d65553d9727cc3147c420c760fbbad8c0b847f3e60ab7143d1884ac2a922fb5eb39747adf708c0e768c0d6692e1249c98906287a65600393120c53e0860bcc7e0e1833c0d56008881a671041c1deb7d)).1
private def s331 : State := .scan 39689046225 78671853568 163 2
private def z331 : Certificate := (decode 4096 (inflate 101 0xc0bd673bbdbde418ac19a542ad94b947b3d5d1994e667448315c234a86ecd8db78d566c10af15566d2931b57366d5faec011685c2a4123ec7daf50c31b5677068dc2ab564b8dc23f9f30644ab063042aab59b042b7e558215807f40c0de9caba00029606a1d89615463066ff117a9be2106)).1
private def s332 : State := .scan 312512175 614623856 157 3
private def z332 : Certificate := (decode 4096 (inflate 136 0x9d56216c3fa73b46067ae6cbc6f7744680009cb1b6f1aacd8215168be9f0025a60323600a9c2e152091c9060c60cdfe62c0addee75128f53e085831c1e612d061be6e58061ea631e8a8600d96904c25b7ef2472871884ac0bff1913000139636de35591edbcc10d904c25a0c37cecad45ac598b00c7adbd0d0786ece830d841be88560018e0ec033c0e72c1752de9cab89c50006f2b53cdf3b)).1
private def s333 : State := .scan 312512175 614623856 127 3
private def z333 : Certificate := (decode 4096 (inflate 100 0xd4c2e239ea44d4337ffbaaaea03ee5dac731602fdba87d52ae0f1e0c4b6fde4e07703da684ab8074c984b6fde4e0692340ca1aaa0b802ef6a3b1b9d56216c3fa7399f44831a97ebb89c532d20984b6fd4100baa03315800e18c6dbc6ab33530a7a62c39942a41230f51d5758a4cc58fd7)).1
private def s334 : State := .scan 42144038775 83488497664 163 2
private def z334 : Certificate := (decode 4096 (inflate 94 0xc153d9727cdb991d00074382c25708f7bc3a613a8971365c9f36e431ffcd95d774d0c43af73a8971365c989062874e84ae1bedd430c0015c8a4561b1bfc71e8703e680245148ac3637f8ad9eb015b004561b1bdf032676f2c41e151b9fb7a06ac9c0f620860f2b1eb7d)).1
private def s335 : State := .scan 331842825 652253888 157 3
private def z335 : Certificate := (decode 4096 (inflate 143 0x54672c6dbc6ab3608545a2fa784ab92ef78701a277791c1e3d67e5d2c3d01e681a1618a0c36b564b8cccab25c1b000139636de35e382ac0070c6346687035645a81d02de2208808a802453da9c2e152091c9060c699c18b1079ed4e170a9048c3d18fbc2c011b9d561eb44304375381565e43cabb1c15590a604e8013d914519f3bc1b0001396307a06ac004886f015bd1d58068580236378c301ef03af83cdf3b)).1
private def s336 : State := .scan 331842825 652253888 127 3
private def z336 : Certificate := (decode 4096 (inflate 121 0x13a92727cdb991d026b668315c534a9fc7793e6dcc8e8003a1d1f9ae3a61fa06b0904da18c6dbc6ab3608578aaa061ecee0c615faec015c8a4561b1bfc71c183033d8a12b52fb750d0731c2c314186d6ac971b847c1f10831bc7ebb8f8600d96904c25b7ea083e0c58b2cd61d7b9d4498eaafb8022d0b85482467aa72c2d5071bc618067554c58fd7)).1
private def s337 : State := .scan 409165425 802774016 151 3
private def z337 : Certificate := (decode 4096 (inflate 98 0x24c6389dde47078f59d8cf5bebe295308e42c314186d698d43554c557680646ea339959ea0aac0342c3141d3aae1601752ac7b3b2b4abfbb88dce8029e8c41561150048a7b53a1d89571f0c01a58f581218601e6f589575889ddc306fa22024003a4d7c3db62b56831bf2b53cdf02)).1
private def s338 : State := .scan 3221775 6271672 71 4
private def z338 : Certificate := (decode 4096 (inflate 117 0x1110f4ce006c3f3b376060f58d56317019d1806dd4441ae08b0c2719abb3d608560ad2a5917fdd700cf59299d3eee9cb0f3e60ab7ec60c6f5c25f23ff8c540c3f84ae83edd4f3c180bf88158f0cf3c1803f1867c30070d0dbaa02b0904fe152b91801bd6288d02474967c40b1680664cad49586460056953053cde80ac18f0161b6dab6f)).1
private def s339 : State := .scan 3221775 6271672 61 4
private def z339 : Certificate := (decode 4096 (inflate 175 0x1879ae79b02263030b8e340c1e0c06ff74a5d43114619e2d06f0f06e3c3c1ba1806c7405ab9911b3418b66f773024437404540cf170af26d39b0d6c1e1ea1c079a377b995f5055d8fcec0d71b0d9e183c180c0378c2ac8575c680060c15e4c06e8f06b80601e0db0c02e3b4e1e1c0fa1d1e12e3ce86228c33c035c28c0780e72de8c83036c7433c2a9332d15e9ac018a1e02b317bde5dd50c3d6207f4fbb9810eaf69d7acfe95e63f070c19e06ab004440d338820c19ebd34258d9d0faaa0ab11f9d8fa55)).1
private def s340 : State := .scan 29703192075 58892140384 181 2
private def z340 : Certificate := (decode 4096 (inflate 94 0x2490af15566d4688e7a91528681e630959a3fa5161847e1b1bfc71fcbf91833edf063bafd76008a4561b1bfc71fcb2b0c3d736572dd36d5079d44b89b2e481833aac05622f71b847f3e6f92982e3708fc4c61ff82610316085459eb042c62b86078c444076d2c18edb06)).1
private def s341 : State := .scan 31540502925 62497781632 181 2
private def z341 : Certificate := (decode 4096 (inflate 88 0x31c4b89b2e4f9b7323a000e871882e018175a8c561b1bfc71fcb98c895736561dd37675c8a4561b1bfc71e78614f53a12cdce800c7078f59f974b947b00cf58841a370aad592e3708fc4c6f0198ac2b54894e5986d5a2203971bde40b073fd5b0edb25)).1
private def s342 : State := .scan 306218475 600940208 151 3
private def z342 : Certificate := (decode 4096 (inflate 108 0x307f7711b9d562175fb3494ac93a6d42277791c1e3d676359a4a56ad062be06cb6a4f5f78f8600d9660f3e8eac8a4b29e5603af4ab0440542277791c1e3d9192e123a6385862830d99c10c13a004f58d3381162ca0f2a965d562564c21bb8a59be765883cf4183781ab228f6db15ab41818a06feacdfc00df02)).1
private def s343 : State := .scan 306218475 600940208 107 3
private def z343 : Certificate := (decode 4096 (inflate 98 0x6deaa482246383c7acfcba5ca3d9ea6f53a12b72fb76851b9d56216c3fa739bd6284ac4bff1064d61d7b9d44b89b2b50de8f0978e76b418af81b2d20984b6fd4107c020c809054672c6dbc6ab3d092962cb35875ee740699c10c10d904a267022c18e0e06a7af60125870601bb6)).1
private def s344 : State := .scan 306218475 600940208 97 3
private def z344 : Certificate := (decode 4096 (inflate 100 0x9b30e1b0cfd4762b33b7aef4400634f3b7ed84063c709592bfa460bc7e65fa5da4abb337831c0beee88839fb0446ec18cf3601e0c12bc368fe7fa8eb7a9d09738ffe3e2aacda8d11cf522a50d8fd8e0b095714e980c8fe7cc156fdd73ab328a50e3105c00e2eb0833baa0aba5f9d8fa55)).1
private def s345 : State := .scan 4570425 8837356 97 4
private def z345 : Certificate := (decode 4096 (inflate 95 0x65c63d70a02a113bbc8e0f1eb3b187b7d5252a7401abc1e29229ed4c186fb79624c6389dde4743554172b0d6300502eab12aed00c8d83e2056a7c10b1c3954ae3350c0ab26b4f306f0cf4761ce1ea9ea733e1ac00342e42614f405600cf1ab07abd816118c0f9be0d9f00)).1
private def s346 : State := .scan 74925 142538 61 5
private def z346 : Certificate := (decode 4096 (inflate 105 0x11f1eb8d9e1e07f5d07260db64bebb06bbe0466e60c07bff4c3c1f5038ac9a86c33df5cb2bc3c1e998780cb8c792e85cb64c6389dde47438c7dc83da95c66a1131bd8a7b1599c00b107dfc00c28f8260ed8188a33ccf18560c0df3733a0e18038686f57ab61cce04568398eda595e1e5cc3c0796dab02)).1
private def s347 : State := .scan 3404025 6462973 43 5
private def z347 : Certificate := (decode 4096 (inflate 134 0x29eb0c381e0d70a30603d9b96c3ebb019e060c143a19e1223d51d56437be14183c1ba1a5e3d5ed10ad3c84740b65f5dd6f1184631e9567aa72cd8e83f39ed834c18474dfa079f5f09220f405591607ced0d2606b8518301ec421d0ca4ac18da7564ca740c07c00acf52c19d6f475601a4c0d70a306166c248ac6ab0619e8f1aa0435837f559e95baa58302231ff5ab5d4b78c2c36337)).1
private def s348 : State := .scan 25978913325 51491087296 181 2
private def z348 : Certificate := (decode 4096 (inflate 92 0xfc71fcbf997e97680fbec18ec1f7777ac971b847f3e60ab7eeb8067adbe0c600fbbabe0386d6ac971b847f3e60ab714f505c033699139d56216c3fa73a903da2418b06383cc25b7ef25a430f5832022bd5e20032304305c6e007b12ae8000a587a8eab921ec7b06)).1
private def s349 : State := .scan 355875525 695825504 103 3
private def z349 : Certificate := (decode 4096 (inflate 107 0x31ee86005de47078f59f974b94437578002f6a5786feee2373aac42d878198aec3ff1874e2be06cb48251339295add16b9cd61d297adbd0d0786ee23637b12ae3e180301e30ab859eedb254f4bc0d0b90c3a715f0f539613c95c8c3d4755c7e70c399c090c3d9be1396614f2a958067ae4cac036db54df3b)).1
private def s350 : State := .scan 355875525 695825504 89 3
private def z350 : Certificate := (decode 4096 (inflate 98 0xe86a79980c78bd673bbdbf6c23e56e8d59ba8576cd2b5c00ae4522b0d8dfe38f3c30a057b3b831755eee61c36192b918027b228a4561b1b9fb7b00a9a6542277791c1e3d67630f6faa4a54c2390b0c5061b5ab26fefa8683c37711b9d0053caa82c721600d8c013d0198ab1ef6d)).1
private def s351 : State := .scan 387744975 757221872 97 3
private def z351 : Certificate := (decode 4096 (inflate 145 0x1971c1e5b7ef2703b81e8c41612b76fb753cf06000e531ba8ce58db78d5666bb12ac18acd3a6ea6510a95c8c013d91451bd315654a29229ed4c19ff8215add16b9cd763042b568315f033d620580619e62ac78a79e0c0a9452453da9c2e152091e0662b70fb750d0b90c3a715f034b29f0430433fac600a05d54e564c2390b99cdf091de1ffcb37f82ab1e286004e803570659900614f2a958067a9be05838a33cdf3b)).1
private def s352 : State := .scan 5311575 10232728 67 4
private def z352 : Certificate := (decode 4096 (inflate 121 0x61769bdba9867805c28394ce33576f7466dcc033d8a12bb17f4a64c3aefcff5c199c0336aed167cc156fdd73ab328a41e0f2d07c03a8ead141c76f5821b4fcec3c1e326b9d803f1080633d4f27e764c86eab06bbe046618b8060f06f405660173aa958c37540562e1758c5c067463c50c009d44e10cf9be12567b6acdcb1c30f4619e06de16dab02)).1
private def s353 : State := .scan 5834025 11222992 73 4
private def z353 : Certificate := (decode 4096 (inflate 120 0x18b8060f3b69651e031e182453da9c2e152091f623366831659eee679e0c136c14e2be06cb3079f315907dba8685c861d38afbd68860867f5bd478f3051b7f55832c70567865de0c954af0538af8180f3161ce2111599c40c01833aa956014f2ac18f58227a5e06858dd7b105ed10ac3c1e998780c78a7a5e06858de30cf88160c76359b3cdf02)).1
private def s354 : State := .scan 87075 165044 53 5
private def z354 : Certificate := (decode 4096 (inflate 150 0x60f06f4f0f63b7bcb9ea561bbb987eba3aac02bc994583caa55b2def0e0c186feac18a7a8eacda9bc186143c6223e361cce048383819eeaa6f51d58c03c1be4c0d70a306166c2319ea58319ea8eab00a3cce7e764c86e86f1aae0ede55e9d60c08880579e3560c0de567ac40b0308e99d6eaa6f40d563143baa3af06f4ccaa594faee4d4361e0558df2b4b2807b6a9be206061d8d661878bb18e814f5700eb78c2dd55ab63a78df02)).1
private def s355 : State := .scan 2025 3751 59 6
private def z355 : Certificate := (decode 4096 (inflate 121 0x6933c1bc1861e9d5726060f4e67e766fcab84633d4b6d58121a4d076f2acf4ad75405581837c4100c088c7cf4b7556ae354fc1fad5b7f59c20183030b857baa5843806d67ac4130c740305d94f2b18d80cf0cbbc192cc0ab1e29e552ac7867e7ade06c7479987b002c4987a6f881819e552ca30f0f631db72656064d6c6ad758c71ecca7e4d7a55)).1
private def s356 : State := .scan 2025 3751 43 6
private def z356 : Certificate := (decode 4096 (inflate 140 0x7831d061806b82221e0c3ddeeee9cbd68984c4bcdaa5e6faec1830e81f4fcec8b03e886088c7e6793431ee9303558c1fa55406a64c0d70a30614955c1d860780ab754b0c4b3f26bd8860e476d3033e04594018210c143a19e1223d51dd14c18474df5bc46118c7a55e9d60c08880578314f2a957076f2af02ac91e20ac03a95041e552b15ddcc3999550c0cc9af62056060c5d5016180e86aba4acc3f00)).1
private def s357 : State := .scan 2025 3751 29 6
private def z357 : Certificate := (decode 4096 (inflate 203 0x5df0db20c0c2e15e458f5475580dee67467210cf0c49e5d4ab2dbde1c0173c055aaf6ea1860c17553956576ea7ac30c30b85791601b3e6e5713bba35403c70c0f1855c1ed87ad5b0e67372c4be220143a79563b7bd2c3d18564e8181e80ade071a06467c6de559ea0ab3c3b7b16e0601e6feab35f49e0de0c30c07d75cd358d3c0db0e47884356eda56fa96578f037b7760033c18cf4ab45f807f0159b0275267837830dea3b82990b8887837397ad10b0639341dbcab3d2b066db6acdcac601e6e4f06f0619ec4acc903c187b2dbdcc3cf81aae1711f0ba96f47673f600560cbec6f6d)).1
private def s358 : State := .scan 50625 94501 43 6
private def z358 : Certificate := (decode 4096 (inflate 154 0x19e1ea01e060c143a19e12207d0e9cac90b050e867848806d67ad10b030fe4881e3d8852e92ab83b0c0f0156baa06abbb0300daca6b3c187a559edef4b03ab5d5625862640301ec00b1c30f46223bc2db5604869341d860f8046e9f84631e95781564c866db6a9be769e8381a4c0d70a30601ec0aae0ec300b9e30ac18a7a06ab9341d8603c42f4ac1976baa06c3a94a21d6d2b3d4b7882c0c1bd0155dd81919de16daa6f881819f00430f4df02)).1
private def s359 : State := .scan 50625 94501 31 6
private def z359 : Certificate := (decode 4096 (inflate 143 0x1d063c1ba1860c3c416d3ebb1e18cf03060a1d0cf0633d6045a0faeec2f14030c02e780af97e769e06ebe617540560c1e7ac18db6434981ae146dfe23e361cce048383ca0ceaa5baa9bd055819d1ae3ddee66ccf8016cbebb83b0c0788430c182ea82b95ee67c780c1e0d70a30601ed3aada6f78dcc86e8697e0561201807a02ab061be8860dc818f7a07ac421d0cb32f6045831c9818f67a96dab3b479e99b4f)).1
private def s360 : State := .power 81 121 5 2 6
private def z360 : Certificate := (decode 4096 (inflate 120 0xb9d79ba0f06dbcaa56019eeaa889e95baa6b9d8cebcdfb8ddccc0db1d0cf780b31fa552b2ed67720f06e340c1e0dd0dbc9b95cdebb1ba7862e74670c1f00329f9d9ba630f06e83839e0dfa0fa9580678183050e863cbacf6f7a587a9cb06044400f36a9596eee8881d54ab35bde967aa3aae4d076f2ac1993c1efcacf582159bcec63db4e6bb)).1
private def s361 : State := .power 81 121 5 2 7
private def z361 : Certificate := (decode 4096 (inflate 73 0x367ebdbd4f2b2ed677206bdbc03c6f031e29e1e06d86d831819eb0233a0c0d13999550c3033c055601e7ade06cf0cb823a6f0358d5830f1b7954ac03019ea5b6a9853dab55da22ef52b3d4b6d537d10e6bb)).1
private def s362 : State := .power 81 121 5 2 8
private def z362 : Certificate := (decode 4096 (inflate 6 0x6dec6954e6bb)).1
private def s363 : State := .power 81 121 5 2 9
private def z363 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s364 : State := .power 81 121 5 2 10
private def z364 : Certificate := (decode 4096 (inflate 1 0xf)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s100.Closed ∧ s322.Closed ∧ s360.Closed ∧ s361.Closed ∧ s362.Closed ∧ s363.Closed ∧ s364.Closed := by
  have h0 : s0.Closed :=
    checkCertificate_sound z0 s0 [] True.intro (by decide +kernel)
  have h1 : s1.Closed :=
    checkCertificate_sound z1 s1 [s0] ⟨h0,True.intro⟩ (by decide +kernel)
  have h2 : s2.Closed :=
    checkCertificate_sound z2 s2 [s1] ⟨h1,True.intro⟩ (by decide +kernel)
  have h3 : s3.Closed :=
    checkCertificate_sound z3 s3 [s2] ⟨h2,True.intro⟩ (by decide +kernel)
  have h4 : s4.Closed :=
    checkCertificate_sound z4 s4 [s3] ⟨h3,True.intro⟩ (by decide +kernel)
  have h5 : s5.Closed :=
    checkCertificate_sound z5 s5 [s4] ⟨h4,True.intro⟩ (by decide +kernel)
  have h6 : s6.Closed :=
    checkCertificate_sound z6 s6 [s5] ⟨h5,True.intro⟩ (by decide +kernel)
  have h7 : s7.Closed :=
    checkCertificate_sound z7 s7 [s6] ⟨h6,True.intro⟩ (by decide +kernel)
  have h8 : s8.Closed :=
    checkCertificate_sound z8 s8 [s7] ⟨h7,True.intro⟩ (by decide +kernel)
  have h9 : s9.Closed :=
    checkCertificate_sound z9 s9 [] True.intro (by decide +kernel)
  have h10 : s10.Closed :=
    checkCertificate_sound z10 s10 [s9] ⟨h9,True.intro⟩ (by decide +kernel)
  have h11 : s11.Closed :=
    checkCertificate_sound z11 s11 [s10] ⟨h10,True.intro⟩ (by decide +kernel)
  have h12 : s12.Closed :=
    checkCertificate_sound z12 s12 [] True.intro (by decide +kernel)
  have h13 : s13.Closed :=
    checkCertificate_sound z13 s13 [] True.intro (by decide +kernel)
  have h14 : s14.Closed :=
    checkCertificate_sound z14 s14 [s13] ⟨h13,True.intro⟩ (by decide +kernel)
  have h15 : s15.Closed :=
    checkCertificate_sound z15 s15 [] True.intro (by decide +kernel)
  have h16 : s16.Closed :=
    checkCertificate_sound z16 s16 [] True.intro (by decide +kernel)
  have h17 : s17.Closed :=
    checkCertificate_sound z17 s17 [] True.intro (by decide +kernel)
  have h18 : s18.Closed :=
    checkCertificate_sound z18 s18 [] True.intro (by decide +kernel)
  have h19 : s19.Closed :=
    checkCertificate_sound z19 s19 [] True.intro (by decide +kernel)
  have h20 : s20.Closed :=
    checkCertificate_sound z20 s20 [] True.intro (by decide +kernel)
  have h21 : s21.Closed :=
    checkCertificate_sound z21 s21 [] True.intro (by decide +kernel)
  have h22 : s22.Closed :=
    checkCertificate_sound z22 s22 [] True.intro (by decide +kernel)
  have h23 : s23.Closed :=
    checkCertificate_sound z23 s23 [] True.intro (by decide +kernel)
  have h24 : s24.Closed :=
    checkCertificate_sound z24 s24 [] True.intro (by decide +kernel)
  have h25 : s25.Closed :=
    checkCertificate_sound z25 s25 [] True.intro (by decide +kernel)
  have h26 : s26.Closed :=
    checkCertificate_sound z26 s26 [] True.intro (by decide +kernel)
  have h27 : s27.Closed :=
    checkCertificate_sound z27 s27 [] True.intro (by decide +kernel)
  have h28 : s28.Closed :=
    checkCertificate_sound z28 s28 [] True.intro (by decide +kernel)
  have h29 : s29.Closed :=
    checkCertificate_sound z29 s29 [] True.intro (by decide +kernel)
  have h30 : s30.Closed :=
    checkCertificate_sound z30 s30 [s29] ⟨h29,True.intro⟩ (by decide +kernel)
  have h31 : s31.Closed :=
    checkCertificate_sound z31 s31 [s30] ⟨h30,True.intro⟩ (by decide +kernel)
  have h32 : s32.Closed :=
    checkCertificate_sound z32 s32 [s31] ⟨h31,True.intro⟩ (by decide +kernel)
  have h33 : s33.Closed :=
    checkCertificate_sound z33 s33 [s32] ⟨h32,True.intro⟩ (by decide +kernel)
  have h34 : s34.Closed :=
    checkCertificate_sound z34 s34 [s33] ⟨h33,True.intro⟩ (by decide +kernel)
  have h35 : s35.Closed :=
    checkCertificate_sound z35 s35 [s34] ⟨h34,True.intro⟩ (by decide +kernel)
  have h36 : s36.Closed :=
    checkCertificate_sound z36 s36 [s35] ⟨h35,True.intro⟩ (by decide +kernel)
  have h37 : s37.Closed :=
    checkCertificate_sound z37 s37 [s36] ⟨h36,True.intro⟩ (by decide +kernel)
  have h38 : s38.Closed :=
    checkCertificate_sound z38 s38 [s37] ⟨h37,True.intro⟩ (by decide +kernel)
  have h39 : s39.Closed :=
    checkCertificate_sound z39 s39 [s38] ⟨h38,True.intro⟩ (by decide +kernel)
  have h40 : s40.Closed :=
    checkCertificate_sound z40 s40 [s39] ⟨h39,True.intro⟩ (by decide +kernel)
  have h41 : s41.Closed :=
    checkCertificate_sound z41 s41 [s40] ⟨h40,True.intro⟩ (by decide +kernel)
  have h42 : s42.Closed :=
    checkCertificate_sound z42 s42 [s41] ⟨h41,True.intro⟩ (by decide +kernel)
  have h43 : s43.Closed :=
    checkCertificate_sound z43 s43 [s42] ⟨h42,True.intro⟩ (by decide +kernel)
  have h44 : s44.Closed :=
    checkCertificate_sound z44 s44 [s43] ⟨h43,True.intro⟩ (by decide +kernel)
  have h45 : s45.Closed :=
    checkCertificate_sound z45 s45 [s44] ⟨h44,True.intro⟩ (by decide +kernel)
  have h46 : s46.Closed :=
    checkCertificate_sound z46 s46 [s45] ⟨h45,True.intro⟩ (by decide +kernel)
  have h47 : s47.Closed :=
    checkCertificate_sound z47 s47 [s46] ⟨h46,True.intro⟩ (by decide +kernel)
  have h48 : s48.Closed :=
    checkCertificate_sound z48 s48 [s47] ⟨h47,True.intro⟩ (by decide +kernel)
  have h49 : s49.Closed :=
    checkCertificate_sound z49 s49 [s48] ⟨h48,True.intro⟩ (by decide +kernel)
  have h50 : s50.Closed :=
    checkCertificate_sound z50 s50 [s49] ⟨h49,True.intro⟩ (by decide +kernel)
  have h51 : s51.Closed :=
    checkCertificate_sound z51 s51 [s50] ⟨h50,True.intro⟩ (by decide +kernel)
  have h52 : s52.Closed :=
    checkCertificate_sound z52 s52 [s51,s28,s27] ⟨h51,⟨h28,⟨h27,True.intro⟩⟩⟩ (by decide +kernel)
  have h53 : s53.Closed :=
    checkCertificate_sound z53 s53 [s52,s26,s25,s24,s23,s22] ⟨h52,⟨h26,⟨h25,⟨h24,⟨h23,⟨h22,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h54 : s54.Closed :=
    checkCertificate_sound z54 s54 [s53,s21,s20,s19] ⟨h53,⟨h21,⟨h20,⟨h19,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h55 : s55.Closed :=
    checkCertificate_sound z55 s55 [s54,s18,s17] ⟨h54,⟨h18,⟨h17,True.intro⟩⟩⟩ (by decide +kernel)
  have h56 : s56.Closed :=
    checkCertificate_sound z56 s56 [s55,s16,s15] ⟨h55,⟨h16,⟨h15,True.intro⟩⟩⟩ (by decide +kernel)
  have h57 : s57.Closed :=
    checkCertificate_sound z57 s57 [s56,s14,s12,s11] ⟨h56,⟨h14,⟨h12,⟨h11,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h58 : s58.Closed :=
    checkCertificate_sound z58 s58 [] True.intro (by decide +kernel)
  have h59 : s59.Closed :=
    checkCertificate_sound z59 s59 [s58] ⟨h58,True.intro⟩ (by decide +kernel)
  have h60 : s60.Closed :=
    checkCertificate_sound z60 s60 [s59] ⟨h59,True.intro⟩ (by decide +kernel)
  have h61 : s61.Closed :=
    checkCertificate_sound z61 s61 [] True.intro (by decide +kernel)
  have h62 : s62.Closed :=
    checkCertificate_sound z62 s62 [s61] ⟨h61,True.intro⟩ (by decide +kernel)
  have h63 : s63.Closed :=
    checkCertificate_sound z63 s63 [] True.intro (by decide +kernel)
  have h64 : s64.Closed :=
    checkCertificate_sound z64 s64 [] True.intro (by decide +kernel)
  have h65 : s65.Closed :=
    checkCertificate_sound z65 s65 [] True.intro (by decide +kernel)
  have h66 : s66.Closed :=
    checkCertificate_sound z66 s66 [] True.intro (by decide +kernel)
  have h67 : s67.Closed :=
    checkCertificate_sound z67 s67 [s66,s64,s65] ⟨h66,⟨h64,⟨h65,True.intro⟩⟩⟩ (by decide +kernel)
  have h68 : s68.Closed :=
    checkCertificate_sound z68 s68 [s67,s63,s60,s62] ⟨h67,⟨h63,⟨h60,⟨h62,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h69 : s69.Closed :=
    checkCertificate_sound z69 s69 [] True.intro (by decide +kernel)
  have h70 : s70.Closed :=
    checkCertificate_sound z70 s70 [s69] ⟨h69,True.intro⟩ (by decide +kernel)
  have h71 : s71.Closed :=
    checkCertificate_sound z71 s71 [s70] ⟨h70,True.intro⟩ (by decide +kernel)
  have h72 : s72.Closed :=
    checkCertificate_sound z72 s72 [s71] ⟨h71,True.intro⟩ (by decide +kernel)
  have h73 : s73.Closed :=
    checkCertificate_sound z73 s73 [s72] ⟨h72,True.intro⟩ (by decide +kernel)
  have h74 : s74.Closed :=
    checkCertificate_sound z74 s74 [s73] ⟨h73,True.intro⟩ (by decide +kernel)
  have h75 : s75.Closed :=
    checkCertificate_sound z75 s75 [] True.intro (by decide +kernel)
  have h76 : s76.Closed :=
    checkCertificate_sound z76 s76 [s75] ⟨h75,True.intro⟩ (by decide +kernel)
  have h77 : s77.Closed :=
    checkCertificate_sound z77 s77 [] True.intro (by decide +kernel)
  have h78 : s78.Closed :=
    checkCertificate_sound z78 s78 [] True.intro (by decide +kernel)
  have h79 : s79.Closed :=
    checkCertificate_sound z79 s79 [] True.intro (by decide +kernel)
  have h80 : s80.Closed :=
    checkCertificate_sound z80 s80 [] True.intro (by decide +kernel)
  have h81 : s81.Closed :=
    checkCertificate_sound z81 s81 [s80] ⟨h80,True.intro⟩ (by decide +kernel)
  have h82 : s82.Closed :=
    checkCertificate_sound z82 s82 [] True.intro (by decide +kernel)
  have h83 : s83.Closed :=
    checkCertificate_sound z83 s83 [] True.intro (by decide +kernel)
  have h84 : s84.Closed :=
    checkCertificate_sound z84 s84 [s83,s82,s81,s78,s79,s77,s74,s76] ⟨h83,⟨h82,⟨h81,⟨h78,⟨h79,⟨h77,⟨h74,⟨h76,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h85 : s85.Closed :=
    checkCertificate_sound z85 s85 [] True.intro (by decide +kernel)
  have h86 : s86.Closed :=
    checkCertificate_sound z86 s86 [s85] ⟨h85,True.intro⟩ (by decide +kernel)
  have h87 : s87.Closed :=
    checkCertificate_sound z87 s87 [s86] ⟨h86,True.intro⟩ (by decide +kernel)
  have h88 : s88.Closed :=
    checkCertificate_sound z88 s88 [] True.intro (by decide +kernel)
  have h89 : s89.Closed :=
    checkCertificate_sound z89 s89 [s88] ⟨h88,True.intro⟩ (by decide +kernel)
  have h90 : s90.Closed :=
    checkCertificate_sound z90 s90 [] True.intro (by decide +kernel)
  have h91 : s91.Closed :=
    checkCertificate_sound z91 s91 [] True.intro (by decide +kernel)
  have h92 : s92.Closed :=
    checkCertificate_sound z92 s92 [s91,s90] ⟨h91,⟨h90,True.intro⟩⟩ (by decide +kernel)
  have h93 : s93.Closed :=
    checkCertificate_sound z93 s93 [s92,s89,s87] ⟨h92,⟨h89,⟨h87,True.intro⟩⟩⟩ (by decide +kernel)
  have h94 : s94.Closed :=
    checkCertificate_sound z94 s94 [] True.intro (by decide +kernel)
  have h95 : s95.Closed :=
    checkCertificate_sound z95 s95 [s94] ⟨h94,True.intro⟩ (by decide +kernel)
  have h96 : s96.Closed :=
    checkCertificate_sound z96 s96 [] True.intro (by decide +kernel)
  have h97 : s97.Closed :=
    checkCertificate_sound z97 s97 [] True.intro (by decide +kernel)
  have h98 : s98.Closed :=
    checkCertificate_sound z98 s98 [] True.intro (by decide +kernel)
  have h99 : s99.Closed :=
    checkCertificate_sound z99 s99 [s98] ⟨h98,True.intro⟩ (by decide +kernel)
  have h100 : s100.Closed :=
    checkCertificate_sound z100 s100 [s68,s57,s8,s84,s93,s97,s96,s95,s99] ⟨h68,⟨h57,⟨h8,⟨h84,⟨h93,⟨h97,⟨h96,⟨h95,⟨h99,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h101 : s101.Closed :=
    checkCertificate_sound z101 s101 [] True.intro (by decide +kernel)
  have h102 : s102.Closed :=
    checkCertificate_sound z102 s102 [s101] ⟨h101,True.intro⟩ (by decide +kernel)
  have h103 : s103.Closed :=
    checkCertificate_sound z103 s103 [] True.intro (by decide +kernel)
  have h104 : s104.Closed :=
    checkCertificate_sound z104 s104 [s103] ⟨h103,True.intro⟩ (by decide +kernel)
  have h105 : s105.Closed :=
    checkCertificate_sound z105 s105 [s104] ⟨h104,True.intro⟩ (by decide +kernel)
  have h106 : s106.Closed :=
    checkCertificate_sound z106 s106 [] True.intro (by decide +kernel)
  have h107 : s107.Closed :=
    checkCertificate_sound z107 s107 [s106] ⟨h106,True.intro⟩ (by decide +kernel)
  have h108 : s108.Closed :=
    checkCertificate_sound z108 s108 [s107] ⟨h107,True.intro⟩ (by decide +kernel)
  have h109 : s109.Closed :=
    checkCertificate_sound z109 s109 [] True.intro (by decide +kernel)
  have h110 : s110.Closed :=
    checkCertificate_sound z110 s110 [s109] ⟨h109,True.intro⟩ (by decide +kernel)
  have h111 : s111.Closed :=
    checkCertificate_sound z111 s111 [s110] ⟨h110,True.intro⟩ (by decide +kernel)
  have h112 : s112.Closed :=
    checkCertificate_sound z112 s112 [] True.intro (by decide +kernel)
  have h113 : s113.Closed :=
    checkCertificate_sound z113 s113 [] True.intro (by decide +kernel)
  have h114 : s114.Closed :=
    checkCertificate_sound z114 s114 [s113,s112] ⟨h113,⟨h112,True.intro⟩⟩ (by decide +kernel)
  have h115 : s115.Closed :=
    checkCertificate_sound z115 s115 [] True.intro (by decide +kernel)
  have h116 : s116.Closed :=
    checkCertificate_sound z116 s116 [] True.intro (by decide +kernel)
  have h117 : s117.Closed :=
    checkCertificate_sound z117 s117 [] True.intro (by decide +kernel)
  have h118 : s118.Closed :=
    checkCertificate_sound z118 s118 [s117,s116,s115] ⟨h117,⟨h116,⟨h115,True.intro⟩⟩⟩ (by decide +kernel)
  have h119 : s119.Closed :=
    checkCertificate_sound z119 s119 [] True.intro (by decide +kernel)
  have h120 : s120.Closed :=
    checkCertificate_sound z120 s120 [] True.intro (by decide +kernel)
  have h121 : s121.Closed :=
    checkCertificate_sound z121 s121 [] True.intro (by decide +kernel)
  have h122 : s122.Closed :=
    checkCertificate_sound z122 s122 [s121,s120,s119,s118,s114] ⟨h121,⟨h120,⟨h119,⟨h118,⟨h114,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h123 : s123.Closed :=
    checkCertificate_sound z123 s123 [s122,s111,s108] ⟨h122,⟨h111,⟨h108,True.intro⟩⟩⟩ (by decide +kernel)
  have h124 : s124.Closed :=
    checkCertificate_sound z124 s124 [s123,s105,s102] ⟨h123,⟨h105,⟨h102,True.intro⟩⟩⟩ (by decide +kernel)
  have h125 : s125.Closed :=
    checkCertificate_sound z125 s125 [s124] ⟨h124,True.intro⟩ (by decide +kernel)
  have h126 : s126.Closed :=
    checkCertificate_sound z126 s126 [] True.intro (by decide +kernel)
  have h127 : s127.Closed :=
    checkCertificate_sound z127 s127 [] True.intro (by decide +kernel)
  have h128 : s128.Closed :=
    checkCertificate_sound z128 s128 [] True.intro (by decide +kernel)
  have h129 : s129.Closed :=
    checkCertificate_sound z129 s129 [] True.intro (by decide +kernel)
  have h130 : s130.Closed :=
    checkCertificate_sound z130 s130 [] True.intro (by decide +kernel)
  have h131 : s131.Closed :=
    checkCertificate_sound z131 s131 [] True.intro (by decide +kernel)
  have h132 : s132.Closed :=
    checkCertificate_sound z132 s132 [] True.intro (by decide +kernel)
  have h133 : s133.Closed :=
    checkCertificate_sound z133 s133 [] True.intro (by decide +kernel)
  have h134 : s134.Closed :=
    checkCertificate_sound z134 s134 [s133,s132,s131] ⟨h133,⟨h132,⟨h131,True.intro⟩⟩⟩ (by decide +kernel)
  have h135 : s135.Closed :=
    checkCertificate_sound z135 s135 [s134,s130,s129] ⟨h134,⟨h130,⟨h129,True.intro⟩⟩⟩ (by decide +kernel)
  have h136 : s136.Closed :=
    checkCertificate_sound z136 s136 [s135,s128,s127,s126] ⟨h135,⟨h128,⟨h127,⟨h126,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h137 : s137.Closed :=
    checkCertificate_sound z137 s137 [s136] ⟨h136,True.intro⟩ (by decide +kernel)
  have h138 : s138.Closed :=
    checkCertificate_sound z138 s138 [] True.intro (by decide +kernel)
  have h139 : s139.Closed :=
    checkCertificate_sound z139 s139 [s138] ⟨h138,True.intro⟩ (by decide +kernel)
  have h140 : s140.Closed :=
    checkCertificate_sound z140 s140 [] True.intro (by decide +kernel)
  have h141 : s141.Closed :=
    checkCertificate_sound z141 s141 [s140] ⟨h140,True.intro⟩ (by decide +kernel)
  have h142 : s142.Closed :=
    checkCertificate_sound z142 s142 [] True.intro (by decide +kernel)
  have h143 : s143.Closed :=
    checkCertificate_sound z143 s143 [s142] ⟨h142,True.intro⟩ (by decide +kernel)
  have h144 : s144.Closed :=
    checkCertificate_sound z144 s144 [] True.intro (by decide +kernel)
  have h145 : s145.Closed :=
    checkCertificate_sound z145 s145 [] True.intro (by decide +kernel)
  have h146 : s146.Closed :=
    checkCertificate_sound z146 s146 [] True.intro (by decide +kernel)
  have h147 : s147.Closed :=
    checkCertificate_sound z147 s147 [s146,s145,s144,s143,s141] ⟨h146,⟨h145,⟨h144,⟨h143,⟨h141,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h148 : s148.Closed :=
    checkCertificate_sound z148 s148 [s147,s139] ⟨h147,⟨h139,True.intro⟩⟩ (by decide +kernel)
  have h149 : s149.Closed :=
    checkCertificate_sound z149 s149 [] True.intro (by decide +kernel)
  have h150 : s150.Closed :=
    checkCertificate_sound z150 s150 [] True.intro (by decide +kernel)
  have h151 : s151.Closed :=
    checkCertificate_sound z151 s151 [s150] ⟨h150,True.intro⟩ (by decide +kernel)
  have h152 : s152.Closed :=
    checkCertificate_sound z152 s152 [] True.intro (by decide +kernel)
  have h153 : s153.Closed :=
    checkCertificate_sound z153 s153 [s152] ⟨h152,True.intro⟩ (by decide +kernel)
  have h154 : s154.Closed :=
    checkCertificate_sound z154 s154 [] True.intro (by decide +kernel)
  have h155 : s155.Closed :=
    checkCertificate_sound z155 s155 [] True.intro (by decide +kernel)
  have h156 : s156.Closed :=
    checkCertificate_sound z156 s156 [s155,s154] ⟨h155,⟨h154,True.intro⟩⟩ (by decide +kernel)
  have h157 : s157.Closed :=
    checkCertificate_sound z157 s157 [s156,s153,s151,s149] ⟨h156,⟨h153,⟨h151,⟨h149,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h158 : s158.Closed :=
    checkCertificate_sound z158 s158 [] True.intro (by decide +kernel)
  have h159 : s159.Closed :=
    checkCertificate_sound z159 s159 [s158] ⟨h158,True.intro⟩ (by decide +kernel)
  have h160 : s160.Closed :=
    checkCertificate_sound z160 s160 [] True.intro (by decide +kernel)
  have h161 : s161.Closed :=
    checkCertificate_sound z161 s161 [] True.intro (by decide +kernel)
  have h162 : s162.Closed :=
    checkCertificate_sound z162 s162 [] True.intro (by decide +kernel)
  have h163 : s163.Closed :=
    checkCertificate_sound z163 s163 [s162,s161,s160] ⟨h162,⟨h161,⟨h160,True.intro⟩⟩⟩ (by decide +kernel)
  have h164 : s164.Closed :=
    checkCertificate_sound z164 s164 [] True.intro (by decide +kernel)
  have h165 : s165.Closed :=
    checkCertificate_sound z165 s165 [s164] ⟨h164,True.intro⟩ (by decide +kernel)
  have h166 : s166.Closed :=
    checkCertificate_sound z166 s166 [s165,s163,s159,s157,s148] ⟨h165,⟨h163,⟨h159,⟨h157,⟨h148,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h167 : s167.Closed :=
    checkCertificate_sound z167 s167 [s166,s137] ⟨h166,⟨h137,True.intro⟩⟩ (by decide +kernel)
  have h168 : s168.Closed :=
    checkCertificate_sound z168 s168 [] True.intro (by decide +kernel)
  have h169 : s169.Closed :=
    checkCertificate_sound z169 s169 [s168] ⟨h168,True.intro⟩ (by decide +kernel)
  have h170 : s170.Closed :=
    checkCertificate_sound z170 s170 [] True.intro (by decide +kernel)
  have h171 : s171.Closed :=
    checkCertificate_sound z171 s171 [s170] ⟨h170,True.intro⟩ (by decide +kernel)
  have h172 : s172.Closed :=
    checkCertificate_sound z172 s172 [s171] ⟨h171,True.intro⟩ (by decide +kernel)
  have h173 : s173.Closed :=
    checkCertificate_sound z173 s173 [] True.intro (by decide +kernel)
  have h174 : s174.Closed :=
    checkCertificate_sound z174 s174 [s173] ⟨h173,True.intro⟩ (by decide +kernel)
  have h175 : s175.Closed :=
    checkCertificate_sound z175 s175 [] True.intro (by decide +kernel)
  have h176 : s176.Closed :=
    checkCertificate_sound z176 s176 [s175] ⟨h175,True.intro⟩ (by decide +kernel)
  have h177 : s177.Closed :=
    checkCertificate_sound z177 s177 [] True.intro (by decide +kernel)
  have h178 : s178.Closed :=
    checkCertificate_sound z178 s178 [] True.intro (by decide +kernel)
  have h179 : s179.Closed :=
    checkCertificate_sound z179 s179 [] True.intro (by decide +kernel)
  have h180 : s180.Closed :=
    checkCertificate_sound z180 s180 [s179,s178,s177,s176,s174] ⟨h179,⟨h178,⟨h177,⟨h176,⟨h174,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h181 : s181.Closed :=
    checkCertificate_sound z181 s181 [] True.intro (by decide +kernel)
  have h182 : s182.Closed :=
    checkCertificate_sound z182 s182 [s181] ⟨h181,True.intro⟩ (by decide +kernel)
  have h183 : s183.Closed :=
    checkCertificate_sound z183 s183 [s182] ⟨h182,True.intro⟩ (by decide +kernel)
  have h184 : s184.Closed :=
    checkCertificate_sound z184 s184 [] True.intro (by decide +kernel)
  have h185 : s185.Closed :=
    checkCertificate_sound z185 s185 [s184] ⟨h184,True.intro⟩ (by decide +kernel)
  have h186 : s186.Closed :=
    checkCertificate_sound z186 s186 [] True.intro (by decide +kernel)
  have h187 : s187.Closed :=
    checkCertificate_sound z187 s187 [] True.intro (by decide +kernel)
  have h188 : s188.Closed :=
    checkCertificate_sound z188 s188 [] True.intro (by decide +kernel)
  have h189 : s189.Closed :=
    checkCertificate_sound z189 s189 [s188,s187,s186] ⟨h188,⟨h187,⟨h186,True.intro⟩⟩⟩ (by decide +kernel)
  have h190 : s190.Closed :=
    checkCertificate_sound z190 s190 [] True.intro (by decide +kernel)
  have h191 : s191.Closed :=
    checkCertificate_sound z191 s191 [] True.intro (by decide +kernel)
  have h192 : s192.Closed :=
    checkCertificate_sound z192 s192 [] True.intro (by decide +kernel)
  have h193 : s193.Closed :=
    checkCertificate_sound z193 s193 [] True.intro (by decide +kernel)
  have h194 : s194.Closed :=
    checkCertificate_sound z194 s194 [] True.intro (by decide +kernel)
  have h195 : s195.Closed :=
    checkCertificate_sound z195 s195 [s194] ⟨h194,True.intro⟩ (by decide +kernel)
  have h196 : s196.Closed :=
    checkCertificate_sound z196 s196 [s195,s193,s192] ⟨h195,⟨h193,⟨h192,True.intro⟩⟩⟩ (by decide +kernel)
  have h197 : s197.Closed :=
    checkCertificate_sound z197 s197 [s196,s191,s190] ⟨h196,⟨h191,⟨h190,True.intro⟩⟩⟩ (by decide +kernel)
  have h198 : s198.Closed :=
    checkCertificate_sound z198 s198 [s197,s189,s185,s183] ⟨h197,⟨h189,⟨h185,⟨h183,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h199 : s199.Closed :=
    checkCertificate_sound z199 s199 [] True.intro (by decide +kernel)
  have h200 : s200.Closed :=
    checkCertificate_sound z200 s200 [] True.intro (by decide +kernel)
  have h201 : s201.Closed :=
    checkCertificate_sound z201 s201 [] True.intro (by decide +kernel)
  have h202 : s202.Closed :=
    checkCertificate_sound z202 s202 [s201,s200,s199] ⟨h201,⟨h200,⟨h199,True.intro⟩⟩⟩ (by decide +kernel)
  have h203 : s203.Closed :=
    checkCertificate_sound z203 s203 [] True.intro (by decide +kernel)
  have h204 : s204.Closed :=
    checkCertificate_sound z204 s204 [s203] ⟨h203,True.intro⟩ (by decide +kernel)
  have h205 : s205.Closed :=
    checkCertificate_sound z205 s205 [] True.intro (by decide +kernel)
  have h206 : s206.Closed :=
    checkCertificate_sound z206 s206 [] True.intro (by decide +kernel)
  have h207 : s207.Closed :=
    checkCertificate_sound z207 s207 [] True.intro (by decide +kernel)
  have h208 : s208.Closed :=
    checkCertificate_sound z208 s208 [s207] ⟨h207,True.intro⟩ (by decide +kernel)
  have h209 : s209.Closed :=
    checkCertificate_sound z209 s209 [s208] ⟨h208,True.intro⟩ (by decide +kernel)
  have h210 : s210.Closed :=
    checkCertificate_sound z210 s210 [] True.intro (by decide +kernel)
  have h211 : s211.Closed :=
    checkCertificate_sound z211 s211 [s210] ⟨h210,True.intro⟩ (by decide +kernel)
  have h212 : s212.Closed :=
    checkCertificate_sound z212 s212 [] True.intro (by decide +kernel)
  have h213 : s213.Closed :=
    checkCertificate_sound z213 s213 [] True.intro (by decide +kernel)
  have h214 : s214.Closed :=
    checkCertificate_sound z214 s214 [s213] ⟨h213,True.intro⟩ (by decide +kernel)
  have h215 : s215.Closed :=
    checkCertificate_sound z215 s215 [s214,s212,s211] ⟨h214,⟨h212,⟨h211,True.intro⟩⟩⟩ (by decide +kernel)
  have h216 : s216.Closed :=
    checkCertificate_sound z216 s216 [s215,s209,s206,s205,s204] ⟨h215,⟨h209,⟨h206,⟨h205,⟨h204,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h217 : s217.Closed :=
    checkCertificate_sound z217 s217 [] True.intro (by decide +kernel)
  have h218 : s218.Closed :=
    checkCertificate_sound z218 s218 [s217] ⟨h217,True.intro⟩ (by decide +kernel)
  have h219 : s219.Closed :=
    checkCertificate_sound z219 s219 [] True.intro (by decide +kernel)
  have h220 : s220.Closed :=
    checkCertificate_sound z220 s220 [] True.intro (by decide +kernel)
  have h221 : s221.Closed :=
    checkCertificate_sound z221 s221 [s220] ⟨h220,True.intro⟩ (by decide +kernel)
  have h222 : s222.Closed :=
    checkCertificate_sound z222 s222 [] True.intro (by decide +kernel)
  have h223 : s223.Closed :=
    checkCertificate_sound z223 s223 [s222,s221,s219,s218] ⟨h222,⟨h221,⟨h219,⟨h218,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h224 : s224.Closed :=
    checkCertificate_sound z224 s224 [] True.intro (by decide +kernel)
  have h225 : s225.Closed :=
    checkCertificate_sound z225 s225 [] True.intro (by decide +kernel)
  have h226 : s226.Closed :=
    checkCertificate_sound z226 s226 [s225] ⟨h225,True.intro⟩ (by decide +kernel)
  have h227 : s227.Closed :=
    checkCertificate_sound z227 s227 [s226,s224] ⟨h226,⟨h224,True.intro⟩⟩ (by decide +kernel)
  have h228 : s228.Closed :=
    checkCertificate_sound z228 s228 [] True.intro (by decide +kernel)
  have h229 : s229.Closed :=
    checkCertificate_sound z229 s229 [] True.intro (by decide +kernel)
  have h230 : s230.Closed :=
    checkCertificate_sound z230 s230 [s229] ⟨h229,True.intro⟩ (by decide +kernel)
  have h231 : s231.Closed :=
    checkCertificate_sound z231 s231 [s230,s228] ⟨h230,⟨h228,True.intro⟩⟩ (by decide +kernel)
  have h232 : s232.Closed :=
    checkCertificate_sound z232 s232 [] True.intro (by decide +kernel)
  have h233 : s233.Closed :=
    checkCertificate_sound z233 s233 [s232] ⟨h232,True.intro⟩ (by decide +kernel)
  have h234 : s234.Closed :=
    checkCertificate_sound z234 s234 [] True.intro (by decide +kernel)
  have h235 : s235.Closed :=
    checkCertificate_sound z235 s235 [s234] ⟨h234,True.intro⟩ (by decide +kernel)
  have h236 : s236.Closed :=
    checkCertificate_sound z236 s236 [] True.intro (by decide +kernel)
  have h237 : s237.Closed :=
    checkCertificate_sound z237 s237 [] True.intro (by decide +kernel)
  have h238 : s238.Closed :=
    checkCertificate_sound z238 s238 [s237] ⟨h237,True.intro⟩ (by decide +kernel)
  have h239 : s239.Closed :=
    checkCertificate_sound z239 s239 [] True.intro (by decide +kernel)
  have h240 : s240.Closed :=
    checkCertificate_sound z240 s240 [s239,s238,s236,s235] ⟨h239,⟨h238,⟨h236,⟨h235,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h241 : s241.Closed :=
    checkCertificate_sound z241 s241 [] True.intro (by decide +kernel)
  have h242 : s242.Closed :=
    checkCertificate_sound z242 s242 [] True.intro (by decide +kernel)
  have h243 : s243.Closed :=
    checkCertificate_sound z243 s243 [s242,s241,s240,s233] ⟨h242,⟨h241,⟨h240,⟨h233,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h244 : s244.Closed :=
    checkCertificate_sound z244 s244 [s243,s231,s227,s223,s216,s202,s198,s180,s172,s169] ⟨h243,⟨h231,⟨h227,⟨h223,⟨h216,⟨h202,⟨h198,⟨h180,⟨h172,⟨h169,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h245 : s245.Closed :=
    checkCertificate_sound z245 s245 [s244,s167,s125] ⟨h244,⟨h167,⟨h125,True.intro⟩⟩⟩ (by decide +kernel)
  have h246 : s246.Closed :=
    checkCertificate_sound z246 s246 [] True.intro (by decide +kernel)
  have h247 : s247.Closed :=
    checkCertificate_sound z247 s247 [] True.intro (by decide +kernel)
  have h248 : s248.Closed :=
    checkCertificate_sound z248 s248 [s247] ⟨h247,True.intro⟩ (by decide +kernel)
  have h249 : s249.Closed :=
    checkCertificate_sound z249 s249 [s248] ⟨h248,True.intro⟩ (by decide +kernel)
  have h250 : s250.Closed :=
    checkCertificate_sound z250 s250 [] True.intro (by decide +kernel)
  have h251 : s251.Closed :=
    checkCertificate_sound z251 s251 [] True.intro (by decide +kernel)
  have h252 : s252.Closed :=
    checkCertificate_sound z252 s252 [] True.intro (by decide +kernel)
  have h253 : s253.Closed :=
    checkCertificate_sound z253 s253 [s252] ⟨h252,True.intro⟩ (by decide +kernel)
  have h254 : s254.Closed :=
    checkCertificate_sound z254 s254 [] True.intro (by decide +kernel)
  have h255 : s255.Closed :=
    checkCertificate_sound z255 s255 [s254] ⟨h254,True.intro⟩ (by decide +kernel)
  have h256 : s256.Closed :=
    checkCertificate_sound z256 s256 [] True.intro (by decide +kernel)
  have h257 : s257.Closed :=
    checkCertificate_sound z257 s257 [] True.intro (by decide +kernel)
  have h258 : s258.Closed :=
    checkCertificate_sound z258 s258 [] True.intro (by decide +kernel)
  have h259 : s259.Closed :=
    checkCertificate_sound z259 s259 [] True.intro (by decide +kernel)
  have h260 : s260.Closed :=
    checkCertificate_sound z260 s260 [s259,s258,s257] ⟨h259,⟨h258,⟨h257,True.intro⟩⟩⟩ (by decide +kernel)
  have h261 : s261.Closed :=
    checkCertificate_sound z261 s261 [s260,s256,s255] ⟨h260,⟨h256,⟨h255,True.intro⟩⟩⟩ (by decide +kernel)
  have h262 : s262.Closed :=
    checkCertificate_sound z262 s262 [s261,s253,s251,s250] ⟨h261,⟨h253,⟨h251,⟨h250,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h263 : s263.Closed :=
    checkCertificate_sound z263 s263 [s262] ⟨h262,True.intro⟩ (by decide +kernel)
  have h264 : s264.Closed :=
    checkCertificate_sound z264 s264 [] True.intro (by decide +kernel)
  have h265 : s265.Closed :=
    checkCertificate_sound z265 s265 [] True.intro (by decide +kernel)
  have h266 : s266.Closed :=
    checkCertificate_sound z266 s266 [] True.intro (by decide +kernel)
  have h267 : s267.Closed :=
    checkCertificate_sound z267 s267 [s266] ⟨h266,True.intro⟩ (by decide +kernel)
  have h268 : s268.Closed :=
    checkCertificate_sound z268 s268 [] True.intro (by decide +kernel)
  have h269 : s269.Closed :=
    checkCertificate_sound z269 s269 [s268] ⟨h268,True.intro⟩ (by decide +kernel)
  have h270 : s270.Closed :=
    checkCertificate_sound z270 s270 [] True.intro (by decide +kernel)
  have h271 : s271.Closed :=
    checkCertificate_sound z271 s271 [s270] ⟨h270,True.intro⟩ (by decide +kernel)
  have h272 : s272.Closed :=
    checkCertificate_sound z272 s272 [] True.intro (by decide +kernel)
  have h273 : s273.Closed :=
    checkCertificate_sound z273 s273 [] True.intro (by decide +kernel)
  have h274 : s274.Closed :=
    checkCertificate_sound z274 s274 [] True.intro (by decide +kernel)
  have h275 : s275.Closed :=
    checkCertificate_sound z275 s275 [s274,s273,s272,s271,s269] ⟨h274,⟨h273,⟨h272,⟨h271,⟨h269,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h276 : s276.Closed :=
    checkCertificate_sound z276 s276 [s275,s267,s265] ⟨h275,⟨h267,⟨h265,True.intro⟩⟩⟩ (by decide +kernel)
  have h277 : s277.Closed :=
    checkCertificate_sound z277 s277 [] True.intro (by decide +kernel)
  have h278 : s278.Closed :=
    checkCertificate_sound z278 s278 [s277] ⟨h277,True.intro⟩ (by decide +kernel)
  have h279 : s279.Closed :=
    checkCertificate_sound z279 s279 [] True.intro (by decide +kernel)
  have h280 : s280.Closed :=
    checkCertificate_sound z280 s280 [] True.intro (by decide +kernel)
  have h281 : s281.Closed :=
    checkCertificate_sound z281 s281 [] True.intro (by decide +kernel)
  have h282 : s282.Closed :=
    checkCertificate_sound z282 s282 [] True.intro (by decide +kernel)
  have h283 : s283.Closed :=
    checkCertificate_sound z283 s283 [s282,s281,s280,s279,s278] ⟨h282,⟨h281,⟨h280,⟨h279,⟨h278,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h284 : s284.Closed :=
    checkCertificate_sound z284 s284 [s283,s276,s264] ⟨h283,⟨h276,⟨h264,True.intro⟩⟩⟩ (by decide +kernel)
  have h285 : s285.Closed :=
    checkCertificate_sound z285 s285 [] True.intro (by decide +kernel)
  have h286 : s286.Closed :=
    checkCertificate_sound z286 s286 [s285] ⟨h285,True.intro⟩ (by decide +kernel)
  have h287 : s287.Closed :=
    checkCertificate_sound z287 s287 [] True.intro (by decide +kernel)
  have h288 : s288.Closed :=
    checkCertificate_sound z288 s288 [] True.intro (by decide +kernel)
  have h289 : s289.Closed :=
    checkCertificate_sound z289 s289 [] True.intro (by decide +kernel)
  have h290 : s290.Closed :=
    checkCertificate_sound z290 s290 [s289,s288] ⟨h289,⟨h288,True.intro⟩⟩ (by decide +kernel)
  have h291 : s291.Closed :=
    checkCertificate_sound z291 s291 [s290,s287,s286] ⟨h290,⟨h287,⟨h286,True.intro⟩⟩⟩ (by decide +kernel)
  have h292 : s292.Closed :=
    checkCertificate_sound z292 s292 [] True.intro (by decide +kernel)
  have h293 : s293.Closed :=
    checkCertificate_sound z293 s293 [] True.intro (by decide +kernel)
  have h294 : s294.Closed :=
    checkCertificate_sound z294 s294 [] True.intro (by decide +kernel)
  have h295 : s295.Closed :=
    checkCertificate_sound z295 s295 [] True.intro (by decide +kernel)
  have h296 : s296.Closed :=
    checkCertificate_sound z296 s296 [s295] ⟨h295,True.intro⟩ (by decide +kernel)
  have h297 : s297.Closed :=
    checkCertificate_sound z297 s297 [s296,s294,s293] ⟨h296,⟨h294,⟨h293,True.intro⟩⟩⟩ (by decide +kernel)
  have h298 : s298.Closed :=
    checkCertificate_sound z298 s298 [] True.intro (by decide +kernel)
  have h299 : s299.Closed :=
    checkCertificate_sound z299 s299 [] True.intro (by decide +kernel)
  have h300 : s300.Closed :=
    checkCertificate_sound z300 s300 [s299,s298] ⟨h299,⟨h298,True.intro⟩⟩ (by decide +kernel)
  have h301 : s301.Closed :=
    checkCertificate_sound z301 s301 [] True.intro (by decide +kernel)
  have h302 : s302.Closed :=
    checkCertificate_sound z302 s302 [] True.intro (by decide +kernel)
  have h303 : s303.Closed :=
    checkCertificate_sound z303 s303 [] True.intro (by decide +kernel)
  have h304 : s304.Closed :=
    checkCertificate_sound z304 s304 [] True.intro (by decide +kernel)
  have h305 : s305.Closed :=
    checkCertificate_sound z305 s305 [] True.intro (by decide +kernel)
  have h306 : s306.Closed :=
    checkCertificate_sound z306 s306 [s305] ⟨h305,True.intro⟩ (by decide +kernel)
  have h307 : s307.Closed :=
    checkCertificate_sound z307 s307 [] True.intro (by decide +kernel)
  have h308 : s308.Closed :=
    checkCertificate_sound z308 s308 [s307] ⟨h307,True.intro⟩ (by decide +kernel)
  have h309 : s309.Closed :=
    checkCertificate_sound z309 s309 [] True.intro (by decide +kernel)
  have h310 : s310.Closed :=
    checkCertificate_sound z310 s310 [s309] ⟨h309,True.intro⟩ (by decide +kernel)
  have h311 : s311.Closed :=
    checkCertificate_sound z311 s311 [s310,s308,s306,s304,s303,s302,s301,s300,s297,s292,s291] ⟨h310,⟨h308,⟨h306,⟨h304,⟨h303,⟨h302,⟨h301,⟨h300,⟨h297,⟨h292,⟨h291,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h312 : s312.Closed :=
    checkCertificate_sound z312 s312 [s311,s284,s263,s249,s246] ⟨h311,⟨h284,⟨h263,⟨h249,⟨h246,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h313 : s313.Closed :=
    checkCertificate_sound z313 s313 [] True.intro (by decide +kernel)
  have h314 : s314.Closed :=
    checkCertificate_sound z314 s314 [] True.intro (by decide +kernel)
  have h315 : s315.Closed :=
    checkCertificate_sound z315 s315 [s314,s313] ⟨h314,⟨h313,True.intro⟩⟩ (by decide +kernel)
  have h316 : s316.Closed :=
    checkCertificate_sound z316 s316 [] True.intro (by decide +kernel)
  have h317 : s317.Closed :=
    checkCertificate_sound z317 s317 [] True.intro (by decide +kernel)
  have h318 : s318.Closed :=
    checkCertificate_sound z318 s318 [s317,s316] ⟨h317,⟨h316,True.intro⟩⟩ (by decide +kernel)
  have h319 : s319.Closed :=
    checkCertificate_sound z319 s319 [] True.intro (by decide +kernel)
  have h320 : s320.Closed :=
    checkCertificate_sound z320 s320 [s319] ⟨h319,True.intro⟩ (by decide +kernel)
  have h321 : s321.Closed :=
    checkCertificate_sound z321 s321 [s320,s318,s315] ⟨h320,⟨h318,⟨h315,True.intro⟩⟩⟩ (by decide +kernel)
  have h322 : s322.Closed :=
    checkCertificate_sound z322 s322 [s245,s312,s321] ⟨h245,⟨h312,⟨h321,True.intro⟩⟩⟩ (by decide +kernel)
  have h323 : s323.Closed :=
    checkCertificate_sound z323 s323 [] True.intro (by decide +kernel)
  have h324 : s324.Closed :=
    checkCertificate_sound z324 s324 [s323] ⟨h323,True.intro⟩ (by decide +kernel)
  have h325 : s325.Closed :=
    checkCertificate_sound z325 s325 [s324] ⟨h324,True.intro⟩ (by decide +kernel)
  have h326 : s326.Closed :=
    checkCertificate_sound z326 s326 [] True.intro (by decide +kernel)
  have h327 : s327.Closed :=
    checkCertificate_sound z327 s327 [s326] ⟨h326,True.intro⟩ (by decide +kernel)
  have h328 : s328.Closed :=
    checkCertificate_sound z328 s328 [s327] ⟨h327,True.intro⟩ (by decide +kernel)
  have h329 : s329.Closed :=
    checkCertificate_sound z329 s329 [s328] ⟨h328,True.intro⟩ (by decide +kernel)
  have h330 : s330.Closed :=
    checkCertificate_sound z330 s330 [] True.intro (by decide +kernel)
  have h331 : s331.Closed :=
    checkCertificate_sound z331 s331 [] True.intro (by decide +kernel)
  have h332 : s332.Closed :=
    checkCertificate_sound z332 s332 [] True.intro (by decide +kernel)
  have h333 : s333.Closed :=
    checkCertificate_sound z333 s333 [s332,s331] ⟨h332,⟨h331,True.intro⟩⟩ (by decide +kernel)
  have h334 : s334.Closed :=
    checkCertificate_sound z334 s334 [] True.intro (by decide +kernel)
  have h335 : s335.Closed :=
    checkCertificate_sound z335 s335 [] True.intro (by decide +kernel)
  have h336 : s336.Closed :=
    checkCertificate_sound z336 s336 [s335,s334] ⟨h335,⟨h334,True.intro⟩⟩ (by decide +kernel)
  have h337 : s337.Closed :=
    checkCertificate_sound z337 s337 [] True.intro (by decide +kernel)
  have h338 : s338.Closed :=
    checkCertificate_sound z338 s338 [s337,s336,s333,s330] ⟨h337,⟨h336,⟨h333,⟨h330,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h339 : s339.Closed :=
    checkCertificate_sound z339 s339 [s338,s329,s325] ⟨h338,⟨h329,⟨h325,True.intro⟩⟩⟩ (by decide +kernel)
  have h340 : s340.Closed :=
    checkCertificate_sound z340 s340 [] True.intro (by decide +kernel)
  have h341 : s341.Closed :=
    checkCertificate_sound z341 s341 [] True.intro (by decide +kernel)
  have h342 : s342.Closed :=
    checkCertificate_sound z342 s342 [] True.intro (by decide +kernel)
  have h343 : s343.Closed :=
    checkCertificate_sound z343 s343 [s342] ⟨h342,True.intro⟩ (by decide +kernel)
  have h344 : s344.Closed :=
    checkCertificate_sound z344 s344 [s343,s341,s340] ⟨h343,⟨h341,⟨h340,True.intro⟩⟩⟩ (by decide +kernel)
  have h345 : s345.Closed :=
    checkCertificate_sound z345 s345 [] True.intro (by decide +kernel)
  have h346 : s346.Closed :=
    checkCertificate_sound z346 s346 [s345,s344] ⟨h345,⟨h344,True.intro⟩⟩ (by decide +kernel)
  have h347 : s347.Closed :=
    checkCertificate_sound z347 s347 [] True.intro (by decide +kernel)
  have h348 : s348.Closed :=
    checkCertificate_sound z348 s348 [] True.intro (by decide +kernel)
  have h349 : s349.Closed :=
    checkCertificate_sound z349 s349 [] True.intro (by decide +kernel)
  have h350 : s350.Closed :=
    checkCertificate_sound z350 s350 [s349] ⟨h349,True.intro⟩ (by decide +kernel)
  have h351 : s351.Closed :=
    checkCertificate_sound z351 s351 [] True.intro (by decide +kernel)
  have h352 : s352.Closed :=
    checkCertificate_sound z352 s352 [s351,s350,s348] ⟨h351,⟨h350,⟨h348,True.intro⟩⟩⟩ (by decide +kernel)
  have h353 : s353.Closed :=
    checkCertificate_sound z353 s353 [] True.intro (by decide +kernel)
  have h354 : s354.Closed :=
    checkCertificate_sound z354 s354 [s353,s352] ⟨h353,⟨h352,True.intro⟩⟩ (by decide +kernel)
  have h355 : s355.Closed :=
    checkCertificate_sound z355 s355 [] True.intro (by decide +kernel)
  have h356 : s356.Closed :=
    checkCertificate_sound z356 s356 [s355,s354] ⟨h355,⟨h354,True.intro⟩⟩ (by decide +kernel)
  have h357 : s357.Closed :=
    checkCertificate_sound z357 s357 [s356,s347,s346,s339] ⟨h356,⟨h347,⟨h346,⟨h339,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h358 : s358.Closed :=
    checkCertificate_sound z358 s358 [] True.intro (by decide +kernel)
  have h359 : s359.Closed :=
    checkCertificate_sound z359 s359 [s358] ⟨h358,True.intro⟩ (by decide +kernel)
  have h360 : s360.Closed :=
    checkCertificate_sound z360 s360 [s357,s359] ⟨h357,⟨h359,True.intro⟩⟩ (by decide +kernel)
  have h361 : s361.Closed :=
    checkCertificate_sound z361 s361 [] True.intro (by decide +kernel)
  have h362 : s362.Closed :=
    checkCertificate_sound z362 s362 [] True.intro (by decide +kernel)
  have h363 : s363.Closed :=
    checkCertificate_sound z363 s363 [] True.intro (by decide +kernel)
  have h364 : s364.Closed :=
    checkCertificate_sound z364 s364 [] True.intro (by decide +kernel)
  exact ⟨h100, h322, h360, h361, h362, h363, h364⟩

private theorem close0 : (State.power 81 121 5 2 3).Closed := allRoots.1
private theorem close1 : (State.power 81 121 5 2 5).Closed := allRoots.2.1
private theorem close2 : (State.power 81 121 5 2 6).Closed := allRoots.2.2.1
private theorem close3 : (State.power 81 121 5 2 7).Closed := allRoots.2.2.2.1
private theorem close4 : (State.power 81 121 5 2 8).Closed := allRoots.2.2.2.2.1
private theorem close5 : (State.power 81 121 5 2 9).Closed := allRoots.2.2.2.2.2.1
private theorem close6 : (State.power 81 121 5 2 10).Closed := allRoots.2.2.2.2.2.2


private theorem selectedBranches (r : ℕ) (lo : 3≤r) (hi : r≤10) (count : r+3 ≠ 7) :
    Power (3^4) (powerSum 3 4) 5 2 r := by
  interval_cases r <;> first | exact close0 | exact close1 | exact close2 | exact close3 | exact close4 | exact close5 | exact close6 | omega

end OddWeirdFourCertificateArithmetic

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro b q j value twoFive evenFive base prime coprime largest
  dsimp only
  intro bound odd abundant primitive many count deficiency remainder primeEq before after divides positive cases
  exact OddWeirdFourCertificateArithmetic.tinyImpossible (allowed:=fun n => n ≠ 7)
    OddWeirdFourCertificateArithmetic.selectedBranches value twoFive base prime
    coprime largest (by omega) odd primitive many count deficiency primeEq bound divides positive cases
