import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
The kernel checks this finite certificate by evaluating the exact integer
bounds and divisor subset residues at each leaf.

Checker, soundness proofs and transport by Maurizio Parton with Codex, taken from
the accepted proofs of the sibling steps. Uses the coordinate lemmas from #15985.
The certificate data below were generated with Claude Code.
-/

-- Credit: Maurizio Parton with Codex (checker, soundness proofs, transport)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H4.R1.H1.R1.H3.lean

namespace OddWeirdFourEightSevenSquaredFiveCertificateCoordinates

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


end OddWeirdFourEightSevenSquaredFiveCertificateCoordinates

namespace OddWeirdFourEightSevenSquaredFiveCertificateCoordinates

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

end OddWeirdFourEightSevenSquaredFiveCertificateCoordinates


/-
Tail bounds of the search calculus used by the certificate checker.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

Adapted from the verified Core module of the original search (itself extending H4,
PR #149992). This file uses it for `Power (3^4) (powerSum 3 4) 7 2 5`.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdFourEightSevenSquaredFiveCertificateCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdFourEightSevenSquaredFiveCertificateCoordinates

namespace OddWeirdFourEightSevenSquaredFiveCertificateCoordinates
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

end OddWeirdFourEightSevenSquaredFiveCertificateCoordinates

namespace OddWeirdFourEightSevenSquaredFiveCertificateCoordinates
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

end OddWeirdFourEightSevenSquaredFiveCertificateCoordinates






namespace OddWeirdFourEightSevenSquaredFiveCertificateIntervals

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


end OddWeirdFourEightSevenSquaredFiveCertificateIntervals

namespace OddWeirdFourEightSevenSquaredFiveCertificateResidues

open OddWeirdFourEightSevenSquaredFiveCertificateIntervals Finset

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

end OddWeirdFourEightSevenSquaredFiveCertificateResidues


namespace OddWeirdFourEightSevenSquaredFiveCertificateTerminal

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

end OddWeirdFourEightSevenSquaredFiveCertificateTerminal

namespace OddWeirdFourEightSevenSquaredFiveCertificateArithmetic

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

end OddWeirdFourEightSevenSquaredFiveCertificateArithmetic

namespace OddWeirdFourEightSevenSquaredFiveCertificateFloors

open OddWeirdFourEightSevenSquaredFiveCertificateCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdFourEightSevenSquaredFiveCertificateArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdFourEightSevenSquaredFiveCertificateArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdFourEightSevenSquaredFiveCertificateFloors

namespace OddWeirdFourEightSevenSquaredFiveCertificateFloors

open OddWeirdFourEightSevenSquaredFiveCertificateCoordinates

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

end OddWeirdFourEightSevenSquaredFiveCertificateFloors

namespace OddWeirdFourEightSevenSquaredFiveCertificateFloors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdFourEightSevenSquaredFiveCertificateArithmetic.primeTest p = true := by
  change (if OddWeirdFourEightSevenSquaredFiveCertificateArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdFourEightSevenSquaredFiveCertificateArithmetic.primeTest p = true
  by_cases test : OddWeirdFourEightSevenSquaredFiveCertificateArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdFourEightSevenSquaredFiveCertificateArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdFourEightSevenSquaredFiveCertificateArithmetic.primeTest_true]
  · exact OddWeirdFourEightSevenSquaredFiveCertificateArithmetic.primeTest_true p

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

end OddWeirdFourEightSevenSquaredFiveCertificateFloors

namespace OddWeirdFourEightSevenSquaredFiveCertificateArithmetic

open OddWeirdFourEightSevenSquaredFiveCertificateCoordinates OddWeirdFourEightSevenSquaredFiveCertificateFloors Finset

private def Candidate (b s q e : ℕ) : Prop :=
  (¬ ∃ S⊆b.divisors,∑ d∈S,d = s*OddWeirdFourEightSevenSquaredFiveCertificateTerminal.powerSum q e-2*(b*q^e)) ∧
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdFourEightSevenSquaredFiveCertificateTerminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdFourEightSevenSquaredFiveCertificateTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdFourEightSevenSquaredFiveCertificateTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdFourEightSevenSquaredFiveCertificateTerminal.powerSum q e := by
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

private theorem close_common {a b n s p r : ℕ} (check : OddWeirdFourEightSevenSquaredFiveCertificateResidues.closed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*OddWeirdFourEightSevenSquaredFiveCertificateTerminal.powerSum q e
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
  exact candidate.1 (OddWeirdFourEightSevenSquaredFiveCertificateResidues.closed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

private theorem close_gcd {n s p r : ℕ} (check : OddWeirdFourEightSevenSquaredFiveCertificateResidues.closed n s=true) : Search n s p r :=
  close_common check (dvd_refl _) (dvd_refl _)

private theorem close_power_gcd {n s p e r : ℕ} (check : OddWeirdFourEightSevenSquaredFiveCertificateResidues.closed n s=true) : Power n s p e r := by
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
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdFourEightSevenSquaredFiveCertificateTerminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdFourEightSevenSquaredFiveCertificateTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdFourEightSevenSquaredFiveCertificateTerminal.checkTerminal_sound check current.2.1 current.2.2.1.le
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
  OddWeirdFourEightSevenSquaredFiveCertificateResidues.closed n s || OddWeirdFourEightSevenSquaredFiveCertificateTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdFourEightSevenSquaredFiveCertificateTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdFourEightSevenSquaredFiveCertificateTerminal.lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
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
      OddWeirdFourEightSevenSquaredFiveCertificateResidues.closed n s || decide (10^21 ≤ n*cachedMinimum p (r+1)) || decide (2*n ≤ s) ||
      decide (1<p ∧ s*cachedNumerator p (r+1) ≤ 2*n*cachedDenominator p (r+1))
  | .power n s p e r =>
      OddWeirdFourEightSevenSquaredFiveCertificateResidues.closed n s || decide (0<p ∧ 10^21 ≤ (n*p^e)*cachedMinimum (p+2) (r+1)) ||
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

end OddWeirdFourEightSevenSquaredFiveCertificateArithmetic


namespace OddWeirdFourEightSevenSquaredFiveCertificateArithmetic

open OddWeirdFourEightSevenSquaredFiveCertificateCoordinates OddWeirdFourEightSevenSquaredFiveCertificateFloors ArithmeticFunction Finset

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
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdFourEightSevenSquaredFiveCertificateTerminal.powerSum q e := by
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
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdFourEightSevenSquaredFiveCertificateTerminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdFourEightSevenSquaredFiveCertificateTerminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  apply branches _ slotsLo slotsHi allowedHere ys rfl q e repeatPower fits
  simpa only [num,sumB] using candidate

end OddWeirdFourEightSevenSquaredFiveCertificateArithmetic

namespace OddWeirdFourEightSevenSquaredFiveCertificateArithmetic
open OddWeirdFourEightSevenSquaredFiveCertificateCoordinates
open OddWeirdFourEightSevenSquaredFiveCertificateFloors OddWeirdFourEightSevenSquaredFiveCertificateResidues

/-
A faster evaluator for the same certificates, with its own soundness proof.
Cheap bounds run first, the divisor table uses odd divisors only, and small
primes are read from a bitmap. Written with Claude Code.
-/

private def fbits (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => b
  | f+1, d, b => cond (Nat.beq (n%d) 0) (fbits n f (d+2) (b ||| b <<< d)) (fbits n f (d+2) b)
private def fall (g b : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => cond (Nat.beq ((b >>> (g*k)) % 2) 1) (fall g b k) false
private def fclosed (n s : ℕ) : Bool :=
  cond (Nat.ble 74 (Nat.gcd n s)) true (cond (Nat.ble (Nat.gcd n s) 3) false
    (fall (Nat.gcd n s) (fbits n 73 1 1) (146/(Nat.gcd n s)+1)))
private def fprime (p : ℕ) : Bool :=
  cond (Nat.ble 1024 p) (primeTest p) (Nat.beq ((0x28220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac >>> p) % 2) 1)
private def fadv (p : ℕ) : ℕ := cond (Nat.ble 1024 p) (advance 32 p) ((encodedAdvances >>> (11*p)) % 2048)
private def fmin : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r+1, p => Nat.rec ((fadv p)^2) (fun _ _ => fadv p * fmin r (fadv p+1)) r
private def fnum : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r+1, p => fadv p * fnum r (fadv p+1)
private def fden : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r+1, p => (fadv p-1) * fden r (fadv p+1)
private def fterm (n s p : ℕ) : Bool :=
  OddWeirdFourEightSevenSquaredFiveCertificateTerminal.checkTerminal (10^21) n s p || (fclosed n s || !(primeFast (OddWeirdFourEightSevenSquaredFiveCertificateTerminal.lastPrime n s)))
private def fsimple : State → Bool
  | .scan n s p r => Nat.ble (2*n) s || (Nat.ble (10^21) (n*fmin (r+1) p) ||
      ((Nat.ble 2 p && Nat.ble (s*fnum (r+1) p) (2*n*fden (r+1) p)) || fclosed n s))
  | .power n s p e r => Nat.ble (2*(n*p^e)) (s*powerSum p e) ||
      ((Nat.ble 1 p && Nat.ble (10^21) ((n*p^e)*fmin (r+1) (p+2))) ||
      ((Nat.ble 2 p && Nat.ble (s*p*fnum (r+1) (p+2)) (2*n*(p-1)*fden (r+1) (p+2))) || fclosed n s))
private def fhigh (n s p : ℕ) : Bool := Nat.ble (2*n*p) (s*(1+p))
private def fauto : ℕ → State → Bool
  | _, .scan n s p 0 => fterm n s p
  | 0, st => fsimple st
  | fuel+1, .power n s p e r => fsimple (.power n s p e r) ||
      (fauto fuel (.scan (n*p^e) (s*powerSum p e) (p+2) r) && fauto fuel (.power n s p (e+1) r))
  | fuel+1, .scan n s p (r+1) => fsimple (.scan n s p (r+1)) ||
      cond (fhigh n s p)
        (let high := bisectOdd (fhigh n s) p 64 0 ((Nat.sqrt ((10^21)/n)+2-p)/2+1)
         Nat.beq (high%2) 1 && (fhigh n s high && fauto fuel (.scan n s (high+2) (r+1))))
        (Nat.beq (p%2) 1 && (fauto fuel (.scan n s (p+2) (r+1)) &&
          cond (fprime p) (fauto fuel (.power n s p 1 r)) true))
private def fcheck (available : List State) : State → Certificate → Bool
  | st, .done => fauto 0 st
  | st, .automatic => fauto 16 st
  | st, .solved index => decide (available[index]? = some st)
  | .power n s p e r, .exponent fixed higher =>
      fcheck available (.scan (n*p^e) (s*powerSum p e) (p+2) r) fixed && fcheck available (.power n s p (e+1) r) higher
  | .scan n s p (r+1), .prime skip take =>
      Nat.beq (p%2) 1 && (fcheck available (.scan n s (p+2) (r+1)) skip &&
      cond (fprime p) (fcheck available (.power n s p 1 r) take) true)
  | .scan n s _ (r+1), .jump B rest =>
      Nat.beq (B%2) 1 && (fhigh n s B && fcheck available (.scan n s (B+2) (r+1)) rest)
  | _, _ => false

private theorem fbits_sound {n : ℕ} (nPos : 0 < n) : ∀ (f d b : ℕ), 0 < d →
    (∀ u, b.testBit u = true → ∃ S ⊆ n.divisors, (∀ x ∈ S, x < d) ∧ ∑ x ∈ S, x = u) →
    ∀ u, (fbits n f d b).testBit u = true → ∃ S ⊆ n.divisors, ∑ x ∈ S, x = u := by
  intro f
  induction f with
  | zero =>
    intro d b _ inv u hit
    obtain ⟨S,sub,_,total⟩ := inv u hit
    exact ⟨S,sub,total⟩
  | succ f ih =>
    intro d b dPos inv u hit
    have weaker : ∀ u, b.testBit u = true →
        ∃ S ⊆ n.divisors, (∀ x ∈ S, x < d+2) ∧ ∑ x ∈ S, x = u := by
      intro v hv
      obtain ⟨S,sub,small,total⟩ := inv v hv
      exact ⟨S,sub,fun x hx => (small x hx).trans (by omega),total⟩
    rw [fbits] at hit
    cases test : Nat.beq (n%d) 0 with
    | false =>
      rw [test] at hit
      exact ih (d+2) b (by omega) weaker u hit
    | true =>
      rw [test] at hit
      refine ih (d+2) (b ||| b <<< d) (by omega) ?_ u hit
      intro v hv
      simp only [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
        decide_eq_true_eq] at hv
      rcases hv with old | ⟨le,new⟩
      · exact weaker v old
      · obtain ⟨S,sub,small,total⟩ := inv _ new
        have fresh : d ∉ S := fun h => (lt_irrefl d) (small d h)
        have dvd : d ∣ n := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true test)
        refine ⟨insert d S,?_,?_,?_⟩
        · exact Finset.insert_subset (Nat.mem_divisors.mpr ⟨dvd,nPos.ne'⟩) sub
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · omega
          · exact (small x hx).trans (by omega)
        · rw [Finset.sum_insert fresh,total]
          omega

private theorem fall_sound {g b : ℕ} : ∀ {m : ℕ}, fall g b m = true → ∀ k < m, b.testBit (g*k) = true := by
  intro m
  induction m with
  | zero => intro _ k hk; omega
  | succ m ih =>
    intro check k hk
    rw [fall] at check
    cases test : Nat.beq ((b >>> (g*m)) % 2) 1 with
    | false => rw [test] at check; exact absurd check (by simp)
    | true =>
      rw [test] at check
      by_cases same : k = m
      · subst same
        have bit := Nat.eq_of_beq_eq_true test
        rw [Nat.testBit_eq_decide_div_mod_eq,← Nat.shiftRight_eq_div_pow]
        exact decide_eq_true bit
      · exact ih check k (by omega)

private theorem fclosed_sound {n s b E : ℕ} (checked : fclosed n s=true) (prefixDivides : n∣b) (bPos : 0<b)
    (pos : 0<E) (small : E<147) (divides : n.gcd s∣E) : ∃ S⊆b.divisors,∑ d∈S,d=E := by
  have nPos : 0 < n := Nat.pos_of_dvd_of_pos prefixDivides bPos
  have base : n.gcd s∣b := (Nat.gcd_dvd_left _ _).trans prefixDivides
  rw [fclosed] at checked
  cases large : Nat.ble 74 (Nat.gcd n s) with
  | true => exact singleDivisor bPos small pos (Nat.le_of_ble_eq_true large) base divides
  | false =>
    rw [large] at checked
    cases tiny : Nat.ble (Nat.gcd n s) 3 with
    | true => rw [tiny] at checked; exact absurd checked (by simp)
    | false =>
      rw [tiny] at checked
      have gPos : 0 < n.gcd s := Nat.gcd_pos_of_pos_left _ nPos
      obtain ⟨k,rfl⟩ := divides
      have kBound : k ≤ 146/n.gcd s := (Nat.le_div_iff_mul_le gPos).mpr (by
        rw [Nat.mul_comm]; omega)
      have hit := fall_sound checked k (Nat.lt_succ_of_le kBound)
      obtain ⟨S,sub,total⟩ := fbits_sound nPos 73 1 1 (by decide) (by
        intro u hu
        have eq := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hu
        subst eq
        exact ⟨∅,Finset.empty_subset _,by simp,by simp⟩) _ hit
      exact ⟨S,sub.trans (Nat.divisors_subset_of_dvd bPos.ne' prefixDivides),total⟩

private theorem fclose_common {a b n s p r : ℕ} (check : fclosed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*OddWeirdFourEightSevenSquaredFiveCertificateTerminal.powerSum q e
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
  exact candidate.1 (fclosed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

set_option maxRecDepth 100000 in
private theorem bitmapChecked : (List.range 1024).all (fun p =>
    Nat.beq ((0x28220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac >>> p) % 2) 1 == primeFast p) = true := by decide +kernel

private theorem fprime_eq (p : ℕ) : fprime p = primeFast p := by
  rw [fprime]
  cases test : Nat.ble 1024 p with
  | true =>
    have large := Nat.le_of_ble_eq_true test
    simp only [cond_true,primeFast,if_neg (not_lt_of_ge large)]
  | false =>
    have small : p < 1024 := by
      by_contra! large
      rw [Nat.ble_eq_true_of_le large] at test
      exact absurd test (by simp)
    exact eq_of_beq (List.all_eq_true.mp bitmapChecked p (List.mem_range.mpr small))

private theorem fadv_eq (p : ℕ) : fadv p = advance 32 p := by
  rw [← cachedAdvance_eq,fadv]
  cases test : Nat.ble 1024 p with
  | true =>
    have large := Nat.le_of_ble_eq_true test
    simp only [cond_true,cachedAdvance,if_neg (not_lt_of_ge large)]
  | false =>
    have small : p < 1024 := by
      by_contra! large
      rw [Nat.ble_eq_true_of_le large] at test
      exact absurd test (by simp)
    simp only [cond_false,cachedAdvance,if_pos small,tableAdvance]

private theorem fmin_eq (r p : ℕ) : fmin r p = minimum p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih =>
    cases r with
    | zero => simp only [fmin,minimum,fadv_eq]
    | succ r => simp only [fmin,minimum,fadv_eq] at ih ⊢; rw [← ih]

private theorem fnum_eq (r p : ℕ) : fnum r p = numerator p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [fnum,numerator,fadv_eq,ih]

private theorem fden_eq (r p : ℕ) : fden r p = denominator p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [fden,denominator,fadv_eq,ih]

private theorem fterm_sound {n s p : ℕ} (verified : fterm n s p = true) : Search n s p 0 := by
  simp only [fterm,Bool.or_eq_true] at verified
  rcases verified with arithmetic | common | composite
  · exact terminal_sound (by simp only [terminal,arithmetic,Bool.or_true,Bool.true_or])
  · exact fclose_common common (dvd_refl _) (dvd_refl _)
  · exact terminal_sound (by simp only [terminal,composite,Bool.or_true])

private theorem fsimple_sound {st : State} (verified : fsimple st = true) : st.Closed := by
  cases st with
  | scan n s p r =>
    simp only [fsimple,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,fmin_eq,fnum_eq,fden_eq] at verified
    rcases verified with high | size | ⟨positive,low⟩ | common
    · exact close_high high
    · exact close_size size
    · exact close_low positive low
    · exact fclose_common common (dvd_refl _) (dvd_refl _)
  | power n s p e r =>
    simp only [fsimple,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,fmin_eq,fnum_eq,fden_eq] at verified
    rcases verified with high | ⟨positive,size⟩ | ⟨positive,low⟩ | common
    · exact close_power_high high
    · exact close_power_size positive size
    · exact close_power_low positive low
    · intro a _
      exact fclose_common common (dvd_mul_right _ _) (dvd_mul_right _ _)

private theorem odd_of_beq {p : ℕ} (h : Nat.beq (p%2) 1 = true) : Odd p :=
  Nat.odd_iff.mpr (Nat.eq_of_beq_eq_true h)

private theorem fauto_sound {fuel : ℕ} {st : State} (verified : fauto fuel st = true) : st.Closed := by
  induction fuel generalizing st with
  | zero =>
    cases st with
    | power n s p e r => exact fsimple_sound verified
    | scan n s p r =>
      cases r with
      | zero => exact fterm_sound verified
      | succ r => exact fsimple_sound verified
  | succ fuel ih =>
    cases st with
    | power n s p e r =>
      simp only [fauto,Bool.or_eq_true,Bool.and_eq_true] at verified
      rcases verified with simple | branch
      · exact fsimple_sound simple
      · exact split_power (ih branch.1) (ih branch.2)
    | scan n s p r =>
      cases r with
      | zero => exact fterm_sound verified
      | succ r =>
        simp only [fauto,Bool.or_eq_true] at verified
        rcases verified with simple | branch
        · exact fsimple_sound simple
        · cases upper : fhigh n s p with
          | true =>
            simp only [upper,cond_true,Bool.and_eq_true] at branch
            exact split_jump (odd_of_beq branch.1) (Nat.le_of_ble_eq_true branch.2.1) (ih branch.2.2)
          | false =>
            simp only [upper,cond_false,Bool.and_eq_true] at branch
            apply split_prime (odd_of_beq branch.1) (ih branch.2.1)
            intro prime
            have isPrime : fprime p = true := (fprime_eq p).trans ((primeFast_true p).mpr prime)
            exact ih (by simpa only [isPrime,cond_true] using branch.2.2)

private theorem fcheck_sound (cert : Certificate) (st : State) (available : List State)
    (known : KnownClosed available) (verified : fcheck available st cert = true) : st.Closed := by
  induction cert generalizing st with
  | done => exact fauto_sound (by simpa only [fcheck] using verified)
  | automatic => exact fauto_sound (by simpa only [fcheck] using verified)
  | solved index =>
    simp only [fcheck,decide_eq_true_eq] at verified
    exact closed_at known verified
  | exponent fixed higher ihFirst ihSecond =>
    cases st with
    | scan n s p r => simp [fcheck] at verified
    | power n s p e r =>
      simp only [fcheck,Bool.and_eq_true] at verified
      exact split_power (ihFirst _ verified.1) (ihSecond _ verified.2)
  | prime skip take ihFirst ihSecond =>
    cases st with
    | power n s p e r => simp [fcheck] at verified
    | scan n s p r =>
      cases r with
      | zero => simp [fcheck] at verified
      | succ r =>
        simp only [fcheck,Bool.and_eq_true] at verified
        apply split_prime (odd_of_beq verified.1) (ihFirst _ verified.2.1)
        intro prime
        have isPrime : fprime p = true := (fprime_eq p).trans ((primeFast_true p).mpr prime)
        exact ihSecond _ (by simpa only [isPrime,cond_true] using verified.2.2)
  | jump B rest ih =>
    cases st with
    | power n s p e r => simp [fcheck] at verified
    | scan n s p r =>
      cases r with
      | zero => simp [fcheck] at verified
      | succ r =>
        simp only [fcheck,Bool.and_eq_true] at verified
        exact split_jump (odd_of_beq verified.1) (Nat.le_of_ble_eq_true verified.2.1) (ih _ verified.2.2)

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


private def s0 : State := .power 3969 6897 29 2 4
private def z0 : Certificate := (decode 4096 0xf1eb1e7bcf3d567aab7aadeb78f3cf1ef5574fbb379e3d55bd561edeb37aaac7bdbd55bc79ef5558f3de3c7bd555b3eecde78f3d555bd561edeb37bd5558f3c78f7aaacf556679e3cf555d3eecde78f55678f7aaacf7b7aaacf3d9eb3d59bdedeaaac79eb7aab).1
private def s1 : State := .scan 3969 6897 29 5
private def z1 : Certificate := (decode 4096 0xfbc79ef3cf55bd56f558f0f6f59bd55663cf1e7aadeab0f1ef5574fbb379e3d55bd5663cf3d559bcf1ef555663cf55999ef567aab1ef59bccf5bd66f5558f33d6556f1ef6558f565).1
private def s2 : State := .scan 2829897 5296896 37 3
private def z2 : Certificate := (decode 4096 0x3cf0f3de3cf7aaaaab77dd9e3d55567bde3cf1e1e7bcf7aaaaaaaaab43f766f1e7bc79ef555556efbb3c78f55555663cf78f3c7879ef55555555581fbb379ef1e78f0f3def555555555607eecc3cf78f3deaaaaaddf7666f1e7bc79e3d55555576fbb3c0f7aacccc79bdeaaaaaac0f78f3de3d555556afbb7acc3de3cf78f7aaaaaab57dd98f78f3de3deaaaaaad5f7679e3de3deaaaac5f7663cf555599ec1e3deaaacdeaccf1e7aab31e66f5559ef66f555).1
private def s3 : State := .scan 76772367 144174888 31 3
private def z3 : Certificate := (decode 4096 0x78f3def07bc78f3cf5555555590feecf1e3de3cf0f3deaab0f6f555555555555663cf3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb5fdd9e3c79e3c7bc1ef3de0781e7bcf1ef078f1ef5555555555555555555555555555e8feeccf1ef5580feecc79e3de0f78f1e78f1ef07bcf781ef5555555555555555555555677eecf79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaab4bf7663c7bde3cf1e1e7bcf7aaaaaaaaab43f766f1e7bc7bd559bcc79eaac7aaaaaaaaaaaac79ef3c7879ef3de783d5555555555f1fbb3c78f0f3deaab7aaaaaab33cf0f3de7bcf01e78f7aaaaaaaaaaaaad4fdd9bc79e3c3cf79ef3c1eaaaaaaaaaaab23f7678f1ef1e7bd555987bd5663cf556f55555567bcf3de3cf1e1ef555555557efbb1e3cf78f3deaaaaabb7dd98f0f66f5555598f1e7aaab33c7bc79ef1ef5555556afbb31e3deaaaacf1ef559bd5555).1
private def s4 : State := .scan 91287 165528 29 4
private def z4 : Certificate := (decode 4096 0x1ef1e7bc79e3de0f78f1e78f1ef07bdeaaaaaaaaaaaaaaaaab3bf7678f1ef07bc79ef55556787bd563deaaaaaaaaaaaac79ef1e78f0f3de7bcf0f55555555555647eecf1e3c3deab7aaaaaab3c78f556f555599fb378f3de79ef1e78f0f7aaaaaaaabf7dd9e3d555679edeaaac783de3cf78f7aaaaaaf5f767ab3783c7bd5559bd5bd55598fab1e0f1ef555bd66f5660f3d56f59bcf1ef555bd66f3cdeadeab3def6f599555).1
private def s5 : State := .scan 48290823 87729840 29 4
private def z5 : Certificate := (decode 4096 0x1ef3cf78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaab71fdd9e3c7bc79e1e7bd5560f7ab7aaaaaaaaaaab07dd8f3def0f3de7bcf01e78f7aaaaaaaaaaaabd3f7678f1e1e7bc7aaaab7aaaaaab3de78f3d555bd555667b31e79e78f0f3de7bcf07aaaaaaaaaaaba3f766f3de3cf1e1e7bdeaaaaaaaab83f7678f0f66f5555559ef78f3de3cf7aaaaaaedf767ab37878f78f7aaaab17dd98f7aaadeaaac79ef78f7aad9f76f59bd5bd55).1
private def s6 : State := .scan 1110688929 2017793217 29 4
private def z6 : Certificate := (decode 4096 0x79ef5583eec1ef3d559e7b7aaaade3cf79ef07bc78f3c78f783de7bc0f03cf79ef5555555555555555555555555a0feecf1e3de0f78f3deaaaacf0f7aac3dbd5555555555558f3de78f0f3de7bcf07aaaaaaaaaabe3f7678f1e1e7bd556f55555567bcf1e7aaab7aaaac7ac79ef3de3cf1e1e7bd55555555c1fbb3de3cf78f3deaaaaabb7dd8f0f6f5555559ef3c78f7aaab1eaadeaaac79ef3d6f55bd55).1
private def s7 : State := .power 1147041 2117379 37 1 3
private def z7 : Certificate := (decode 4096 0x1e7bcf1e3c3cf1e1e7bcf7bd55555555647eec79ef0f6f55555555567aab33def1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01ef5555555555555555555555555555555555d4feecf1e07879ef3de783d555555555c9fbb379e3c3cf79ef3c1eaaaaaaaaaaf8fdd8f1e3cf1e1e7bd555555566f1e7bd58f66f555555555559bcf1e3c79e3c3cf79ef7aaaaaaaaac8fdd99e3cf1e1ef555555787eecdef1e78f0f3de7bdeaaaaaaaaab43f763cf78f3deaaacde3cf59eaaaaaaaaab3c78f78f3d55bd66f7aaaaaab).1
private def s8 : State := .scan 35558271 67756128 43 3
private def z8 : Certificate := (decode 4096 0x1e3c7bc79e7879ef3de780f3cf555555555557a7eec1e3c3cf79ef3c07bd5555555555559e3c3cf555555555555556679e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf0f5555555555555555555555555555555555555555555555555555555befeecc78f0f3c7bc1ef1e3cf1e3de0f79ef03d5555555555555555555555edfbb378f3de1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f766f1e1e7bcf79e03cf1eaaaaaaaaaaaab93f763ccf1e1e7bcf79e07aaaaaaaaaaab3c7879ef3de787aaaaaaaaab301e7bcf7aaaaacc3cf7aaaaaaaaaaaaaaacf1e1e7bcf0f5555697eecde3c79e3c3cf7aaaaaad8fdd9bc79e3c3cf79ef3c3d5555555555563cf1e1e7bcf7aaaaaaab1ecdeaaaaaaaaacc78f78f1e3deaacde3deab3d55559bc7bd555555).1
private def s9 : State := .scan 35558271 67756128 37 3
private def z9 : Certificate := (decode 4096 0x78f1ef1e7bc03cf1ef07bdeaaaaaaaad6fdd9e3c3cf1ef3c079e3deaaaaaaaab3c780f3cf5555556783d555555555555555555f3eecde3c783cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad57f766f1e78f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555703fbb378f79e03cf1ef07bc78f3c78f79eaaaaaaaaaaaaaaaaaababf7679ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaaf2fdd98f79ef3de780f3c7bc1ef1e3d5555555555555555f9fbb30f1e7bcf01e78f7aaaaaaaaab379ef3c079e3d555555559ef3c0f555580f5566f55555555555555555b3eecf79e3c7bc787bdeaf2fdd9bcf79ef3c079e3de0f78f1e7bd5555555555555555585fbb1e1e7bcf79e03cf1ef1eaaaaaaaaaaaaaccfdd8787bd556a7eecc7879ef3deadeaaaaaaaaaaaaaaab37d5).1
private def s10 : State := .scan 964661481 1844237109 43 3
private def z10 : Certificate := (decode 4096 0x79e3c7bcf1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01ef5555555555555555555555555555555555653fbb1e3cf3d56f7eecde0f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaab5bf763cf79e03cf1ef07bc78f3cf5555555555555555797eec7bcf79e1eaaaab8bf766079ef3deaaabb3f7661e7bcf79e03deaaaaaacf79e0f5556f5555555555555555583c7bc79e7bcf79e03cf1ef07bd555555555555c5fbb01e7bcf79e03cf1ef07bd55555555555555667eecf1e1e78f7bd567bdeaaaaaaaaaaaaaaab31e03c3cf79ef3c079e7aaaaaaaaaaaab93f763cf0f3c7879ef3deaaaaaaaab078f0f7aaaaadeaaaaacde3c78f3c7879ef555555559bc79e3c3deaaaaaac79e7aac7b37aaaaaac781ef558f7aab378f56f55555555).1
private def s11 : State := .scan 964661481 1844237109 31 3
private def z11 : Certificate := (decode 4096 0xf1e78f0f3def1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf55555555555555555555555555555555555555555555555555555555b07fbb3de7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabadfdd9e01e0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03d5555555555555555555555555555555555555ccfeecf1ef07878f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555556079e3c7bc1ef3de0781e7bcf1ef07bd5555555555555555555555560f1e3de0f79ef03c0f3de78f7bd5555555555555555555678f1ef078f781eaaaacf01eaab3d5555555555555555555555555555555647eec78f7bde781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3d555555555555555555555555555555555555555555555555555555555555555555574dfeec79ef1e78f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab29fdd9e3c3cf780f3c7bc1ef1e3cf1e3de0f79ef5555555555555555555558dfbb3de780f3c7bc1ef1e3cf3d5555555555555559e00f1ef07bdeaaaaaacf1eaaaaaaaaaaaaaaaaaaaad5f7678f1ef1e78f78f1e7bd5555588feec3cf1ef07bc78f3deaaaaaaaaaadefdd9e3c3cf1ef3c079e3de0f7aaaaaaaaaaaacf1e03cf1ef1eaaaaaaaab3c0f5555555555555555555f3eecdf555).1
private def s12 : State := .scan 1147041 2117379 29 4
private def z12 : Certificate := (decode 4096 0x1e3cf5559dfb31eb1e7bcf1e3de3cf0f3de7bcf01e78f783def555555555555555d9fbb03c3cf79ef3c079e3deaaaaaaaaaaaaae4fdd9e3c3cf7bd5555555555555559e3c7bcf55555555661fab1f3de079ef3de780f3c7bd55555555555667eecc783cf78f3c787bd55555555fbeecde3cf78f3deaaaaab1e3c7aacde7adeaaaaaaab078f7bd555663c7bd5555667b33c7878f3de3d555566f3d555598f1eaaab3d5555).1
private def s13 : State := .scan 331494849 612046677 29 4
private def z13 : Certificate := (decode 4096 0x3de07bd5abeecf3c7bd56cfbb3c78f555555566f1ef1e3de3cf78780f3c7bc1ef1e3cf1e3def555555555555555557d7eecf1e1e78f79e03cf3d5555555678f01ef555559eaaaaaaaaaaaaaaaad9f763cf1eaab379e3c7bc79e3c3cf79ef3c079e3deaaaaaaaaaaaab53f760f1e1e7bcf79e0f555555555559e3c3cf5555555555555560f5663c7aaaaaaac78f7acde78f1ef7bc79e3c3cf79ef555555555687eec79ef0f6f55555555567bd5560f1e7aaab7acdef6f5555).1
private def s14 : State := .scan 670761 1262151 47 4
private def z14 : Certificate := (decode 4096 0x3c7878f3de3deaaaaacde3cf7879ef3de780f3c7bc1ef55555555555555599fbb1ef1e1e7bcf79e03cf3d555555555555627eecf1e1e7aaaaaaaab0fc9fbb0f6f5566f1e78f0f3de7bcf0f5555555555679eaaac7bd5555555598f1ef1e3deb378f3c787bd5555558f3deadeaaac7bd66f1ef6f55bd55566f1e7bc7ab7acdef55bd55555).1
private def s15 : State := .scan 28842723 55534644 67 3
private def z15 : Certificate := (decode 4096 0x7b33cf01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaab6bf766f3de780f3c7bc1ef1e3cf1eaaaaaaaaaaaaaaaabcbf763cf3de7bcf01e78f783de7aaaaaaaaaaaaaaadcfdd9e1e7bcf79e03cf1ef07bd55555555555555667eecc079ef3de780f3cf55555555555661e3cf79e1eaaaab379ef7b7aaaaaaaaaaacf79ef3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaaac2fdd8f7879ef3de780f3c7bc7aaaaaaaaaaaaaaf4fdd9e3c3cf7bd555555559bc78f0f3de7bcf01e78f5555555555555c9fbb07879ef3de780f7aaaaaaaaaaab301e7bcf79e1eaaaaaaab30f1e7bd566f555555563c1e1e7bcf79e1eaaaaaaaaacc079ef3deaaaab30f3deaaaaab0f59bd5555).1
private def s16 : State := .scan 28842723 55534644 47 3
private def z16 : Certificate := (decode 4096 0xf78f3de7bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c7bd5555555555555555555555555555555555555555555555555555557a9feec79e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf0f5555555555555555555555555555555555555555555555555555555befeecf1e1e7bcf3de0f78f1e78f1ef07bcf781e079ef3c7bd5555555555555555555555555783fbb3c01e3de0f78f1e78f1ef07bcf7bd5555555555555555559e3de0f0f1e7bd555581ef558f7aaaaaaaaaaaaaaaaaaaaaaaaaaedf7663c7bc79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f5555555555555555555555555555555c4feecf7bde0f78f1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaf07f763c3cf1ef07bc78f3c78f783de7bc0f55555555555555555555557b7eecf1e1e7bcf1e03cf1ef55555556783d55555555555555566f1f55555).1
private def s17 : State := .scan 1127549241 2174686173 43 3
private def z17 : Certificate := (decode 4096 0xf1e78f0f3de79ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab6dfdd9e001ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad67f7678f783c3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaab03cf1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaaab1e78f1ef078f781eaaaacf01eaab3d5555555555555555555555555555555647eec3de3cf1e1e7bd55555555c1fbb31e1e3cf78f3c7879eaaaaaaaaaacde3cf7bcf1ef07bc78f3c78f783de7bc0f03d555555555555555555555556f7eec7bc079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaabebf7678f0f3de78f01ef555559eaaaaaaaaaaac78f559bc79ef3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaab0bf7678f0f3de79edeaaaaaaaaac79e3c3cf7bd555555bd555555555).1
private def s18 : State := .scan 24818157 47961738 67 3
private def z18 : Certificate := (decode 4096 0x7bdeab33cf79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaee7f766f1e3de3c79e3c7bc1ef3de0781e7bcf1ef078f5555555555555555555555555555f0feecf3de0f78f1e78f1ef07bcf781e079ef3c7bd55555555555555555555555555a0feecc0f3c7bc1ef1e3cf1e3de0f79ef03d555555555555555555555677eecc3c3de780f3c7bc1ef1e3cf3d5555555555555555e5fbb379ef3c079e3de0f78f1ef555555555555559e03cf1ef7aaab0f59bd55555555555555559ef1e3de0f78f1e78f1ef07bcf781e079ef555555555555555555555555c0feecf1e1e7bcf1e03cf1ef07bd55555555559e01edeaaaaaaaaaaaaaacde3cf3de780f3c7bc1ef1e3cf3d5555555555555555e5fbb30f3de7bcf01e78f783de3c7aaaaaaaaaaaaaaaabf3f7661e3cf79e03cf1ef55555555566f3de781eaaab3deaaaaaaaab07879ef3c787aaadeaaaaaab301e7bcf3dbd555559879e6f555555555).1
private def s19 : State := .scan 1067180751 2110316472 151 2
private def z19 : Certificate := (decode 4096 0xf781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab15fdd8f03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf17f763de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f7bd555555555555555555555555555555555555555fcfeec3de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaee7f7661e0f79ef03c0f3de78f783c78f1ef1e7bd5555555555555555555555555ccfeecc7bc1ef3de0781e7bcf1ef078f1e3de3cf78f5555555555555555555555558f03c0f3de78f783deaaaaaaaaaaaaab3781e079ef3c7bc1e3c78f78f3def55555555555555555555560781e7bcf1ef078f1ef55555555555556078f66f3c7bc1ef5555559e3cf6f55555555555555555555555).1
private def s20 : State := .scan 24818157 47961738 43 3
private def z20 : Certificate := (decode 4096 0x3de1e7bcf79e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c07bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555568dfeecf01e1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01ef5555555555555555555555555555555555555555555555555555555555555555b87fbb079ef0780f3de780f1e1eaaaaaaaaaaaaaaaaabe0ff7663de0f3f5555555555555557a7eecf1e3de3c7bc1ef1e78f0f3de781e1e7879e3c1eaaaaaaaaaaaaaaaaaaaaaaaaab72ff767bc783cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad57f7678f0f3de78f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaabbbf767803c7bc1ef1e3cf3d5555555555678f783cf6f5555555555555555555555566f1f555555).1
private def s21 : State := .scan 41719321917 82638074574 151 2
private def z21 : Certificate := (decode 4096 0x78f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf13fdd83cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe8ff763cf1e3de0f1ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf5fdd9e0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e7bd5555555555555555555555555555555555555555555555eafeec003cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf1e3de0f1e3c7bc79ef0780f3de780f1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaac1e3c78f0f3de0f07aaaaaaaac1ef1eaab3c3d5bd555555555555555555555555555555555).1
private def s22 : State := .scan 20793591 40388832 79 3
private def z22 : Certificate := (decode 4096 0xf3cf3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e787bd55555555555555555555555555555555555555555555555dafeecc0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c7bd5555555555555555555555555555555555555673fbb30f1ef1e3cf1e3de0f79ef03c0f3de78f783cf55555555555555555555555555723fbb379ef1ef07bc78f3c78f783de7bc0f03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaae07f76780f3c7bc1ef1e3cf1e3de0f79eaaaaaaaaaaaaaaaaac1ef07bc78f3c78f7bd555555555555663de0f78f1e79eaaaab1eaaaaaaaaaaaaaaaaaaac1e1e7bcf1e78f783de3c79e3c7bc1ef3de07bd555555555555555555555777eecf0078f783de3c79e7aaaaaaaaaaacf1ef079ecf555555555555555555980f3de78079e3de0f78f1e78f1ef07bdeaaaaaaaaaaaaaaaaaaab1bf767803c7bc1ef1e3cf7aaaaaaaaaab3c7bc3d555555555555559878f3c780f3c7bc1ef1e3deaaaaaaaaaaaaab3c01e3deaab7aaaaaaacde7bcf01e7acf7aaaaaacf3d555555555).1
private def s23 : State := .scan 1517932143 2988773568 79 2
private def z23 : Certificate := (decode 4096 0x1e3c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bd555555555555555555555555555555555555555555555555555555555555555555555555689feecf0780f3de780f1e0f79e3c3c78f3c7879e1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaec3fdd983c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab4dfdd98787bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3cf555555555555555555555555555555555555f4feecde7bcf1e78f1ef07bcf781e079ef3c7bc1e3c7bd55555555555555555555555555598feecf01e78f783de3c79e3c7bc1ef3de0781ef55555555555555555555555560f783de3c79e3c7bc1ef3de07bd5555555555555555555598f783de3c79e3c7bcf5555555563c79e3d55563cf1eaac3d663d55555555555555555555555).1
private def s24 : State := .scan 1393170597 2746440576 89 2
private def z24 : Certificate := (decode 4096 0x781e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaabf8ff7661e1ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f5555555555555555555555555555555555555fafeecde7bcf79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaee7f76780f1e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaf47f763de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaae47f7663de0f78f1e78f1ef07bcf781e07bd5555555555555555558f1e78f1ef07bcf781e7aaaaaaaaaaaaaab1e78f1ef07bcf781ef55555555555560f1ef07bcf78f5555555556607bc1ef3def55555559bd555555555555555555555).1
private def s25 : State := .scan 20793591 40388832 67 3
private def z25 : Certificate := (decode 4096 0x1ef1eab43f7667bde3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bc003cf783c0f783c3c78f1e00f1e7bc0f0781e1e01e03c79ef3de0f03c78f007bc03de003c7878f3de7878f07bc1e03c1e3c0f79ef0781ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555568c7feec78f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadc1ff767be35feeccbf5555567bc78f07bc1ef1e78f0f7aaaaaaaaaaaaab92ff7678f0f3de7878f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d555555555555555555555555555555555e4feecf00f07bc78f3c78f783de7bc0f03cf79e3def5555555555555555555555555590feecf1ef07878f3c78f783de7bc7aaaaaaaaaaaaab03cf1e3de0f79ef555555555560f1e3def555559e7aaaaaaaaaaaaaaaaaaaaaaaaacde1fab1f555).1
private def s26 : State := .scan 45933042519 91157593824 131 2
private def z26 : Certificate := (decode 4096 0xf1ef07bc78f3c78f783cf0f3c3c1ef07bc7aaaaaaaaaaaab82ff7679e3c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaab6cff7600f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaba4ff76079e01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef5555555555555555555555555555555691feecf1e3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad43fdd83c78f1e1e7bc1e03cf79e03c783de78f0f1e3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc1e03cf79e03c783de78f0f1e3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaacf03c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3c3c7aaaaaaaaaaaaaaacf003c1ef3c787bd5555555558f07bcf3d55555555555555555555555555555555555555555555555555555555).1
private def s27 : State := .scan 894124413 1777108608 313 2
private def z27 : Certificate := (decode 4096 0xf1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef5555555555555555555555555555555555555555555555555555555555555555555555555a27fbb3c00f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f07bd55555555555555555555555555555555555555555555555555555555555555558f07bcf1e03c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e1e0f783de3cf1e1e7bcf03c3cf3d5555555555555555555555559e00f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaac1e07bc79e3c3cf79e07bd5555555555555560f783c7879ef3cf555555559e3c1ecf5555555555555555555555555555555555555).1
private def s28 : State := .scan 894124413 1777108608 241 2
private def z28 : Certificate := (decode 4096 0x78f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab36ff760f1e3c783cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555685feec3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555679feecf3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f0f55555555555555555555555555555555555555555555555555555555555555555555555555555555555b67fbb0780f3df555555555555555555).1
private def s29 : State := .scan 894124413 1777108608 199 2
private def z29 : Certificate := (decode 4096 0x7bde0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555792ffbb03cf781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555f13feec0f3de03c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf81ff7678f7d5555555555).1
private def s30 : State := .scan 20793591 40388832 43 3
private def z30 : Certificate := (decode 4096 0x3cf3c78f783de3c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f03de0f0f1e3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb37fdd9f7eaaaaaaaaafc7f7678fdfdfbb31e3de3c3cf79e78f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab24ff7678078f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf37f7678f783cf07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f555555555555555555555555555555555555ccfeec3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c07bd555555555555555555555555555555555753fbb0f1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab49fdd9e3c7bc1e3de0781e7bcf1ef07bd555555555555556780f03cf79e3de1eaaaaaaaaaaaac003cf79e3deaaaaaaac0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab13f766f1f555555).1
private def s31 : State := .scan 769362867 1534775616 829 2
private def z31 : Certificate := (decode 4096 0x3c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e03cf1e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf3d5555555555555555555555555555555555555555555555555555555555559e00f79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf79e001e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c01e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e1e78f1e00f1e3c3c781e78f783de3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaab3c78f0f0079e3de0f78f07bc1ef5555555555555555601e3de0f78f7aaaaaaaacf1ef079ecf5555555555555555555555555555555555555555555555555555).1
private def s32 : State := .scan 769362867 1534775616 733 2
private def z32 : Certificate := (decode 4096 0xf0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555dcbfeec79e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad25ff7601ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555f8bfeecf0f3c003c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0781ef078f783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3df555555555555555555555555).1
private def s33 : State := .scan 769362867 1534775616 631 2
private def z33 : Certificate := (decode 4096 0x78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bd555555555555555555555555555555555555555555555555555555cfbfeec1ef3c78f1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c3d555555555555555555555555555555555555555555555555555555555555555557d6ffbb001e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd37fdd9e3c000f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabdd7fdd83c0f01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb57fdd83c3c7d5555555555555555555555555).1
private def s34 : State := .scan 670761 1262151 31 4
private def z34 : Certificate := (decode 4096 0x1ecccf7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef0f0f03cf1e3de3c0f07807aaaaaaaaaaaaaaaaaaaabca3ff760f1e3de079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaace0ffdd878f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab483ff767bc1bfaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab82ff7678f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f3d555555555555555555555555555555555555566bfbb35fd560fbb1e7bcf3de7bcf03d5555555b9fbb3c78f783de3cf1e1e7bcf1e0f5556783d555555555555567bc1e3c3cf79e3c3d556f555555559e7aaaaaaaaaaaab33cf79e03cf1ef07cfeaaaaaaaaaaaf2fdd98feacfbf663c78f783c783d556d7eec1ef3de787aaaaab0bf7678f0f3def5555555556783c3cf79ef7aaaaabd3f7678f0f3d55555560f3d56f555555555663f59f5555).1
private def s35 : State := .scan 113358609 213400077 47 4
private def z35 : Certificate := (decode 4096 0x78f5558f1ef1e0f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaaad6fdd9ef3de780f3c7bc1ef1e3cf3d5555555555555555e5fbb079ef3de780f3c7bc1ef7aaaaaaaaaaaaaab73f7678f0f3de7bdeaaaaaaaaaaaac79e0f3de7bcf01e78f783deaaaaaaaaaaaaaab33f761e3c3cf79ef3c079e7aaaaaaaaaaaaac4fdd9e3c3cf555555556781e3c3cf79ef3c3d55555555559e7aaab1ef5555555563c7bc7bcf1e1e7bcf79e0f55555555555b1fbb3c3cf1e1e7bcf7bd55555555583c7879ef555555bd555563cf0f3c787bd55555583deadeaaacf07b7aadeaaab783c3cf7aaac3dbd5559e0f6f55bd55583cf6f55bd55555).1
private def s36 : State := .scan 4874420187 9389603388 59 3
private def z36 : Certificate := (decode 4096 0x1ef79ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadd7f763c78f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d555555555555555555555555555555555e4feecf783de3c79e3c7bc1ef3de0781e7bcf1ef0f555555555555555555555555555d0feec0f3c7bc1ef1e3cf1e3de0f79ef03d555555555555555555555677eecf1e1e7bcf1e03cf1ef55555556781eaaaaaaaaaaaaaaaade3cf1e78f1ef07bcf781e079ef3c7bc1e3c78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc7f767bde3de0f78f1e78f1ef07bcf781e079ef555555555555555555555555603fbb003cf1ef07bc78f3c78f783de7bd55555555555555555555637eecf1e1e3cf79e03cf1ef5555555556f3c780f3cf555555600f7aaaadeaaaaaaaaaaaaac79ef3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaadafdd83de7bcf01e78f783de3c7bd555555555555555585fbb3c7878f3de783d55555bcf3d9eaaaaaaaaaaacf07879ef3de780f3c7bc7aaaaaaaaaaaaaaf4fdd9e3c3c79ef55bdeaaaaaaab078f0f3d55555bd55555).1
private def s37 : State := .scan 4194268533 8109202926 61 3
private def z37 : Certificate := (decode 4096 0x3c79ef0f03c0f3de78f783c78f1ef1e7bc1e03cf79e03d5555555555555555555555555555555568bfbb3c787878f783de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaaaaaafefddbcf03cf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaaaab5bf7600f3c7bc1ef1e3cf1e3de0f7bd55555555555555555555803c7bc1ef1e3cf3d555555555560f783de3c79ef55555555561e0f78f1eaaaaaade07b7bd555555555555555555555563cf783c79e3c7bc1ef3de0781e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab31fdd9e3c3c79e03cf1ef07bc78f3c78f7bd555555555555555555d5fbb79e3c079e3de0f78f1e7bd55555555555555600f3c7bc1ef1e3deaaaaaaaaaaaab0078f78f555560f7aac3dbd5555555555555555567bc1e3c3c79ef3c079e3deaaaaaaaaade78f01e79eaaaaaac01ef5555bd55555555678f0f1ef5bd5555555555).1
private def s38 : State := .scan 4194268533 8109202926 47 3
private def z38 : Certificate := (decode 4096 0xf79e3c3cf79e1e7bc1e03cf79e1eaaaaaaaaaaaabe0ff7678003c0f3de78f783c78f1ef1e7bc1e0f555555555555555555555555578bfbb3c7bc1e3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf1fdd81e78f1ef07bcf781e079ef3c7bc1e3c78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaacf1e3de0f1ef03c0f3deaaaaaaaab3c0781eaaaaab01edeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad8fdd8f1ef1e7bc3cf79e3de0f1e3c7bc79ef0780f3de780f1ef55555555555555555555555555555bafeecf1e1e7bcf3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaab7bf767803c7bc1ef1e3cf1e3def555555555555559e3de0f3d9eaaaaaaaaaaaaaaaaaaaaaaab7d555).1
private def s39 : State := .scan 113358609 213400077 37 4
private def z39 : Certificate := (decode 4096 0x1e7bc79ef3de780f1e7bcf7aaac63fdd879ef0783d555555c87fbb781ef078f1e3de3cf78f5555555555556dbfbb0f783c78f1ef1e7bc7aaaaaaaaaaaaab2dfdd83cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaabb5fdd8781e7bcf1ef078f1e3de3cf7bd5555555555555555558afeecf0f781e079ef3c7bc1e3c78f78f3def5555555555555555555555c2feec7bc0f3de0781e7bcf1ef078f1ef55555555555555555563de0781e7bcf1ef078f1ef5555555555555555559e03c0f3de78f783c78f7aaaaaaaaaaaaaaaab000f3de78f783cf5555555555581e3cf1ef079eaaaaaab1e3de0f7aaaaaacf0f07bd55581ef5559eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb3f76bf5563c7e0fdd8f0f6f5555598f1e7aaab1ede3cf7bde7bd5669feec7bc78f78f3de0f01e7bcf01e3c3d5555555555555555555557fbfbb3c7879ef3cf783de3c79e3c7bc1ef3de0781e7bcf1ef55555555555555555555555555e0feecf0078f783de3c79e3c7bc1ef3def555555555555555555678f783c3c79ef5555607bd563deaaaaaaaaaaaaaaaaaaaaaaaaabb7dd8f0fd55567d55).1
private def s40 : State := .scan 3514116879 6828802464 79 3
private def z40 : Certificate := (decode 4096 0x1e3c3c78f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaec7f76f3c0f78f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555555d0feec3de0f78f1e78f1ef07bcf781e079ef3c7bd55555555555555555555555555a0feec01e3de0f78f1e78f1ef07bcf78f555555555555555555560f783de3c79e3c7bc1ef3def5555555555555555561e0f78f1e78f1ef7aaaaaaaaaaab781e3c79e7aaaaab0f1e79eaaaab1e0f7ab7aaaaaaaaaaaaaaaaaaaaab3c7878f3c780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaacf0078f783deaaaaab3d5555555bcf003cf1ef07bd555555555803cf5587adeaaaaab001e7aadeaaab03d55555555555).1
private def s41 : State := .scan 235445830893 464358567552 101 2
private def z41 : Certificate := (decode 4096 0x3c78f1ef1e7bc1e03deaaaaaaaaaaaaaaaac77f76f3c3c0f3de78f783c78f1ef1e7bc1e0f555555555555555555555555b2feec3de0781e7bcf1ef078f1e3de3cf78f5555555555555555555555560bfbb00f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab09fdd8f1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaec7f761ef1e3cf1e3de0f79ef03c0f3de78f783cf55555555555555555555555555723fbb781e3c79e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaaaaab0f1e78f1ef07bcf781e079ef3c7bd555555555555555555555581e78f1ef07bcf781e079ef55555555555555555583c78f783de7bc0f03d555555555555556781ef07bcf781eaaaaaaaaac7bc0f3deab3dbd55555555555555555555555).1
private def s42 : State := .scan 3514116879 6828802464 59 3
private def z42 : Certificate := (decode 4096 0x1ef1e1e7bcf79e001e3c78f78f3de0f07aaaaaaaaaaaaaaac77f7678f783c3de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaab39fdd87bc1ef3de0781e7bcf1ef078f1e3de3cf7aaaaaaaaaaaaaaaaaaaaaaaaaac67f760f1ef07bcf781e079ef3c7bc1e3c7bd5555555555555555555555594feecf1e3de0f1ef03c0f3de78f783cf5555555555555556780f03cf79e3de0f7aaaaaaaaaaaaab000f3de78f7bd55555556079ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac4fddbc7bc79e3c3c7eaaaaaabc3f767bc79e3c3c3de7bc0f03cf79e3de0f1e3c7bc79ef0783d5555555555555555555555555555dcfeede78f1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae27f763c79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb1fdd807bc1ef1e3cf1e3de0f79ef03c0f3de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaf07f760f783de3c79e3c7bc1ef3de0781e7bd5555555555555555555555558783de3c79e3c7bc1ef3de07bd5555555555555555556f03c78f3c78f783de7bc7aaaaaaaaaaaaaac3c79e3c7bc1ef3def5555555555556079e3c7bc1ef7aaaaaaaaab078f1ef7aaaaacf1eaaaaaaaaaaaaaaaaaaaaaaaab1f55555).1
private def s43 : State := .scan 3287399661 6402002310 73 3
private def z43 : Certificate := (decode 4096 0x3cf3c7879ef3cf1e3de3cf783c1eaaaaaaaaaaaff7f7678079ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaabf9fdd9e3de0f3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaec7f76079e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaac1e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaab3c78f783c7bc0f03d55555559e03deaaac0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae8fdd83c7879ef3c0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaac97f767803cf1e3de0f79ef03c0f3de78f783c78f1ef1ef555555555555555555555555555557e3fbb3c7bc1e1e3cf1e3de0f79ef03c0f3de7bd5555555555555555555563c1e3c7bc1ef3de07bd5555555555559e3c7bc1e7b7aaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e1e7bcf1e00f1ef07bc78f3cf555555555559e3de0f7bd555555555567803d6f55555555555555).1
private def s44 : State := .scan 3287399661 6402002310 61 3
private def z44 : Certificate := (decode 4096 0xf79ef3de780f3c7bc1e1ef1e7bdeaaaabc0ff760f1e3c7bc79ef7aaaaaaaaaf77f7607bc1e3c78f78f3deaaaaaaaaaaab2dfdd9e3c7bc1e3de0781e7bcf1ef079eaaaaaaaaaaaaaaacf01e079ef3c7bc1e7aaaaaaaaaaaaaac003cf79e3de0f7aaaaaaaaaab03cf1e3def555678f7bd555555555555555555555555555555555555f9fbb1e3c3cf79ef3c00f1e3de3cf78f555555555defeecf1ef079e7bc0f03cf79e3de0f1e3c7bc7bd555555555555555555555fcfeec03de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaad67f7607bc1ef3de0781e7bcf1ef078f1ef55555555555555555555556d3fbb3c78f783c7bc0f03cf79e3de0f7aaaaaaaaaaaaaaacf01e079ef3c7bc1ef55555555555556001e7bcf1ef7aaaaaaaac0f3c7bd5bd555555555555555555555555555555555555c9fbb3df555).1
private def s45 : State := .scan 113358609 213400077 23 4
private def z45 : Certificate := (decode 4096 0x1e7bc79ef79ef571bfbb01ef3de0781eaaaaaaaaaf67f7678f0f3de79e03cf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaaaaaafafdd9e00f1ef07bc78f3c78f783c07bd5578bfbb3c07aaac0f7aaaaaaaaaaaaaaaaaaaaab3c7bc1e0f03deaaad17f761ef3de07bd55555bcfeecf1e3de0f1ef7aacf3dbd55555555555580f07bcf781eaaaaaaae67f7678f1ef078f7bd567bdeaaaaaaaaaab078f1ef078f7ab3d555555559e7aaaaaaaaaaaaaaaaaaaaaaaaaaaabd7dd8f3de78f1f7eaaaaad1f76f79ef3c78f787b3def55555555570fbb3cf7bc7bc1ef3de0781e7bcf1ef07aaaaaaaaaaaaaaaaaaaba9fdd9e78f783de3c79e3c7bc1ef3de0781e7bcf1ef07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaabfbf763c3f55555583eec7d555).1
private def s46 : State := .power 805707 1452000 31 1 3
private def z46 : Certificate := (decode 4096 0x3cf1ef55b3eec3d6f5559e7b7aaab1e0f3d567ab379eb7aaab078f7cfbb7aaccf3c7bc7bd55558beecdef1e7aab67dd9eaacf79e7aadeb379eb7aaab079edeab3cde78f7aaacf3d6f55599e6f1e3def5555b3eecde78f3d5559e3c7aaaacf3d663deab7aaacf79e7aacf1eaacf7aacdef67acf7ab7aaab).1
private def s47 : State := .power 23365503 42156400 31 1 3
private def z47 : Certificate := (decode 4096 0x79e3d6f55563c7bdcbeeccf8beec78f7aaaf9f7678f7aadeaab079eab0f5bd566f3deadeaaac1e3df3eec3d6f55599e78f78f7aaaab17dd9bde3c7bd555b3eede3c7bdeaaab67dd9e3d5bd5567bcf3d567ab37bd9eb7aaab).1
private def s48 : State := .power 27783 48400 29 1 4
private def z48 : Certificate := (decode 4096 0x1e78f1ef5556cfbb0f5bd55679edeaaac7aac0f0f1ef555f3eedeab7aac787bd62fbb30f7abe7ddbc78f7aaab67dd9e7adeaab079eab3d59bcf5bd5558f3cdeadeaacfc79ef66f56f556f8f3cdeaccf7ab7aab).1
private def s49 : State := .scan 19809279 37171200 41 3
private def z49 : Certificate := (decode 4096 0x1ef3cf78f3c787bd55555555fbeec79ef1e79eaaaaab77dd9e7bc79ef1ef555555ebeec7bc79ef1e7aaaaaaad5f763c7aaaab379ef1ef1e7bd555572fbb1eaacf78f78f3def5555572fbb31e3d55567bc7bc79ef55555cbeede3de3cf7bd55555cbeecf1ef1e7bd555558beec79eaaacf7b3d6f55).1
private def s50 : State := .power 639009 1161600 31 2 3
private def z50 : Certificate := (decode 4096 0x1ef3c79eaaaab3c0f7ab57dd8f3d5559eaaab1e3cf7aaccf678f78f3def55555abeec79eaaacf7aaaab07bcf55667bc3cf79ef3c079e3deaaaaaaaaaaaaf4fdd9bcf3c7879ef3de783d55555555555d1fbb3c7878f3def55559bcf55555559ef79ef1e78f0f7aaaaaaaac0fdd9e3cf55559bcf1ef1e7bc7aaaaaad5f7663c7aaaacf37aaaab).1
private def s51 : State := .scan 639009 1161600 31 4
private def z51 : Certificate := (decode 4096 0x1f83de7aab3de3cf1e1e7bcf79e1eaaaaaaaaaaac8fdd9e79ef1e78f0f7aaaaaaaabf7dd8f1ef1e7bd555bdeaaaaaaccf3c7879ef3de780f3d555555555555f1fbb378f3c7879ef3de7aaaaaaaaab23f76f78f3c7879ef3def5555555555a1fbb3cf3de3cf7aaaaafdf7663cf78f3c7aaaaaab77dd8f0f1ef556f1e7aaade3cf7aaab7bd9bd5555559f5560f3dbd563deb379e7adeadeab33cde3c7bd557cfbb78f1ef7aaaad9f7678f3d55bd566f3cf598f7aadeadeab3de7bd5bd66f555).1
private def s52 : State := .scan 18531261 34848000 37 3
private def z52 : Certificate := (decode 4096 0x1ef3d559ef7879ef3de780f3c7bc7aaaaaaaaaaaaaaf4fdd9e3c7879ef1ef5555583deadeaaaaaaab33de7bcf79e03cf1ef07bc78f7aaaaaaaaaaaaaaaaafcfdd9bc7879ef3de780f3c7aaaaaaaaaaaaae4fdd9e3c7bc79ef1e7aaaaaacc3cf78f5555663cf78f555561eccf7ab7aaaaaaaacf7bc79e3c3cf79ef3d555555555787eecf3cf78f3c787bd55555555fbeecc7878f7aab37bdbd555559bcf1e7aaab33def1e7bc79eaaaaab37dd98f1ef7acdeaaaacf1e3d5566f555).1
private def s53 : State := .scan 574469091 1115136000 37 2
private def z53 : Certificate := (decode 4096 0x3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f3d555555555555555555555555555555555555555555555555555555555555555555555ec7fbb3de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79ef55555555555555555555555555555555555555557f3fbb378f3c78f783de7bc0f03cf79e3de1eaaaaaaaaaaaaaaaaaaaaaadc7f7667bc78f3c78f783de7bc0f03cf79e3de0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaac47f767879e3de0f78f1e78f1ef07bcf78f555555555555555555555edfbb31e3de78f0f3de7bcf07aaaaaaaaaaad8fdd9bc1ef1e78f0f3deaaaaaaaab33de3cf1e1e7aaaaaaaab3de3cf3d555661e7bd55663cf1eaaab0f667bd59e6f555555555555).1
private def s54 : State := .scan 537406569 1011753600 37 3
private def z54 : Certificate := (decode 4096 0x3de78f555599e780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb37bcf79ef3c079e3de0f78f1ef55555555555555555f9fbb1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaabb3f767bcf1e1e7bcf79e07aaaaaaaaaaab63f763c3c79ef1e7bd555555bc79ef1e7aaaaaac3cf78f7aaaaac79ef1e7aaaaab1e3d9bd5555555567bde78f0f3de7bcf07aaaaaaaaaaad8fdd9e7bc79e3c3cf7aaaaaaaab83f763c7bc79ef7aaaac3cf7aaadeaaaaaccf678f1ef7aaaaacf1e7bc79ef555556efbb78f3de3cf3d555555dbeec787b7bd6f7b7aaaaacf1e7aab1e3d556f555).1
private def s55 : State := .scan 16659603639 32376115200 37 2
private def z55 : Certificate := (decode 4096 0x3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e7bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555e77fbb3cf1e3c7bc79ef1eaaaaaaaaabddfdd9bde7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaafe7f763de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79ef555555555555555555555555555555555555b4feecf783de3c79e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaaaaaaaac87f76f1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaab01fdd8f1e7879ef3de780f3c7bd5555555555556a7eec7879ef3de780f3c7aaaaaaaaaaaaae4fdd9e3c3cf79ef3c07bd5555555555589fbb31e3c79e3c3cf79ef555555555661e78f0f3deaaaaaaac79e3c3cf55555558f3cf558f66f555555555555).1
private def s56 : State := .power 639009 1161600 29 3 3
private def z56 : Certificate := (decode 4096 0x79ef3c78f78f7aaaaaaaab07dd83de3ec7eec7878f7aab7bd5555559e1e3cf7aaaedf763c3dbdeaaaab079eaadeaaaab79e7bcf783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe9fdd9e3c7bc7bc79e3c3cf79ef7aaaaaaaaabc3f767879e3c3deaaaaaac1ef56f5555555555560fbb1e7bc79ef3de780f3c7bc1ef7aaaaaaaaaaaaaaaecfdd9e3c7bc79ef1ef555558f3def55bd555555563cf1eaab379e3c7bdeaaaab3deaaaab).1
private def s57 : State := .scan 14697207 26765200 29 4
private def z57 : Certificate := (decode 4096 0xf7bcf7bc78f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaff7f7678f1ef1e7879e3c3cf79ef3c3d5555555555563cf5555555555570fbb1e7bcf01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaab6bf7678f1ef3cf78f3deaaaabf7ddbd5555558f3c79eaaab379e3c7bc79ef555bd555567bd5555661e78f1e7aaab7aaab307bcf1eaaab33cf3de7bcf01e78f783def555555555555556e7eecde78f0f3de7bcf01e7aaaaaaaaaaaabe3f7678f1ef1e7bc7aaaaacde7aaaaaaacf7bde3cf1e1e7bcf7aaaaaaaaab43f7678f3d555667b33cf78f3de3deaaaaabd7dd98f1eaaab3cdeaaaac1e7b7aaccf7bc7bc79ef55555cbeecf566f3d6f559ef3d6f59bd555).1
private def s58 : State := .scan 338035761 615648000 31 4
private def z58 : Certificate := (decode 4096 0xf79e3c7bc1ef56f555555559e3c79eaaadeaaac79ef78f0f3de7bcf01ef55555555555627eecf7bc79e3c3cf79ef555555555687eec78f78f3de3d55556f7aaaaaab0f78f55a1fbb079ef7aaaddf763c3dbd5555663c7aab1ef1ef5566fbb3de3cf78f7aaaaaaf5f763cf55560f563deab7aaaab1e1e3de3cf7aaaaae5f760f1ef5556f5599ecf1ef55bd5bd560f5bd66f555).1
private def s59 : State := .power 338035761 615648000 29 1 3
private def z59 : Certificate := (decode 4096 0x7bde7bcf1e3de3cf1ef5d1fbb0f6f55555555555c3eec1ef3c7879ef1ef555607eec79ef1ef5555fbeec79ef7aaaaaaaaab3c1ef1ef555c1fbb1e1e3cf7bd55561e7bd556f5555583c7bdeaaab7aaaaadef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1ef555555555555555555555555555555555555555555e2feecf1e3de3cf3c7879ef3de787aaaaaaaaaaae8fdd9ef1e78f0f3de7bd5555555560f1e1ef55555bd555555555570fbb1e7bcf79ef3c079e3de0f78f1e7bd5555555555555555585fbb3c78f78f3de3cf7aaaaaac79ef1eaab7aaaaaaaac3d9e3c787bd56f5555566f1e7bd581fbb31e3def5555583cf55667aaaaab).1
private def s60 : State := .scan 7774822503 14159952400 29 4
private def z60 : Certificate := (decode 4096 0xf7bcf79e3c07bd5667eede0f3deaba3f767879ef55587b7aaaaaaaaaaae1f760f1ef3deaac2fdd8f1e1e7bd5555627eec781e7bc79ef555556efbb0f3de3cf7aaaaaac1ef1eaab7aaaaaaaacf079ef1e7bd55557efbb1e1e3deaadef5555583cf556f5555581e78f0f3deaaaab13f763de3cf1e1ef5555555a1fbb1e1e3cf78f55555bdeaaaaaacf07bc79ef1ef555555ebeec79eaaac1eadeaaaac1e07bd56f56f55bd55).1
private def s61 : State := .scan 27783 48400 23 5
private def z61 : Certificate := (decode 4096 0x3ccff5627fc7faac0ff566fe79ef3c78f7bd555555c3eede7bc0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaae57f7678f1ef1e7879e3c3cf79ef55555555583c787bd555567aaaaaaaaaaab87dd97f60fbb27f558f3de78f1ef7aaaaaaac1f7679ef3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c07bd555555555555555555555555555555555594feecf1e3de3def1e78f0f3de7bd555555555a1fbb3c3cf1e1ef55555560f7ab7aaaaaaaaaaab07dd983fab2fd567eab1f7bd8f3d6f558f7b33d655955).1
private def s62 : State := .scan 527877 968000 41 4
private def z62 : Certificate := (decode 4096 0xf79e7bc79ef1ef555555ebeec79eaaacf3de3cf78f7aaaaaaf5f763de3cf78f3d5555556afbb03de3deaaab31eaaab07ab1ef55bd566f3deacf7b7ab3c3d9bd563cdeab3d56f5).1
private def s63 : State := .scan 16364187 30976000 47 3
private def z63 : Certificate := (decode 4096 0x3c7878f3de3cf7aaaaaab783def559eaaaaab07bc79e3c3cf79ef5555555555c1fbb30f1e7bc79ef5555556f1e7bc79e7aaaaaaade3cf79eaac7b7bd6f55555563c3c79ef1ef555556f1e7bc79eaaaaab78f3de3cf7aaaaaab78f3de3cf55555660f7bd5667bcf55679bdeaaaaaab1e1e3cf7bd55566f3d55663de6f5bdbd555).1
private def s64 : State := .scan 703660041 1362944000 47 2
private def z64 : Certificate := (decode 4096 0xf3cf79ef3c079e3de0f7bd55555555555555b9fbb3cf79ef3c079e3de0f7bd55555555555555b9fbb0f3de7bcf01e78f783def555555555555555667eec79e78f0f3de7bcf07aaaaaaaaaaaba3f7661e7bc79e3c3cf7aaaaaaaaac0fddbcf78f3c7879ef7aaaaaaaaab03f76f3de3cf1e1e7aaaaaaaab03f76f3cf78f3c7879eaaaaaaaabf7dd983de3deaaaccf78f3deaaaac78f7aab78f3d556f1e7bd55587ab1ef558f3d558f55555555).1
private def s65 : State := .scan 16364187 30976000 41 3
private def z65 : Certificate := (decode 4096 0x7bcf78f1e78f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaaaaaaab11fddbde0f78f1e78f1ef07bcf781e079ef3c7bd5555555555555555555555555783fbb3de03cf1ef07bc78f3c78f783def555555555555555555557d7eede780f3c7bc1ef1e3cf3d555555555555555d5fbb1ef0f3de7bcf01e78f78f55555555555555e9fbb303cf1e1e7bcf79e1eaaaaaaaaaaac8fdd8f3c7879ef3de7aaaaaaaaab23f7678f3c7879ef3def555555555787eecc79ef1e78f0f3d555555558f1e7bd555bc79e7aaaac3cf7aaac79e7aaab1e7adeaaaaaaaaab379ef3de7bcf01e78f783def55555555555555f9fbb1e0f78f3c7879ef55555555707eede0f78f3deaaaac78f7aab0f7aacf5555555567bde7bcf01e78f783de3c79ef55555555555555555c5fbb79ef3de780f3c7bc1ef7aaaaaaaaaaaaaafcfdd8f07bc79e3c3cf79ef5555555555c1fbb3de3cf1e1e7bdeaaaaaaaab83f7679ef1e78f0f3deaaaaaaaab03f7663cf78f3cf555558f1ef55661ef558f3d558f5555555558fd67d5).1
private def s66 : State := .scan 507289797 961224000 43 3
private def z66 : Certificate := (decode 4096 0x1e78f1ef07bc79ef55556787bd561edeaaaaaaaaacf3de780f3c7bc1ef1e3cf3d5555555555555555e5fbb7bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaab8bf763c3c79e3c3cf79ef7aaaaaaaaabc3f76f78f3c7879ef3def5555555555a1fbb1ef1e78f0f3de7bd555555555707eecc79ef1e79eaaaab1e3deaacc3deab1e7aab1ef6f555555555678f079ef1e7bd55557efbb783de3deaaacf3dbd55555563c0f3de3cf7aaaaab77dd9bc79ef1ef55563deb37bdbd55555563c7bd5555).1
private def s67 : State := .power 527877 968000 31 2 3
private def z67 : Certificate := (decode 4096 0x79e3c79eaaac1e7aab7aaaab1e3cf1eaab31eb3def3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaae2fdd8f1ef78f3c7879ef3deaaaaaaaaad0fddbc1ef1e7bd55558f1ef5561ef558f7aaaaaaaaab3c78f1e7bc79ef555556efbb783de3d5567bdeaaaaaab1e3d55555563cf7bc79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaec7f767879e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaaaf6fdd8f1e78f0f3de7bcf01ef555555555555f1fbb783de3cf1e1e7bcf7aaaaaaaaaab3c3cf7aaac1ef56f55555555559beaab).1
private def s68 : State := .power 15308433 29040000 47 1 2
private def z68 : Certificate := (decode 4096 0xf1e3cf3de3cf1e1ef5555555581fbb07bc79ef55556787bd567aaaaaaab1e1ef1e78f0f3de7bd555555555a1fbb3de3cf1e1e7bdeaaaaaaaab83f76f1e7bc79e7aaaaac78f7aab30f7aac79eaac7aaaaaaaac78f3de3cf1e1e7bdeaaaaaaaab83f7663cf78f3c787bd55555555fbeeccf3de3cf1e1e7aaaaaaaaafdf760f78f3deaaaaccf78f3deaaaacf78f3d55661ef5598f3d558f7aaaaaaaab).1
private def s69 : State := .scan 658262619 1277760000 47 2
private def z69 : Certificate := (decode 4096 0x3c1e78f783de3c79e3c7bc1ef3de3d555555555555555555555adfbb079e3de0f78f1e78f1ef07bcf78f5555555555555555555556b7eede03cf1ef07bc78f3c78f783de7aaaaaaaaaaaaaaaaaaaaafafdd8f0f3c7879ef3de783d55555555556c7eede78f0f3de7bcf07aaaaaaaaaaad8fdd9e78f0f3de7bcf07aaaaaaaaaaaba3f761e78f0f3de7bcf0f55555555555647eec79e3c3cf79ef3c3d5555555555591fbb78f3c7879ef3de7aaaaaaaaaaf0fdd83de3cf1e1e7bd55555555667bc79e3c3cf5555555567bc79e7aaaacc3cf7aaac79e7aaab1e79eaaac3d99ef567bd555555555).1
private def s70 : State := .scan 15308433 29040000 43 3
private def z70 : Certificate := (decode 4096 0xf3c3cf1ef07bc78f3c78f783de7bc0f55555555555555555555557b7eec783c7879ef3de780f7aaaaaaaaaaaaf8fdd8f3c7879ef3de787aaaaaaaaaaae8fdd83de3cf1e1e7bcf7aaaaaaaaaab3c3cf7aaac1ef56f55555555567bcf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaab7bf7663c3c7879ef3de780f7aaaaaaaaaaab13f766f3cf1e1e7bcf79e0f55555555555747eec79ef1e78f0f3de7bdeaaaaaaaaaab1e3cf1e1ef55555559bc79e7aaab1e79eab3deaaaaaaaaaac7eb3e3c079ef555bd61e7bd5563cf7bd5559eac3cf7aaacc79ef5558f559ecf58f56f55555).1
private def s71 : State := .scan 25733475873 50035920000 43 2
private def z71 : Certificate := (decode 4096 0x783cf79e3def5555555aafeede7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f7bd555555555555555555555555555555555555555fcfeecf7bc78f3c78f783de7bc0f03d555555555555555555c8feec1ef1e3cf1e3de0f79ef03c0f3de78f787aaaaaaaaaaaaaaaaaaaaaaaaaaae87f763c079ef3de780f3c7bc1ef55555555555555599fbb7879ef3de780f3c7bc7aaaaaaaaaaaaaaf4fdd8f0f3de7bcf01e78f7aaaaaaaaaaaaad4fdd8f0f3de7bcf01e79eaaaaaaaaaaaae4fdd8f1e78f0f3de7bcf555555555647eec78f3c7879ef3deaaaaaaaaacc3cf1e1e7bcf7aaaaaaaaac79e3c3cf7bd555555563cf3d567bd5555555555).1
private def s72 : State := .scan 474561423 929280000 73 2
private def z72 : Certificate := (decode 4096 0x7bde0feedef07bc78f3c78f783de7bc0f03cf79e3deaaaaaaaaaaaaaaaaaaaaaaaaabc1fdd8f783de3c79e3c7bc1ef3de0781e7bcf3d5555555555555555555555555703fbb00f7aab5bf766079e3de0f78f1e78f1ef07bcf79eaaaaaaaaaaaaaaaaaaaaae6fdd9e3de7bcf01e78f783de3c79ef5555555555555555697eecc3cf79ef3c079e3de0f7bd5555555555555667bcf79e03cf1ef1eaaaaaaaaaab79ef3c079e3de1eaaaaaaaaaaade7bcf01e78f78f555555555567bcf01e78f7bd5555555559ef3c079e3d555555600f7aaaacc0f5555555555555).1
private def s73 : State := .power 15308433 29040000 31 2 2
private def z73 : Certificate := (decode 4096 0x7bd62fbb3c7bc7bde7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaab79fdd9e3c79e3c7bc1ef3de0781e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab31fdd81ef07bc78f3c78f783de7bc0f03cf79ef5555555555555555555555555703fbb3c7878f3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaab1ef3c079e3de0f78f1eaaaaaaaaaaaaaab3c780f3c7bc1ef555555555567807b3d555555555555555555562fbb3c7bc79ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f0f555555555555555555555555555555555555555dcfeec1e3de0f79ef1eaaaaaaaabc9fdd9bc78f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaabd1fdd8f1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaae07f7678780f3c7bc1ef1e3cf7aaaaaaaaaaaaaafafdd9878f3de780f3c7bc1ef7aaaaaaaaaaaaacde7bcf01e78f783def55555555555567bcf01e78f783deaaaaaaaaaac01e78f7aaaaaab301ef6f555555555555555555562fbb).1
private def s74 : State := .scan 443944557 843128000 47 3
private def z74 : Certificate := (decode 4096 0xf1e3c79e3c3cf79ef7aaaaaaaaac8fddbc78f1e7bd555879ef55587b7aaaaaaaab1e079e3c3cf79ef7aaaaaaaaac8fddbc79e3c3cf79ef3d555555555787eecf78f3c7879ef3deaaaaaaaaad0fdd9ef1e78f0f3de7bdeaaaaaaaaaae0fdd8f1e3cf7aaab30f7aac79eaac79eb7aaaaaaaab03c3cf78f3deaaaaab1e79edeaaaaacc079ef1eaaaadeb0f3de3d55558f3de7aaaacf567b3d6f5555).1
private def s75 : State := .power 443944557 843128000 43 1 2
private def z75 : Certificate := (decode 4096 0x3cf07bc78f3c78f783de7bc0f03cf79e3de1eaaaaaaaaaaaaaaaaaaaaaaaaaaba1fdd8f1ef0f3de7bcf01e78f7aaaaaaaaaaaabd3f761e1e7bcf79e03cf3d555555555555c9fbb1e7879e3c3cf7aaaaaaab07bd5bd5555555559ef07bc78f3c78f783de7bc0f03cf79e3def5555555555555555555555555590feede3de0f78f1e78f1ef07bcf781e079ef555555555555555555555555603fbb1ef3de780f3c7bc1ef1e3cf3d5555555555555555697eecc1e1e7bcf79e03cf1ef5555555555555a9fbb1e1e7bcf79e03cf1eaaaaaaaaaaaab93f7678f0f3de7bcf01ef55555555555627eecf1e1e7bcf79e03cf5555555555557c7eec78f1e78f0f3deaaaaaaab78f3c7879ef7aaaaaaaab0f3c7879ef555555563cf1e1e7aaaaaaac79e7aacf7aaaaaaaaaab).1
private def s76 : State := .scan 13762281267 26980096000 73 2
private def z76 : Certificate := (decode 4096 0x1e78f1ef07bcf78f5555555555613fbb78f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef5555555555555555555555555555555763fbb1e7bc1ef1e3cf1e3de0f79ef03c0f3de78f7aaaaaaaaaaaaaaaaaaaaaaaaaab41fdd9e0079e3de0f78f1e79eaaaaaaaaaaaaab1bf7603cf1ef07bc78f3c78f783def555555555555555555558dfbb03de780f3c7bc1ef1e3deaaaaaaaaaaaaaabcbf7663cf79e03cf1ef07bc78f5555555555555556f3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaab1ef3c079e3de0f7bd5555555555559ef3c079e3de0f78f1eaaaaaaaaaaaaaab1e780f3c7bc1ef555555555559bcf01e78f783deaaaaaaaaaac01e78f78f555555559807b3cf559ef555555555555555).1
private def s77 : State := .power 443944557 843128000 31 1 2
private def z77 : Certificate := (decode 4096 0x7bdcbeede3de3cf0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaace7f761e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaec7f7678f0f0f01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaab6bf767bcf01e78f783de3c79e7aaaaaaaaaaaaaaaacafdd9e3c079e3de0f78f1e7bd5555555555555567803c7bc1ef55555583de3d55587b7aaaaaaaaaaaaaaaaaaaaab97dd9e3cf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaace3fddbc78f1ef07bcf781eaaaaaaaaaea7f76f1e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e0f5555555555555555555555555555555555a4feedf5555562fbb).1
private def s78 : State := .scan 12874392153 24451680000 31 3
private def z78 : Certificate := (decode 4096 0x7bdcbeecf1efbc7fbb78f3de0781e7bcf1ef078f1e3de3cf78f5555555555555555555555560bfbb3c3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadc7f761ef07bc78f3c78f783de7bc0f03cf79e3deaaaaaaaaaaaaaaaaaaaaaaaaabc1fdd9e3c3c79ef3c079e3de0f78f1e7bd555555555555555563de780f3c7bc1ef1e3deaaaaaaaaaaaaaaacf1e03cf1ef07bd55555555559e00f3d567aaaaaaaaaaaaaaaaaaaac5f763c79e3d55663c7aab3de3de0f78f1e78f1ef07bcf781e079ef555555555555555555555555603fbb1e3c7879ef3de780f3cf555555555555727eede78f0f3de7bcf01ef555555555555f1fbb1ef1e78f0f3de7bdeaaaaaaaaaf0fdd9e1e78f0f7aaaaaab07bd5bd5555555559e3c7bdef1e78f0f3de7bd555555555a1fbb07bc79ef55556787bd561edeaaaaaaaac78f78f3def55561edeaacf6f55555555).1
private def s79 : State := .power 527877 968000 29 1 3
private def z79 : Certificate := (decode 4096 0x1e3deb17dd8f3c78f1ef7aaaaac1e3def55558f1eaaaaaaac3fdefe3cf78f1e3c7bc79ef555555555aefeecf78f1ef07bcf781e079ef3c7bc1e3c7bd555555555555555555555555a4feec78f3de7bcf01e78f783de3c7bd555555555555555585fbb78f3de7bcf01e78f783def555555555555555d9fbb1e1e78f0f3de7bcf0f55555555555d1fbb0f3c7879ef3def55555555560f1e1e7bcf7aaaaaaab3cf5555555555566bfa7f555563fbc78f3c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef555555555555555555555555555555555555555555555555555557bbfbb3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bd55555555555555555555555555555555555555555555555555a6feede1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd5fdd98f1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3de7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadc7f7678f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaabe1fdd9dfaaaaaab67dd83deaccccf3f66faaab).1
private def s80 : State := .power 12141171 23232000 61 1 2
private def z80 : Certificate := (decode 4096 0x3cf1e1e7bcf79e0f55555555555b1fbb3c3cf1e1e7bcf7aaaaaaaaac1e3c3deaaaab3d555558f79e3c3cf79ef3c1eaaaaaaaaaab63f760f3c7879ef3def55555555591fbb378f3c7879ef3deaaaaaaaab1e78f0f3d555559e3d55555560f3c7879ef3de783d55555555555d1fbb33cf1e1e7bcf79e0f55555555555747eecf78f3c7879ef3def55555555559879e3c3cf79ef5555555558f3c7879ef3deaaaaaaaab1e78f0f3de7bdeaaaaaaaaac1e3c3deaaaab33c7879eaaaaacf1eaaaaaab).1
private def s81 : State := .power 12141171 23232000 59 1 2
private def z81 : Certificate := (decode 4096 0x1e7bcf79e03cf1ef07bd55555555555555d9fbb078f0f3de7bcf01ef555555555555f1fbb3c3cf1e1e7bcf7bd55555555583c7879ef3deaaaaaaacf5555558f3de7bcf01e78f783deaaaaaaaaaaaaab73f763cf79ef3c079e3de0f7aaaaaaaaaaaaaabb3f763cf1e1e7bcf79e03deaaaaaaaaaaabe3f761e78f0f3de7bcf07aaaaaaaaaaaba3f7661e78f0f3de7bcf0f5555555555558f3c7879ef3def55555555563cf1e1e7bd55555678f555555561e7bcf79e03cf1ef07bd55555555555555d9fbb30f3de7bcf01e78f787aaaaaaaaaaaaaaccfdd83c7879ef3de780f7aaaaaaaaaaaaf8fdd9bcf1e1e7bcf79e07aaaaaaaaaaab63f7679e78f0f3de7bcf0f55555555555d1fbb30f3c7879ef3def555555555663cf1e1e7bcf79eaaaaaaaaab078f0f3deaaaaab33c7879ef7aaaaaab3c7aaaaaaab).1
private def s82 : State := .scan 570635037 1115136000 59 2
private def z82 : Certificate := (decode 4096 0x1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555713fbb33c78f7aaab51fdd98f78f1e78f1ef07bcf781e079ef3c7bc1e3d5555555555555555555555555557c3fbb03cf1ef1eaaaaacefdd9879e3de0f78f1e78f1ef07bcf781ef55555555555555555555555edfbb3cf01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaab6bf7667bcf01ef55555657eeccf79e03cf1ef07bc78f3c7aaaaaaaaaaaaaaaaaf2fdd879ef3de787aaaaaafcfdd99e7bcf79e03cf1ef07bcf555555555555555b9fbb3c7879ef3de780f3cf55555555555661e7bcf79e1eaaaab379ef3d559ef7b3d5555555555555).1
private def s83 : State := .power 12141171 23232000 47 2 2
private def z83 : Certificate := (decode 4096 0x78f1e3c79e3c7bc1ef3def55555555555663fbb0f3c7bc1ef1e3cf1e3de0f7bd55555555555555556f7eecf1e03cf1ef07bc78f3c78f7bd555555555555555556d7eec1ef3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaaac2fdd9e3c3cf1ef3c3d55559e7b7aaaaaaaaaaaaaaaac787bdeb19fdd8f1ef07bcf781e079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc9fddbc7bcf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaab7bf7601e78f783de3c7aaaaaaaaaaab9bf766780f3c7bc1ef7aaaaaaaaaafafdd9e03cf1ef07bc78f3c78f7bd555555555555555556d7eec79ef3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaaac2fdd9e03cf79ef3c079e7aaaaaaaaaaab303de7bcf07aaaaaab31e7bcf0f55555bcf79e0f5555563de787aaaab3de787aaaab3def67aaaaaaaaaaaaaaaab).1
private def s84 : State := .scan 522070353 1022208000 71 2
private def z84 : Certificate := (decode 4096 0x3c3de3c79e3c7bc1ef3de0781e7bcf1ef07bd555555555555555555555555555b0feeccfa0feecf783de3c79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaaaaaaaad07f76f1ef07bc78f3c78f783de7bc0f03cf7bd555555555555555555555555603fbb03d6b7eecc0f3c7bc1ef1e3cf1e3de0f79ef3d555555555555555555555cdfbb3c7bde7bcf01e78f783de3c79ef55555555555555555c5fbb30f3de7bcf01e78f783deaaaaaaaaaaaaaccf79ef3c079e3de3d55555555556f3de780f3c7bc3d55555555555bcf79e03cf1ef5555555559ef3c079e3def55555555567bcf01e78f5555555803deaaab303d5555555555555).1
private def s85 : State := .power 12141171 23232000 43 2 2
private def z85 : Certificate := (decode 4096 0x1e3c7bc1e3de0f79ef03deaaaaaaaaaaca7f76781ef1e3cf1e3de0f79ef03d55555555555555555d0feec0f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaab3bf7678f0f1e7bcf01e78f783deaaaaaaaaaaaac7bcf01e78f783deaaaaaaaaaaab3c780f3c7bd55555559e07aaaaaaaaaaaaaaaaaaaf9f763c7bcf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e3d55555555555555555555555555555555555555555555555fafeec79e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e0f55555555555555555555555555555555594feec1e3cf7aaaaf47f766f07bc78f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaae87f763c79e3de0f78f1e78f1ef07bcf781ef5555555555555555555555677eecf0f79e03cf1ef1eaaaaaaaaacafdd9878f3de780f7aaaaaaacde7bcf01e78f783deaaaaaaaaaaab3de780f3c7bd555555581eab303d5555555555555555557cfbb).1
private def s86 : State := .scan 12141171 23232000 43 3
private def z86 : Certificate := (decode 4096 0x17f78f1e0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1ef55555555555555555555555555555555555555555555555555558efeedef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac37f76f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7bd55555555555555555555555555555555555555555555cafeec0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3cf55555555555555555555555555555555555555555578bfbb1ef1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def55555555555555555555555555555555d8feed3faaaaaad9f761fc797eaab1e1fbe0f0f3deaab07bd5bd55599ef1e78f0f7aaaaaaacc3cf7aaac79e7aaab1e79eaaac1ef5667acf3d555567879ef5558f3cf55563cf5bd55983dbd563cf5bd561eccf5bd56f55555555).1
private def s87 : State := .scan 20409308451 40028736000 61 2
private def z87 : Certificate := (decode 4096 0xf3cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc7bd55555555555555555555555555555555555555555555555555555555555555555555f47fbb1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab95fdd9ef1e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e0f555555555555555555555555555555555793fbb1e3de3c79e3c7bc1ef3de0781e7bcf1ef07bd555555555555555555555555557c3fbb3c079e3de0f7aaaaaaabdbf7660f3c079e3deaaaaaaaeafdd987bcf01e79eaaaaaaaf2fddbcf79e03cf1ef07bc78f3cf5555555555555555563de780f3cf555555559ef3c079e3de0f78f1e7bd55555555555555559ef3c079e3de0f78f1eaaaaaaaaaaaaac07aab301e78f7aaacf3d6f555555555555555555).1
private def s88 : State := .scan 376376301 743424000 157 2
private def z88 : Certificate := (decode 4096 0x3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab89fddbcf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc3d5555555555555555555555555555555613fbb1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3de7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3de0f79ef03c0f3de78f783c78f1ef1ef5555555555555555555555555555981ef07bcf781e079ef3c7bc1e3c7bd555555555555555555555563de0f79ef03c0f3de78f783c7aaaaaaaaaaaaaaaaaaaaac781ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaacc1ef3de0781e7bcf1ef3d5555555555555bcf781e079ef3c7bcf55555555555559e03c0f3de7bd5555555560781e7bcf3d55555555581e07bd5558f555555555555555).1
private def s89 : State := .scan 376376301 743424000 113 2
private def z89 : Certificate := (decode 4096 0xf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab50ff7660079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3cf555555555555555555555555555555555555555555555566bfbb0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e7bd5555555555555555555555555555555555555555555555eafeec3c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe5fdd8f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab65fdd8f3de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f7bd5555555555555555555555555555555555555556f3fbb307bc7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaea7f76f1f55555555555).1
private def s90 : State := .scan 376376301 743424000 101 2
private def z90 : Certificate := (decode 4096 0x7bcf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba2ff76f1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab7cff76f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf55555555555555555555555555555555555555555555555555555557d9feecf0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae33fdd9ef0f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaea3fdd9f555).1
private def s91 : State := .scan 11667665331 23069376000 109 2
private def z91 : Certificate := (decode 4096 0xf3de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaeabfdd9e03de7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e0f555555555555555555555555555555555555555555555555555555555555721feecf1ef07bc3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab85fdd81ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaace7f7678f1ef078f781e079ef3c7bc1e3c78f78f3def555555555555555555555559e03c0f3de78f783c78f1ef1ef5555555555555555555580079ef3c7bc1e7aaaaaaaaaaac0f3de78f7bd555555555555555555555555555555555).1
private def s92 : State := .scan 12141171 23232000 31 3
private def z92 : Certificate := (decode 4096 0x79e1e7bcf79e03cf1ef03c0f3deaaaac57f76f0f781e07aaaaaab85fdd83de7bc0f03d55555555dcfeecf07bc1ef3de07bd555555557d3fbb1ef03cf781eaaaab1ef03d55559e03d5567aaaaaaaaaaaaaaaaaaaaaaaaaaaaad4fdd9e1e7bcf1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555650ffbb3c7f555556a7eecf1e1e3c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef5555555555555555555555555555555555559b7fbb35faaaaaf8fdd8f3cf1ef1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c3d55555555555555555555555555555555555555555555555555555555555555555555555555555555556d9feecfd558beecdf555).1
private def s93 : State := .scan 352093959 696960000 167 2
private def z93 : Certificate := (decode 4096 0x3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bd555555555555555555555555555555555555555555555555579bfbb3079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaed7f7663de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd55555555555555555555555555555555555555559ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f1e78f783c78f1ef1e7bc1e0f55555555555555555559bcf1ef078f1e3de3cf787aaaaaaaaaaaab00f1e3de3cf7bd55555555981e3de3cf7aaaaaab31e3d5555555555555555555555555).1
private def s94 : State := .scan 352093959 696960000 109 2
private def z94 : Certificate := (decode 4096 0x3c1e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae95ff76780f1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab92ff761e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f3d5555555555555555555555555555555557b9feecc7bc1ef1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbdfdd8f7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadb7f767d55555555555555).1
private def s95 : State := .scan 10210724811 20235072000 193 2
private def z95 : Certificate := (decode 4096 0x3c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef555555555555555555555555555555555555555555555555555559efeecf3c1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabedfdd807bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafd7f76079ef3c3c1e3c78f78f3de0f01e7bcf01e3c1ef3c787bd5555555555555555555555555555555581e3c78f78f3de0f01e7bcf01e3c1ef3c7bd5555555555555555555555555555560f03c7bc79ef0780f3de780f1e1eaaaaaaaaaaaaaaaaaaaaab03de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaac7879ef0780f3de780f55555555555555583de0f01e7bcf0f5555555555558f0780f3de787aaaaaaaaaaac0f01e7bcf3d55555555583c0f5555555555555555555555555555).1
private def s96 : State := .scan 10210724811 20235072000 131 2
private def z96 : Certificate := (decode 4096 0x79ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef5555555555555555555555555555555555555555555555555555555be3feec7bc1e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac4bfddbc0f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0cff760f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef555555555555555555555555555555555555555555555555555555555555555555555555789feecf1e3de01e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf0f555555555555555555555555555555555555555555555555555555577bfbb7d555555555555555).1
private def s97 : State := .power 12141171 23232000 29 1 2
private def z97 : Certificate := (decode 4096 0x79e03cf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaaaaaab6bf76f3c079e7879e03c1e07bc1ef3de0f01e7bcf01e7bd555555555555555555555555555555563cffbb1faaaaababf76f3de3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f01e3cf79ef0781e3c7803de01ef001e3c3c79ef3c3c783de0f01e0f1e07bcf783c0f7807bc79ef0787803c003cf1e1e01ef3c3c03de7878f1e781ef001e3de3cf1e03c79ef1e78f03c78f01e78f03c3c79e000f00783c3cf1ef1e003c0f7807879e0780f07bcf0f1e3cf79e3c3cf78f07bc1e1e780f0781ef1e7bc03c079e3c3c79e00f0f078f1e1e0f03c079e3c7bc0f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555af9ffbb3df555f9fbb).1
private def s98 : State := .scan 279246933 535304000 47 3
private def z98 : Certificate := (decode 4096 0x78f1ef078f1ef07bcf781e079ef3c7bc1ef5555555555555555555555c4feecf3de0f78f1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaf07f763cf1e1e78f79e03cf1ef1eaaaaaaaaaacf1e03cf1ef55555556783d555555555555555555663c0f01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaab6bf760f3de7bcf01e78f783def555555555555556e7eecf0f0f3de7bcf01e78f7aaaaaaaaaaaaab93f763cf3d55555566f1ef0f3de7bcf01e78f78f55555555555555e9fbb07879ef3de780f3cf555555555555727eecde78f0f3de7bcf01e7aaaaaaaaaaaabe3f763cf01e7bd5559bd55555558f079e3c3cf79ef7aaaaaaaaac8fdd9bc79e3c3cf79ef7aaaaaaaaab1e78f555556079e3c3cf7aaaaaaab1ef5566f1e7bd556f5555555).1
private def s99 : State := .power 279246933 535304000 43 1 2
private def z99 : Certificate := (decode 4096 0x1e78f7bc078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaee3fdd8f0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e7bd5555555555555555555555555555555555555555555555eafeec7bcf781ef555556f3fbb37bc7bc1ef3de0781e7bcf1ef078f1e3de3cf783c07bd555555555555555555555555555555555753fbb1e781e78f783de3c79e3c7bdeaaaaaaaaaaaaaab3bf7661e3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaab2bf766f3de780f3c7bc1ef1e3cf3d555555555555555567bcf01e78f783de3c7aaaaaaaaaaaaab0079e3de0f7aaaaaaaaab301e78f7aaac3d66f5555555555555555555562fbb).1
private def s100 : State := .scan 8656654923 17129728000 109 2
private def z100 : Certificate := (decode 4096 0x1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab627fdd9e03c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03d5555555555555555555555555555555555555555555555555555555555555555555555555555555867fbb3c7bc1ef1ef1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef55555555555555555555555555555555555555555555555555e6feec1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf3d55555555555555555555555555555555555555555555576bfbb3c78f783c7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f55555555555555555555555555555555556780f03cf79e3de0f1e3c7bc79ef0780f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac003cf79e3de0f1e3c7bc79ef0783d55555555555555555555556079ef3c781e3c7bd5555560f3d555555555555555555555555555555555555).1
private def s101 : State := .scan 6422679459 12312960000 47 3
private def z101 : Certificate := (decode 4096 0xf7aac78f7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad17f763cf1e78f1ef07bcf781e079ef3c7bc1e3c78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc7f767bde3de0f78f1e78f1ef07bcf781e079ef555555555555555555555555603fbb003cf1ef07bc78f3c78f783de7bd55555555555555555555637eecf1e1e78f79e03cf1ef5555555559e3c079e7aaaaaab3d55555555555555558f1ef79e03cf1ef07bc78f3cf555555555555555757eec78f3de7bcf01e78f783def555555555555555d9fbb3c3c3cf79ef3c079e7aaaaaaaaaaaab93f760f1e1e7bcf79e0f555555555559e7aaaaaaade3de1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f7678f1e1e7bcf79e03deaaaaaaaaaaabe3f760f1e1e7bcf7bd5555555679eaaaaaac79e1e78f0f3de7bdeaaaaaaaaac1e3c3cf7aaaaaacf55559e07bd5bd56f5555555).1
private def s102 : State := .scan 6422679459 12312960000 31 3
private def z102 : Certificate := (decode 4096 0x3cf3de7bcf01e78f781e3c7bc79ef7aaaaaaaff7f76f07bc1e3c78f78f3def555555555555d6feec1ef3c7bc1e3c78f78f3deaaaaaaaaaaaaaafd7f76783c0f3de78f783c78f7aaaaaaaaaaaaaaf97f763de079ef03c0f3de78f783cf55555555555555558f781e079ef3c7bc1e7aaaaaaaaaaaaaaab3c0781e7bcf1ef079eaaaaaaaaaaaaab000f3de78f783deaaaaaaaaaac0f3de787bd67b7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadcfdd8f0f7af5f7667bdcbeede3de1e3c1ef3deaaaaaaae13fdd8f3cf79e3de0f1e3c7bc79ef0780f3de780f1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb5fdd9ef1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaada7f761ef1e3cf1e3de0f79ef03c0f3de78f783cf55555555555555555555555555723fbb3c78787bcf01e78f783de3c79e7aaaaaaaaaaaaaaaabcbf763de780f3c7bc1ef1e3cf3d5555555555555555678f01e78f783de3c7bd555555555555567803c7bd5560f7aadeaaaaaaaaaaaaaaaaaaab97dd9f5555).1
private def s103 : State := .power 527877 968000 23 2 3
private def z103 : Certificate := (decode 4096 0x3c7bc79e78f78f3de3cf555555572fbb078f78f3de3cf5555555558f0f1e7bc3dbd55555878f67f8fdd87b7aaaaac03deac8fdd87ab1ef555607ab3d59edeaaaaaaaaaaaab1e0f3c7bc1ef1e3cf1e3de0f79ef03c0f3de78f07aadeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5bf763faac7bde0f78f1e78f1ef07bcf781e7aaaaaaaaaaaaaaaaaaabc1fdd9bcf3de7b2f7fdd9f7eaaadcfdd8f3cf78f3c0f1e3deaaaaac77f763cf1e1e78f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaabbbf76780f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaae6fdd9e00f1ef07bc78f3deaaaaaaaaaacf1ef0f55555555555555555555557afbb33f3eaaaaab).1
private def s104 : State := .scan 310919553 590092800 43 3
private def z104 : Certificate := (decode 4096 0x1e3d559e3c7bc7bde3cf1e1e7bcf7aaaaaaaaab43f767879e3c3deaaaaaac1ef56f55555555567bcf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaab7bf761e78f783de3c79e3c7bc1ef3de3d555555555555555555557b7eec78f3c7879ef3de780f7aaaaaaaaaaaaf8fddbcf1e1e7bcf79e07aaaaaaaaaaab63f7679e3c3cf79ef3c1eaaaaaaaaaab63f7663cf78f3c7879ef7aaaaaaaaab1e3cf1e1ef55555559879ef5558f3cf55563cf59eaaaaaaaaab3c78f7bc79e3c3cf79ef555555555687eede0f78f3deaaaacf0f7aac7bd555555558f1ef78f3c7879ef3deaaaaaaaaad0fdd9bc79ef1e79eaaaab1e3deaacde3cf5563d555555563c3deb79eacf66f55555).1
private def s105 : State := .power 10029663 18440400 31 1 3
private def z105 : Certificate := (decode 4096 0x79e3c78f787b3d55555560f1ef0f6f5555563c3deb7aaaaaaab1e3cf1e3def5555566f3c78f78f1e78f0f3de7bdeaaaaaaaab23f767879e3c3cf7aaaaaaab07bd5bd55555555583cf55663c7aaaaaaac79ef781e7bcf1ef078f1e3de3cf783c079ef3cf55555555555555555555555555562bfbb3de3c79e3c7bc1ef3de0781e7bcf1ef078f1ef55555555555555555555555555556a3fbb1e3c79ef3de780f3c7bc1ef55555555555555767eede3cf3c7879ef3de783d55555555555d1fbb3c3cf1e1e7bcf7aaaaaaaaac1e3c3deaaaab3d55555555559beaab).1
private def s106 : State := .scan 290860227 553212000 43 3
private def z106 : Certificate := (decode 4096 0x78f556678f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaada7f7663c79ef3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaaac2fdd9bc3cf79ef3c079e3de0f7bd55555555555555599fbb1e78f0f3de7bcf01e7aaaaaaaaaaaabe3f761e78f0f3de7bcf0f55555555555d1fbb378f3c7879ef3de7aaaaaaaaaac79e3c3cf7bd5555559e3d555555555559e3c7bc3c79e3c3cf79ef7aaaaaaaaabc3f767879e3c3deaaaaaac1ef56f55555555663c079ef1ef5555583de3d5567bdeaaab378f3def559ef5558f555555).1
private def s107 : State := .power 290860227 553212000 31 1 2
private def z107 : Certificate := (decode 4096 0x79ef1ef555ebeecc7bc7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d55555555555555555555555555555555555555555555555555555556c1feec78f787aaaaf37f766f0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae97f763c78f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d555555555555555555555555555555555e4feecf0f07bc78f3c78f783de7bc0f55555555555555555590feecc3c03cf1ef07bc78f3c78f7bd5555555555555555cdfbb37bc079e3de0f78f1e78f1ef07bdeaaaaaaaaaaaaaaaaaaaafafdd9ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaac01e78f783de3c79ef55555555555555980f07bc1ef5555598f555555555555555555556afbb).1
private def s108 : State := .scan 8434946583 16061588400 31 3
private def z108 : Certificate := (decode 4096 0x1ef1e7bd5576fbb7bc79ef3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaac83fdd8781e7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaac57f7678f0f07bc1ef1e3cf1e3de0f79ef03c0f3de7bd5555555555555555555555555c0feecf1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaab01fdd9e1e78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaaacefdd9e03c1ef07bc78f3cf55555555558783de3c79ef55555555bc0f7adef5555555555555555555555566fbb1e3cf1e3deaaaab31e3cf55567bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79ef555555555555555555555555555555555555555a2feec78f7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaacafddbde7bcf01e78f783de3c79ef5555555555555555697eec79e3c7879ef3de780f7aaaaaaaaaaaaf8fdd83c7879ef3def555555559e7aaaaaaaaaaac1e7aab1e3de3c3cf79ef3c079e3deaaaaaaaaaaaaae4fdd8f3c3cf1e1e7bcf7aaaaaaaaac1e3c3deaaaab7aaaaaaaab1e3de3cf78f3deaaaaab1e79edeaaab78f3def5556f55555555).1
private def s109 : State := .scan 10029663 18440400 29 4
private def z109 : Certificate := (decode 4096 0x1ef7bc79ef3d55559beec79e3c78f78f3cf67aaaaaaaab3c78f07b7aadeaaaaaaaac7f77e3cf79e3c7bdef3c079e3de0f78f1e79eaaaaaaaaaaaaaaab2bf763c79ef3de780f3c7bc1ef7aaaaaaaaaaaaaaaecfdd9e1e1e7bcf79e03cf3d555555555555c9fbb078f0f3de7bcf07aaaaaaaaaaacf3d5555555555599faaab7c79e3d679e7bc79e3c3deaaaaaaaafdf763c7bc79ef5556f1ef55bd5555678f3d55bd5663d6f678f3d558f1eaab3d56f5555).1
private def s110 : State := .scan 230682249 442569600 59 3
private def z110 : Certificate := (decode 4096 0xf079e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaaaf6fdd879ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaab4bf767879ef3de780f3c7bc1ef55555555555555767eec0f0f3de7bcf01e79eaaaaaaaaaaaae4fdd9e3c3cf7bd555555555559bc79e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaadcfdd81e7bcf79e03cf1ef1eaaaaaaaaaaaaaccfdd9bc7879ef3de780f3c7bdeaaaaaaaaaaaaab93f763cf1e1e7bcf79e07aaaaaaaaaaab3c079ef3deaaaab30f3deaaaaaaaaaac78f3c7879ef3de783d55555555556c7eecde79e3c3cf79ef3c1eaaaaaaaaaaae8fdd8f3c7879ef3def555555559e03deaacdeaaaaab03cf1e1e7bcf7bd55555555583c7879ef5555559eaab378f3c7879eaaaaacf1eaaab1e7bd5bd55555).1
private def s111 : State := .scan 9919336707 19473062400 61 2
private def z111 : Certificate := (decode 4096 0x3c7bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab2aff763c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf03fdd8f79e3deaaac37f766f03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf17f763de3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f555555555555555555555555555555693fbb3c3de0f78f1e78f1ef07bcf7bd555555555555555783fbb30f00f3c7bc1ef1e3cf3d5555555555555cdfbb37bc079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaabebf767bcf01e78f783de3c79e7aaaaaaaaaaaaaaab0079e3de0f78f1e7bd55555555555556603c1ef07bd555566f555555555555555555).1
private def s112 : State := .scan 7151149719 14162227200 147 2
private def z112 : Certificate := (decode 4096 0x1ef1e1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadc3fdd8f7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d55555555555555555555555555555555555555555555555555555555d07fbb3c78f783c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab55fdd9e1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1ef55555555555555555555555555555555555555555556cbfbb000f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd555555555555555555555555555555555556079ef3c781e3c78f78f3de0f01e7bcf3d555555555555555555560f1e3c7879ef1eaaaac1ef7aacf3dbd5555555555555555555555555555555555).1
private def s113 : State := .scan 230682249 442569600 29 3
private def z113 : Certificate := (decode 4096 0x3c78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaf47f766f79ef3c079e3de2fd5555555555697eec79ef78f3de0f1ef078f1e3de3cf7bd5555555555555a6feecf1e1e79e0f78f1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaab21fdd9e3c7bc1ef1e3cf1e3de0f79ef03c0f555555555555555555555557f7eecf01e78f783de7aaaaaaaaaaaaaaaaaaaaaaaacdf7667b31e7ead5f7679e3de3cf79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaee7f7678f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaacc7f7607bc1ef1e3cf1e3de0f79ef03c0f3de7bd5555555555555555555555555c0feecf1e1e78f79e03cf1ef07bc78f5555555555555559e3c079e3de0f7aaaaaaaaaab7aaaaaaaaaaaaaaac5f7663c7d5555555).1
private def s114 : State := .scan 5907471507 11213312000 43 3
private def z114 : Certificate := (decode 4096 0x3c78f7878f5787eecf3dbd5555555678f3c7bc1ef1e3cf1e3de0f79ef03d555555555555555555555677eec78f3c7879ef3de780f7aaaaaaaaaaaaf8fddbc79ef1e78f0f3de7bd55555555559ef1e78f0f7aaaaaaade3cf7aaac1ef567aaaaaaaaaac1e1e3d5e1fbb783deac7b7aaaaaab1e1ecf78f3c7879ef3deaaaaaaaaab83f76f1e7bc79ef555567bc7bd567aaaaaaab03def55663def5bd5555).1
private def s115 : State := .scan 190563597 350416000 31 4
private def z115 : Certificate := (decode 4096 0xf1e78f1e1ede079ef55647eecf0f7aac3dbd55555555583c7bc1ef1ef5556787bd561edeaaaaaaaac78783deadeaadeaaaaaaac78f3c78f787bdb1fbb07bd591fbb0f563deaaaaaaaaab37d5560f1e3c7879ef1ef55555bd55556f55980f3de3deaaabf7dd8f0f1e7bd55587bd56f5555583c3dbd555bd566079eaadeac1e7aab03deab31eaab3d567bd95555).1
private def s116 : State := .scan 5526344313 10512480000 43 3
private def z116 : Certificate := (decode 4096 0xf1e3de3cf1ee8fdd9eaaaaaaaacf3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab89fdd8f1ef3de7bcf01e78f783de3c7aaaaaaaaaaaaaaaabf3f76f1e7bcf79e03cf1ef07bd55555555555555d9fbb1e78f0f3de7bcf01ef555555555555f1fbb3de3cf1e1e7bcf7bd5555555558f3c7879ef3deaaaaaaacf555555555583c7bc3def0fdd9ef7aaaaaaac78f7bcf1e1e7bcf79e0f55555555555b1fbb1ef78f3c7879ef3deaaaaaaaaad0fdd9ef1e78f0f7aaaaaab07bd5bd555555558f0f7ade3cf78f7aaaaac79ef1eaab3def5555bc79ef7aacf556f55555).1
private def s117 : State := .power 190563597 350416000 29 1 3
private def z117 : Certificate := (decode 4096 0x3def78f3de3cf5555559beec79e3c78f78f1ef627eec7bd7c7eec1ef567aaaaaaaaaac1e03deab33f767b1e787bd561edeaaaaaaaac780f3de3deaaaab1e787ab7aaaac3c7bd67b7aaab3d555555556f7bc79ef1eaaaab37dd8f78f783c079ef3c078f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc3fdd9ef781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab15fdd8f78f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaea7f7678f0f01e78f783de3c79e3c7bc1ef3def555555555555555555556b7eec03cf1ef07bc78f3c78f783de7bd55555555555555555555637eecf1e03cf1ef07bc78f3c78f7bd5555555555555555559e00f1ef07bdeaaaaaac1ef07bdeaaaaac3c1ef5556f7aaaaaaaaaaaaaaaaaaaaab57dd8f1e78f1ef1e7bc7bd55555555566faaab).1
private def s118 : State := .scan 4382962731 8409984000 47 3
private def z118 : Certificate := (decode 4096 0x1e3deaac5f763c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f3d55555555555555555555555555555555555558efeec7bde0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac67f767bcf78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaac47f763cf1ef07bc78f3c78f783de7bc0f03d55555555555555555555555fdfbb3c7879e3de780f3c7bc1ef7aaaaaaaaaaaab3c780f3c7bc7aaaaaaaaacf03d55555555555555555558f1ef079e3de0f78f1e78f1ef07bcf78f5555555555555555555556b7eec7bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaad2fdd9ef0f3de7bcf01e78f783deaaaaaaaaaaaaaab33f761e3c3cf79ef3c079e7aaaaaaaaaaaaac4fdd9e3c3cf7bd55555555555bc7bcf79ef3c079e3de0f78f1eaaaaaaaaaaaaaaaafcfdd9ef3c3cf79ef3c079e3deaaaaaaaaaaaab53f760f1e1e7bcf79e0f555555555559e3c3cf55555555558f3de79e3c3cf79ef3c1eaaaaaaaaaaae8fdd83c7879ef3deaaaaaaacf3d55556781e3c3deaaaab3d558f55555555).1
private def s119 : State := .scan 4382962731 8409984000 31 3
private def z119 : Certificate := (decode 4096 0x3de7bcf01e78f781ede01e7bcf0f555555651feec1ef0780f3de79eaaaaaaaaaad43fdd9e0f1e3de3cf783c079ef3deaaaaaaaaaaaaaaab7dfdd8f781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaab75fdd8f3de78f783c78f1ef1e7bc1e0f5555555555555555555576bfbb3c079ef3c7bc1e3c78f78f3de3d55555555555555555572bfbb000f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaab03cf79e1e0f1e3c7bc79ef5555555555581e3c78f78f3deaaaaaaaaaac1e07bd561edeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad2fdd8f1e3cf79eaaabb7dd98f78f3deaaabd7dd8f78f3cf783c079ef3c078f07bcf1e1e3c79e3cf55555555555555555555555555555621feecf78f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab65fdd8f3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab29fdd9e3c3c03cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaab9bf7601e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaaaaac6fdd9e3c079e3de0f78f1e79eaaaaaaaaaaaaaaacf0078f783def55555560f783deaaaab1ef7aaaaaaaaaaaaaaaaaaaaab57dd9f5555).1
private def s120 : State := .scan 3620708343 6657952400 29 4
private def z120 : Certificate := (decode 4096 0x3de3de3cf78f3c7879ef3def55555555555555abeec79e3c7879ef3de783d555555f9fbb0f3de7bcf0f5555555d9fbb078f0f3de7bdeaaaaaaaf8fdd9e1e78f0f3de7bd5555555560f1e1e7bcf7aaaaaaab3d55555555560f1e79e3c3cf79ef7aaaaaaaad8fdd87bc79e3c3cf79ef555555555687eecf0f3c787bd55555583deadeaaaaaaaac780f3de3deaaaab07bc7aaacf7bd555607bdeab3d55bd55555555bc79e07bd59dfbb1e0f1e1e7bcf79e1eaaaaaaaaabe3f76f07bc79e3c3cf79ef555555555563c79e3c3deaaaaaab0f3deaab07bd59eaaaaaaaaab0783de3cf1e1e7bcf7aaaaaaaaaae0fddbc1ef1e7bd55559e1ef559eaaaaaaac787bd6f555555563cf03cf556f56f5555).1
private def s121 : State := .power 27783 48400 19 3 4
private def z121 : Certificate := (decode 4096 0xf3c7bdef697eec79e1ef1e7bc79e3c3cf7bd555555555555abeec1e3de3cf78f3c7879ef7aaaaaaaaaaaaaab1e1e1e7bd5a5fbb3c1e7bcf7aaaab33f761e3c3cf7aaaaac4fdd9e7aaaaaaac1e7bcf7aaafcfdd9e3c3cf79ef555556a7eec1e3c3cf7aaaaaacf3d55555583c79e3c3deaaaaae8fdd83c787bd555567aaaacf03deacf5563d555555555555560feaacf1ef1e79e3cf78f3d55555dbeecf1e3c3cf78f3d5555583de3cf55559e1ef55bd55555555555563c7bc1ef1e3cf1e3de0f79ef03c0f3de78f783c78f3d555555555555555555555555555555555c0feeefd561fbeaab).1
private def s122 : State := .scan 8029287 14858800 41 4
private def z122 : Certificate := (decode 4096 0xf1e3d559ef01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaafafdd8f1e79e3c3cf79ef3c3d5555555555747eedef1e78f0f3de7bdeaaaaaaaaaf0fdd8f3c3cf7aaac3dbd5555555559e3c7bcf3de3cf7aaaaafdf763cf0f56f55555558f1e1ef55bd6f55555981eadeacf1ef5559e3c7bc79ef1e7bd555555bc79ef7aaaaaaac78f78f3de3cf7aaaaaab378f3de3cf5555563c7b37aaaaaab1e3c3cf7aaadeaacc3deb7bdbd6f5555678f1ef5556f55).1
private def s123 : State := .scan 297083619 564634400 43 3
private def z123 : Certificate := (decode 4096 0x3cf1e3def0f3de7bcf01e78f78f55555555555555e9fbb1e7bc1e3c3cf7aaaaaacf55555555559e3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaaaf87f763de03cf1ef07bc78f3c78f7bd55555555555555555f5fbb31e3cf79ef3c079e3de0f7aaaaaaaaaaaaaabb3f76f0f3de7bcf01e78f787aaaaaaaaaaaaaabd3f76f3c3cf79ef3c079e3deaaaaaaaaaaaab53f763c3cf79ef3c079e3def55555555555555c9fbb1e3c79e3c3cf79ef7aaaaaaaaaacc3cf1e1e7bcf7aaaaaaaaacc79e3c3cf5555563d98f55555555555678f1ef3c7879ef3de783d55555555556c7eecdef1e78f0f3de7bcf5555555555e1fbb1e3c79ef55566f1e7acf7aaaaaaaaab1e3c79ef1e7bd55557efbb1e7bdeaaaaacc079ef1ef55555bd6f1e7bc79eaaaaac79ef5556f3d6f55555).1
private def s124 : State := .scan 248907897 475481600 47 3
private def z124 : Certificate := (decode 4096 0xf1e3c7bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaab81fddbc79e1e7bcf79e03cf1ef07bd55555555555555d9fbb03c3cf79ef3c079e7aaaaaaaaaaaab93f7678f0f3def5555555555555563c79e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaabfbf766f1e1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaadcfdd9bde1e7bcf79e03cf1ef0f555555555555557a7eec7bc7879ef3de780f3d55555555555627eec1e1e7bcf79e0f5555555555980f3de7bdeaaaaacc3c7b37aaaaaaaaaaaaaac78f78f3c3cf1e1e7bcf79e1eaaaaaaaaaaab078f0f3de7bd55555559eaaaaaaacc3c79e1e78f0f7aaaaaab07bd5bd55555bc78f1e78f0f3deaaaaaaab378f3c7879eaaaaaab1e79eab3deaaaaaac3cf0f3deaab0f6f5555598f03d59eaccf6f6f5555555).1
private def s125 : State := .scan 10703039571 20921190400 59 2
private def z125 : Certificate := (decode 4096 0x3de3de0f79ef03c0f3de78f783cf55555555555555555555753fbb3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab89fddbde3cf1e3de0f79ef03c0f3de78f783cf555555555555555555555555763fbb31e00f3c7bc1ef1e3cf1e3de0f79ef5555555555555555555558dfbb31e03cf1ef07bc78f3c78f7bd555555555555555556d7eedef3c079e3de0f78f1e79eaaaaaaaaaaaaaaab2bf763de7bcf79e03cf1ef07bc78f55555555555555557e7eec1e7bcf79e03cf1ef07bd55555555555555d9fbb301e7bcf79e03cf1ef5555555555556607bcf79e0f555555663cf79e0f55555663de787aaaab3de783d555563deb379eb3d5555555555555).1
private def s126 : State := .scan 248907897 475481600 41 3
private def z126 : Certificate := (decode 4096 0x7bc78f7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaab0dfddbc79e78f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555580feec01e78f783de3c79e3c7bc1ef3def555555555555555555555cdfbb3c7879e3de780f3c7bd55555555678f01e79eaaaaaac01ef5555bd55555555555555556cfbb31eb3c78f78f3c03cf1ef07bc78f3c78f783de7bd55555555555555555555637eec3cf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaad2fdd9e3c3cf1ef3c1eaaaab3c787aaadeaaaaaaaaaaaaaaaab3cf1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab307fdd8f1e3de3cf7bd555555807fbb30fd55567d5).1
private def s127 : State := .scan 9209592189 18068300800 79 2
private def z127 : Certificate := (decode 4096 0x3de3c79e3c7bc1ef3de0781e7bcf1ef078f1ef55555555555555555555555555556a3fbb01ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaba1fdd9879e3de0f78f1e78f1ef07bcf78f55555555555555555556f7eecc1e03cf1ef07bc78f3c78f783def555555555555555555557d7eecc79e03cf1ef07bc78f3cf555555555555555757eeccf79e03cf1ef07bc78f3cf555555555555555595fbb3de780f3c7bc1ef1e3cf3d555555555555555563cf01e78f783de3c79ef55555555555555566f3c079e3de0f78f1e7bd55555555555555600f3c7bc1ef1e3d55555555555580f3c7bc1ef1e3d555555555555803c7bc7aaaab3c7bc7aaaab07bd563deab1ef555555555555555).1
private def s128 : State := .power 8029287 14858800 31 2 3
private def z128 : Certificate := (decode 4096 0x79e78f1ef5556cfbb078f78f7aaaaab1e1ef5bd55555558f1ef1e7bc1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf3d555555555555555555555555555555555557d3fbb3c7879e03cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaab9bf7678f01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaaacf0078f783de3c7aaaaaaaaacf1ef7aaaaaaaaaaaaaaaaaaaaab57dd83deaf9f766f78f1ef1e7bc3cf1ef07bc78f3c78f783de7bc0f55555555555555555555557b7eec3de780f3c7bc1ef1e3cf3d555555555555555657eecf1e1e78f79e03deaaaaaacf1e0f5556f5555555555555555b3eec1eacc78f78f3c7adeaaaaaaaaaab).1
private def s129 : State := .scan 232849323 445764000 47 3
private def z129 : Certificate := (decode 4096 0x3c78f78f3c079e3de0f78f1e78f1ef07bcf7bd55555555555555555555737eec3cf79e03cf1ef07bc78f3cf55555555555555555a5fbb3c7879e3de783d5555678f0f555bd555555555555555663c79e7bcf79e03cf1ef07bc78f55555555555555557e7eec79e3cf1e1e7bcf79e1eaaaaaaaaaaba3f760f1e1e7bcf7aaaaaaab3d5555566f1e0f3c7879ef3de787aaaaaaaaaaab23f766f1e78f0f3de7bcf55555555558f3c7879ef7aaaaaab0787bd555663d55555563c0f3deaab0f6f5566f1e7acf7aaac7955555555).1
private def s130 : State := .scan 232849323 445764000 41 3
private def z130 : Certificate := (decode 4096 0x7bc7bc79e07bcf781e079ef3c7bc1e3c78f78f3de3d55555555555555555555555555acfeec1e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaab31fdd9e3c3cf3de780f3c7bc1ef1e3cf3d555555555555555657eecf1e03cf1ef07bc78f3deaaaaaaaaaaaaaab3c01e3de3d55559eaaaaaaaaaaaaaaaaaaae5f7661ebe7dd98f1ef79ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab75fdd8f078f3c78f783de7bc0f03cf79e3deaaaaaaaaaaaaaaaaaaaaabd1fdd9bc1ef1e3cf1e3de0f79ef03c0f3de78f787aaaaaaaaaaaaaaaaaaaaaaaaaaae87f763c79e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaab3bf7601e78f783de3c79e3c7bc1ef3def555555555555555555555cdfbb30f79e03cf1ef07bc78f3cf555555555555555595fbb30f1e7bcf01e78f783deaaaaaaaaaaaacde7bcf01e78f783deaaaaaaaaaaab3de780f3c7bdeaaaaaaab0079e7aaaaab301eaaaaaaaaaaaaaaaaaaaf9f767d5).1
private def s131 : State := .scan 7218329013 14264448000 109 2
private def z131 : Certificate := (decode 4096 0x3de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3def555555555555555555555555555555555555555555555555555555555555555555555555555555769feecf01ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafb7f7678f783de1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd9fdd8f3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafa7f763cf1ef07bcf781e079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaca7f7678f1ef078f781e079ef3c7bc1e7aaaaaaaaaaaaaaab3c0781e7bcf1ef07bd555555555555580079ef3c7bdeaaaaaaab03cf7bd555555555555555555555555555555).1
private def s132 : State := .scan 232849323 445764000 31 3
private def z132 : Certificate := (decode 4096 0x1ef1e1e7bcf78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaeabfdd9e7eaaaaaac4fdd8f7bc79ef1ef3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e787bd55555555555555555555555555555555555555555555556ebfbb01e07aaaaac97f7661e3de0f79ef03d555555555d4feecc3c07bc78f3c78f7bd5555555555d0feecde7bc1ef1e3cf1e3de0f79ef03c0f3de78f7aaaaaaaaaaaaaaaaaaaaaaaaaab41fdd9ef79e3de0f78f1e78f1ef07bcf781ef5555555555555555555556f7eec1e78f783de3c79e7aaaaaaaaaaaacefdd980f3c7bc1ef1e3cf1e3def5555555555555583de0f7bd5555598f783def67aaaaaaaaaaaaaaaaaaaaaaaacdf767d55).1
private def s133 : State := .scan 6752630367 12942014800 43 3
private def z133 : Certificate := (decode 4096 0x1ef72fbb3c7bdbc1e7bcf01e3c1ef7aaaaaaaaaaaaaca3fdd8f3def1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab49fdd80f78f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555556c3fbb3c7879e3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaab3c780f3c7bc1ef7aaaaaaaaaaac01e78f783deaaaaaaaaac01e3deaab0f5bd555555555555555555558beec1eac78f79ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb9fdd8f3def3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaadefdd8780f3c7bc1ef1e3cf1e3def555555555555555557d7eecf1e1e78f79e03cf3d5555555678f01ef555559eaaaaaaaaaaaaaaaac798f79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaaf2fdd8f3cf1e1e7bcf79e03deaaaaaaaaaaac4fdd83c7879ef3de787aaaaaaaaaab3cf5555555bc79e79e3c3cf79ef3c1eaaaaaaaaaab63f760f1e1e7bcf7bd5555555679eaaaaaac79e07bd5bd56f55555555).1
private def s134 : State := .scan 6752630367 12942014800 31 3
private def z134 : Certificate := (decode 4096 0xf1e7bcf79e03cf07bc7aab50ff761e7bdeaabe0ff760783c78f1ef1e7bdeaaaaaaaaaabedfdd87bc1e3c78f78f3def55555555555565bfbb0f3de78f783c78f1ef1ef55555555555555bafeec3c0f3de78f783c78f7aaaaaaaaaaaaab15fdd9e3c787bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaace7f76079ef03c0f3de78f783cf55555555555555558f781e079ef3c7bc1e7aaaaaaaaaaaaaaab3c0781e7bcf1ef07bd555555555555580079ef3c7bc1ef5555555555601ef3c7bdeaaaab1e78f7bd55563c7bdeaaacf0f6f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb3f763c79ef00f3de780f55555555947fbb3c7879e1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def55555555555555555555555555555556e3fbb3c7bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555623fbb01ef1e3cf1e3de0f79ef03c0f3de78f787aaaaaaaaaaaaaaaaaaaaaaaaaaae87f7600f1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaab07bc1ef1e3cf1e3de0f79ef03d555555555555555555561e0f78f1e78f1ef07bcf7bd555555555555555607bc78f3c78f783de7bd555555555555556078f1e78f1ef7aaaaaaaab0f1e79eaaaab03cf3d55583deadeaaaaaaaaaaaaaaaaaaaaaaaaaddf761ef5ebeecdf555).1
private def s135 : State := .scan 8029287 14858800 29 4
private def z135 : Certificate := (decode 4096 0x3de079ef3d555bbeecf1e3de3deaaaac5f7678f1e1e7bd5567aaaaaaaaaf7f6bfb9fc3eafbb378f0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb2ff76f1e3c0f03cf79e3def55555555555a2feecc1ef3de0781e7bcf1ef55555555555555ecfeecc1fd555555cbeed7eaac1e3c79eaaac1e7aab1e3d5555599ef1e7bcf0f555556d1feecf7bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade7f763c79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaaf2fddbdef3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaae2fdd8f3de0f1e1e7bcf7bd5555555679eaaaaaaaaaaaccfd59f555).1
private def s136 : State := .scan 184673601 356611200 71 3
private def z136 : Certificate := (decode 4096 0x7bc1ef1e3cf1e3de0f79ef03d555555555555555555e0feec079e3de0f78f1e78f1ef07bcf78f555555555555555555555edfbb3c7879e3de780f3c7bc7aaaaaaaaaab3c780f3c7bd55555559e0f55555555555559bc7bc079e3de0f78f1e78f1ef07bdeaaaaaaaaaaaaaaaaaaaafafdd8f79e03cf1ef07bc78f3cf555555555555555595fbb307bcf79e03cf1ef07bc78f7aaaaaaaaaaaaaaaab0bf7661e3cf79e03cf1ef55555555566f3de780f3cf555555559ef3c079eaaaaac07aab37aaaaaaaaaab1e3cf79ef3c079e3de0f78f1eaaaaaaaaaaaaaaaafcfdd980f3de7bcf01e78f78f555555555555559878f3de783d555559bcf79e07aaaaab3de7acf7aaaaaaaaac1e1e78f79e1eaaaacf3dbd5555556603cf1ef56f55559879e6f55555555).1
private def s137 : State := .scan 184673601 356611200 59 3
private def z137 : Certificate := (decode 4096 0x7bc79e7bcf1ef7aaaac37f7603de7bc0f03cf79ef5555555555557b3fbb3c7879e0f3c7bc1ef1e3cf1e3de0f79ef03d5555555555555555555555edfbb3cf01e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaaaaabebf767803c7bc1ef1e3deaaaaaaaaacf1ef7aaaaaaaaaaaaaaaaaaaab378f01eab55fdd9bdef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab79fdd8f3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf1fdd8f78f1e78f1ef07bcf7bd555555555555723fbb303de0f78f1e78f1ef7aaaaaaaaaaaab81fdd9878f01e78f783de3c79ef55555555555555f5fbb37bcf01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaaaeafdd9ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaac01e78f783def5555555555980f3c7bc1ef55555583deab37aaaaaaaaaaaaaaaaaac79f555).1
private def s138 : State := .scan 7940964843 15690892800 103 2
private def z138 : Certificate := (decode 4096 0x1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e783d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555665feecf7bc1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de07bd55555555555555555555555555555555555555555555555555555555555555555555555557c9feecf01e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783def5555555555555555555555555555555555555555555555555596feecf1ef07bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad67f763c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab69fdd878f1ef07bcf781e079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad27f7678f1ef078f781e079ef3c7bc1e7aaaaaaaaaaaaaaab3c0781e7bcf1ef07bd555555555555580079ef3c7bd5555555bd555555555555555555555555555).1
private def s139 : State := .scan 6832923237 13551225600 193 2
private def z139 : Certificate := (decode 4096 0xf3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1ef555555555555555555555555555555555555555555555555555555555555555555558c7fbb3cf01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1ef5555555555555555555555555555555555555555555555555555555555555555c47fbb01e3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab60ff76079ef3c781e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c78f783de0f01e7bcf01e3c1ef3c7878f1ef555555555555555555555555559e0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f7bd5555555559e007bd56f55555555555555555555555555555555555).1
private def s140 : State := .scan 184673601 356611200 37 3
private def z140 : Certificate := (decode 4096 0xf079e3de0f783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab887fdd8f1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555877fbb1e3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf7bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555635feecf1e3de0fbf5555555555555555556b7eecf79ef3de780f3c7bc1ef1e3cf1e3de0f1ef03c0f55555556780f7aaab01edeaaaaaaaaaaaaaaaaaaaaaaaaaaaabf3f766f78f0f3cfd5555627eecf1e78f0f3cf678f79e3de1eaaaaabf5fdd9e007bc1ef3de0781e7bcf7aaaaaaaaaaaaaaada7f7678f783c3c79e3c7bc1ef3de07bd55555555555555581e78f1ef07bcf781ef5555555555555583c78f783de7bc0f5555555555559e3c7bc1e3def559ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab23f7663c7d55555).1
private def s141 : State := .scan 4247492823 8216916400 43 3
private def z141 : Certificate := (decode 4096 0x3de7bcf79e03cf1ef079e3cf78f55556c1feec1e3c7bc79ef1eaaaaaaaadf7f761e0f1e3c7bc79ef7aaaaaaaaaaafb7f7678f1ef078f781e079ef3c7bc1e3c7bd555555555555555556780f03cf79e3de0f3d55555555555556001e7bcf1ef079eaaaaaaaaaab03cf79e3c0f7aaadeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafcfdd9e3c7bc79ef780f3de780f1ef55555555555711feec79e3c3cf3de0f78f1e78f1ef07bcf781e079ef3c7bd5555555555555555555555555783fbb3cf3c7bc1ef1e3cf1e3de0f79ef03c0f555555555555555555555555bdfbb3c01e3de0f78f1e78f1ef7aaaaaaaaaaaaaacf1ef07878f5559eaaaaaaaaaaaaaaaaaaaaaaac79e1e78f0f3c7bcf01e78f783de3c79ef5555555555555555678f01e78f783def555555555559e00f3d56f555555555555558f3c7879e3def55bd555555555555555).1
private def s142 : State := .scan 152556453 297176000 103 3
private def z142 : Certificate := (decode 4096 0x1e3de3d55a0feecf0079eab7aaaaaab1ef1eabc1fdd9bc7bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaab81fdd879eafefdd980f3c7bc1ef1e3cf1e3de0f7bd5555555555555555678f783de3c79e3c7bdeaaaaaaaaaaaab1ef07bc78f3cf55555555607bc78f3cf5555555581e3c79ef55555bc0f56f5555555555555583c7bd55fdfbb3c3d5559bc0f3cf5557b7eecc079e3de0f78f1e79eaaaaaaaaaab3c7bc1ef1e3cf3d55555555563de0f78f1e7bd5555555607bc78f3deaaaaaaac0f7adef55555555555807aaacc079e3de0f7aaaaac3c7aac3d5bd555bd555555).1
private def s143 : State := .scan 12051959787 23774080000 103 2
private def z143 : Certificate := (decode 4096 0x783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7bd55555555555555555555555555555555555555555555555555563bfbb3de0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab55fdd9e03c78f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d555555555555555555555555555555555e4feecf79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f5555555555555555555555555555555613fbb1e78f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaacc7f76f78f1e78f1ef07bcf781e079ef3c7bc1e3c7bd5555555555555555555555555555a8feec1ef1e3cf1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaaaaab78f078f1ef07bcf781e079ef55555555555555556781ef07bcf781ef55555555558f03de7bc0f55555556079ef7aab1ef7aacf79555555555555555555555555).1
private def s144 : State := .scan 11136621069 21991024000 131 2
private def z144 : Certificate := (decode 4096 0xf3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac17f763c1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad67f76f7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c3d5555555555555555555555555555555555558cfeec1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555713fbb781e78f1ef07bcf781e079ef3c7bc1e3c78f78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c7bc1ef3de0781e7bcf1ef078f1ef55555555555555555555555556781ef07bcf781e079ef3c7bc1ef555555555555555555558f03de7bc0f03cf79e3def5555555555555556079ef03c0f3de7bd555555555563de0781e7bd555555556780f03d55555603dbd55555555555555555555).1
private def s145 : State := .scan 152556453 297176000 73 3
private def z145 : Certificate := (decode 4096 0xf1e1e7bcf79e03cf1ef07bc1e7bd57e3fbb0f6f555555555555555555555f1fbb79e3c3cf7878f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae13fdd9ef79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c783d555555555555555555555555555555555555555555555555555555555555c87fbb3c078781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d5555555555555555555555555555555555555555574bfbb5faaaaaaaaaaaaad8fdd8f3c7879e7eaaaaab3c079ef3de780783deaab21fdd87bc1ef5555a0feec3c1ef555607bd5561eaaaaaaaaaaaaaacc0f79e3deb11fdd9e00f1ef555bd5555555661ef723fbb3cf783deaaaf07f767803c7bd5561eb1eaaaaaaaab37d5555555).1
private def s146 : State := .scan 9305943633 18424912000 181 2
private def z146 : Certificate := (decode 4096 0xf3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacd7f7600f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae97f760781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d55555555555555555555555555555555555555555592feecf01e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7bd555555555555555555555555555555555555555580079ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00f79e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaaab3c78f783c78f1ef1e7bc1e03cf79ef5555555555555555555555678783c78f1ef1e7bc1e0f555555555555555581e3c78f78f3de0f07aaaaaaaaaaaaaaab0781e3de3cf7bd555555607bc79ef7aaaaab3d555555555555555555555).1
private def s147 : State := .scan 9305943633 18424912000 137 2
private def z147 : Certificate := (decode 4096 0x78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0cff76f0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab94ff760f780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae23fddbc1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf555555555555555555555555555555555555555555555555555555555907fbb0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf3d55555555555555555555555555555555555555555555555555555567bfbb3c1e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad37f763df55555555555).1
private def s148 : State := .scan 9000830727 17830560000 157 2
private def z148 : Certificate := (decode 4096 0x3cf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd8ff760f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1ef5555555555555555555555555555555555555555555555555555555555555555611feecf1e3de0f3cf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bd5555555555555555555555555555555555555555555555571bfbb3c79ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaed7f76001e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c7bd55555555555555555555555555555555555555555581e78f1ef078f1e3de3cf783c079ef3c078f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaab078f1e3de0f783c1eaaaaaacf0f56f55555555555555555555555555555555).1
private def s149 : State := .scan 152556453 297176000 59 3
private def z149 : Certificate := (decode 4096 0x7bcf01e78f783de3c79ef555555555555555d5fbb3de780f78f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab247fdd9e3de0f797eaaaaaaaaaaaabcbf76f79ef3c079e3de0f78f1e7bd5555555555555555a5fbb3de7bcf01e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbaff767bc3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557c5feec3f555555555617eec78f1e1e7bcf79e03cf1ef07bc783deacf55555555555555555555589fbb37d555).1
private def s150 : State := .scan 7170153291 14264448000 409 2
private def z150 : Certificate := (decode 4096 0xf783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f7bd55555555555555555555555555555555555555555555555555555555555555583c0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef078f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f7bd5555555555555555555555555555555555559e3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f7bd55555555555555555555555555555555556781e07879e3c0f7803c783c78f78f0f5555555555555555555555556781e3c0f7803c783c78f7bd5555555555555555559e3c0f003c7bd555555801ecf5555555555555555555555555555555555).1
private def s151 : State := .scan 7170153291 14264448000 313 2
private def z151 : Certificate := (decode 4096 0xf0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf5bfdd9e00f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e3d555555555555555555555555555555555555555555555555555555555555555555555cd7fbb03de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f0787bd5555555555555555555555555555555555555555555555555555555555555555555555655feec1ef3c781e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3d555555555555555555555555555555555555555555555555555555555555555555555555555605feec78f3c781e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f7bd5555555555555555555555555555555555555555555555555555555555555555559e1f555555555555555555555555).1
private def s152 : State := .scan 2898572607 5661202800 73 3
private def z152 : Certificate := (decode 4096 0x3cf79ef3c079e3de0f781ef1ef555781feec3c78f7aaab3dfdd9e3c7bc1e0781e7bcf1ef079eaaaaaaaaaaaab25fdd9e03c0f3de78f783deaaaaaaaaaaaaac003cf79e3de1eaaaaaaaaac0f3c78f7aaacf3d555555555555555555555555555555555585fbb01e7bcf79e03cf1ef07bc78781e079ef3c7bc1e7aaaaaaaaaaaaaad17f7678f1ef078f781e079ef3c7bc1ef5555555555555559e03c0f3de78f787aaaaaaaaaaaab000f3de78f7aaaaaaab03cf1ef56f5555555555555555555555555555555555599fbb3c7879e3c0f03cf79e3de0f1e3c7bc79ef5555555555555555555592feecf01e78f783de079e3c7bc1ef3de0781eaaaaaaaaaaaaaaaac1e3c7bc1ef3de07bd5555555555559e3c7bc1e7b7aaaaaaaaaaaaaaaaaaaaaaacf1e03cf1ef07bc0f3c78f783de7bc0f555555555555560f1e3de0f79ef1eaaaaaaaaaacf1eaaaaaaaaaaaaaaab3c079e3de0f5555555555555555555).1
private def s153 : State := .scan 8029287 14858800 19 4
private def z153 : Certificate := (decode 4096 0x3de78f1ef1e7bc7bd55555555593eede78f1ef3de0f78f1e78f1ef07bcf781e079ef3c7bd55555555555555555555555555a0feec79ebfaaaaaaab27dd9ef03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf23fdd9e7bcf781e079ef3c7bc1e3c78f781e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c7bd555555555555555555555555555555555555555555d23feecf3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab187fdd83c079f3faaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaee7f763def07bc78f3c7aaaaaaaaaf07f7660feaaaab47dd9ef1e7bcf1e3c3cf78f555563cf0f7aadeaaaaaaaaaab6f76f1ef1e3cf1e3de0f79ef03c0f3de78f783d5555555555555555555555556a3fbb3efd556deedef079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f1ef5ce3feec783c78f781e7bc7aaaab07bc7aaacf7bd55555555555555555555555555555555555555555555555555555555555555555555555555555555947fbb0fd575eec7d55).1
private def s154 : State := .scan 2320463943 4295064400 31 4
private def z154 : Certificate := (decode 4096 0x1e3de3de3cf78f3c7879e7bcf0f555657eecf1e1eaab3d5555555555555572fbb3c78f1ef1e78f01ef55556d7eec1ef3de783d55555617eecf1e1e78f7bd567bdeaaaaaaaaaaaaaaaab078f78f3c1e7bcf79e0f5555555599fbb0f1e1e7bcf79e0f555555555589fbb3c7879ef7aaaaaaaaaaaaaab1e1e3cf0f3c787bd55555583deadeaaaaade3cf3dbd555555555563cf1e3c079ef3de780f3cf5555555555599fbb1e1e7bcf79e03deaaaaaaaaaad4fdd8f3de0f1e1ef55555bd55555555583c7879e3c3cf79ef7aaaaaaaaac8fdd8f3de1edeaaaaaaaac780f3de3deaaaab7adeaaaaab3c0f1e1e7bc7bd555563cf5555558f0f7adeaaaacf5555).1
private def s155 : State := .scan 2320463943 4295064400 19 4
private def z155 : Certificate := (decode 4096 0x3cf79e3c79ef7ae2fdd8f3c7bd7c7eec1ef567bd55555555555a3eecf7bc79ef1e1e7bcf7aaaaaae4fdd9e3c7879ef1e78f0f3de7bdeaaaaaaaaaaaac79e1e78f0f3def5555555583c7879eaaaaadeaaaaaaaaaaaabaf763de3c3cf79ef7aaaaaab93f763def1e7bc79e3c3cf79ef3d55555555555559beecf0f1ef1e7bc1ef5ddfbb3c7879e3def559e7b7aaaaaaaaaaaaaaabe7dd9e3c7879e1e78f0f3de7bdeaaaaaaaaac1e3c3cf7aaaaaacf5555563cf07b7aadeaaaaaaaaaaadf555).1
private def s156 : State := .scan 4695327 8857200 59 4
private def z156 : Certificate := (decode 4096 0x3c1e3cf1e1e7bcf79e0f55555555555747eec1e3c3cf79ef5555555679eaaaab3c0f1e1ef555559eaac7aaaaade3c79e3c3cf79ef3c1eaaaaaaaaaab63f766f1e78f0f3de7bcf07aaaaaaaaaaaab1e78f0f3de7bdeaaaaaaab07879ef55555980f7aab37aaaaaac0f3c7879ef3def55555555560f1e1e7bd555556f5566f1e78f0f3d555558f663d55563cf7ab7aaaaab78f03cf7aaac3dbd55983dbd563cf59ef5558f7aaab03deab7acdef65555).1
private def s157 : State := .scan 220680369 425145600 67 3
private def z157 : Certificate := (decode 4096 0x1e03cf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaaaab5bf766f3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaadafdd8f7bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaab8bf761e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaadcfdd980f3de7bcf01e78f78f555555555555559878f3de783d555559bcf79eb7aaaaaaaaaaac1ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaaf2fdd83cf79ef3c079e3de0f7bd55555555555555b9fbb3c7879ef3def55555555559bc7bc3cf79ef3c079e3de3d55555555555557a7eec1e1e7bcf79e03cf1ef55555555555555980f3de7bcf01ef55555555559878f3def5566f3d555555558f07879ef3de783d5555555556603cf79ef7aaaaab30f1ecdeaaaaab0f59bd5555).1
private def s158 : State := .power 4695327 8857200 47 1 3
private def z158 : Certificate := (decode 4096 0x3c78f781ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaab39fdd9e1e3cf1e3de0f79ef03c0f3de78f787aaaaaaaaaaaaaaaaaaaaaaaaf47f7607bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaab81fdd9e3c3cf79e3c079e3de0f7aaaaaaaaaab3c03dbd55555555555555555bc1e03cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaab9bf760f79e03cf1ef07bc78f3cf5555555555555555797eecf1e1e3cf79e03deaaaaaab79e3c3d55607aadeaaaaaaaaaaab3c079ef3de780f3c7bc1ef55555555555555767eecf1e1e3cf7bd55bcf7bd55555555583c7878f6f555555bd555555558f1ef0f07bcf781e079ef3deaaaaaaaaaaaaae67f7679ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaab91fdd83c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaabfbf7678f0f3de78f01e78f78f5555555559e01edeaaaaaaaaaaaaaaaaacde3eaaaab).1
private def s159 : State := .scan 201899061 389716800 73 3
private def z159 : Certificate := (decode 4096 0x1e03cf1ef07bc78f3c78f7bd555555555555555556d7eecf1e1e7bcf1e0f55567aaaaaaaaaac7bde780f3c7bc1ef1e3cf3d555555555555555657eec79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaab4bf7660f3de7bcf01e78f783def555555555555556e7eecc0f79ef3c079e3deaaaaaaaaaacc79ef3c079e7aaaaaaaab79ef3c079e7aaaaaaaab1ef3c079e7aaaaaaaaccf79e07aaaacf07aab7aaaaaaaaaab1e0f3de7bcf01e78f783deaaaaaaaaaaaaaaecfdd980f3de7bcf01e78f7aaaaaaaaaaaab303de7bcf07aaaaaab31e7bcf07aaaaab79ef3c1eaaaaac7bcf0f5555667bcf59eaaaaaaaac1e1e3cf7bd55bcf7bd5555556603c79ef55bd5559bd5555).1
private def s160 : State := .scan 201899061 389716800 67 3
private def z160 : Certificate := (decode 4096 0x7878f3c78f783de7bc0f5555555555555598feecc3de3c79e3c7bc1ef3de3d555555555555557c3fbb07bc78f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaae87f763c79e3de0f78f1e78f1ef07bcf781ef5555555555555555555555677eec03cf1ef07bc78f3c78f7bd5555555555555555cdfbb30f79e03cf1ef07bc78f3cf555555555555555595fbb303de7bcf01e78f783de3c7aaaaaaaaaaaaaaaab31e7bcf01e78f783def5555555555555bcf79e03cf1ef07bd5555555555558f79e03cf1ef07bd55555555555667bcf01e78f7aaaaaaab3c079e7aaaaab01eaaaaaaaaaaaaaab0f1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaab01fdd801e78f783de3c79e3c7bc1ef3deaaaaaaaaaaaaaaaaaaaab1bf7678f0f1e7bcf01e78f7aaaaaaaaab79e3c07bd5555600f7aaaadeaaaaaaaaaab37d5).1
private def s161 : State := .power 201899061 389716800 59 1 2
private def z161 : Certificate := (decode 4096 0x7bc79e3c0f3de7bd555555f2feec3c7bc1ef3de0781e7bd5555555555555753fbb3c7878079e3de0f78f1e78f1ef07bcf7bd55555555555555555555737eede78f01e78f783de3c79e7aaaaaaaaaaaaaaab0079e3de0f78f1e79eaaaaaaaaaaaaaac01e3de0f7bd55555583de0f7aaaaac3c1ef5556f7aaaaaaaaaaaaaaaaaaaab78f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781ef5555555555555555555555555555555555555555555555555555555601feec7dd7f766f7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab85fdd8f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab89fdd83c79e3c7bc1ef3deaaaaaaaaaaaf47f7660f783de3c79e3c7bdeaaaaaaaaaaab41fdd987803cf1ef07bc78f3deaaaaaaaaaaaaac6fdd9bcf79e03cf1ef07bc78f3cf5555555555555556780f3c7bc1ef55555587acc7aaaaaaaaaaaaaaaaaaab).1
private def s162 : State := .power 201899061 389716800 47 1 2
private def z162 : Certificate := (decode 4096 0x3def1e78f0f1e1eabedfddbcf0f03cf79e3deaaaaaaaad97f763cf781e079ef3c7bd555555555557f3fbb00f3c78f783de7bc0f03d55555555555555613fbb1e3cf1e3de0f79ef03c0f5555555555555555763fbb0f78f1e78f1ef07bcf781ef5555555555555555c8feede078f1e78f1ef07bcf781eaaaaaaaaaaaaaaac3c79e3c7bc1ef3de07aaaaaaaaaaaaaaac0f3c78f783de7bc0f555555555555560f1e3de0f79ef1eaaaaaaaaaacf03de0f79ef7aaaaaaac7bc0f7acf6f5555555555555555555555555555555a1fbb3de3c78f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783def55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557a0ffbb3c7879ef3de7bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c3d55555555555555555555555555555555555555773fbb3c078f1e78f1ef07bcf781e079ef3c7bc1e3c7bd5555555555555555555555555557a3fbb1ef723fbb31ef07bc78f3c78f783de7bc0f03d555555555555555556079e3c7bc1ef3de07bd555555555555560f1e3de0f79ef03d55555555555678f55555555555555555555555555c1fbb).1
private def s163 : State := .scan 7892844687 15260955600 67 3
private def z163 : Certificate := (decode 4096 0x1e1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaab39fdd878f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaec7f7678f0f1e780f3c7bc1ef1e3cf1e3def555555555555555555757eede78f01e78f783de3c79ef555555555555555803cf1ef07bc78f7aaaaaaaaaaaaac01e3de3d555583de3d55587b7aaaaaaaaaaaaaaaaaacf078f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555580feecf1e1e3cf79e03cf1ef07bc78f5555555555555556f3c780f3c7bc1ef5555555555600f3c7bc7aaaaaaaac03dbd555555555555560f1e1e3cf79e03cf1ef1eaaaaaaaaaab79e3c079e7aaaaaab007bd5556f5555555559e3c3c7bd6f555555555).1
private def s164 : State := .scan 7892844687 15260955600 43 3
private def z164 : Certificate := (decode 4096 0xf1e7bcf79e03cf1ef03d9ec1ef5fafeec79e1e0781eaaaaab45fdd8f781e7bc0f7aaaaab1ef03deaaaab3c07aaac0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaecfdd9ef3c7879ef3de7800f03cf79e3def55555555574bfbb3c7bc1e79e3c7bc1ef3de0781e7bd555555555555555584feec0f3c78f783de7bc0f03d55555555555555558f3c78f783c7bc0f55556787ab3d5555555555555555555555555555556c7eec78f78f3de1ef3c7bc1e7aaaaaaac37f7678f0f3de79e78f783de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaaaaaab7bf767803c7bc1ef1e3cf1e3def555555555555559e3de0f0f1eaab3d555555555555555555555556f1f555555).1
private def s165 : State := .scan 173727099 336573600 79 3
private def z165 : Certificate := (decode 4096 0x780f78f1e78f1ef7aaaaaaaaaaba1fdd9879e3de0f78f1e79eaaaaaaaaaab7bf7660f01e78f783de3c7bd5555555555557d7eecc79e03cf1ef07bc78f5555555555555757eedef3c079e3de0f78f1e79eaaaaaaaaaaaaaaab2bf763de780f3c7bc1ef7aaaaaaaaaaaab33de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaacf01e78f783de3c7aaaaaaaaaaaab00f678f78f5555678f7aac7aaaaaaaaaaaaaab07878f3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaade78f01e78f783def55555555555803cf1ef07bd555555555803cf5587adeaaaaaaaaaaaacc078f3de780f3c7bc1ef7aaaaaaaaaaaaade78f01e78f78f555555555803cf1ef555555607aaaaaaaaacc0f79e3c07bd555567aaaacc79e3c1eaaac0f55bd555bcf79e0f55567aaac78f07aaab7aaccf79ef5655555555).1
private def s166 : State := .scan 11639715633 22887004800 79 2
private def z166 : Certificate := (decode 4096 0x7bde78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e7878f5555555555555555555555555555555555555555555555586feecf303def55b4feecc1e3c79e7aaaaad47f76607bc78f3deaaaaaad87f760f78f1e78f1ef07bcf781e079ef3c7bc3d55555555555555555555555555743fbb3c1ef1e3cf7aaaaaaab21fdd99ef79e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaaadefdd9e3cf1ef07bc78f3c78f783de7bc0f55555555555555555555559dfbb0078f7aaacf1ef07bc78f3c78f7bd555555555555560f7aac7bc1ef1e3cf3d55555555563de0f78f1e79eaaaaaaaade0f78f1eaaac3c7aaacf5555555555555555555).1
private def s167 : State := .power 173727099 336573600 59 1 2
private def z167 : Certificate := (decode 4096 0xf3de3cf1e1e07bd574bfbb79e7bc1ef3de07aaaaaaaac67f760f1ef07bcf781eaaaaaaaaaaf27f76007bc78f3c78f783de7bdeaaaaaaaaaaaaabe1fdd80f78f1e78f1ef07bcf7bd55555555555555743fbb0f07bc78f3c78f783de7bd555555555555555bc0f1e3cf1e3def5555555561e3cf1e3def5555555581e78f1ef7aaaaaab079eab3c7aaaaaaaaaaaaaaaaaaaaaaaaaae0fddbcf78f0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb2ff7678f0f3de7bcf1ef07bcf781e079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaca7f76780f07bc78f3c78f783de7bc0f03cf79e3de1eaaaaaaaaaaaaaaaaaaaaaaaaaaba1fdd8f78f55e0feecc7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaac0f3c78f783de7bdeaaaaaaaaaab078f1ef07bdeaaaaaaab3cf5555555555555555555555555581fbb).1
private def s168 : State := .scan 8165173653 16155532800 127 2
private def z168 : Certificate := (decode 4096 0x1e3de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab54ff7678f783def078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafb7f763def3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef55555555555555555555555555555555555555555555555561bfbb00f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab55fdd9e3c7bc1e3de0781e7bcf1ef078f1e3de3cf783c079ef3c3d555555555555555555555555555555556780f03cf79e3de0f1e3c7bc79ef0780f3de7bd555555555555555555555555555556001e7bcf1ef078f1e3de3cf78f55555555555555555556079e3c7bc1e3c78f78f3deaaaaaaaaaaaaacf1e078f1ef55555583cf55555555555555555555555555555555).1
private def s169 : State := .scan 173727099 336573600 47 3
private def z169 : Certificate := (decode 4096 0xf1e7bcf7bcf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555718ffbb3c01fd55555555d9fbb1e5fbc79ef0fd5563c3c0f555a2feecf1e1e1e3de0f78f1e78f1ef7aaaaaaaaaaaaabfbf76f3c0f3c7bc1ef1e3cf3d5555555555556b7eec01e78f783de3c79e7aaaaaaaaaaaaaab0078f783de3c79ef555555555560f783de3c79ef55555555561e0f78f1eaaaaaade07b7bd555555555555555555559807bcf78f55555ecfeecf1e1e7bcf3c079e3de0f78f1e79eaaaaaaaaaaaaaafafdd9e00f1ef07bc78f7aaaaaaaaab3c7bdeaaaaaaaaaaaaaaaab31f55555555).1
private def s170 : State := .scan 7470265257 14809238400 211 2
private def z170 : Certificate := (decode 4096 0xf1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1ef55555555555555555555555555555555555555555555555555573bfbb03c79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e3d555555555555555555555555555555555555555555555563c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c3c1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f3d5555555555555555555555555555555555555581e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f3d555555555555555555555555555555555555560f1e07bc79ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaac7879ef0780f3de780f1e0f79ef55555555555555555555583de0f01e7bcf01e3c1ef7aaaaaaaaaaaaaaaaaab1e0f01e7bcf01e3c3d55555555555555560780f3de780f1e1eaaaaaaaaaaaaaaac1e03cf1e7aac3d6f555555555555555555555555555).1
private def s171 : State := .scan 7470265257 14809238400 163 2
private def z171 : Certificate := (decode 4096 0xf1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafb3fdd9e078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad13fdd8f781e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e0f555555555555555555555555555555555555555555555555555555555555721feec3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3cf555555555555555555555555555555555555555555555555555555555555f07fbb3cf1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad03fdd81f555555555555).1
private def s172 : State := .scan 7470265257 14809238400 137 2
private def z172 : Certificate := (decode 4096 0xf3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1ef55555555555555555555555555555555555555555555555555555555555555555555555555555704ffbb783c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab96ff76f7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555fd7fbb1e3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555725feec7d555555).1
private def s173 : State := .scan 4695327 8857200 37 4
private def z173 : Certificate := (decode 4096 0x7bcf1ef555566783de3c79e3c7bc1ef3de3d555555555555555743fbb37879e3de0f78f1e78f1ef07bcf79eaaaaaaaaaaaaaaaaaaaaf6fddbc079e7bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac65ff7607faaaaaafafddb7f5567afecc7bd59e3c7bc1e1e3cf1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaaaabd1fdd81ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaae07f7678f0f3de78f01e78f783deaaaaaaaaaacf00f6f55555555555555567800f3c7bc1ef1e3cf1e3de0f79ef5555555555555555555558dfbb3c7879ef3c780f7aaaaacf555555555583c7879ef3c787aaadeaaaaaaab7aaaaaaaaab4fe3c1fde5faaaaaac7e3c7d55555).1
private def s174 : State := .scan 145555137 283430400 101 3
private def z174 : Certificate := (decode 4096 0x3cf3c7bc1ef5555580feec3cf1ef07bd555555ddfbb0078f7aaac1ef558f555555555bcf79e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaabfbf76780f3c7bc1ef1e3cf1e3def555555555555559e3de0f0f1ef55567aaaaaaaaaaaaab1e79e3de0f7aaaaaadefdd9e00f1ef5559eaaaaaab33de780f3c7bc1ef1e3cf1e3de0f7bd5555555555555555555580f3c7bc1ef1e3cf3d5555555555678f783de3c79ef55555555563de0f78f1eaaaaaade07b7bd55555555556780f3c7bc1ef1e3cf7aaaaaaaaaab3c7bc3d5555555580f3c7bc7aaab0f6f5559ef55555555).1
private def s175 : State := .scan 11498855823 22674432000 101 2
private def z175 : Certificate := (decode 4096 0x1ef1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabcdfddbcf7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad17f7678f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c7bd5555555555555555555555555555555555555673fbb01e3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadc7f7678f1e78f1ef07bcf781e079ef3c7bc1e3c7bd5555555555555555555555555557a3fbb1e3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaaaf87f76f07bc78f3c78f783de7bc0f03cf79ef55555555555555555555561e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaac783c78f783de7bc0f7aaaaaaaaaaaab3c0f783de7bc7aaaaaaaac7bcf555555555555555555555).1
private def s176 : State := .scan 10625525001 20973849600 115 2
private def z176 : Certificate := (decode 4096 0x1e7bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c3d55555555555555555555555555555555555555773fbb3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab99fdd8f3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c07bd555555555555555555555555555555555594feede0f3c79e3c7bc1ef3de0781e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab31fdd878f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555583c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaab3c0f783de7bc0f03cf79e3deaaaaaaaaaaaaaaaab1ef03cf781ef5555563de07bd55556780f7aaab0f55555555555555555555555).1
private def s177 : State := .scan 145555137 283430400 73 3
private def z177 : Certificate := (decode 4096 0x1e78f0f3de7bcf01e78f783c3cf7aab71fdd81e7bd5560f7ab7aaaaaaaaaaaaaaaaaaaaaae8fdd9e78f0f3cf3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1ef555555555555555555555555555555555555555555555555555555555555555555557d1feede7bde3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf7f767bc7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bd555555555555555555555555555555555555555555555555579bfbbbf555555555747eec79e3c3c7eaaaaac1e1e7bcf79e01ef1e3cf7aaaaae47f7607bc78f7aaaaab61fdd8783de3c7aaaaaab781ef59edeaaaaaaaaaaaaaaaaacc079ef3c3cf7aab71fdd8f1e3deaaad47f76007bc1ef7aaaaae07f760f783def5555561e0f7aaab787aaaaaaaaaaaaaab303de79e0f7bd55590feecf0078f78f5555678f555555555599f5555555).1
private def s178 : State := .scan 9752194179 19273267200 137 2
private def z178 : Certificate := (decode 4096 0x1e0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab55fddbc1ef79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783def5555555555555555555555555555555555555555bcfeede7bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c3d55555555555555555555555555555555555555773fbb0f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab19fdd878f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaea7f76781ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555563de079ef03c0f3de78f783cf55555555555555558f781e079ef3c7bc1e7aaaaaaaaaaaaaaab3c0781e7bcf1ef079eaaaaaaaaaaaaab000f3de78f7bd55555556078f3deab7bd55555555555555555555555).1
private def s179 : State := .scan 9752194179 19273267200 101 2
private def z179 : Certificate := (decode 4096 0x79e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555571dfeede7bde1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3cf55555555555555555555555555555555555555555555555555555555555555555555555555555555699feecf078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3d555555555555555555555555555555555555555555555555555555555555555555555555827fbb01e1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae77f767bc7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bd555555555555555555555555555555555555555555555555579bfbb1f555555555).1
private def s180 : State := .scan 8587753083 17005824000 157 2
private def z180 : Certificate := (decode 4096 0xf3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad43fdd878f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef555555555555555555555555555555555555555555555555555555555681feecf1e3de0f3c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1ef5555555555555555555555555555555555555555555558afeecf03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac97f76001e7bcf1ef078f1e3de3cf783c079ef3c078f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf1e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaacf1e078f1e3de3cf783c07bd555555555555555560f1e3c7879ef7aaab07bdeab3de55555555555555555555555555555555).1
private def s181 : State := .scan 6841091439 13604659200 373 2
private def z181 : Certificate := (decode 4096 0x1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de3d55555555555555555555555555555555555555555555555555555555555559e3c0f0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf007bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f0f5555555555555555555555555555555555555555555583c0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc1e3c3cf79e07879e1e78f03de00f1ef555555555555555555555555555678f03de781e1e7879e3c0f7803d55555555555555555555678f03c3cf0f3c781ef03d555555555555555556781e07879e3cf555555678f5555555555555555555555555555555).1
private def s182 : State := .scan 6841091439 13604659200 277 2
private def z182 : Certificate := (decode 4096 0xf3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafdbfdd9e3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1ef55555555555555555555555555555555555555555555555555555555555555555555555557cdfeec1e03cf3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555f17fbb3c00f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f07878f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555ae7fbb1e0f79e3c078f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1f555555555555555555555555).1
private def s183 : State := .scan 145555137 283430400 47 3
private def z183 : Certificate := (decode 4096 0xf7bcf79eaab79fdd9ef07bcf781e079e3cf0f3c0783c0f783de7bd5555555555555555558f3feecf1e1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf09ff760f1e3c78f1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab9eff760feaaaaaaaaaaaaaaaaaaaaaaaabe9fdd8f1e7bcf01e78f783de3c79ef5555555555555555e5fbb7bcf79e03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555fb7fbb3c7bc1ef0f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef5555555555555555555555555555555555555555555555555555555555555555555751feecbf55555555555555c5fbb78f1e1e3f5555c9fbb0f1e1e7bcf79e03cf1ef03e53fbb1ef27f760f3deabf1fdd83deacf3d5555555555555555555555f1fbb37d555555).1
private def s184 : State := .scan 6258870891 12470937600 443 2
private def z184 : Certificate := (decode 4096 0x1edc9ff763c1ef3c78f7bd55555fe3feecf3c1ef3c78f7bd55555556b8ffbb3c01e3cf781e0f79e3deaaaaaaaaaaaab347fdd81e3de3c79ef03c1ef3c7bd5555555555555556c8ffbb0f1e3de3c79ef03c1ef3deaaaaaaaaaaaaaaabc47fdd80f078f1ef1e3cf781e0f79ef5555555555555555555dc3feecf078f78f078f1ef1e3cf781e0f7bd555555555555555555557d0ffbb03c783c78f78f078f1ef1e3cf781ef5555555555555555555555f83feec003c1e3c7bc783c78f78f1e7bc0f5555555555555555555555601e3c7bc783c78f78f1e7bc0f55555555555555555555583c0f78f078f1ef1e3cf78f55555555555555561e3c1e3c7bc78f3deaaaaaaaaaaaade01e3c7bc78f3deaaaaaaaaaac1e3c3c78f5556f3d5555555555555555555555555555555555555555).1
private def s185 : State := .scan 4512209247 8795199600 73 3
private def z185 : Certificate := (decode 4096 0xf1e1e7bcf79e007bc1ef555565bfbb3c7bc1e783de7bc0f03cf79e3deaaaaaaaaaaaaaab99fdd878f783de7bc0f03cf79ef555555555555555753fbb0f1e3de0f79ef03c0f3deaaaaaaaaaaaaaaad27f7678f1ef078f781ef555559e03deaaac0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab13f760f1e1e7bcf1e7abddfdd9e00f79ef03c0f3de78f787aaaaaaaaaaaaaaaee7f7678f783c3c79e3c7bc1ef3de0781e7bd55555555555555555558f078f1ef07bcf781e07aaaaaaaaaaaaaaacf1e3de0f1ef03d55559e03d5567aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e1e7bcf1e00f1ef07bc78f3c78f783de7bd55555555555555555678f783c3c79ef5555607bd56f55555555555567803c7bc3d55556f55555555555555).1
private def s186 : State := .scan 136164483 265716000 79 3
private def z186 : Certificate := (decode 4096 0x1ef1e1e7bcf7bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaed3fdd9e03de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3d5555555555555555555555555555555555555555555555555f6feecf1ef0783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1ef555555555555555555555555555555555555557b3fbb1e0f1ef07bcf781e079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaca7f7678f1ef078f781e079ef3c7bc1e7aaaaaaaaaaaaaaab3c0781e7bcf1ef07bd555555555555580079ef3c7bdeaaaaaaab03cf7bd555555555555555555555555555555555555627eec1e1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaaaaacc079ef3de780f3c7bc1ef7aaaaaaaaaaaaaaaacc3c79ef3c03d9e3d5555555566f3de780f78f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555580feecf1ef07878f3c78f783def5555555555581e78f1ef7aaaaaab079eab7aaaaaaaaaaaaaacf01e78f783c3c7bd55581eadeaaaaaaab3c7bcf5555555555555555).1
private def s187 : State := .scan 9940007259 19662984000 127 2
private def z187 : Certificate := (decode 4096 0x780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3def55555555555555555555555555555555555555555555555555555555555555555555555bc7fbb3c7bc1ef79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae37f7603cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879ef55555555555555555555555555555555555555555555557abfbb03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad97f7678f1ef078f781e079ef3c7bc1e3c78f78f3de0f01ef555555555555555555555555555559e03c0f3de78f783c78f1ef1e7bc1e0f5555555555555555555555555580079ef3c7bc1e3c78f78f3def5555555555555555556079e3c7bc1e3c7bd55555555678f03cf5556f55555555555555555555555555555).1
private def s188 : State := .scan 9123020361 18068688000 157 2
private def z188 : Certificate := (decode 4096 0x1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab88ff760f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f3d55555555555555555555555555555555555555555555555555555555555887fbb3c78f783c1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd5fdd9e781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab15fdd80079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7bd555555555555555555555555555555555555581e78f1ef078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e3c78f78f3de0f01e7bcf3d555555555555555555560f1e3c7879ef1eaaaac1ef1eaab3cf6f55555555555555555555555555555555).1
private def s189 : State := .scan 136164483 265716000 43 3
private def z189 : Certificate := (decode 4096 0x3cf1e3c7bc1ef1e3cf1eaaaaaaaaab81fdd9bc7bcf79e03def0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555e03feecf1ef07bde03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf55555555555555555555555555555555555555555555555555555555555555555555771feecbf5555555555555697eec79ef3de780f3c7bc1ef1e3d5555555555555555f9fbb37879ef3de3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f0787bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556e0ffbb3c03f55555555599fbb1f555555555).1
private def s190 : State := .scan 107992521 212572800 163 3
private def z190 : Certificate := (decode 4096 0x1e3c7bc1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f3d55555555555555555555555555555555555555555555aafeecf1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1ef5555555555555555555555555555555555555555555f2feec003cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f3de78f03c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaac1e3c78f0f3de3d555583def559e7b7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c78f783c780f03cf79e3de0f1e3c7bc79ef0780f3de7bd555555555555555555555555555556001e7bcf1ef078f1e3de3cf78f55555555555555555556079ef3c781e3c7bd5555560f3d5555555555555559e000f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaab03cf79e3c0f3d555bd55555555556001e7bcf1e07bd556f55555555bd555555555555).1
private def s191 : State := .scan 16306870671 32311065600 157 2
private def z191 : Certificate := (decode 4096 0x3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de07bd55555555555555555555555555555555555555555555555555555555555555555555555557c9feec3cf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1ef555555555555555555555555555555555555555555555555555555555555555555555ec7fbb3c78f783cf078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafb7f7679e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabcdfdd803cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879ef55555555555555555555555555555555555555555555559afeec0f3de78f03c78f1ef1e7bc1e03cf79e03c783de7bd555555555555555555555555555583c78f1e1e7bc1e03cf79e7aaaaaaaaaaaab07bc1e03cf79ef55555555556781e03deaaaaaac3d555555555555555555555555555555555).1
private def s192 : State := .scan 13715050167 27209318400 199 2
private def z192 : Certificate := (decode 4096 0x1e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab44ff76003cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaca3fdd81e7bcf1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab7dfdd83c78f1e1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef0780f3de780f1e0f79e3c3c78f3c7879e1e3d55555555555555555555555555555555559e0780f3de780f1e0f79e3c3c78f3c7879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3c3c7aaaaaaaaaaaaaaacf003c1ef3c7bd5555555bd555555555555555555555555555555555).1
private def s193 : State := .scan 107992521 212572800 127 3
private def z193 : Certificate := (decode 4096 0x3cf1ef078f1e1e0f0f07878f1e7bd55555555555555555853feec3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1ef55555555555555555555555555555555555555555fc3feec3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1ef5555555555555555555555555555555555555555555555555555555df7fbb3c78f783c3de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab54ff767dfaaaaaaaaaaaaaaaaaacf1ef0783f5600f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf0ff7678f1ef079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef55555555555555555555555555555555555555555555555561bfbb3c3cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab35fdd80079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f55555555555555555555555555555555555555556079ef3c781e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaac1e3c78f0f3de0f07aaaaaaaac1ef0783d5555559e1eadeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1f555555555).1
private def s194 : State := .scan 11771184789 23383008000 277 2
private def z194 : Certificate := (decode 4096 0x1e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf5555555555555555555555555555555555555555555555555555555555555555555559c7fbb3cf3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1ef555555555555555555555555555555555555555555555555555555555555555555558c7fbb0780f3c780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c783d5555555555555555555555555555555555555555555555555559e00783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac783de78f0f03cf1e1e78783de0f78f3c7bd555555555555555555583c7879e1e0f783de3d55555555555555678f03c3c1ef07bdeaaaaaaaaacf007bc3d555560f7bd555555555555555555555555555555555555).1
private def s195 : State := .scan 107992521 212572800 79 3
private def z195 : Certificate := (decode 4096 0x783cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01ef5555555555555555555555555555555555555555555555555555555555555947fbb3c7879ef3de7bc78f3c78f783cf781e0f79e3c7bc0f3c78783c3c1e1ef5555555555555555555555555555e63feecf3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e3d5555555555555555555555555555555555555630ffbb00f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae3bfdd81e7bcf1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf73fdd83c78f1e078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3d555555555555555555555555555555555555555555555555555555555555555555555555827fbb0fd5555555555555555555555555555555588feecf01f555555555555).1
private def s196 : State := .scan 89211213 177144000 257 3
private def z196 : Certificate := (decode 4096 0x1e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef555555555555555555555555555556d1feec00f3de780f1e0f79e3c3c78f3c7879e1e3d55555555555555555555555555555691feec781e03cf79e03c783de78f0f1e3cf1e1e7879eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb0ff760f783c079ef3c078f07bcf1e1e3c79e3c3cf0f3d55555555555555555555555555555555563c1e03cf79e03c783de78f0f1e3cf1e1e7879eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03c079ef3c078f07bcf1e1e3c79e3c3cf0f3d5555555555555555555555555555555583c079e3c078f07bcf1e1e3c79e3c7aaaaaaaaaaaaaaaaaaaab0078f07bcf1e1e3c79e3c7aaaaaaaaaaaaaaaaaaab003c1ef3c7878f1e78f7aaaaaaaaaaaaaaac781e78f0f1e3cf555555555bc1e1e3c79eaaaaaaac780f1e7aaaac3dbd55555555555555555555555555555).1
private def s197 : State := .scan 4695327 8857200 19 4
private def z197 : Certificate := (decode 4096 0x3de0f78f1e78f1ef07bcf780783de0f78f55555555a97fbb03cf3c7878f1e78f0f3c3c1ef07bd55555555555555555557e9feecf03c1ef3c7878f1e78f0f3c3c1ef07bd555555555555555555555555749feec78f07bcf1e1e3c79e3c3cf0f07bc1eaaaaaaaaaaaaaaaaaaaaaaaaaf13fdd83cdfd5555555555555555555555555555590feecf7bdeb43f7663cf7bde3cf1e1e7bcf03c3cf0f3c781ef0078f07bd55555555555555555555555555555556d5feec5fd5556efbb1ef3c78f7aaaab27dd9be7f78fbb79ef3c78f78f1e7bcf79e03cf1ef079e3de1eaaabcdfdd81e7bcf1ef7aaaaaacd7f760f03cf79e3deaaaaaaabe5fdd9e3c7bc1e3de0781eaaaaaaacf01e07aaaaaac07b7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaecfdd9e3faaaaaaaab47ddbcf79ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f5faaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac83fdd8fd55c3eec7d5555).1
private def s198 : State := .scan 793510263 1497544400 59 4
private def z198 : Certificate := (decode 4096 0xf79ef3c079e3deaaaaaaaaab0bf7679e1e7bcf79e03cf3d55555555555e9fbb078f0f3de7bcf01ef555555555555678f0f3d55555555560f3cf1e1e7bcf79e0f55555555555b1fbb078f0f3de7bdeaaaaaaab3cf555559e078f0f7aaaaacf5563d5555601e78f0f3de7bcf07aaaaaaaaaaaba3f761e78f0f3de7bcf0f55555555555583c7879ef3deaaaaaaacf3d55556079e3c3cf79ef55555555583c787bd55556f55607bd59eaac1eb7aaaaac01e7bd5560f7ab7aab07b7aacf55603dbd56f5bd555).1
private def s199 : State := .scan 34120941309 65891953600 61 3
private def z199 : Certificate := (decode 4096 0x3cf78f3c3c7bd5603fbb0f1e03cf3d55555f5fbb79e3c07bd5555600f7aaaac0f555555555555555583cfa8feec3c7bd5603fbb3c1e03cf3d555556d7eec3c79ef3c07bd5555556f3c783d55580f5560f5555555555555583de3d55a0feec03cf1ef55555adfbb3c7879ef3c783d5559eaaaaaaaaaac1e03cf1ef5555557d7eecf0f3de7bcf01ef55555555f9fbb0f1e7bcf07aaaaab79e3c3d55607aadeaaaaaaaaaac1e03cf79ef3c1eaaaaaaaac3c79ef3c3d55556f3c787aaacf555555556780f3def5555bd5555555).1
private def s200 : State := .scan 793510263 1497544400 43 4
private def z200 : Certificate := (decode 4096 0xf3def1e78f0f3de7bcf01e7aaaaaaaaaaaaaaad0fdd8f0f1e7bc79e3c3c079e7aaaad6fddbcf1e03cf3d555555803deaaab03d55555555555555559faaaab07878f3cf607bc7aaae07f7678f0f3de78f07aaab3c1eaaaaaaaaaaaaaaab0f3c0f7aaba1fdd81e78f78f55555677eecf1e1e3cf79e03deaaaaaab79e3c1eaaac07aab07aaaaaaaaaaaaaaab0780f3c7bd55555cdfbb07bcf01e78f7aaaaaaaabcbf7678f0f1e7bcf07aaaaab79e3c3d55607aadeaaaaaaaaaaab3c079ef3de780f3cf5555555555767eecf1e1e3cf7bd55bcf7bd55555555583c7878f6f555555bd555555558f1f5555).1
private def s201 : State := .scan 793510263 1497544400 31 4
private def z201 : Certificate := (decode 4096 0x1e7bcf1e1ef3c0f5555657eede0f0f3de7bcf07aaaaaaaaad4fdd878f0f3de7bcf0f5555555555f1fbb3cf1e1e7bcf79e0f55555555555b1fbb078f0f3de7bdeaaaaaaab3c079ef3de7bd555555878f3de7aaade79ecf55555555555555555568fbb1e7bc1e7aaad6fdd9ef3de7bcf01e7aaaaaaaabf3f763c1ef1e78f0f3de7bcf01e7aaaaaaaaaaaaaaab83f7679ef1e78f0f3de7bcf01e7aaaaaaaaaaaaaaaac0fdd83de3cf1e1e7bcf3e83fbb1ffbf7607aaaaaaaaaaaaaab1e3cf1e1e7bcf07bd57b7eecf03d5555555555555bc1e1e7ac07f761e3c07bd5557d7eede78f07aaab01eaadeaaaaaaaab3c079ef3c787aaadeaaaaac3c79e7b7aab79e7b2aaaaaaaaaaaaaaaaab3df555).1
private def s202 : State := .scan 27783 48400 13 5
private def z202 : Certificate := (decode 4096 0x1ef79e79ef1e78f0f3de7bdeaaaaaaaaaaafdf763def3c78f3d87bcf03d555595fbb3c79ef3de783d5555556e7eec1e1e7bcf7bd555556a7eecf1e1e3cf7aade79edeaaaaaaaaaaaaaaaaaf1f77dfeaaaf7766f6ff7bbb33ebfd997fb3cff3c7bc79e78f3de3d5555dbeecf1e3c3cf78f7aaaaac1ef0f6f5556783dbd56f5555555555555989feac8ff5560ff37f5fd564fe3f83de7aab3335faab079edeab33de78f0f1e7bd5559bc79eaadeaaaab3cf555663f5555567d55).1
private def s203 : State := .scan 5639949 10167630 31 4
private def z203 : Certificate := (decode 4096 0x3c79e7b7aaab1e1e3de3deaaaac5f766f78f1ef7aaaad9f767aab078f7aaadeb379eb7aaab079e3deab67dd87adeaab33c78f7bd555f3eecdef1e7aab67dd9e3cf55561eb31eadeaab3c79eab3c7aab3deab33d9eb3deadeaaac79ef66f56f55).1
private def s204 : State := .scan 194481 338921 29 5
private def z204 : Certificate := (decode 4096 0x3de3cf3c78f7aaab67dd83deab7aaacf3dbd5558f55bc79e1e3de3deaaaabe7dd83deab7aaacf1eb7aaab1e1e3de3cf7aaaaab17dd9878f7aaaf9f76f1e3def5555b3eecf1e7aab7aaac1e3deaab3d598f59ef56f55563cf37ab7aab7dbc7bdbd563cf59565).1
private def s205 : State := .scan 138664953 260291328 37 3
private def z205 : Certificate := (decode 4096 0xf1e78f0f3de7bdeaaaaaaaae8fdd8f3de3cf1e1e7bd55555555607eec7878f3deaaadef555555667bc7879ef3de780f3cf555555555555589fbb379e78f0f3de7bcf0f55555555555d1fbb78f3c7879ef3de7aaaaaaaaaaf0fdd8f3de3cf7aaaab03f76679ef1e79eaaaaafdf763c3dbc79ef5556f1e7aaade3deab37aaaaaab3cf3de3cf1e1ef5555555581fbb3cf78f3deaaaabf7dd8f78f3de3deaaaaacdf767bc79ef1ef555555ebeec787b7b7aaaaacc3c7bc79ef7aaaaab97dd8f3d55583de3cf78f555555abeecc78f55558f1ef1e7bdeaaaaae5f76f1ef1e7bdeaaaaae5f76f1ef1e7bdeaaaaae5f763c7bd55559e3deab3d6f555).1
private def s206 : State := .scan 4473063 8134104 31 4
private def z206 : Certificate := (decode 4096 0x78f3c0f78f3de3d555556afbb1e7aaab3deaaaac781e7bcf79e0f5555555599fbb37bcf1e1e7bcf79e0f55555555555b1fbb3c7878f3def55559bcf555555583de3cf1e1e7bd55555555c1fbb3c79eaaab3787bc79ef1ef555555ebeecc78f55559e6f555563eac1e0f5bd5bd5667878f78f7aaaaaf9f763c7bdeaaaf9f7678f3d55bd566f3d61eb31eadeadeab3de7bd5bd66f555).1
private def s207 : State := .scan 129718827 244023120 37 3
private def z207 : Certificate := (decode 4096 0x79e1e7bcf79e1eaaaaaabb3f7678f1e1e7bc7bd555560f7bd56f5555555599ef79ef3c079e3de0f78f1e7bd5555555555555555717eecde7879ef3de780f3c7bdeaaaaaaaaaaaaad4fdd9e3c7bc79ef1ef5555566f31e7bc7bd555563cf5bd555555567bc79e3c3cf79ef7aaaaaaaaac8fdd8f3de3cf7aaaab03f7663c3c79ef55566f7b7aaaaab31e3c7bdeaaaab33de3cf78f3deaaaaabb7dd98f1ef66f5555678f1eaab33d555).1
private def s208 : State := .power 129718827 244023120 31 1 2
private def z208 : Certificate := (decode 4096 0xf3cf79e3c7bc3c79e3c3cf79ef7aaaaaaaaabc3f767879e3c3cf7aaaaaaab07bd5bd5555555555583eeccf78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafd3fdd9e3c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad97f766f1e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaf47f7679e78f783de3c79e3c7bc1ef3de07bd555555555555555555555777eecc78f3c7879ef3de780f7aaaaaaaaaaaaf8fdd9bc79ef1e78f0f3def55555555567bc79e3c3deaaaaaab378f3cf55563cf59ef55555555555560fbb).1
private def s209 : State := .scan 3761845983 7084804584 37 3
private def z209 : Certificate := (decode 4096 0x3cf01ef555637eeccf79ef3c1eaaaaae2fddbcf79ef3c079e3de0f7bd55555555555557e7eecf3c7879ef3de780f7aaaaaaaaaaaaf8fdd8f0f1e7bc79ef5555556f1e7bc79ef55555561e7bc7bd555563cf78f7aaaaac78f66f37aaaaaaaaab078f0f3de7bcf0f5555555555f1fbb1ef1e78f0f3de7bd555555555a1fbb1e1e3cf7bd55561e7bd556f55555663c78f7bd555561e7bc79ef55555fbeec79ef1e7bd55555bbeec7878f7aab78f3d556f7b7aaaaac1e7aab1e3d556f555).1
private def s210 : State := .power 4473063 8134104 29 2 3
private def z210 : Certificate := (decode 4096 0x1ef3cf79e3c7bc0f3c7879ef3def55555555591fbb3c3cf1e1e7bd555555583deadeaaaaaaaaaaac1f763cf7bcf79ef3c079e3de3d555555555557e7eecf1e3c3cf78f7aaaaac1ef1eaab7aaaaaaaacf1e3c7bdeaaaab7aaaadef3de78f1ef1e7879e3c3cf79ef7aaaaaaaaab078f0f3deaaaaab3d55555555555c3eecf3de3de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1ef555555555555555555555555555555555555559cfeecf7bc1ef1e3cf1e3de0f79ef03c0f3de78f7bd55555555555555555555555555e0feec787879ef5557a7eecf0f3de7bcf01e78f7aaaaaaaaaaaaad4fdd8787bd555c9fbb31e3c7bd55987bd563cf1e1e7bd55555558f3deadeaaaaaaaaaaac1f763eab).1
private def s211 : State := .scan 102880449 187423313 29 4
private def z211 : Certificate := (decode 4096 0xf79ef3c78f78f3c79e3c3cf79ef3c1eaaaaaaaaaaae8fdd8f3d555555555568fbb1e7bc0f3c7bc1ef1e3d55555555555cdfbb3c78f1e7bc79e3c3deaaaaaaaafdf76f555555678f1e3c3cf7bd555bd55556f55559bc79e7bcf79e03cf1ef555555555585fbb378f0f3de7bcf01e79eaaaaaaaaaaaae4fdd9e3c3c79ef1ef5555566f1e7adeaaaaaaab0f1e78f0f3de7bdeaaaaaaaaaf0fdd9e3cf55559bc7bc79ef1ef5555566fbb31e1ecdeaaaacf37aaaab1e1e3de3cf7bd55555cbeecf566f3d6f55bd55).1
private def s212 : State := .scan 2366250327 4311075120 29 4
private def z212 : Certificate := (decode 4096 0xf6f79ef3c78f7879e3c3cf79ef3c1eaaaaaaaaaab63f767879e3c3cf79ef55555555583c787bd555567aaaaaaaaaaab87dd8f3def3de780f3c7bc1ef1e3cf3d5555555555555555697eecf1e3c3cf78f3deaaaaab07bc7bd5559eaaaaaaaacf1e3c787bd56f55555bd5556f1e7bc7879ef3de780f3cf555555555555727eec78f3c7879ef3def555555555787eec7878f3de3deaaaaade1edeaaaaaaab3c1ef1e7bc7bd555557afbb1e7aaab3deaaaac79e07bd56f56f55bd55).1
private def s213 : State := .scan 3695139 6778420 41 4
private def z213 : Certificate := (decode 4096 0x3c3de3cf78f7aaaaab37dd8f0f6f555563de3cf78f7aaaaab37dd9ef1e7bc7bd555557afbb03de3deaaab31eaaab07ab1ef559eaacc7bd583d58f7aadeacf0f66f558f7b37aacf559e55).1
private def s214 : State := .scan 114549309 216909440 47 3
private def z214 : Certificate := (decode 4096 0x7878f3de3deaaaaade0f7bd567bdeaaaaaab0f78f7aab43f766079ef556efbb78f3de3cf7aaaaaab78f3de3d5567bdbdeaaaaaab1e1ede3cf78f3deaaaaaade3cf78f3d555556f1e7bc7bd5555663cf79eaacf7b37aaaaaab1e1ecdef55663de6f5bd555).1
private def s215 : State := .power 114549309 216909440 43 1 2
private def z215 : Certificate := (decode 4096 0xf85fbb1e1ef1e7bd555a1fbb783de3deaaac78f7aab0f7aac7bd5555555559e7bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaaac2fdd8f0f78f55a1fbb7bc79e3c3cf79ef555555555687eec7bdeae0fdd98f3de3cf7aaaab3de3deab1ef555555555679ef3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaaac2fdd9e7bcf79e03cf1ef07bcf555555555555555b9fbb1ef3c7879ef3de783d55555555556c7eecc79ef1e78f0f3deaaaaaaaae0fddbcf78f3c7879ef7aaaaaaaaab03f76f79ef1e78f0f7aaaaaaaac0fdd98f3de3cf55559ef1ef556f1e7aaac3deab1e7aab1eaaaaaaaab).1
private def s216 : State := .scan 3551028579 6730971060 43 3
private def z216 : Certificate := (decode 4096 0x1e3c7bc1ef1e78f0f7aaaaaaaacf0f3deaab0f6f55555555563f57eecf79e03cf1ef07bc78f3cf5555555555555555797eec781e7bd5591fbb78f3c7879ef3def555555555787eecf78f7aab43f7663cf78f3deaaaac78f5599ec7bd563dedeaaaaaaaaac1e0f3de3cf7aaaaafdf76f07bc7bd5559e1eadeaaaaaab1e0f3de3deaaabf7dd9bc79ef1ef55563deb37bdbd55555563c7bd5555).1
private def s217 : State := .power 3695139 6778420 31 1 3
private def z217 : Certificate := (decode 4096 0xf1e783de780f7aaaaaaf2fdd8f0f1e78f0f3de7bdeaaaaaaaaaf0fddbc1ef1e7bd55558f1e7bd55587bd561edeaaaaaaaaac1e079ef1e7bd55555bbeede0f78f7aaab3cf6f55555558f1eaaaaaab1e3cf1e1e3c3cf79ef555555627eede1ef1e78f0f3deaaaaaaab43f767879e3c3deaaaaaac1ef56f55555555559dfaaac79ef0f78f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555556c3fbb3de03cf1ef07bc78f3c78f7bd55555555555555555f5fbb1e0f7ae8fdd9e78f0f3de7bcf0f55555555555d1fbb0f7ab23f7663cf78f3c787bd555555567bc79ef5556f1e7bd5563dedeaaaaaaaaab33f3eaaab).1
private def s218 : State := .scan 107159031 203352600 47 3
private def z218 : Certificate := (decode 4096 0xf1e3de3deaab83f760f78f5559e7b7aaaaaaac787bde1fbb7bc79e3c3cf79ef555555555687eede3cf78f3deaaaacf78f7aac7bd555555558f1ef78f3c7879ef3deaaaaaaaaad0fdd9bde7bc79e3c3cf55555555607eec79ef1e79eaaaab3de3deaacde3cf5563d555555563c7bc79ef555bd6f1e7bdeaaacf56f7b3d6f5555).1
private def s219 : State := .power 107159031 203352600 43 1 2
private def z219 : Certificate := (decode 4096 0x3c787bd89fbb3cf7ab63f761ef1ef55687eecf0f7aac3dbd5555555559e3c79bde78f0f3de7bcf07aaaaaaaaaaad8fdd8f7bc79e3c3cf79ef555555555687eecf78f3c787bd5555558f3deadeaaaaaaaaacf3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaaaeefdd83cf1ef07bc78f3c78f783de7bc3d5555555555555555555556b7eec78f3c7879ef3de780f7aaaaaaaaaaaaf8fddbcf1e1e7bcf79e07aaaaaaaaaaab63f76f3cf1e1e7bcf79e0f55555555555747eec79e3c3cf79ef3c1eaaaaaaaaaaab23f763cf78f3c7879ef7aaaaaaaaab3de3cf1e1ef55555559bc79ef5558f3cf55563cf59eaaaaaaaaab).1
private def s220 : State := .scan 3321929961 6507283200 71 2
private def z220 : Certificate := (decode 4096 0xf1e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaf47f766f0f78f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555556c3fbb07bc78f3c78f783de7bc0f03cf79e3de1eaaaaaaaaaaaaaaaaaaaaaaaaaaba1fdd8f1e78f783de3c79e3c7bc1ef3de07bd55555555555555555555559dfbb3c3de780f3c7bc1ef1e3cf3d555555555555555657eecc0f79ef3c079e3de0f78f1eaaaaaaaaaaaaaaaacc79ef3c079e3de0f7aaaaaaaaaaaab79ef3c079e3de0f7bd55555555555563de780f3c7bc1ef5555555555559ef3c079e3de0f7bd5555555555559ef3c079e3def55555555803cf3d55555980f55555555555555).1
private def s221 : State := .power 107159031 203352600 31 1 2
private def z221 : Certificate := (decode 4096 0x1e78f78f3de3cf1e1e3cf7bd558f7ab3def5555555555555558beecf1ef1e0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac97f767bde78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555584feec7bc1ef1e3cf1e3de0f79ef03c0f3de78f7bd5555555555555555555555555643fbb3c7879e3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaab3c780f3c7bc1ef7aaaaaaaaaaacf0079eab7aaaaaaaaaaaaaaaaaaab17dd8f1e3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe0ff763c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbdfddbcf783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e7bd55555555555555555555555555555555555555555d6feecc78f1ef07bcf781e079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc9fdd9f555557cfbb).1
private def s222 : State := .scan 3107611899 5904003820 47 3
private def z222 : Certificate := (decode 4096 0x3c1e78f0f3deaaaaaae8fddbc78f1e7bd555879ef55587b7aaaaaaaab1e0f3deaba3f763cf1e1e7bcf7bd55555555647eecf1e7bd55787eedef1e78f0f3de7bd555555555a1fbb1e3c7aacc3d58f3deaab1ef6f55555555607879ef1e7bd5555563cf3dbd55555980f3de3deaaaab1e7aaac3cf78f7aaaaac79ef1eaaaacf567b3d6f5555).1
private def s223 : State := .scan 3107611899 5904003820 41 3
private def z223 : Certificate := (decode 4096 0x3cf1e1ef3def55717eecf3de7bdeaaafcfdd8f1e78f0f3de7bd5555555b1fbb1e78f0f3deaaaaaae8fdd83c787bd5555679eaaaaaaaaaaacc78f01e7bcf7aaaab33f763c3cf79ef555556a7eec79e1e78f0f7aaaaaab078f0f7aaaaacf55555555559ef783de3c79e3c7bc1ef3de0781e7bcf1ef55555555555555555555555555e0feec3decafdd98f3c3cf79ef3c079e3deaaaaaaaaaaaab53f767e4fddbc7879ef3de780f3cf555555555555589fbb1e3c7bd55bc79e3c3cf79ef55555555561ef558f3c7879ef555555563cf7ab3d55555555567d5).1
private def s224 : State := .power 3107611899 5904003820 31 1 2
private def z224 : Certificate := (decode 4096 0x3c7bc79ef1e78f0f3cf67bdeaaaaaaaaaaaaab57dd9e3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac33fddbc79e7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3cf555555555555555555555555555555555555f4feedef1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab49fdd8f0f78f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555556c3fbb3c783cf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaaaab5bf761e3cf79e03cf1ef07bc78f3cf5555555555555555563de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaab3c780f3c7bc1ef7aaaaaaaaaaacf0078f7aaac3d6f5555555555555555555562fbb).1
private def s225 : State := .power 3695139 6778420 29 1 3
private def z225 : Certificate := (decode 4096 0x7bcf1ef1e7bc79e3c3c79ef3c3d555563de787aaaab3cf6f5555555555555558beec79e1ef783fbb1e0f0f3de7bcf01ef55555555556a7eecf1e1e7bcf79e03deaaaaaaaaaaac4fdd81e78f0f3de7bdeaaaaaaaab23f767879e3c3cf7aaaaaaab07bd5bd55555555583c79ef1e78f0f3de7bd555555555a1fbb07bc79e3c3deaaaaaaab3c3cf7aaac3dbd555555558f01e7bc7aaaab0f6f5560f6f55bd55555555cfe3c3faaaefc79ef1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f555555555555555555555555555555555555555556cbfbb3cf78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaac47f763c7879ef3de780f3c7bc1ef55555555555555599fbb79e1e7bcf79e03cf1ef5555555555555a9fbb1e79e3c3cf79ef3c1eaaaaaaaaaaae8fdd8f66f1e78f0f3de7bd5555555563cf1e1ef555559eaaaaaaaaaaccfcfaaaab).1
private def s226 : State := .scan 84988197 162682080 61 3
private def z226 : Certificate := (decode 4096 0x3c79e3c3cf79ef3c07bd555555555557c7eecf78f3c7879ef3def55555555560f1e1e7bd5555567aaaaab1ef3c7879ef3de781eaaaaaaaaaaad8fdd9e3cf1e1e7bcf7bd55555555647eecc3cf1e1e7bcf7bd5555555558f3c7879ef3def55555555563cf1e1e7aaaaab3c7aaaaaaac79ef1e78f0f3deaaaaaaab30f3c787bd5555558f3c7879eaaaaaab1e79eab3deaaaac0f3deaab0f6f55660f6f558f3d6f55bd555).1
private def s227 : State := .power 84988197 162682080 47 1 2
private def z227 : Certificate := (decode 4096 0x78f78f7aaaaab1e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab99fddbc78f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555703fbb3de03cf1ef07bc78f3c78f783de7bd55555555555555555555637eec7bcf79e03cf1ef07bc78f3cf55555555555555555a5fbb3c7878f3de780f7aaaaaaac7bcf07aaaaacf1e1eaab7aaaaaaaaaaaaaaaac78f1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaada7f766f1e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaf47f763cf3c7bc1ef1e3cf1e3de0f79ef03cf5555555555555555555555777eecf03cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaab9bf766f79e03cf1ef07bc78f3c78f79eaaaaaaaaaaaaaaaaaababf763cf79ef3c079e3de0f78f1e7aaaaaaaaaaaaaaaaac2fdd9e03cf79ef3c079e3deaaaaaaaaaaaacc3c79ef3c1eaaaaacde7bcf07aaaaacf79eb3deaaaaaaaaaaaaaaaab).1
private def s228 : State := .scan 3654492471 7158011520 71 2
private def z228 : Certificate := (decode 4096 0x3def1e3cf1e3de0f79ef03c0f3de78f783cf55555555555555555555555555723fbb3783de3c79e3c7bc1ef3de0781e7bcf1ef07bd555555555555555555555555555743fbb783de3c79e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaaaaaaaac87f763c3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaaaaf6fdd9e0f79e03cf1ef07bc78f3cf5555555555555555797eecc0f79ef3c079e3de0f7bd5555555555555663cf79e03cf1ef07bd555555555555bcf79e03cf1ef07bdeaaaaaaaaaaaab1ef3c079e3de0f7aaaaaaaaaaaacf79e03cf1ef0f555555555559ef3c079e3def55555555803cf3d55555980f55555555555555).1
private def s229 : State := .power 84988197 162682080 43 1 2
private def z229 : Certificate := (decode 4096 0x3c7bc79ef1e7aaaaaaaabe7dd8f1ef0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783def5555555555555555555555555555555555555555555555573bfbb1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f555555555555555555555555555555555555ccfeecf7bde3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaae47f763cf1ef07bc78f3c78f783de7bc0f03d55555555555555555555555fdfbb3c7879e3de780f3c7bc1ef7aaaaaaaaaaaab3c780f3c7bc7aaaaaaaaacf00f6f55555555555555555555f3eec78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf03fdd8f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1ef55555555555555555555555555555555555555555555555555555aefeede78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad37f761e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd5fdd8f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab89fdd9f555557cfbb).1
private def s230 : State := .scan 84988197 162682080 41 3
private def z230 : Certificate := (decode 4096 0x1ef1ef07bc79e3c3deaaaaaaaaae2bfddbc7bcf1e1e3c79e3c3cf0f07bc1ef1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaad53fdd8f79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae37f767bdef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f555555555555555555555555555555555555633fbb1ef1e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaab51fdd9e3c3c7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaacafdd8f79e03cf1ef07bc78f3cf555555555555555559e3c079e3de0f78f1e7bd5555555555555567803c7bc7aaaab07bd56f55555555555555555555cbeecefc7e3c7bcf3de7bcf01e78f783def555555555555556e7eec78f0f3de7bcf01e79eaaaaaaaaaaaae4fdd9ef3cf1e1e7bcf79e1eaaaaaaaaaaba3f760f1e1e7bcf7aaaaaaab3d555556f1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaabb3f763de3c3cf79ef3c079eaaaaaaaaaaab13f767bcf1e1e7bcf79e0f55555555555b1fbb378f3c7879ef3de7aaaaaaaaaac79e3c3cf79ef7aaaaaaaacf1eaaaaaaadf55555).1
private def s231 : State := .scan 2634634107 5205826560 139 2
private def z231 : Certificate := (decode 4096 0x1e079ef3deaaaaaaae97f7660f0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03d555555555555555555555555555555555555ecfeede07bc1ef3de07bd555555555b4feede3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba9fdd8f78f1ef07bcf781e079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad27f760f1ef07bcf78f5555555556607bc1ef3def55555558f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaac781ef7aaab307bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaade7bc0f03cf79e3de0f3d5555555555555559e03c0f3de78f783deaaaaaaaaaaaaac003cf79e3deaaaaaaacf5555555555555555555).1
private def s232 : State := .scan 2634634107 5205826560 101 2
private def z232 : Certificate := (decode 4096 0x7bc7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555559d7fbb7bc1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd2ff767bde0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe4ff767807bc1ef5556dbfbb1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacb7f761ef3c7bc3d555557ebfbb79ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab75fdd8f7d555555555).1
private def s233 : State := .scan 2464657713 4880462400 127 2
private def z233 : Certificate := (decode 4096 0x1e1e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555eb7fbb3c7bc1ef1ef3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab90ff763cf1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae03fdd9e3c7bc1ef3c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe5fdd9e0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1ef5555555555555555555555555555555555555555564bfbb000f3de78f783c78f1ef1e7bc1e03cf79e03c783def5555555555555555555555555555555555581e7bcf1e078f1e3de3cf783c07bd555555555555555560f1e3c7879ef7aaab07bdeab3d55555555555555555555555555555555555555).1
private def s234 : State := .scan 71475073677 141696091680 191 2
private def z234 : Certificate := (decode 4096 0xf783c079ef3c078f07bcf1e1e3c7bd5555555555555555555555555a87fbb1e7bc1e03cf79e03c783de78f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaac43fdd9e78f78f3de0f01e7bcf01e3c1ef3c7878f555555555555555555555555555681feec00f1e3c7bc79ef0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab9dfdd81e7bcf0f078f1e3de3cf783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f1e3c7bc79ef0780f3de780f1e0f79ef555555555555555555555555555560f03c7bc79ef0780f3de780f1e1eaaaaaaaaaaaaaaaaaaaaab03de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaac7879ef0780f3de780f1ef5555555555555555583de0f01e7bcf01eaaaaaaaaaaaaac783c079ef3c07aaaaaaaaaaaab03c079ef3c07aaaaaaaaaaaac1e03c79e7aab1e7aac3d6f55555555555555555555555555555555).1
private def s235 : State := .scan 84988197 162682080 29 3
private def z235 : Certificate := (decode 4096 0xf780f3c7bc1ef07bd6a5feec1e3cf1e1e79eaaaaaaaac73fdd9e3c7bc07f55555555555555555557d7eedef3de3cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabda3ff767817eaaaaaae2fddbc3cf7bd55599fbb0f3de7bcf00f3de780f1e0f79e3c3c78f3c7879e1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaab18ff7678f783de1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac57f7600f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc5fdd9e3c7bc1e3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaacf01e079ef3c7bc1e3c78f78f3de3d555555555555555555555580079ef3c7bc1e3c78f78f3deaaaaaaaaaaaaaaaaab03cf79e3c0f7aaadeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab33f76f1e1e3f5555627eec79f555).1
private def s236 : State := .scan 1954728531 3748466260 43 3
private def z236 : Certificate := (decode 4096 0x1ef1ef3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef007bd5555555555555555555555555555555555555555555555c67fbb1e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783def5555555555555555555555555555555555555555555555555596feecf783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f5555555555555555555555555555555555555acfeec79e3c3cf3de780f3c7bc1ef1e3cf3d555555555555555657eecf1e03cf1ef07bc78f3deaaaaaaaaaaaaaab3c01e3de3d5555bd55555555555555555572fbb078f78f3de3cf1e1e7aaaaaaaaaaaaab31e1e1f0bf767bc79eaaaaab378f0f3de7bcf01e78f783deaaaaaaaaaaaaaab33f767bde3c3cf79ef3c07bd5555555555589fbb1e79eaaaaaac787bd747eecde3cf1e1e7bcf7bd5555555558f3d555607ab7acdef55555555).1
private def s237 : State := .scan 1954728531 3748466260 31 3
private def z237 : Certificate := (decode 4096 0x7bcf79ef3c01e0f783de3cf1e1e7bcf3d5555555555555556a5feecf1ef07bc0f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbdfdd87bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab6dfdd9e3c7bc1e3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0781e7bcf1ef078f1e3de3cf783c079ef3c078f0f5555555555555555555555555555555555556001e7bcf1ef078f1e3de3cf783c079ef3c3d555555555555555555555555555581e7bcf1e078f1e3de3cf78f55555555555583c78f3d555555555555555555555555555555555555555555f9fbb1e7bde3cf78f3c7879ef555555555559beecdf555).1
private def s238 : State := .scan 44958756213 86221502400 43 3
private def z238 : Certificate := (decode 4096 0x1ef1ef1e7bc79e3c3c3c079e3deaaaaaab6bf767bcf01e78f7aaaaaaaacafdd9e3c079e7aaaaaab3c0f555555555555555555cbeec1e3de3cf3de0f7aaabc1fdd80f3c7bc1ef55555557b7eecf1e1e78f79e03cf3d5555555678f01ef555559e0f55555555555555555558f0780f3c7bc1ef5555555557d7eec3cf79ef3c079e3de3d555555555557e7eecf1e1e7bcf79e03cf1ef5555555555555a9fbb078f0f3de7bcf07aaaaaaaaaaacf1e1e7aaaaaaaaaab01e7bcf79e03cf1ef55555555555767eecf3c7879ef3de780f3cf555555555555589fbb078f0f3de7bcf0f5555555555679eaaaaaac1e1e78f0f3de7bdeaaaaaaaaac1e3c3cf7aaaaaacf55559e07bd5bd56f55555555).1
private def s239 : State := .scan 2176436871 4132124832 43 3
private def z239 : Certificate := (decode 4096 0xf1e3de1e3cf1e1e7bcf7bd555555555e1fbb3c3cf1e1e7bd555555583deadeaaaaaaaaac3dc0feecf3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaabbbf763c0f0f3de7bd55555727eede3c3cf79ef3c07bd5555555555589fbb1e3c3cf79ef5555555f1fbb31ef78f3c7879ef3deaaaaaaaaad0fdd8f1e7bd5559879ef5558f3c787bd5555558f3deacf555555555583c3c79e3c3cf79ef7aaaaaaaaabc3f76f07bc79ef55556787bd561edeaaaaaaaac7878f3c7879ef3deaaaaaaaabc3f766f1e7bc79ef555563c7bd559bc7bd563deaaaaaaaac78787b7aab79eacf66f55555).1
private def s240 : State := .scan 70207641 129128901 31 4
private def z240 : Certificate := (decode 4096 0x78f3c78f1ef079e3c3cf79ef3c3d5555555555747eecf0f3c7879ef3deaaaaaaaab078f0f7aaaaadeaaaaaaaaacf1e3d55555563cf79e3c1e7bcf79e03cf3d5555555556e7eede0f1e1e7bcf79e0f55555555557c7eecf0f3c7879ef3def55555555560f1e1e7bd5555567aaaaaaaaaab37d5563c0f3de3cf1e1ef5555555581fbb1e1e3cf7aaab0f7aadeaaaab079eaadeab3783cf5563c7aaacf55bd555).1
private def s241 : State := .scan 2036021589 3873867030 41 3
private def z241 : Certificate := (decode 4096 0x1ef3c78f3c079e7aaaaabebf761e7bcf79e03deaaaaaaabf3f7678f0f3de7bcf07aaaaaaaaad4fdd83c7879ef3de787aaaaaaaaaab3c7879eaaaaaaaaaaaaaab379e3c3cf7bd5697eecde79ef3de780f3c7bc1ef7aaaaaaaaaaaaaab73f763de3c3cf79ef3c079e7aaaaaaaaaaaaac4fdd8f3c787bd55556c7eecde3cf1e1e7bcf79e1eaaaaaaaaaaab1e78f0f3de7bd55555559ef555555555560f1ef03cf1e1e7bcf7bd55555555647eecf0f3c7879ef555555560f7ab7aaaaaaaab31e03cf78f3deaaaaab07bc7bd5559ef7aaaacde3cf7bd563d9bd5563d555555).1
private def s242 : State := .power 70207641 129128901 29 1 3
private def z242 : Certificate := (decode 4096 0x1ef7bc79ef1e78f0f1ecf7bc1fdd9e79e3deaab7bf76781eaaaaaaaaaaaaaaaacdf763cf79e3c3c079e3de0f7bd5555555557d7eec7bcf01e78f783deaaaaaaaaaaaf2fdd8f3cf1e1e7bcf79e03cf3d555555555555627eec1e3c3cf79ef3c3d55555555559e7aaaaaaaaaaac1e3c7879ef3de780f3c7bd5555555555556a7eec79e1e78f0f3de7bd5555555560f1e1ef555559eaaaaaaaab1e079ef1e7bd55557efbb1e787ab7aaaac3cf3dbd555bd55555555bc7bc7879ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba8ff767bcf3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e787bd55555555555555555555555555555555555555555555555dafeec7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c3d55555555555555555555555555555555555733fbb3c7879ef079e3de0f78f1e78f1ef07bcf78f5555555555555555555556b7eecf1e03cf1ef07bc78f3c78f7bd5555555555555555559e03cf1ef7aaaaaaaaaaaaaaaaaaaaab57dd8f3eaab).1
private def s243 : State := .scan 1614775743 3099093624 43 3
private def z243 : Certificate := (decode 4096 0x78f78f03de00f1e0f1e3de3c3d55555555555555555557bdfeec7bc079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c7bd555555555555555555555555555555555555555555555555555555555555555711feecf7879ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f3d55555555555555555555555555555555555555555557abfbb1e7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3cf555555555555555555555555555555555555f4feecf1e1e7bc0f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaae6fdd9e3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaab3c079e3d55555555555555555555abeec3c7bc79ef1e78f0f3c7bd5bd55555555555558beecc78787bd95fbb3c7bd6e7eec1e1ef555a9fbb3d5555566f1e7bcf79e03cf1ef07bc78f7aaaaaaaaaaaaaaaab0bf767bde1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f763cf1e1e7bcf79e03deaaaaaaaaaaaacf1e1e7aaaaaaaaaac78f7b13f766f79e3c3cf79ef3c1eaaaaaaaaaab63f763cf1e1e7bcf7bd5555555679eaaaab03deab0f6f5566f1e78f0f7aaaaacf556f55555555).1
private def s244 : State := .scan 50058048033 99170995968 137 2
private def z244 : Certificate := (decode 4096 0xf783de0078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab78ff7600f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bd55555555555555555555555555555555555555555e47fbb3c78f783cf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef55555555555555555555555555555555555555555555555555e6feecf1ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf5fdd80079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f3de78f03c78f1ef1e7bc1e03cf79e03c7bd55555555555555555555555583c78f1e1e7bc1e03deaaaaaaaaac1ef0783d5555559e0783d55556f5555555555555555555555555555555555555).1
private def s245 : State := .scan 38684410191 73613641200 31 3
private def z245 : Certificate := (decode 4096 0x79ef1e7bc3d9e3c3c1e78f783de3c79ef55555555555677eec1e78f783de3c79ef555555555555edfbb3cf01e78f783de3c7bd5555555555557d7eecf0078f783deaaaaab07bc1ef555558783deaaade1eaaaaaaaaaaaaaaaaaaaaaaf5f763cf79e3de0f79ef7aaaaaab69fdd8f0f79ef3c079e3de0f78f1e7bd5555555555555555717eec79ef3de780f3c7bc1ef7aaaaaaaaaaaaaab73f7607879ef3de780f3cf555555555555727eecf1e78f0f3de7bcf0f55555555555d1fbb078f0f3de7bd55555559eaaaaaaaaab3c78f1e3c3cf79ef3c07bd555555555557c7eec3c79e3c3cf79ef7aaaaaaaaabc3f767879e3c3deaaaaaac1ef56f5555555563c079ef1e7bd5555560f78f5559ef7aaaac0f7bd567aab3d55555555).1
private def s246 : State := .scan 30680739117 58890912960 47 3
private def z246 : Certificate := (decode 4096 0x79e3de3cf1e3cf3d555663fbb07bc1ef1e3cf7aaaaaaaab41fdd9e3c3cf1ef3c079e3de0f7bd5555555555559e3c079e3de0f7aaaaaaaaaab3c03dbd55555555555555555558beec781e78f783de3c79e7aaaaaaaaaaabbbf761ef3c079e3de0f78f1e7bd55555555555555595fbb3c79ef3de780f3c7bc1ef7aaaaaaaaaaaaaab73f7607879ef3de780f3c7bd5555555555555c9fbb3c7879ef7aaaaaaaaaaab07bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaab8bf7679e1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f761e3c3cf79ef3c07bd5555555555589fbb3c7878f6f555555555560f3cf1e1e7bcf79e0f55555555555b1fbb078f0f3de7bdeaaaaaaab3cf555559e078f0f3deaaaaab3d558f55555555).1
private def s247 : State := .scan 1333945179 2453788040 23 4
private def z247 : Certificate := (decode 4096 0x1e3deab1ef1eac87f76f7bcf01e78f787aaaaaaaaaacafdd8f3de3de3cf78f3c78781e78f783de3c7bd55555555557b7eec0f3c7bc1ef1e3d55555555556b7eecf1e03cf1ef07bdeaaaaaaaaaab3c01e3de0f7aaaaaac1ef1eaaac7bdeaaaaaaaaaaaaaaaaaaaaad5f763f555555878f55bec7ac79ef3de78f783de3c79e3c7bc1ef3deaaaaaaaaaaaaaaaaab7bf763c3c7879ef3de780f3cf555555555555589fbb787bc79e3c3cf79ef555555555687eec78f3c7879ef55555555879e3c3deaaaaaac1ef567aaaaaaaaaac1e1ef1e78f0f3de7bd555555555a1fbb783de3cf7aaaab3c3deab1ef5555555563c3c3dbd55bd55555558f3c0f3d55bd5bd55555).1
private def s248 : State := .scan 56205009 104048747 41 4
private def z248 : Certificate := (decode 4096 0x3cf1ef55555737eec7879e3c3cf79ef3c1eaaaaaaaaaab63f761e78f0f3de7bcf0f55555555555647eec79e1e7bd5561edeaaaaaaaaac1e3c79ef1e78f0f7aaaaaaaabf7dd8f3c3deab3d55555558f01e7bd556f5bd5555663c7bd5560f03cf78f3deaaaaaddf76f1e7bdeaaaaaab1e079ef1e7bd55555bbeecde3cf78f7aaaaac78f7acdef6f555555581e1e7bdeaaadeaacc3deb7bdbd6f5555678f1ef5556f55).1
private def s249 : State := .scan 2079585333 3953852386 43 3
private def z249 : Certificate := (decode 4096 0x3c78f0f3de7bcf01ef555555555d9fbb1e7bc1e3c3cf79ef555555567aaaaaaaaaacf1e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaf47f7603d5cdfbb3079ef3def5555b9fbb1e7bcf79e03cf1ef07bd55555555555555d9fbb079ef3deaaaaccfddbc3cf79ef3c079e3de3d55555555555557a7eec783cf1e1ef55555591fbb30f3deaab31e78f0f7aaaaacf7aaaaaaaaaab3c783c7879ef3deaaaaaabe3f766f1e78f0f3de7bcf0f55555555555647eec78f1e7bd5559bc7bd9ef5555555556078f3de3cf1e1ef555555557efbb1e7bcf555555980f3de3deaaaab7ade3cf78f7aaaaac78f66f55567b1e7bd556f55555).1
private def s250 : State := .scan 1742355279 3329559904 47 3
private def z250 : Certificate := (decode 4096 0x1e3de3cf3cf79ef3c3d555557e7eec1e1e7bcf7bd555556a7eecf1e1e7bdeaaaaaaaaaaaaaac78f78f1ef7e7eecde3cf79ef3c079e3de0f7aaaaaaaaaaaaaabb3f763c7879ef3de780f3cf555555555555727eecf1e1e7bdeaaaaaaaaaaaaaac0f78f3cf3c7879ef3deaaaaaaad8fdd83c7879ef5555559eaaaaaaacc3c79e1e78f0f7aaaaaab07bd5bd55555bc78f1e7bd5559bc79e3c3deaaaaaac79ef567bd555555879e1e7bd5560f7ab7aaaaacc781ef559eaccf6f6f5555555).1
private def s251 : State := .scan 1742355279 3329559904 37 3
private def z251 : Certificate := (decode 4096 0x7bc78f3c3cf1e07bc01e3c1e3c7bc783c78f7bd5555555555555555555555555555561dfeede3cf78f1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def55555555555555555555555555555556e3fbb3c7879ef79e03cf1ef07bc78f3c78f7bd555555555555555555d5fbb3c780f3c7bc1ef1e3cf3d555555555555555803cf1ef07bc78f3deaaaaaaaaaaaaab0078f783deaaaaab07bc7aaab0f6f7aaaaaaaaaaaaaaaaaaaaaae5f7678f1ef1e7bc07bd57b7eecf1e1e78f7bd5679edeaaaaaaaaaaaaaaaf9f7663c78f78f3c0f7aab5bf761ef3c1eaaab2bf7678f0f3c7bd59ef7aaaaaaaaaaaaaaaaacf1e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab69fddbc79ef780f3c7bc1ef1e3cf1e3def555555555555555557d7eec7bde7bcf01e78f783de3c79ef55555555555555555c5fbb3c7879e3de783d5555679ecf5555555555555555567d55).1
private def s252 : State := .scan 1629945261 3121462410 43 3
private def z252 : Certificate := (decode 4096 0x3c78f7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafb7f763cf79ef1e3cf1e3de0f79ef03c0f3de78f783cf55555555555555555555555555588feec79e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaabfbf7678f0f3de7bcf01e78f783def555555555555678f01e78f78f5555555559e07aaaaaaaaaaaaaaaaaaaf9f760f1ef1e78f7b7eec3de787aaab2bf7678f0f3c7bd5bd5555555555555598f07bcf7aae2fdd8f3cf3c787bd55556c7eec1e3c3deaaaab3d5555566f1e1e7bd5747eecde3cf1e1e7bcf7bd5555555558f3c7879ef5555559ef5555558f03deab0f6f5566f1ef6f558f555555555).1
private def s253 : State := .scan 50528303091 99886797120 103 2
private def z253 : Certificate := (decode 4096 0x3c781ef007bd555555555ef7fbb3c78783de0f78f3c7879ef3c0f0f3c3cf1e07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab62ff7678078f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef555555555555555555555555555555555555555555555555555555555681feecf1ef079e0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1ef555555555555555555555555555555555555555568bfbb07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c3d55555555555555555555555555555555555555773fbb0f07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f555555555555555555555555555555555555ccfeecf1e3de0f1ef03c0f3de78f783c78f1ef1ef5555555555555555555556780f03cf79e3de0f1e3deaaaaaaaaaaaaaaaac003cf79e3de0f3d55555555556079e3c7bdeaaacf3d555555555555555555555555555555555).1
private def s254 : State := .scan 47268412569 90626458637 37 3
private def z254 : Certificate := (decode 4096 0x79e7bc79e3c3cf79ef3c03d9eaaaaaaaaaaaaaaaafdf767bde3de3cf787d47f7678f0f3c7bcf01e79eaaaaaaab3c780f7aaaaac01ef555581eaaaaaaaaaaaaaaaaab97dd83c7bc79e1ef07bd5555c0feec01e78f78f5555555cdfbb3c7879e3de780f7aaaaaab3c783d5559e0f55555555555555555558f079e03cf1ef07bd5555555555d5fbb1e787879ef3de780f3cf555555555555727eec1e3c3cf79ef3c1eaaaaaaaaaab3cf5555555879e3c7879ef3de780f7aaaaaaaaaaaaf8fdd83c7879ef3def555555559e7aaaaaab1e781ef56f55bd555555555).1
private def s255 : State := .scan 56205009 104048747 29 4
private def z255 : Certificate := (decode 4096 0x3de79ef3de781eaaaaaaadcfdd8bfaade7879f3faaaad4fdd8f78f3de3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1ef55555555555555555555555555555555555555555555555555557dbfbb3c7879ef0f78f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555556c3fbb3c3de0f78f1e78f1ef07bcf781e079ef555555555555555555555555c0feecf0078f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaacf1ef07878f3deaaaac0f56f55555555555555555555555576fbb3de3de3cf78f3c7879e3c3d55b5fbb3cf6f5555555555555572fbb31fd555bc79ef1e7bc79e3c3cf0f3cf5559dfbb3c03cf3d5555637eecf03d55555555555555557afbb3def1e3de3cf3cf1ef07bd555556f7eec1e03cf1ef5555555b5fbb3c7879e3de780f7aaaaaab3c783d5559eaaaaaaaaaaaaaaaad9f7678f1ef1e787bd56f5555555555597eac79ef3c7879e03cf3d555555d5fbb3cf79e03cf3d5555555697eec79ef078f0f3de7bcf0f5555555555679eaaaaaaaaaaaccfd59f555).1
private def s256 : State := .scan 1292715207 2497169928 59 3
private def z256 : Certificate := (decode 4096 0x3c79ef1e7aaaaaacde3cf78781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d5555555555555555555555555555555555555555574bfbb1e78f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d55555555555555555555555555555555653fbb3c7879e780f3c7bc1ef1e3cf1e3de0f7bd55555555555555555555f5fbb3c780f3c7bc1ef1e3cf3d5555555555555559e00f1ef07bdeaaaaaacf1eaaaaaaaaaaaaaaaaaab1e3c79eaab378f03cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaab9bf7678f0f3c7bcf01e78f7aaaaaaaaacf1e03cf3d5555559e0f55555555555563cf1e1e78f79e03deaaaaaacf1e0f5556f555555559e3d5555555).1
private def s257 : State := .scan 1292715207 2497169928 43 3
private def z257 : Certificate := (decode 4096 0xf1e1e7bc3cf0f3c783d555555555fb7fbb3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab7cff7678078f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c3d555555555555555555555555555555555555555555555555555555fefeecf1ef078f781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab05fdd80f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c7bd55555555555555555555555555555555555555ecfeec3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab19fdd9e3c7bc1e3de0781e7bcf1ef078f1ef5555555555555555559e03c0f3de78f783cf5555555555555580079ef3c7bc1ef55555555556079ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab93f761e78f0f3deaaaaaae8fdd98f1f5555).1
private def s258 : State := .power 56205009 104048747 23 1 3
private def z258 : Certificate := (decode 4096 0xf7dbddbc79ef7bcf79e03cf5555555717eecf1e3c3cf78f3c7879ef3c3deae07f767807b7aaaaaaaaaaaaaaaaac79e1e78f0f3c7bcf01ef555555678f01ef555559e0f55555555555563cf1e1e78f7bd56f5555555555555555556deedef3c1ef3c7bd555555b27fbb1e79e3de0f78f1e78f1ef078f79e3c3c78f3c7879e1e0f783de3d55555555555555555555555ea7fbb3c78f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaabc4ff760079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef555555555555555555555555555555555d47fbb03cf79e3c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e787bd555555555555555555555555555555555555556fbfbb078f1e3de0f783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaacf03c079ef3c078f07bcf1e1e3c7bd55555555555555555555555583c079e3c078f07bcf1e1ef555555555555559e00783de78f7aaaaaaab00f79ef55556f55555555555555555555555555555555555555555555555555555777eecf3de7bd5585fbb37d555d7bb).1
private def s259 : State := .scan 1067895171 2080974940 103 3
private def z259 : Certificate := (decode 4096 0x3cf07bc78f3c78f783de7bc0f03cf79e3def5555555555555555555555555590feecf0078f783de3c79e3c7bc1ef3def55555555555555555560f783de3c79e3c7bc1ef3deaaaaaaaaaaaaaaaab0f07bc78f3c78f7bd5555555555581ef1e3cf1e3def5555555555581e3c79e7aaaaab781e7bd5561edeaaaaaaaaaaaaaaacf1e00f1ef07bc78f3c78f7bd555555555555560f783de3c79e7aaaaaaaaaac3c1ef1e3cf3d5555555581ef1e3cf3d55555556078f1ef5555bcf55555555555678007bc1ef7aaaaab0f07bd55581ef555bd55583d5bd5555555).1
private def s260 : State := .scan 84363718509 166477995200 109 2
private def z260 : Certificate := (decode 4096 0x1e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783def5555555555555555555555555555555555555555555555555579bfbb3c03de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac67f763c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c07bd555555555555555555555555555555555753fbb0f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac27f763cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf1fdd81e3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaade3c1e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaacf03de0f79ef03c0f3deaaaaaaaaaaaaab1e07bcf781ef5555555581e7bc0f555558f781eaaaacf0f56f55555555555555555555555).1
private def s261 : State := .scan 77956347483 153992145560 137 2
private def z261 : Certificate := (decode 4096 0x7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79ef555555555555555555555555555555555555555582feecf79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783def5555555555555555555555555555555555555555bcfeec03de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab69fddbc1e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f5555555555555555555555555555555c4feec1e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555559e07bc1ef3de0781e7bcf1ef078f1ef555555555555555555555558f03de7bc0f03cf79e3de0f3d55555555555555555581e7bc0f03cf79e3de1eaaaaaaaaaaaaaac7bc0f03cf79e3def5555555555556780f03cf79e3deaaaaaaaaaac003cf7aaaab3d5555555555555555555).1
private def s262 : State := .scan 65141605431 129020446280 191 2
private def z262 : Certificate := (decode 4096 0x1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3cf5555555555555555555555555555555555555555555dafeec3cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacd7f76780f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1ef5555555555555555555555555555555555555555555572bfbb000f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00f79e3de0f1e3c7bc79ef0780f3de780f1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e3de0f1e3c7bc79ef0780f3de780f1ef555555555555555555555555555678783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaac0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaac1e078f78f3de0f01ef555555555555581ef1e7bc1e0f55555555558f783de3d5563deb3dbd55555555555555555555555).1
private def s263 : State := .scan 1067895171 2080974940 61 3
private def z263 : Certificate := (decode 4096 0xf79ef3c079e0783de0f78f55555555725feecf0f3c3c1ef07bc7aaaaaaaaaaaab82ff7603c783de78f0f1e3cf1e1e78783de0f7bd55555555555555555555555555e27fbb7801e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef0f555555555555555555555555555555555691feec3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bd55555555555555555555555555555555555721feecf03c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaef7f763c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3cf555555555555555555555555555555555555555555d6feec07f5555555555555555555555a5fbb1e7bcf1e1e79e3c79e3c3cf0f07bc1ef1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaab6cff7679e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab18ff767803cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaed7f761e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1ef5555555555555555555555555555555555555555555f2feecbf55555555555555f1fbb1e78f0f3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1ef5555555555555555555555555555555555555555555555907fbb3cfd55555559e3c3cf7d5555555555).1
private def s264 : State := .power 1067895171 2080974940 59 1 2
private def z264 : Certificate := (decode 4096 0xf79e03cf1ef07bc3c7878f1e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaaaaaaafd3fdd80f1e0f79e3c3c78f3c7879e1e0f787aaaaaaaaaaaaaaaaaaaaaaaaaae13fdd9e3c7bc1e3c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e7bd55555555555555555555555555555555555555eefeecf3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadb7f7601ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf5fdd81e78f1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d55555555555555555555555555555555555678f03c78f1ef1e7bc1e03cf79e03c783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c78f783de0f01e7bcf0f5555555555559e0780f3de79eaaaaaaaaac3d555555555555555555555555555555555555555555555d5fbb).1
private def s265 : State := .scan 194481 338921 17 5
private def z265 : Certificate := (decode 4096 0x1ef3deb47dd9ef78f3de7bd555575eec3c79ef7aaaac1ecf1eb3deaaaac1ef3deaab3c7bd5bd55555566f79e3c7bc79e79ef3c1eaaaab4bf76079ef3de787aaaaaaaecfdd9e3c3cf1ef7aacf7bd555555555555555564fbb3de3c3d55749feecf0781e7bcf1ef078f1e3de3cf783c079ef3c078f3d555555555555555555555555555555555592feec78cffd3feaaaaad1f7627fcc7fd5566f3c7bc79ef7aaaaab0f1e7bd555879e7b3d55563deaaaab23feb07ab31ef3de780f3c87fd5555555797eec79ef1e7bc79e3c3cf7aaaaaaaaaabb7dd983feaaaab3bfdbfd5560f79eaab1e79eaeefddbcf79ef3c079eaaaaaaab0bf763cfaff555558f2ff5599feac4ff8ff1e7bcf1e1e3cf7bd55566f1ef55bd5555679eaaacc1feaaaaac0f3d5bc7aaab37f562feac9fc7f2fd567eab1f555).1
private def s266 : State := .scan 32867289 62022543 47 4
private def z266 : Certificate := (decode 4096 0xf0f1e7bc79e7aaaaaaade0f78f3cf555559e0f7bf3f7679eaaac1eb7aaaaaaaab1e1e3cf78f555559bc79ef03cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaab9bf763de7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaaad2fdd9e3c3cf79e3c3d556f555555555558f66f1e3cf79ef3c079e3de0f7aaaaaaaaaaaaaabb3f7678f0f3de7bdeaaaaaaaaac79e3c3cf555556f5555555563c3c1e7bdb1fbb0f6f5556783dbd56f5555bc78ff1fbb37bcf1e1e7bcf79e0f55555555555b1fbb1e78f0f3de7bdeaaaaaaab7aaab03deab1ef5566f1e78f0f7aaaaadeab7aaaade3c3dbd667b1ef6f55bd563d9bd555555).1
private def s267 : State := .scan 1413293427 2728991892 59 3
private def z267 : Certificate := (decode 4096 0xf1e7bc79e7aaaaaaade3c1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaec3fdd9ef03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7bd55555555555555555555555555555555555555555555cafeec78f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de7bd555555555555555555555555555555555556d3fbb3c7879ef3c780f3c7bc1ef1e3cf1e3def55555555555555555567803c7bc1ef7aaaaaab3c7bdeaaaaaaaaaaaaaaaaaaaade3cf7bde3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaae47f763cf1ef07bc78f3c78f783de7bc0f03d55555555555555555555555fdfbb3c7878f3de780f3c7bc1ef7aaaaaaaaaaaaade78f01e78f78f555555555803cf1ef555555601edeaaaaaaaaaaaaaaac78f7aab33d8f780f3c7bc1ef1e3cf1e3def555555555555555557d7eecf1e1e3cf79e03cf1ef5555555556f3c780f7aaaaac07aab7aaaaaaaaaab1e78f0f1e7bcf07aaaaab79e7b3d555555559e3d5555555).1
private def s268 : State := .scan 32867289 62022543 41 4
private def z268 : Certificate := (decode 4096 0x3def3def55f9fbb0f1e1e7bd55555f1fbb1e1e3cf78f3c7bd55555556f07bc79e3c3cf7bd5555555559e1e78f0f3d55555560f1e1e7aaaaab7aaaaaaaaaacc78f1ef07bc79e3c3cf5555555567879e7aaab079eab7aaaaaaaaab1e3cf1e1e7aaaaaaaf0fddbde3cf1e1e7bcf03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab25fdd9e00f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafc7f7678f783c3c79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaaaac0f3c78f783de7bc0f03d555555555555555583c78f783de7bc0f7aaaaaaaaaaaab3c78f79eaaaaaaaaaaaaaaaaaaaaaaaaaaaad0fdd8f0fd55567d5).1
private def s269 : State := .scan 1216089693 2356856634 67 3
private def z269 : Certificate := (decode 4096 0x3cf78f1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5dfdd9e3c3cf3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaab11fddbcf0f783de3c79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaaaaaaaab81fdd878f783de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaaaaaafefdd803c7bc1ef1e3cf1e3de0f7bd555555555555555560f783de3c79e3c7bdeaaaaaaaaaaaab0f07bc78f3cf555555556f03c78f3deaaaab0f1e7bd555581eadeaaaaaaaaaaaaaaaaaaaaaab1e3d5661eacc79e3c3c3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaadafddbcf1e03cf1ef07bc78f3cf555555555555555600f3c7bc1ef1e3cf7aaaaaaaaaaaaaac01e3de0f7aaaaaac1ef1eaaac3dbd55555555555555678f0f1e78f01ef555559eaab79e3d6f55555555555).1
private def s270 : State := .scan 57156215571 113129118432 151 2
private def z270 : Certificate := (decode 4096 0x78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab40ff76078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5dfdd878f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7bd55555555555555555555555555555555555555555555555555e6feecf1e3de0f1ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783def5555555555555555555555555555555555555556780f03cf79e3de0f1e3c7bc79ef0780f3de780f1ef5555555555555555555555555555555555580079ef3c7bc1e3c78f78f3de0f01e7bcf3d55555555555555555555555555581e78f1ef078f1e3de3cf78f5555555555555559e3c0f1e3c7bc79ef7aaaaaaaaaaac1e3d55555555555555555555555555).1
private def s271 : State := .scan 52291856799 103701691896 227 2
private def z271 : Certificate := (decode 4096 0x1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3cf5555555555555555555555555555555555555555cefeec0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1dfdd9e1e0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f03de3cf783c079ef3c078f07bcf1e1e3c7bd555555555555555555555555555558f0f3de0f01e7bcf01e3c1ef3c7878f555555555555555555555555560f783c079ef3c078f07bcf1e1e3d5555555555555555555555563c1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaab03c079ef3c078f07bcf1e1e3d555555555555555555555583c079e3c078f0f55555555803c787aaaaaaac07bd55555555555555555555555555).1
private def s272 : State := .scan 1216089693 2356856634 43 3
private def z272 : Certificate := (decode 4096 0xf079e3de0f78f01ef1e78f7aaaaaabcaff76783c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaab1cff763de03de780f1e0f79e3c3c78f3c7879e1e0f783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab98ff761e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bd55555555555555555555555555555555b47fbb3c3c079ef3c078f07bcf1e1e3c79e3c3cf0f07bd555555555555555555555555555555557e1feec03de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab20ff7607afd555555555555555555555555556b7eecf79ef3de7800f3c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaaab42ff7678f783cfd5555555555555f9fbb1e1ef1e7aaad0fdd9ef1e3cf0f3c783d5555555561dfeecf1e1e7bcf3c1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c3d55555555555555555555555555555555555733fbb3c01ef1e3cf1e3de0f79ef03c0f3de78f783cf55555555555555555555555555588feecf1ef07878f3c78f783de7bc0f7aaaaaaaaaaaaaaab03cf1e3de0f79ef03d555555555555583c78f783de7bdeaaaaaaaaacf1eaaaaaaaaaaaaaaaaaaaaaaaaab83f76f1f555555).1
private def s273 : State := .scan 80491990761 158777710080 109 2
private def z273 : Certificate := (decode 4096 0x3cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad57f7601e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c787bd5555555555555555555555555555555555555555578bfbb003c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf27f761e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def5555555555555555555555555555555f8feec0f1e78f1ef07bcf781e079ef3c7bc1e3c7bd5555555555555555555555555557a3fbb781e3c79e3c7bc1ef3de0781e7bcf1ef0f5555555555555555555555555878f3c78f783de7bc0f03cf79e3def555555555555555555555558f078f1ef07bcf781e079ef55555555555555556781ef07bcf781ef55555555558f781e7bdeaac7bdeab3de55555555555555555555555).1
private def s274 : State := .scan 1018885959 1984721376 79 3
private def z274 : Certificate := (decode 4096 0x79e3c3cf1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bd5555555555555555555555555555555555555555555555555555defeede7beaaaaaaacf1e1e3cf1ef07bc78f3c78f783de7bc0f03cf79e3deaaaaaaaaaaaaaaaaaaaaaaaaaad07f767803c7bc1ef1e3cf1e3de0f79ef5555555555555555559e3de0f0f1e7bd555581ef558f7aaaaaaaaaaaaaaaade78079e3de0f78f1e78f1ef07bcf78f5555555555555555555556b7eec01e3de0f78f1e79eaaaaaaaaaab07bc1ef1e3cf3d55555555561e0f78f1e7bd55555556f03deb3dbd55555555556003c7bc1ef1e3cf3d5555555555678f783def55555555558007bc1ef55555878f55bd5567bd5555555555555).1
private def s275 : State := .scan 74378675007 146869381824 127 2
private def z275 : Certificate := (decode 4096 0x781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d55555555555555555555555555555555555555555592feec79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd5555555555555555555555555555555555555555fcfeec03de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f5555555555555555555555555555555555555acfeede03c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab89fdd9e78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555584feec0f3c78f783de7bc0f03cf79e3de0f1e3c7bc7bd55555555555555555555555555555583c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaacf03de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaab1ef03cf781e079ef55555555563de0781e7bd555555556780f03d55555603dbd555555555555555555555).1
private def s276 : State := .scan 68265359253 134961053568 149 2
private def z276 : Certificate := (decode 4096 0x1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f555555555555555555555555555555555555555555d2feec0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac97f761e7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f7bd555555555555555555555555555555555555555fcfeec07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf67f76781ef07bcf781e079ef3c7bc1e3c78f78f3de0f01ef55555555555555555555555555555555558f781e7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaab1ef03c0f3de78f783c78f1ef1e7bd55555555555555555555559e03c0f3de78f783c78f7aaaaaaaaaaaaaaaab000f3de78f783cf5555555555581e3cf1ef0f5555563c7bdeaaacf0f6f55555555555555555555555).1
private def s277 : State := .scan 1018885959 1984721376 67 3
private def z277 : Certificate := (decode 4096 0x1e7879ef3c0f783de3cf1e1e7bcf0f5555555555555555997fbb078f1e78f0f3c3c1ef07bc79e3c3cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaacb3fdd807bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1ef555555555555555555555555555555555555555555555741feec1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3d5555555555555555555555555555555555555555555555defeec3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf37f76f0bf5555555555555556a7eecf33ec7eede78f0f3c7bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad53fddbcf1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef55555555555555555555555555555555555555555555555887fbb078f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c787bd555555555555555555555555555555555555555555555555555defeec03f555555555555b1fbb1f555).1
private def s278 : State := .scan 60114271581 119083282560 157 2
private def z278 : Certificate := (decode 4096 0x3de780f1e0f79e3c3c78f3c7879e1e0f783def5555555555555555555555555555555ac7fbb03c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf0ff7678f1ef079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0dfdd9e1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf3d55555555555555555555555555555555555555555555559afeec003cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf1e3de0f1e3c7bc79ef0780f3de780f1e0f7bd5555555555555555555555555555559e3c0f1e3c7bc79ef0780f3de780f555555555555555555555560f1e3c7879ef0783d555555560f783c1eaaaaaacf0f56f55555555555555555555555555555555).1
private def s279 : State := .scan 953151381 1860676290 79 3
private def z279 : Certificate := (decode 4096 0x79e1e7bcf1e1e0f783de3cf1e1ef555555555555555b17fbb3c03c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783def5555555555555555555555555555555555555555555a07fbb3c7bc1e781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7bd5555555555555555555555555555555555555555a2feec78783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae67f7678f1ef078f781e079ef3c7bc1e3c78f78f7aaaaaaaaaaaaaaaaaaaaab3c0781e7bcf1ef078f1ef55555555555555556001e7bcf1ef079eaaaaaaaaaab03cf1e3def555679eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad4fdd9e3c3cf79e3c03c1ef1e3cf1e3de0f79ef03c0f3de78f7bd5555555555555555555555555643fbb3c7bc1e1e3cf1e3de0f79ef1eaaaaaaaaaaaaac0f3c78f783de7bd555555555583c78f7bd5555679eaaaaaaaaaaaaaaacf0078f783c3c79e7aaaaac0f3deaab0f6f555555555678f783d55555555555555555).1
private def s280 : State := .scan 69580050813 137690045460 127 2
private def z280 : Certificate := (decode 4096 0xf1e3cf1e1e78783de0f78f5555555555555555555799feecf1ef078f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf77f7607bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacb7f761e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadd7f7678f1ef078f781e079ef3c7bc1e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf01e079ef3c7bc1e3c78f78f3de0f01e7bcf0f55555555555555555555555555555556001e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaab03cf1e3de0f1e3c7bc79ef7aaaaaaaaaaaaaacf1e078f1e3de3deaaaaaaaaac1e3d55555555555555555555555555555555).1
private def s281 : State := .scan 63861142527 126525987720 157 2
private def z281 : Certificate := (decode 4096 0x1e3c1ef3c7878f1e78f0f3c3c1ef07bd55555555555555555555555555a27fbb079ef3c078f07bcf1e1e3c79e3c3cf0f07bd55555555555555555555555555557d1feecf1e3de0f1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabadfdd9e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3cf5555555555555555555555555555555555555555561bfbb001e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c7bd55555555555555555555555555555555555555555aafeec0f3c78f783c78f1ef1e7bc1e03cf79e03c783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e078f1e3de3cf783c079ef3c078f0f5555555555555555555555555583c78f1e1e7bc1e03cf79ef55555555555583de0f01ef555555559e0783d55556f55555555555555555555555555555555).1
private def s282 : State := .scan 755947647 1488541032 157 3
private def z282 : Certificate := (decode 4096 0x78f7aaaac13fdd9e3c7bc1e1e3c78f78f3de0f01e7bcf3d555555555555555555aefeecf3de0f1e3c7bc79ef0780f3de7bd55555555555555555556dbfbb01e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaab75fdd81e7bcf1e078f1e3de3cf78f55555555555583c78f1e1e7bd5561ecf555555555555555555555555555555583c78f783cf1ef078f1e3de3cf783c07bd55555555555555555579bfbb3c7bcf1ef078f1e3de3cf783c07bd555555555555555555557ebfbb000f3de78f783c78f1ef1e7bc1e0f5555555555555555555555581e7bcf1e078f1e3de3cf7bd555555555560f1e3c787bd56f555555555555555555555555555678f1ef078f01e079ef3c7bc1e3c78f78f3def5555555555555555555556001e7bcf1ef078f1e3de3cf7bd55555555555555555581e7bcf1e078f1ef55555583c7aaaaaaaaaaaaaaaacf00079ef3c7bc1e3c78f78f3def5555555555555555556079ef3c781e7aaab078f555555555555556001e7bcf1e079eaaac1eaaaaaaaaab03cf7bd555555555555555555).1
private def s283 : State := .scan 32867289 62022543 23 4
private def z283 : Certificate := (decode 4096 0x1e79ef1e78f0f3de78f1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3de0f03d555555555555555555555555555555555555598feecf0078f783de3c79e3c7bc1ef3de0781e7bcf1e3de0f01e7bcf7aaaaaaaaaad43fdd83c78f1e1e7bc1e0f5555555583de0f07aaaaaab3c3d5bd5555555555555555555555555555555555555559e3de0f0f1e78f1ef079e3de3cf783c079ef3cf55555555555555681feecf0f1e3de3cf783c079ef3cf55555555555555555defeec03de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaeb7f76079ef3c781e3c78f78f3de3d5555555555560f1e3c7879ef7aaab07bdeab3def555555555555555555555555555555555607faaaaaaaaaaaaaaaaaaaaaaafdf763def3c78f78f7bcf01e78f783c7878f1e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaaaaaae33fdd9bfaaaaaaaaaaaab2bf767bcf3de7bcf017f55555555b9fbb27f55555555578fbb79ef3c78f783cf79ef7aaaadcfdd9e1e1e7bcf7aaaaaae4fdd83c7879ef5555559e7aaaaaaaaaaaad1f767bc079ef3c078f07bcf55555555555555691feecf3de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f7bd5555555555555555555555555555555555555555dcfeec78f3de780f3c7bc1e783de78f0f1e3cf1e1e78783de0f78f55555555555555555555555557c9feec1fd555555555555797eede5faaaaaaad1f763cf3f567d5555).1
private def s284 : State := .scan 1361367 2372568 23 5
private def z284 : Certificate := (decode 4096 0x78f03de78f3d55556f55bd5598f79e7bcf1e3de3cf0f3c7879ef555555560f7ab7aaaaaaaaaaab07dd8f3de78f1e1e7bc7bd55556f555555679bd5559bc79ef1e1e7bcf79e03cf3d555555555555627eecde78f0f1e7bd5559bd5555567bcf1eaab379ef555563cf7bd66f56f555581eb7ac7ac79ef3c7bd56f5559e6f5558f7b7aab78f3c78f7aaaf9f766f56f55bd6f1e55955).1
private def s285 : State := .scan 230071023 434179944 31 4
private def z285 : Certificate := (decode 4096 0x1e7bcf1e3de0f0f3de7bcf01e78f783cfd2feec1ef1eaac17f7603de7bdeaaabd9fdd9e3c7bcf5555555555555555555555556a7eecf3cf1e1e7bcf79e003d5d2feecf1ef079e78f1ef07bcf7bd55555555584feec0f3c78f783de7bd555555555583c78f783def555555559e3d55555555555555555555555b1fbb078f0f3de7bcf003c7bc1ef3de07aaaaaaaaaabc9fdd9e3de0f0f1e78f1ef07bdeaaaaaaaaaab1e0f1e3def555559e3d555555555555555555555559e3c3cf79e3c01e3de0f78f1e79eaaaaaaaaaab3c7bc1e7b7aaaaaaaaaaacf0078f556f555555555555555555555568fbb1e7bcf1e3de0f787f77f7678f0f3de78f783de3c79e3c7bc1ef3de07bd5555555555555555555a0feecf0078f783de3c79e3c7bc1ef3deaaaaaaaaaaaaaaaaab3c7bc1e1e3cf7aaaab03deab7aaaaaaaaaaaaaaaaaaaaaaacf783c7879ef3c780f3c7bc1ef1e3cf3d5555555555555559e00f1ef07bd5555567aaaaaaaaaaaaacf1e1e7bcf3dbd5555555555555555558f7acde78f1ef0783dbd56f55bd555555555).1
private def s286 : State := .scan 219180087 398594328 31 4
private def z286 : Certificate := (decode 4096 0x3c1e79e3c3cf79ef55555556c7eecf1e3def555555678f1eaadeaaac78f1e1ef555589fbb31e7bd5747eede3cf1e1e7bcf7bd555555555e1fbb3cf3de3cf7aaaaafdf763c3c79ef5556f1ef5561ef559bd55555583cf78f3deaaaabf7dd87bc79ef1ef555555ebeec79eaaab31eb1e3de3cf7bd55555cbeede3de3cf7aaaaae5f763c7aaaacf7b7aaaab1e078f7aaaf9f760f7aadeab379e3d5bd5bd560f5bd66f555).1
private def s287 : State := .scan 5612916141 10629182080 43 3
private def z287 : Certificate := (decode 4096 0x78f0f78f7aab43f76f07bc7bd5559e1eacf55555555679e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaadcfdd87bdb1fbb307bdeae0fddbcf78f3c7879ef55555555581fbb3cf7ab03f7663cf78f7aaab3de3deaade3deab3d5555555583c3c79ef1eaaaab783def558f6f7aaaaaaac7878f3deaaade3cf78f3deaaaaaac3deab31e7bdeab3d55555607bdeaacc7bd5555).1
private def s288 : State := .scan 181061811 332161940 31 4
private def z288 : Certificate := (decode 4096 0xf1e783debcbf763c3c79e3c3deaaaaaaf0fddbc1ef1e7bd55559e1ef5587b7aaaaaaaaab078f783de3deaaacf3dbd55555563c7aaaaaaac78f3c783deba3f76f07bc7bd5558f1ef5561ef558f7aaaaaaaaaacdf55583c78f1e1ef55bd55556f55980f78f3de3deaaaaabd7dd8f3d55583d5bd5663deacf0f66f55bd5bd555).1
private def s289 : State := .scan 4164421653 7971886560 47 3
private def z289 : Certificate := (decode 4096 0x3c7bc7bd555558f1ef3c79e3c7bc1ef3de0781e7bcf1ef078f1ef555555555555555555555555555663fbb1ef3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaadefdd9ef79e03cf1ef07bc78f3c78f7bd555555555555555555d5fbb1e7bcf79e03cf1ef07bc78f7aaaaaaaaaaaaaaaab0bf7678f0f3c7bcf0f5555679edeaaaaaaaaaaaaaaab1e1ef5bc79ef3de780f3c7bc1ef7aaaaaaaaaaaaaaaecfdd8f78f0f3de7bcf01ef55555555555627eecf78f3c7879ef3def55555555560f1e1e7bcf7aaaaaaab3d5555567b1ef3c7879ef3de783d55555555556c7eecf78f3c7879ef3def55555555560f1e1e7bd5555567aaaaab1e7bc79e3c3deaaaaaac1ef56f5556783dbd56f5555555).1
private def s290 : State := .scan 129097071243 255100369920 109 2
private def z290 : Certificate := (decode 4096 0xf79e3c3c7aaaaaaab54ff767803de0f1e3c7bc79ef0780f3de780f1e0f79ef5555555555555555555555555555575bfbb0f79e3de0f1e3c7bc79ef0780f3de780f1e0f79ef555555555555555555555555555555557ebfbb1ef00f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c7bd5555555555555555555555555555555555555673fbb781ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf3d555555555555555555555555555555555555b4feec0f1ef07bcf781e079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc9fdd9e07bc1ef3de0781e7bcf1ef078f1e3de3cf7bd55555555555555555555555555563de079ef03c0f3de78f783cf55555555555555558f781e079ef3c7bc1e7aaaaaaaaaaaaaaab3c0781e7bcf1ef07bd555555555555580079ef3c7bd555555581ef55555555555555555555555555555).1
private def s291 : State := .power 181061811 332161940 23 1 3
private def z291 : Certificate := (decode 4096 0x78f79ec2fdd8f3cf1ef1e7bc79e3c3cf555555555555cbeecf1e3c079ef55767eecf3c787bd555627eec79eaaaaac1e1e7bd5563cf55559ef7aaaaaaaaaaaaac7bde3c3cf79e7eaaaaaac4fdd8f1e3de3cf78f7aaaaaaae5f7661e3de3cf7aaaaaaf9f763c7bc78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf7f76f3cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaed7f763de3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f555555555555555555555555555555693fbb3def07bc78f3c78f783de7bc0f03cf79e3def5555555555555555555555555590feec7879e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaaaf6fdd9e3c3c79ef3c079e3de0f7aaaaaaaaaaaab1ef3c079e3de3d55555555559e3c079e3deaaaaaaacf03d5555555555555555557cfbb3eaaaaab).1
private def s292 : State := .scan 3440174409 6327684957 23 4
private def z292 : Certificate := (decode 4096 0x78f78f3c3de3cf78f3c7879ef3def55555555555555abeecf1e3c0f79ef7aaac2fdd9e7879ef3deaaaabd3f760f1e1e7bd55555679eaaaaaac1e79e3c3cf7aaaaaad8fdd83c787bd5555679eaaaab3c0f1e1ef555559eaadeaaaaaaaaaaaab1ef1e7879e7aadefdd8f0f1e1e7bcf79e1eaaaaaaaaac4fddbc3de3cf1e1e7bcf7aaaaaaaaab43f767879e3c3deaaaaaac1ef56f55555555560f1ef07bc79ef55556787bd563deaaaaaaaac787bd6f555555563cf03d5bd5bd55555).1
private def s293 : State := .scan 2754045441 5098685779 31 4
private def z293 : Certificate := (decode 4096 0xf1ef1ef1e7bc79e3c3cf3f57eecf7bd55555555555555cbeecf1e3c7bc79e783d55f5fbb0f79ef3c3d5555717eecf1e1e7bdeaaaaaaaaaaaaaaac1e3de3cf0f3de7bcf0f5555555d9fbb03c3cf79ef7aaaaaab93f7678f0f3d55555555555558f0f1e7879e3c3deaaaaaac1ef56f555556f1e79edeaaaaaaaaaab1e78f1e079ef3de783d5555555d9fbb3c3cf79ef3c1eaaaaaaaaf4fdd8f3de0f1e1ef555559eaaaaaaaaab078f0f3c7879ef3de787aaaaaaaaaaab23f763cf787b7aaaaaaaab1e03cf78f7aaaaadeb7aaaaaacf03c7879ef1ef555558f3def55555558f0f7adeaaaacf5555).1
private def s294 : State := .scan 1610497161 3039281751 31 4
private def z294 : Certificate := (decode 4096 0x1e7bcf1e3de1f53f7679e79eab63f760f3d56f555555555568fbb1e7bc79ef57e7eec783de3cf7aaaae0fddbc1ef1e79eaaaab3de0f3d56f555555555559e1ef1e7bd555a1fbb1e1e3cf78f3c7879eaaaaaaaaaade0f78f3cf555559e1e79eaaac1eb7aaaaaaaaab078f783de1edeaaacf01ef5767eedeab1ef5555555563c3c1e79ef56c7eec1ef56f5556781ef56f55bd5556f0783dbd56f55bd555555555).1
private def s295 : State := .scan 1534260609 2790163200 29 4
private def z295 : Certificate := (decode 4096 0x3d83d6f556f3cf79e3cf1e3de0f79ef03c0f5555555555555555598feecf1e3de0f78f3c7879ef5555555559e1e7bd5561edeaaaaaaaaaaac1f763cf79e1e7bcf79e03cf1ef5555555555555a9fbb3c78f0f3de3d555587b7aaaaaaaacf79e3cf5556f55559ec79ef78f3c7879ef3def555555555787eecf3cf78f3deaaaabf7dd8f0f1ef556f5555559ef3de3de3cf7aaaaae5f763d559eaaab1e7bcf3d6f56f55bd55).1
private def s296 : State := .scan 36755547633 69754080000 31 3
private def z296 : Certificate := (decode 4096 0x78f1ef078f783de7bdeaaaaaaaca7f76781ef1e3cf1e3de0f79ef55555555555555743fbb03cf1ef07bc78f3c78f7bd55555555555555677eecf1e1e3cf79e03cf1ef07bd5555555555558f79e03cf1ef07bd55555555555678f01e78f7aaaaaaab3c0f5555555555555555555f3eec79ef3c1e78f783de3c79e3c7bc1ef3de3d555555555555555555555adfbb1e1e78f0f3de7bcf07aaaaaaaaaaad8fdd8f3c7879ef3de787aaaaaaaaaaae8fdd83de3cf1e1e7bd5555555567879ef55587b7aaaaaaaaab3c78f3cf78f3c787bd5555555607eec1ef1e7bd55559e1ef559eaaaaaaac780f3deaab7acf6f55555555).1
private def s297 : State := .scan 29150951571 55803264000 43 3
private def z297 : Certificate := (decode 4096 0x78f1ef0f1e3de0f79ef55555555a4feecf3c1ef1e3cf1e3def5555555555590feec079e3de0f78f1e79eaaaaaaaaaaaaf6fdd9e3c3c79ef3c079e3de0f7aaaaaaaaaaaab1ef3c079e3de3d55555555559e3c079e3deaaaaaaacf03d5555555555555555557cfbb3c78f1e3cf1e3de0f79ef5555555555598feec3cf1ef07bc78f3c78f7bd55555555555556f7eecf3cf01e78f783de3c79e7aaaaaaaaaaaaaaababf760f79ef3c079e3de0f78f1ef5555555555555555617eecf1e1e78f79e1eaaaacf3dbd55555555555555563c079ef3de780f3c7bc1ef7aaaaaaaaaaaaaaaecfdd878f0f3de7bcf01ef55555555555627eecf0f3c7879ef3def55555555560f1e1e7bcf7aaaaaaab3d5555560f3c7879ef3de783d55555555556c7eecf0f3c7879ef3def55555555560f1e1e7bd5555567aaaaab07879e3c3deaaaaaac1ef56f5556783dbd56f55555555).1
private def s298 : State := .power 66706983 116256800 19 1 4
private def z298 : Certificate := (decode 4096 0xf3c7bc79ef55555878f3def5555879e3d67aaaacf55559e3de3deaaab1ef79ef3c079e3de0f7aaaaaaaaaaaab8bf76f78f0f3de7bcf01e78f783def55555555555555555627eec79e7eaaaab0f1eab7d8f58f3de79e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaadcfdd8f0f3de3cf1e1e7bd55555555607eede0f78f7aaab1e3deaac3deab3d5555555583c3c79ef1e7bd555555bc1ef7aacf5555558f1eaaaaaab1e78f7ab7aaaaaab).1
private def s299 : State := .scan 66706983 116256800 13 5
private def z299 : Certificate := (decode 4096 0x1ef79e3def78fbb1ef5a3eec1ef7aacf3dbd5555557bbb33defa3eecf7bc79ef7aaaaebdd878f3cf6f5555879ef7aaab07bcf55678f5bd555555667e0f1eb3d5563eac01eb7aac7aac0f5bd563cf79e3deaab3cf5bd5567bdedeaaac7aadef655555).1
private def s300 : State := .power 81 121 7 6 5
private def z300 : Certificate := (decode 4096 0x7bd9ef3c0f7bd558f5560f561edeaaaaab3d67efeacf7bde79e7bc79eaaaafdf763d7f5557bbb33de7bcf1e3cf63cf1ef5f1fbb07adeaaaaaaaaaad1f767bde3cf1e1e7bd5556a7eecf1e3c3cf78f3c7879eaaaaaaaaab1e7879e7aaab079eab7aaaaaaaaaaaaaebdd8f9fd555983d6f561fd6bf1e7eaab3c7bc79e1e1e7bcf79e0f555555555727eecf1e3de1edeaaaaaaab3c78f556f55560f3dbd56f55558f7d563de3cab2aaaaab).1
private def s301 : State := .power 81 121 7 4 5
private def z301 : Certificate := (decode 4096 0x9fcf7bde7abddd9bde78f1fd555eeeccf79e3de3cf79e3deaaaaaacde3de3de3cf783cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaafc7f7678f0f3cf3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaababf7678f01e78f783de3c79e7aaaaaaaaaaaaaaab3c01e3de0f7aaaaaacf555555555555555555572fbb1ecde78f1ef1e79edeaaaaaaaaaab1e3deb379e3c7aaaaab7aaaaab37afd55567bdef3c7bcf1eaac9f76f3de78f3d5555a3eec1ef3c79eaaaab3c78f3d55583deab1e7aaaaaaaaaaf7766f79ef1e3cf1e3de0f79ef03c0f3de78f7aaaaaaaaaaaaaaaaaaaaaaab11fdd8fd5eeeccfaab).1
private def s302 : State := .power 81 121 7 2 5
private def z302 : Certificate := (decode 4096 0x4ff3e3fd59ef7bcf1e7b1ef555557bbb37bc1feaf7766f79e3ccf7f5557bbb33cde78bfaaacde7bde3cf79ef55555d7bb33327f5559bcf07f565fab30fd58faaaaab).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h0 : s0.Closed :=
  fcheck_sound z0 s0 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h1 : s1.Closed :=
  fcheck_sound z1 s1 [s0] ⟨h0,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h2 : s2.Closed :=
  fcheck_sound z2 s2 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h3 : s3.Closed :=
  fcheck_sound z3 s3 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h4 : s4.Closed :=
  fcheck_sound z4 s4 [s2,s3] ⟨h2,⟨h3,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h5 : s5.Closed :=
  fcheck_sound z5 s5 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h6 : s6.Closed :=
  fcheck_sound z6 s6 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h7 : s7.Closed :=
  fcheck_sound z7 s7 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h8 : s8.Closed :=
  fcheck_sound z8 s8 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h9 : s9.Closed :=
  fcheck_sound z9 s9 [s8] ⟨h8,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h10 : s10.Closed :=
  fcheck_sound z10 s10 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h11 : s11.Closed :=
  fcheck_sound z11 s11 [s10] ⟨h10,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h12 : s12.Closed :=
  fcheck_sound z12 s12 [s7,s9,s11] ⟨h7,⟨h9,⟨h11,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h13 : s13.Closed :=
  fcheck_sound z13 s13 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h14 : s14.Closed :=
  fcheck_sound z14 s14 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h15 : s15.Closed :=
  fcheck_sound z15 s15 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h16 : s16.Closed :=
  fcheck_sound z16 s16 [s15] ⟨h15,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h17 : s17.Closed :=
  fcheck_sound z17 s17 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h18 : s18.Closed :=
  fcheck_sound z18 s18 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h19 : s19.Closed :=
  fcheck_sound z19 s19 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h20 : s20.Closed :=
  fcheck_sound z20 s20 [s18,s19] ⟨h18,⟨h19,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h21 : s21.Closed :=
  fcheck_sound z21 s21 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h22 : s22.Closed :=
  fcheck_sound z22 s22 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h23 : s23.Closed :=
  fcheck_sound z23 s23 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h24 : s24.Closed :=
  fcheck_sound z24 s24 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h25 : s25.Closed :=
  fcheck_sound z25 s25 [s22,s23,s24] ⟨h22,⟨h23,⟨h24,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h26 : s26.Closed :=
  fcheck_sound z26 s26 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h27 : s27.Closed :=
  fcheck_sound z27 s27 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h28 : s28.Closed :=
  fcheck_sound z28 s28 [s27] ⟨h27,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h29 : s29.Closed :=
  fcheck_sound z29 s29 [s28] ⟨h28,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h30 : s30.Closed :=
  fcheck_sound z30 s30 [s25,s26,s29] ⟨h25,⟨h26,⟨h29,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h31 : s31.Closed :=
  fcheck_sound z31 s31 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h32 : s32.Closed :=
  fcheck_sound z32 s32 [s31] ⟨h31,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h33 : s33.Closed :=
  fcheck_sound z33 s33 [s32] ⟨h32,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h34 : s34.Closed :=
  fcheck_sound z34 s34 [s14,s16,s17,s20,s21,s30,s33] ⟨h14,⟨h16,⟨h17,⟨h20,⟨h21,⟨h30,⟨h33,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h35 : s35.Closed :=
  fcheck_sound z35 s35 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h36 : s36.Closed :=
  fcheck_sound z36 s36 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h37 : s37.Closed :=
  fcheck_sound z37 s37 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h38 : s38.Closed :=
  fcheck_sound z38 s38 [s37] ⟨h37,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h39 : s39.Closed :=
  fcheck_sound z39 s39 [s35,s36,s38] ⟨h35,⟨h36,⟨h38,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h40 : s40.Closed :=
  fcheck_sound z40 s40 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h41 : s41.Closed :=
  fcheck_sound z41 s41 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h42 : s42.Closed :=
  fcheck_sound z42 s42 [s40,s41] ⟨h40,⟨h41,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h43 : s43.Closed :=
  fcheck_sound z43 s43 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h44 : s44.Closed :=
  fcheck_sound z44 s44 [s43] ⟨h43,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h45 : s45.Closed :=
  fcheck_sound z45 s45 [s39,s42,s44] ⟨h39,⟨h42,⟨h44,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h46 : s46.Closed :=
  fcheck_sound z46 s46 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h47 : s47.Closed :=
  fcheck_sound z47 s47 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h48 : s48.Closed :=
  fcheck_sound z48 s48 [s46,s47] ⟨h46,⟨h47,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h49 : s49.Closed :=
  fcheck_sound z49 s49 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h50 : s50.Closed :=
  fcheck_sound z50 s50 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h51 : s51.Closed :=
  fcheck_sound z51 s51 [s49,s50] ⟨h49,⟨h50,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h52 : s52.Closed :=
  fcheck_sound z52 s52 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h53 : s53.Closed :=
  fcheck_sound z53 s53 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h54 : s54.Closed :=
  fcheck_sound z54 s54 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h55 : s55.Closed :=
  fcheck_sound z55 s55 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h56 : s56.Closed :=
  fcheck_sound z56 s56 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h57 : s57.Closed :=
  fcheck_sound z57 s57 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h58 : s58.Closed :=
  fcheck_sound z58 s58 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h59 : s59.Closed :=
  fcheck_sound z59 s59 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h60 : s60.Closed :=
  fcheck_sound z60 s60 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h61 : s61.Closed :=
  fcheck_sound z61 s61 [s48,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60] ⟨h48,⟨h51,⟨h52,⟨h53,⟨h54,⟨h55,⟨h56,⟨h57,⟨h58,⟨h59,⟨h60,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h62 : s62.Closed :=
  fcheck_sound z62 s62 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h63 : s63.Closed :=
  fcheck_sound z63 s63 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h64 : s64.Closed :=
  fcheck_sound z64 s64 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h65 : s65.Closed :=
  fcheck_sound z65 s65 [s63,s64] ⟨h63,⟨h64,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h66 : s66.Closed :=
  fcheck_sound z66 s66 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h67 : s67.Closed :=
  fcheck_sound z67 s67 [s66] ⟨h66,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h68 : s68.Closed :=
  fcheck_sound z68 s68 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h69 : s69.Closed :=
  fcheck_sound z69 s69 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h70 : s70.Closed :=
  fcheck_sound z70 s70 [s68,s69] ⟨h68,⟨h69,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h71 : s71.Closed :=
  fcheck_sound z71 s71 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h72 : s72.Closed :=
  fcheck_sound z72 s72 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h73 : s73.Closed :=
  fcheck_sound z73 s73 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h74 : s74.Closed :=
  fcheck_sound z74 s74 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h75 : s75.Closed :=
  fcheck_sound z75 s75 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h76 : s76.Closed :=
  fcheck_sound z76 s76 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h77 : s77.Closed :=
  fcheck_sound z77 s77 [s76] ⟨h76,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h78 : s78.Closed :=
  fcheck_sound z78 s78 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h79 : s79.Closed :=
  fcheck_sound z79 s79 [s70,s71,s72,s73,s74,s75,s77,s78] ⟨h70,⟨h71,⟨h72,⟨h73,⟨h74,⟨h75,⟨h77,⟨h78,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h80 : s80.Closed :=
  fcheck_sound z80 s80 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h81 : s81.Closed :=
  fcheck_sound z81 s81 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h82 : s82.Closed :=
  fcheck_sound z82 s82 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h83 : s83.Closed :=
  fcheck_sound z83 s83 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h84 : s84.Closed :=
  fcheck_sound z84 s84 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h85 : s85.Closed :=
  fcheck_sound z85 s85 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h86 : s86.Closed :=
  fcheck_sound z86 s86 [s80,s81,s82,s83,s84,s85] ⟨h80,⟨h81,⟨h82,⟨h83,⟨h84,⟨h85,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h87 : s87.Closed :=
  fcheck_sound z87 s87 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h88 : s88.Closed :=
  fcheck_sound z88 s88 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h89 : s89.Closed :=
  fcheck_sound z89 s89 [s88] ⟨h88,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h90 : s90.Closed :=
  fcheck_sound z90 s90 [s89] ⟨h89,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h91 : s91.Closed :=
  fcheck_sound z91 s91 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h92 : s92.Closed :=
  fcheck_sound z92 s92 [s86,s87,s90,s91] ⟨h86,⟨h87,⟨h90,⟨h91,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h93 : s93.Closed :=
  fcheck_sound z93 s93 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h94 : s94.Closed :=
  fcheck_sound z94 s94 [s93] ⟨h93,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h95 : s95.Closed :=
  fcheck_sound z95 s95 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h96 : s96.Closed :=
  fcheck_sound z96 s96 [s95] ⟨h95,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h97 : s97.Closed :=
  fcheck_sound z97 s97 [s94,s96] ⟨h94,⟨h96,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h98 : s98.Closed :=
  fcheck_sound z98 s98 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h99 : s99.Closed :=
  fcheck_sound z99 s99 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h100 : s100.Closed :=
  fcheck_sound z100 s100 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h101 : s101.Closed :=
  fcheck_sound z101 s101 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h102 : s102.Closed :=
  fcheck_sound z102 s102 [s101] ⟨h101,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h103 : s103.Closed :=
  fcheck_sound z103 s103 [s98,s99,s100,s102] ⟨h98,⟨h99,⟨h100,⟨h102,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h104 : s104.Closed :=
  fcheck_sound z104 s104 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h105 : s105.Closed :=
  fcheck_sound z105 s105 [s104] ⟨h104,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h106 : s106.Closed :=
  fcheck_sound z106 s106 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h107 : s107.Closed :=
  fcheck_sound z107 s107 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h108 : s108.Closed :=
  fcheck_sound z108 s108 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h109 : s109.Closed :=
  fcheck_sound z109 s109 [s105,s106,s107,s108] ⟨h105,⟨h106,⟨h107,⟨h108,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h110 : s110.Closed :=
  fcheck_sound z110 s110 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h111 : s111.Closed :=
  fcheck_sound z111 s111 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h112 : s112.Closed :=
  fcheck_sound z112 s112 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h113 : s113.Closed :=
  fcheck_sound z113 s113 [s110,s111,s112] ⟨h110,⟨h111,⟨h112,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h114 : s114.Closed :=
  fcheck_sound z114 s114 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h115 : s115.Closed :=
  fcheck_sound z115 s115 [s114] ⟨h114,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h116 : s116.Closed :=
  fcheck_sound z116 s116 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h117 : s117.Closed :=
  fcheck_sound z117 s117 [s116] ⟨h116,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h118 : s118.Closed :=
  fcheck_sound z118 s118 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h119 : s119.Closed :=
  fcheck_sound z119 s119 [s118] ⟨h118,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h120 : s120.Closed :=
  fcheck_sound z120 s120 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h121 : s121.Closed :=
  fcheck_sound z121 s121 [s115,s117,s119,s120] ⟨h115,⟨h117,⟨h119,⟨h120,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h122 : s122.Closed :=
  fcheck_sound z122 s122 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h123 : s123.Closed :=
  fcheck_sound z123 s123 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h124 : s124.Closed :=
  fcheck_sound z124 s124 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h125 : s125.Closed :=
  fcheck_sound z125 s125 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h126 : s126.Closed :=
  fcheck_sound z126 s126 [s124,s125] ⟨h124,⟨h125,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h127 : s127.Closed :=
  fcheck_sound z127 s127 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h128 : s128.Closed :=
  fcheck_sound z128 s128 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h129 : s129.Closed :=
  fcheck_sound z129 s129 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h130 : s130.Closed :=
  fcheck_sound z130 s130 [s129] ⟨h129,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h131 : s131.Closed :=
  fcheck_sound z131 s131 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h132 : s132.Closed :=
  fcheck_sound z132 s132 [s130,s131] ⟨h130,⟨h131,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h133 : s133.Closed :=
  fcheck_sound z133 s133 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h134 : s134.Closed :=
  fcheck_sound z134 s134 [s133] ⟨h133,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h135 : s135.Closed :=
  fcheck_sound z135 s135 [s122,s123,s126,s127,s128,s132,s134] ⟨h122,⟨h123,⟨h126,⟨h127,⟨h128,⟨h132,⟨h134,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h136 : s136.Closed :=
  fcheck_sound z136 s136 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h137 : s137.Closed :=
  fcheck_sound z137 s137 [s136] ⟨h136,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h138 : s138.Closed :=
  fcheck_sound z138 s138 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h139 : s139.Closed :=
  fcheck_sound z139 s139 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h140 : s140.Closed :=
  fcheck_sound z140 s140 [s137,s138,s139] ⟨h137,⟨h138,⟨h139,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h141 : s141.Closed :=
  fcheck_sound z141 s141 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h142 : s142.Closed :=
  fcheck_sound z142 s142 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h143 : s143.Closed :=
  fcheck_sound z143 s143 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h144 : s144.Closed :=
  fcheck_sound z144 s144 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h145 : s145.Closed :=
  fcheck_sound z145 s145 [s142,s143,s144] ⟨h142,⟨h143,⟨h144,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h146 : s146.Closed :=
  fcheck_sound z146 s146 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h147 : s147.Closed :=
  fcheck_sound z147 s147 [s146] ⟨h146,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h148 : s148.Closed :=
  fcheck_sound z148 s148 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h149 : s149.Closed :=
  fcheck_sound z149 s149 [s145,s147,s148] ⟨h145,⟨h147,⟨h148,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h150 : s150.Closed :=
  fcheck_sound z150 s150 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h151 : s151.Closed :=
  fcheck_sound z151 s151 [s150] ⟨h150,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h152 : s152.Closed :=
  fcheck_sound z152 s152 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h153 : s153.Closed :=
  fcheck_sound z153 s153 [s135,s140,s141,s149,s151,s152] ⟨h135,⟨h140,⟨h141,⟨h149,⟨h151,⟨h152,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h154 : s154.Closed :=
  fcheck_sound z154 s154 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h155 : s155.Closed :=
  fcheck_sound z155 s155 [s154] ⟨h154,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h156 : s156.Closed :=
  fcheck_sound z156 s156 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h157 : s157.Closed :=
  fcheck_sound z157 s157 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h158 : s158.Closed :=
  fcheck_sound z158 s158 [s157] ⟨h157,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h159 : s159.Closed :=
  fcheck_sound z159 s159 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h160 : s160.Closed :=
  fcheck_sound z160 s160 [s159] ⟨h159,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h161 : s161.Closed :=
  fcheck_sound z161 s161 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h162 : s162.Closed :=
  fcheck_sound z162 s162 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h163 : s163.Closed :=
  fcheck_sound z163 s163 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h164 : s164.Closed :=
  fcheck_sound z164 s164 [s163] ⟨h163,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h165 : s165.Closed :=
  fcheck_sound z165 s165 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h166 : s166.Closed :=
  fcheck_sound z166 s166 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h167 : s167.Closed :=
  fcheck_sound z167 s167 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h168 : s168.Closed :=
  fcheck_sound z168 s168 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h169 : s169.Closed :=
  fcheck_sound z169 s169 [s165,s166,s167,s168] ⟨h165,⟨h166,⟨h167,⟨h168,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h170 : s170.Closed :=
  fcheck_sound z170 s170 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h171 : s171.Closed :=
  fcheck_sound z171 s171 [s170] ⟨h170,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h172 : s172.Closed :=
  fcheck_sound z172 s172 [s171] ⟨h171,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h173 : s173.Closed :=
  fcheck_sound z173 s173 [s156,s158,s160,s161,s162,s164,s169,s172] ⟨h156,⟨h158,⟨h160,⟨h161,⟨h162,⟨h164,⟨h169,⟨h172,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h174 : s174.Closed :=
  fcheck_sound z174 s174 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h175 : s175.Closed :=
  fcheck_sound z175 s175 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h176 : s176.Closed :=
  fcheck_sound z176 s176 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h177 : s177.Closed :=
  fcheck_sound z177 s177 [s174,s175,s176] ⟨h174,⟨h175,⟨h176,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h178 : s178.Closed :=
  fcheck_sound z178 s178 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h179 : s179.Closed :=
  fcheck_sound z179 s179 [s178] ⟨h178,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h180 : s180.Closed :=
  fcheck_sound z180 s180 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h181 : s181.Closed :=
  fcheck_sound z181 s181 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h182 : s182.Closed :=
  fcheck_sound z182 s182 [s181] ⟨h181,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h183 : s183.Closed :=
  fcheck_sound z183 s183 [s177,s179,s180,s182] ⟨h177,⟨h179,⟨h180,⟨h182,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h184 : s184.Closed :=
  fcheck_sound z184 s184 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h185 : s185.Closed :=
  fcheck_sound z185 s185 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h186 : s186.Closed :=
  fcheck_sound z186 s186 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h187 : s187.Closed :=
  fcheck_sound z187 s187 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h188 : s188.Closed :=
  fcheck_sound z188 s188 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h189 : s189.Closed :=
  fcheck_sound z189 s189 [s186,s187,s188] ⟨h186,⟨h187,⟨h188,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h190 : s190.Closed :=
  fcheck_sound z190 s190 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h191 : s191.Closed :=
  fcheck_sound z191 s191 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h192 : s192.Closed :=
  fcheck_sound z192 s192 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h193 : s193.Closed :=
  fcheck_sound z193 s193 [s190,s191,s192] ⟨h190,⟨h191,⟨h192,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h194 : s194.Closed :=
  fcheck_sound z194 s194 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h195 : s195.Closed :=
  fcheck_sound z195 s195 [s193,s194] ⟨h193,⟨h194,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h196 : s196.Closed :=
  fcheck_sound z196 s196 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h197 : s197.Closed :=
  fcheck_sound z197 s197 [s173,s183,s184,s185,s189,s195,s196] ⟨h173,⟨h183,⟨h184,⟨h185,⟨h189,⟨h195,⟨h196,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h198 : s198.Closed :=
  fcheck_sound z198 s198 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h199 : s199.Closed :=
  fcheck_sound z199 s199 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h200 : s200.Closed :=
  fcheck_sound z200 s200 [s198,s199] ⟨h198,⟨h199,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h201 : s201.Closed :=
  fcheck_sound z201 s201 [s200] ⟨h200,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h202 : s202.Closed :=
  fcheck_sound z202 s202 [s61,s62,s65,s67,s79,s92,s97,s103,s109,s113,s121,s153,s155,s197,s201] ⟨h61,⟨h62,⟨h65,⟨h67,⟨h79,⟨h92,⟨h97,⟨h103,⟨h109,⟨h113,⟨h121,⟨h153,⟨h155,⟨h197,⟨h201,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h203 : s203.Closed :=
  fcheck_sound z203 s203 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h204 : s204.Closed :=
  fcheck_sound z204 s204 [s203] ⟨h203,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h205 : s205.Closed :=
  fcheck_sound z205 s205 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h206 : s206.Closed :=
  fcheck_sound z206 s206 [s205] ⟨h205,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h207 : s207.Closed :=
  fcheck_sound z207 s207 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h208 : s208.Closed :=
  fcheck_sound z208 s208 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h209 : s209.Closed :=
  fcheck_sound z209 s209 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h210 : s210.Closed :=
  fcheck_sound z210 s210 [s209] ⟨h209,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h211 : s211.Closed :=
  fcheck_sound z211 s211 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h212 : s212.Closed :=
  fcheck_sound z212 s212 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h213 : s213.Closed :=
  fcheck_sound z213 s213 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h214 : s214.Closed :=
  fcheck_sound z214 s214 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h215 : s215.Closed :=
  fcheck_sound z215 s215 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h216 : s216.Closed :=
  fcheck_sound z216 s216 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h217 : s217.Closed :=
  fcheck_sound z217 s217 [s214,s215,s216] ⟨h214,⟨h215,⟨h216,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h218 : s218.Closed :=
  fcheck_sound z218 s218 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h219 : s219.Closed :=
  fcheck_sound z219 s219 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h220 : s220.Closed :=
  fcheck_sound z220 s220 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h221 : s221.Closed :=
  fcheck_sound z221 s221 [s220] ⟨h220,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h222 : s222.Closed :=
  fcheck_sound z222 s222 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h223 : s223.Closed :=
  fcheck_sound z223 s223 [s222] ⟨h222,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h224 : s224.Closed :=
  fcheck_sound z224 s224 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h225 : s225.Closed :=
  fcheck_sound z225 s225 [s218,s219,s221,s223,s224] ⟨h218,⟨h219,⟨h221,⟨h223,⟨h224,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h226 : s226.Closed :=
  fcheck_sound z226 s226 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h227 : s227.Closed :=
  fcheck_sound z227 s227 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h228 : s228.Closed :=
  fcheck_sound z228 s228 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h229 : s229.Closed :=
  fcheck_sound z229 s229 [s228] ⟨h228,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h230 : s230.Closed :=
  fcheck_sound z230 s230 [s226,s227,s229] ⟨h226,⟨h227,⟨h229,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h231 : s231.Closed :=
  fcheck_sound z231 s231 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h232 : s232.Closed :=
  fcheck_sound z232 s232 [s231] ⟨h231,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h233 : s233.Closed :=
  fcheck_sound z233 s233 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h234 : s234.Closed :=
  fcheck_sound z234 s234 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h235 : s235.Closed :=
  fcheck_sound z235 s235 [s230,s232,s233,s234] ⟨h230,⟨h232,⟨h233,⟨h234,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h236 : s236.Closed :=
  fcheck_sound z236 s236 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h237 : s237.Closed :=
  fcheck_sound z237 s237 [s236] ⟨h236,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h238 : s238.Closed :=
  fcheck_sound z238 s238 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h239 : s239.Closed :=
  fcheck_sound z239 s239 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h240 : s240.Closed :=
  fcheck_sound z240 s240 [s239] ⟨h239,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h241 : s241.Closed :=
  fcheck_sound z241 s241 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h242 : s242.Closed :=
  fcheck_sound z242 s242 [s241] ⟨h241,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h243 : s243.Closed :=
  fcheck_sound z243 s243 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h244 : s244.Closed :=
  fcheck_sound z244 s244 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h245 : s245.Closed :=
  fcheck_sound z245 s245 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h246 : s246.Closed :=
  fcheck_sound z246 s246 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h247 : s247.Closed :=
  fcheck_sound z247 s247 [s245,s246] ⟨h245,⟨h246,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h248 : s248.Closed :=
  fcheck_sound z248 s248 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h249 : s249.Closed :=
  fcheck_sound z249 s249 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h250 : s250.Closed :=
  fcheck_sound z250 s250 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h251 : s251.Closed :=
  fcheck_sound z251 s251 [s250] ⟨h250,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h252 : s252.Closed :=
  fcheck_sound z252 s252 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h253 : s253.Closed :=
  fcheck_sound z253 s253 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h254 : s254.Closed :=
  fcheck_sound z254 s254 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h255 : s255.Closed :=
  fcheck_sound z255 s255 [s248,s249,s251,s252,s253,s254] ⟨h248,⟨h249,⟨h251,⟨h252,⟨h253,⟨h254,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h256 : s256.Closed :=
  fcheck_sound z256 s256 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h257 : s257.Closed :=
  fcheck_sound z257 s257 [s256] ⟨h256,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h258 : s258.Closed :=
  fcheck_sound z258 s258 [s257] ⟨h257,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h259 : s259.Closed :=
  fcheck_sound z259 s259 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h260 : s260.Closed :=
  fcheck_sound z260 s260 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h261 : s261.Closed :=
  fcheck_sound z261 s261 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h262 : s262.Closed :=
  fcheck_sound z262 s262 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h263 : s263.Closed :=
  fcheck_sound z263 s263 [s259,s260,s261,s262] ⟨h259,⟨h260,⟨h261,⟨h262,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h264 : s264.Closed :=
  fcheck_sound z264 s264 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h265 : s265.Closed :=
  fcheck_sound z265 s265 [s204,s206,s207,s208,s210,s211,s212,s213,s217,s225,s235,s237,s238,s240,s242,s243,s244,s247,s255,s258,s263,s264] ⟨h204,⟨h206,⟨h207,⟨h208,⟨h210,⟨h211,⟨h212,⟨h213,⟨h217,⟨h225,⟨h235,⟨h237,⟨h238,⟨h240,⟨h242,⟨h243,⟨h244,⟨h247,⟨h255,⟨h258,⟨h263,⟨h264,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h266 : s266.Closed :=
  fcheck_sound z266 s266 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h267 : s267.Closed :=
  fcheck_sound z267 s267 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h268 : s268.Closed :=
  fcheck_sound z268 s268 [s266,s267] ⟨h266,⟨h267,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h269 : s269.Closed :=
  fcheck_sound z269 s269 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h270 : s270.Closed :=
  fcheck_sound z270 s270 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h271 : s271.Closed :=
  fcheck_sound z271 s271 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h272 : s272.Closed :=
  fcheck_sound z272 s272 [s269,s270,s271] ⟨h269,⟨h270,⟨h271,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h273 : s273.Closed :=
  fcheck_sound z273 s273 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h274 : s274.Closed :=
  fcheck_sound z274 s274 [s273] ⟨h273,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h275 : s275.Closed :=
  fcheck_sound z275 s275 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h276 : s276.Closed :=
  fcheck_sound z276 s276 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h277 : s277.Closed :=
  fcheck_sound z277 s277 [s274,s275,s276] ⟨h274,⟨h275,⟨h276,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h278 : s278.Closed :=
  fcheck_sound z278 s278 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h279 : s279.Closed :=
  fcheck_sound z279 s279 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h280 : s280.Closed :=
  fcheck_sound z280 s280 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h281 : s281.Closed :=
  fcheck_sound z281 s281 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h282 : s282.Closed :=
  fcheck_sound z282 s282 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h283 : s283.Closed :=
  fcheck_sound z283 s283 [s268,s272,s277,s278,s279,s280,s281,s282] ⟨h268,⟨h272,⟨h277,⟨h278,⟨h279,⟨h280,⟨h281,⟨h282,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h284 : s284.Closed :=
  fcheck_sound z284 s284 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h285 : s285.Closed :=
  fcheck_sound z285 s285 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h286 : s286.Closed :=
  fcheck_sound z286 s286 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h287 : s287.Closed :=
  fcheck_sound z287 s287 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h288 : s288.Closed :=
  fcheck_sound z288 s288 [s287] ⟨h287,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h289 : s289.Closed :=
  fcheck_sound z289 s289 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h290 : s290.Closed :=
  fcheck_sound z290 s290 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h291 : s291.Closed :=
  fcheck_sound z291 s291 [s289,s290] ⟨h289,⟨h290,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h292 : s292.Closed :=
  fcheck_sound z292 s292 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h293 : s293.Closed :=
  fcheck_sound z293 s293 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h294 : s294.Closed :=
  fcheck_sound z294 s294 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h295 : s295.Closed :=
  fcheck_sound z295 s295 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h296 : s296.Closed :=
  fcheck_sound z296 s296 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h297 : s297.Closed :=
  fcheck_sound z297 s297 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h298 : s298.Closed :=
  fcheck_sound z298 s298 [s296,s297] ⟨h296,⟨h297,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h299 : s299.Closed :=
  fcheck_sound z299 s299 [s295,s298] ⟨h295,⟨h298,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h300 : s300.Closed :=
  fcheck_sound z300 s300 [s286,s288,s291,s292,s293,s294,s299] ⟨h286,⟨h288,⟨h291,⟨h292,⟨h293,⟨h294,⟨h299,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h301 : s301.Closed :=
  fcheck_sound z301 s301 [s265,s283,s284,s285,s300] ⟨h265,⟨h283,⟨h284,⟨h285,⟨h300,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h302 : s302.Closed :=
  fcheck_sound z302 s302 [s1,s4,s5,s6,s12,s13,s34,s45,s202,s301] ⟨h1,⟨h4,⟨h5,⟨h6,⟨h12,⟨h13,⟨h34,⟨h45,⟨h202,⟨h301,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem close0 : (State.power 81 121 7 2 5).Closed := h302

end OddWeirdFourEightSevenSquaredFiveCertificateArithmetic

private theorem sameNumbers {oldN : List (ℕ×ℕ) → ℕ}
    (step : ∀ x xs, oldN (x::xs) = x.1^x.2*oldN xs) (empty : oldN [] = 1)
    (xs : List (ℕ×ℕ)) : oldN xs = OddWeirdFourEightSevenSquaredFiveCertificateCoordinates.number xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih => rw [step,OddWeirdFourEightSevenSquaredFiveCertificateCoordinates.number_cons,ih]

private theorem sameDivisorSums {oldS : List (ℕ×ℕ) → ℕ}
    (appendEq : ∀ xs ys, oldS (xs++ys) = oldS xs * oldS ys) (empty : oldS [] = 1)
    (one : ∀ x, oldS [x] = OddWeirdFourEightSevenSquaredFiveCertificateCoordinates.divisorSum [x])
    (xs : List (ℕ×ℕ)) : oldS xs = OddWeirdFourEightSevenSquaredFiveCertificateCoordinates.divisorSum xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih =>
    calc
      oldS (x::xs) = oldS [x]*oldS xs := appendEq [x] xs
      _ = OddWeirdFourEightSevenSquaredFiveCertificateCoordinates.divisorSum [x] *
          OddWeirdFourEightSevenSquaredFiveCertificateCoordinates.divisorSum xs := by rw [one,ih]
      _ = _ := (OddWeirdFourEightSevenSquaredFiveCertificateCoordinates.divisorSum_append [x] xs).symm

private theorem sameTerminalSums {oldS : ℕ → ℕ → ℕ}
    (step : ∀ p e, oldS p (e+1) = p*oldS p e+1) (empty : ∀ p, oldS p 0 = 1)
    (p e : ℕ) : oldS p e = OddWeirdFourEightSevenSquaredFiveCertificateTerminal.powerSum p e := by
  induction e with
  | zero => exact empty p
  | succ e ih => rw [step,OddWeirdFourEightSevenSquaredFiveCertificateTerminal.powerSum_succ_mul,ih]

private theorem transport (h : (OddWeirdFourEightSevenSquaredFiveCertificateArithmetic.State.power 81 121 7 2 5).Closed) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  change OddWeirdFourEightSevenSquaredFiveCertificateArithmetic.Power 81 121 7 2 5 at h
  intro a aLower
  have run := h a aLower
  intro xs hlen q e hexp fits candidate
  have localFits : OddWeirdFourEightSevenSquaredFiveCertificateCoordinates.TailFits (7 + 2) (xs ++ [(q,e)]) := by
    generalize hp : ((7 + 2):ℕ) = p at fits ⊢
    generalize ht : xs ++ [(q,e)] = factors at fits ⊢
    clear hp ht
    induction factors generalizing p with
    | nil => trivial
    | cons head rest ih =>
      rcases head with ⟨r,k⟩
      rcases fits with ⟨lower,large,prime,odd,pos,tail⟩
      exact ⟨lower,large,prime,odd,pos,ih _ tail⟩
  have numberEq := sameNumbers OddWeirdFourSevenSplitCoordinates.number_cons (by rfl) xs
  have coordinateSumEq (p a : ℕ) := (OddWeirdFourSevenSplitCoordinates.powerSum_eq_sum p a).trans
    (OddWeirdFourEightSevenSquaredFiveCertificateCoordinates.powerSum_eq_sum p a).symm
  have divisorEq := sameDivisorSums OddWeirdFourSevenSplitCoordinates.divisorSum_append (by rfl) (by
    rintro ⟨p,a⟩
    exact congrArg (fun s : ℕ => s*1) (coordinateSumEq p a)) xs
  have terminalEq := sameTerminalSums OddWeirdFourSevenSplitTerminal.powerSum_succ_mul (by intro p; rfl) q e
  have sum_3_4 : OddWeirdFourEightSevenSquaredFiveCertificateCoordinates.powerSum 3 4 = 121 := by decide +kernel
  obtain ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩ := candidate
  simp only [numberEq,divisorEq,terminalEq,coordinateSumEq,sum_3_4,
    (by decide : (3:ℕ)^4=81)]
    at noSubset lo deficient primeEq size positive small
  exact run xs hlen q e hexp localFits ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  exact transport OddWeirdFourEightSevenSquaredFiveCertificateArithmetic.close0
