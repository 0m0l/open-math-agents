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

namespace OddWeirdFourEightNineFiveCertificateCoordinates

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


end OddWeirdFourEightNineFiveCertificateCoordinates

namespace OddWeirdFourEightNineFiveCertificateCoordinates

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

end OddWeirdFourEightNineFiveCertificateCoordinates


/-
Tail bounds of the search calculus used by the certificate checker.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

Adapted from the verified Core module of the original search (itself extending H4,
PR #149992). This file uses it for `Search (3^4*7^1) (powerSum 3 4*powerSum 7 1) 9 5`.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdFourEightNineFiveCertificateCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdFourEightNineFiveCertificateCoordinates

namespace OddWeirdFourEightNineFiveCertificateCoordinates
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

end OddWeirdFourEightNineFiveCertificateCoordinates

namespace OddWeirdFourEightNineFiveCertificateCoordinates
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

end OddWeirdFourEightNineFiveCertificateCoordinates






namespace OddWeirdFourEightNineFiveCertificateIntervals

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


end OddWeirdFourEightNineFiveCertificateIntervals

namespace OddWeirdFourEightNineFiveCertificateResidues

open OddWeirdFourEightNineFiveCertificateIntervals Finset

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

end OddWeirdFourEightNineFiveCertificateResidues


namespace OddWeirdFourEightNineFiveCertificateTerminal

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

end OddWeirdFourEightNineFiveCertificateTerminal

namespace OddWeirdFourEightNineFiveCertificateArithmetic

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

end OddWeirdFourEightNineFiveCertificateArithmetic

namespace OddWeirdFourEightNineFiveCertificateFloors

open OddWeirdFourEightNineFiveCertificateCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdFourEightNineFiveCertificateArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdFourEightNineFiveCertificateArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdFourEightNineFiveCertificateFloors

namespace OddWeirdFourEightNineFiveCertificateFloors

open OddWeirdFourEightNineFiveCertificateCoordinates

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

end OddWeirdFourEightNineFiveCertificateFloors

namespace OddWeirdFourEightNineFiveCertificateFloors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdFourEightNineFiveCertificateArithmetic.primeTest p = true := by
  change (if OddWeirdFourEightNineFiveCertificateArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdFourEightNineFiveCertificateArithmetic.primeTest p = true
  by_cases test : OddWeirdFourEightNineFiveCertificateArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdFourEightNineFiveCertificateArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdFourEightNineFiveCertificateArithmetic.primeTest_true]
  · exact OddWeirdFourEightNineFiveCertificateArithmetic.primeTest_true p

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

end OddWeirdFourEightNineFiveCertificateFloors

namespace OddWeirdFourEightNineFiveCertificateArithmetic

open OddWeirdFourEightNineFiveCertificateCoordinates OddWeirdFourEightNineFiveCertificateFloors Finset

private def Candidate (b s q e : ℕ) : Prop :=
  (¬ ∃ S⊆b.divisors,∑ d∈S,d = s*OddWeirdFourEightNineFiveCertificateTerminal.powerSum q e-2*(b*q^e)) ∧
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdFourEightNineFiveCertificateTerminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdFourEightNineFiveCertificateTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdFourEightNineFiveCertificateTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdFourEightNineFiveCertificateTerminal.powerSum q e := by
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

private theorem close_common {a b n s p r : ℕ} (check : OddWeirdFourEightNineFiveCertificateResidues.closed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*OddWeirdFourEightNineFiveCertificateTerminal.powerSum q e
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
  exact candidate.1 (OddWeirdFourEightNineFiveCertificateResidues.closed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

private theorem close_gcd {n s p r : ℕ} (check : OddWeirdFourEightNineFiveCertificateResidues.closed n s=true) : Search n s p r :=
  close_common check (dvd_refl _) (dvd_refl _)

private theorem close_power_gcd {n s p e r : ℕ} (check : OddWeirdFourEightNineFiveCertificateResidues.closed n s=true) : Power n s p e r := by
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
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdFourEightNineFiveCertificateTerminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdFourEightNineFiveCertificateTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdFourEightNineFiveCertificateTerminal.checkTerminal_sound check current.2.1 current.2.2.1.le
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
  OddWeirdFourEightNineFiveCertificateResidues.closed n s || OddWeirdFourEightNineFiveCertificateTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdFourEightNineFiveCertificateTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdFourEightNineFiveCertificateTerminal.lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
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
      OddWeirdFourEightNineFiveCertificateResidues.closed n s || decide (10^21 ≤ n*cachedMinimum p (r+1)) || decide (2*n ≤ s) ||
      decide (1<p ∧ s*cachedNumerator p (r+1) ≤ 2*n*cachedDenominator p (r+1))
  | .power n s p e r =>
      OddWeirdFourEightNineFiveCertificateResidues.closed n s || decide (0<p ∧ 10^21 ≤ (n*p^e)*cachedMinimum (p+2) (r+1)) ||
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

end OddWeirdFourEightNineFiveCertificateArithmetic


namespace OddWeirdFourEightNineFiveCertificateArithmetic

open OddWeirdFourEightNineFiveCertificateCoordinates OddWeirdFourEightNineFiveCertificateFloors ArithmeticFunction Finset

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
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdFourEightNineFiveCertificateTerminal.powerSum q e := by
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
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdFourEightNineFiveCertificateTerminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdFourEightNineFiveCertificateTerminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  apply branches _ slotsLo slotsHi allowedHere ys rfl q e repeatPower fits
  simpa only [num,sumB] using candidate

end OddWeirdFourEightNineFiveCertificateArithmetic

namespace OddWeirdFourEightNineFiveCertificateArithmetic
open OddWeirdFourEightNineFiveCertificateCoordinates
open OddWeirdFourEightNineFiveCertificateFloors OddWeirdFourEightNineFiveCertificateResidues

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
  OddWeirdFourEightNineFiveCertificateTerminal.checkTerminal (10^21) n s p || (fclosed n s || !(primeFast (OddWeirdFourEightNineFiveCertificateTerminal.lastPrime n s)))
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
  let total := sigma*OddWeirdFourEightNineFiveCertificateTerminal.powerSum q e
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


private def s0 : State := .scan 378189 696960 31 3
private def z0 : Certificate := (decode 4096 0x78f3c79eaaba7dd8f3cf5566f3d67aaaac79ef3c7aaaccf667acf7aaaab31e78f7aaba7dd9e3cf555d3eecde78f1ef555564fbb3def59bcf7aacdef667bd59eaaab1ef667bd59e555).1
private def s1 : State := .power 10967481 20235072 31 1 2
private def z1 : Certificate := (decode 4096 0xf0f1e3deaaad9f7679edeaaac78f3c7bd55598f3d567acf7aaaab03c7bd557cfbb378f1ef7aaaad9f767bcf1e7aaaacc79eab33d679bd5555878f1ef5556cfbb78f1ef5556cfbb33c78f55574fbb1e79eaacde78f55599ecf59eb3deacf7b7aaaab).1
private def s2 : State := .power 13041 23232 29 2 3
private def z2 : Certificate := (decode 4096 0x3de3de3c7bd555b3eecf3dbd5558f3c79eaaba7dd8f3cf55667b3d67aaaac7bd55bc79e3cf55bd5559878f1ef5556cfbb33c79eaaba7dd9ef3c7aaaccf667acf7aaaab1ef6f556f8f3deaccf59eaab).1
private def s3 : State := .scan 299943 535304 29 4
private def z3 : Certificate := (decode 4096 0xf78f1e3deaabe7dd9e3cf55bd55583d6f5566f1e78f1ef555bd555983c7bc7bd55558beecc78f7bd555f3eecf3c79eaaba7dd98f3d56678f55679bd555583d667bdeb37bd567aaacc3d58f5663ccf5bd56f5).1
private def s4 : State := .power 6898689 12312960 29 1 3
private def z4 : Certificate := (decode 4096 0x1ef1e3c7bd557cfbb3c79eab7aaab1e7adeaade3de3de3cf7aaaaae5f7678f1ef555bd5558f1e3def5557cfbb0f1ef5574fbb31e7aacf1eaacf7aaaab1e3d9bd5bd55bc79e3cf55bd55598f1e3deaabe7dd9bc78f7bd5556cfbb3de78f55598f3d5667bd59ef555563cf37ab7aab).1
private def s5 : State := .power 567 968 23 3 4
private def z5 : Certificate := (decode 4096 0x3c7adeaacc7bc78f1ef555f3eecf1e7aacf55558f3d6f556f1e3c7bd557cfbb3c79eab7aaab1ef1e3def5555b3eecf79e7aab31e7aacf59eaaab1e7bd5bd55bc7ab1ef55bd558fbc7bd563dedeab7aab).1
private def s6 : State := .scan 567 968 23 5
private def z6 : Certificate := (decode 4096 0x3f97eac3f7dbc7ab7b1e6f6f558f33d6f55bd558f7b79655).1
private def s7 : State := .power 10773 19360 31 1 3
private def z7 : Certificate := (decode 4096 0xf1e1edeb37aaac79e7b3d6f59bdecaaac1e3cf559eaacccc7bd667b7b7b7acdef6f655563cf1e7aacf3d567aab3333def6f59bdedecf5bd66f2aab).1
private def s8 : State := .power 312417 580800 31 2 2
private def z8 : Certificate := (decode 4096 0x3c7879ef1e7bd55557efbb33c79ef1e7bd5555576fbb7bc79ef1ef5555566fbb1e3de3cf7bd55555cbeede3de3cf7aaaaae5f763c7aaaaaaac79e79ef1e7bd55557efbb33c79ef1eaaaaedf76f1e7bc79ef555555dbeedef1e7bc79eaaaaab37dd8f1ef1ef5555cbeede3de3cf7bd55555cbeede3de3cf7bd55555cbeec78f555555583deba3f766661e7bd57efbb33cf78f3cf555557efbb33f6fbb78f3de3cf7aaaaaaedf766f78f3de3cf7aaaaaab37dd9ef1ef1e7bcf555555cbeecc78f7aaaaaaab).1
private def s9 : State := .scan 312417 580800 31 3
private def z9 : Certificate := (decode 4096 0x7c7bc79e3c3cf79ef7aaaaaaaaabc3f766667bc79ef1e7bd5555576fbb378f3de3cf1eaaaaaabb7dd99ecf78f3de3deaaaaabd7dd9ef1e7bc79eaaaaaaf5f767bc79ef1e7bd5555557afbb1ef1e7bc79ef55555556afbb3cf1ef1e7aaaaac5f7678f78f3deaaaaac5f763c7bc79ef7aaaaaaac7bd9998f55555558f3c78f7aaacf1ef5559e7adeaab3333cf6f67ab33dbd9eb3deacf7b7aacdef67acf5bd555).1
private def s10 : State := .power 9060093 16862560 31 2 2
private def z10 : Certificate := (decode 4096 0x1e3cf0f3de3cf7aaaaab77dd83de3cf78f7aaaaaab57dd8f3d5555558f0f78f3c787bd5555555c1fbb31e7bc79ef55555fbeec79ef1e7bd55555bbeec3de3cf78f7aaaaaaf5f763de3cf78f7aaaaaab57dd81ef1ef555598f55555558f3cf78f3c7879ef3deaaaaaaaaab83f7663cf78f7aaaafdf7679ef1e7bd55557efbb1e7bc79e7aaaaaaddf761ef1e7bd5557afbb3de3cf78f7aaaaaaf5f763de3cf78f7aaaaaab57dd8f1eaaaaaab).1
private def s11 : State := .scan 9060093 16862560 31 3
private def z11 : Certificate := (decode 4096 0x1f0f3dead8fdd999879ef7aabf7dd99e7bc79e3c3cf555555555fbeeccf1ef55dbeede3cf78f3deaaaaabb7ddbc79ef1e79eaaaaaaedf76f78f3de3cf7aaaaaab37dd9e3de3cf7bd55556afbb1ef1e7bcf555556afbb78f78f3de3d555555cbeec78f7bd5598f7aaaaaaab079e3c7bd555b3eec3d6f55599983cf559eacc79eab3cf559e3d559ef6f5599ecf59ef567bdbd5bd555).1
private def s12 : State := .scan 262742697 489033600 31 3
private def z12 : Certificate := (decode 4096 0x78f3c3cf78f3deaaaaaddf760f78f3de3deaaaaaad5f763cf55555563c3de3cf1e1ef5555555707eecde3cf78f3deaaaaaddf761ef1e7bc7bd555557afbb31e3d55555563cf3cf78f3c787bd55555555fbeeccf1e7bc7bd555576fbb78f3de3cf7aaaaaaedf76f78f3de3cf5555559beec1ef1e7bdeaaaab57dd8f78f3def55555abeede3de3cf79eaaaaab97dd8f1eaaaaaab1e78f3d5678f5567bd5667b3d67bd5bd555).1
private def s13 : State := .power 247779 464640 43 1 2
private def z13 : Certificate := (decode 4096 0x7b3cf1ef1ef555562fbb1eaacf78f78f3deaaaab97dd9e3de3cf555558beec7bd5567bc7bc79ef7aaaaab97dd98f3d5559e78f78f7aaaab17dd9e3de3cf555558beecf1ef1e7bd555558beec78f78f555558f7b3331eaaab).1
private def s14 : State := .scan 247779 464640 41 3
private def z14 : Certificate := (decode 4096 0x1ef78f3de3cf7aaaaaaedf7678f78f3def55555abeec79eaaab378f3de3cf7aaaaab77dd8f3de3cf3d555556efbb78f3de3cf1eaaaaaabb7dd9e3de3cf78f555555abeec7bc79ef1ef5555556afbb1ef1e7bc7aaaaaad5f763c7bd555566f9ef67ac799bd56f55).1
private def s15 : State := .scan 7681149 14868480 47 2
private def z15 : Certificate := (decode 4096 0x7879ef3de780f3c7bc3d5555555555555667eede1e7bcf79e03cf1ef0f555555555555557a7eecf0f3de7bcf01e78f79eaaaaaaaaaaaaab53f763de3cf1e1e7bcf7bd555555555e1fbb333079ef1e7bd55557efbb3cf78f3cf555557efbb3cf78f3c7aaaaaafdf763cf78f3c7aaaaaab77dd879ef1e7bd55555663cf78f3c7aaaaaaacc1ef1ef55567bc79eaaab33de3cf3d555563c7aacde3cf55599ecf58f563deab3d5555555).1
private def s16 : State := .power 247779 464640 31 3 2
private def z16 : Certificate := (decode 4096 0x78f3de079e3de0f78f1e78f1ef07bcf7bd55555555555555555555737eecf3cf79ef3c079e3de0f7bd55555555555555b9fbb1e0f7bd5c1fbb79ef1e78f0f3deaaaaaaaab03f7679ef5607eecc79ef1ef55567bc7bd567aaaaaaaaaaab1e78f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaabe1fdd9bc79e3de0f78f1e78f1ef07bcf781ef5555555555555555555555677eec0f3c7bc1ef1e3cf1e3de0f79ef3d555555555555555555555cdfbb3cf79ef3c079e3de0f78f1ef5555555555555555617eecf3de7bcf01e78f783de7aaaaaaaaaaaaaaadcfdd8f1e7bc79e3c3cf79ef5555555555c1fbb79ef1e78f0f3def555555555607eedef3de3cf1e1ef5555555581fbb31e7bc79eaaab1e3deaacc3deab1e7aab1eaaaaaaaaaaab).1
private def s17 : State := .power 247779 464640 31 1 2
private def z17 : Certificate := (decode 4096 0x1f8f3c3de3c79e3c7bc1ef3de0781e7bcf1ef07bd555555555555555555555555555b0feecde3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaaab3bf76603cf1ef07bc78f3c78f783de7bcf55555555555555555555558dfbb3cf79ef3c079e3de0f78f1e7aaaaaaaaaaaaaaaaac2fdd98f1e7bc79e3c3cf7bd55555555707eecde0f78f3deaaaaccf78f3deaaaacf78f3d55661ef5598f3deaab1ef55555555555563def3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f0f555555555555555555555555555555555555556f3fbb3333cf3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaabbbf76679e3de0f78f1e78f1ef07bcf781e7aaaaaaaaaaaaaaaaaaaaaabbbf766f79e03cf1ef07bc78f3c78f7bd555555555555555555d5fbb79e03cf1ef07bc78f3c78f7bd555555555555555555d5fbb79e03cf1ef07bc78f3c78f79eaaaaaaaaaaaaaaaaaababf76f3de780f3c7bc1ef1e3cf1ef555555555555555555a5fbb3eaaab).1
private def s18 : State := .scan 7185591 13939200 53 2
private def z18 : Certificate := (decode 4096 0xf3c3cf79ef3c079e3deaaaaaaaaaaaab53f76666079e3c3cf79ef7aaaaaaaaac8fdd98f3c7879ef3de7aaaaaaaaab23f7667bc79e3c3cf79ef555555555687eedef1e78f0f3de7bdeaaaaaaaaab43f766f78f3c7879ef3de7aaaaaaaaaab43f760f78f3c787bd555555567bc79e3c3cf55555555667bc79e3d555558f1e7bd5559bc79e3d55559879ef5558f3cf555663cf3d55587b3d667bd59e6f55555555).1
private def s19 : State := .scan 208382139 404701440 47 2
private def z19 : Certificate := (decode 4096 0x1ef3c7bc1ef1e3cf1e3de0f79ef03c0f555555555555555555555555bdfbb79e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaaadefdd879e3de0f78f1e78f1ef07bcf781ef55555555555555555555555edfbb1e3cf1e1e7bcf79e03deaaaaaaaaaaabe3f7678f0f3de7bcf01e7aaaaaaaaaaaabe3f7678f0f3de7bcf03d55555555557c7eedef3c7879ef3de783d55555555556c7eede78f0f3de7bcf03d55555555555b1fbb3cf1e1e7bcf79e07aaaaaaaaaaaae8fdd8f3de3cf1e1e7aaaaaaab30f3deaab1e79eaaac79e3d55560f7ab33c7aab3cf5555555555).1
private def s20 : State := .power 247779 464640 29 3 2
private def z20 : Certificate := (decode 4096 0xf3cf78f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab71fdd9e1e78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaaabdbf763c3d9e3c3cf79ef3c07bd555555555557c7eecf7b63f7679e3c3cf79ef3c3d5555555555747eec79ef1e78f0f3de7bd55555555558f66f1e7bd5563cf7ab7aaaaaaaaaaab07dd9e783cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad57f766f1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def55555555555555555555555555555556e3fbb3cf1ef07bc78f3c78f783de7bc0f03d55555555555555555555555fdfbb31e3de3c3cf79ef3c07bd5555555555589fbb379e78f0f3de7bcf07aaaaaaaaaaaba3f763cf78f3c7879ef3def555555555559ef1e78f0f7aaaaaaacde3cf3d5558f3cf559ef55555555555560fbb).1
private def s21 : State := .power 247779 464640 29 1 2
private def z21 : Certificate := (decode 4096 0x2fcf3c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae57f766f3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c07bd555555555555555555555555555555555594feecf1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01ef5555555555555555555555555555555555653fbb78f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaec7f763f55583eec781e3c1ef3c7878f1ef555555555555555fc7fbb3333de3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba9fdd99e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf5555555555555555555555555555555555594feecde1ef1e3cf1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaaaaaaad87f761ef1e3cf1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaaaaaaad87f7663de0f78f1e78f1ef07bcf781e079ef3c7aaaaaaaaaaaaaaaaaaaaaaaaaab81fdd9e780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb33c079e3de0f78f1e78f1ef3d555555555555555555b5fbb31f55555f7bb).1
private def s22 : State := .scan 5698917 10706080 41 3
private def z22 : Certificate := (decode 4096 0x79ef1ef555607eecf1e3def55555663de3d55c1fbb379ef1e78f0f3def555555555607eecf78f3de3cf7aaaaaaedf7663c7bc79ef7aaaaab31ef66f5555598f1e7aaab0f78f7aaaf5f7661eccf555663eafbb31ef1e7bc7bd555555abeecc78f7bd5598f7aaaab07ab31ef66f5598f555).1
private def s23 : State := .power 5698917 10706080 31 1 2
private def z23 : Certificate := (decode 4096 0x3cf3de78f1ef07bc79e3c3deaaaaaaab3c3cf7aaadeaaaaaaaaab07dd9e7bcf78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaac47f7678f0f7b63f766f1e7bc79e3c3deaaaaaaab1ecde3cf7aaadeaaaaaaaaab07dd98f3de78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555584feecdef783de3c79e3c7bc1ef3de0781e7bcf1ef55555555555555555555555555e0feecde78f783de3c79e3c7bc1ef3de0781ef5555555555555555555555556f7eecf7bcf01e78f783de3c79e3d555555555555555595fbb31e3c3cf79ef3c079e3d555555555555727eecc7bc79e3c3cf79ef3d555555555787eecde0f78f3deaaaaccf78f3c7aaaaab3de3cf3d555661ef5598f3deaab1eaaaaaaaaaaab).1
private def s24 : State := .power 5698917 10706080 29 2 2
private def z24 : Certificate := (decode 4096 0x1ef3de78f1e7879ef3de783d55555555e9fbb0f3c7879ef3de787aaaaaaaaaab63f767879e3c3cf79ef7aaaaaaaaab1e7aaaaaaaaaaab87dd9bcf7bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaab34ff766f1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf3d55555555555555555555555555555555555555555555559afeecf3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab89fdd98f03cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaab9bf7663cf3de7bcf01e78f783def555555555555556e7eecdef0f3de7bcf01e78f787aaaaaaaaaaaaaabd3f763cf1e78f0f3de7bdeaaaaaaaab23f766f1e78f0f3de7bdeaaaaaaaaac79e3d55555555555570fbb).1
private def s25 : State := .scan 131075091 246259200 41 3
private def z25 : Certificate := (decode 4096 0x1e7bc79e3c3deaaaaaab43f76f3de3cf1e1e7bd55555555607eec78f3de3cf7aaaaaaedf76f1e7bc7bd555576fbb1e1edef5bdedeaaaaacc1ef1e7bc7bd555557afbb1e7aaab0f78f3de3deaaaaabd7dd98f1eaaab07bc79ef1ef5555556afbb1ef1e7bc7bd555555abeec7bc79ef1ef5555556afbb1e3deaaaac1eac7bd563cf556f55).1
private def s26 : State := .scan 4063327821 7880294400 37 2
private def z26 : Certificate := (decode 4096 0x79e78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555713fbb37bc1ef1e3cf1e3de0f79ef03c0f3de78f7bd5555555555555555555555555643fbb3c7bc1ef1e3cf1e3de0f79ef03c0f7aaaaaaaaaaaaaaaaaaaaaaaafefdd9ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaeafddbcf79e03cf1ef07bc78f3c7aaaaaaaaaaaaaaaaab4bf763c3def0fddbc79e3c3cf79ef7aaaaaaaaabc3f76f1e78f0f3de7bdeaaaaaaaaaf0fddbdef1e78f0f3de7bd555555555a1fbb31e7bc79e7aaaaacf78f3deaaacde3deab1e7aab1ef6f55555555555).1
private def s27 : State := .power 131075091 246259200 29 1 2
private def z27 : Certificate := (decode 4096 0x7bcf79e3c79e1e7bcf79e03cf1ef5555555555557a7eec3cf1e1e7bcf79e0f55555555555b1fbb3c3cf1e1e7bcf7bd55555555583c7879ef5555559eaaaaaaaaaaae1f76f3def3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e787bd55555555555555555555555555555555555555555555556ebfbb3de3cf1e3de0f79ef03c0f3de78f783c78f1ef1ef555555555555555555555555555555763fbb1e1e7bd5f9fbb3cf79ef3c079e3de0f7bd55555555555555b9fbb07bd5667eede1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f763c1ef5647eecc3deab1e78f0f3de7bdeaaaaaaaaac79e3c3cf7aaaaaacf5555555555570fbb3cf1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf0f555555555555555555555555555555555555555555555555555555577bfbb379ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf3d555555555555555555555555555555555557d3fbb3c1ef1e3cf1e3de0f79ef03c0f3de78f787aaaaaaaaaaaaaaaaaaaaaaaaaaae87f7663c79e1e7bcf79e03cf1ef5555555555555a9fbb379e3c3cf79ef3c079eaaaaaaaaaaaaf8fdd8f78f3c7879ef3de7aaaaaaaaaaf0fdd9ef1e78f0f3de7bd5555555559bc79e3c3cf55555558f3cf559ef55555555555560fbb).1
private def s28 : State := .power 3014727093 5663980960 31 1 2
private def z28 : Certificate := (decode 4096 0xf3cf79ef1e3cf7aaaaab11fdd803cf1ef07bc78f5555555555558dfbb1e0f3c7879ef3de783d55555555555d1fbb783de3cf1e1e7bd5555555567879ef55587b7aaaaaaaaaaab07dd8f3def1eac87f7678f783de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaaaaaafefdd8f3c079e7aaaaaababf76f3de780f3c7bc1ef1e3cf3d5555555555555555697eec0f0f3de7bcf07aaaaaaaaab93f7661e3cf1e1e7bcf7aaaaaaaaaf0fddbc79e3c3cf79ef555555555e1fbb3de3cf1e1e7bcf7aaaaaaaaab43f7663cf78f3deaaaac78f3deaaade3deaac3deab1ef558f7aaaaaaaaaaaab).1
private def s29 : State := .power 3014727093 5663980960 29 1 2
private def z29 : Certificate := (decode 4096 0x3de7bc78f3deaabb1fdd8f079ef3de780f3c7bc1ef7aaaaaaaaaaaaaab73f767879ef3de780f3c7bc7aaaaaaaaaaaaaaf4fdd8f079e3c3cf79ef7aaaaaaaaac8fdd879e3c3cf79ef7aaaaaaaaab078f0f3deaaaaab3cf55555555555570fbb3cf79ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf3d555555555555555555555555555555555557d3fbb1ec7bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaab81fdd8f07879ef3def555555a9fbb1e1e7bcf79e03cf3d555555555555c9fbb3c7879ef3deaaaaaac4fdd9e3c3cf79ef3c07bd555555555557c7eec7bc79e3c3cf79ef7aaaaaaaaabc3f763c79e3c3deaaaaaab30f3deaab1e78f0f7aaaaaab1e7bd59ef55555555555560fbb).1
private def s30 : State := .power 10773 19360 23 3 3
private def z30 : Certificate := (decode 4096 0x3cf6f55664fe3f8f0f3de3cf1e1e7bd55555555607eec78f3de3deaaaabb7dd8f0f6f7aaaaab307bc79ef1ef555555ebeec79eaaac1ef1e7bc7bd555555abeec7bc79ef1ef5555556afbb03deab31eaaab07ab1ef55bd55555597ef3cf7bdee47f7600f3c7bd55555637eec783cf1e1e7bcf79e0f55555555555747eede0f78f3c7879ef5555555559e1e7bd5561edeaaaaaaaaaaac1f7679ef3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaab11fdd8fedfbb31e1e78f0f7aaaaad8fdd9bc79ef1e78f0f3deaaaaaaaab1e3deaacde3cf7aaac7bdbd5555555555583eec3f563cfaaaab).1
private def s31 : State := .scan 10773 19360 23 4
private def z31 : Certificate := (decode 4096 0xcff13fce3fc1e7bd89fbb3c78f0f3def5556f55555566660ff555566febf8f3cf6f78f3c7879ef3deaaaaaaaaad0fdd9e3cf78f3deaaaaaddf763c7bc7bd55bdeaaaaaacccd3faaaab1ef1e79ef1e7bc7bd555559beedeaaadeb78f3c3cf78f3deaaaaaddf760f78f3de3deaaaaaad5f763cf55555563c3cf78f3c787bd55555555fbeeccf1e7bc79ef555555dbeedef1e7bc7bd555559beec1ef1e7bdeaaaab57ddbc7bc79ef7aaaaab97dd81ef5598f55555558f079eab3d599ecf5bd55563fbbf67edf1e5555).1
private def s32 : State := .power 204687 368808 31 1 3
private def z32 : Certificate := (decode 4096 0x3c79e7b7aaab1e0f3d567ab379eb7aaab1e7bcf1eaacf7aacde7bd5bd55583c78f7aaac3d6f55599987b7acc79eab3c7aab3d67bdbd566f3d67bd59eb7aaab).1
private def s33 : State := .scan 5935923 11064240 31 3
private def z33 : Certificate := (decode 4096 0xf1e78f78f3c7879ef55555555707eecf1e7aaaaaab1e1e78f0f3de7bdeaaaaaaaae8fdd9bcf78f3c7879ef55555555707eec1e7bc79ef555556efbb31e1ecdeaaaaaaacc7bc3cf79ef55555e9fbb3331ef1e7bd555a1fbb37bc79e3c3cf79ef7aaaaaaaaaad0fdd99e7bc7bd55581fbb79ef1e78f0f7aaaaaaaac0fdd99e7bc79e3d555557efbb3def1e7bc79eaaaaab37dd987b3331ef7acdeaaaaaaac1e3c7bc7bd55558beedeab333078f7aaadeb31e3deaab33c79eaaacf1eacdeab379ef5667bd9bd5bd555).1
private def s34 : State := .power 172141767 321231768 31 1 2
private def z34 : Certificate := (decode 4096 0x1e3cf0f3c7879ef3def55555555591fbb0f3de3cf1e1ef555555557efbb1e1e3deaadeaaaaaaac783c3cf79ef3c3d55555555727eecde3cf1e1e7bcf7bd55555555647eec79ef1e78f0f7aaaaaaaac0fdd98f0f1e7bd5559bd55555558f3de78f0f3de7bcf07aaaaaaaaaaad8fdd99ef1e78f0f7aaaaaaad0fddbde3cf1e1e7bcf7aaaaaaaaab43f767bc79e3c3cf7bd55555555707eec1e7bc7bd5555bbeec79ef1e7bd55555bbeede3cf78f3cf55555576fbb1e1ededef5bcdeaaaaaaab).1
private def s35 : State := .power 204687 368808 29 2 3
private def z35 : Certificate := (decode 4096 0x7bc79e3de3cf1e1e7bcf7aaaaaaaaaae0fdd8f1e7bc79ef555555dbeec787b7aaaaaaab1e78f5bd5556f1e3cf1e1e7bcf79e0f55555555555b1fbb379ef1e78f0f3de7bd555555555707eec1e7bc79ef555556efbb31e1ecdeaaaaaaac7878f1ef5556cfbb7acde1eb37ab7aaaadf1e79e3c7bd555b3eede3c7bdeaaab67dd83deab1eadeab307adeac3d66f561eb1eadedeadeaaab).1
private def s36 : State := .scan 4707801 8851392 41 3
private def z36 : Certificate := (decode 4096 0x1ef1ef55687eecf1e3def55555661ef5647eecdef1e78f0f3de7bdeaaaaaaaaab43f7679e7bc79ef55555fbeecc78f78f7aab37bdbd5555598f1e7aaab1e3cf7bd555dbeecc78f555598f78f7aab37dd9bde3cf78f3d5555566fbb31e663deaaaac1eacc78f55598f555).1
private def s37 : State := .scan 145941831 283244544 35 2
private def z37 : Certificate := (decode 4096 0xf3c7bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab39fdd9bcf1e78f1ef07bcf781e079ef3c7bc1e3c7bd55555555555555555555555555598feecc3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaaab61fdd9e079e3de0f78f1e78f1ef07bcf79eaaaaaaaaaaaaaaaaaaaaae6fdd98f1e79e3c3cf79ef3c0f555555555555d1fbb3783de3cf1e1ef5555555599ef1e78f0f3deaaaaaaaab3de3cf3d555661e7bd55663cf1eaaab0f667bd5bd55555555555).1
private def s38 : State := .power 4707801 8851392 29 2 2
private def z38 : Certificate := (decode 4096 0x7bcf79e3c79e7bcf79e03cf3d555555555f9fbb03c3cf79ef3c07bd5555555555727eecf1e78f0f3de7bcf0f55555555555d1fbb078f0f3de7bd55555559eaaaaaaaaaaae1f766f3cf3deab8eff766f3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab20ff767bde7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f7bd5555555555555555555555555555555555555556f3fbb31e3cf79e03cf1ef07bc78f3cf5555555555555555797eecde79ef3de780f3c7bc1ef3d555555555555556e7eec79e78f0f3de7bcf07aaaaaaaaaabe3f766f3cf1e1e7bcf79e0f55555555555747eec79e3c3cf79ef7aaaaaaaacf01ef5566f555555555555570fbb).1
private def s39 : State := .scan 2490426729 4691237760 29 3
private def z39 : Certificate := (decode 4096 0x7bde78f1e03cf1ef07bc78f3deaaaaaaaaaaaab9bf763cf3c3cf79ef3c079e3de3d55555555555557a7eec1e3c3cf79ef3c07bd5555555555559e3c3cf555555555555555e3eecdef3de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79ef555555555555555555555555555555555555555582feecf1e03cf79ef3c3d555555599fbb378f1e78f0f3de7bcf0f55555555555647eec78f3c7879ef555555559bc79e3c3cf7aaaaaaab1e7bd59ef555555555555c3eec79e78f0f3de7bcf01ef55555555555627eecf1e3c3cf7bd555bd555559bc3cf78f3c787bd55555555fbeecc7878f7aab37bdbd555560f566f55555).1
private def s40 : State := .power 204687 368808 23 1 3
private def z40 : Certificate := (decode 4096 0x78f3de78f1e79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaab4bf761e1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f7678f1e1e7bcf79e03deaaaaaaaaaaabe3f760f1e1e7bcf7bd5555555679eaaaaaaaaaaab47ddbde7bcf7bd582feecf07bc78f3c78f783de7bd55555555555555d0feec787879ef3de780f3c7bc7aaaaaaaaaaaaaaf4fddbc0f3c7879ef3de787aaaaaaaaaaab23f767879e3c3cf7aaaaaaab07bd5bd555555555570fbb1e7bc1e7bc79ef555556efbb1e1e3deaadef5555583cf556f55555560feaccbf379e7bcf1e3de1ef1e78f0f3de7bd555555555a1fbb3c3cf1e1ef55555560f7ab7aaaaaaaaaaab07dd9e7bde3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f555555555555555555555555555555693fbb3c787e4fdd9bc7bde3cf1e1e7bcf7aaaaaaaaab43f763c7bd559bc79e3c3deaaaaaac79ef56f5555555555560fbb31fac1e7879ef5557a7eecf1e3c3cf78f555560f7ab7aaaaaaaaccccfaaaab).1
private def s41 : State := .power 112782537 210249600 31 1 2
private def z41 : Certificate := (decode 4096 0x3c79ef3de3cf1e1e7bcf7aaaaaaaaaae0fdd8f1e7bc79ef555555dbeec787b7aaaaaaab1e7bcf1e1e7bcf79e0f55555555555b1fbb379ef1e78f0f3deaaaaaaaae0fdd83cf78f3deaaaaaddf7663c3d9bd55555558f3de3cf1e1e7bcf7bd555555555e1fbb33cf78f3c787bd5555555607eede7bc79e3c3deaaaaaaab03f7679ef1e79eaaaaafdf763de3cf78f7aaaaab37ddbde3cf78f7aaaaab37dd9ef1e7bc79eaaaaaaf5f763c3dbdeb7b7aaaaaaab).1
private def s42 : State := .power 3889053 7008320 29 2 3
private def z42 : Certificate := (decode 4096 0x7bc79ef7bc79e3c3cf79ef555555555687eec78f3de3cf7aaaaaaedf763c3dbd55555558f3c7adeaaab78f3de3cf1e1e7bcf7bd55555555647eec3cf78f3c787bd55555555fbeec7878f3deaaadeaaaaaaac79ef3c7879ef3de783d55555555556c7eeccf1e78f0f3de7bdeaaaaaaaaaf0fdd9ef1e78f0f3de7bd555555555707eec1e7bc79ef555556efbb78f3de3cf3d555555dbeec0f78f3de3d555555987b7bd6f37aaaaaaaac7878f1ef5556cfbb0f5bd5660f5bd587adedeadeaaab).1
private def s43 : State := .scan 3889053 7008320 29 4
private def z43 : Certificate := (decode 4096 0x3f7c79e3c7bd55678f3d55587ac7ab7aacc7acf7ab3dedeadeaaab78f3cf6f55563c1e7aacf566f3d6f55563cf1e7aacf1eaacf7aaccf67acf7ab7aaab3d5).1
private def s44 : State := .scan 89448219 168199680 41 3
private def z44 : Certificate := (decode 4096 0x1e1e78f0f3de7bdeaaaaaaaab23f76f78f3c7879ef3deaaaaaaaaad0fdd879ef1e78f0f7aaaaaaaabf7dd8f3de3cf7aaaaab77dd8f0f1ef556f1e7aaadef6f55555661ef1e7bc7bd555559beec787b7aaaab1e3cf78f3deaaaaabb7dd98f0f66f555563de3cf78f7aaaaab37ddbde3cf78f7aaaaab37dd9ef1e7bc79eaaaaaaf5f763c3dbdeb7b7aaaab07ab1e3d5563cf556f55).1
private def s45 : State := .scan 2772894789 5382389760 43 2
private def z45 : Certificate := (decode 4096 0xf78f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef5555555555555555555555555555555763fbb1ef1e3cf1e3de0f79ef03c0f3de78f783c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaf87f761ed6fdd83cf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaaaab5bf76f01e78f783de3c79e3c7bc1ef3d555555555555555555557d7eec787bdb1fbb79e3c3cf79ef3c1eaaaaaaaaaab63f7679e3c3cf79ef3c1eaaaaaaaaaaae8fddbc79e3c3cf79ef7aaaaaaaaac8fdd983def5599ef1e78f0f3d555555559ef1e7bd5559bc79ef5558f3cf55563cf5bd555555555).1
private def s46 : State := .scan 2593998351 5045990400 41 2
private def z46 : Certificate := (decode 4096 0x7878f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab84ff766f781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab15fdd9e79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555557e3fbb31e3cf3de7bcf01e78f783def555555555555556e7eecde7879ef3de780f3c7bdeaaaaaaaaaaaaad4fdd87d8fdd99e78f0f3de7bcf03d55555555555747eecf1e78f0f3de7bdeaaaaaaaab23f766f1e78f0f3de7bdeaaaaaaaaac79e3c3cf55555678f555555555555).1
private def s47 : State := .power 89448219 168199680 29 2 2
private def z47 : Certificate := (decode 4096 0x3cf79e3c79e7bcf79e03cf1ef07bc78f55555555555555557e7eec0f0f3de7bcf01e78f7aaaaaaaaaaaaab93f7678f3c7879ef3de783d55555555555d1fbb078f0f3de7bd55555559eaaaaaaaaaab47dd9ef79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c783d555555555555555555555555555555555555555555555555555555555555c87fbb3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab99fdd8f07bcf07aaaabcbf76f3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaab4bf763de7bcf0f55555617eede7bcf79e03cf1ef07bc78f55555555555555557e7eec7878f0f3deaaaaaf8fdd99e78f0f3deaaaaab63f7679e3c3cf79ef3c1eaaaaaaaaaaae8fdd8f3c7879ef3deaaaaaaacf3d5555555555568fbb).1
private def s48 : State := .scan 2057309037 3875600960 31 3
private def z48 : Certificate := (decode 4096 0x3de7bdef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd555555555555555555555555555555555555555c2feec7f47f7660f01e78f78f555555556d7eecc079ef3de780f7aaaaaaaaab33f766f1e3cf1e1e7bcf79e1eaaaaaaaaaaac8fdd8f1e78f0f3de7bdeaaaaaaaaab378f3c7879ef3deaaaaaaaab1e7bd5555555555570fbb1e7bde3c3cf79ef3c07bd5555555555589fbb3c78f0f3def5556f5555566f0f3de3cf1e1ef555555557efbb307bc79ef1ef555555ebeecc3c7bd559bdedeaaaab07ab31e6f555555).1
private def s49 : State := .power 3889053 7008320 23 3 3
private def z49 : Certificate := (decode 4096 0x3da3eecf3d70fbb1e7bd555563cf79e3c78f79e03cf1ef07bc78f3cf5555555555555555797eec079ef3de780f3c7bc1ef55555555555555599fbb3cf1e1e7bcf79e03deaaaaaaaaaaac4fdd83c7879ef3de787aaaaaaaaaab3cf555555555555a3eedef3def03deaaad17f7678f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaf87f763c3c3cf79ef3c079e3de3d55555555555557a7eede0f3c7879ef3de787aaaaaaaaaaae8fdd9e1e78f0f3de7bd5555555560f1e1ef55555bd555555555570fbb1e7bcf3cf78f3deaaaabf7dd8f0f1ef556f7aaaaac1e7aab7aaaaaab).1
private def s50 : State := .power 3889053 7008320 23 1 3
private def z50 : Certificate := (decode 4096 0x5fc7bde78f1e03cf1ef07bc78f3cf5555555555555737eec79e7879ef3de780f3c7bc7aaaaaaaaaaaaaaf4fdd8f3c781ef3deaab3d5555555555555578fbb39fd560fef5fae1f76f3cf7bd878f783de3c79ef5555555555fdfbb1e1e3c3cf79ef3c079e7aaaaaaaaaaaaac4fddbc3de3cf1e1e7bcf7aaaaaaaaab43f767879e3c3deaaaaaac1ef56f5555555555560fbb3cf78f1ef07bcf781e079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc9fdd87bd683fbb31e07879ef3def555555727eecde3def1e78f0f3de7bd555555555a1fbb1e3cf1e1ef55555559bc79e3c3deaaaaaac79ef567bd55555555555583eec79ef79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783def5555555555555555555555555555555555555555bcfeeccfd5563cfaaaab).1
private def s51 : State := .power 73892007 133159048 29 1 3
private def z51 : Certificate := (decode 4096 0xf58f558f58f3de7bc79e3c3cf79ef5555555555c1fbb3de3cf78f3deaaaaabb7dd8f0f6f555555563cf79eb7aaaade3cf79ef1e78f0f3deaaaaaaaae0fdd9e3cf55555563cf78f3c7879ef3def555555555787eecdef3de3cf1e1ef5555555581fbb3cf78f3c7879eaaaaaaaabf7dd8f78f3de3deaaaaacdf767bc79ef1e7aaaaaabd7dd8f0f6f6f555555563cf79e3deaab0f5bd566f3deadeaaab).1
private def s52 : State := .power 1699516161 3195817152 31 1 2
private def z52 : Certificate := (decode 4096 0x3d9e7bc78f783de7bc0f5555555555793fbb3c78f787bc79e3c3cf79ef555555555687eecf0f3c787bd55555583deadeaaaaaaaaaaac1f763cf7bc79e7aaabb1fdd8f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaabe1fdd80f3c7bc1ef1e3cf7aaaaaaaaaaaab5bf76f01e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaaaaabebf763c3cf1e1e7bcf79e0f55555555555b1fbb3cf1e1e7bcf79e1eaaaaaaaaaaba3f761e78f0f3de7bcf0f55555555555647eecc79ef1e78f0f3d555555558f1e7bd5559879ef5558f3cf55563cf59eaaaaaaaaaaaab).1
private def s53 : State := .power 1699516161 3195817152 29 1 2
private def z53 : Certificate := (decode 4096 0x1e7bcf783de7bc0f5555555733fbb1e1e7bcf01e78f783de3c79ef5555555555555555697eecf3de7bcf01e78f783de3c7aaaaaaaaaaaaaaaabf3f763cf1e78f0f3de7bcf07aaaaaaaaaaaba3f760f1e1e7bcf7aaaaaaab3cf555555555555a3eede7bde079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac57f7679e79eaafc7f7663c1e7bcf79e03cf1ef1eaaaaaaaaaaaadcfdd9bcf0f3de7bcf01e78f7aaaaaaaaaaaaad4fdd8f3cf1e1e7bcf79e0f55555555555747eec1e78f0f3de7bdeaaaaaaaab23f766f1e78f0f3de7bd5555555563cf1e1ef555559e3d55555555555570fbb).1
private def s54 : State := .power 73892007 133159048 23 1 3
private def z54 : Certificate := (decode 4096 0x1ef5a3eecf3deae1f763cf3d9eaaaaab0f66f79ef7bc0f03cf79ef55555555570bfbb3c78f781e78f0f3de7bcf0f55555555555647eecf0f3c7879ef3deaaaaaaaab1e7aaaaaaaaaaab87dd8f3de78f1ef7aaaaadeaaaaac3f7c79ef78f3c7879ef3deaaaaaaaabc3f760f3de3cf7aaaaab77dd8f0f1ef556f7aaaaab31e3cf55563de3cf78f7aaaaab37dd9ef1e7bc79eaaaaaaf5f763c3dbdbd555583cf5563deab7aaaaaab).1
private def s55 : State := .scan 5079753 9509632 41 3
private def z55 : Certificate := (decode 4096 0xf78f3de3d555556afbb078f7aaab1eaab31ef1e7bc7bd555557afbb3de3cf78f7aaaaaaf5f763de3cf78f7aaaaaab57dd9e78f78f7aaaab17dd8f1ef7aaaac7bd99eaaab303c7bd555bd583c7bd5558f1ef55563deaab3c78f7aaab37ab3c78f7bd55563c7aaac7bd9bd5567bd8f56f55).1
private def s56 : State := .power 5079753 9509632 37 1 2
private def z56 : Certificate := (decode 4096 0xf1e7bc79ef55555fbeec3de3cf78f7aaaaaaf5f763cf555558f78f3c787bd555555687eeccf3de3cf7aaaab03f7679ef1e7bd55557efbb3cf78f3de3deaaaaabd7dd81ef1e7bd5555661ededeaaaaab30f78f3deaaab83f7667bc79e3c3cf7bd55555555707eecc3cf78f7aaaab77dd98f3de3cf3d555556efbb78f3de3cf1eaaaaaabb7dd9e3de3cf78f3d5555556afbb0f663def55663deaaaaab).1
private def s57 : State := .power 163863 297176 31 2 3
private def z57 : Certificate := (decode 4096 0x1e3cf1e7bc79e3c3deaaaaaaaafdf763de3cf78f7aaaaab37dd8f0f6f5555559e078f7aaab7ab7aaab1e0f78f3de3deaaaaabd7dd8f1ef1e7bd555572fbb1eaab3783c7bd5558f1ef7aaaac3d9bd5567bd555583c7bc79e3c3cf7aaaaaaaab83f76f5599ef1e78f0f3de7bdeaaaaaaaaaf0fdd9bcf3de3cf1e1e7aaaaaaaaafdf7678f1ef66f5555559ef3de3cf78f7aaaaaaf5f763c7bc79ef7aaaaab97dd98f1eaaaacde78f1ef555667aacf7b37aaaab).1
private def s58 : State := .scan 4752027 8915280 37 3
private def z58 : Certificate := (decode 4096 0x1e1e78f0f3deaaaaaab23f7678f1e1ef55bd55555583c3cf7aaaab93f766f1e78f0f3de7bdeaaaaaaaab23f7678f0f1e7bd5559bc7bd56f555555663cf7ab63f766f3c7879ef3de781eaaaaaaaaaaad8fdd99e3deabc3f7666f78f3c7879ef3de7aaaaaaaaaab43f760f3deaaddf766661ecccc7bc79eaab3799eb7aaaaaab0f1e7bc7bd555576fbb3c79eaaab31e7bc7bd5557efbb378f3de3cf3d555555dbeecf3de3cf78f7aaaaaaf5f7663c7aaaab31e3d558f1ef1e7bdeaaaaae5f7663c7aaaacc3c7bc7bd55558beeccf1ef1e7bdeaaaaab17dd98f333d5559e6f66f555).1
private def s59 : State := .scan 147312837 285288960 37 2
private def z59 : Certificate := (decode 4096 0x3cf03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf97f766f07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab99fdd9e3de0f78f1e78f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaaaaaaaaaaae07f766f01e78f783de3c79e3c7bc1ef3def555555555555555555555637eecde780f3c7bc1ef1e3cf1e3de7aaaaaaaaaaaaaaaaaaaeafdd9e3cf79ef3c079e3de0f79eaaaaaaaaaaaaaaaecfdd98f1ef3de3cf1e1e7aaaaaaaab03f766f1e7bc79eaab30f5663cf5563d5555555555).1
private def s60 : State := .scan 137808783 258840296 41 3
private def z60 : Certificate := (decode 4096 0x3c7bc79e3c3deaaaaaaae0fddbcf78f3c787bd5555555607eec78f3de3cf7aaaaaaedf76f78f3de3deaaaaacdf7607bc79ef7aaaaab30f6f6f7b7aaaaab303de3cf78f555555abeec79eaaac3de3cf78f7aaaaaaf5f7663c7aaaacf1ef1e7bc7aaaaaad5f76f1ef1e7bcf555555cbeec78f7aacc7bd55559e1ecdeab1e7aab3d55).1
private def s61 : State := .scan 4272072273 8282889472 37 2
private def z61 : Certificate := (decode 4096 0xf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae37f767bc79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb1fdd9bc7bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaab81fdd9e78f783de3c79e3c7bc1ef3de079eaaaaaaaaaaaaaaaaaaaaaaeefdd9e7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaabcbf76f79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaaae2fdd8f78f0f3de7bcf01e79eaaaaaaaaaaaab13f7661fc3f76f1e78f0f3de7bd55555555787eedef1e78f0f3de7bdeaaaaaaaaab43f76f3de3cf1e1e7bcf7aaaaaaaaaae0fdd98f3de3deaacde3deab1e7aab1ef6f55555555555).1
private def s62 : State := .scan 137808783 258840296 31 3
private def z62 : Certificate := (decode 4096 0x1e3cf1ed87f763c079e3deaaaaaafafdd8f079e3c3cf79ef3c3d5555555555747eede3cf0f3deaab0f6f55555555555563c0f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf23fdd9ef0f78f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555556c3fbb07ae6fdd98f079ef55d1fbb378f1e3deaacde3cf7aaac7bdbd55555555555587eac1e3c7879ef3def55555557c7eec7bc79e3c3cf79ef555555555687eec7878f3de3d555561e7bdeaaadeaaaaaaccf3c3cf79ef3c079e3deaaaaaaaaaaaab53f766f79e3c3cf79ef3c1eaaaaaaaaaab63f7679e3c3cf79ef3c1eaaaaaaaaaaae8fdd9ef3de3cf1e1e7aaaaaaaab03f763def1e7bc7bd555559beecc3dbc79ef7aaaade3cf7bd5556f1e7bd5563cf556f55555567d55).1
private def s63 : State := .scan 3996454707 7506665760 31 3
private def z63 : Certificate := (decode 4096 0x3c79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab4dfdd9ef3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaaaeefdd87bcf0f5555e5fbb31e1e3cf1e1ef555555787eecde3c78f7aab378f7aac7bd5555555555558f3de1e7bcf79e0f555555557a7eecde79e3c3cf79ef3c3d5555555555747eecf1e1e3cf7bd55566f1e7aab7aaaaaab0f3de3cf1e1ef5555555581fbb3c79eaaab3783de3cf78f555555abeecc78f5555bd555).1
private def s64 : State := .power 163863 297176 29 1 3
private def z64 : Certificate := (decode 4096 0x1ef1e7bcf3c7bc1ef555555777eec7bcf79e03cf1ef07bd555555555555c5fbb1e1ef1e78f0f3de7bd555555555a1fbb78f3c3deab1ef55555555555563cf1e78f0f3de7bcf0f55555555555d1fbb1e7bc79e3c3deaaaaaaab03f763c3c79ef55561ef55bd5555559e1e3de3cf7bd55555cbeec79eaaacf7aaaaac7f77ede3cf0f3c7bd555677eecf1e3de3cf0f7aac7bd5555555555558f3de3cf1ef07bc78f3c78f783de7bc0f55555555555555555555559dfbb1e7bdeab4bf7663c3de3cf7aaab43f766f1e3c7bd559bc7bd563deaaaaaaaaaaaacc3f563eab).1
private def s65 : State := .scan 3768849 7132224 43 3
private def z65 : Certificate := (decode 4096 0xf1e3c79ef1eaaafdf763cf55555559e3c7bcf3de3cf1e1ef555555557efbb1e7bc7ab7aaaaaaaaccf1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaabb3f7663c7bcf78f3c7879eaaaaaaaac0fdd9bc79ef1e7bd55555663cf78f3c7aaaaaaac79ef1ef55661eacc7ab1eaaaaaaaab078f7bd555663c7bc79ef1e7bd5555559bc78f66f555555663cccc79bd5555).1
private def s66 : State := .power 3768849 7132224 37 1 2
private def z66 : Certificate := (decode 4096 0xf79e3c78f0f7aaad4fdd8f3de1edeaaaaaaaaaab3de1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f555555555555555555555555555555555555555555d2feecf1e3de7879ef3de780f3c7bd5555555555556a7eec79ef1e78f0f7aaaaadeaaaaaaaaaab33c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c3d5555555555555555555555555555555555555555555555555555555defeecde7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe9fdd9e3c79e1e7bcf79e03cf1ef7aaaaaaaaaaaaab53f766f78f0f3de7bcf01e79eaaaaaaaaaaaab13f76678f0f3de7bcf01e7bd5555555555557c7eec79ef1e78f0f3de7bdeaaaaaaaaab3783deaccf1eaacf3d667aaaaaaaaaaaab).1
private def s67 : State := .scan 116834319 228231168 47 2
private def z67 : Certificate := (decode 4096 0xf3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555579dfeecc78f3c79e3c7bc1ef3de0781e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab31fdd9bc79ef79e03cf1ef07bc78f3cf555555555555555595fbb33cf79e03cf1ef07bc78f3cf55555555555555555a5fbb37bcf79e03cf1ef07bc78f3cf55555555555555555717eec0f3de7bcf01e78f783deaaaaaaaaaaaaaaecfdd9879ef3de780f3c7bc1ef7aaaaaaaaaaaaaaab33f767bc3cf79ef3c079e3def5555555555555e9fbb31e1e7bcf79e03cf5555555555661e7bcf79eaab31ef7aaccf79ef5559ef33d6f5555555555555555).1
private def s68 : State := .scan 5023875717 10042171392 1881 1
private def z68 : Certificate := (decode 4096 0x3c0f1e3c01ef00f7800f1e1e3cf79e1e3c1ef0780f078f03de7bc1e07bc03de3cf783c3c01e001e78f0f00f79e1e01ef3c3c78f3c0f7800f1ef1e78f01e3cf78f3c781e3c780f3c781e1e3cf0007803c1e1e78f78f001e07bc03c3cf03c0783de7878f1e7bcf1e1e7bc783de0f0f3c0783c0f78f3de01e03cf1e1e3cf0078783c78f0f0781e03cf1e3de0007bc1e1e780f3c3c0f1e079e3c00f07bc03c001e7bc0f1e781e3c3cf0f001ef3de078001ef1e3c79e3de079e07bc1ef00f78078f003c03c3cf79ef001e1e078f07bcf1ef1e0f78f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555).1
private def s69 : State := .scan 3768849 7132224 31 3
private def z69 : Certificate := (decode 4096 0x3cf1e3de3cf3c1eaafafdd87bcf79e1eaaaab8bf7678f0f3c7bd5bd5555555555555574fbb3c78f78f3def01e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaaaaabebf763def3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaae2fdd9e3c3cf1ef3c1eaaaab3c787aaadeaaaaaaaaaaaaaaaae9f766f783c0f0f00f01e3cf79ef1fd55555555555555555557837feed7eb27dd87e3cf1e3cf78f7aab43f763cf0f567aaaaaaaaacdef1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaab01fdd9e780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb31e3c79e3c3cf79ef7aaaaaaaaac8fdd9bdef1e78f0f3de7bdeaaaaaaaaab43f763c78f3deaaacde3cf5563cf59eaaaaaaaaaacdf555).1
private def s70 : State := .scan 3169602009 6212167104 61 2
private def z70 : Certificate := (decode 4096 0x3de3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf7f763cf3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab89fdd9bde3c79e3c7bc1ef3de0781e7bcf1ef078f1ef55555555555555555555555555556a3fbb1ef1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaab01fdd83cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaaab3bf7661e03cf1ef07bc78f3c78f7bd55555555555555555f5fbb30f1e7bcf01e78f783de3c7aaaaaaaaaaaaaaab379ef3c079e3de0f79eaaaaaaaaaaaab3de780f3c7bc1ef7aaaaaaaaaaac01e78f78f55555555980f3d6f55555555555555555).1
private def s71 : State := .scan 86683527 164338328 43 3
private def z71 : Certificate := (decode 4096 0xf1e3cf1e78f0f7aaaaaabc3f763cf0f3deaab7aaaaaaaaccf3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaadafdd98f3c3cf79ef3c079e3deaaaaaaaaaaaab53f7663c79e3c3cf79ef7aaaaaaaaac8fdd99ef787eecdef1e78f0f3de7bdeaaaaaaaaab43f763cf78f3deaaacde3cf5563cf55555555559e0f3deaba3f7661e7bc7bd55581fbb378f3de3d5bd555555663c3c79ef7aaaacde3cf78f55556f55663de3deab7acdef55555).1
private def s72 : State := .scan 86683527 164338328 37 3
private def z72 : Certificate := (decode 4096 0xf3de78f1e79ef3c1eaaaab4bf763cf78f3cf55555555555566781e1e7879e3c0f781eaaaaaaaaaaaaaaaae5bfdd9bcf1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab80ff7678f3c7bc1ef1e3cf1e3de0f79ef03c0f555555555555555555555557f7eecc7bcf79e03cf1ef07bc78f3cf55555555555555555a5fbb379e7bcf79e03cf1ef07bcf555555555555555b9fbb1e7bcf1e1e7bcf79e0f55555555555b1fbb378f07879ef55555980f7aab37aaaaaaaaaaaaab3def1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01ef5555555555555555555555555555555555d4feecf1e61f93f766f3c7879ef3de783d5555555555f1fbb1e3c7aacde3cf1e1ef55555563deaaaaaaaaab37d5).1
private def s73 : State := .power 86683527 164338328 31 1 2
private def z73 : Certificate := (decode 4096 0xf1e3de3cf3d8f3c781ef3de783d5555559e3de783d5555678f0f555bd555555555555555f3eecde3cf1e78f0f3c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaab1cff7663c1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3cf555555555555555555555555555555555555555555556abfbb378f3c7bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaab81fdd9bc79e3de0f78f1e78f1ef07bcf781e7aaaaaaaaaaaaaaaaaaaaaaacefdd8f0f79e03cf1ef07bc78f3cf5555555555555555797eecc3cf79ef3c079e3de0f78f1eaaaaaaaaaaaaaaaafcfdd9879ef3de780f3c7bdeaaaaaaaaaab1e7bcf01e78f7aaaaaaaaab379ef3c079e3d555555558f3c07bd555559bcf03d555603d559bd55555555555555556cfbb).1
private def s74 : State := .scan 1993721121 3780078720 37 3
private def z74 : Certificate := (decode 4096 0x3cf79ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf555555555555555555555555555555555555555555555555555555555907fbb3c783de783d5555e5fbb379e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaadcfdd8f0f1e1e7bcf7aaaaaaaf8fdd9bc79e3c3cf79ef555555563d9bd5555555555567bcf1e3c78f0f3de7bcf01ef555555555555f1fbb1e7879e3c3deaaaaaac1ef56f55555555559bc780f3c7bd555555f5fbb31e079e3c3cf79ef7aaaaaaaaac8fdd9bdef1e78f0f3de7bd555555555a1fbb1e3c79ef55566f1e7aab1ef67aaaaaaaaaac1e3de3cf0f56f555555598f01ef55bd66f555555).1
private def s75 : State := .scan 45855585783 86942107736 31 3
private def z75 : Certificate := (decode 4096 0xf78f1ef1e78f3c7bc1ef1e3cf3d55555555555ddfbb0780f3c7bc1ef1e3cf3d555555555555556d7eecf1e07bcf79e03cf1ef1eaaaaaaaaaaab3c7bcf01e79eaaaaaaab3c780f7aaaaac07aab7aaaaaaaaaaaaaaaaad9f763cf79e7bc1ef3def555555f4feec787bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaab8bf763cf79ef3c079e3de0f7bd55555555555555b9fbb1e7bc1e3c3cf79ef5555555679eaaaaaaaaaaaacf79ef79e03cf1ef07bc78f3cf555555555555555595fbb1e079e3c3cf79ef7aaaaaaaaac8fdd9ef1e78f0f3de7bd555555555a1fbb1e787bd561edeaaaaaaaaac1e3c3cf78f3deaaaaab1e79edeaaaaaab1e1ef5bd5555555).1
private def s76 : State := .power 163863 297176 23 2 3
private def z76 : Certificate := (decode 4096 0x78f3c7bc79e7ca7f7607bc78f3cf5555557c3fbb3c7879e3de780f3c7bc1ef1e3d55555555555555678f01e78f783def555555555559e00f1ef555bd55555555555555555558beec7f558f1ef1e7bc79e3c3cf00f3c7bc7aaaaaaab1bf7678f01e78f7aaaaaaab3c01e7aadeaaaaaaaaaaaaaaaaaad5f766f78f1ef1e7bcf3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaabbbf763cf01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaab6bf7678f0f3de7bcf01e79eaaaaaaab3c780f7aaaaacf55555555555555556cfbb2fd5558f1ef7bcf03c3cf0f3c781ef0078f078f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaae9bfdd8f3de3c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad97f763cf1e1e3cf1ef07bc78f3c78f783de7bc0f55555555555555555555559dfbb3de03cf1ef07bc78f3c78f783de7bd55555555555555555555637eecf1e03cf1ef07bc78f3cf55555555555555567803c7bc1ef7aaaaaab3c787ab7aaaaaaaaaaaaaaaaaaaaab57dd99f8faaab).1
private def s77 : State := .scan 163863 297176 23 4
private def z77 : Certificate := (decode 4096 0xdfc79e3de3cf7879eb01fdd9e3c3cf1ef3c3d55559e3c3d556f5555555555555558beecc78f780f1e0f79e3c3c78f3c7879e1e3d555555555555555555555555dc7fbb35fd557cfbb39fd560ff7e1f9f5560f1eb7aac1e3deaab0f5bd566f3deadeab3079eab3d59bcf1ef5559e3d559ef5599ecdecf7b7ab7aac7b37bdbd6655555).1
private def s78 : State := .scan 3113397 5943520 59 3
private def z78 : Certificate := (decode 4096 0x7bcf3c7879ef3de787aaaaaaaaaaae8fdd8f3c3cf7aaac3dbd55555bcf3c7879ef3de783d55555555555d1fbb3cf1e1e7bcf79e0f55555555555747eec78f1e78f0f7aaaaaaacc3cf7aaac79e7aaab1e7acf555555bcf3c7879ef3de787aaaaaaaaaaae8fdd98f3c7879ef3de7bd555555555647eec79ef1e79eaaab30f3deaab31e78f555587b33deacf7aaaaaab0f3c3cf7aaac3dbd555563c78f3deaaacde3cf3d5558f3d6f555558f3de3cf3d555661e7bd5563cf3d5558f3c7aaaac3d99ef56f555558f3c3d59eb7acdef65555).1
private def s79 : State := .power 3113397 5943520 47 1 2
private def z79 : Certificate := (decode 4096 0xf3d5598f78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555a4feecc79e78f783de3c79e3c7bc1ef3de07bd555555555555555555555777eec3cf1ef07bc78f3c78f783de7bc0f55555555555555555555557b7eede3c1e7bcf79e03cf1ef07bd55555555555555d9fbb33c3cf79ef3c079e3de3d55555555555557a7eecf0f3de7bcf01e78f7bd5555555555555a9fbb1e78f0f3de7bcf01e7aaaaaaaaaaaaacf01e7bcf7bd55555981ef567bdeab3deaaaaaaaaaaaaab1e3c1e78f783de3c79e3c7bc1ef3de3d555555555555555555555adfbb379e03cf1ef07bc78f3c78f7bd555555555555555556d7eecde780f3c7bc1ef1e3cf1eaaaaaaaaaaaaaaababf763cf7879ef3de780f3c7bc3d55555555555555e9fbb30f0f3de7bcf01e78f7aaaaaaaaaaaaab93f7663c3cf79ef3c079e3d555555555555727eec1e3c3cf79ef3c1eaaaaaaaaaab33c7879ef3de780f5555555555559e3c3cf79ef7aaaaab30f3cdeaaaaaaaaaaaaab).1
private def s80 : State := .scan 133876071 261514880 71 2
private def z80 : Certificate := (decode 4096 0xf7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaacafdd99e7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaaad2fddbcf79e03cf1ef07bc78f3cf55555555555555555a5fbb7bcf79e03cf1ef07bc78f3cf55555555555555555717eec0f3de7bcf01e78f783deaaaaaaaaaaaaaaecfdd9879ef3de780f3c7bc1ef7aaaaaaaaaaaaaaab33f7678f0f3de7bcf01e7aaaaaaaaaab303de7bcf0f5555559ef3de783d5555559ef3de781eaaaaaab3de7bcf55598f7bd567bcf5567bcf7aaacf7bd66f33d6f5555555555).1
private def s81 : State := .scan 133876071 261514880 47 2
private def z81 : Certificate := (decode 4096 0x1e3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0eff76f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba2ff763cf3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e787bd55555555555555555555555555555555555555555555555dafeecc79e3cf1e3de0f79ef03c0f3de78f783c78f1ef1ef555555555555555555555555555555598feecf1e78f1ef07bcf781e079ef3c7bc1e3c78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc7f76f78f1e78f1ef07bcf781e079ef3c7bc1e3d55555555555555555555555555723fbb787bc78f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaab61fdd87bc78f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaab61fddbde0f78f1e78f1ef07bcf781e079ef3c7bcf555555555555555555555555555e0feec79f555555).1
private def s82 : State := .power 3113397 5943520 43 2 2
private def z82 : Certificate := (decode 4096 0x3c78f7bd5555678f1e79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555557e3fbb7bde3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaae47f763cf7bde780f3c7bc1ef1e3cf3d555555555555555657eec3cf79ef3c079e3de0f7bd55555555555557e7eecf1e07bcf79e0f555555678f79e1eaaaacf3dbd5555555555555555678f1e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf27f766f3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaab11fdd8f3de03cf1ef07bc78f3c78f783def555555555555555555557d7eecdef79e03cf1ef07bc78f3c7aaaaaaaaaaaaaaaab2bf763de7bcf79e03cf1ef07bcf555555555555557e7eecf01e7bcf79e03cf1ef555555555555661e3cf79e1eaaaab379ef3d559ef3d67aaaaaaaaaaaaaaaaab).1
private def s83 : State := .scan 5233620357 10240684960 61 2
private def z83 : Certificate := (decode 4096 0x78f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c7bd5555555555555555555555555555555555555673fbb7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c3d5555555555555555555555555555555555558cfeec79ef1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaab01fdd98f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaabbbf761e78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaaabdbf763def3c079e3de0f78f1e78f5555555555555555657eecf079ef3de780f3c7bc1ef7aaaaaaaaaaaaaab73f76607bcf79e03cf1ef555555555567bcf79e03cf1ef7aaaaaaaaaaac79ef3c079e7aaaaaaaab31ef3c079e7aaaaaaaacf79e03cf55555558f3c07bd555559bcf03d555603d559bd5555555555555).1
private def s84 : State := .scan 3113397 5943520 41 3
private def z84 : Certificate := (decode 4096 0x78f1ef1e7bdeaaaaaab67dd9bc3cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad68ffdd8f78f0f1eaaaabf4ff7663cf03cf79e3de0f1e3c7bc79ef0780f3de780f1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe5fddbde0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1ef55555555555555555555555555555555555555555c2feee7f5556cfbb31fd7eb1f8f31ef3de7bcf01e78f783de3c7aaaaaaaaaaaaaaaabf3f766f7879ef3de780f3c7bc3d55555555555555e9fbb1e0f3c7879ef3de787aaaaaaaaaaab23f766f1e78f0f3de7bcf55555555558f3c7879ef7aaaaaab3c7aaaaaaaaacc7d5555).1
private def s85 : State := .scan 96515307 190192640 131 2
private def z85 : Certificate := (decode 4096 0x783de3c79e3c7bc1ef3de0781e7bcf1ef0f555555555555555555555555555d0feede0f78f1e78f1ef07bcf781e079ef3c7bcf55555555555555555555555555643fbb1ef07bc78f3c78f783de7bc0f03cf79ef5555555555555555555555556f07bc78f3c78f783de7bc0f03cf7bd55555555555555555555555bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaac1ef1e3cf1e3de0f79ef03c0f3def5555555555555555555555583de3c79e3c7bc1ef3de079eaaaaaaaaaaaaaaaade079e3c7bc1ef3de3d5555555555563cf1e3de0f79ef0f55555555555563cf1e3de0f79ef7aaaaaaaaab078f783def5555555981ef7aab1ef3d5561ef59bd555555555555).1
private def s86 : State := .scan 96515307 190192640 103 2
private def z86 : Certificate := (decode 4096 0x7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad17f767bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab05fdd9e1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd9fdd9bcf783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de78f5555555555555555555555555555555555557d3fbb3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d555555555555555555555555555555555e4feecc078f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaabe1fdd8f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaabe1fdd9f5555555).1
private def s87 : State := .scan 96515307 190192640 77 2
private def z87 : Certificate := (decode 4096 0x7bc3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabfaff7678f0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef03d55555555555555555555555555555555555555555555555555555555555555d87fbb30f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e7878f555555555555555555555555555555555555555555555557ebfbb3cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e3d5555555555555555555555555555555555555555555555dafeecf1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f555555555555555555555555555555555555555556cbfbb37d555555).1
private def s88 : State := .scan 2991974517 5901915360 79 2
private def z88 : Certificate := (decode 4096 0x3c7bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe97fdd9e3c3c1e3de3cf7bd555555807fbb37bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafb7f767bc1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3cf555555555555555555555555555555555555555555556abfbb01e079ef3c7bc1e7aaaaaaaaaaaaac97f76603c78f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d555555555555555555555555555555555e4feec79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaac27f7663de0f78f1e78f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaaaaac79e3c7bc1ef3de0781e7bd555555555555555583c7bc1ef3deaaaaaaab303def55663de0f79ef7aacf79555555555555555555555555555555).1
private def s89 : State := .scan 92751210027 182965319680 109 2
private def z89 : Certificate := (decode 4096 0x3cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd5fdd9e0078f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d555555555555555555555555555555555e4feec79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f5555555555555555555555555555555613fbb078f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaacc7f7678f1e78f1ef07bcf781e079ef3c7bc1e3c7bd5555555555555555555555555555a8feec0f1e3cf1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaaaaab781e78f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaaaaac1e3c7bc1ef3de0781e7bd55555555555555559e07bc1ef3de07bd55555555563c0f79ef03d555555581e7bdeaac7bdeab3de55555555555555555555555).1
private def s90 : State := .power 3113397 5943520 31 1 2
private def z90 : Certificate := (decode 4096 0x7bc79e3c3cf7bd5555555787eede3cf1e1e0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb0ff76781e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1dfdd9f7eaaaaaaaabc3f76f0fd5e1fbb3de7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c3d5555555555555555555555555555555555555555555555555555555572effbb783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb97fdd9f55c1fbb).1
private def s91 : State := .scan 90288513 178305600 127 2
private def z91 : Certificate := (decode 4096 0x79e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe5fdd9e0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1ef555555555555555555555555555555555555555555e2feecc7bc1ef1e3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bcf5555555555555555555555555555555563cf1e3de0f79ef03c0f3de78f783c78f3d555555555555555555555555560f1ef07bcf781e079ef3c7bc1e3c7bd555555555555555555555555981ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaab31ef07bcf781e079ef3cf555555555559ef03c0f3def5555555581e7acf5555555555555555555555).1
private def s92 : State := .scan 90288513 178305600 89 2
private def z92 : Certificate := (decode 4096 0xf1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f03d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555bb3feecc3cf1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafb3fdd9bcf07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781ef555555555555555555555555555555555555555555555555555555555555555555555555556c9feecf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaec3fdd9e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd55555555555555555555555555555555555555555555555555555555781feecc07d555555555).1
private def s93 : State := .scan 2618366877 5176805920 157 2
private def z93 : Certificate := (decode 4096 0x3de07bd555582feecf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab05fdd8f0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c7bd55555555555555555555555555555555555555ecfeec07bcf78f555556b3fbb303de0f79ef7aaaaaaacc3c1ef3deaaaab303def55560f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaac1ef3de0781e7bcf1ef078f1e3de3cf7bd55555555555555555555555bcf781e079ef3c7bc1e3c78f78f3def555555555555555555555559e03c0f3de78f783c78f7aaaaaaaaaaaaaaaab000f3de78f783cf55555555555807bcf1ef07bd55555559e3c7bc3d55556787b7bd555555555555555555555).1
private def s94 : State := .scan 2618366877 5176805920 109 2
private def z94 : Certificate := (decode 4096 0xf783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8aff76780f1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf83fdd9ef1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabfdfdd87bdb6feecf783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7bd5555555555555555555555555555555555555555555555555d6feecf1ef55e6feecf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc3d5555555555555555555555555555555555555555555555555a6feec0781eaaaf97f763c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad97f76f1f555555555555).1
private def s95 : State := .power 3113397 5943520 29 2 2
private def z95 : Certificate := (decode 4096 0x79e1e7bcf7bd555556a7eecf0f3de78f78f3c787bd5555555d57fbb3c03cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab90ff7678f783de0f781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab05fdd81ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaace7f7678f1ef078f781e079ef3c7bc1e3c78f78f3def555555555555555555555559e03c0f3de78f783c78f1ef1ef5555555555555555555580079ef3c7bc1e7aaaaaaaaaaac0f3c78f787aaaaacf1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad4fdd9e1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555b8bfeecf7bc783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555d83feecf7d55555a9fbb).1
private def s96 : State := .scan 71608131 142644480 547 2
private def z96 : Certificate := (decode 4096 0xf1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f1e1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c07bd555555555555555555555555555555555555555555555555555555555555555555555563c1e3c7bc783de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f3d55555555555555555555555555555555555555555555556780f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab001ef3c78f781e78f0f078783c3c78f3c3c79e1e780f07bd5555555555555555555555555555555555555555560f79e3c780f3c78783c3c1e1e3c79e1e3cf0f5555555555555555555555555558078f0f078783c3c78f3c3c7bd5555555555555555555559e3c01e1e0f0f1e3cf7aaaaaaaaaaaaab07803c3c78f7aaaaaaaac1e3d55555555555555555555555555555555555555555555).1
private def s97 : State := .scan 71608131 142644480 487 2
private def z97 : Certificate := (decode 4096 0x1ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabfeff76781e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e07801e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555800783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1f555555555555555).1
private def s98 : State := .scan 71608131 142644480 439 2
private def z98 : Certificate := (decode 4096 0x3c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab847fdd9e3c03c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555a43feecf0f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadc1ff76781e1f555555555555).1
private def s99 : State := .scan 71608131 142644480 397 2
private def z99 : Certificate := (decode 4096 0x79e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc7bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555614ffbb3c3de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab027fdd83c7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555698ffbb07bc7d5555555555).1
private def s100 : State := .scan 71608131 142644480 331 2
private def z100 : Certificate := (decode 4096 0x79ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f03de0f0f1e3c7803c79ef03c1e078780780f1e7bcf783c0f1e3c01ef00f7800f1e1e3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabdf7fdd8f3cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3c01e3cf781e0f03c3c03c078f3de7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae1dff760f79e3c3c78f3c787d5555555555555555).1
private def s101 : State := .scan 71608131 142644480 283 2
private def z101 : Certificate := (decode 4096 0x1e01ef1e7bc1e1e00f000f3c787807bcf0f00f79e1e3c79e07bc0078f78f3c780f1e7bc79e3c0f1e3c079e3c0f0f1e78003c01e0f0f3c7bc7800f03de01e1e781e03c1ef3c3c78f3de78f0f3de3c1ef07879e03c1e07bc79ef00f01e78f0f1e7803c3c1e3c78783c0f01e78f1ef0003de0f0f3c079e1e078f03cf1e00783de01e000f3de078f3c0f1e1e787800f79ef03c000f78f1e3cf1ef03cf03de0f7807bc03c7801e01e1e7bcf7800f0f03c783de78f78f07bc0f07bc1e03c79e3c3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556083ffbb0780f3de781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3c01e3cf781e0f03c3c03c078f3de7bc1e078f1e00f7807bc0078f0f1e7bcf0f1e0f783c0783c781ef3de0f03de01ef1e7bc1e1e00f000f3c787807bcf0f00f79e1e3c79e07bc0078f78f3c780f1e7bc79e3c0f1e3c3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555562c7feecf01f555555555555).1
private def s102 : State := .power 3113397 5943520 23 1 2
private def z102 : Certificate := (decode 4096 0x7bcf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf1bfddbc78f1ef1ef07879e3de3c00781ef00f0f3c0f01e0f79e1e3c79ef3c7879ef1e0f783c3cf01e0f03de3cf780780f3c7878f3c01e1e0f1e3c3c1e0780f3c78f78001ef07879e03cf0f03c781e78f003c1ef00f00079ef03c79e078f0f3c3c007bcf781e0007bc78f1e78f781e781ef07bc03de01e3c00f00f0f3de7bc0078781e3c1ef3c7bc783de0783de0f01e3cf1e1e3c78f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555eb8ffeecf7d555555567bfbb).1
private def s103 : State := .scan 2543645349 4981858464 59 2
private def z103 : Certificate := (decode 4096 0x79e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae03fdd9bc1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3cf555555555555555555555555555555555555555555556abfbb1e7bde3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaae47f766f7bc1ef1e3cf1e3de0f79ef03c0f3de78f7bd55555555555555555555555555e0feec7879e3de0f78f1e78f1ef07bcf787aaaaaaaaaaaaaaaaaaaaabdbf76783de780f3c7bc1ef1e3cf3d5555555555555555e5fbb30f1e7bcf01e78f783deaaaaaaaaaaaacde7bcf01e78f787aaaaaaaaaaacf79e03cf1eaaaaaab0079e7aaaaab303d5555555555555555).1
private def s104 : State := .scan 59154543 113224056 43 3
private def z104 : Certificate := (decode 4096 0x1e3de3cf78f3cf5555555557cfbb31e3eaaf9f7678f1ef1e7bde03cf1ef07bc78f3c78f783def555555555555555555557d7eec7bde7bcf01e78f783de3c79ef55555555555555555c5fbb3c7879e3de783d5555678f0f555bd555555555555555663c7bcf3de7bcf01e78f783def555555555555556e7eec79ef3cf1e1e7bcf79e1eaaaaaaaaaaba3f763cf1e1e7bcf7aaaaaaab3d55555661e7aab31e78f3c7879ef3def55555555591fbb378f3c7879ef3def55555555563cf1e1e7aaaaab3c7aaaaaaac79ef1e7bd5561edeaacde3cf5bd56f55555555).1
private def s105 : State := .scan 1833790833 3623169792 103 2
private def z105 : Certificate := (decode 4096 0xf79e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555d17fbb3de78f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf78f55555555555555555555555555555555555555555555555555555555555555555555555555e27fbb079ef3deaaab68ff76603c3cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaed7f7663de0f78f3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c07bd555555555555555555555555555555555594feec79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f555555555555555555555555555555560f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaab303de0f79ef03c0f3deaaaaaaaaaaaaab31ef07bcf781e079ef3c7bc1ef5555555555555559ef03c0f3de78f787aaaaaaaaaaaab03c0f3de7bd55555607bd555555555555555555555555555555).1
private def s106 : State := .scan 49748970663 98618152776 163 2
private def z106 : Certificate := (decode 4096 0x1e3c79e3c3cf0f07bc1ef1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaab2cff7678f1ef079ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7bd55555555555555555555555555555555555555555d07fbb3c3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783def55555555555555555555555555555555555555555555807fbb01e0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafb7f76079e3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c78f783de0f01e7bcf01e3c3d55555555555555556781e03cf79e03c7bd555555555555560f01e78f3d56f55555555555555555555555555555555555555).1
private def s107 : State := .scan 1123936317 2151554240 59 3
private def z107 : Certificate := (decode 4096 0xf3de7bcf01ef55555555f9fbb1e78f3c7879ef3de787aaaaaaaaaaae8fdd83c7879ef3deaaaaaaacf3d5555556f1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaabb3f763c79e3c3cf79ef55555556c7eecde3cf1e1e7bcf7bd5555555558f3c7879ef3deaaaaaaacf1eaaaaaaac3cf0f3c7879ef3def55555555560f1e1e7bd5555567aaaaab1e0f3c7879ef3deaaaaaaaac8fdd9879e3c3cf79ef5555555558f3c7879ef3def55555555563cf1e1e7bd55555678f55555558f03cf7aaac3dbd55983dbd563cf5bd56f5555).1
private def s108 : State := .power 1123936317 2151554240 43 1 2
private def z108 : Certificate := (decode 4096 0x3c78f78f3cfa8feec3c7bc1ef5555580feecf1e1e78f79e03cf3d5555555678f01ef555559e07aaaaaaaaaaaaaaaaaaaf9f763c7bc78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef555555555555555555555555555555555555555555555555555559efeede79ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3cf5555555555555555555555555555555555555555555555dafeec79ef783de3c79e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaaaaaaaac87f763c79e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaab3bf76787b307b3de7bcf01e78f783def555555555555559ef3de780f3c7bc1ef5555555555559e3c079e3deaaaaaaacf03d5555555555555555557cfbb).1
private def s109 : State := .scan 1123936317 2151554240 41 3
private def z109 : Certificate := (decode 4096 0x7bc7bc79ef0fe8feecf1e0f01e78f7aaaaaabebf7679ef3c079e3deaaaaaaab2bf7678f01e79eaaaaaacf03d5555555555555555572fbb33f078f78f3c03cf1ef5555558dfbb0f3de780f3c7bd55555555697eecf1e07bcf79e0f555555678f79e0f555559e3c3d556f55555555555555558f1ef3c79e3c7bc1ef3de0781e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab31fdd8f03d5cdfbb37bcf01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaaaeafdd8f3de7bcf01e78f783de3c7bd555555555555555585fbb3c07bd559879ef3de787aaaab3cf6f555555555555555581e079e3deaaaab5bf763cf079ef3de780f7aaaaaaaaab33f761e3c3cf79ef3c1eaaaaaaaaab13f7678f03de7bd5567aaaaaaaaaaaacc7d5555).1
private def s110 : State := .scan 34842025827 68849735680 137 2
private def z110 : Certificate := (decode 4096 0x1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1ef55555555555555555555555555555555555555555562bfbb0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d5555555555555555555555555555555555555555574bfbb00f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c7bd5555555555555555555555555555555555555673fbb783de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafa7f76078f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d555555555555555555555555555555555e4feecf03de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaab1ef03cf781e079ef3c7bc1e7aaaaaaaaaaaaaaaac7bc0f03cf79e3de0f3d5555555555555559e03c0f3de78f783deaaaaaaaaaaaaac003cf79e3deaaaaaaac03deacf7bd55555555555555555555555).1
private def s111 : State := .scan 32594153193 64546627200 157 2
private def z111 : Certificate := (decode 4096 0x3c1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab30ff7607bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf03fdd9e3c7bc1e03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7bd55555555555555555555555555555555555555555555cafeecf0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d5555555555555555555555555555555555555555574bfbb000f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd555555555555555555555555555555555556079e3c7bc1e3c78f78f3de0f01e7bcf0f5555555555555555555555559e3c0f1e3c7bc79ef0780f3de7bd555555555555555555583c78f1ef07bdeab3def55555555555555555555555555555555).1
private def s112 : State := .scan 1123936317 2151554240 29 3
private def z112 : Certificate := (decode 4096 0x1e03cf1ef1eaaaaaaac6fddbde7bcf007879e3c0f7803c783c78f78f07bd55555555555555555555555579dfeecf1ef07bcbf55555555555555c5fbb7879ef3de780f3c7bd55555555555667eede3c3c78f78f078f1ef1e3cf781eaaaaaaaaaaaaaaaaab687fdd9ef783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef5555555555555555555555555555555555555555555555555715feecf78f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3def55555555555555555555555555555555555555555555555555555555555555555aa7fbb3c03de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3d55555555555555555555555555555555555555555555555556dbfbb0f79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e3d55555555555555555555555555555555555555555555555fafeec3f5555555555555627eec79f555).1
private def s113 : State := .scan 21354790023 40879827736 43 3
private def z113 : Certificate := (decode 4096 0xf1e3c79ef55dafeec79e783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaac87f76079e3de0f78f1e78f1ef07bcf78f55555555555555555555677eecf1e07bcf79e03cf1ef07bdeaaaaaaaaaaaaab3c7bcf01e78f783deaaaaaaaaaaab3c780f3c7bd55555559e07aaaaaaaaaaaaaaaaaaaf9f7678f1e3c79e3c7bc1ef3de07bd5555555555555598feec79e3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaadafdd83de7bcf01e78f783de3c7bd555555555555555585fbb3c7879e3de787aaaab3cf6f55555555555555558f01e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaabb3f763cf0f3c7879ef3de787aaaaaaaaaaaac1e3c3cf79ef555555567aaaaaac3cf0f3c7879ef3def55555555560f1e1e7bd5555567aaaaab1e783dbd56f55555555).1
private def s114 : State := .power 163863 297176 19 2 3
private def z114 : Certificate := (decode 4096 0xf78f7bcf79e03cf1ef07bc78f3d5555555555555555c5fbb7bc7879ef3de780f3c7bc1ef1e0f793fbb3cf555555555555555555555589fbb1e7cfeaaaab4f76f07f569eede3de03cf1ef07bc1e78783de0f78f3c7879ef3cf5555555555555555555917fbb2fd555555555555f5fbb37879ef3de787aaaaaaab33f766f1e1e79faaaaac4fdd8f3de3de783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab64ff763cf79ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf3d555555555555555555555555555555555557d3fbb1ef1e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaab51fdd9e3c3cf1ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaab3c780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaacf0f55555555555555555cbeecdf55555a7bb).1
private def s115 : State := .scan 47356407 85901288 31 4
private def z115 : Certificate := (decode 4096 0x79ef5558f3def3de3cf1e1ef5555555581fbb7aacf5563cf3de3cf1e1e7bd55555555c1fbb379e7bc79ef55555fbeec79ef1e79eaaaaab77dd9e3de3cf78f7aaaaaab57dd81ef1ef555598f5555567bc7bc79ef1eaaaaab57dd878f78f7aaaab17dd8f5559bc1e3deaaac79eaac7bd5567bd55558f3de78f7aaacf566f3d6f558f66f555).1
private def s116 : State := .scan 1373335803 2577038640 31 3
private def z116 : Certificate := (decode 4096 0xf663cf79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c7bd5555555555555555555555555555555555555dcfeecf7bc1ef1e3cf1e3de0f79ef03d555555555555555555e0feecde780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb3cf3de7bcf01e78f783def555555555555556e7eecc7879ef1e78f0f3deaaaaaaaab03f766f1e3c7bd559bc7bd567aaaaaaaaaaab1e79e3c3cf79ef3c07bd555555555557c7eecdef78f3c7879ef3def5555555555a1fbb3c7878f7aab37bdbd5555559ef1e7bc79ef555556efbb3c79eaaab378f1ef1e7bd555572fbb31ef555bd555).1
private def s117 : State := .scan 1089197361 2061630912 37 3
private def z117 : Certificate := (decode 4096 0x3cf787bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf67f7678f0f0f3de7bcf01e78f78f55555555555555e9fbb37bc7879ef3de780f7aaaaaaaaaaab13f763c78f3c7879ef3deaaaaaaaaacde3cf3d563d9bd5555555555567bcf783de3c79e3c7bc1ef3def5555555555555555683fbb3c78f3de3cf1e1e7bcf7aaaaaaaaab43f763cf0f7aac3dbd55555555566f3cf3de7bcf01e78f783def555555555555556e7eecc7879ef1e78f0f7aaaaaaaac0fdd9bc79ef1e79eaaaaaac78f1ef5566f1ef559eaaaaaaaac1e3de3cf55555598f1ef555555).1
private def s118 : State := .power 47356407 85901288 23 1 3
private def z118 : Certificate := (decode 4096 0x78f3c7ab67dd83def559e3c7aab7aaaaab1ef78f1ef1e79e78f783de3c79e3c7bc1ef3de07bd555555555555555555555bdfbb1e78f03de7bcf01e78f78f5555555555559e3de780f3cf555555559e3c07bd555567aaaaaaaaaaaaaaaab67dd8f3de78f1e79ef3de780f3c7bc1ef1e3d5555555555555555f9fbb1e7bc79e7aaaaaaaaaaaab3de78f1e7bc79e3c3cf79ef555555555687eec79e1e7bd556f555555559e3c7aaaaaaaaac79e3de3cf1e3cf1e3de0f79ef03d5555555555555663fbb07bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaad07f7678f0f3c7bcf01e78f783de3c7aaaaaaaaaaaaaaacf1e03cf1ef07bd55555555559e01edeaaaaaaaaaaaaaaaaaaac5f766f79e3c1e7bd57e3fbb378f1e780f3c7bc1ef5555555555757eecdef3de780f3c7bc1ef1e3cf3d5555555555555555697eec78f3de7bcf01e78f783def555555555555555d9fbb1e1e7bcf79e03deaaaaaaaaabd3f76603cf79ef3c1eaaaaaaaacc3c79ef559bcf7bd567bdeaaaaaaaaaaaaaaaab27dd8faaab).1
private def s119 : State := .scan 899771733 1718025760 47 3
private def z119 : Certificate := (decode 4096 0x3c1e78f783de3c79ef55555555555ddfbb78f3cf0f3de7bcf01e78f78f55555555555555e9fbb078f0f3de7bcf01ef555555555555678f03deacf555555555555563c0f3c7bc1ef7aaaaaaab3bf766f3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaadafdd8f03cf79ef3c079e7aaaaaaaaaaaccfdd9bc7879ef3de780f3c7bd5555555555555c9fbb1e78f0f3de7bcf07aaaaaaaaaaacf01e7bcf7aaaaacc3cf7aaaaaaaaaaaaaac0f079ef3de780f3c7bc1ef55555555555555599fbb1e7879e3c3cf79ef7aaaaaaaaab078f0f3deaaaaab3d5555555981e78f0f3de7bcf07aaaaaaaaaaaba3f763cf0f3deaab07bd5bd55555bc79e3c3cf79ef3c3d5555555555591fbb1e3c79e3c3deaaaaaab378f3cf55563cf59eaaaaab0f3c3cf7aaac3dbd555563c78f3deaaacc3cf7aaac79e7aaab1e7adeaaaab1e07ab7acdef5555555).1
private def s120 : State := .scan 38690184519 75593133440 47 2
private def z120 : Certificate := (decode 4096 0xf78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e0f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555557d5feec781eb71fdd8f1e78f1ef07bcf781e079ef3c7bc1e3c7bd5555555555555555555555555557a3fbb1ef7ab11fdd83de3c79e3c7bc1ef3de0781e7bcf1ef0f555555555555555555555555555d0feec78f3c079e3deaaaaaaaeafdd98f79e03cf3d5555555e5fbb79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaab4bf763c79ef3de780f3c7bc1ef7aaaaaaaaaaaaaaaecfdd9e03cf79ef7aaaaab303de7bd5567bcf79e1eaaaaab1ecde7bdeab3def5555555555555555).1
private def s121 : State := .scan 27892923723 54976824320 97 2
private def z121 : Certificate := (decode 4096 0x79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab4dfdd9ef0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1ef5555555555555555555555555555555555555555564bfbb3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03d5555555555555555555555555555555555556b3fbb3c03de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaae47f7607bc78f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaab61fdd8783de3c79e3c7bc1ef3de0781e7bcf1ef5555555555555555555555555581ef1e3cf1e3de0f79ef03c0f3de7bd555555555555555555555556078f1e78f1ef07bcf781ef5555555555555555bc0f3c78f783de7bc0f555555555555560f1e3de0f79ef1eaaaaaaaaaacf03de0f7bd555558f3dbd555555555555555555555).1
private def s122 : State := .scan 899771733 1718025760 31 3
private def z122 : Certificate := (decode 4096 0x1e3cf1e1e7bcf79e03cf1ef07bc0f56f55555555555555555555591fbb3de3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabaeff7678f17eaaaaaab83f763cf78f1e7b1e78f3c7bc1ef1e3cf3d55555555555ddfbb0780f3c7bc1ef1e3cf7aaaaaaaaaaaaaab6bf7678f03de7bcf01e78f7aaaaaaaaaab3c7bcf01e79eaaaaaaab3c783d5559eaaaaaaaaaaaaaaaad9f766f3c78f0f1e79eaaaaf47f763cf3cf01e78f783de3c79ef555555555555555d5fbb0f3de7bcf01e78f783de3c7bd55555555555555557e7eecf1e1e78f79e1eaaaacf3dbd555555555555555563f59f5555).1
private def s123 : State := .scan 26093380257 51540772800 103 2
private def z123 : Certificate := (decode 4096 0x7bc3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad33fdd9ef0f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef5555555555555555555555555555555555555555555555555555555555555555555751feecf001e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd5fdd9e3de0f783c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab89fdd83c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c78f783c7bc0f03cf79e3def5555555555556780f03cf79ef5555555558007aaacf5555555555555555555555555555).1
private def s124 : State := .power 47356407 85901288 19 1 3
private def z124 : Certificate := (decode 4096 0x1ef1ef1e787bd5f3eec1eac78f555555555a7bb78f7bc7879ef3de780f3c7bc1ef0f783de7bd5555633fbb078f783def55555594feecf1eaaaaaaaaaaaaaaaaaaaaaac4fdd8f3de3c7bde7bcf1ef0f5555556ebfbb1e781ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaba1fdd81e78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaaacefdd9e3c3cf1ef3c079e3de0f7aaaaaaaaaaaacf1e03cf1ef55555556f5555555555555557cfbb3c78f0f3c3cf1e1e7bcf7bd55555555583c7879ef5555559eaaaaac79e0f6f55bd55555555555569eedef1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab40ff763de1e7bcf79e03cf1ef07bc78f7aaaaaaaaaaaaaaaaaaaf4fdd9e3c3cf3f555557c7eedf55a7bb).1
private def s125 : State := .scan 13686001623 24825489656 19 4
private def z125 : Certificate := (decode 4096 0xf78f79ef5c1fbb1e78f1e3de7aaaaab078f78f3d5555563c3deb3dbd55555555569eecf1ef79e3c7bc79eaaaaaab27dd83de78f1e7b1e7bdeaaaaaaaaacf1e3c7879ef7aaab1e7aaaaaaadeaaaaac079ef3c78f78f3def5555555555583cf78f7aab43f7678f1ef7aaaaaab3c78f556f555581e1e7bc7bd5555bbeec1ef1e7bc7aaaaaad5f763cf555559e07bd56f56f55560f3dbd56f55555).1
private def s126 : State := .scan 567 968 17 5
private def z126 : Certificate := (decode 4096 0x3d9ff674ff89ff01ef5583def55bd558f7ac1f763def0f556dbfbb3def3c7bc1ef1e3cf1e3de0f79ef03c0f555555555555555555555555bdfbb3de7bcf01e78f783de3c79ef5555555555555555697eec787bc79e3c3cf79ef555555555687eede3cf0f7aac7bd5555555555558f3de79e3c3cf79ef3c1eaaaaaaaaaaae8fdd9ef3de3cf1e1e7bd55555555607eec7878f3def5555879ef555bd5555559ef3c7bc79ef1eaaaaab57dd8f3d5559ef55555e3fed1ff555670ff81ff3bfde78dfeaad8fddd7f8f78f78f3de3cf555555572fbb33317faaaaab67fab379e3de7bcf1e7aaaaae1f761e7bcf1e7aaaaaab1e787b1eaac1eadeaaaaaac079ef0f7af5f763cf55555563cf1eb7aaaac3cf7aaadeaaadec9fe47f8f58f3cf6f55563cf79e7aadeb33d9eb7aaab7aaab07f9bfaab2fe4fe3fbbf1e66f555558fd67d5).1
private def s127 : State := .power 95823 177144 43 1 3
private def z127 : Certificate := (decode 4096 0x3c7bdeaaab1ef55583c3c7bd55bdeaaab1e3de3cf7ab7aaaaab1e7aaab3c78f78f3def559eaaaaab31e3deaaaac1e1edeaaacc78f78f3de3deaaaaade3cf78f3d555556f1e7bdeab3deaaaaaac78f78f3de3cf5555559bc1ef5667bd5bd555558f1eaaab).1
private def s128 : State := .scan 161078463 305219112 43 3
private def z128 : Certificate := (decode 4096 0xf1e1e3d5e1fbb783deacf55555559e3c7bc79ef1e7bd55559ef1ef5587b7aaaaaaaaab3cf79e03cf1ef07bc78f3cf5555555555555555797eedef3de780f3c7bc1ef1e3cf3d55555555555555555c5fbb1e3de3cf1e1e7bcf7bd555555555e1fbb7bc79e3c3cf79ef7aaaaaaaaaad0fddbc79ef1e79eaaaab1e3deaacc3deab1e7aab1ef6f555555555678f1e79ef1e7bd55557efbb78f3de3deaaacf3dbd55555563c78f3de3cf7aaaaab77dd9bc79ef1ef55563deb37bdbd55555563c7bd5555).1
private def s129 : State := .power 3545451 6731472 43 1 2
private def z129 : Certificate := (decode 4096 0x3c78f787bde1fbb3d5555556678f1ef0f3de7bcf01e78f7aaaaaaaaaaaabd3f766f1ef1e78f0f3de7bcf5555555555e1fbb1e3cf1e1e7bcf7aaaaaaaaab378f3cf558f66f5555555555679e78f783de3c79e3c7bc1ef3de079eaaaaaaaaaaaaaaaaaaaaaaeefdd8f1e3c3cf79ef3c079e7aaaaaaaaaaaab93f763c3cf79ef3c079e3d555555555555727eede3c3cf79ef3c079ef555555555555627eede1ef1e78f0f3de7bd555555555a1fbb37bc79e3c3cf79ef3d5555555555a1fbb3de3cf1e1e7bdeaaaaaaaacde3cf1e1e7aaaaaaacc1ef56678f556799eaaaaaaaaaab).1
private def s130 : State := .power 3545451 6731472 41 2 2
private def z130 : Certificate := (decode 4096 0x3cf1e3de1fe3f767bcf5555555559bde3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab40ff7678f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad37f7678f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab71fdd8f1e7bcf79e03cf1ef07bc78f7aaaaaaaaaaaaaaaab0bf7679ef3de780f3c7bc1ef3d555555555555556e7eede3cf1e1e7bcf79e03cf5555555555557c7eecf3cf1e1e7bcf79e1eaaaaaaaaaaba3f7661e78f0f3de7bdeaaaaaaaaacc79e3c3cf7bd55555583c3deaaab31eaaaaaaaaaaab).1
private def s131 : State := .power 95823 177144 37 3 3
private def z131 : Certificate := (decode 4096 0x78f1e0f0f7aaad4fddbc0f3deaac8fdd9ef0f6f55555555560f1ef07bc7bd5559ef0f6f5555555563c3c1ef56f556f5555558f3c78f787e4fdd9ef0f6f555555555598f1e3de0f7ae8fdd9ef0f6f55555555567bc1ef1e3cf1e3de0f79ef03c0f3de78f7bd5555555555555555555555555643fbb1e3cf0f3de7bcf01e78f7aaaaaaaaaaaaad4fddbc78f3c7879ef3def55555555591fbb3de3cf7ab7aaaaaaaaab3c787b378f3de3cf1e1ef555555559ef1ef6f5555555563c3deb78f3deadeaadeaaaaab).1
private def s132 : State := .scan 95823 177144 37 4
private def z132 : Certificate := (decode 4096 0x13f987f3bf078f7bd5556663c7bc79e3c3cf79ef3d555555555787eecde0f78f3deaaaaccf78f3c7aaaaab3de3cf3d55566f1e67adeaaaaaaaac79998f787b7aab78f3d6f556f0f66f6f556f7aaaaaab078f0f78f7aab43f76f07bc7aaacf7bd555555560f1ef07bd59ef7aaaaaaac78f5555667ecdf1eccf58f56f555).1
private def s133 : State := .scan 2970513 5668608 59 3
private def z133 : Certificate := (decode 4096 0x3de0f78f3c787bd555555567879ef55587b7aaaaab78f3de3cf1e1e7aaaaaaaab1e3cf7aaab30f3deaab1e79eaaac79eb3deaaaaaade0f78f3c787bd5555555667bc79e3c3cf7aaaaaaaaacf78f3cf55559bc79e3d55561eccf7ab3cdeaaaaaade0f0f56f5599ef1e7aaacde3deab1e7aab1eaab3cf6f6f59bd555).1
private def s134 : State := .power 2970513 5668608 47 1 2
private def z134 : Certificate := (decode 4096 0xf1e3c3cf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaaaaf6fdd81e78f783de3c79e3c7bc1ef3def555555555555555555555cdfbb78f3cf79ef3c079e3de0f79eaaaaaaaaaaaaaab73f763c3cf79ef3c079e3de3d55555555555557a7eecc7879ef3de780f3c7bd5555555555556a7eec7879ef3de780f3c7aaaaaaaaaaaaae4fdd8f3c7879ef3de781eaaaaaaaaaaac1e1e7bcf79e1eaaaaaaaaacc079ef3deaaaab307b33deaaaaaaaaaaaaab1e3c079e3de0f78f1e78f1ef07bdeaaaaaaaaaaaaaaaaaaab1bf766f03cf79ef3c079e3de0f7aaaaaaaaaaaaaabb3f7661e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaaaccfdd9e3c3cf79ef3c079e3def55555555555555c9fbb379e3c3cf79ef3c079eaaaaaaaaaaaaf8fdd83c7879ef3de787aaaaaaaaaab33c7879ef3de781eaaaaaaaaaaacf1e1e7bcf79eaaaaaaacc7879ef7aaaacdeaaaaaaaaaab).1
private def s135 : State := .scan 127732059 249418752 67 2
private def z135 : Certificate := (decode 4096 0x1ef01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaafafdd9bcf01e78f783de3c79e3c7bcf5555555555555555555d5fbb3de7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaaad2fdd9bcf79ef3c079e3de0f78f1e7aaaaaaaaaaaaaaaaac2fddbcf79ef3c079e3de0f78f1ef55555555555555555f9fbb0f0f3de7bcf01e78f78f55555555555555e9fbb37879ef3de780f3c7bc3d55555555555555e9fbb3c7879ef3de780f3c7aaaaaaaaaaaaab31e1e7bcf79e07aaaaaaaaacc3cf79ef3d555663cf7aade7bdeaade7bcf555bcf7bd5667bd5555555555).1
private def s136 : State := .power 2970513 5668608 43 2 2
private def z136 : Certificate := (decode 4096 0x3c78f78f5555559e3c7bc78f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaad47f76f1e079e3de0f78f1e78f1ef07bcf7bd55555555555555555555737eecf7bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaad2fdd8f1e7bcf79e03cf1ef07bd55555555555555d9fbb3c7878f3def556f3def555555555555555559e3c78f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab71fdd9bc781e78f783de3c79e3c7bc1ef3def555555555555555555555cdfbb3de780f3c7bc1ef1e3cf1e3def555555555555555555757eecdef3de780f3c7bc1ef1e3cf3d5555555555555555697eec78f3de7bcf01e78f783def555555555555555d9fbb1e1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f76603cf79ef3c079e7aaaaaaaaaaab30f1e7bdeaacde7bdedeaaaaaaaaaaaaaaaab).1
private def s137 : State := .scan 4993432353 9767011584 59 2
private def z137 : Certificate := (decode 4096 0x1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafe7f760f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03d5555555555555555555555555555555555556b3fbb78f3de0f78f1e78f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaaaaaaaaaab41fdd9e79e3de0f78f1e78f1ef07bcf781ef5555555555555555555555ddfbb303cf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaaaab5bf76079e3de0f78f1e78f1ef07bcf7bd55555555555555555555737eec7bcf79e03cf1ef07bc78f3c7aaaaaaaaaaaaaaaaab4bf761ef3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaaac2fdd980f3de7bcf01e78f783deaaaaaaaaaaaaaaacc0f79ef3c079e7aaaaaaaaab31e7bcf01ef5555555bcf79e03cf555555563de780f7aaaaaab33de783d5559ef55555555555555).1
private def s138 : State := .scan 2970513 5668608 41 3
private def z138 : Certificate := (decode 4096 0x3c78f78f3de7aaaaaaaae9f7667bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaee5ff763c9fd555d3eecc7f3de0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e783d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555e97fbb3de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1ef555555555555555555555555555555555555555555555555555555555555555555555555555557a9feec78f3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaab11fdd9ef1e3cf1e3de0f79ef03c0f3de78f783cf55555555555555555555555555588feec1ef1e3cf1e3de0f79ef03c0f3de78f783d555555555555555555555555555d0feede5faaaaaac7e3cccc7d5555).1
private def s139 : State := .scan 109908981 215407104 83 2
private def z139 : Certificate := (decode 4096 0x1e3cf1ef07bc78f3c78f783de7bc0f55555555555555555555559dfbb31e780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb30f7bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaab8bf7663cf79e03cf1ef07bc78f5555555555555556f3de780f3c7bc1ef1e3d555555555555555bcf79e03cf1ef07bc78f7aaaaaaaaaaaaaaaade7bcf01e78f783def555555555555667bcf01e78f783def55555555555803cf1ef1eaaaaaaab301e78f7bd555555601edecf5bd55555555555).1
private def s140 : State := .scan 109908981 215407104 59 2
private def z140 : Certificate := (decode 4096 0xf3cf5671feecf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaace3fdd8f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f3d5555555555555555555555555555555555555555555555555555555555555557e1feede3def3de0781e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaaaaaaab79fdd983de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab59fdd9e78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555713fbb379e3cf1e3de0f79ef03c0f3de78f783c78f1ef1ef555555555555555555555555555555598feecc0f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555703fbb378f783de3c79e3c7bc1ef3de0781e7bdeaaaaaaaaaaaaaaaaaaaaaaaab01fdd9f555555).1
private def s141 : State := .scan 92085903 175903992 43 3
private def z141 : Certificate := (decode 4096 0x1e3c7bc79ef7aaaaaaaaccf1e3cf1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01ef5555555555555555555555555555555555653fbb378f1e78f783de3c79e3c7bc1ef3de079eaaaaaaaaaaaaaaaaaaaaaab3bf76780f3c7bc1ef1e3cf1e3de0f79ef5555555555555555555558dfbb37bde780f3c7bc1ef1e3cf1eaaaaaaaaaaaaaaaacafdd8f79ef3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaaabf3f760f3de7bcf01e78f783deaaaaaaaaaaaaaaecfdd980f3de7bcf01e78f7aaaaaaaaaaaab30f1e7bcf07aaaaab379ef3d6f555555555555555559e3c7bc79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaaf2fdd9ef1e7bcf79e03cf1ef07bd55555555555555d9fbb1e3c3cf79ef3c079e7aaaaaaaaaaaab93f7678f0f3d555555555555598f1ef1ef78f3c7879ef3deaaaaaaaaad0fdd9ef1e78f0f7aaaaaab07bd5bd555559bc78f1ef5566f1e7aab1ef6f555607ab7acdef55555555).1
private def s142 : State := .scan 92085903 175903992 37 3
private def z142 : Certificate := (decode 4096 0x1e3de3cf78f3cf55555555abeecde3de3cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e3d55555555555555555555555555555555555555555555555fafeecf7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79ef55555555555555555555555555555555555555570bfbb378f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaad47f7603de3c79e3c7bc1ef3de0781e7bcf1ef0f555555555555555555555555555d0feecc3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaab7bf7661e3de780f3c7bc1ef1e3cf3d555555555555555657eecde7bcf01e78f783de3c79eaaaaaaaaaaaaaacf01e78f7bd55583deab37aaaaaaaaaaaaaaaaaaaae5f767bc78f78f3c79e3c7bc1ef3de0781e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab31fdd9ef78f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555580feec780f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaab1bf7678f0f3de78f01e79eaaaaaacf55555555555555556cfbb37d5).1
private def s143 : State := .power 95823 177144 31 1 3
private def z143 : Certificate := (decode 4096 0xf1ef1ef1e7bc79e3c3c7bd95fbb79ef7aaaaaaaaaaaaaab97dd9e3c78f787b3cf3c3d55757eec3cf79ef7aaabf3f7678f0f1edeaaaaaaaaaaaaaab078f787bcf79e1eaaaab8bf7679e1e7bcf7bd55555e9fbb0f1e1e7bcf7aaaaaab13f7679eaaaaaaaaab1e1e1ef1e78f0f3de7bd555555555a1fbb3c3cf1e1ef55555560f7ab7aaaaab783c3deab1ef55567bd5555555555997eac79e3de3cf78f3d555555562fbb3c7bc78f3c7879e1e0f783de3d555555555555555556d9feede3c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1ef5555555555555555555555555555555555555555555572bfbb3de3c7bc78f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaf87f7678f0f1e7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaaab79e3c079e3de0f78f1eaaaaaaaaaaaaac01e78f783def5555555555803c7bd5561eb7aaaaaaaaaaaaaaaaaaaab17dd98f0fd55f3eecfaab).1
private def s144 : State := .scan 2778867 5314320 47 3
private def z144 : Certificate := (decode 4096 0x1ef5598f1e79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555557e3fbb378f079e3de0f78f1e78f1ef07bcf78f5555555555555555555556b7eec3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaadafdd9bde7bcf01e78f783de3c79e3d55555555555555555a5fbb1e3cf79ef3c079e3de0f79eaaaaaaaaaaaaaaaecfdd81e7bcf79e03cf1ef1eaaaaaaaaaaaaaccfdd980f3de7bcf01e79eaaaaaaaaaaacc3c79ef3c3d555566f3def6f555555555555555598f1ef1ef3c7879ef3de781eaaaaaaaaaaad8fdd83cf1e1e7bcf7bd55555555647eecde3cf1e1e7bcf7bd5555555558f3c7879eaaaaac7b31eaaaaaaacde0f0f3deaab0f6f555667bc79e7aaaacde3cf1eaaab0f667bd59e6f555567bc79eaac79eb3d5566f1e67adeab3d5555555).1
private def s145 : State := .scan 119491281 233830080 67 2
private def z145 : Certificate := (decode 4096 0x1ef78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaab91fdd987bc78f3c78f783de7bc0f03cf79e3de0f3d5555555555555555555555555556c3fbb3de3de0f78f1e78f1ef07bcf781e079ef555555555555555555555555603fbb378f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaaacefdd83c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaadafdd9bcf01e78f783de3c79e3c7bcf5555555555555555555d5fbb3de7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaaad2fdd98f3cf79ef3c079e3de0f7bd55555555555555b9fbb30f3de7bcf01e78f5555555559bcf79e07aaaacf3d555555555555).1
private def s146 : State := .power 2778867 5314320 41 2 2
private def z146 : Certificate := (decode 4096 0xf1ef1e7bd555558beeccf1ef1e0f79e3deaaaaaaac93fdd9bc79ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f0f555555555555555555555555555555555555555dcfeecf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e0f555555555555555555555555555555555793fbb379e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaab31fdd8f1ef07bc78f3c78f783de7bc0f03cf79ef5555555555555555555555555703fbb0f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaabbbf7660079e3de0f78f1e78f1ef07bdeaaaaaaaaaaaaaaaaaaab1bf7661e3cf79e03cf1ef07bc78f7aaaaaaaaaaaaaaaacde7bcf01e78f783def555555555559e03cf59ef5555555555555555555562fbb).1
private def s147 : State := .scan 102818079 201944160 71 2
private def z147 : Certificate := (decode 4096 0x1e78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c3d5555555555555555555555555555555555555555555555555555556fbfbb3781ef3de0781e7bcf7aaaaaaaaaaaace7f766f07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab99fdd9ef1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab49fdd98f3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaab11fdd9879e3cf1ef07bc78f3c78f783de7bc0f55555555555555555555559dfbb379ef3c079e3de0f78f1e78f1ef3d55555555555555555567803cf5599e3de0f78f1e7aaaaaaaaaacf1ef07bdeaaaaacc7bcf555555555555555555).1
private def s148 : State := .power 2778867 5314320 37 1 2
private def z148 : Certificate := (decode 4096 0xf7bc79ef1eaaaab37ddbde3de1e78783de0f7bd55555555555c17fbb3de3cf03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf97f7678f0f3de783cf1ef07bc78f3c78f783de7bc0f55555555555555555555557b7eecf0078f783de3c79e7aaaaaaaaaaacf1ef079edeaaaaaaaaaaaaaaaaaaaaaaacdf7663c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555d3bfeecde3c79ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab68ff767d5556afbb).1
private def s149 : State := .scan 86144877 170058240 127 2
private def z149 : Certificate := (decode 4096 0x7bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3d5555555555555555555555555555555555555557f3fbb3c7bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab39fdd98f783de78f3c78f783de7bc0f03cf79e3de0f1e3c7bc79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc7f763c79e3c7bc1ef3de0781e7bcf1ef078f55555555555555555555555558f3c78f783de7bc0f03cf79e3de0f1eaaaaaaaaaaaaaaaaaaaaaaac1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaacc0f783de7bc0f03cf79e3def55555555555555555663de0f79ef03c0f7aaaaaaaac781ef55559bc0f3d555607bdbd555555555555555555555).1
private def s150 : State := .scan 6805445283 13604659200 2647 1
private def z150 : Certificate := (decode 4096 0xf07bcf0f1e3cf79e3c3cf78f07bc1e1e780f0781ef1e7bc03c079e3c3c79e00f0f078f1e1e0f03c079e3c7bc000f783c3cf01e78781e3c0f3c7801e0f78078003cf781e3cf03c7879e1e003de7bc0f0003de3c78f3c7bc0f3c0f783de01ef00f1e007807879ef3de003c3c0f1e0f79e3de3c1ef03c1ef0780f1e78f0f1e3c03c0f79e03c79e1e0f0f1e3c0078f783c079e3c01ef0780f3de0f01e787803cf1ef3c7bc0f3c00f001e07bcf1e3de3c007bc78078f03de3c0f00f79e3c079ef007800783c7bc1ef07bc1e3de0f783c7878000f0f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555).1
private def s151 : State := .scan 86144877 170058240 79 2
private def z151 : Certificate := (decode 4096 0x3c00f3c787807bcf0f00f79e1e3c79e07bc0078f78f3c780f1e7bc79e3c0f1e3c079e3c0f0f1e78003c01e0f0f3c7bc7800f03de01e1e781e01faaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc21ffdd9ef79e3c7878f1e003deaaaaaaaaaaaaaaac10ffdd98f3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade1ff7661e7878f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae13fdd9bcf7bc78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e0f5555555555555555555555555555555555555555555555555555555fefeecf01f555555555555).1
private def s152 : State := .scan 2337027147 4474657440 37 3
private def z152 : Certificate := (decode 4096 0xf7bc787879e1e78f07aaaaaaaaaaabd6ff767bc79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab4dfdd9e3c3cf79e3c7bc1ef1e3cf1e3de0f79ef03c0f555555555555555555555557f7eecf0078f783de3c79e3c7bdeaaaaaaaaaaaaab3c7bc1e1e3d5567aaaaaaaaaaaaaaaaaaaaaaaacdf767bc7bc79ef1e78f0f3d5555555555572fbb378f1ef1ef1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01ef5555555555555555555555555555555555d4feecf787bc78f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaab61fdd8f3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaaaeefdd9e3c3cf79e3c079e3deaaaaaaacf03d5555555555555555557cfbb078f78f3de3d5555555663c3c3d9e7bdb1fbb0f6f5555566f1e3deb378f3c787bd5555558f3deadeaaac7bd66f1ef6f55bd555555555).1
private def s153 : State := .power 95823 177144 29 3 3
private def z153 : Certificate := (decode 4096 0x1ef1e1e7bcf7bd555555c9fbb1ef78f3de3cf1e1e7bcf78f6f555555555555559beecf0f1ef1e7bc1ef5ddfbb3c7878f3de787aaaaade79edeaaaaaaaaaaaaaaaf9f760f1ef079eafefdd9e780f7aaaafafdd87bcf79e0f55555717eecf1e1e7bcf7bd55555555555555563c3c0f0f3de7bcf07aaaaaaaaab93f7678f3c7879ef3de787aaaaaaaaaaae8fdd83c7879ef3deaaaaaaadeaaaaade0f0f3c787bd55555583deadeaaacf07b7aadeaaaaaaaaaaade3c3cf79e1e3cf1e1e78783de0f78f3c7879ef3cf55555555555555555555555557d9feecf00f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3d555555555555555555555555555555555555555555555567bfbb3c7bc1e7bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade7f7601ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad67f7607bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab69fdd9e3c7bc1e3de0781e7bcf1ef078f1ef5555555555555555559e03c0f3de78f783cf5555555555555580079ef3c7bc3d55555555581e78f7ab7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab93f763eab).1
private def s154 : State := .scan 2203929 4251456 73 3
private def z154 : Certificate := (decode 4096 0x3c3cf79e03cf1ef07bc78f3cf55555555555555555a5fbb37bcf79e03cf1ef07bc78f3cf55555555555555555717eecf79ef3de780f3c7bc1ef1e3d5555555555555555f9fbb31e1e7bcf79e03cf1ef1eaaaaaaaaaaaaab30f3de7bcf03d5555566f3de7adeaaaaaaaaac1e3c3cf79ef7aaaaaaaaccf3c3cf79ef3c079e3deaaaaaaaaaaaab53f7663c3cf79ef3c079eaaaaaaaaaacc3cf79ef3d5566f3de7adeaaaaaaab3c079ef3de783d555555559878f3deab379eaaaaab31e1e3d9bd5559bd5555).1
private def s155 : State := .power 2203929 4251456 67 1 2
private def z155 : Certificate := (decode 4096 0x3c7bc1ef1e3cf1e3de0f79ef03c0f3de7bd555555555555555555555555683fbb0079e3de0f78f1e78f1ef07bcf7bd55555555555555555555737eecf1e1e7bcf1e03cf3d5555559e0f5555555555555599e0f78f1e78f1ef07bcf781e079ef3c7bc3d55555555555555555555555555743fbb37bc7bc1ef1e3cf1e3de0f79ef03c0f3def555555555555555555555555580feec01e78f783de3c79e3c7bc1ef3def555555555555555555555cdfbb301e78f783de3c79e3c7bc1ef3def555555555555555555555637eecf79e03cf1ef07bc78f3c78f7bd555555555555555555d5fbb31ef79ef3c079e3de0f78f1e7bd5555555555555555717eecc3cf79ef3c079e3de3d555555555566f3de780f3d555559e7aaaaaaaaaaaab).1
private def s156 : State := .scan 2203929 4251456 59 3
private def z156 : Certificate := (decode 4096 0xf78f3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3d55555555555555555555555555555555555555555555555555d6feec1e079ef3c7bc1e7aaaaaaaaaaaad97f766f0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03d555555555555555555555555555555555555ecfeec79e3cf1e3de0f79ef03c0f3de78f783c78f1ef1ef555555555555555555555555555555598feec1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaabe1fdd983c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaabfbf7661e1e03cf1ef07bc78f3c78f7bd555555555555555556d7eecde7bcf01e78f783de3c79ef5555555555555559e03cf1ef0f5555583de3d5559bd5555555555555555559bc3f3de1e78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaaabdbf763def3c079e3de0f78f1e79eaaaaaaaaaaaaaaab2bf763cf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaad2fdd983cf79ef3c079e3de0f7bd55555555555555b9fbb30f1e7bcf01e79eaaaaaaaacde7bcf03d55567aaaaaaaaaab37d555).1
private def s157 : State := .scan 4868479161 9595536192 73 2
private def z157 : Certificate := (decode 4096 0x3cf1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad9dff763de7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab4eff7678f0f01e7bcf1ef5555556abfbb379ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab59fdd9e03cf78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaac47f760f78f1e78f1ef07bcf7aaaaaaaaaaaaabe1fdd98f783de3c79e3c7bc1ef3de07bd5555555555555558f1e78f1ef07bcf781eaaaaaaaaaaaaac79e3c7bc1ef3def555555555678f5555555555555555555555555).1
private def s158 : State := .scan 94768947 187064064 127 2
private def z158 : Certificate := (decode 4096 0xf3de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f555555555555555555555555555555555555555773fbb3c1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad67f7663de0f78f1e78f1ef07bcf781e079ef3c7bc1e3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e3cf1e3de0f79ef03c0f3de78f783c7aaaaaaaaaaaaaaaaaaaaaaaaac79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaab078f783de7bc0f03cf79e3de1eaaaaaaaaaaaaaaaaaaaacc0f783de7bc0f03cf79e3deaaaaaaaaaaaaaaaab31ef07bcf781e7aaaaab1e07bd55566f03cf555583d55555555555555555555).1
private def s159 : State := .scan 7486746813 14965125120 1867 1
private def z159 : Certificate := (decode 4096 0x3cf79ef0781e3c7803de01ef001e3c3c79ef3c3c783de0f01e0f1e07bcf783c0f7807bc79ef0787803c003cf1e1e01ef3c3c03de7878f1e781ef001e3de3cf1e03c79ef1e78f03c78f01e78f03c3c79e000f00783c3cf1ef1e003c0f7807879e0780f07bcf0f1e3cf79e3c3cf78f07bc1e1e780f0781ef1e7bc03c079e3c3c79e00f0f078f1e1e0f03c079e3c7bc000f783c3cf01e78781e3c0f3c7801e0f78078003cf781e3cf03c7879e1e003de7bc0f0003de3c78f3c7bc0f3c0f783de01ef00f1e007807879ef3de003c3c0f1e0f79e3def55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555).1
private def s160 : State := .power 2203929 4251456 43 1 2
private def z160 : Certificate := (decode 4096 0x7bcf1e1e7bcf0f01e7bcf01e3deaaaaaaaaaaaafc3fdd9e01e079ef3c7bc1e3c78f78f3de0f01e7bcf3d5555555555555555555555555558afeecf1ef079e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab49fdd83cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf1fdd83c78f783de7bc0f03cf79e3de0f1e3c7bc7bd5555555555555555555555555555678f1ef078f781e079ef3deaaaaaaaaaacf01e079ef55555556001eaab7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab63f7667bc0f0781e1e01e03c3f555555555555555555577d7feecf7878f03cf1ef07bc783de0f78f0079ef3c78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab577fdd98f3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafc1ff7661e79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf5555555555555555555555555555555555555555555555555555555555555555555559c7fbb379ef78f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3def5555555555555555555555555555555555555555555555555555567bfbb3c07d555555555555d1fbb).1
private def s161 : State := .scan 3704804649 7325258688 109 2
private def z161 : Certificate := (decode 4096 0x3de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555f57fbb3c07bcf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae43fdd9e3de0f78f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab65fdd8f7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79ef55555555555555555555555555555555555555570bfbb1e78f1ef078f781e079ef3c7bc1e3c78f78f3def555555555555555555555559e03c0f3de78f783c78f1ef1ef5555555555555555555580079ef3c7bc1e7aaaaaaaaaaac0f3de78f3dbd555555555555555555555555555555555).1
private def s162 : State := .scan 81545373 161555328 199 2
private def z162 : Certificate := (decode 4096 0x1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f0f555555555555555555555555555555555555555555555555fafeec0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f1e78f783c78f1ef1e7bc1e03cf79e03c783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab379e1e0f1e3c7bc79ef0780f3de780f1e1eaaaaaaaaaaaaaaaaaaaaaaaaaacde0f1e3c7bc79ef0780f3de780f1e0f55555555555555555555555555601e3c7bc79ef0780f3de780f55555555555555555555981e3de3cf783c079ef3c3d5555555555555555663c7bc79ef0780f3d55555555563cf783c079eaaaaaaaac783c1eaaaaacde0f03d5555583d55555555555555555555555).1
private def s163 : State := .scan 81545373 161555328 157 2
private def z163 : Certificate := (decode 4096 0xf078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3d555555555555555555555555555555555555555555555555555555555555555555555555827fbb1e0f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab28ff761e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01ef555555555555555555555555555555555555555555555555555555555555555847fbb303cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3cf555555555555555555555555555555555555555555555555555555555555f07fbb31ef07bde3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf37f763cf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bd5555555555555555555555555555555555555555555555571bfbb37d5555555555).1
private def s164 : State := .scan 8888445657 17771086080 3079 1
private def z164 : Certificate := (decode 4096 0x1e78f003c1ef00f00079ef03c79e078f0f3c3c007bcf781e0007bc78f1e78f781e781ef07bc03de01e3c00f00f0f3de7bc0078781e3c1ef3c7bc783de0783de0f01e3cf1e1e3c780781ef3c078f3c3c1e1e3c7800f1ef0780f3c7803de0f01e7bc1e03cf0f0079e3de78f781e7801e003c0f79e3c7bc7800f78f00f1e07bc781e01ef3c780f3de00f000f078f783de0f783c7bc1ef078f0f0001e0f783c3c783c01e3c0f03de00f1e78f1e00f783c078f3de78007bc0f1e01e1e3c7803c03de78f78f1e0f1e0781e00f78f3c01e1e001e7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555).1
private def s165 : State := .power 2203929 4251456 37 1 2
private def z165 : Certificate := (decode 4096 0xf01e78f783de3c79e3c7bc1e7bc1e03cf79e1eaaaaaaaaaabd0ff7679ef1e7bc1e03cf79e7aaaaaaaaaaaaae83fdd80f1e3c7bc79ef0780f3de7bd555555555555555567bfbb03cf79e3c0f1e3c7bc79ef1eaaaaaaaaaaab078f1e3c3cf7bd55583def559e7b7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1bf766f78f01faaaad7e7ff76780f781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacb1ff767bc78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaea1ff7663de0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f7bd555555555555555555555555555555555555555555555555555555555555555555555555555556e9feec7d55555555555595fbb).1
private def s166 : State := .scan 68321799 136046592 499 2
private def z166 : Certificate := (decode 4096 0xf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab000f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7bd555555555555555555555555555555555555555555555555583c78f78078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f1ef03cf781e0f79e3c7bc0f3c78787aaaaaaaaaaaaaaaaaaaaaaac1ef03c1ef3c78f781e78f0f555555555555555555567bc007bcf1e3de079e7aaaaaaaaaaaab07bcf1e3cf6f55555555555555555555555555555555555555555).1
private def s167 : State := .scan 68321799 136046592 439 2
private def z167 : Certificate := (decode 4096 0x3c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555566dfeecf1e07bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c07bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555559e3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556781e07879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555559e1f555555555555555).1
private def s168 : State := .scan 68321799 136046592 397 2
private def z168 : Certificate := (decode 4096 0x78f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf41ff767878f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab807fdd83def3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e0f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555558f7fbb07bc7d5555555555).1
private def s169 : State := .scan 68321799 136046592 331 2
private def z169 : Certificate := (decode 4096 0x1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3def555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555bb3feec783de78f0f1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba47fdd8f3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3cf555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556f0ffbb3c787d5555555555555555).1
private def s170 : State := .scan 68321799 136046592 283 2
private def z170 : Certificate := (decode 4096 0x1e1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f01e3cf79ef0781e3c7803de01ef001e3c3c79ef3c3c783de0f01e0f1e07bcf783c0f7807bc79ef0787803c003cf1e1e01ef3c3c03de7878f1e781ef0f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555a91ffbb0780f3de03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783cf55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555e2bfeecf01f555555555555).1
private def s171 : State := .scan 68321799 136046592 271 2
private def z171 : Certificate := (decode 4096 0x1ef0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f01e3cf79ef0781e3c7803de01ef001e3c3c79ef3c3c783de0f01e0f1e07bcf783c0f7807bc79ef0787803c003cf1e1e01ef3c3c03de7878f1e781ef001e3de3cf1e03c79ef1e78f03c78f01e78f03c3c79e000f00783c3cf1ef1e003c0f7807879e0780f07bcf0f1e3cf79e3c3cf78f07bc1e1e780f0781ef1e7bc03c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab733ff763de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f03de0f0f1e3c7803c79ef03c1e078780780f1e7bcf783c0f1e3c01ef00f7800f1e1e3cf79e1e3c1ef0780f078f03de7bc1e07bc03de3cf783c3c01e001e78f0f00f79e1e01ef3c3c78f3c0f7800f1ef1e78f01e3cf78f3c781e3c780f3c781e1e3cf0007803c3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555909ffbb3df555).1
private def s172 : State := .scan 1165878441 2253271680 43 3
private def z172 : Certificate := (decode 4096 0x3de1e7bcf07879e1e78f03de07aaaaaaaaaaaaaaabd6ff7678001e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad23fdd9e3de0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad57f7603c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba5fdd83de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac17f7678f1ef078f781e079ef3c7bc1e3c78f78f3de3d555555555555555555555556780f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaab000f3de78f783c78f7aaaaaaaaaaaaab03cf79e3c1eab7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd3f763cf1e1e7bd555556c7eecc7878f3de3cf1eaaaaaaacde3cf7bc7bc1ef3de0781e7bcf1ef078f1e3de3cf783c07bd555555555555555555555555555555555753fbb1e7bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555623fbb3c7879ef3c780f3c7bc1ef1e3d55555555555559e00f1ef555bd5555555555555558f1eab378f3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaaaeefdd9e3c3cf79e3c079e3deaaaaaaacf03d55555555555563cf1e1e7bcf1e03deaaaab3d55555555bd555555555).1
private def s173 : State := .scan 26815204143 51825425784 43 3
private def z173 : Certificate := (decode 4096 0xf7879ef3de780f3c7aaaaaaaaaaaaf4fdd9e79e3c3cf79ef3c079e3def5555555555555555d1fbb1e1e3cf78f3c7879ef3c1e78f78f555555edfbb3c01e7aacf555555555555555555bc1ef07bdeac47f7678f0f0f79e03cf1ef55555555797eede78f01e78f7aaaaaaab0079e7aaaaab00f67aaaaaaaaaaaaaaaacf03cf1ef07bd555555ddfbb3c7878f3de780f3c7bd555555555bcf1e03cf3d555555803deaaab03d55555555555560f1e1e3cf79e03cf3d55555555bcf1e03deaaaab01eaadeaaaaaaaab3c7879ef555555555555555).1
private def s174 : State := .power 95823 177144 23 3 3
private def z174 : Certificate := (decode 4096 0x7bde3c7bd5c0feecf3f55575eedef1e3de0f78f1e78f1ef078f783de3cf1e1ef55555555557e5feecf079e1e0f783de3cf1ef555555555555555a17fbb01e3c3c78f3c7879e1e0f783de3d555555555555555555555fa7fbb03cf79e3cf01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef55555555555555555555555555555555c47fbb078f1e3c3cf783c079ef3c078f07bcf1e1e3c79e3c3cf3d55555555555555555555555555555555583de0f01e7bcf01e3c1ef3c7878f1e78f0f3cf555555555555555555555555555555559e0780f3de780f1e0f79e3c3c78f3c7879ef55555555555555555555555555555583c079e3c078f07bcf1e1e3c7bd555555555555555567801e0f79e3c3c7aaaaaaaaaab1e0f79e3cf555555555555555555555555555555555555555555555555555555555703fbb3cf7bd5e5fbb37d555d7bb).1
private def s175 : State := .scan 1820637 3542880 101 3
private def z175 : Certificate := (decode 4096 0x3cf079e7aaabdbf767807b7aaaaaaacf1ef5580feeccf7879e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaaaf6fdd9e03cf1ef07bc78f3cf555555555559e3de0f78f1e7bd5555555558783de3c7bd5555556f03deb7bd5555555555556f3de0f3c7bc1ef1e3cf1e3de0f79ef0f5555555555555555555555adfbb3c079e3de0f78f1e78f5555555555560f783de3c79ef555555555663de0f555555555555bcf783cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaad6fdd9e03cf1ef07bc78f3deaaaaaaaaaacf1ef0f5555555555599ef3c079e3de0f78f1eaaaaaaaab3c7bc1ef1e3deaaaaaaaaac1ef07bdeaaaaac7bc1ef3d5555563de0f7bd5556f3d555555559e03c3d63d5bd59ef6f55555555).1
private def s176 : State := .scan 1820637 3542880 83 3
private def z176 : Certificate := (decode 4096 0x3c7879e79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555557e3fbb79ef1ef1e3cf1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaaaaaabe1fdd9e01ecf1ef07bc78f3c78f783de7bc0f5555555555555555555559e3de0f78f1e78f1ef07bcf78f55555555555555555563de0f78f1e78f1ef07bdeaaaaaaaaaaaaaade078f1e79eaaaaade079e7aaab07bd5bd555555555555555555661e0f5d0feecde7bde78f783de3c79e3c7bc1ef3de07bd555555555555555555555bdfbb3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaacf1ef07bcf55555555555555667d5555).1
private def s177 : State := .scan 143830323 283430400 109 2
private def z177 : Certificate := (decode 4096 0x3cf783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de78f5555555555555555555555555555555555557d3fbb3c078f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaabe1fdd87bc78f3c78f783de7bc0f03cf79e3de0f3d5555555555555555555555555556c3fbb3c1ef1e3cf1e3de0f79ef03c0f3de78f787aaaaaaaaaaaaaaaaaaaaaaaaaaae87f76f07bc78f3c78f783de7bc0f03cf79e3de7aaaaaaaaaaaaaaaaaaaaaaaaaab21fdd8f783de3c79e3c7bc1ef3de0781e7bdeaaaaaaaaaaaaaaaaaaaaaaade0f78f1e78f1ef07bcf781e7aaaaaaaaaaaaaaaab781e78f1ef07bcf78f55555555555598f3c78f783de7bdeaaaaaaaaac1e3de0f7bd5555556607bdeaac7bcf555bd5555555555555555).1
private def s178 : State := .power 1820637 3542880 79 1 2
private def z178 : Certificate := (decode 4096 0x3c7879ef3de7803de3c79ef55555623fbb03de3c79ef5555556c3fbb0f07bc78f3deaaaaaaab781e3c7aaab79eaaaaaaaaaaaaaaaaaab33c783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaec3fdd9879ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf5fdd99e3c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad97f760f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3cf55555555555555555555555555555555555555555592feedef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab45fdd99efaaaaaaab).1
private def s179 : State := .scan 132906501 262173120 131 2
private def z179 : Certificate := (decode 4096 0xf79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f5555555555555555555555555555555613fbb79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac27f763c78f3c78f783de7bc0f03cf79e3de0f1e3cf55555555555555555555555555557a3fbb783de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaade079e3c7bc1ef3de0781e7bcf1ef5555555555555555555558f3c78f783de7bc0f03cf79e7aaaaaaaaaaaaaaaaaaaac79e3c7bc1ef3de0781e7bdeaaaaaaaaaaaaaaaab078f783de7bc0f03d55555555555556607bc1ef3de07bd55555555563de0f79ef03cf555555555563c0f79ef03d5555555983de7bcf555bcf79eaacf7bd955555555555555555).1
private def s180 : State := .scan 132906501 262173120 101 2
private def z180 : Certificate := (decode 4096 0x3cf1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae03fdd9e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab7dfddbcf1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bd55555555555555555555555555555555555555555555555555555eefeeccf783cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c78f555555555555555555555555555555555555555555555aafeecf01e78f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d55555555555555555555555555555555653fbb1e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf27f767d5555555).1
private def s181 : State := .power 1820637 3542880 73 1 2
private def z181 : Certificate := (decode 4096 0x3c7bc7878f03cf1ef07bc783de0f7aaaaaaaaaaaaaaaaaaaaabe77fdd9e3c3cf79ef3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e7878f555555555555555555555555555555555555555555555557ebfbb3c078f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab69fdd9e3de0f781e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaac1e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaacf1e3de0f1ef1eaab3cf6f555555555555555555555555555555558f7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555672ffbb3c78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab12ff7661ef01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1ef5555555555555555555555555555555555555555555555555555555555555555c47fbb33eaaaaaab).1
private def s182 : State := .scan 9177831117 18114745440 109 2
private def z182 : Certificate := (decode 4096 0x1e1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae77f76780f1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaace7f767bde0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac67f763c78f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d555555555555555555555555555555555e4feede0f1e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaf47f76f03cf1e3de0f79ef03c0f3de78f783cf55555555555555555555555560f1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaacf03de0f79ef03c0f3de7bd5555555555555558f781e7bc0f7aaaaab1ef03deaaaab3c07aaac3d555555555555555555555555).1
private def s183 : State := .scan 121982679 240915840 157 2
private def z183 : Certificate := (decode 4096 0x1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def555555555555555555555555555555613fbb3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bcf55555555555555555555555555555557e3fbb1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3d5555555555555555555555555555583c7bc1ef3de0781e7bcf1ef078f1ef5555555555555555555555556607bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaac7bc1ef3de0781e7bcf1ef078f5555555555555555555558f03de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaacc1ef3de0781e7bcf1ef7aaaaaaaaaaaaade7bc0f03cf79e3def5555555555556780f03cf7aaaaaaab03c0f3def5555555581e07bd5558f555555555555555).1
private def s184 : State := .scan 121982679 240915840 109 2
private def z184 : Certificate := (decode 4096 0x3cf01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac23fdd9e03c1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3cf555555555555555555555555555555555555555555556abfbb781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3cf55555555555555555555555555555555555555555555562bfbb3c1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f55555555555555555555555555555555555555555564bfbb03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f3d555555555555555555555555555555555555555555e2feec79ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb9fddbc1e78f783de7bc0f03cf79e3de0f1e3c7bc79ef0781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaca7f76f1f555555555555).1
private def s185 : State := .scan 121982679 240915840 97 2
private def z185 : Certificate := (decode 4096 0xf0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1bfdd99e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f0787bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555779feede3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadb3fddbc7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03d5555555555555555555555555555555555555555555555555555555555555555555555555555555867fbb33df555).1
private def s186 : State := .scan 107417583 212572800 167 2
private def z186 : Certificate := (decode 4096 0x1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf3d55555555555555555555555555555555555555555555559afeecc1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1ef5555555555555555555555555555555555555555555f2feecc7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c07bd555555555555555555555555555555555567bc0f03cf79e3de0f1e3c7bc79ef0780f3de783d555555555555555555555555555555560781e7bcf1ef078f1e3de3cf783c0f555555555555555555555556078f3c7bc1e3c78f78f3de3d5555555555555559bcf1ef078f1e3de3cf79eaaaaaaaaaaaaaacf1ef078f1e3de3cf55555555558078f7aaab31ef55555555555555555555555).1
private def s187 : State := .scan 107417583 212572800 109 2
private def z187 : Certificate := (decode 4096 0x3cf078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557d4ffbb3c079e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabacff7678f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad53fdd98f783de3cf783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabadfdd8f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafd7f767d55555555555555).1
private def s188 : State := .scan 6337637397 12545338080 163 2
private def z188 : Certificate := (decode 4096 0xf7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadb7f76783cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaed7f763de07bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab85fdd8f781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf01e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c3d55555555555555555555555555555555555580079ef3c7bc1e3c78f78f3de0f01e7bcf0f55555555555555555555555555556079e3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaab3c3c1e3c78f78f3de3d55555555555581e3c78f78f3de3d5555555555560f03c7bc79ef55555561ecf55555555555555555555555555).1
private def s189 : State := .scan 6337637397 12545338080 127 2
private def z189 : Certificate := (decode 4096 0x79e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab52ff7679e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555558e7fbb1ef1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03d55555555555555555555555555555555555555555555555555555555555555555555555555649feede0f79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c783d555555555555555555555555555555555555555555555555555555555555c87fbb78f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf0f555555555555555555555555555555555555555555555555555555577bfbb1f555555555).1
private def s190 : State := .scan 1820637 3542880 59 3
private def z190 : Certificate := (decode 4096 0x1ef3de7bcf01e78f783de3c79e3c7bc1e3de3d556787ab3d55555555555555555555555555f9fbb79ef3de7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3def555555555555555555555555555555555555555555555555555555555555aabfeecf037f55555557e7eecf3de7afeaaadcfddbc1e3c3cf79ef3c078f8afeec3de3d570bfbb780f783de7bd55555f4feede1e3c7bc1ef7aaaaaaad27f760f1e3def555559e07bdeaadeaaaaaaaaaaaaaaaaaaaaaaaf8fdd99e3c3c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae85ff76627f5555f1fbb3cf3c7879e0f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f07bd5555555555555555555555555555555555555555555555555555555555555555651feede78feaaaaaaaba3f7677e1f9f555555).1
private def s191 : State := .scan 85569939 170058240 313 2
private def z191 : Certificate := (decode 4096 0x1ef01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb8ff76780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef5555555555555555555555555555555555555555555555555555555555558f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac783cf55663c3cf0f07bc1ef1e78f0f3de781e1e7bd5555555555555555555555567803de0f78f3c7879ef3c3d555555555555555583c0f78f3c7879ef3cf55555555555560f783c787bd55556f55555555555555555555555555555555).1
private def s192 : State := .scan 85569939 170058240 271 2
private def z192 : Certificate := (decode 4096 0x79e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf73fdd8f3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f0f55555555555555555555555555555555555555555555555555555555555555555555555555555555555759feec0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabccff766f3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8cff7601ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab54ff76603cf7d5555555555).1
private def s193 : State := .scan 85569939 170058240 211 2
private def z193 : Certificate := (decode 4096 0x3c0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c787bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555d63feec0f0f7803c783c78f7bd5555555555555a03feecde3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555ef7fbb3c7bcf3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab46ff7601ef1e78f0f3de781e1e7879e3c0f781eaaaaaaaaaaaaaaaaaaaaaaaaaab2aff76601ef07bc79e3c3cf79e07879e1e78f03de3d55555555555555555555555555555997fbb31e3df555555555555555).1
private def s194 : State := .scan 85569939 170058240 193 2
private def z194 : Certificate := (decode 4096 0x3de7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3def55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555572affbb3de3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafb9ff7607d5555).1
private def s195 : State := .scan 4021787133 7996280160 373 2
private def z195 : Certificate := (decode 4096 0x3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e0f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3def5555555555555555555555555555555555555555555555563c0f0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c7bd555555555555555555555555555555555555600f783de3cf1e1e7bcf03c3cf0f3c781ef007bd55555555555555555555555555555555583c0f78f3c7879ef3c0f0f3c3cf1e07bc0f555555555555555555555555555560f783c7879ef3c0f0f3c3cf1e0f5555555555555555555583c3cf79e07879e1e78f3d555555555555555558f03de781e1e79eaaaaaaaaacf1e07879e7aaaaaaaacf003cf7aaab3d555555555555555555555555555).1
private def s196 : State := .scan 4021787133 7996280160 317 2
private def z196 : Certificate := (decode 4096 0xf1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3d555555555555555555555555555555555555555555555555555555555555555555555555555555555d67fbb00f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c7bd5555555555555555555555555555555555555555555555555555555555555555555555555555669feec781e78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f55555555555555555555555555555555555555555555555555555555555555555555555bc1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e03c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1f55555555555555).1
private def s197 : State := .scan 4021787133 7996280160 271 2
private def z197 : Certificate := (decode 4096 0xf3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab86ff760f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555cd7fbb3c0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab4aff760f01e7878f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabecff767d55555555555).1
private def s198 : State := .scan 4021787133 7996280160 239 2
private def z198 : Certificate := (decode 4096 0x78f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555708ffbb3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c07bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557b0ffbb0783cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555f77fbb07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb6ff763df55555555).1
private def s199 : State := .scan 78287391 155886720 541 2
private def z199 : Certificate := (decode 4096 0x783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79ef5555555555555555555555555555555555555555555555555558078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0781ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac7bc03c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e3d555555555555555555555555555555555583c7878f1e7bc0f07bcf1e3de079e3c3c3d5555555555555555555555556f1e0f781e0f79e3c7bc0f3cf555555555555555558f03c1ef3c78f781e79eaaaaaaaaaaaaaaab01e0f79e3c7bc0f3cf5555555555555556003de78f1ef03d555555555581e78f1ef7aaaaab79e07bdeaacf55555555555555555555555555555).1
private def s200 : State := .scan 78287391 155886720 487 2
private def z200 : Certificate := (decode 4096 0x7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1ef5555555555555555555555555555555555555555555555555555555555555555555555555559e00f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f003c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab007d5555555555555).1
private def s201 : State := .scan 78287391 155886720 443 2
private def z201 : Certificate := (decode 4096 0x781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe6ff763c0f79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf003cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf7bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555561f55555555555).1
private def s202 : State := .scan 78287391 155886720 401 2
private def z202 : Certificate := (decode 4096 0x3de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab207fdd8781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadfbfdd83c1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555d77fbb07bc03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab56ff767d5555555555).1
private def s203 : State := .scan 78287391 155886720 373 2
private def z203 : Certificate := (decode 4096 0x783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac11ff763cf78f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba87fdd8f0f03c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab107fdd9f5555555).1
private def s204 : State := .scan 78287391 155886720 347 2
private def z204 : Certificate := (decode 4096 0x3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07807aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad89ff76f3c3de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1ff763c3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555558a3feec7d555555).1
private def s205 : State := .scan 78287391 155886720 313 2
private def z205 : Certificate := (decode 4096 0x7bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad65ff767bc0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb17fdd80f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe67fdd8f07d55555555).1
private def s206 : State := .scan 78287391 155886720 281 2
private def z206 : Certificate := (decode 4096 0x3c3c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bc003cf783c0f783c3c78f1e00f1e7bc0f0781e1e01e03c79ef3de0f03c78f007bc03de003c7878f3de7878f07bc1e03c1e3c0f79ef0781ef00f78f3de0f0f00780079e3c3c03de787807bcf0f1e3cf03def555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556a47feede07bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f03de0f0f1e3c7803c79ef03c1e078780780f1e7bcf783c0f1e3c01ef00f7800f1e1e3cf79e1e3c1ef0780f078f03de7bc1e07bc03de3cf783c3c01e001e78f0f00f79ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555ce1ffbb0780f3df55555555).1
private def s207 : State := .scan 78287391 155886720 271 2
private def z207 : Certificate := (decode 4096 0x3c0783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f03de0f0f1e3c7803c79ef03c1e078780780f1e7bcf783c0f1e3c01ef00f7800f1e1e3cf79e1e3c1ef0780f078f03de7bc1e07bc03de3cf783c3c01e001e78f0f00f79e1e01ef3c3c78f3c0f7800f1ef1e78f01e3cf78f3c781e3c780f3c781e1e3cf0007803c1e1e78f78f001e07bc03c3cf03c0783de7878f1e7bcf1e1e7bc783de1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab2d3ff763de0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3c01e3cf781e0f03c3c03c078f3de7bc1e078f1e00f7807bc0078f0f1e7bcf0f1e0f783c0783c781ef3de0f03de01ef1e7bc1e1e00f000f3c787807bcf0f00f79e1e3c79e07bc0078f78f3c780f1e7bc79e3c0f1e3c079e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf63ff767d55).1
private def s208 : State := .scan 3366357813 6706671840 523 2
private def z208 : Certificate := (decode 4096 0x3c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac003c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e0f555555555555555555555555555555555555555555555555555555555555601e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c7bc03c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1ef55555555555555555555555555555555555555555555560f1e3de3c1ef03c1ef3c78f781e78f0f078783c3c78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0783de78f1ef03cf1e1e0f0f07878f1e7bd555555555555555555555555555555581e0f79e3c780f3c78783c3c1e1ef555555555555555558078f0f078783c3deaaaaaaaaaaaaab3c7803c3c7aaaaaac1e0f6f55555555555555555555555555555555555555555555555).1
private def s209 : State := .scan 3366357813 6706671840 421 2
private def z209 : Certificate := (decode 4096 0x1e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c07bd55555555555555555555555555555555555555555555555e93feec1ef01e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabec7fdd9e3c1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf7bd55555555555555555555555555555555555555555555555555555555555f23feecf0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf7bd5555555555555555555555555555555555555555555555555555555555555688ffbb3c0f0078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab887fdd9e01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab507fdd9e3c0f7d5555555555555555555555555).1
private def s210 : State := .power 1820637 3542880 43 1 2
private def z210 : Certificate := (decode 4096 0x78f1ef1e7bc1e03cf79e03c783de78f003cf79e7aaaaaac35ff760780f3de780f3de79eaaaaaaaaaaaaab057fdd8f3c780f3c3c79e1e780f0781ef07bcf783c079ef5555555555555555555555555555555bb3feecf01e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01ef5555555555555555555555555555555555555557b4ffbb079faaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00ff76f79e3de0f1e3c03c79ef000f3de0f03de0f0f1e3c7803c79ef03c1e078780780f1e7bcf783c0f1e3c01ef00f7800f1e1e3cf79e1e3c1ef0780f078f03de7bc1e07bc03de3cf783c3c01e001e78f0f00f79e1e01ef3c3c78f3c0f7800f1ef1e78f01e3cf78f3c781e3c780f3c781e1e3cf0007803c1e1e78f78f001e07bc03c3cf03c0783de7878f1e7bcf1e1e7bc783de0f0f3c0783c0f78f3de01e03cf1e1e3cf0078783c78f0f0781e03cf1e3de0007bc1e1e780f3c3c0f1e079e3c00f07bc03c001e7bc0f1e781e3c3cf0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacb2ffdd8f7d555555555561bfbb).1
private def s211 : State := .scan 34592103 67491864 89 3
private def z211 : Certificate := (decode 4096 0x79ef3c78f783c78f1ef1e7bdeaaaaaaaaaaaaad37f76780f3c7bc1ef03cf1e3de0f79ef03c0f3de78f787aaaaaaaaaaaaaaaaaaaaaaac1e3c7bc1ef3de0781e7bcf1ef5555555555555555555678f1ef078f781eaaaacf0f56f55555555555555555555555555559878f3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaafa7f76780f3c7bc1ef03cf1e3de0f79ef1eaaaaaaaaaaab078f1ef07bcf7aaaaaaaaacf1eaaaaaaaaaaaaaaaaab379ef3c0783de0f78f1e78f1ef07bcf781ef55555555555555555555663de0f78f1e79eaaac79e7aac3d663d5555555555555556780f07bc1ef3d5555566f55555555555).1
private def s212 : State := .scan 2525223519 4994397936 109 2
private def z212 : Certificate := (decode 4096 0xf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaebbfdd9e03cf1ef07bc79e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1ef5555555555555555555555555555555555555555555f2feec7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad17f761ef03d55560bfbb303de7bdeaaace7f7663de0f79ef03c0f3de78f783c78f1ef1e7bc1e0f5555555555555555555555555556780f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaac003cf79e3de0f1e3c7bc7bd55555555555555556079e3c7bc1e7aaaaaab3c781ef555bd555555555555555555555555555555555).1
private def s213 : State := .scan 34592103 67491864 71 3
private def z213 : Certificate := (decode 4096 0x1e79ef3de780f3c7bc1ef07bc1e3c78f78f3de3d55555555555575bfbb07bcf1ef078f1e3de3cf78f5555555555555555fafeecf1e3de0f1ef03c0f3de78f783c78f1ef1ef5555555555555555555556780f03cf79e3de0f1e3deaaaaaaaaaaaaaaaac003cf79e3de0f3d55555555556079e3c7bc1e7aaaaaab3c781ef555bd5555555555555555555555555555555555556e7eecde1e7bcf3f5555667eec7bc7879ef3de3c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bd555555555555555555555555555555555555555555555555555555555555555555555555689feecf01e1e7bcf1ef7aaaaabb5fdd98f783de3c79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f555555555555555555555555555555560f1ef07bcf7bd55555555981ef07bcf7aaaaaab31ef07bcf781e079ef3c7bc1ef5555555555555559e03c0f3de78f787aaaaaaaaaaaab000f3de7bd55555607bd5555555555555555555555555555555555589fbb3c7d5555).1
private def s214 : State := .scan 2317670901 4589446752 157 2
private def z214 : Certificate := (decode 4096 0x1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e0f555555555555555555555555555555555555555555555555555555555555a87fbb1e78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef5555555555555555555555555555555555555555555555555555555555c07fbb3c78f783de781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c7bd5555555555555555555555555555555555555555557cbfbb3de0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab25fdd80079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f3c78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaab3c781e3c78f78f3de0f01ef5555555555555555583c78f1e1e7bdeaaac1ef7aacf5555555555555555555555555555555).1
private def s215 : State := .scan 657249957 1282522560 101 3
private def z215 : Certificate := (decode 4096 0x3de78f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe9fdd9e007bc78f3c78f783de7bc0f03cf79e3de0f3d555555555555555555555555555f0feecf1ef07bc0f3c78f783de7bc7aaaaaaaaaaaac1e3c7bc1ef3def555555555678f555555555555555555bcf1e01e3de0f78f1e78f1ef07bcf781e079ef555555555555555555555555603fbb07bc1ef1e3cf1e3de0f79ef03c0f555555555555555555555558783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaab781e3c79e3c7bc1ef7aaaaaaaaaaab781e78f1ef7aaaaaab079eab3c7aaaaaaaaaaaaaaaacf000f783de3c79e3c7bdeaaaaaaaaaaaab0f07bc78f3cf555555556f03c78f3deaaaab781eadeaaaaaaab07bc1ef3d5555561e0f7bd5556f3d5555555555).1
private def s216 : State := .scan 51922746603 102601804800 127 2
private def z216 : Certificate := (decode 4096 0x3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3d55555555555555555555555555555555555555555555555556dbfbb0f79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e3d55555555555555555555555555555555555555555555555fafeec1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1ef5555555555555555555555555555555555555555555f2feede01ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaace7f76f1e078f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d555555555555555555555555555555555e4feecf03de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaab1ef03cf781e079ef3c7bc1e7aaaaaaaaaaaaaaaac7bc0f03cf79e3de0f3d5555555555555559e03c0f3de78f783deaaaaaaaaaaaaac003cf79e3deaaaaaaac0f3def55555555555555555555555555).1
private def s217 : State := .scan 47979246861 94906669440 149 2
private def z217 : Certificate := (decode 4096 0x78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab4dfddbc03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad57f7603c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba5fdd9e1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f0f555555555555555555555555555555555555556f3fbb1ef03cf781e079ef3c7bc1e3c78f78f3de0f01ef5555555555555555555555555555563de0781e7bcf1ef078f1e3de3cf783c07bd55555555555555555555555555556780f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaac003cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaab03cf1e3de0f1e3deaaaaaaaab3c3c1e7aaaac0f3d55583d5555555555555555555555555).1
private def s218 : State := .scan 44035747119 87211534080 191 2
private def z218 : Certificate := (decode 4096 0x3cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab35fdd81e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3cf555555555555555555555555555555555555555555556abfbb3c781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c7bd5555555555555555555555555555555555555555557cbfbb000f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf1e3de0f1e3c7bc79ef0780f3de780f5555555555555555555555555678783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaab03c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaac1e078f78f3de0f07aaaaaaaaaaab03de3cf78f55555563c3cf78f555560f7bd563deb3dbd55555555555555555555555).1
private def s219 : State := .scan 657249957 1282522560 67 3
private def z219 : Certificate := (decode 4096 0x3de7bcf00f03de3d555577dfeec1e7bcf03c3cf0f3c783d5555555555555555c37fbb079e1e0f783de3cf1e1e7bcf03c3cf0f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaac8bfddbc0078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd5555555555555555555555555555555555555555557f1feede0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafc3fdd878f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07bd5555555555555555555555555555555555555555555555555555b07fbb3c0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1ef55555555555555555555555555555555555555555555555555555aefeec7bc07f5555555555555555555555a5fbb3de1e7bcf00f7aaabe07fdd9e00f01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f3d55555555555555555555555555555555555555555555555559c7fbb1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf55555555555555555555555555555555555555555555555555711feec1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac83fddbc2fd5555555555555599fbb1ef1e1e79e7bcf03c3cf0f3c781ef007bd55555555555555555555568dfeede787bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f78f55555555555555555555555555555555555555555555556a9feecf00fd5555555555627eecf1e1e7d55555555).1
private def s220 : State := .scan 38777747463 76951353600 199 2
private def z220 : Certificate := (decode 4096 0x7878f1e78f0f3c3c1ef07bc79e3c3cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaab8cff76003c783de78f0f1e3cf1e1e78783de0f78f3c787bd555555555555555555555555555555555609feec0f3c3c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafc3fdd9e3c3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe0ff760f1e3c7879ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc1e03cf79e03c783de78f0f1e3cf1e1e7878f55555555555555555555555555555555556781e03cf79e03c783de78f0f1e3cf1e1e7878f55555555555555555555555555555555583c079e3c078f07bcf1e1e3c79e3c3cf7aaaaaaaaaaaaaaaaaaaaaab3c00f07bcf1e1e3c7bd5555555555558f07bcf3d555555555555555555555555555555555555555).1
private def s221 : State := .power 95823 177144 19 2 3
private def z221 : Certificate := (decode 4096 0xf7bcf1e3cf1ef07bdeaaaaabfbf76f0f3de780f3c7bc1ef555555555555a5fbb3c1e7bcf79e03cf1ef0f5555555555555599fbb0f1e1e7bcf79e03cf1ef07bd5555555555555555627eecf1e1e3cf79e007bd5f0feecf1ef7aaaaaaaaaade78f00f1ef1eaaac07f760f78f55561edeaaaaaaacf001eb1eaadeaaaaaaaaaaaaaaaaaaaaabc7ddbde7bde0f01e7bcf01e3c1ef3c7878f1e7aaaaaaaaaaaaaaaaaaaaaaaaabd0ff763c79e3de0f78f1e78f1ef078f3c7879e1e0f783de3cf1e1e7bcf0f5555555555555555555555557b9feecf1fd55555555555555555fdfbb797eaaaaaaf1f76f7bc7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bd5555555555555555555555555555555555555555555555555555555555555555555555555630ffbb3c78f78f783de3c79e3c7bc1ef3de0781e7bcf1e7bd987fbb078f1e3c3cf7aaac3dbd555555555555555555555555555555555555603fbb378f7bcf7bc7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c7bd55555555555555555555555555555555555555555555555555555555555555555555555555555555568c7feecf01e78f783de1faaaaaaaaaaaaaae2fdd9f555555578fbb).1
private def s222 : State := .scan 95823 177144 19 4
private def z222 : Certificate := (decode 4096 0x27fde78f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07879eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafb3fdd9e3fe79e3de0f79ef00f79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bd55555555555555555555555555555555555555555aabfeec0f3c3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555e13feecf11ff5555555555555555594feec79e3c7bc1f0ffaaaaaaaab71fdd8f01ff5555570fbb77f9bdef3c7bc1e3c78f6ff555555555571bfbb2bfcf3c3cf79e5feaaaaad4fdd9e7f9e7a7fae0fdd98f3323fd5555555d7bb03fcdef1e1e7bd5555627eeccdbfba3f762fe9fccf1e3de3deaaaaad9f76f1e3de3cf1e78f1ef07bcf781e079ef3c7bc1e3c78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc7f767bde3de0f78f1e78f1ef07bcf781e079ef555555555555555555555555603fbb1e03cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaaac6fdd9e3c3cf79e3c079e7aaaaaab3d5555555555555555b3eecde3c781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae57f766f07f55555b3eed7eaaaacfc7d5555).1
private def s223 : State := .scan 27692847 54383208 151 3
private def z223 : Certificate := (decode 4096 0x78f3de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb9fdd8f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae67f7678f1ef078f781e079ef3c7bc1e3c7bd555555555555555556780f03cf79e3de0f1e3deaaaaaaaaaaaaaaaac003cf79e3de0f3d55555555556079e3c7bdeaaacf3d5555555555555555555558f1ef1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01ef5555555555555555555555555555555555d4feec7b31e3de0f1ef03c0f3de78f783cf5555555555555556780f03cf79e3de0f3d55555555555556001e7bcf1ef7aaaaaaaac0f3def55555555555555555563c7b31e3de0f1ef03c0f3de78f783deaaaaaaaaaaaaaab3c0781e7bcf1ef0f5555555555556001e7bcf7aaaaaac0f7aaaaaaaaaaaaaaab3c78f783c780f7aaab0f555678f59555555555555).1
private def s224 : State := .scan 3516991569 6961050624 151 2
private def z224 : Certificate := (decode 4096 0x1ef1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad03fdd8f0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1ef5555555555555555555555555555555555555555555555555555573bfbb1ef1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef55555555555555555555555555555555555555555555555555e6feecf1e3de0f1ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783def5555555555555555555555555555555555555556780f03cf79e3de0f1e3c7bc79ef0780f3de780f1ef5555555555555555555555555555555555580079ef3c7bc1e3c78f78f3de0f01e7bcf3d55555555555555555555555555581e78f1ef078f1e3de3cf78f5555555555555559e3c0f1e3c7bc79ef7aaaaaaaaaaac1e3d55555555555555555555555555).1
private def s225 : State := .scan 3018520323 5982152880 163 2
private def z225 : Certificate := (decode 4096 0x3de3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac93fdd9e3c7bc1ef1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf3d555555555555555555555555555555555555555555555555555555defeecf03c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7bd55555555555555555555555555555555555555555555555555563bfbb01ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef55555555555555555555555555555555555555555555555561bfbb03cf1e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e078f1e3de3cf783c079ef3c078f07bcf1e1ef5555555555555555555555555555555583c78f1ef07bc1e03cf79e1eaaaaaaaaaaab3c0f01e7bcf0f555555555560f03d55555555555555555555555555555555555).1
private def s226 : State := .scan 27692847 54383208 109 3
private def z226 : Certificate := (decode 4096 0x3cf01e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f03d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555682ffbb3c7bc1ef3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555645feec7bc3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad33fdd97eaaaaaaaaaaaaacf01e78f783cfd5555560f783de3c79e3c7bcf5555555555555663de0f7d5555555555).1
private def s227 : State := .scan 2187734913 4350656640 367 2
private def z227 : Certificate := (decode 4096 0x3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781ef55555555555555555555555555555555555555555555555555555555555555555563c1e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e078783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf55555555555555555555555555555555555555555555555567803de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef078f0f3de781e1e7879e3c0f7803c7bd5555555555555555555555555559e3c0f79e07879e1e78f03de00f5555555555555555555559e3c0f0f3c3cf1e07bc0f5555555555555555559e0781e1e78f3d5555559e3d55555555555555555555555555555555).1
private def s228 : State := .scan 2187734913 4350656640 277 2
private def z228 : Certificate := (decode 4096 0x79e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e7878f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555fb7fbb3cf3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556cdfeec1e03cf3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe2ff767801e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5cff763c1ef3c787d5555555555555555555555).1
private def s229 : State := .scan 27692847 54383208 79 3
private def z229 : Certificate := (decode 4096 0x3cf783de7bc00f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07bd555555555555555555555555555555555555555555555555555555881ffbb03cf0f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3cf555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555f73feecf1e78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab427fdd83c78f1ef0fd5555555555555555555555557d3fbb1e78f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaaab09fdd981ef1e3cf1e3de0f79ef03c0f55555555555555555557c3fbb30f03cf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaaaaf6fdd9bcf7d5555555).1
private def s230 : State := .scan 2021577831 4024357392 463 2
private def z230 : Certificate := (decode 4096 0xf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c7bd55555555555555555555555555555555555555555555555555555555555555555555555556781e07879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3d55555555555555555555555555555555555555555555555555555555555559e078f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f555555555555555555555555555555555555555555800783c78f78f078f1ef1e3cf781e0f79e3c7bc0f5555555555555555555555555555555558078f1ef1e0f1e3de3c79ef03c1ef3c78f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c7bc783c78f781e7bc0f55555583de07aaaab3c3d5bd555555555555555555555555555555555555555).1
private def s231 : State := .scan 2021577831 4024357392 409 2
private def z231 : Certificate := (decode 4096 0x3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab06ff760f1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab9aff760f783c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf7d5555555555555).1
private def s232 : State := .scan 2021577831 4024357392 331 2
private def z232 : Certificate := (decode 4096 0x79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555fa3feec783de78f01ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab807fdd8f03cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556ddfeecf1e0f03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab16ff76787d5555555555555555555).1
private def s233 : State := .scan 16194087 29950888 41 4
private def z233 : Certificate := (decode 4096 0xf79e7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaabcbf763c3c79e3c3cf79ef7aaaaaaaaabc3f767bc79e3c3cf79ef555555555687eec1ef1e7bd55558f1e7bd55587bd561edeaaaaaaaaacf1e0f3de3cf7aaaaafdf761e7bc79ef55555583de3deaaacf3dbd55555563c3deb7aaaaacde78f1e1e7bc7bd555560f7bd567aaaaaac787bd6f5555678f0f1e7bc7bd55555bc1ef7aacf5555558f0f1e7bc7bd55555bc79ef1e7aaaaaade3cf78f3d555558f3def559ef55555563c7bd55558f63cf556f55).1
private def s234 : State := .power 599181219 1138133744 43 1 2
private def z234 : Certificate := (decode 4096 0xf3c3de3c79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaaaaaad87f763c3c3cf79ef3c079e3de3d55555555555557a7eec3c3cf79ef3c079e3deaaaaaaaaaaaaae4fdd83cf1e1e7bcf79e1eaaaaaaaaaaba3f767bc1e3c3deaaaab7aaaaaaaaab3c7bc1ef1e3cf1e3de0f79ef03c0f3de7bd5555555555555555555555555c0feec783c3cf79ef3c079e3deaaaaaaaaaaaab53f763c3cf79ef3c079e3deaaaaaaaaaaaaae4fddbcf1e1e7bcf79e03deaaaaaaaaaaabe3f763de3cf1e1e7bcf79eaaaaaaaaabc3f763c79e3c3cf79ef5555555556f1e78f0f3def5555555561e78f0f3deaaaaaaacc79e7aac7b37aaaaaaaaaab).1
private def s235 : State := .scan 599181219 1138133744 41 3
private def z235 : Certificate := (decode 4096 0x7bcf3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaca7f763c79ef3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaab0bf763cf79ef3c079e3de0f7bd55555555555555b9fbb0f1e1e7bcf79e03cf3d555555555555627eec79e3c3cf79ef3c1eaaaaaaaaaab63f76f078f0f3de7bd55555559e7aaaaaaaaaaab37cf1e079e3c3cf79ef7aaaaaaaaac8fddbc79e3c3cf79ef3d555555555787eedef78f3c7879ef3def5555555555a1fbb1e7bc79e7aaaaac78f3deaaacc3cf7aaacc79eb3d5555555563c079ef1eaaaac1ef56f556f1e7bc7bd555563cf5bd55bcf5bd55555).1
private def s236 : State := .power 502016697 958428416 47 1 2
private def z236 : Certificate := (decode 4096 0x78f03cf1ef07bc78f3c78f783de7bc0f55555555555555555555559dfbb783de7bcf01e78f783de3c7bd555555555555555585fbb03cf79ef3c079e3de0f7aaaaaaaaaaaaaaaccfdd9e1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f760f1e1e7bcf79e03deaaaaaaaaaaaacf01e7bcf7bd55555879eaaaaaaaaaaaaac780f3c7bc1ef1e3cf1e3de0f79ef55555555555555555557b7eec0f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaae6fddbc79e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaadcfdd8f0f3de7bcf01e78f78f55555555555555e9fbb31e1e7bcf79e03cf1ef5555555555555a9fbb1e1e7bcf79e03cf3d555555555555c9fbb1e78f0f3de7bcf07aaaaaaaaaaac1e1e7bcf79e1eaaaaaaaaacc079ef3deaaaab307b33deaaaaaaaaaaaaab).1
private def s237 : State := .scan 21586717971 42170850304 59 2
private def z237 : Certificate := (decode 4096 0x78f3c78f783de7bdeaaaaaaaaaabb1fddbde3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaae47f76f1e03cf1ef07bc78f3c78f783de7bd55555555555555555555637eec7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaacafdd9ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaaf2fdd9e7bcf01e78f783de3c79ef5555555555555555697eedef3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaae2fdd8f1e7bcf79e03cf1ef07bd55555555555555d9fbb1e1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f76603cf79ef3c07bd55555555561e7bcf79e03deaaaaaaaaab03de7bcf0f55555598f3def556f3de7aaac7bdeab33def6f5555555555555).1
private def s238 : State := .scan 502016697 958428416 43 3
private def z238 : Certificate := (decode 4096 0x1e78f1ef3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaab09fddbc0f3c7bc1ef1e3cf1e3de0f79ef03d555555555555555555555677eecf3de780f3c7bc1ef1e3cf3d555555555555555657eec3cf79ef3c079e3de0f78f1eaaaaaaaaaaaaaaaafcfdd9e3c3c79ef3c3d55556f3cf6f555555555555555559ef07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf4bfdd8f0fd55567c78783de3cf1e1e7bd5555555563c79e3c3deaaaaaab0f3deaab0f6f555556f1e7bc79e3c3cf7bd5555555558f1e78f0f7aaaaaaacc3cf7aaac79e7aaab1e7acf7aaaaaab78f1e3deaade3cf55587bd563cf5563d5561edeb79eb7adef55555555).1
private def s239 : State := .scan 18574617789 36420279808 67 2
private def z239 : Certificate := (decode 4096 0x781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c787bd5555555555555555555555555555555555555555578bfbb0f7bd5f4feecf1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01ef5555555555555555555555555555555555653fbb3cf5a4feecc7bc1ef1e3cf1e3de0f79ef03c0f3de78f7bd5555555555555555555555555643fbb1e3de0f78f1e7bd55555555580feecc01e78f783def555555555cdfbb03cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaab9bf760f79e03cf1ef1eaaaaaaaaacafdd98f3de780f3c7bd555555555bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaab1ef3c079e3deaaaaaaaab33de780f3c7bc1ef7aaaaaaaaaaacf01e78f783deaaaaaaaaac079e7aacf5555555555555555).1
private def s240 : State := .scan 15562517607 29741231784 43 3
private def z240 : Certificate := (decode 4096 0x79e3c79ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaabe9fddbc3c7bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaaac07f7679e03cf1ef07bc78f3c78f783def555555555555555555557d7eec3de7bcf01e78f783de3c79ef55555555555555555c5fbb3c7878f3de783d55555bcf1e1eaab3d555555555555555559e3c7bc1ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaaf2fdd9e1e7bcf79e03cf1ef07bd55555555555555d9fbb03c3cf79ef3c079e7aaaaaaaaaaaab93f7678f0f3d55555555555558f0f0f1e78f0f3de7bdeaaaaaaaaaf0fdd9e1e78f0f7aaaaaab07bd5bd55555bc1e1ef5587b7aaab3cf6f55555555).1
private def s241 : State := .power 16194087 29950888 31 1 3
private def z241 : Certificate := (decode 4096 0xf1ef1ef1ef3d67bfbb3de0f3c78f783de7bc0f03cf79e3de1eaaaaaaaaaaaaaaaaaaaaabf1fdd9e3c3c780f3c7bc1ef1e3cf1e3def555555555555555557d7eede78f01e78f783de3c79e7aaaaaaaaaaaaaaab0079e3de0f78f1e7bd5555555555555600f1ef07bd5555560f78f55561edeaaaaaaaaaaaaaaaaaaaaae5f767dfaaac79e3c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f55555555555555555555555555555555555555555555555555555555555555555555555555749feede1faaaac5f767bc78f03c0f3de78f7aaaaaaaaaaf17f76f01ef1e3cf1e3de0f79ef03c0f55555555555555555555b0feec3c7bc1ef1e3cf1e3de0f79ef03c0f555555555555555555555557f7eec3cf1ef07bc78f3c78f783de7bc0f55555555555555555555559dfbb0f3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaababf76783cf79ef3c079e3de0f7bd55555555555555b9fbb0f1e7bcf01e79eaaaaaaaade78f07aaab01eaadeaaaaaaaaaaaaaaaab67dd9beaab).1
private def s242 : State := .scan 469628523 898526640 59 3
private def z242 : Certificate := (decode 4096 0x79ef3de780f3c7bc1ef55555555555555599fbb078f0f3de7bcf01ef555555555555f1fbb3c3cf1e1e7bcf7bd55555555583c7879ef5555559eaaaaab7bc3cf79ef3c079e3de3d55555555555557a7eec7bcf1e1e7bcf79e0f55555555555b1fbb079e3c3cf79ef3c3d5555555555591fbb378f3c7879ef3de7aaaaaaaaaac79e3c3cf7bd55555583c3deaaab31eaaaaaaade3c79e3c3cf79ef3c1eaaaaaaaaaaab23f763c79e3c3cf79ef7aaaaaaaaaacc3cf1e1e7bcf7aaaaaaaaac79e3c3cf79ef7aaaaaaaaab1e78f0f3d555558f663d55555563c78f3c787bd555555661e7bd5563cf3d5558f3d67bd555581e7bd5561edeaacc1edeab1ef6f558f55555).1
private def s243 : State := .power 469628523 898526640 47 1 2
private def z243 : Certificate := (decode 4096 0x78f1ef1e3de0f79ef03deaaaaaaaaaaad27f76f079e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaaeefdd9e79e03cf1ef07bc78f3c78f7bd555555555555555555d5fbb0f3de7bcf01e78f783de3c7bd55555555555555557e7eecf1e1e3cf79e0f555556f3cf6f55555555555555558f0f3c78f783de7bdeaaaaaaaaac27f766f0f78f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555556c3fbb1e0f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaaad6fdd8780f3c7bc1ef1e3cf3d555555555555556d7eecdef3de780f3c7bc1ef1e3cf3d5555555555555555697eec78f3de7bcf01e78f783def555555555555555d9fbb03cf79ef3c079e3de3d555555555555599fbb301e7bcf79e03cf3d555555555559878f3de787aaaaacde7bdedeaaaaaaaaaaaaaaab).1
private def s244 : State := .scan 20194026489 39535172160 61 2
private def z244 : Certificate := (decode 4096 0x7bde0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1ef55555555555555555555555555555555555555555c2feec78f1e78f1ef07bcf781e079ef3c7bc1e3c7bd5555555555555555555555555557a3fbb01ef1e3cf3d5555555d0feecc3de0f78f1e79eaaaaaaaaae07f7678f783de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaaaaaafefdd8f01e78f783de3c79e3c7bc1ef3deaaaaaaaaaaaaaaaaaaaab1bf763cf01e78f783de3c7aaaaaaaaaaaaababf7661ef3de780f3c7bc1ef555555555555717eecc0f79ef3c079e3deaaaaaaaaaacc79ef3c079e7aaaaaaaab79ef3c079e3deaaaaaaaaac7bcf01e79eaaaaaaab33de780f7aaaaacf01ef5555bd5555555555555).1
private def s245 : State := .scan 469628523 898526640 41 3
private def z245 : Certificate := (decode 4096 0xf3c7bc0f03cf7aaaaab65fdd9e3c78f783de7bc0f03d55555555555555c4feec03de3c79e3c7bc1ef3de07bd55555555555555555743fbb3c7878f3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaade78f01e78f783def55555555555803cf1ef07bd555555555803cf5587adeaaaaaaaaaaaaaaaaaaaac5f766f1e3c79ef55dafeec3c78f783de7bc0f03d5555555555555693fbb3cf07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaab21fdd80f3c7bc1ef1e3cf1e3de0f79ef03d5555555555555555555555edfbb3c7879ef3c780f3c7bd55555559e07aaaaaaaaaaaaaaaaaaaf9f76f1e3cf3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e787bd55555555555555555555555555555555555555555555555dafeeefd555b3eec7e3c7d5555).1
private def s246 : State := .scan 17376255351 34144012320 67 2
private def z246 : Certificate := (decode 4096 0x1e78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3def555555555555555555555555555555555555555555555555555555555555555555555555555555ba7fbb3de3def03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae17f767878f5763fbb307bc1ef555783fbb31e3de3d55580feecf1ef07bc78f3c78f783de7bc0f03d55555555555555555555555fdfbb3cf1ef555bdfbb33de079e3de0f78f1e78f1ef07bcf7bd55555555555555555555737eecf01e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaaaaab01e78f783de3c79ef5555555555678f783de3c79ef55555555561e0f78f1eaaaaaade07b7bd555555555555555555555).1
private def s247 : State := .scan 14558484213 28752852480 127 2
private def z247 : Certificate := (decode 4096 0xf781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab15fdd9e0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1ef555555555555555555555555555555555555555555e2feec79ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f0f555555555555555555555555555555555555555dcfeede03c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab29fdd9e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab49fdd83cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf1fdd83c78f783de7bc0f03cf79e3de0f1e3c7bc7bd5555555555555555555555555555678f1ef03cf781e079ef3c7bd5555555555558f781e079ef3c7bd555555555556780f03cf7aaaaaaab000f555bd555555555555555555555).1
private def s248 : State := .scan 469628523 898526640 31 3
private def z248 : Certificate := (decode 4096 0x1e7879ef3de780f3c7bc1e03d55e2feec3de7bc0f55555bcfeec03de7bc7aaaaab59fdd9e3c7bcf5555555555555555555555556a7eede78f0f3de3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadb3fddbcf79e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01ef555555555555555555555555555555555555555555555555555555555555555847fbb3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf03fdd817eaaaaaaaaaaab63f763cf787878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc67fdd87eaaf5f767d55).1
private def s249 : State := .scan 372464001 718821312 73 3
private def z249 : Certificate := (decode 4096 0x1ef3c079e3de0f7aaaaaaaaaaacafdd9e3c3cf79e3c1eaaadeaaaaaaaaac79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaaf2fdd8f79ef3c079e3deaaaaaaaaae2fdd981e7bcf79e03cf3d5555555555d9fbb303de7bcf07aaaaaab31e7bcf0f55555bcf79e03deaaaaaab1ef3c3d555599ef3c1eaaacf0f55bd55555555558f03cf79ef3c079e7aaaaaaaaaaaccfdd980f3de7bcf01ef5555555555981ef3de787aaaaaacc79ef7aab79ef3c3d555563def5599ef7aaaaaaaac1e1e3cf7bd55bcf7bd5555556603c79ef55bd5559bd5555).1
private def s250 : State := .scan 372464001 718821312 61 3
private def z250 : Certificate := (decode 4096 0x3c7879ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf57f767bde3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba9fdd8f3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaab11fdd8f783deaaaf07f766079e3de3d555559dfbb303c079e7aaaaaadafdd98f79e03deaaaaacafdd9ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaaf2fdd8f79e0f5555599ef3c079e3de0f78f1ef555555555555559e03cf1ef07bdeaaaaaaaaab01e78f7aaac3d6f5555555555555555558f1e3c79ef55556a3fbb303de3c7bd55555743fbb783de3c79e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaaaaaaaac87f763c3cf1ef07bc78f3c78f783de7bc0f55555555555555555555557b7eec01e78f78f5555555637eecc1ef3c079e3deaaaaaaaaf2fdd981ef3de780f7aaaaaaaacc79ef3c1eaaaaade7bcf01e78f783deaaaaaaaaaaaac7bcf07aaaaaccf79e03cf1ef55555556780f3cf55555607aaaaaaaaaaaaaab0f3c7bc1ef1e3d555555556f7eec3c079e3de0f7bd5555555557d7eecf1e1e3cf79e03cf1ef5555555556f3c780f7aaaaac07aab7aaaaaaaaaaacdf555).1
private def s251 : State := .power 372464001 718821312 59 1 2
private def z251 : Certificate := (decode 4096 0x78f3de1e7ad27f7678f0f0079e3de0f78f1ef555555555555637eede78f01e78f783def55555555555803cf1ef07bdeaaaaaaaaab0078f783deaaaaab07bc1ef555558f55555555555555555556f1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabfcff763c78f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad77f767bdef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f0f555555555555555555555555555555555555556f3fbb1e3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadc7f763def5c8feecc0f78f555c0feecc3c780f7aaaafafdd9bcf79e03cf1ef07bc78f3cf5555555555555556780f3c7bc1ef5555559eaaaaaaaaaaaaaaaaab).1
private def s252 : State := .power 372464001 718821312 47 1 2
private def z252 : Certificate := (decode 4096 0x3def1e78f0f3de7bcf003cf3d556e3fbb078f3cf55557a3fbb1ef03c78f3deaaaab0f1e7bd555581ef558f7aaaaaaaaaaaaaaaaaaaaaaab43f767bc7bc3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555977fbb3c7879ef3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03d5555555555555555555555555555555555556b3fbb3c07bde3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaae47f7678f783c3c79e3c7bc1ef3de07bd55555555555555581e78f1ef07bcf781eaaaaaaaaaaaaac1e3c7bc1ef3def555555555678f55555555555555555555555555c1fbb).1
private def s253 : State := .scan 16015952043 31628137728 127 2
private def z253 : Certificate := (decode 4096 0x3c781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d55555555555555555555555555555555555555555b2feecf7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab85fdd8f781e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab49fdd8f1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae27f76079e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd555555555555555555555555555555560f1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaab3c0f783de7bc0f03cf79e3de0f3d555555555555555555558f781e7bc0f03cf79ef555555555558f781e079ef3deaaaaaaaaaacf01e079ef5555555603dbd555555555555555555555).1
private def s254 : State := .scan 13781168037 27315209856 199 2
private def z254 : Certificate := (decode 4096 0x1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf7f7600f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7bd555555555555555555555555555555555555555555555555565bfbb03c79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879ef55555555555555555555555555555555555555555555bcf0f078f1e3de3cf783c079ef3c078f07bcf1e1e3c7bd5555555555555555555555555555555555581e3c78f78f3de0f01e7bcf01e3c1ef3c7878f55555555555555555555555555555555583c0f1ef1e7bc1e03cf79e03c783de7bd55555555555555555555555581ef1e7bc1e03cf79e03c783def55555555555555555555558f0f3de0f01e7bcf01e3c3d55555555555555555583de0f01e7bcf01e3deaaaaaaaaaaaaaaac783c079ef3c07aaaaaaaaaaaab03c079ef3c07aaaaaaaaaaaac1e03cf5555555555555555555555555555).1
private def s255 : State := .scan 13781168037 27315209856 157 2
private def z255 : Certificate := (decode 4096 0x3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555ee7fbb0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c7bd5555555555555555555555555555555555555555555555555555555555555555555555555555669feecf07bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c3d55555555555555555555555555555555555555555555555555555555555555555555731feec7bc03de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd55555555555555555555555555555555555555555555555555555555781feec78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07bd555555555555555555555555555555555555555555555555555555701feecf7d5555555555).1
private def s256 : State := .scan 372464001 718821312 37 3
private def z256 : Certificate := (decode 4096 0x79e03cf0f0f1e3cf0f1e7879e0f5555555555555555578cffbb1ef03de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadabfdd8f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf2ff764feaaaaaaaaaaadafdd9e1e7bcf79e03cf1ef07bc78f3cf5555555555555555555599fbb37bc7879ef3de780f3c7bc1ef0f61e7ad27f76f55555555555555555555627eede78f0f3de3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf4ff76f3def783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f78f55555555555555555555555555555555555555555555555555555555555555e87fbb3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07bd5555555555555555555555555555555555555555555555555555555807fbb007f555555555555b1fbb5f8f0fdf555555).1
private def s257 : State := .scan 307687653 599017760 89 3
private def z257 : Certificate := (decode 4096 0x1e7bcf79eaaaaab0f3de7bde3c79e3c7bc1ef3de0781e7bcf1ef078f1ef55555555555555555555555555556a3fbb3c01e3de0f78f1e78f1ef07bcf781ef555555555555555555555678f783de079e7aaab079eab7aaaaaaaaaaaaaaaaaaac0f79ef7aaab31ef5bcf7bcf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaab7bf767803c7bc1ef1e3cf3d555555555560f783de3c79e7aaaaaaaaaac3c1ef1e3cf7aaaaaaaade078f1eaaade7aaaaaaaaaaaaab79ef3c01e3de0f78f1e7bd555555555583de0f78f1ef5555555561e0f7bd5556f03dbd55555555559e001ef558f5560f56f55555555555).1
private def s258 : State := .scan 24307324587 47921420800 89 2
private def z258 : Certificate := (decode 4096 0x79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf5555555555555555555555555555555555555555555555555555555555555555555559c7fbb0f3de7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadd7f76f3def79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783def5555555555555555555555555555555555555555bcfeecf01e3c79e3c7bc1ef3de0781e7bcf1ef078f1ef5555555555555555555555555555e8feec7bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555c8feec03de3c79e3c7bc1ef3de0781e7bcf1ef07bd555555555555555555555555555743fbb781e3c79e3c7bc1ef3de0781e7bd55555555555555555556f1e0f1e3de0f79ef03d555555555556781ef07bcf7bd55555561e0f79ef55555bcf555555555555555555555555).1
private def s259 : State := .scan 22461198669 44327314240 109 2
private def z259 : Certificate := (decode 4096 0x1ef783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f55555555555555555555555555555555555555555555555555b6feecf01e0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03d5555555555555555555555555555555555556b3fbb07bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab69fdd83c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab89fddbc0f1e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaade079e3c7bc1ef3de0781e7bcf1ef07bd5555555555555555555555560f1e3de0f79ef03c0f3de78f7bd55555555555555555556781ef07bcf781e079ef555555555555558783de7bc0f03d55555555556f03cf781ef5555563de07aaaab1e07aaab01eaab3d55555555555555555555555).1
private def s260 : State := .scan 307687653 599017760 71 3
private def z260 : Certificate := (decode 4096 0xf3c7879ef3de783d55555555556c7eecf3c7879ef3def1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad03fdd9e03def03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd555555555555555555555555555555555555555c2feecf1ef07bc0f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaab078f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaacf1e3de0f1ef03c0f55555556780f7aaab03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba3f763cf1e1e7bcf79e0f55555555555747eec79e3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab66ff761e78780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef007bd5555555555555555555555555555555555555555555555555555555555555556e1feede7dfaaaaaaaaac79e1faab3c7d5555).1
private def s261 : State := .scan 20615072751 40733207680 137 2
private def z261 : Certificate := (decode 4096 0x3c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad97f76f007bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf67f76f0f1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01ef5555555555555555555555555555555555d4feec3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad27f76781ef07bcf781e079ef3c7bc1e3c78f78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaac3c1ef3de0781e7bcf1ef078f1ef5555555555555555555556f03cf781e079ef3c7bc1e7aaaaaaaaaaaaaaaac7bc0f03cf79e3de0f3d5555555555555558f03c0f3de78f783deaaaaaaaaaaaaab01e079ef3c7bc3d55555555555580079ef3c7bd555555581ef5555555555555555555555).1
private def s262 : State := .scan 18768946833 37139101120 173 2
private def z262 : Certificate := (decode 4096 0xf03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab25fdd87bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79ef55555555555555555555555555555555555555570bfbb781e7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f555555555555555555555555555555555558f781e079ef3c7bc1e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f5555555555555555555555555555555580f03cf79e3de0f1e3c7bc79ef0780f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac003cf79e3de0f1e3c7bc79ef0783d55555555555555555555556079e3c7bc1e3c78f78f3def555555555555559e1e0f1e3deaaaaaac0f1e3deaaaaab078f555555555555555555555).1
private def s263 : State := .scan 18768946833 37139101120 127 2
private def z263 : Certificate := (decode 4096 0x7bc7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03d55555555555555555555555555555555555555555555555555555555555555555555555555555557e9feecf0f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef5555555555555555555555555555555555555555555555555555555555555555555555555709feec3c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c7bd555555555555555555555555555555555555555555555555555555555555555711feede078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3dfddbc1e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad37f76079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3cf555555555555555555555555555555555555555555555566bfbb3c7d55555555555).1
private def s264 : State := .scan 18153571527 35941065600 173 2
private def z264 : Certificate := (decode 4096 0xf3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef555555555555555555555555555555555555555555555555c6feec7bc01e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f555555555555555555555555555555555555555555d2feec0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1ef555555555555555555555555555555555555555555e2feecf01e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab000f3de78f783c78f1ef1e7bc1e03cf79e03c7bd55555555555555555555555555555556079e3c7bc1e3c78f78f3de0f01ef555555555555555555559e1e0f1e3c7bc79ef0783d5555555555555556078f1e3de3cf783c1eaaaaaaaaaaaaaaac1e078f78f3def555555581ef1e7bdeaaaaac787bd56f5555555555555555555555555).1
private def s265 : State := .scan 18153571527 35941065600 131 2
private def z265 : Certificate := (decode 4096 0xf3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac8bfdd83c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadd3fddbc0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef007bd55555555555555555555555555555555555555555555555555555555555555611feede07bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf03fdd83c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef555555555555555555555555555555555555555555555555555557bbfbb3c7d5555555555).1
private def s266 : State := .scan 307687653 599017760 59 3
private def z266 : Certificate := (decode 4096 0x79ef3c079e3deaaaaaaaab4bf767bcf79e03cf3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f3d55555555555555555555555555555555555555555555555555555555555555555555555cd7fbb0feaaaaaaab0bf76f3cf79ef78f1ef03cf1e1e0f0f07878f1e7bd555555555555555555555555a13feecf02fd55555556e7eec7bc7879e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79ef5555555555555555555555555555555555555555555555555555555555555555555555555555ed7fbb79ef3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de07bd55555555555555555555555555555555555555555555555555555555555555555555555555b27fbb3c07bc7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf37f7679e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb5fdd87eaaaaaaaaaaaaac4fdd9f555).1
private def s267 : State := .scan 14461319691 28752852480 367 2
private def z267 : Certificate := (decode 4096 0x3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803d555555555555555555555555555555555555555555581e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e0f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de3d5555555555555555555555555555555555558f03c3c1ef07bc79e3c3cf79e07879e1e78f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03c1ef07bc79e3c3cf79e07879e1e78f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaab007bc1ef1e78f0f3de781e1e7879e3cf5555555555555555555555555583c0f78f3c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaaaaaaac1ef078f0f3de781e1e79eaaaaaaaaaaaaab07879ef3c0f0f3cf55555555555558f03de781e1e7bd55555555678f03c3cf7aaaaaaab3c00f3deaaacf55555555555555555555555555555).1
private def s268 : State := .scan 14461319691 28752852480 277 2
private def z268 : Certificate := (decode 4096 0xf3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf55555555555555555555555555555555555555ad7fbb3c1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f07bd5555555555555555555555555555555555555555795feec1e03cf1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bd5555555555555555555555555555555555555555555555555639feec3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef555555555555555555555555555555555555555555555555555759feec03cf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaed3fdd8f03cf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c7bd55555555555555555555555555555555555555555555555555bc1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac787d5555555555555555555555).1
private def s269 : State := .scan 5846065407 11411288328 73 3
private def z269 : Certificate := (decode 4096 0xf3de7bcf01e78f783de3c79e0f64bfbb1ef03cf7aac7bd59eaaaaaaaaaaaaaaaaaaaaaaaaabb3f7607879ef3de780f3c7bc0f03d5568bfbb78f0f783de7bdeaaaaac67f76781ef07bcf7bd55555563de7aaaaaaaaaaaaaaaaaaaaaaaaae4fdd9e3c3c79e3de7bc0f7aaaaaaee7f76780f3c7bc1ef03cf1e3def55555560f3d5679eaaaaaaaaaaaaaaaaade78f01e0f783de3c79e3c7bc1ef3deaaaaaaaaaaaaaaaab0f07bc78f3c78f7bd55555555555bc0f1e3cf1e3def555555556f03cf3d55583cf559e3d5555555555555556780f07bc1ef03d5bd55555561e0f79eaaaade0f5555555555555555555).1
private def s270 : State := .power 16194087 29950888 19 1 3
private def z270 : Certificate := (decode 4096 0x3def3c78f78f55555578fbb7bcf1e3c7bc1ef1e3cf1e3de0f79ef5555555555555555703fbb79e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaabbbf763cf79e03cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaaaaabcbf767dfaaaaaaaaf1f76f3de3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbdfdd9e78f783de7bc0f03cf79e0f1e3de3c79ef03d55555555555e23feec3c1e3c7bc78f3de3d555555555555770ffbb07879e3c0f7803c783c78f78f078f1ef1e3d55555555555555555555555555558f7fbb0f0f3c3cf1e07bc01e3c1e3c7bc783c78f7bd5555555555555555555555555555556edfeec78f3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab46ff761faaaaaaaaaaaaaaaaaaaaaaaaaab29fdd8f1f5555570fbb).1
private def s271 : State := .scan 16194087 29950888 17 4
private def z271 : Certificate := (decode 4096 0x3cf78f3de1ef7ade7f7678f0f3de78079e3de0f78f1e7bd55555555555558dfbb0079e3de0f78f1e7bd5555555555555600f1ef07bc78f3d55555555560f783de3c79eaaaaaaaab0f07bc78f3cf555555556f03c78f55561e3d556079e7aaab07adeaaaaaaaaaaaaaaaaaaaaaaaaaabd7dd9afe7bc79ef3c79eaaaaaadbdd9bde78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c1ecf00f5563d55555555555555555555555555555555555555555555555555555555555555556fbfbb27f55d7bb1ef1e78f62fbb07ab1ef555555663fbbf07bcf55663f59f555555).1
private def s272 : State := .scan 84840821793 161974835968 35 3
private def z272 : Certificate := (decode 4096 0x79e3de3cf78f3c0f5cdfbb0f1e7bdeaade7bdeaaaaaaaaaaaaaab17dd9e3c78f7807aac6fdd87bcf07aaaabcbf767bcf79e0f55555717eec0f3de7bcf0f5555555d9fbb3c079ef3deaaaab0f1e7bd56f7aaaaaaaaaaaaaaab07803deaab9bf76f079ef3de783d5555556e7eecf0f0f3de7bcf0f555555555c9fbb078f0f3de7bdeaaaaaaab3cf55555555558f0f07bc79e3c3cf7aaaaaaaaacf0f3deaab0f6f555556f03c7bd5587bd567aab0f6f5bd555555555).1
private def s273 : State := .scan 2736800703 5061713624 31 4
private def z273 : Certificate := (decode 4096 0xf3eb1e783dc0feec781e1e7bcf79e0f555555555727eec78f0f3de7bcf07aaaaaaaaaabe3f761e3cf1e1e7bcf7bd555555555e1fbb1e3cf1e1e7bd55555556f07bd59eaaaaaaaaab07878f3c7879ef3def555555555787eecf78f3c7879ef3deaaaaaaaaad0fdd83de3cf7aaaab3de1edeaaaaaaaac780f3de3d555587b7aab3dbd5555559e07878f3de3deaaaaac3cf78f7aaaaac1ef56f5555563c7aaaac1ef55bd5555).1
private def s274 : State := .scan 79367220387 151851408720 31 3
private def z274 : Certificate := (decode 4096 0x3de78f0f3def5555556c7eec79ef1e7bc79e3c3cf79ef7aaaaaaaaaaaaabd7dd9e78f1ef1e7bc07ab1bf7678f0f1e7bd56f3def5555555555555555b3eec1e3de07ad6fdd9e79ef3c3d5555a5fbb03cf79ef7aaaabb3f7678f0f3def5555555555555563c1e1e7bcf79e1eaaaaaaabd3f761e78f0f3de7bdeaaaaaaab63f767879e3c3cf79ef55555555583c7879ef555555bd5555580f3c7879ef3deaaaaaaaac8fdd9e1e78f0f3de7bd5555555560f1e1ef55555bd555560f0f3deaab0f6f5556787bd56f55555555555).1
private def s275 : State := .power 567 968 13 2 4
private def z275 : Certificate := (decode 4096 0xf3def3de78f07b0bf763cf56e7eec3dec4fdd879ef55d1fbb0f3deaab07acf7aaaaaaaaaaaae1f767bde3decf3cf1e1e7bdeaaaaaad8fdd87bc79e3c3cf55555555c1fbb1e1e3cf78f3c7879ef7aaaaaaaaaaab0f3de3cf1e1e3dbd555555555583de3cf1e1e7aaaaaaaab3c0f7af2fdd9e7aaab079eab7aaaaaaaaaaaaaebdd8f5fdcfeaaaacc3faccf1ef1e7bc79e3c3cf79e780f3c7bc7aaaaaaaafafdd9e00f1ef5559e3deaaaaaaaaaaaaaaaaaaaab57dd98f78f3c3deab9dfdd9bc1e7bcf1ef078f1e3de1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1ef55555555555555555555555555555555555555555555555555555555636ffbb3cf3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1d7fdd83c079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabca7fdd9e05faaaaaaaaaaaaaaaaaaaaaaaaaaaaad57f761faaaaaad5f766fab).1
private def s276 : State := .scan 567 968 9 5
private def z276 : Certificate := (decode 4096 0x79f99f55).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h0 : s0.Closed :=
  fcheck_sound z0 s0 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h1 : s1.Closed :=
  fcheck_sound z1 s1 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h2 : s2.Closed :=
  fcheck_sound z2 s2 [s1] ⟨h1,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h3 : s3.Closed :=
  fcheck_sound z3 s3 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h4 : s4.Closed :=
  fcheck_sound z4 s4 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h5 : s5.Closed :=
  fcheck_sound z5 s5 [s4] ⟨h4,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h6 : s6.Closed :=
  fcheck_sound z6 s6 [s0,s2,s3,s5] ⟨h0,⟨h2,⟨h3,⟨h5,True.intro⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z12 s12 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h13 : s13.Closed :=
  fcheck_sound z13 s13 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h14 : s14.Closed :=
  fcheck_sound z14 s14 [s13] ⟨h13,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h15 : s15.Closed :=
  fcheck_sound z15 s15 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h16 : s16.Closed :=
  fcheck_sound z16 s16 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h17 : s17.Closed :=
  fcheck_sound z17 s17 [s15,s16] ⟨h15,⟨h16,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z20 s20 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h21 : s21.Closed :=
  fcheck_sound z21 s21 [s18,s19,s20] ⟨h18,⟨h19,⟨h20,True.intro⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z25 s25 [] True.intro (by decide +kernel)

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
  fcheck_sound z28 s28 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h29 : s29.Closed :=
  fcheck_sound z29 s29 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h30 : s30.Closed :=
  fcheck_sound z30 s30 [s25,s26,s27,s28,s29] ⟨h25,⟨h26,⟨h27,⟨h28,⟨h29,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h31 : s31.Closed :=
  fcheck_sound z31 s31 [s7,s9,s11,s12,s14,s17,s21,s22,s23,s24,s30] ⟨h7,⟨h9,⟨h11,⟨h12,⟨h14,⟨h17,⟨h21,⟨h22,⟨h23,⟨h24,⟨h30,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h32 : s32.Closed :=
  fcheck_sound z32 s32 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h33 : s33.Closed :=
  fcheck_sound z33 s33 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h34 : s34.Closed :=
  fcheck_sound z34 s34 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h35 : s35.Closed :=
  fcheck_sound z35 s35 [s34] ⟨h34,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z38 s38 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h39 : s39.Closed :=
  fcheck_sound z39 s39 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h40 : s40.Closed :=
  fcheck_sound z40 s40 [s36,s37,s38,s39] ⟨h36,⟨h37,⟨h38,⟨h39,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h41 : s41.Closed :=
  fcheck_sound z41 s41 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h42 : s42.Closed :=
  fcheck_sound z42 s42 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h43 : s43.Closed :=
  fcheck_sound z43 s43 [s41,s42] ⟨h41,⟨h42,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h44 : s44.Closed :=
  fcheck_sound z44 s44 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h45 : s45.Closed :=
  fcheck_sound z45 s45 [] True.intro (by decide +kernel)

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
  fcheck_sound z48 s48 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h49 : s49.Closed :=
  fcheck_sound z49 s49 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h50 : s50.Closed :=
  fcheck_sound z50 s50 [s44,s45,s46,s47,s48,s49] ⟨h44,⟨h45,⟨h46,⟨h47,⟨h48,⟨h49,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h51 : s51.Closed :=
  fcheck_sound z51 s51 [] True.intro (by decide +kernel)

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
  fcheck_sound z54 s54 [s52,s53] ⟨h52,⟨h53,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z61 s61 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h62 : s62.Closed :=
  fcheck_sound z62 s62 [s60,s61] ⟨h60,⟨h61,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h63 : s63.Closed :=
  fcheck_sound z63 s63 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h64 : s64.Closed :=
  fcheck_sound z64 s64 [s58,s59,s62,s63] ⟨h58,⟨h59,⟨h62,⟨h63,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h65 : s65.Closed :=
  fcheck_sound z65 s65 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h66 : s66.Closed :=
  fcheck_sound z66 s66 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h67 : s67.Closed :=
  fcheck_sound z67 s67 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h68 : s68.Closed :=
  fcheck_sound z68 s68 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h69 : s69.Closed :=
  fcheck_sound z69 s69 [s65,s66,s67,s68] ⟨h65,⟨h66,⟨h67,⟨h68,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h70 : s70.Closed :=
  fcheck_sound z70 s70 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h71 : s71.Closed :=
  fcheck_sound z71 s71 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h72 : s72.Closed :=
  fcheck_sound z72 s72 [s71] ⟨h71,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z76 s76 [s72,s73,s74,s75] ⟨h72,⟨h73,⟨h74,⟨h75,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h77 : s77.Closed :=
  fcheck_sound z77 s77 [s55,s56,s57,s64,s69,s70,s76] ⟨h55,⟨h56,⟨h57,⟨h64,⟨h69,⟨h70,⟨h76,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h78 : s78.Closed :=
  fcheck_sound z78 s78 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h79 : s79.Closed :=
  fcheck_sound z79 s79 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h80 : s80.Closed :=
  fcheck_sound z80 s80 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h81 : s81.Closed :=
  fcheck_sound z81 s81 [s80] ⟨h80,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z84 s84 [s78,s79,s81,s82,s83] ⟨h78,⟨h79,⟨h81,⟨h82,⟨h83,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h85 : s85.Closed :=
  fcheck_sound z85 s85 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h86 : s86.Closed :=
  fcheck_sound z86 s86 [s85] ⟨h85,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h87 : s87.Closed :=
  fcheck_sound z87 s87 [s86] ⟨h86,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h88 : s88.Closed :=
  fcheck_sound z88 s88 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h89 : s89.Closed :=
  fcheck_sound z89 s89 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h90 : s90.Closed :=
  fcheck_sound z90 s90 [s87,s88,s89] ⟨h87,⟨h88,⟨h89,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h91 : s91.Closed :=
  fcheck_sound z91 s91 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h92 : s92.Closed :=
  fcheck_sound z92 s92 [s91] ⟨h91,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z95 s95 [s94] ⟨h94,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h96 : s96.Closed :=
  fcheck_sound z96 s96 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h97 : s97.Closed :=
  fcheck_sound z97 s97 [s96] ⟨h96,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h98 : s98.Closed :=
  fcheck_sound z98 s98 [s97] ⟨h97,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h99 : s99.Closed :=
  fcheck_sound z99 s99 [s98] ⟨h98,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h100 : s100.Closed :=
  fcheck_sound z100 s100 [s99] ⟨h99,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h101 : s101.Closed :=
  fcheck_sound z101 s101 [s100] ⟨h100,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h102 : s102.Closed :=
  fcheck_sound z102 s102 [s101] ⟨h101,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h103 : s103.Closed :=
  fcheck_sound z103 s103 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h104 : s104.Closed :=
  fcheck_sound z104 s104 [s103] ⟨h103,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h105 : s105.Closed :=
  fcheck_sound z105 s105 [] True.intro (by decide +kernel)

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
  fcheck_sound z109 s109 [s107,s108] ⟨h107,⟨h108,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z112 s112 [s109,s110,s111] ⟨h109,⟨h110,⟨h111,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h113 : s113.Closed :=
  fcheck_sound z113 s113 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h114 : s114.Closed :=
  fcheck_sound z114 s114 [s104,s105,s106,s112,s113] ⟨h104,⟨h105,⟨h106,⟨h112,⟨h113,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h115 : s115.Closed :=
  fcheck_sound z115 s115 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h116 : s116.Closed :=
  fcheck_sound z116 s116 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h117 : s117.Closed :=
  fcheck_sound z117 s117 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h118 : s118.Closed :=
  fcheck_sound z118 s118 [s117] ⟨h117,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h119 : s119.Closed :=
  fcheck_sound z119 s119 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h120 : s120.Closed :=
  fcheck_sound z120 s120 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h121 : s121.Closed :=
  fcheck_sound z121 s121 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h122 : s122.Closed :=
  fcheck_sound z122 s122 [s119,s120,s121] ⟨h119,⟨h120,⟨h121,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h123 : s123.Closed :=
  fcheck_sound z123 s123 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h124 : s124.Closed :=
  fcheck_sound z124 s124 [s122,s123] ⟨h122,⟨h123,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h125 : s125.Closed :=
  fcheck_sound z125 s125 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h126 : s126.Closed :=
  fcheck_sound z126 s126 [s6,s31,s32,s33,s35,s40,s43,s50,s51,s54,s77,s84,s90,s92,s95,s102,s114,s115,s116,s118,s124,s125] ⟨h6,⟨h31,⟨h32,⟨h33,⟨h35,⟨h40,⟨h43,⟨h50,⟨h51,⟨h54,⟨h77,⟨h84,⟨h90,⟨h92,⟨h95,⟨h102,⟨h114,⟨h115,⟨h116,⟨h118,⟨h124,⟨h125,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z130 s130 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h131 : s131.Closed :=
  fcheck_sound z131 s131 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h132 : s132.Closed :=
  fcheck_sound z132 s132 [s127,s128,s129,s130,s131] ⟨h127,⟨h128,⟨h129,⟨h130,⟨h131,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h133 : s133.Closed :=
  fcheck_sound z133 s133 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h134 : s134.Closed :=
  fcheck_sound z134 s134 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h135 : s135.Closed :=
  fcheck_sound z135 s135 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h136 : s136.Closed :=
  fcheck_sound z136 s136 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h137 : s137.Closed :=
  fcheck_sound z137 s137 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h138 : s138.Closed :=
  fcheck_sound z138 s138 [s133,s134,s135,s136,s137] ⟨h133,⟨h134,⟨h135,⟨h136,⟨h137,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h139 : s139.Closed :=
  fcheck_sound z139 s139 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h140 : s140.Closed :=
  fcheck_sound z140 s140 [s139] ⟨h139,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h141 : s141.Closed :=
  fcheck_sound z141 s141 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h142 : s142.Closed :=
  fcheck_sound z142 s142 [s141] ⟨h141,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h143 : s143.Closed :=
  fcheck_sound z143 s143 [s138,s140,s142] ⟨h138,⟨h140,⟨h142,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h144 : s144.Closed :=
  fcheck_sound z144 s144 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h145 : s145.Closed :=
  fcheck_sound z145 s145 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h146 : s146.Closed :=
  fcheck_sound z146 s146 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h147 : s147.Closed :=
  fcheck_sound z147 s147 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h148 : s148.Closed :=
  fcheck_sound z148 s148 [s147] ⟨h147,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h149 : s149.Closed :=
  fcheck_sound z149 s149 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h150 : s150.Closed :=
  fcheck_sound z150 s150 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h151 : s151.Closed :=
  fcheck_sound z151 s151 [s149,s150] ⟨h149,⟨h150,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h152 : s152.Closed :=
  fcheck_sound z152 s152 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h153 : s153.Closed :=
  fcheck_sound z153 s153 [s152] ⟨h152,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h154 : s154.Closed :=
  fcheck_sound z154 s154 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h155 : s155.Closed :=
  fcheck_sound z155 s155 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h156 : s156.Closed :=
  fcheck_sound z156 s156 [s154,s155] ⟨h154,⟨h155,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h157 : s157.Closed :=
  fcheck_sound z157 s157 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h158 : s158.Closed :=
  fcheck_sound z158 s158 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h159 : s159.Closed :=
  fcheck_sound z159 s159 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h160 : s160.Closed :=
  fcheck_sound z160 s160 [s158,s159] ⟨h158,⟨h159,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z163 s163 [s162] ⟨h162,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h164 : s164.Closed :=
  fcheck_sound z164 s164 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h165 : s165.Closed :=
  fcheck_sound z165 s165 [s163,s164] ⟨h163,⟨h164,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h166 : s166.Closed :=
  fcheck_sound z166 s166 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h167 : s167.Closed :=
  fcheck_sound z167 s167 [s166] ⟨h166,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h168 : s168.Closed :=
  fcheck_sound z168 s168 [s167] ⟨h167,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h169 : s169.Closed :=
  fcheck_sound z169 s169 [s168] ⟨h168,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h170 : s170.Closed :=
  fcheck_sound z170 s170 [s169] ⟨h169,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h171 : s171.Closed :=
  fcheck_sound z171 s171 [s170] ⟨h170,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h172 : s172.Closed :=
  fcheck_sound z172 s172 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h173 : s173.Closed :=
  fcheck_sound z173 s173 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h174 : s174.Closed :=
  fcheck_sound z174 s174 [s172,s173] ⟨h172,⟨h173,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h175 : s175.Closed :=
  fcheck_sound z175 s175 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h176 : s176.Closed :=
  fcheck_sound z176 s176 [s175] ⟨h175,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h177 : s177.Closed :=
  fcheck_sound z177 s177 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h178 : s178.Closed :=
  fcheck_sound z178 s178 [s177] ⟨h177,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h179 : s179.Closed :=
  fcheck_sound z179 s179 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h180 : s180.Closed :=
  fcheck_sound z180 s180 [s179] ⟨h179,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h181 : s181.Closed :=
  fcheck_sound z181 s181 [s180] ⟨h180,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h182 : s182.Closed :=
  fcheck_sound z182 s182 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h183 : s183.Closed :=
  fcheck_sound z183 s183 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h184 : s184.Closed :=
  fcheck_sound z184 s184 [s183] ⟨h183,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h185 : s185.Closed :=
  fcheck_sound z185 s185 [s184] ⟨h184,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h186 : s186.Closed :=
  fcheck_sound z186 s186 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h187 : s187.Closed :=
  fcheck_sound z187 s187 [s186] ⟨h186,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h188 : s188.Closed :=
  fcheck_sound z188 s188 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h189 : s189.Closed :=
  fcheck_sound z189 s189 [s188] ⟨h188,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h190 : s190.Closed :=
  fcheck_sound z190 s190 [s176,s178,s181,s182,s185,s187,s189] ⟨h176,⟨h178,⟨h181,⟨h182,⟨h185,⟨h187,⟨h189,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h191 : s191.Closed :=
  fcheck_sound z191 s191 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h192 : s192.Closed :=
  fcheck_sound z192 s192 [s191] ⟨h191,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h193 : s193.Closed :=
  fcheck_sound z193 s193 [s192] ⟨h192,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h194 : s194.Closed :=
  fcheck_sound z194 s194 [s193] ⟨h193,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h195 : s195.Closed :=
  fcheck_sound z195 s195 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h196 : s196.Closed :=
  fcheck_sound z196 s196 [s195] ⟨h195,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h197 : s197.Closed :=
  fcheck_sound z197 s197 [s196] ⟨h196,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h198 : s198.Closed :=
  fcheck_sound z198 s198 [s197] ⟨h197,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h199 : s199.Closed :=
  fcheck_sound z199 s199 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h200 : s200.Closed :=
  fcheck_sound z200 s200 [s199] ⟨h199,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h201 : s201.Closed :=
  fcheck_sound z201 s201 [s200] ⟨h200,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h202 : s202.Closed :=
  fcheck_sound z202 s202 [s201] ⟨h201,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h203 : s203.Closed :=
  fcheck_sound z203 s203 [s202] ⟨h202,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h204 : s204.Closed :=
  fcheck_sound z204 s204 [s203] ⟨h203,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h205 : s205.Closed :=
  fcheck_sound z205 s205 [s204] ⟨h204,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h206 : s206.Closed :=
  fcheck_sound z206 s206 [s205] ⟨h205,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h207 : s207.Closed :=
  fcheck_sound z207 s207 [s206] ⟨h206,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h208 : s208.Closed :=
  fcheck_sound z208 s208 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h209 : s209.Closed :=
  fcheck_sound z209 s209 [s208] ⟨h208,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h210 : s210.Closed :=
  fcheck_sound z210 s210 [s207,s209] ⟨h207,⟨h209,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z213 s213 [s211,s212] ⟨h211,⟨h212,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z217 s217 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h218 : s218.Closed :=
  fcheck_sound z218 s218 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h219 : s219.Closed :=
  fcheck_sound z219 s219 [s215,s216,s217,s218] ⟨h215,⟨h216,⟨h217,⟨h218,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h220 : s220.Closed :=
  fcheck_sound z220 s220 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h221 : s221.Closed :=
  fcheck_sound z221 s221 [s213,s214,s219,s220] ⟨h213,⟨h214,⟨h219,⟨h220,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h222 : s222.Closed :=
  fcheck_sound z222 s222 [s132,s143,s144,s145,s146,s148,s151,s153,s156,s157,s160,s161,s165,s171,s174,s190,s194,s198,s210,s221] ⟨h132,⟨h143,⟨h144,⟨h145,⟨h146,⟨h148,⟨h151,⟨h153,⟨h156,⟨h157,⟨h160,⟨h161,⟨h165,⟨h171,⟨h174,⟨h190,⟨h194,⟨h198,⟨h210,⟨h221,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h223 : s223.Closed :=
  fcheck_sound z223 s223 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h224 : s224.Closed :=
  fcheck_sound z224 s224 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h225 : s225.Closed :=
  fcheck_sound z225 s225 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h226 : s226.Closed :=
  fcheck_sound z226 s226 [s223,s224,s225] ⟨h223,⟨h224,⟨h225,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h227 : s227.Closed :=
  fcheck_sound z227 s227 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h228 : s228.Closed :=
  fcheck_sound z228 s228 [s227] ⟨h227,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h229 : s229.Closed :=
  fcheck_sound z229 s229 [s226,s228] ⟨h226,⟨h228,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h230 : s230.Closed :=
  fcheck_sound z230 s230 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h231 : s231.Closed :=
  fcheck_sound z231 s231 [s230] ⟨h230,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z235 s235 [s234] ⟨h234,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h236 : s236.Closed :=
  fcheck_sound z236 s236 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h237 : s237.Closed :=
  fcheck_sound z237 s237 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h238 : s238.Closed :=
  fcheck_sound z238 s238 [s236,s237] ⟨h236,⟨h237,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h239 : s239.Closed :=
  fcheck_sound z239 s239 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h240 : s240.Closed :=
  fcheck_sound z240 s240 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h241 : s241.Closed :=
  fcheck_sound z241 s241 [s238,s239,s240] ⟨h238,⟨h239,⟨h240,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h242 : s242.Closed :=
  fcheck_sound z242 s242 [] True.intro (by decide +kernel)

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
  fcheck_sound z245 s245 [s242,s243,s244] ⟨h242,⟨h243,⟨h244,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h246 : s246.Closed :=
  fcheck_sound z246 s246 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h247 : s247.Closed :=
  fcheck_sound z247 s247 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h248 : s248.Closed :=
  fcheck_sound z248 s248 [s245,s246,s247] ⟨h245,⟨h246,⟨h247,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h249 : s249.Closed :=
  fcheck_sound z249 s249 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h250 : s250.Closed :=
  fcheck_sound z250 s250 [s249] ⟨h249,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h251 : s251.Closed :=
  fcheck_sound z251 s251 [] True.intro (by decide +kernel)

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
  fcheck_sound z255 s255 [s254] ⟨h254,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h256 : s256.Closed :=
  fcheck_sound z256 s256 [s250,s251,s252,s253,s255] ⟨h250,⟨h251,⟨h252,⟨h253,⟨h255,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h257 : s257.Closed :=
  fcheck_sound z257 s257 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h258 : s258.Closed :=
  fcheck_sound z258 s258 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h259 : s259.Closed :=
  fcheck_sound z259 s259 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h260 : s260.Closed :=
  fcheck_sound z260 s260 [s257,s258,s259] ⟨h257,⟨h258,⟨h259,True.intro⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z263 s263 [s262] ⟨h262,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h264 : s264.Closed :=
  fcheck_sound z264 s264 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h265 : s265.Closed :=
  fcheck_sound z265 s265 [s264] ⟨h264,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h266 : s266.Closed :=
  fcheck_sound z266 s266 [s260,s261,s263,s265] ⟨h260,⟨h261,⟨h263,⟨h265,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h267 : s267.Closed :=
  fcheck_sound z267 s267 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h268 : s268.Closed :=
  fcheck_sound z268 s268 [s267] ⟨h267,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h269 : s269.Closed :=
  fcheck_sound z269 s269 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h270 : s270.Closed :=
  fcheck_sound z270 s270 [s266,s268,s269] ⟨h266,⟨h268,⟨h269,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h271 : s271.Closed :=
  fcheck_sound z271 s271 [s233,s235,s241,s248,s256,s270] ⟨h233,⟨h235,⟨h241,⟨h248,⟨h256,⟨h270,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h272 : s272.Closed :=
  fcheck_sound z272 s272 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h273 : s273.Closed :=
  fcheck_sound z273 s273 [s272] ⟨h272,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h274 : s274.Closed :=
  fcheck_sound z274 s274 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h275 : s275.Closed :=
  fcheck_sound z275 s275 [s222,s229,s232,s271,s273,s274] ⟨h222,⟨h229,⟨h232,⟨h271,⟨h273,⟨h274,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h276 : s276.Closed :=
  fcheck_sound z276 s276 [s126,s275] ⟨h126,⟨h275,True.intro⟩⟩ (by decide +kernel)

private theorem close0 : (State.scan 567 968 9 5).Closed := h276

end OddWeirdFourEightNineFiveCertificateArithmetic

private theorem sameNumbers {oldN : List (ℕ×ℕ) → ℕ}
    (step : ∀ x xs, oldN (x::xs) = x.1^x.2*oldN xs) (empty : oldN [] = 1)
    (xs : List (ℕ×ℕ)) : oldN xs = OddWeirdFourEightNineFiveCertificateCoordinates.number xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih => rw [step,OddWeirdFourEightNineFiveCertificateCoordinates.number_cons,ih]

private theorem sameDivisorSums {oldS : List (ℕ×ℕ) → ℕ}
    (appendEq : ∀ xs ys, oldS (xs++ys) = oldS xs * oldS ys) (empty : oldS [] = 1)
    (one : ∀ x, oldS [x] = OddWeirdFourEightNineFiveCertificateCoordinates.divisorSum [x])
    (xs : List (ℕ×ℕ)) : oldS xs = OddWeirdFourEightNineFiveCertificateCoordinates.divisorSum xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih =>
    calc
      oldS (x::xs) = oldS [x]*oldS xs := appendEq [x] xs
      _ = OddWeirdFourEightNineFiveCertificateCoordinates.divisorSum [x] *
          OddWeirdFourEightNineFiveCertificateCoordinates.divisorSum xs := by rw [one,ih]
      _ = _ := (OddWeirdFourEightNineFiveCertificateCoordinates.divisorSum_append [x] xs).symm

private theorem sameTerminalSums {oldS : ℕ → ℕ → ℕ}
    (step : ∀ p e, oldS p (e+1) = p*oldS p e+1) (empty : ∀ p, oldS p 0 = 1)
    (p e : ℕ) : oldS p e = OddWeirdFourEightNineFiveCertificateTerminal.powerSum p e := by
  induction e with
  | zero => exact empty p
  | succ e ih => rw [step,OddWeirdFourEightNineFiveCertificateTerminal.powerSum_succ_mul,ih]

private theorem transport (h : (OddWeirdFourEightNineFiveCertificateArithmetic.State.scan 567 968 9 5).Closed) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  change OddWeirdFourEightNineFiveCertificateArithmetic.Search 567 968 9 5 at h
  have run := h
  intro xs hlen q e hexp fits candidate
  have localFits : OddWeirdFourEightNineFiveCertificateCoordinates.TailFits (9) (xs ++ [(q,e)]) := by
    generalize hp : ((9):ℕ) = p at fits ⊢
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
    (OddWeirdFourEightNineFiveCertificateCoordinates.powerSum_eq_sum p a).symm
  have divisorEq := sameDivisorSums OddWeirdFourSevenSplitCoordinates.divisorSum_append (by rfl) (by
    rintro ⟨p,a⟩
    exact congrArg (fun s : ℕ => s*1) (coordinateSumEq p a)) xs
  have terminalEq := sameTerminalSums OddWeirdFourSevenSplitTerminal.powerSum_succ_mul (by intro p; rfl) q e
  have sum_3_4 : OddWeirdFourEightNineFiveCertificateCoordinates.powerSum 3 4 = 121 := by decide +kernel
  have sum_7_1 : OddWeirdFourEightNineFiveCertificateCoordinates.powerSum 7 1 = 8 := by decide +kernel
  obtain ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩ := candidate
  simp only [numberEq,divisorEq,terminalEq,coordinateSumEq,sum_3_4,sum_7_1,
    (by decide : (3:ℕ)^4=81),(by decide : (7:ℕ)^1=7),(by decide : (81:ℕ)*7=567),(by decide : (121:ℕ)*8=968)]
    at noSubset lo deficient primeEq size positive small
  exact run xs hlen q e hexp localFits ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  exact transport OddWeirdFourEightNineFiveCertificateArithmetic.close0
