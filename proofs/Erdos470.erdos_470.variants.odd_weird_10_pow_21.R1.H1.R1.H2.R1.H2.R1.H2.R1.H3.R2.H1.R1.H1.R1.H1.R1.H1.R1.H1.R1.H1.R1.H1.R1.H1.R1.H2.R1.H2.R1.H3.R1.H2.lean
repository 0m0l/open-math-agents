import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

/-!
The kernel checks this finite certificate by evaluating the exact integer
bounds and divisor subset residues at each leaf.

Checker, soundness proofs and transport by Maurizio Parton with Codex, taken from
the accepted proofs of the sibling steps. Uses the coordinate lemmas from #15985.
The certificate data below were generated with Claude Code.
-/

-- Credit: Maurizio Parton with Codex (checker, soundness proofs, transport)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H4.R1.H1.R1.H3.lean

namespace OddWeirdThreeEightSevenCubedCertificateCoordinates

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


end OddWeirdThreeEightSevenCubedCertificateCoordinates

namespace OddWeirdThreeEightSevenCubedCertificateCoordinates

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

end OddWeirdThreeEightSevenCubedCertificateCoordinates


/-
Tail bounds of the search calculus used by the certificate checker.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

Adapted from the verified Core module of the original search (itself extending H4,
PR #149992). This file uses it for `Power 27 40 7 3 5`.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdThreeEightSevenCubedCertificateCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdThreeEightSevenCubedCertificateCoordinates

namespace OddWeirdThreeEightSevenCubedCertificateCoordinates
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

end OddWeirdThreeEightSevenCubedCertificateCoordinates

namespace OddWeirdThreeEightSevenCubedCertificateCoordinates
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

end OddWeirdThreeEightSevenCubedCertificateCoordinates






namespace OddWeirdThreeEightSevenCubedCertificateIntervals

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


end OddWeirdThreeEightSevenCubedCertificateIntervals

namespace OddWeirdThreeEightSevenCubedCertificateResidues

open OddWeirdThreeEightSevenCubedCertificateIntervals Finset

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

end OddWeirdThreeEightSevenCubedCertificateResidues


namespace OddWeirdThreeEightSevenCubedCertificateTerminal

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

end OddWeirdThreeEightSevenCubedCertificateTerminal

namespace OddWeirdThreeEightSevenCubedCertificateArithmetic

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

end OddWeirdThreeEightSevenCubedCertificateArithmetic

namespace OddWeirdThreeEightSevenCubedCertificateFloors

open OddWeirdThreeEightSevenCubedCertificateCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdThreeEightSevenCubedCertificateArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdThreeEightSevenCubedCertificateArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdThreeEightSevenCubedCertificateFloors

namespace OddWeirdThreeEightSevenCubedCertificateFloors

open OddWeirdThreeEightSevenCubedCertificateCoordinates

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

end OddWeirdThreeEightSevenCubedCertificateFloors

namespace OddWeirdThreeEightSevenCubedCertificateFloors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdThreeEightSevenCubedCertificateArithmetic.primeTest p = true := by
  change (if OddWeirdThreeEightSevenCubedCertificateArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdThreeEightSevenCubedCertificateArithmetic.primeTest p = true
  by_cases test : OddWeirdThreeEightSevenCubedCertificateArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdThreeEightSevenCubedCertificateArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdThreeEightSevenCubedCertificateArithmetic.primeTest_true]
  · exact OddWeirdThreeEightSevenCubedCertificateArithmetic.primeTest_true p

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

end OddWeirdThreeEightSevenCubedCertificateFloors

namespace OddWeirdThreeEightSevenCubedCertificateArithmetic

open OddWeirdThreeEightSevenCubedCertificateCoordinates OddWeirdThreeEightSevenCubedCertificateFloors Finset

private def Candidate (b s q e : ℕ) : Prop :=
  (¬ ∃ S⊆b.divisors,∑ d∈S,d = s*OddWeirdThreeEightSevenCubedCertificateTerminal.powerSum q e-2*(b*q^e)) ∧
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdThreeEightSevenCubedCertificateTerminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdThreeEightSevenCubedCertificateTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdThreeEightSevenCubedCertificateTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdThreeEightSevenCubedCertificateTerminal.powerSum q e := by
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

private theorem close_common {a b n s p r : ℕ} (check : OddWeirdThreeEightSevenCubedCertificateResidues.closed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*OddWeirdThreeEightSevenCubedCertificateTerminal.powerSum q e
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
  exact candidate.1 (OddWeirdThreeEightSevenCubedCertificateResidues.closed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

private theorem close_gcd {n s p r : ℕ} (check : OddWeirdThreeEightSevenCubedCertificateResidues.closed n s=true) : Search n s p r :=
  close_common check (dvd_refl _) (dvd_refl _)

private theorem close_power_gcd {n s p e r : ℕ} (check : OddWeirdThreeEightSevenCubedCertificateResidues.closed n s=true) : Power n s p e r := by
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
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdThreeEightSevenCubedCertificateTerminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdThreeEightSevenCubedCertificateTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdThreeEightSevenCubedCertificateTerminal.checkTerminal_sound check current.2.1 current.2.2.1.le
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
  OddWeirdThreeEightSevenCubedCertificateResidues.closed n s || OddWeirdThreeEightSevenCubedCertificateTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdThreeEightSevenCubedCertificateTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdThreeEightSevenCubedCertificateTerminal.lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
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
      OddWeirdThreeEightSevenCubedCertificateResidues.closed n s || decide (10^21 ≤ n*cachedMinimum p (r+1)) || decide (2*n ≤ s) ||
      decide (1<p ∧ s*cachedNumerator p (r+1) ≤ 2*n*cachedDenominator p (r+1))
  | .power n s p e r =>
      OddWeirdThreeEightSevenCubedCertificateResidues.closed n s || decide (0<p ∧ 10^21 ≤ (n*p^e)*cachedMinimum (p+2) (r+1)) ||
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

end OddWeirdThreeEightSevenCubedCertificateArithmetic


namespace OddWeirdThreeEightSevenCubedCertificateArithmetic

open OddWeirdThreeEightSevenCubedCertificateCoordinates OddWeirdThreeEightSevenCubedCertificateFloors ArithmeticFunction Finset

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
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdThreeEightSevenCubedCertificateTerminal.powerSum q e := by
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
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdThreeEightSevenCubedCertificateTerminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdThreeEightSevenCubedCertificateTerminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  apply branches _ slotsLo slotsHi allowedHere ys rfl q e repeatPower fits
  simpa only [num,sumB] using candidate

end OddWeirdThreeEightSevenCubedCertificateArithmetic

namespace OddWeirdThreeEightSevenCubedCertificateArithmetic
open OddWeirdThreeEightSevenCubedCertificateCoordinates
open OddWeirdThreeEightSevenCubedCertificateFloors OddWeirdThreeEightSevenCubedCertificateResidues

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
  OddWeirdThreeEightSevenCubedCertificateTerminal.checkTerminal (10^21) n s p || (fclosed n s || !(primeFast (OddWeirdThreeEightSevenCubedCertificateTerminal.lastPrime n s)))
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
  let total := sigma*OddWeirdThreeEightSevenCubedCertificateTerminal.powerSum q e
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


private def s0 : State := .power 213003 384000 31 1 3
private def z0 : Certificate := (decode 4096 0x1e0f3c78f7aaab67dd83deab7aaacf3dbd5558f078f7aaacf566f3d6f55560f0f1ef555f3eedeab33cf1ef1ef555562fbb37bc78f7bd5556cfbb3deaab3de78f3d5559ef559bcf7ab7aaab079e3deab67dd87adeaab0f1ef1ef555562fbb33c78f7aaab67ddbc79eaad9f7678f56f555983c7bd557cfbb31e3def5557cfbb33c7bd56cfbb378f3d55b3eecf1e3d555679eb31ef558f555583cf559eacc79eab3c7aab3c7aab3dedeab33d9eb3deacf7b7ab7aaab).1
private def s1 : State := .scan 6177087 11520000 31 3
private def z1 : Certificate := (decode 4096 0x3c7bcf79ef3c079e7aaaaaaaaabf3f7679ef1e78f0f3de7bd555555555a1fbb3c79eaaaaaac7878f0f3de7bdeaaaaaaaf8fdd9bdef1e78f0f3de7bd555555555a1fbb0f3de3cf7aaaaafdf7663c3c7bd559bd5555555981e7bcf7aaaaecfdd8f3de7bcf01e78f783def555555555555555d9fbb33c3cf79ef3c079e3de7aaaaaaaaaaaaaad4fdd83cf7aab23f7663cf1e1e7bcf79eaaaaaaaaac8fdd98f78f7aaae0fdd9ef1e78f0f3deaaaaaaaae0fdd9bcf78f3c7879ef55555555581fbb3de3cf78f3cf55555576fbb30f66663def59bd555555583c78f78f3deaaaaac5f767aab0f78f3de3deaaaaabd7dd9bcf1ef1e7bd555558beecf7aaacc1ef1e7bc7aaaaaad5f7663de3cf78f7aaaaaab57dd98f1ef1ef555562fbb331e3de3cf7aaaaaaf9f760f7aacccc799bd555583c7bd556f599e3deab67dd99e3cf555678f566f559bcf7ab33deccf55bd555).1
private def s2 : State := .scan 179135523 334464000 31 3
private def z2 : Certificate := (decode 4096 0xf1e78f3c7879ef3de783d55555555555d1fbb1e7bc79e3c3cf7aaaaaaaaac0fdd8f0f1e7bd555bd55555558f7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaacafdd8f0f3de7bcf0f55555555e9fbb379e78f0f3de7bcf07aaaaaaaaaaaba3f761ef1e78f0f3deaaaaaaaae0fdd98f0f1e7bdeaaab37aaaaaaab1e7bcf0f5555e5fbb379ef3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaaabf3f7679e3c3cf79ef3c07bd555555555557c7eecc3cf1e1ef55555591fbb1e78f0f3de7bdeaaaaaaaab23f76f78f3c7879ef3def5555555555a1fbb0f3de3deaaabf7dd9e7bc79e3c3deaaaaaaaafdf763cf78f3cf555555bbeec787b78f7aab78f3d556f37aaaaaaaac1e1ef1e7bc7aaaaaad5f760f1ef1ef5555563d5556679ef1e7bc7bd555557afbb378f78f3de3d555556afbb78f78f3de7aaaaaae5f760f1ef555663c7bdeaaab3d5559e1e3deaabe7ddbc78f7bd5556cfbb07bd563cf556f55983d6f561eb37ab0f58f563d5bd5bd555).1
private def s3 : State := .scan 112678587 203520000 29 4
private def z3 : Certificate := (decode 4096 0xf78f079e3de0f78f1e79eaaaaaaaaaaaab5bf767bde3c3cf79ef3c079e7aaaaaaaaaaaaac4fdd8f78f3c7879ef3deaaaaaaaaad0fdd8f0f1e7bc7aaaaadef555555558f3def78f3de3deaaaaacdf763c7bc79ef55555cbeec79eaaaab3c0f7aadeadeaaab78f3de780f3c7bc1ef1e3cf3d5555555555555555e5fbb3cf0f3de7bcf01e78f7aaaaaaaaaaaaad4fdd9bc79e3c3cf79ef3c3d5555555555591fbb0f78f3c7879ef55555555707eecc7878f3deaaacde7aaaaaaaab1e7bc79ef1e7bd5555576fbb378f78f3de3deaaaaaad5f7678f7aaaab03c7bd557cfbb7acde1eb37ab7aaaade3cf79e3de3cf7aaaaab17ddbd56f558f3de3de3cf7bd55555cbeecc78f78f7aaaab17dd8f1ef7aaabe7dd9e3cf556f55583c7bd5561eb7aacde7bd5bd5558f1ef59bd5bd55).1
private def s4 : State := .power 9261 16000 23 2 4
private def z4 : Certificate := (decode 4096 0x1e1e7ab78f3de780f3c7bc1ef1e3cf3d5555555555555555e5fbb3de3cf1e1e7bcf79e1eaaaaaaaaaaac8fdd9ef3de3cf1e1ef5555555581fbb1e1e3cf7aaab7bd555555563cf78f78f3de3d555556afbb078f78f7aaaaab1eaaab3c1eb7ab7aaaac7ac79ef1e3deaabe7dd83deab7aaacf1eb7aaab1ef55558fab1ef1e079e3de0f78f1e78f1ef07bcf7bd55555555555555555555737eecf3cf79ef3c079e7aaaaaaaaaadcfdd9bde3c3cf79ef3c07bd5555555555589fbb1e3cf1e1e7bcf7bd555555555e1fbb31e1e3cf78f555559bcf5555555563cf3cf78f3deaaaabf7dd9bdef1e7bc79eaaaaab37dd9e3c7aaaaab0f1ef1e7bd555572fbb3d59bc1ef559bd5bd55566f7b3078f1ef1ef555562fbb7aaccf78f78f3def5555572fbb378f1ef7aaabe7dd9e7aaab3de78f3d55587acdeab379e6f56f55563cf7bdbd66f567aaaab).1
private def s5 : State := .scan 9261 16000 23 5
private def z5 : Certificate := (decode 4096 0xfe3de3de7bcf79e03cf1ef1eaaaaaaaaaaabf3f7679e3cf1e1e7bcf7aaaaaaaaaf0fdd83cf78f3deaaaaaddf763c3c7bd55bd55555558f3cf1ef1e7bdeaaaaae5f760f1ef5556f5559e0f5bd5bd5556f1ef3de7bcf01e78f783de3c7aaaaaaaaaaaaaaaabf3f761e3c3cf79ef3c3d5555555557c7eecdef1e78f0f3de7bd55555555787eec3cf78f3c787bd55555555fbeecc7878f7aab37aaaaaaab1e3de3cf78f7aaaaab37dd9bde3de3cf7bd55555cbeecf7aaac0f1ef555f3eedeb3787acdeadeaaabbf67edf1e79bd599ef7acdeadeaaab1ef1eadeb783d6f558f3deadeab7ade3c7b37ab7aac1eb33cdeacf556f587ab1eac79e6f56f558f3deaccf59eaadeb7955).1
private def s6 : State := .scan 5454729 10240000 41 3
private def z6 : Certificate := (decode 4096 0x1e7bc7bd5557efbb0f78f3de3d55555ebeec79eaaab33cf78f55581fbb79ef1e78f0f7aaaaaaaac0fdd9e7bc79e7aaaaabf7dd8f78f7aab37ddbde3cf78f7aaaaab37dd9ef1e7bc79eaaaaaaf5f763c7bc79ef5555598f7b7b7aaaaacc3c7bc79ef55555cbeec79eaaac1ef1ef5556afbb78f78f3def5555572fbb0f663d55560f7ab57dd8f78f3de3d555556afbb78f78f3de7aaaaaae5f763c7aaaacf78f78f3def5555572fbb78f78f3de7aaaaaae5f76f1ef1e7bcf555555cbeec78f7bd5598f7aaaab3dec7bd9bd563d58f555).1
private def s7 : State := .power 175959 320000 31 2 3
private def z7 : Certificate := (decode 4096 0x78f3c0f78f3de3d555556afbb1e7aaab07ab7aaaab1e0f78f3c7879ef55555555707eec78f3de3cf7aaaaaaedf763c3dbd5555660f78f3de3deaaaaabd7dd8f3d55587bc79ef1ef555555ebeec7bc79ef1eaaaaab57dd81ef1ef555598f555583d58f7aadeaaaac79e7bc79ef555687eecf78f3c7879ef55555555707eec1e7bc7bd5555bbeede3cf78f3deaaaaabb7dd8f0f6f6f37aaaaab307bc79ef1ef555555ebeec79eaaac7bc79ef1ef5555566fbb31e3d55561ef1e7bc7aaaaabd7dd9ef1e7bc7bd555557afbb1ef1e7bc7bd555555abeec78f7aaaab3c7bd563deab7aaaab).1
private def s8 : State := .scan 5102811 9600000 41 3
private def z8 : Certificate := (decode 4096 0x3deac8fdd879ef1ef5555fbeec7878f3deaaac3deab7aaaaab31ef5d1fbb3cf1e1e7bcf79e0f55555555555747eec79e3c3cf79ef3d55555555591fbb1e7bd581fbb79ef1e78f0f7aaaaaaaac0fdd9e7bc79e3c3cf555555555fbeec78f78f3deaaade3cf7bd5556f1ef558f3d55bd555559878f3def55576fbb1e1edef5555583cf7aab77ddbc79ef1e7bd5555576fbb1e3dedef555559e3cf78f3deaaaaaddf7663c7bd9bdedeaaaab1fb7ddbc79ef1e7bd5555576fbb78f3de3cf3d555555dbeedef1e7bc79ef55555566fbb1e663dedef5bcf56f7b7b7aaaaac1e7aab1e7aab1e3d5563c7bd5558f555).1
private def s9 : State := .scan 158187141 307200000 37 2
private def z9 : Certificate := (decode 4096 0xf3de079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac57f766f3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab29fdd8f1ef07bcf781e079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc9fdd9e3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab31fdd9ef3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaadefddbcf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaab7bf760f3c7bc1ef1e3cf1e3de0f79ef0f5555555555555555555555adfbb1e3cf1e1e7bcf79e03deaaaaaaaaaaabe3f7678f0f3de7bcf01e7aaaaaaaaaaaabe3f76f3c7879ef3de780f555555555555b1fbb7bcf1e1e7bcf79e07aaaaaaaaaaab63f7660f78f3c7879ef3deaaaaaaaaaaccf78f3c7879ef3d55555555567bc79e3c3cf5555555661e7bd5563cf3d5558f3c7aaaac1ef5667bd59ef555555555555).1
private def s10 : State := .scan 5102811 9600000 31 3
private def z10 : Certificate := (decode 4096 0xf3cf79e3c1e1e7bcf79e1eaaaaaaaad4fddbc0f3c7879ef3def55555555591fbb3c3cf1e1e7bd555555583deadeaaaaaaaaaaac1f7679ef0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c7bd55555555555555555555555555555555555555ecfeecf7bc1ef1e3cf1e3de0f79ef03c0f3de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaf07f763c79e1e7bcf79e03cf1ef5555555555555a9fbb798f1e78f0f3de7bdeaaaaaaaab23f763c7aaccf63cf1e1e7bd55555558f3deadeaaaaaaaaaaac1f7679e7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1ef555555555555555555555555555555555555555555555555907fbb3787bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf67f7678f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaabe1fdd98f1ef0f3de7bcf01e78f78f55555555555555e9fbb378f1e78f0f3de7bcf555555555647eecf78f3c7879ef3deaaaaaaaaacde3cf1e1e7bdeaaaaaaab1e79eab3deaaaaaaaaaaaac1f763f60fbb0787bd5d9fbb1e78f0f7aaaaad8fdd8f0f1e7bc7bd55555879ef1ef5555583def55bd555555566667d55).1
private def s11 : State := .scan 147981519 278720000 41 3
private def z11 : Certificate := (decode 4096 0x3cfc9fbb3c7879ef3de780f7aaaaaaaaaaaaf8fdd8f1ef55e1fbb7bc79e3c3cf79ef555555555687eec3c79ef1ef55555dbeecc3c79ef5556f1e7bc7aaaaac3cf7aaac79ef7aaab7aaaaab3079ef1ef5555fbeec7878f3deaaac3deab7aaaaac79ef1ef555607eecf3de3cf1e1ef555555557efbb1e1e3deaade3cf7aaab78f7aadeaaaab0f3de3deaaabf7dd9e7bc79e3c3deaaaaaaaafdf763cf78f3cf555555bbeec79ef1e7bc7bd555557afbb31ef1ef556f1e7aaadef6f5555583cf55607bc79ef55555987b7b7aaab1e3deaaac7bd9bd555).1
private def s12 : State := .power 147981519 278720000 31 1 2
private def z12 : Certificate := (decode 4096 0x7bcf79e3c3cf79ef3c1eaaaaaafcfddbc783cf1e1e7bcf7bd55555555647eec3cf1e1e7bcf7bd55555555583c7879ef5555559e7aaaaaaaaaaaab87ddbcf78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7bd555555555555555555555555555555555555555555555555565bfbb3cf3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafc7f763c7bcf79ef3c079e3de0f7bd55555555555557e7eede3c3deba3f7661eac79e3c3cf79ef7aaaaaaaaab1e78f0f3deaaaaab3d55555555555c3eecf3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab50ff766f781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab15fdd9ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f0f555555555555555555555555555555555555555dcfeecf3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaab11fddbc1ef1e3cf1e3de0f79ef03c0f3de78f7bd5555555555555555555555555643fbb1ef3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaababf7663de1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f767879ef3de780f3c7bdeaaaaaaaaaaaaad4fddbc7879ef3de780f3c7bd5555555555555c9fbb31e7bc79e3c3cf79ef5555555556f1e78f0f3de7bdeaaaaaaaaab78f3c7879ef3deaaaaaaaab1e78f0f3def555555558f3cf559ef55555555555560fbb).1
private def s13 : State := .power 175959 320000 29 3 3
private def z13 : Certificate := (decode 4096 0x1ef3cf78f90feec783c3cf79ef3c07bd5555555555a9fbb781e78f0f3de7bdeaaaaaaaab23f763c79e3c3cf79ef55555555561e78f0f3deaaaaaaac1ef567aaaaaaaaaaaac1f763cf03cf78f3deaaaaaddf763c3c7bd55bdeaaaab079eaadeaaaab7bcf79e3c7bc1e3c3cf79ef3c3d5555555557c7eecf0f3c7879ef3def55555555560f1e1e7bd5555567aaaaaaaaaaab87dd9e7bdef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab79fdd9ef07bc78f3c78f783de7bc0f03cf79e3def5555555555555555555555555590feec78f3c3cf79ef3c079e3deaaaaaaaaaaaab53f767e4fdd98f1e78f0f3de7bdeaaaaaaaab23f763c7bd55987bd563cf1e1e7bd55555558f3deadeaaaaaaaaaaac1f763c1e3c3cf79ef7aaaaaaabe3f763de3cf1e1e7bcf7aaaaaaaaab43f763c3c79ef1eaaaab0f3def5556f55555663c78f0f7aadeaaaab0f3de3cf1e1ef555555557efbb1e7bc79ef555556efbb1e1e3deaade3deaadef6f5555583cf5563c7aaadeaaaab).1
private def s14 : State := .scan 4047057 7680000 47 3
private def z14 : Certificate := (decode 4096 0x79eaac78f79ef1e78f0f3deaaaaaaaae0fdd8f3de3cf7aaaab3c3deab1ef5555555563c7bc79e3c3cf79ef7aaaaaaaaabc3f76f78f3c7879ef3def5555555555a1fbb78f3de3cf3d555563c7bd55987bd563cf5563dedeaaaaaaaac78f7bc79e3c3cf79ef7aaaaaaaaaad0fdd9bde7bc79e3c3cf7aaaaaaaaac0fdd9bcf78f3c7879ef55555555581fbb07bc79ef5555667bc79e3d555559ef1e7aaacc3deab31e7bd5563deaaaaaaaac780f3deaab7ac3cf7bd5558f3def55567ab0f3deaab31e7bcf55558f559ecf58f56f5555).1
private def s15 : State := .power 4047057 7680000 43 1 2
private def z15 : Certificate := (decode 4096 0x78f1ef0f7b43f767aaaaaaacf79e3de0f78f1e78f1ef07bcf781ef5555555555555555555556f7eec78f78f0f3de7bcf01ef55555555555627eedef3c7879ef3de783d55555555556c7eec7bde3cf1e1e7bcf7aaaaaaaaab43f767bc79e3c3deaaaaaac1ef56f555555555678f783de3c79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaaaaaaaab81fdd98f1e3c3cf79ef3c079e7aaaaaaaaaaaab93f766f79e3c3cf79ef3c0f555555555556c7eec7bde3cf1e1e7bcf7bd555555555687eec78f3c7879ef555555559bc79e3c3cf55555558f3cf559ef5555555555679e78f783de3c79e3c7bc1ef3de07bd555555555555555555555777eecf3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaabbbf760f3c7bc1ef1e3cf1e3de0f79ef0f5555555555555555555555adfbb1e3cf1e1e7bcf79e03deaaaaaaaaaaabe3f7678f0f3de7bcf01e7aaaaaaaaaaaabe3f76f3c7879ef3de780f555555555555b1fbb79e78f0f3de7bcf07aaaaaaaaaaaba3f7679e3c3cf79ef3c0f555555555555d1fbb1e78f0f3de7bcf03d55555555555591fbb07bc79e3c3cf79ef5555555555667bc79e3c3cf79eaaaaaaaaab3de3cf1e1e7aaaaaaab30f3deaab1e79eaaac79e3d55560f7ab33deacf7aaaaaaaaaab).1
private def s16 : State := .scan 125458767 245760000 67 2
private def z16 : Certificate := (decode 4096 0xf1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaada7f7663c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c0f5555555555555555555555555555555555e4feecf1e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaf47f7660f78f1e78f1ef07bcf781e079ef3c7bd555555555555555555555555b0feec3de3c79e3c7bc1ef3de0781e7bcf1ef07bd555555555555555555555555555b0feec1ef1e3cf1e3de0f79ef03c0f3de78f783d555555555555555555555555555d0feec1e78f783de3c79e3c7bc1ef3de07bd555555555555555555555777eecc79e3de0f78f1e78f1ef07bcf781ef5555555555555555555555677eecf1ef79e03cf1ef07bc78f3cf555555555555555595fbb30f3de7bcf01e78f783de3c7aaaaaaaaaaaaaaaab31e7bcf01e78f783deaaaaaaaaaaaade7bcf01e78f783deaaaaaaaaaaaade7bcf01e78f783def55555555555558f79e03cf1ef07bd5555555555567bcf01e78f783deaaaaaaaaaaab3de780f3c7bc1ef7aaaaaaaaaaaab3c780f3c7bd555555599e03cf1ef7aaaaaaaacf01e79eaaaaacc07bd555555555555555).1
private def s17 : State := .power 4047057 7680000 31 2 2
private def z17 : Certificate := (decode 4096 0x1e78f78f3de3cf1e1e3cf7aadef555555555555562fbb3c78f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad53fddbc78781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d5555555555555555555555555555555555555555574bfbb3def3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac27f763c1ef1e3cf1e3de0f79ef03c0f3de78f787aaaaaaaaaaaaaaaaaaaaaaaaaaae87f7678f0f1e7bcf01e78f783de3c79ef555555555555555558f79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaacf1e03cf1ef07bdeaaaaaaaaaab3c01e7aac3d6f5555555555555555555562fbb3c78f7ab5cff766f1e0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac97f767bde0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac67f766f79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f5555555555555555555555555555555613fbb1ef07bc78f3c78f783de7bc0f03cf79e3def5555555555555555555555555590feecf00f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaaad6fdd9878f3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaacde7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaaacf79e03cf1ef07bcf55555555555600f3c7bc1ef5555555556603cf1eaac3d66f5555555555555555555562fbb).1
private def s18 : State := .scan 4047057 7680000 31 3
private def z18 : Certificate := (decode 4096 0xfe3c78f3de0f07aaaaaaabe0ff763cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3cf555555555555555555555555555555555555555555555555555555555555f07fbb1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbdfddbcf783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7bd5555555555555555555555555555555555555555555555555d6feeccbf55557cfbb0f79e3c7bc79ef0f6f5555555555e3eecccc79e3c7bc1ee8fdd9e7b7aaaaaaaab379e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad37f763c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad97f7678f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab71fdd9ef1e3cf1e3de0f79ef03c0f3de78f783cf55555555555555555555555555588feec78f1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaabb3f761e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaaaccfddbde1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f767879ef3de780f3c7bdeaaaaaaaaaaaaad4fdd8f3cf1e1e7bcf79e07aaaaaaaaaaaae8fdd8f1e78f0f3de7bdeaaaaaaaaab30f3c7879ef3deaaaaaaaab1e78f0f3de7bdeaaaaaaaaac79e3c3cf55555678f55555555555599f9f5555).1
private def s19 : State := .scan 117364653 230400000 61 2
private def z19 : Certificate := (decode 4096 0xf0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555e57fbb1ef1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf5555555555555555555555555555555555555555555555555555555555a07fbb3def3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac37f7661e079ef3c7bc3d5555555555b2feecc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3cf55555555555555555555555555555555555555555578bfbb078f783de7bc0f03d555555555555653fbb378f1ef07bcf781e079ef3c7bc1e3c78f78f3de1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab49fdd9e3def07bc78f3c78f783de7bc0f03cf79e3deaaaaaaaaaaaaaaaaaaaaaaaaabc1fdd9879e03cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaaac6fdd99e03cf1ef07bc78f7aaaaaaaaaaaaafafdd9bc079e3de0f78f1e78f1ef3d555555555555555557d7eecf1e03cf1ef07bd555555555599e03cf1ef07bc78f3c7aaaaaaaaaaaaaaaacf01e78f783de3c79e7aaaaaaaaaaaaaab301e78f783de7aaaaaaacf1ef07bd555566f555555555555555555).1
private def s20 : State := .scan 3403574937 6689280000 71 2
private def z20 : Certificate := (decode 4096 0x79e7bcf01e3c1ef3deaaaaaaaaaaaafa3fdd9bc79ef0780f3de780f1e1eaaaaaaaaaaaaaaaaabe0ff763c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac03fdd8f0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae97f767879e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f5555555555555555555555555555555613fbb3007bc78f3c78f783de7bc0f03cf79e3de1eaaaaaaaaaaaaaaaaaaaaaaaaaaba1fdd983de0f78f1e78f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaaaaaaaaaaae07f76f1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaab01fdd9e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaac07f7678f783de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaaaaaafefdd9ef0f3c7bc1ef1e3cf1e3de0f79ef03d5555555555555555555555edfbb00f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaae6fdd9803c7bc1ef1e3cf3d5555555555678f783de3c79e3d5555555555583de0f78f1e7bd5555555558f783de3c79e7aaaaaaaaaac781ef1e3deaaaaaacc1ef3d5bcf555555555555555555555).1
private def s21 : State := .power 4047057 7680000 29 1 2
private def z21 : Certificate := (decode 4096 0x79ef1e7bc79e3c3cf79ef7aaaaaaaaaaaaabd7dd9ef1ef1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaadf3fdd9ef78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07bd555555555555555555555555555555555555555555555555555555a07fbb1e3c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad97f7678f0f3c78f783de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaaaaaafefdd9e0f3c7bc1ef1e3cf1e3de0f79ef03d5555555555555555555555edfbb3c01e3de0f78f1e79eaaaaaaaaaab3c7bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaf5f76783c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3def555555555555555555555555555555555555555979ffbb7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555dcbfeec78fd555ebeec78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f00f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555b13feecdf56afbb).1
private def s22 : State := .scan 93082311 176960000 37 3
private def z22 : Certificate := (decode 4096 0xf3de78f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd5555555555555555555555555555555555555555789feecf1e3def3de780f3c7bc1ef1e3cf3d5555555555555555697eec7bc3cf79ef3c079e3de3d55555555555557a7eecf79e3c3cf79ef3c07bd555555555557c7eec79e7aaaaaaaaaaab31e3c787bd5d9fbb07bd7c7eecf0f3deaab1ef5555555556679e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def5555555555555555555555555555555f8feecc78f3cf79ef3c079e3de0f7bd55555555555555b9fbb379e1e7bcf79e03cf1ef7aaaaaaaaaaaaab53f763de78f0f3de7bcf03d55555555555b1fbb3c79e3c3cf79ef7aaaaaaaaac8fdd9bc79e3c3cf79ef7aaaaaaaaab1e78f55555555555678f0f66f1e7bc79e3c3cf79ef555555555567bc79ef555bd555555663c7bc79ef1ef555558f3def559eaab378f3def559ef555bd555555).1
private def s23 : State := .scan 2140893153 4070400000 43 3
private def z23 : Certificate := (decode 4096 0x1e3c7879ef3de783d5555555d9fbb078f0f3de7bcf07aaaaaaaaaabe3f767879e3c3cf79ef7aaaaaaaaab078f0f3de7bd55555559eaaaaaaaaab3c78f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaabd1fdd8f079ef3def5555b9fbb1e7bcf79e03cf1ef07bd55555555555555d9fbb079ef3deaaaaccfddbc3cf79ef3c079e3de3d55555555555557a7eec7bcf1e1e7bcf79e0f55555555555b1fbb079ef55647eecc3cf7aaac79e3c3cf79ef5555555558f3c787bd555567aaaaaaaaaac1e0f1e1e7bcf79e1eaaaaaaaaabe3f76f0f78f3c7879ef3deaaaaaaaaad0fdd9e1e78f0f7aaaaaab07bd5bd555555558f078f0f3de7bd5555557c7eecde3cf1e1e7bcf79e1eaaaaaaaaaaac8fdd8f3de3cf1e1e7bd5555555563c79ef55566f1e7bd5563dedeaaaaaaaac780f3de3deaaaab07bdeab3d556f1e7bc7bd555563cf7bd563d9bd55581ef56f558f3def559ef5558f555555).1
private def s24 : State := .scan 2140893153 4070400000 29 3
private def z24 : Certificate := (decode 4096 0x1e79ef1e78f0f3de7bcf00f67aaaaaaaaaaaaaaaabf7ddbc7bc01e3c1e3c7bc783deaaaaaaaaaaaaaaaac81ff767bc0f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef555555555555555555555555555555555555555555555555555555555555557f1feec7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabedfdd9e3c3cf787bc78f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaab61fdd9e1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaae07f767803c7bc1ef1e3cf1e3de0f7bd5555555555555555678f783de07ab7aaaaaaaaaaaaaaaaaaaaaaaabb7ddbcf78f3de3cf1e1e7879e7aaacefdd9e01ef555637eecf03d55555555555555557afbb78f1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaab0eff76f1e3c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c787bd55555555555555555555555555555555555555555555555555556bbfbb3def79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab79fdd8f1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def55555555555555555555555555555556e3fbb3c7879e780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb7bcf01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaaaeafdd9e3c079e3de0f78f1e79eaaaaaaaaaaaaaaacf0078f783deaaaaab07bc7aaab7aaaaaaaaaaaaaaaaaaaae5f763cf79e3c3cf01e79eaaaaaaeafdd9e7bcf01e79eaaaaaaab4bf7603cf79ef3c1eaaaaaaab33f7678f1e1e7bcf79e0f55555555557c7eec1e3c3cf79ef3c3d55555555559e7aaaaaaaaaaab37d555).1
private def s25 : State := .power 175959 320000 23 2 3
private def z25 : Certificate := (decode 4096 0x1e3de3cf78f3c78787bdeac47f760f7bd55b0feecf0f783deaaaae07f767803c7bd5560f7aac7aaaaaaaaaaaaaaaaaaaedf76f78f78f3de079ef556e3fbb3c3c7bc1ef1e3d5555555603fbb0f0f01e78f783deaaaaaaaaab6bf7679e03cf1ef07bd5555555555d5fbb3c780f3c7bc1ef555555555567803c7bd5560f7aac7aaaaaaaaaaaaaaaaaaaaae5f763cf79e3c79e7aaaabd1fdd8f03cf79ef3c079e3de0f7aaaaaaaaaaaaaabb3f767879ef3de780f3c7bc7aaaaaaaaaaaaaaf4fdd879e3c3cf79ef3c1eaaaaaaaaaab63f763c79e3c3cf79ef7aaaaaaaaaac3cf1e1e7bcf7aaaaaaaaac1e3c3deaaaab3cf5555555555583c3cf1e1e7bcf79e0f55555555555b1fbb0f3c7879ef3de787aaaaaaaaaaab23f760f78f3c7879ef5555555559e1e7bd5561edeaaaaaaaac780f3de3deaaaab07bdeab3d55607bd5bd56f555555555587eac79e7bde7879e3c1eaaaaaaab4eff763cf1e1e79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab49fdd9e1e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaf47f767803c7bc1ef1e3cf1e3de0f79ef03c0f5555555555555555555555559e3de0f781e79eaaac1e7aadeaaaaaaaaaaaaaaaaaaaaaaaabf7dd9bcf78f3de3cf1e1e79fdbf767bdeaaaaaaaaaaaaaf5f766f1ef1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabedfdd9e781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d55555555555555555555555555555555555555557cbfbb378f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c7bd5555555555555555555555555555555555555673fbb1e7878f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555580feecc3c3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaadafdd9bde780f3c7bc1ef1e3cf1eaaaaaaaaaaaaaaababf767bcf01e78f783de3c79e7aaaaaaaaaaaaaaab0079e3de0f78f1e7bd55555555555556603cf1ef07bdeaaaaaac1ef1eaaacdeaaaaaaaaaaaaaaaaaaab97dd8faaab).1
private def s26 : State := .power 3343221 6096000 31 1 3
private def z26 : Certificate := (decode 4096 0xf1e783cf78f3deaaaabf7dd8f0f1ef556f555560f56f555563c3c7879ef3de780f7aaaaaaaaaaab13f7678f1ef0f6f55555559bc79ef1e78f0f7aaaaaaaac0fdd98f0f1e7bd5559bd555583cf5566f555563cf1e3c3cf79ef7aaaaaaabe3f7679e3c3cf79ef3c1eaaaaaaaaaaae8fdd87bc79e3c3cf7aaaaaaaab83f76f3de3cf1e1e7bd55555555607eec7878f3def5555bc79ef55561e7bd55667aaaaaacc0f3de3cf7aaaaab77dd8f0f6f555561e7bc79ef55555fbeecc7878f7aab37aaaab079ef1e7bd55555bbeec79ef1e7bd55555bbeede3cf78f3cf55555576fbb1e1ededef5bcdeaaaab07ab1e3d5563c7bd5559eaaaab).1
private def s27 : State := .scan 96953409 182880000 31 3
private def z27 : Certificate := (decode 4096 0xf3de78f1ef01e7bcf79e03cf1ef55555555555599fbb3cf1e1e7bcf79e03cf3d555555555555627eec1e3c3cf79ef3c3d55555555559e7aaaaaaaaaaaad1f766f3c3c3cf0f3c781ef007bd55555555555555555eb7fbb37bc7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab40ff7679ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f0f555555555555555555555555555555555555555dcfeecc78f79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaab4bf766f1ef1e1e7bcf79e03cf1eaaaaaaaaaaaaac4fdd9ef3c7879ef3de783d55555555556c7eecde79e3c3cf79ef3c1eaaaaaaaaaaae8fdd8f3c7879ef3def555555559e03deaacdeaaaaaaaaaaaaae1f763cf78f3de7bcf01e78f783deaaaaaaaaaaaaaaecfdd878f0f3de7bd5555557c7eecc7878f3de3deaaaaacde3cf78f7aaaaac79ef7aac7b37aaaaaaaacc78f1e1e7bdeaaac3dbd55555599ef78f3c7879ef3deaaaaaaaaad0fdd98f1ef1e7bc7aaaaacc3deab31e7bdeaaacf55555678f0f1ef5566f555663d55555).1
private def s28 : State := .scan 2811648861 5309616000 31 3
private def z28 : Certificate := (decode 4096 0x1ef79e3c7bc79e0f3de7bcf01e78f7aaaaaaaaaaaaccfdd878f0f3de7bcf01e79eaaaaaaaaaaaab13f7678f0f3def5555555555555555e3eecf79e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f55555555555555555555555555555555555555555555555555555555555ee7fbb3c79ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab35fdd8f1ef01e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaaaaabebf767b31e1e1ef555a9fbb33f27eede3c3cf79ef3c079e7aaaaaaaaaaaaac4fdd8f3c7879ef3de787aaaaaaaaaab3cf555555555555a3eec7879ef3c079e7aaaaaaaad2fdd87879ef3de780f7aaaaaaaaaab53f763c0f3de3cf7aaaaab77dd879ef1e7bd5555563cf3dbd5555555598f1e3c3cf78f7aaaaac79eaaaaaab0f3c7879ef3de783d55555555555d1fbb1e78f0f3de7bcf0f55555555555647eec7878f3de3deaaaaade3cf78f7aaaaab0f3de3deaaaab1e7bc7aaaab1e7bd555555583c3c79ef7aaaadeaaac7878f3deaaacde3cf556f55558f3d555555).1
private def s29 : State := .scan 76894083 146304000 41 3
private def z29 : Certificate := (decode 4096 0xf7879ef3c0f0f3c3cf1e07bc7aaaaaaaaaaaaaaaaaaab06ff7678f1ef780f3c7bc1ef1e3cf1e3def555555555555555557d7eec7bcf79ef3c079e3de0f78f1eaaaaaaaaaaaaaaaafcfdd9ef3c3cf79ef3c079e3deaaaaaaaaaaaab53f763cf1e1e7bcf79e0f555555555559e3c3cf55555555555555598f1e3c7bcf7aab0bf760f0f7aaad4fdd9e79e3c3deaaaab63f760f7ab3d55555555566787bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf67f7663c7bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaad2fdd9bcf3de7bcf01e78f783de7aaaaaaaaaaaaaaadcfdd8f78f0f3de7bcf01e78f5555555555555627eecf79e3c3cf79ef3c1eaaaaaaaaaab63f766f1e78f0f3de7bcf07aaaaaaaaaaaab1e78f0f3de7bdeaaaaaaab3c7aaaaaaaaaaab3c78f78f1e78f0f3de7bdeaaaaaaaab23f763d9bc79e3c3cf7aaaaaaab1e7bd5bd5555555598f1ef1e7bc79ef5555558f3de3deaaacf7bd555667b31e7bcf5567bd9bd5563d555555).1
private def s30 : State := .scan 76894083 146304000 29 3
private def z30 : Certificate := (decode 4096 0xf79ef1ef1e1e7bcf03c3cf0f3c781ef007bd555555555555555555555555675feecf1e1e7bde7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79ef55555555555555555555555555555555555555557f3fbb3c3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79ef555555555555555555555555555555555555b4feecf01e78f783de079e3c7bc1ef3de3d5555555555560f1e3de0f79ef5555555559e3d5555555555555555555555555581fbb37bde3cf78f3c7879ef3cf6f55555555555559beecc7bc7879ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba8ff7678f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbdfdd9bcf3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e787bd55555555555555555555555555555555555555555555555dafeec7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c3d55555555555555555555555555555555555733fbb3c1ef1e3cf1e3de0f79ef03c0f3de78f783cf55555555555555555555555555588feecc3c1e78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaaacefdd9bc1e78f783de3c79e3c7bc1ef3de1eaaaaaaaaaaaaaaaaaaaaab5bf767bcf01e78f783de3c79e3c7bcf5555555555555555555803cf1ef07bc78f3cf555555555555556603c1ef07bdeaaaaacc7bcf5555555555555555555555abeec79f555).1
private def s31 : State := .scan 1842114771 3475200000 31 3
private def z31 : Certificate := (decode 4096 0x1e7bcf1e3de079ef3de780f3c7bc1ef55555555555555767eecf3c7879ef3de780f3cf555555555555589fbb078f0f3de7bcf0f5555555555679eaaaaaaaaaaab47dd9ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf83fdd9ef783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab19fdd8f07bcf01e78f7aaaaaaaabcbf76f79ef3c079e3de0f78f1e7bd5555555555555555717eec7bcf79e03cf3d55555555617eecc78f0f3de7bcf01e79eaaaaaaaaaaaae4fdd878f0f3de7bcf0f5555555555f1fbb33cf1e1e7bcf7bd55555556c7eecf3c7879ef3de787aaaaaaaaaaae8fdd8f3c7879ef3deaaaaaaacf01ef5566f5555555555555a3eec79ef1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaabb3f763cf1e1e7bcf79e0f55555555555b1fbb1e1e3cf78f7aaaaab0f3de3deaaaab07bdeab3d555555598f1e3c3cf7bd55587b7aaaaaab1e3cf1e1e7bcf7bd555555555e1fbb7bc79e3c3cf79ef555555555687eec7878f3de3d55556f1e7bcf555561e7bdeaaac79ef7aaab3d5555583c3c7bd55bd5558f0f1ef5566f7b7aaaacf55555).1
private def s32 : State := .scan 63521199 115840000 29 4
private def z32 : Certificate := (decode 4096 0x7b79ef3c7801e78f783de3c79e7aaaaaaaaaaaaaac6fddbc787879ef3de780f3c7bd5555555555556a7eec3c3cf79ef3c079e7aaaaaaaaaaaab93f760f1e1e7bcf79e0f555555555559e03cf79ef55555bd55555555555568fbb1e7bcf3cf1e1e7bcf79e1eaaaaaaaaaaba3f763c3c79ef1ef5555561e7bc7bd555563cf555555583c3c79ef55561ef55bd55563deaaaaaadf6f1e7bc3cf78f3c787bd55555555fbeec7878f7aab7aaaab07ab7aaaab1e7bde78f0f3de7bcf07aaaaaaaaaaad8fdd8f3de3cf1e1e7bd55555555607eec7878f3def5555bdeaaaaacc0f3de3cf7aaaaab77dd8f0f1ef556f555560f3de3cf7aaaaab77ddbc79ef1e79eaaaaaaedf7607bc79ef1eaaaaaacc3dbdeb79bd555560f3d558f1eaab7aaaab1e78f5bd56603d6f56f59bd555).1
private def s33 : State := .scan 1460987577 2780160000 43 3
private def z33 : Certificate := (decode 4096 0xf1e3cf79ef3c079e3de0f7aaaaaaaaaaaab8bf761e1e7bcf79e03cf1ef5555555555557a7eecf3cf1e1e7bcf79e0f55555555555b1fbb078f0f3de7bdeaaaaaaab3cf555555555559e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79ef555555555555555555555555555555555555b4feec7879ef3c079e7aaaaaaaad2fddbde7bcf01e78f783de3c79ef55555555555555555c5fbb1ef3de780f7aaaaaaab0bf7679ef3de780f3c7bc1ef7aaaaaaaaaaaaaab73f763c7879ef3de780f3cf555555555555727eec79e3c3cf79ef7aaaaaaaad8fdd98f3c7879ef3deaaaaaaaba3f7679e3c3cf79ef3c3d5555555555747eec79e3c3cf79ef5555555678f5555555555560f07879ef3de780f3c7bd5555555555556a7eede079e3c3cf79ef7aaaaaaaaac8fdd9e1e78f0f3deaaaaaaac1ef56f5555555563c1e1e7bcf79e03deaaaaaaaaaad4fdd9bcf1e1e7bcf79e03deaaaaaaaaaaabe3f763de3cf1e1e7bcf7bd555555555e1fbb1e3cf1e1e7bcf7aaaaaaaaab378f3c787bd5555558f3deacf7aaaaaaaaab1e03cf78f3deaaaaab07bc7bd5559e7b7aaaade3cf78f3deaaaaab1e7bc7bd5558f7acdef6f555581ef1eaab3def55563cf79eaac7b37bdbd5558f555555).1
private def s34 : State := .scan 1460987577 2780160000 29 3
private def z34 : Certificate := (decode 4096 0x79ef1e78f0f3de7bcf007bd623fbb01ef55743fbb1ef7aaaaaaaaaaaaaaaaaae0fdd8f3de7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab7aff763de7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab18ff7678f0f3def3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab09fdd9ef7bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555c8feecf0078f783de3c79e3c7bc1ef3de07bd5555555555555555555559e3de0f781e79eaaac1e7aadeaaaaaaaaaaaaaaaaaaaaaaaaaddf76f7bc79ef1e78f0f3cf783def5555e0feecf3cf1ef07bd555556f7eecf0078f78f55556f5555555555555555566fbb3de3cf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaace3fdd9ef7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bd55555555555555555555555555555555555555555555555586feec787bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf67f7678f0f3c79e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaab3bf76f0f3c7bc1ef1e3cf1e3de0f79ef03d5555555555555555555555edfbb3def01e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaaaaabebf767803c7bc1ef1e3deaaaaaaaaac1ef07bc78f555555558f787aaaaaaaaaaaaaaaaaaaaaabd7dd8f3de78f01e78f783def55555555edfbb3c079e3de0f7bd5555555557d7eec3cf79ef3c079e3de0f7aaaaaaaaaaaaabf3f7678f0f3de7bcf01e78f7aaaaaaaaaaaaad4fdd83c7879ef3de780f7aaaaaaaaaaaab3c7879eaaaaaaaaaaaaaab37d555).1
private def s35 : State := .scan 27758763963 52823424000 29 3
private def z35 : Certificate := (decode 4096 0x78f3de3cf1e1e79e78f1ef07bcf7aaaaaaaaac27f7679ef1e3cf1e3def55555555723fbb3c01e3de0f78f1e79eaaaaaaaaaab3c7bc1ef03cf7aaac3dbd5555555555555555555555555bbeede7bc79ef01ef3de07aaaaaabd9fdd9e3c3c1e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaaacefdd83cf1ef07bc78f3c78f7bd555555555555555edfbb3cf01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaafafdd9e00f1ef07bc78f7aaaaaaaaab07bc1ef1e3d555555563de1eaaaaaaaaaaaaaaaaaaaaaaf5f763cf79e3de0f79ef03c0f3deaaaaaaaaaaaaada7f763c3de7bcf01e78f783de3c79ef55555555555555555c5fbb1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaadcfdd81e1e7bcf79e03cf3d555555555555c9fbb3c79e3c3cf79ef3c3d5555555555747eec1e3c3cf79ef555555567aaaaaaaaaacf1e3c78f0f3de7bcf01ef555555555555f1fbb0f1e78f0f3de7bdeaaaaaaaaaf0fdd9e1e78f0f7aaaaaab07bd5bd555555558f01e7bc79ef55555583de3d5567bdeaaab03def559eaacf555555555).1
private def s36 : State := .power 9261 16000 19 3 4
private def z36 : Certificate := (decode 4096 0x3cf1ef1e7bcf55555597eac1f47dd8f3cf6f55558f68fbb3de7bde0f79ef03c0f3de7bd5555555555555633fbb1e1e7bcf01e78f783de3c79ef5555555555555555697eede07879ef3de780f3cf555555555555727eecf1e78f0f3de7bcf0f55555555555d1fbb078f0f3de7bd55555559eaaaaaaaaaab47dd8f3de7bde3cf1e1e7bcf7aaaaaaaaab43f763c3c79ef1eaaaab0f3deaab7aaaaacf1e3def5555bd555561e7bd5563cf79ef1e7bc79ef555555dbeec787b7aaaab3c79eaadeaaaac7bd5555678f78f3deaaaab1ef1e7bc79e3c3cf0f1e79eaaaaf47f76783de3c79ef5555556c3fbb3c01e3de0f78f1ef555555555678f783def55555555555555555555556efbb1e7bcf1e3c03cf1ef07bc78f3c78f7bd5555555555555555637eec1ef3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaaac2fdd9e7879ef3de780f3c7bc7aaaaaaaaaaaaaaf4fdd8f3c7879eaaaaaaaaaaaaaacf1e3c0f78f7aaab3c3deab7aaab07bdeab7aaaaaaaaaaab0fd58faab).1
private def s37 : State := .power 9261 16000 19 1 4
private def z37 : Certificate := (decode 4096 0xdfe0f78f55563de3cf78f3c7879e1e3deaabd1fdd9e07bc78f55555743fbb3c079e3def55555555555555555556efbb1e7bcf1e3c03cf1ef07bc78f3cf555555555555558dfbb07bcf79e03cf1ef07bc78f7aaaaaaaaaaaaaaaab0bf7679e1e7bcf79e03cf1ef5555555555557a7eec1e3c3cf79ef3c07bd5555555555559e3c3cf55555555555555678f1e07bc7bd5559e1eadeaaac1ef7aadeaaaaaaaaaaaccaff563de7bcf1e3de079ef3de780f3c7bc1ef55555555555555767eecf3c7879ef3de780f3cf555555555555589fbb078f0f3de7bcf07aaaaaaaaaaacf3d5555555555568fbb1e78f1e3c3cf78f555560f7ab7aaaaaab3deaaaab2ff79fed3fc79ef07bd563d5bd5bd66f3d655555568ff03ff7f558bfcfe3c3faaaefd9f83c79e3c3deaaaaae8fdd8f3de3cf7aaaab03f763c3c79ef7aaaadef55555566667d5583c1eb7ab7aaccf79ef56f55983d6f598f59ef567bdbd5bd66f2aaaaab).1
private def s38 : State := .scan 2676429 4912000 37 4
private def z38 : Certificate := (decode 4096 0x783de3cf1e1e7bcf7aaaaaaaaaae0fdd8f0f1e7bdeaaab0f3deaab7aaaaac1e3def5555bd5566783cf79ef7aaaaaccfdd9e1e7bcf79e03cf1ef5555555555555a9fbb3c79e3c3cf79ef7aaaaaaaaac8fdd83cf78f3deaaaabf7dd9878f3de3deaaaaade3cf78f7aaaaab0f3de3deaaaab1e7bc7aaaab3d5555566f3c7878f3def55559bc79ef5559eaaaaacf79ef1e78f0f3d5555555581fbb1ef78f3de3deaaaaacdf7661e3cf7aaab78f3deaaade3cf7bd55561ef558f7aac79eaadeaaaab3c78f7b37aaab1e3d59bd55559e3c78f7bd555563c79ef1e7bd5555576fbb7bc79ef1ef5555566fbb03de3cf7aaaaacc3dbdeb7aaaab079eaac78f5559eaacc7bd5bd9e1ecdeab1e7aab3d56f55).1
private def s39 : State := .scan 82969299 157184000 43 3
private def z39 : Certificate := (decode 4096 0xf7bd5e5fbb1e1e3cf1e1e7bd5555555e1fbb78f3c3deab0f6f55555555563f57eecc781e7bd5591fbb378f1e3d566f1ef558f7b7aaaaaaaaab3de7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaaad2fdd9ef3de780f3c7bc1ef1e3cf5555555555555555585fbb1ef1e1e7bcf79e03deaaaaaaaaaaac4fdd987bc7aad0fddbde3cf1e1e7bcf7aaaaaaaaab43f767bc79e3c3cf79ef7aaaaaaaaaab83f76f3de3cf1e1e7bd55555555c1fbb31e7bc7bd559bc7bd563cf5563d5555555567878f3deaabc3f7660f3de3deaaabf7dd8f3de3cf7aaaaab77ddbc78f66f7b7aaaaaaac78f1e7bc79ef555556efbb378f3def59bdedeaaaaaab1e1e3cf7bd55566f3d55663de6f5bdbd5555).1
private def s40 : State := .scan 82969299 157184000 37 3
private def z40 : Certificate := (decode 4096 0x79ef3c787bcf79e0f55555717eede3cf783c7879ef3deaaaaaaacf555555555556679e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef007bd555555555555555555555555555555555555555555555556e9feecde78f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf77f7679ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3cf5555555555555555555555555555555555555555555555dafeecf3c79e3c7bc1ef3de0781e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab31fdd8f079e3de0f78f1e78f1ef07bcf78f5555555555555555555556b7eecc7bcf79ef3c079e3de0f78f1eaaaaaaaaaaaaaaaafcfdd8f3de7bcf01e78f783de7aaaaaaaaaaaaaaabb3f76f0f3de7bcf01e78f783deaaaaaaaaaaaaaab33f7663cf1e78f0f3de7bcf0f55555555555647eecde3cf1e1e7bcf7bd55555555598f3c7879ef7aaaaaab0787bd555663d55555555555567bc78f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaabd1fdd9e0f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaaad6fdd83cf7aadcfdd983debe3f76f3c7879ef3de783d55555555556c7eec79ef55d1fbb31e3c7bd55987ab1e7bd5563dedeaaaaaaaaab37d5).1
private def s41 : State := .scan 77616441 147360000 37 3
private def z41 : Certificate := (decode 4096 0x7bde78f1e1eb5bf763cf7878f0f3de7bdeaaaaaab13f7678f0f3def5555555555555555e3eeccf7bde0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0aff7678f1e1e78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaaabdbf766f3c079e3de0f78f1e78f1ef3d555555555555555555b5fbb1e7bc3cf79ef3c079e3de3d55555555555557a7eecde3cf1e1e7bcf79e07aaaaaaaaaaab07879ef3de787aaaaaaaaab301e7bcf7aaaaacc3cf7aaaaaaaaaaaaaaaab3def3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef555555555555555555555555555555555555555555555555c6feecf1e1ef7e7eecde1e7bcf79e03cf1ef07bd55555555555555667eec787bd747eecde3cf1e1e7bcf7bd5555555558f3c7879ef5555559eaaaaaaaaaacc78f1e78f0f3de7bd55555589fbb1e7879e3c3deaaaaaac1ef56f5555555556678f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555703fbb31e3c7879ef3de780f3cf555555555555727eeccf66f3c7879ef3de781eaaaaaaaaaaad8fdd8f3de3cf1e1e7bd555555566f1e78f0f3d55555563cf3d567bd55555555559e3c0f7ab23f766f1e3d9bc7bd563dedeaaaaaaaacc78f78f3def5556f59bcf5bd555555).1
private def s42 : State := .scan 2250876789 4278352000 41 3
private def z42 : Certificate := (decode 4096 0xf79e3c3de780f7aaaaab2bf767bcf79e03deaaaaaab8bf763cf3cf1e1e7bcf79e1eaaaaaaaaaad8fdd83c7879ef3def555555559e7aaaaaaaaaaab31e3c783cf79ef3c1eaaaaaaab33f763cf0f3c7879ef3def55555555560f1e1e7bd5555567aaaaaaaaaacf3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaab11fdd8787aafafdd981e7bcf7aaaaecfdd879ef3de780f3c7bc1ef55555555555555599fbb3c3cf79ef55555e9fbb3c3cf79ef3c079e3deaaaaaaaaaaaab53f763c78f3deaaacc3cf7aaac79e3c3cf79ef5555555558f3c787bd555567bd555555555583c3cf1e1e7bcf79e1eaaaaaaaaaad8fddbc79e1e7bd5561edeaaaaaaaac7879e3c3cf79ef55555556c7eecde3cf1e1e7bcf7bd55555555647eec78f1e7bd5559bc79ef5558f7b3d555555556078f3de3cf7aaaaafdf763cf0f56f555556603cf78f7aaaaac79eaab78f3de3deaaaab1e7bd5559ecf5bd55555).1
private def s43 : State := .power 2676429 4912000 29 2 3
private def z43 : Certificate := (decode 4096 0x1ef78f78f3de1ecf1e1e79ef3c079e7aaaaaaacafdd9e3c07bd55556781eaaaaaaaaaaaaaaaaab97dd8f7bcf1e3cf3c7bc1ef7aaaaaab7bf763cf783c3cf79ef3c079e3deaaaaaaaaaaaab53f7678f0f3c7bd5bd55555555555555578fbb3c78f1e3c3cf79ef3c079e3deaaaaaaaaaaaab53f763cf0f3c7879ef3deaaaaaaaab078f0f7aaaaadeaaaaaaaaacf1e3cf6f555555556f1ef1e7bc79e3c3cf03deaad6fdd9e3c07bd55556783d55555555555555556afbb78f1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f07bd5555555555555555555555555555555555555555957fbb78f3def07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f555555555555555555555555555555555555ccfeec78f1e78f1ef07bcf781e079ef3c7bc1e3c7bd5555555555555555555555555557a3fbb3c7879ef3de780f3c7bc1ef1e3cf3d5555555555555555678f01e78f783de3c79ef555555555555555803cf1ef07bc78f555555555555600f1ef1eaaaac1ef558f555555555555555555555cbeec7bde79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf5555555555555555555555555555555555555555555555555555555555555555555559c7fbb1e3cf783de3c79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaaaaaaaad07f76f3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaaaeefdd8f1eccf7bf3f7663cf0f3de7bcf01e78f7aaaaaaaaaaaaad4fdd9e3c3cf7bd55555555555555578fbb3eaab).1
private def s44 : State := .scan 2676429 4912000 29 4
private def z44 : Certificate := (decode 4096 0x7f7bc7bc79ef1e78f0f3c7bcf01ef555555678f07aaab3c1eaaaaaaaaaaaaaaaaae5f7663c7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf63fdd9bc79ef3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac27f766f7bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555c8feec7bc7bc1ef1e3cf1e3de0f79ef03c0f7aaaaaaaaaaaaaaaaaaaaaaab01fdd83cf1ef07bc78f3c78f783de7bc0f55555555555555555555559dfbb30780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb30f1e7bcf01e78f783de3c7aaaaaaaaaaaaaaab379ef3c079e3de0f79eaaaaaaaaaaaab3de780f3c7bc3d555555555803cf1ef5555556603cf5bd55555555555555555557cfbb2fd56f1e783c079e3de0f7aaaaaaaaaadafdd8f03cf1e1e7bcf79e1eaaaaaaaaaaac8fddbc79e1e7bd5561edeaaaaaaaaac1e3de3cf0f56f55555558f1eaaaaaab1e7bde0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc3fdd9e3c3decafdd9bc787bd7c7eecde3cf1e1e7bcf7bd555555567bd5555555555563cf1e3de3cf0f3c7879ef555555560f7ab7aaaaaaaaaacde03d5637eecc783cf1e1e7bd555555d1fbb378f1e3deaacde3cf7aaac7bd9eaaaaaaaaab078f78f3c3deab3d555555598f1ef555555561fab1f55).1
private def s45 : State := .scan 61557867 117888000 43 3
private def z45 : Certificate := (decode 4096 0xf1ef1e7bc79e7aaaaaaaaac5f7663c78f3de780f1e0f79e3c3c78f3c7879e1e0f783de3d5555555555555555555555555555555556d1feecde0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1ef55555555555555555555555555555555555555555555555555558efeec79e79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555557e3fbb379ef1e3cf1e3de0f79ef03c0f3de78f783cf55555555555555555555555555588feec79e3de0f78f1e78f1ef07bcf781e07bd555555555555555555555557f7eec0f3c7bc1ef1e3cf1e3de0f79ef03d5555555555555555555555edfbb30780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb30f1e7bcf01e78f783def55555555555559bcf79e03cf1ef07bcf55555555555559ef3c079e3de1eaaaaaaaaac01e78f7aaaaaab301eaaaaaaaaaaaaaaaaaaaf9f7678f1ef1e7bc3cf1ef07bc78f3c78f783de7bc0f55555555555555555555557b7eec7bde780f3c7bc1ef1e3cf3d555555555555555657eecf1e1e78f79e03deaaaaaacf1e0f5556f555555555555555598f1ef7bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaab8bf763cf7bcf1e1e7bcf79e0f55555555555b1fbb1e78f0f3de7bdeaaaaaaab3cf555555599ecc79e79e3c3cf79ef3c1eaaaaaaaaaaae8fdd9bc79e3c3cf79ef3d55555555563cf1e1e7bdeaaaaaac1e1ef555598f55555558f3de3cf7aaac1ef56f5566f1e7acf7aaac7bd555555555).1
private def s46 : State := .scan 61557867 117888000 37 3
private def z46 : Certificate := (decode 4096 0x1e3cf78f3c7879ef7aaaaaaaaaab77dd9bc79e79e1ef5555917fbb378f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7bd5555555555555555555555555555555555555555555555555555f6feec0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf57f76603de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f5555555555555555555555555555555555557b3fbb30f1ef1e3cf1e3de0f79ef03c0f3de78f783cf55555555555555555555555555723fbb3787bc78f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaab61fdd9ef1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaae07f761e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaabfbf76603cf1ef07bc78f3c78f783de7aaaaaaaaaaaaaaaaab07bc1ef1e3cf1e3def555555555555598f783de3c79e7aaaaac78f7aadeaaaaaaaaaaaaaaaaaaaaaaaaedf767bc7bde0f783de3cf1e1e7bcf03c3cf3d555555555555555555555e97fbb1e7bdef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd555555555555555555555555555555555555555c2feec7bcf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab09fdd9e3c3cf1e03cf1ef07bc78f3c78f7bd555555555555555556d7eecf1e03cf1ef07bc78f3cf55555555555555567803c7bc1ef5555559e3d5555555555555555555572fbb37d5).1
private def s47 : State := .scan 1908293877 3772416000 103 2
private def z47 : Certificate := (decode 4096 0x78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3cf55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555ef7fbb3de78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555b17fbb3c07bc7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab40ff763c78f1ef1e7bd555555567bfbb31ef07bde0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1ef555555555555555555555555555555555555555568bfbb1e7bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c3d55555555555555555555555555555555555555773fbb1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f555555555555555555555555555555555555ccfeec3de0f79ef03c0f3deaaaaaaaaaaaabe9fdd981ef07bcf781e07aaaaaaaaaaaab31ef07bcf781e079ef3c7bc1e3c78f78f7aaaaaaaaaaaaaaaaaaaaab1e3d566f03c0f3de78f783c78f7aaaaaaaaaaaaaaaab03c0f3de78f783cf5555555555581e7bcf3d555555555555555555555555555555555).1
private def s48 : State := .scan 1415830941 2716336000 37 3
private def z48 : Certificate := (decode 4096 0x1ef3de3cf1e1e7bdef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab79fdd9e78f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaea7f7678007bc78f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaae87f7678f783c3c79e3c7bc1ef3de07aaaaaaaaaaaaaaac0f3c78f783de7bdeaaaaaaaaaab078f1ef07bdeaaaaaaab3c7aaaaaaaaaaaaaaaaaaaaaaaaaab03f767bde3cf78f3c7879ef3de7aaaaaaaaaaaaab37dd9bc7bcf78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1ef5555555555555555555555555555555555555555555555755feec79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf17f763cf1e1e7bde03cf1ef07bc78f3c78f7bd55555555555555555f5fbb3c780f3c7bc1ef1e3cf3d5555555555555559e00f1ef07bdeaaaaaacf1eaaaaaaaaaaaaaaaaaaaad5f761e3de3cf78f3c7879e3def559ef7aaaaaaaaaaaaaaac5f7663c3c79e1e7bcf7aaaaecfdd8f3cf55555559bc781ef5599fbb378f0f3de7bcf01e78f7aaaaaaaaaaaaab93f763cf3d5555558f03cf7aaac7bd559bc79ef555bd555555555).1
private def s49 : State := .power 2676429 4912000 23 2 3
private def z49 : Certificate := (decode 4096 0x3c7bc79eaaaac7bde7bcf01e78f7aaaaaaaaad2fdd8f79ef1e78f0f3de7bcf001ef55b0feecf1ef7aaaaaaaaaaaaaaaaaab03f767bc7bc79ef07bc9fdd9e3c3cf3c079e3de0f7bd5555555557d7eecf1e03cf1ef07bd55555555559e00f1ef1eaaaacf1eaaaaaaaaaaaaaaaaaaaad5f7678f1e1e78f0f3de7bcf01e78f7aaaaaaaaaaaaad4fdd83c7879ef3de783d5555555555679eaaaaaac79e078f0f7aaaaadeab7aaaaaaaaaaaaac7bde7bcf00f1e07bc7aaaaaab5eff7678f783cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad63fdd80f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef5555555555555555555555555555555555555555555555555556e1feec3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781ef55555555555555555555555555555555555555555555555555555d07fbb3c78f783c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab55fdd9e3c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe5fdd80079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf79e3c0f1e3c7bc79ef0780f3de79eaaaaaaaaaaaaaaaaaaab078f1e3de0f7bd5679edeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad2fdd8faaab).1
private def s50 : State := .scan 50852151 98240000 71 3
private def z50 : Certificate := (decode 4096 0x3de7bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555623fbb0f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaadefdd9e3c3cf1ef3c079e3de0f7aaaaaaaaaaaacf1e03cf1ef1eaaaaaaaab3c0f55555555555556601e78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaaabdbf7678f0f3c7bcf01e78f78f5555555555678f01e78f7aaaaaaab3c0f55555555555558f079e3de0f78f1e78f1ef07bcf787aaaaaaaaaaaaaaaaaaaaaad6fdd9e1e7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaaad2fdd981ef3de780f3c7bc1ef7aaaaaaaaaaaaaacc79ef3c079e3de0f7aaaaaaaaaaaab31ef3c079e3de3d55555555559ef3c079e3de1eaaaaaaaaaab1e780f3c7bd555555566f3c079e3d555555600f7aaaacc0f55555555555558f3c0f3de7bcf01e78f783def555555555555555d9fbb303de7bcf01e78f7aaaaaaaaaab31e7bcf01e79eaaaaaaaacc7bcf01ef55555567bcf01e7aaaaaaac79e0f55559bcf03d555607aacdeaaaaaaaab3c079e3def559ef7aaaaab303def5599e6f55555555).1
private def s51 : State := .power 50852151 98240000 61 1 2
private def z51 : Certificate := (decode 4096 0x1e3cf79e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c7bd55555555555555555555555555555555555555576bfbb1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f555555555555555555555555555555555555ccfeecf1e1e781e78f783de3c79e3c7bc1ef3de3d555555555555555555555adfbb3c780f3c7bc1ef1e3cf1e3def55555555555555555567803c7bc1ef1e3d55555555678f7bd555555555555555555563cf3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabadfdd9bc3cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79ef55555555555555555555555555555555557abfbb3c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe5fdd8f78f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaea7f767807bc78f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaae87f766079e3de0f78f1e78f1ef07bcf781ef5555555555555555555555ddfbb301e78f783de3c79e3c7bc1ef3de3d555555555555555555555adfbb301e78f783de3c79e3c7bc1ef3def555555555555555555555cdfbb01e78f783de3c79e3c7bc1ef3def555555555555555555555637eec3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaadafdd9bcf01e78f783de3c79e3d555555555555555600f3c7bc1ef1e3cf3d555555555555559803c7bc1ef7aaaaaab3c7bc1ef3d55555560f783def5555563de0f7bd555558783deaaade0f7bd55561eac3d567aaaaaaaaaaaaaaaaaaaab).1
private def s52 : State := .power 50852151 98240000 59 1 2
private def z52 : Certificate := (decode 4096 0xf6f1e7bc78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1ef555555555555555555555555555555555577bfbb1e0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1ef555555555555555555555555555555555555555555e2feecf1e1e79e78f783de3c79e3c7bc1ef3de07bd555555555555555555555bdfbb3c0f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaaad6fdd9e00f1ef07bc78f3cf5555555555583de0f78f1e7bd5555555558783de3c7aaaaaab03de3c7aaaaaac0f6f55555555555555555555555bde0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555ae3feec79e3cf783c079ef3c078f07bcf1e1ef555555555555555555555555f07fbb379ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabadfdd8f7bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c3d55555555555555555555555555555555555555bcfeecf03c79e3c7bc1ef3de0781e7bcf1ef078f1ef5555555555555555555555555555e8feecc3c79e3de0f78f1e78f1ef07bcf781ef5555555555555555555556f7eecde3cf1ef07bc78f3c78f783de7bc0f55555555555555555555559dfbb3de03cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaaac6fdd803cf1ef07bc78f3c78f7bd55555555555555555980f3c7bc1ef1e3cf3d555555555560f783de3c7bd5555555598f79eaaaaaaaaaaaaaaaaaaaab).1
private def s53 : State := .power 50852151 98240000 47 1 2
private def z53 : Certificate := (decode 4096 0x1e79e3c3cf0780f3de780f1e0f79e3c3c78f3c7879e1ef5555555555555555555555555555555b87fbb3c78f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabddfdd9e00f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaee7f763c1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c3d55555555555555555555555555555555555733fbb078f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d55555555555555555555555555555555653fbb3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d555555555555555555555555555555555693fbb01e3cf1e3de0f79ef03c0f3de78f783c78f1ef1ef555555555555555555555555555555598feede079e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaac1e3c7bc1ef3de0781e7bcf1ef07bd55555555555555555555559e07bc1ef3de0781e7bcf1ef555555555555555558f03de7bc0f03cf7aaaaaaaaaaaac0f3de07bd555558f781ef555559e03deaaac3d55555555555555555555555555555555d1fbb1ef1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bc003cf78f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555f3bfeecf1e1e1e7bc1e03deaaaaaaaac43fdd9bcf1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadf7f767bcf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e3d55555555555555555555555555555555555555555555555fafeec03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaae57f76603c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c07bd555555555555555555555555555555555b4feec1e3de0f79ef03c0f3de78f783cf555555555555555555555793fbb31ef07bc78f3c78f783de7bc0f03cf79e3def55555555555555555555563cf1e3de0f79ef03c0f3de7bd5555555555555555560f1ef07bcf781eaaaaaaaaaab303de0f79ef03d55555555598f783de7bc7aaacf7bdbd555555555555555555555555555555591fbb).1
private def s54 : State := .scan 2186642493 4322560000 137 2
private def z54 : Certificate := (decode 4096 0xf1ef079eaaaaab4dfddbcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bd5555555555555555555555555555555555555555555555571bfbb1ef3c7bc1ef5555555fafeede7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadd7f7600781e7bcf1ef55555555564bfbb03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf17f76f07bcf781e079ef5555555555dcfeecf79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaee7f763de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab99fdd87bc1ef3de07bd555555557d3fbb303de0f79ef03deaaaaaaaaab1ef07bcf781e079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0f07bcf781eaaaaaaab303de7bc0f555555560f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaac0f3def556f3de0781e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaaaaaaab79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaacf781e079ef3c7bc1e3c7bd555555555555555580079ef3c7bc1e7aaaaaaaaaaac03de78f7bd5555678f1ef7aaab3cf5555555555555555555555555).1
private def s55 : State := .power 50852151 98240000 43 1 2
private def z55 : Certificate := (decode 4096 0xf0f3de7bcf003cf79e03c783de78f0f1e3cf1e1e79eaaaaaaaaaaaaaaaaaaaaaaaaada3fdd9e3de0f783c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe5fdd8781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7bd5555555555555555555555555555555555555555a2feecf1e3de0f1ef03c0f3de78f783c78f1ef1e7bc1e0f5555555555555555555555555556780f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaac003cf79e3de0f1e3c7bc79ef55555555555555555581e78f1ef079eaaaaaacf1e07bd556f5555555555555555555555555555555555555599fbb3c3cf7bcf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c783d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555563dfeecf79e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab22ff767807b78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef555555555555555555555555555555555555555555555555555555555681feec79eb3dfdd8f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1ef55555555555555555555555555555555555555555555555555555aefeec7d555555555555a9fbb).1
private def s56 : State := .scan 50852151 98240000 41 3
private def z56 : Certificate := (decode 4096 0x1ef79ef3c079e0f1e78f0f3cf55555555639feec7878f1e78f0f3cf555555555555c67fbb01e7bcf01e3c1ef3c7878f1e78f3d5555555555555555555557d1feede1e7bc1e03cf79e03c783de78f0f1e3cf1ef5555555555555555555555555555721feec79e0f783c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabadfdd8f1ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c787bd555555555555555555555555555555555557ebfbb03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd5555555555555555555555555555555555562bfbb1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf97f76780f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79ef55555555555555555555555555555555555555580079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c3d555555555555555555555555555555555807bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaacf1e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaacf0f078f1e3de3cf783c07bd5555555555555555581e3c78f78f3de0f01ef5555555555555555583c0f1ef1e7bc7aaaaaaaac0f78f3de3d5555558f783deacf555555555555555555555555555555555555555555555c5fbb39fc3f8f3cf78f3c783de78f0f1e3cf1e1e787bd55555555555555555555e27fbb3c7879e1e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e0f555555555555555555555555555555555793fbb3c78f3c78f783de7bc0f03cf79e3de0f1e3c7bc7bd555555555555555555555555555555663fbb3c01e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaaacf1ef07bc0f3cf55560f3d56f5555555555555555555555555fbeeccbf3f1e7d5555555).1
private def s57 : State := .scan 1576416681 3143680000 677 2
private def z57 : Certificate := (decode 4096 0xf0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaace9ff763c01e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f0787bd555555555555555555555555555555555555555555555555555555555555560f007878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e7878f55555555555555555555555555555555555555555555555555555583c078f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3d555555555555555555555555555555555555555555555556079e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079ef55555555555555555555555555555555555555555556780f3c3cf01e0f03de0f79ef0780f3de780f3de7801e7bd555555555555555555555555555555555555555583c3cf01e0f03de0f79ef0780f3de780f3de7801ef5555555555555555555555555555555555555581e780f0781ef07bcf783c079ef3c079ef3c00f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f01e0f03de0f79ef0780f3de780f3de780f5555555555555555555555555555555559e001e07bc1ef3de0f01e7bcf01e7bcf3d555555555555555555555555560f03c0f79ef0780f3de780f3deaaaaaaaaaaaaaaaaab03cf783c079ef3c079ef55555555555555563de0f01e7bcf01e7bd555555555555556781e03cf79e03deaaaaaaaaaaaac1e00f7ab1edef5555555555555555555555555555555555555555555555).1
private def s58 : State := .scan 1576416681 3143680000 599 2
private def z58 : Certificate := (decode 4096 0x1ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad25ff760f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1ef555555555555555555555555555555555555555555555612ffbb1e0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01ef55555555555555555555555555555555555555555555556c2ffbb00f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc17fddbc03cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac79ff7607878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab4e7fdd9e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0e7fdd9e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad59ff761e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c7bd555555555555555555555555555555555555555555555555555555555b33feec7878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1ef5555555555555555555555555555555555555555555555555555555555d33feec00f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade9ff767d5555555555555555555).1
private def s59 : State := .scan 966190869 1871472000 43 3
private def z59 : Certificate := (decode 4096 0x1e780f3c7bc1ef0f1e78f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab9cff7607bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd5555555555555555555555555555555555555aa7fbb3c78f783c3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bd55555555555555555555555555555555555555555555555555601feecf1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf77f7603c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bd555555555555555555555555555555555555555555555555579bfbb03cf1e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e3c78f78f3de0f01e7bcf01e3c1ef3c7878f55555555555555555555555555555555583c78f1ef07bc1e03cf79e03d55555555555559e0780f3de780f55555555555583c079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab6bf761e7bcf7aaab73f7663c3cf78f3deaaaac0fdd9bc79ef79e07879e1e78f03de00f1e0f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaab66ff763cf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1ef55555555555555555555555555555555555555555555555555555555555555671feecf1e1e7bcf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae27f7679e3c79e3c7bc1ef3de0781e7bcf1ef078f1ef55555555555555555555555555556a3fbb3c079e3de0f781e79eaaac1e7aadeaaaaaaaaaaaaaaaaaaaaaaaaab1e3c79eaab378f3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c07bd555555555555555555555555555555555594feecf1e1e7bc079e3de0f78f1e78f1ef07bcf7aaaaaaaaaaaaaaaaaaaaac6fdd9e3c079e3de0f78f1e79eaaaaaaaaaaaaaaacf01e78f55555555555555558f3c7879e3de780f3c7bc1ef1e3cf3d5555555555555555678f01e78f783de3c7aaaaaaaaaaaaab3c3d55555555559e3c3cf1e3c3d556f55bd555555555555555).1
private def s60 : State := .power 2676429 4912000 19 1 3
private def z60 : Certificate := (decode 4096 0x7bc79ef3deaaaadbddbc79ef780f3c7bc1ef5555555557d7eecf1e7bcf79e03cf1ef1eaaaaaaaaaaaabb3f763c3cf78f3c7879ef3cfe4feecf00f07bc78f55555590feecf1ef07bdeaaaaaaaaaaaaaaaaaaaaac0fdd8f3de3cf1e1e79fc9fdd9e3c79ef555663fbb3c01e3de0f7bd55555583de0f7bd555558783deaaac0f7aaac0f6f5555555555555555555557efbb1e7879e3c3cf01e78f783de3c7aaaaaaaaaaab9bf7678f01e78f783def555555555559e00f1ef07bd5555560f78f55561edef5555555555555555583c7879e3de780f3c7bc1ef7aaaaaaaaaaaab3c780f3c7bc1ef555555555567803c7bd5560f7aac7aaaaaaaaaaaaaab3c7879e3c787aaadeab3d5555555555555555556deede3cfbf555b7bb7bcf79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781e0f3c7bc1ef555555565effbb000f1e03cf1e3c3c781e78f7aaaaaaaaaaaaaaaaaaab6b7fdd81e1e78f1e03cf1e3c3c781e78f7aaaaaaaaaaaaaaaaaaaaaaaaecdff760f0f3c00f3c3c1e1e78f1e03cf1e3c3c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1d7fdd8f00f3de7801e78783c3cf1e3c079e3c7878f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafd5ff763c1e3c3f5555555555555555555555555555555555555555555555555555555555555557a9feec79f555d7bb).1
private def s61 : State := .scan 773487981 1419856000 29 4
private def z61 : Certificate := (decode 4096 0x1e1ef64fbb3de7aaaab79e3de3cf1e3cf1e3de0f79ef03c0f3de7bd5555555555555555555663fbb03de0f78f1e78f1ef07bcf781e079ef555555555555555555555555c0feecf1e1e78f79e03cf1ef07bc78f5555555555555559e3c079e3de0f7aaaaaaaaaab3c03dbd55555555555555555558beec7bde78f1e780f3c7bc1ef1e3cf1e3def555555555555555557d7eec79ef078f0f3de7bcf07aaaaaaaaaaacf1e1e7aaaaaaaaaaaaaaaf1f767bcf1e3cf3c7879ef3de783d55555555556c7eec79e1e78f0f7aaaaaab07bd5bd5555555559e3c7aaaaaaab03deacf5563cf79e3de0f3d5555569bfbb3c79e3c7bc1ef3de0781e7bcf1ef07bd55555555555555555555555b8feec78f3cf79ef3c079e3de0f7bd55555555555555b9fbb78f3de0f1e1e7bd5555567aaaaaaaaaaab3de7bde7bcf01e78f783de3c79ef55555555555555555c5fbb1e3def1e78f0f3de7bd555555555a1fbb78f3c3deab1ef555555555678f1ef1e7bdeaaaaaab1ef5555558f3cde7bcf78f3c787bd5555555607eec7878f3deaaac3deab7aaaaacf1e7aab7aaacf79ef56f5555).1
private def s62 : State := .scan 773487981 1419856000 19 4
private def z62 : Certificate := (decode 4096 0x7bc79ef3c7bd555556deedef1e7bcf0f3de7bcf01e78f783de3c79e3d555555555555555555555a9fbb3c79e3c3cf79ef3c03dee67f7678f783de079e7aaab079eab7aaaaaaaaaaaaaaaaaaaaaab23f763c3c79ef0f781eaaae17f7678f0f3c79e3de0f78f1e78f1ef7aaaaaaaaaaaaaabbbf76780f3c7bc1ef1e3cf1e3def5555555555555555737eecf0078f783de3c79ef5555555555678f787aaaaaaaaaaaaaaaaaaaaaac3cf787bc1ef3de07aaaaaaaac67f7678f0f3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaab9bf7678f01e78f783de3c79e7aaaaaaaaaaaaaaab3c01e3de0f78f1eaaaaaaaab07bc1ef7aaaaab0f07bd55581ef555bd555555555555555555563cf00f3c7bc1ef1e3cf1e3de0f7bd555555555555555555edfbb3c7879e3de780f3c7bc7aaaaaaaaaab3c780f3c7bd55555559e07aaaaaaaaaaaaac1e3c3cf1ef3c07bd5555559e3c1eaaadeaaaaaaab3c7aaaaaaaaaaaaaaaebdd9e3de3cf79ef55555563de7879ef3de780f3c7bc1ef0f63cf1eaaaaaaaaaaaaaaaaaaaaad4fdd8f78f3de3cf1e1e78f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaab11fdd9e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaab41fdd9e00f1ef07bc78f3c78f783de7bd55555555555555555678f783c3c79ef5555607bd563deaaaaaaaaaaaaaaaaaaaaaaaaabb7dd9ef3c7bc79e1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaabd1fdd878f783de3c79e3c7bc1ef3de07bd5555555555555555555580feecf1e1e78f79e03cf1ef07bdeaaaaaaaaaaaacf1e03cf1ef07bd55555555559e01edeaaaaaaaaaaaaaaaaaaac5f7678f1e1e7879e3c3cf79ef3c3d5555555555560f1e1e7bcf7aaaaaaab3d555558f3c1edeab7aaaaaaaaaaaaac7d55).1
private def s63 : State := .scan 67299687 128832000 47 3
private def z63 : Certificate := (decode 4096 0x78f1e0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03d5555555555555555555555555555555555556b3fbb78f3de0f78f1e78f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaaaaaaaaaab41fdd9ef01e78f783de3c79e3c7bc1ef3deaaaaaaaaaaaaaaaaaaaab1bf763de7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaaad2fdd9e3c3c79ef3c07bd5555556f3c787aaacf555555555555555563c79ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf3d555555555555555555555555555555555557d3fbb378f79e3de0f78f1e78f1ef07bcf781e7aaaaaaaaaaaaaaaaaaaaaadefdd9e079e3de0f78f1e78f1ef07bcf7bd55555555555555555555737eecdef3c079e3de0f78f1e78f1ef3d555555555555555555757eec79ef3de780f3c7bc1ef1e3cf5555555555555555585fbb0f3de7bcf01e78f783def555555555555556e7eecc079ef3de780f3c7bd5555555555559878f3de783d555559bcf79eb7aaaaaaaaaaaaaaaac7878f3d556f1e3c3cf79ef3c079e7aaaaaaaaaaaab93f767bcf3c7879ef3de787aaaaaaaaaaae8fdd8f3c7879ef3deaaaaaaacf555555bc7bc7879ef3de780f3d55555555555627eecf79e3c3cf79ef3c1eaaaaaaaaaab63f766f1e78f0f3de7bcf55555555558f3c7879ef3def5555555583c3cf7aaaaacc7aaaaaaab78f3de3cf1e1e7bd555555566f1e78f0f7aaaaaab1e78f0f3d55555563cf3d567bd55559ef1e7bd5561edeaacc1edeab1e7acf7aaac7955555555).1
private def s64 : State := .scan 1565109 2928000 43 4
private def z64 : Certificate := (decode 4096 0x3c7bc79ef1eaaaaaaab1e1e1ecf3cf7ab63f761edeaaaaade0f0f7aac3dbd5559e0f6f55bd555555560f1ef1e7bc7aaaaaaaacc7878f3cf67aaaab378f3de3cf1e1e7bd55555558f3deadeaaacf78f7b7aadeaaaaaaab3eb3c78787c8fdd9ef7aaaade3de3cf1e1e7bcf7bd555555555e1fbb3de3cf1e1e7bd55555558f3deadeaaaaade3cf78f7aac7bdbd5559ef3d6f55555558f1ef1ef1e78f0f3de7bdeaaaaaaaaaf0fdd9ef1e78f0f7aaaaaab07bd5bd555559bc79ef1e7bd5559bc79eaac7bdbd55581ef559eacde7adeaaaaaab1e3de7ab78f55bd5555).1
private def s65 : State := .scan 2630948229 5044944000 43 3
private def z65 : Certificate := (decode 4096 0x7bc79ef1e79eaaaaaaab57ddbc7bc79e3c3cf79e07879ef555555555555555f57fbb78f78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7bd55555555555555555555555555555555555555555555555555e6feecf7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab99fdd8f1e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaf47f7678f0f1e780f3c7bc1ef1e3cf3d555555555555555d5fbb79e3c079e3de0f78f1e7bd55555555555555600f3c7bc1ef1e3d555555555555803c7bc7aaaab07bd563d5555555555555555555572fbb078f78f3de3cf5555555558f1ef1e79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555557e3fbb3de7bc1ef1e3cf1e3de0f79ef03c0f3de7bd555555555555555555555555683fbb1e0f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaaad6fdd9e3c3cf79e3c079e7aaaaaab3c1eaaaaaaaaaaaaaaaaaab1e1e3cf78f7aaaaab78f3cf79ef3c079e3de0f7bd55555555555555b9fbb3de7879ef3de780f3c7bd5555555555556a7eec79e3c3cf79ef3c1eaaaaaaaaaab3cf5555555bc79e6f1e78f0f3de7bdeaaaaaaaaac79e3c3cf7aaaaaacf55559e6f1e7bd5bd56f55555555).1
private def s66 : State := .scan 57909033 111264000 47 3
private def z66 : Certificate := (decode 4096 0xf78f78f1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacb7f7678781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d5555555555555555555555555555555555555555574bfbb378f3c79e3c7bc1ef3de0781e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab31fdd83de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaaaf87f7660f1ef07bc78f3c78f783de7bc0f03d55555555555555555555555fdfbb30f0f01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaab6bf766f3de780f3c7bc1ef1e3cf3d5555555555555559e03cf1ef0f5555583de3d5559bd555555555555555555572fbb1e3de3c79e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaab3bf767bc7bcf79ef3c079e3de0f7bd55555555555557e7eecf1e1e3cf79e1eaaaab79e7b7aaaaaaaaaaaaade3c1e78f783de3c79e3c7bc1ef3de1eaaaaaaaaaaaaaaaaaaaaab5bf7679e03cf1ef07bc78f3c78f7bd555555555555555556d7eecde3c79ef3de780f3c7bc1ef3d555555555555555d9fbb1e1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f76603cf79ef3c079e7aaaaaaaaaaab30f1e7bcf0f555559bcf7bdbd5555555555556f1e7879ef3de780f3c7bc1ef55555555555555599fbb379e1e7bcf79e03cf1ef5555555555555a9fbb31e78f0f3de7bcf03d5555555555583c3cf79ef3c3d555555555980f3de7bd55556607bd599ef5555555559ef078f0f3de7bcf0f5555555555679eaaab303c7879ef3def55555555bd5663c1e1ef555598f5567bd555555555).1
private def s67 : State := .scan 2490088419 4895616000 73 2
private def z67 : Certificate := (decode 4096 0xf0f3de780f1e0f79e3c3c78f3c7bd5555555555555555555555d47fbb31e79ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3cf5555555555555555555555555555555555555555555555dafeec03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd55555555555555555555555555555555555555e2feecc3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c07bd555555555555555555555555555555555753fbb307bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555c8feecc783de3c79e3c7bc1ef3de0781e7bcf1ef0f555555555555555555555555555643fbb7bc1ef1e3cf1e3de0f79ef03c0f3de78f7bd55555555555555555555555555e0feecf783de3c79e3c7bc1ef3de0781e7bcf1ef55555555555555555555555555e0feeccf79e78f783de3c79e3c7bc1ef3de079eaaaaaaaaaaaaaaaaaaaaaaeefdd9e1e78f783de3c79e3c7bc1ef3de07bd55555555555555555555557b7eec01e3de0f78f1e78f1ef7aaaaaaaaaaaaaacf1ef07bc78f3c7aaaaaaaaaaab07bc1ef1e3cf3d55555555563de0f78f1e78f555555555563de0f78f1e79eaaaaaaaade0f78f1ef5555bcf58f555555555555555555555).1
private def s68 : State := .scan 57909033 111264000 41 3
private def z68 : Certificate := (decode 4096 0xf3cf78f3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaadd3fdd9e3c3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c3d5555555555555555555555555555555555558cfeede7879e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555555b8feec78f1e78f1ef07bcf781e079ef3c7bc1e3c7bd5555555555555555555555555555a8feec00f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555703fbb07bc1ef1e3cf1e3de0f79ef03c0f555555555555555555555558783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaab781e3c79e3c7bc1ef3deaaaaaaaaaaaac3c79e3c7bc1ef7aaaaaaaaaaac0f3c78f7bd5555558f3c7aaaaaaaaaaaaaaaaaaaaaaaaaaafdf766f78f3de3cf1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1ef55555555555555555555555555555555555555555555555555557bbfbb3c7879ef3c7bc1ef1e3cf1e3de0f79ef03c0f3de7bd555555555555555555555555683fbb3c01e3de0f78f1e78f1ef07bcf7aaaaaaaaaaaaaaaaaacf1ef07878f3deaaaac0f7aadeaaaaaaaaaaaaaaaaaaaaaaaaedf76f78f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3def5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557d5feecf0f79e3c3c78f3c79eaaaaaaaaaaaab94ff7667eaaacdf767d5).1
private def s69 : State := .scan 48518379 93696000 71 3
private def z69 : Certificate := (decode 4096 0xf7bc1ef1e3cf1e3de0f79ef03c0f3de78f7bd5555555555555555555555555643fbb01e78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaaabdbf7678f0f1e7bcf01e78f783deaaaaaaaaaaaade78f01e78f7aaaaaaab0079e7aaaaab03d55555555555559bc00f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaab1bf7678f0f3de78f01e79eaaaaaacf55555555558f780f3c7bc1ef1e3cf1e3de0f79eaaaaaaaaaaaaaaaaaaaabebf763de780f3c7bc1ef1e3cf3d555555555555555657eecc1ef3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaaac2fdd981ef3de780f3c7bc1ef5555555555555663cf79e03cf1ef5555555556f3de780f3c7bdeaaaaaaaaab1ef3c079e3deaaaaaaaab33de780f3d555559e07aaadeaaaaaaaaaac78f3de7bcf01e78f783de3c7aaaaaaaaaaaaaaaabf3f76603cf79ef3c079e3de3d55555555555556607bcf79e03cf3d55555555598f3de780f7aaaaaaade7bcf03d5555563de783d5555667bcf07aaab3deaaaaaaaab07878f3de787aaaaade79edeaaaaaab301e3cf7bd55bdeaaab303d66f5555555).1
private def s70 : State := .power 48518379 93696000 59 1 2
private def z70 : Certificate := (decode 4096 0x3dbc781e3c1ef3c7878f1e78f0f3c3deaaaaaaaaaaaaaaaaaaaaaafe3fdd9ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab4dfdd8f1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaace7f7678f0f0f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaabbbf76f3cf01e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaaaaabebf7600f3c7bc1ef1e3cf1e3def55555555555555555600f1ef07bc78f3deaaaaaaaaaac1ef07bc78f555555558783def5555bc3d5555555555555555555556f1ef01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1ef5555555555555555555555555555555555555555555555555555555555555555c47fbb3c78f1e3de3cf783c079ef3c078f07bcf1e1e3d5555555555555555555555555555555aefeecde1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd5fdd8f3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafa7f761e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f5555555555555555555555555555555c4feecc0f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaabe1fdd98781e78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaaabdbf766f3de780f3c7bc1ef1e3cf1e3de7aaaaaaaaaaaaaaaaaaacf01e78f783de3c7bd55555555583de0f7bd5555598f79eaaaaaaaaaaaaaaaaaaaab).1
private def s71 : State := .power 48518379 93696000 47 1 2
private def z71 : Certificate := (decode 4096 0x3c79e3c3c78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad83fddbcf3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac37f7601e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae57f7600f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe9fdd83c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf27f760f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafc7f76f03c78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555878f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555556079e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaaab078f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaaab3c0f783de7bc0f03d5555555555558f781e7bc0f555558f78f5559e7b7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab23f76f1e1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc67fdd9e3c3c3c78f1ef1e7bc1e03cf79ef555555555555555557bbfbb379ef1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f555555555555555555555555555555555555555556cbfbb3c07bcf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab09fdd83cf1e3de0f79ef03c0f3de78f783cf555555555555555555555555b8feecc7bc1ef1e3cf1e3de0f79ef03c0f3de78f7aaaaaaaaaaaaaaaaaaaaaab1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaab1e78f1ef07bcf781e07aaaaaaaaaaaaaaac1e3de0f79ef03deaaaaaaaaaaacc0f783de7bc0f555555555663de0f7bdbd555555555555555555555555555555e1fbb).1
private def s72 : State := .scan 2086290297 4122624000 127 2
private def z72 : Certificate := (decode 4096 0xf1e3c7bc7bd5555555563bfbb7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadb7f763cf1ef078f1ef555555555c6feecf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e3d55555555555555555555555555555555555555555555555fafeec7bc0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac57f76f078f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c7bd5555555555555555555555555555555555555673fbb787bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf67f760f783de7bc0f03cf79ef555555555555557d3fbb3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafa7f763c78f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d555555555555555555555555555555555e4feec1e3de0f79ef03c0f55555555555555981ef07bcf781ef55555555558f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaac781ef3de07aaaaaaab307bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaade7bc0f03cf79e3de0f3d5555555555555558f66f03c0f3de78f783deaaaaaaaaaaaaac003cf79e3deaaaaaaac0f1edef55555555555555555555555555).1
private def s73 : State := .power 48518379 93696000 43 1 2
private def z73 : Certificate := (decode 4096 0xfa9fbb3c3cf79e7bc1ef7aaaac2bfdd9e0079ef0780f3de780f1e0f79e3c3c78f3c7879e1ef55555555555555555555555555555555557c1feecf1ef0781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f55555555555555555555555555555555555555555564bfbb07bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79ef555555555555555555555555555555555555555582feec07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf67f7678f1ef078f781e079ef3c7bc1e3c78f78f3def555555555555555555555559e03c0f3de78f783c78f7aaaaaaaaaaaaaaaab000f3de78f783cf5555555555581e78f1ef0f555559e3def555555555555555555555555555555555555555a9fbb78f0f3de7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c07bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555e37fbb79ef1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad53fdd9e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1ef5555555555555555555555555555555555555555555555555555555555555555555555cc7fbb01f5555555555589fbb).1
private def s74 : State := .scan 48518379 93696000 41 3
private def z74 : Certificate := (decode 4096 0x7bcf79ef3c01e1e0f7aaaaab62ff760f1e3cf1e1e7878f5555555555555967fbb01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaab84ff76f00f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf83fdd8f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab20ff761e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf7f763cf03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab35fdd8f780f781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab05fdd8f781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf01e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab000f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaab03c79e3de0f1e3c7bc79ef0783d55555555555555555563c7bc1e3c78f78f3de3d55555555555555678783c78f1ef1e7bc7aaaaaaaaaaaab03c78f1ef1e7bdeaaaaaaaaaab0781e3de3deaaaaac3d9eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafcfdd98febf1e1fbc79ef1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab49fdd9bde3cf1e3de0f79ef03c0f3de78f783c78f1ef1ef555555555555555555555555555555763fbb78f1e78f1ef07bcf781e079ef3c7bc1e3c7bd5555555555555555555555555555a8feec7bc7bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaaac07f760f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaaacefdd98780f3c7bc1ef1e3cf1e3def555555555555555557d7eecc1ef3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaae2fdd98f3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaab79ef3c079e3de0f78f1ef55555555555555558f79e03cf1ef07bdeaaaaaaaaaaaaccf79e03cf1ef07bdeaaaaaaaaaab3c079e3def5555555807b3d6f55555555555555567d5555555).1
private def s75 : State := .scan 1795180023 3560448000 199 2
private def z75 : Certificate := (decode 4096 0xf079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c7bd555555555555555555555555555555555555555555555555555555555555555555947fbb03cf3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f3d55555555555555555555555555555555555555555555555555555555555887fbb03c1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf3d555555555555555555555555555555555555555555555555555555defeec78f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf77f7678783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f5555555555555555555555555555555555555555555555555581e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0781e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3cf5555555555555555555555555555555555563c3cf783c079ef3c078f07bcf1e1e3c79e3cf55555555555555555555555555555560f783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaac783c079ef3c078f07bcf1e1e3c7bd55555555555555555555555560780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79ef5555555555600f1e0f7bd55555555801ef55bd555555555555555555555555555555555).1
private def s76 : State := .scan 1795180023 3560448000 149 2
private def z76 : Certificate := (decode 4096 0x1e7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab947fddbcf78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab587fdd8f3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555f77fbb1e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbaff7678f1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabfcff763de0f01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab78ff76f79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf5555555555555555555555555555555555555555555555555555555555555555555557b1feecf7d555555555555).1
private def s77 : State := .scan 1504069749 2907504000 43 3
private def z77 : Certificate := (decode 4096 0x1e1e7bcf79e01e780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1ef5555555555555555555555555555555555557b1feecf1ef078f79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e3d55555555555555555555555555555555555555555555555fafeec01e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3cf555555555555555555555555555555555555555555555cafeec03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac97f7678f1ef078f781e079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaaab3c0781e7bcf1ef078f1e3de3cf78f55555555555555555555556001e7bcf1ef078f1e3de3cf7bd55555555555555555581e78f1ef078f1ef5555555559e3c0f3d555bd5555555555555555555555555555555555555667eec3debe3f7663c3c79ef1eaaaab378f3def783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab19fdd8f78f1e78f1ef07bcf781e079ef3c7bc1e3c7bd5555555555555555555555555555a8feecf1e1e7bcf1e03cf1ef07bc78f3deaaaaaaaaaaaaaab3c01e3de3d5555bd5555555555555558f7acde3cf1ef07bc78f3c78f783de7bc0f03d55555555555555555555555fdfbb3c7879ef3c780f3c7bc7aaaaaaaaacf03d55555555555563cf1e1e7bcf1e03deaaaab3d55555555bd555555555).1
private def s78 : State := .scan 1565109 2928000 31 4
private def z78 : Certificate := (decode 4096 0xf1ef783de3c79e3c7bc1ef3de01e3c3cf3d55555779feec0f3c3c1ef3c7878f1e78f3d55555555555555749feecf1e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaad63fdd83c78f1e1e7bc1e03cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaaaaaaab07bc1e03cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaaaaaacf03c079ef3c078f07bcf1ef555555555555555555560f01e78f01e3c1ef7aaaaaaaaab3c3d5555555555555555555555555555555555555555555555783fbb3cd7f5558f0f3c3de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf13ff763c783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab137fddbc27f5555555edfbb0feaac79e78f3de3cf3d555555dbeec1ef1e7bc79e3c3cf7bd555555555555abeec7878f3de1ef3deab8bf7679eaaaaaab783de1e3c3deaaab13f7679eaaaab3de0f5bd555555555566bf59e7ecdf555).1
private def s79 : State := .scan 45388161 87840000 67 3
private def z79 : Certificate := (decode 4096 0x79ef1e3de3cf783c079ef3c078f07bcf1e1ef5555555555555555555555555555fefeecde7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafd7f763c1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad67f760f1ef07bcf781e079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc9fdd987bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555c8feecc3c1e78f783de3c79e3c7bc1ef3de07bd55555555555555555555559dfbb379ef780f3c7bc1ef1e3cf1e3de7aaaaaaaaaaaaaaaaaafafdd9e03cf1ef07bc78f3d55555555560f783de3c7aaaaaaaacc7bcf55555555555555555559ef7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79ef55555555555555555555555555555555555555570bfbb1ef3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac27f7678f0f3de78f01e78f783de3c79e7aaaaaaaaaaaaaaab3c01e3de0f7aaaaaacf1eaaaaaaaaaaaaaaaacde3def1e3cf1e3de0f79ef03c0f3de78f783cf55555555555555555555555555723fbb01ef1e3cf1e3de0f79ef03c0f3de78f787aaaaaaaaaaaaaaaaaaaaaaaaaaae87f7660f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaabbbf7661e3de780f3c7bc1ef1e3cf3d555555555555555657eecde7bcf01e78f783de3c79eaaaaaaaaaaaaaacf01e78f7bd55583deab37aaaaaaaaaaaaaaac783cf1ef07bc78f3c78f783de7bc0f55555555555555555555559dfbb30780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb30f1e7bcf01e78f783de3c7aaaaaaaaaaaaaaab379ef3c079e3de1eaaaaaaaaacf01e7adeaaaaaaaaaaaac1e1e7bcf1e03cf1ef55555556781eaaaaaaaaaacc079ef3c780f7aaaaacf5555559878f3cf6f5566f555555555).1
private def s80 : State := .scan 1951690923 3864960000 109 2
private def z80 : Certificate := (decode 4096 0x3cf78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1ef555555555555555555555555555555555555555555555555555555555555555555555555555555557127feecf01e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf3bfdd9e3de0f79e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3def5555555555555555555555555555555555555555555555555555555555555555555f47fbb1ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc3fdd8f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc0ff7678f1ef07bc0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1ef5555555555555555555555555555555555555555555572bfbb3de1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f555555555555555555555555555555555555555555d2feec0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79ef55555555555555555555555555555555555581e78f1ef078f1e3de3cf783c079ef3c3d55555555555555555555555678f03c78f1ef1e7bc1e03cf79ef555555555555555555560f1e3c7879ef7aaab07bdeab3def55555555555555555555555555555555555555555555).1
private def s81 : State := .scan 45388161 87840000 41 3
private def z81 : Certificate := (decode 4096 0xf1e78f783de3c79e3c7bc1e3c783de78f0f1eaaaaaaaaaabc4ff7679e780f1e0f79e3c3deaaaaaaaaaaaaabd8ff7600f01e7bcf01e3c1ef3c7bd555555555555555557e1feec0f3c78f78f3de0f01e7bcf01e3c1ef7aaaaaaaaaaaaaaaaaaaaaab80ff7678f0f1e3c7bc79ef0780f3de780f1e1eaaaaaaaaaaaaaaaaaaaaaaaad77f760f1e3c7879ef0780f3de780f55555555555555583de0f01e7bcf0f5555555555559e0780f3de787aaaaaaaaaab0780f3d5555555555555555555555555555555555555555555555677eecdef79e7eab8bf767bc3cf79ef3c03c1e03cf79e03c783de78f0f1e3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaab30ff7678f783c781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1ef5555555555555555555555555555555555555555f2feec3c0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad17f761ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f0f555555555555555555555555555555555555556f3fbb3c78f783c7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaacf01e079ef3c7bc1e3c78f78f3deaaaaaaaaaaaaaaaaaaaab000f3de78f783c78f7aaaaaaaaaaaaab03cf1e3de0f7aaaaaacf1e7b7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd3f7663c78f3de3def3c078f07bcf1e1e3c79e3cf555555555555555555556b1feecf1e1e7bcf3c78f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaad47f767803c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaacf1ef07878f3c78f7bd55555556079e7aaab079eab7aaaaaaaaaaaaaaaaaaaaaaaaab77dd9bc7d555555).1
private def s82 : State := .scan 1679361957 3337920000 277 2
private def z82 : Certificate := (decode 4096 0xf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadf3fdd9e78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f0787bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555ce7fbb0780f3cf1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03d55555555555555555555555555555555555555555555555555555555555555555555555555649feecf003c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac783de78f01e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef03d555555555555555555555555555555555555555583c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c783d5555555555555555555555555555555555678f03c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaab3c01ef07bc79e3c3cf79e07879ef55555555555555555555583c0f78f3c7879ef3c0f7aaaaaaaaaaaaaaac1ef078f0f3de787aaaaaaaaacf1e07bd5bd555555555555555555555555555555555555555555555).1
private def s83 : State := .scan 1679361957 3337920000 199 2
private def z83 : Certificate := (decode 4096 0x78780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f0078f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555fcbfeec0f79e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555f93feec0f3c78f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc1ff7678f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac3bfdd83c78f1e3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555645feec7d5555555555555555555).1
private def s84 : State := .scan 35997507 70272000 89 3
private def z84 : Certificate := (decode 4096 0x79ef3c3de3cf7bd5555781feecf00f781e079ef3c7bc1e7aaaaaaaaaaaaaab85fdd9e3de0f0f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaab71fdd81e78f1ef07bcf781e079ef3c7bc3d555555555555555555555560f1e3de0f79ef03c0f3de78f7bd5555555555555555555678f1ef078f781e07aaaaaaab3c07bd55581ef55555555555555555555555555555559878f3c7bc0f03cf79e3de0f3d5555555555555560bfbb3c01e3cf1e3de0f79ef03c0f3de78f7bd555555555555555555555663fbb3c7bc1e1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaac0f3c78f783de7bc0f7aaaaaaaaaaaaaac1e3c7bc1ef3de07aaaaaaaaaaaacf1e3de7aaaaaaaaaaaaaaaaaaaaacde7bcf01ef07bc78f3c78f783de7bc0f03cf79e3def5555555555555555555555555590feec3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaab41fdd98f783de3c79e3c7bc1ef3de3d55555555555558f1e78f1ef07bcf7aaaaaaaaaab1e78f1ef7aaaaac3d663d5555555555555556780f07bc1ef1e3cf1e3de0f79ef5555555555555555598f783de3c79e7aaaaac78f3deaab1ef67aaaaaaaaaac1ef07878f3deaaaac0f7aadeaaaaaab31ef07bd555555555555555).1
private def s85 : State := .scan 35997507 70272000 79 3
private def z85 : Certificate := (decode 4096 0xf3c3cf79ef3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad8bfdd9e03de3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd555555555555555555555555555555555555555555555555555555555a07fbb3c7bc1ef781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7bd5555555555555555555555555555555555555555a2feec78f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae67f761ef07bcf7bd555557d3fbb303de0f7bd5555598f783de7bc0f03cf79e3de0f1e3c7bc7bd5555555555555555555559e03c0f3de78f783c78f7aaaaaaaaaaaaaaaab000f3de78f783cf5555555555581e7bcf3d5555555555555555555555555555555555555a9fbb07879ef3de7801ef078f1e3de3cf7bd55555555555596feecf1ef0781ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaab59fdd81ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaada7f761e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaab49fdd9e3c7bc1e3de0781e7bcf1ef7aaaaaaaaaaaab3c0781e7bcf1ef55555555556001e7bcf7aaaaaadeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc7d55).1
private def s86 : State := .scan 35997507 70272000 71 3
private def z86 : Certificate := (decode 4096 0xf7bcf79e03cf1ef079ec3c79ef1eaaaad83fdd83c78f78f3def55555556fbfbb3c78f783c1e079ef3c7bc1e3c7bd5555555555555574bfbb3c0781e7bcf1ef078f1ef55555555555555556001e7bcf1ef079eaaaaaaaaaab03cf79e3c0f7aaadeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae2fdd9bcf3de7bde78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557e4ffbb3c07878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf3d5555555555555555555555555555555555555555555555555555555555555555555555555555555799feecf1ef07bcf1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bd55555555555555555555555555555555555555555555555555555eefeec78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7bd555555555555555555555555555555555555555555555555565bfbb1ef3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e787bd55555555555555555555555555555555555555555555556ebfbb3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f55555555555555555555555555555555556780f03cf79e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab000f3de78f783c78f1ef1e7bc1e0f5555555555555555555555581e7bcf1e078f1e3de3deaaaaaaaaac1e3d5555555555555555555555555555555555555555b9fbb1f55).1
private def s87 : State := .scan 2411832969 4778496000 127 2
private def z87 : Certificate := (decode 4096 0x3cf79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556f8ffbb3c7bc1ef3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8cff763c78f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad13fdd8f3cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe8ff7678f1ef07bcf783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7bd5555555555555555555555555555555555555555555555555d6feecf3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac37f76003cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad57f76079ef3c781e3c78f78f3de0f01e7bcf01e3c3d555555555555555555555555560f1e3c7879ef0780f3de7bd5555555555560f783c07bd55555556781e0f55555bd555555555555555555555555555555555555555).1
private def s88 : State := .scan 29737071 58560000 191 3
private def z88 : Certificate := (decode 4096 0x3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab85fdd9e03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783def5555555555555555555555555555555555555580079ef3c7bc1e3c78f78f3de0f01e7bcf0f55555555555555555555555555556079e3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaab3c781e3c78f78f3de3d5555555555560f1e3cf55555555555555555558f01e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c3d55555555555555555555555555555555555580079ef3c7bc1e3c78f78f3de0f01e7bcf0f55555555555555555555555555556079e3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaab3c3c1e3c78f78f3de3d55555555555581e3c78f78f3de3d5555555555560f03c7bc7bd5555587b3d5555555555555555559e000f3de78f783c78f1ef1e7bc1e03cf79ef55555555555555555555555555581e78f1ef078f1e3de3cf78f5555555555555559e1e0f1e3c7bc79ef7aaaaaaaaaaab03c78f1ef1e7bdeaaaaaaaaaab0781ef55bd555555555555556001e78f1ef078f1e3de3cf7aaaaaaaaaaaaab3c3c1e3c7bd55555581e3c7bd5555560f1eaaaaaaaaaaac0f3c78783cf555581ef5559eaaab3c03d56f5bd555555555555).1
private def s89 : State := .scan 29737071 58560000 163 3
private def z89 : Certificate := (decode 4096 0x79e3de7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e0f555555555555555555555555555555555555555555555555555555555555721feec7bc0f078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafb7f767bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadb7f7679e78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8dfdd800f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab55fdd81e78f1ef078f1e3de3cf783c079ef3c078f07bcf1e1ef555555555555555555555555555555555559e1e0f1e3c7bc79ef0780f3de780f1e0f7bd5555555555555555555555555556078f1e3de3cf783c079ef3c078f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaac1e078f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaac0f78f3de0f01e7bcf0f55555555555555563c3cf783c079ef3cf55555555555560f783c07bd555555563c1e03deaaaaaab03c07bd55555587aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf03de0f0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacd7f76780f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1ef5555555555555555555555555555555555555555555572bfbb000f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf1e3de0f1e3c7bc79ef0780f3de780f1ef555555555555555555555555555678f03c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaab078f1e3c3cf78f555560f78f5559e7b7aaaaaaaaaaaaaaaaaaaaaaaaaaaac7bc1f5555555).1
private def s90 : State := .scan 4668720147 9252480000 163 2
private def z90 : Certificate := (decode 4096 0x7bc783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f555555555555555555555555555555555555555555555555555555555555555555555555555927fbb3c781e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc8ff763de03c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab7dfdd878f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3cf55555555555555555555555555555555555555555555555555555577bfbb3c0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1ef55555555555555555555555555555555555555555555555555558efeec07bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bd55555555555555555555555555555555555555555555555586feec0f3c78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c3c1e3c78f78f3de0f01e7bcf01e3c1ef3c787bd5555555555555555555555555555555581e3c78f78f3de0f01e7bcf01e3c1ef3c787bd555555555555555555555555555555560f03c7bc79ef0780f3de780f1e1eaaaaaaaaaaaaaaaaaaaaab03de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaac7879ef0780f3de780f55555555555555583de0f01e7bcf0f5555555555558f0780f3de787aaaaaaaaaaac0f01e7bcf0f555555555560f03d55555555555555555555555555555555555).1
private def s91 : State := .scan 29737071 58560000 139 3
private def z91 : Certificate := (decode 4096 0x1e0f78f783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e0f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557a5feec7bc79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae73fdd9e3c7bc1e3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3cf55555555555555555555555555555555555555555555555555555555555621feecf0f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef555555555555555555555555555555555555555555555555555555555e07fbb0078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad77f76079e3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f3d555555555555555555555555555555555555560f1e3c7879ef0780f3de780f1e0f79ef55555555555555555555583de0f01e7bcf01e3c1ef7aaaaaaaaaaaaaaaaaab3c0f01e7bcf01e3c3d55555555555555583c079e3c3d556f555555555555555555555555555555555555555556f1e1fab1f555555).1
private def s92 : State := .scan 4073978727 8081280000 163 2
private def z92 : Certificate := (decode 4096 0x3cf0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555576dfeecf1e3de0f1e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de3d5555555555555555555555555555555555555555555555555555555555555555555555555789feecf3cf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1ef555555555555555555555555555555555555555555555555555555555555555555555ec7fbb003c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803d555555555555555555555555555555555555555555555555555555555555555b87fbb03cf0f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00ff7678f078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab9dfdd83c78f1e1e7bc1e03cf79e03c783de78f0f1e3cf1e1e787bd555555555555555555555555555555555560f783c079ef3c078f07bcf1e1e3c79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f01e7bcf01e3c1ef3c7878f1e78f3d55555555555555555555555555583c079e3c078f07bcf1ef5555555555559e00783def55555bd555555555555555555555555555555555555555555).1
private def s93 : State := .scan 3895556301 7729920000 165 2
private def z93 : Certificate := (decode 4096 0x3c78f783c3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783cf555555555555555555555555555555555555555555555555555555555555555555555555555555555555f67fbb3cf3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb4ff7603c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaee3fdd81e79e0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc3fdd9e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d55555555555555555555555555555555555555555555555555555555641feec1e3c78f0f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783def5555555555555555555555555555555555555556781e03cf79e03c783de78f0f1e3cf1e1e78783de1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e03cf1e03c783de78f0f1e3cf1e7aaaaaaaaaaaaaaaaaaaacf003c1ef3c7878f555555555563c1ef3cf555555555555555555555555555555555555555555555555).1
private def s94 : State := .scan 3776608017 7495680000 239 2
private def z94 : Certificate := (decode 4096 0x1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01ef5555555555555555555555555555555555555555555555555555555555555557e1feec0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f5555555555555555555555555555555555555555555555555555555555555555d87fbb0783de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab20ff7607bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac7879ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf3d555555555555555555555555555555555555555555555555560f783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e03cf1e03c783de78f0f1e3cf1e1e7878f5555555555555555555555555600f1e0f79e3c3c78f3c7879e1ef55555555555555555555555600783de78f0f1e3cf1e1e7bd5555555555555555563c0f3c7878f1ef555555556f07878f1ef55555558f01eacf555555555555555555555555555555555).1
private def s95 : State := .scan 3776608017 7495680000 163 2
private def z95 : Certificate := (decode 4096 0x7bc7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae89ff7678f03c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555620ffbb1ef007bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb2ff760f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555625feecf1e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555de7fbb007bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79ef55555555555555555555555555555555555555555555555555555555555555555555555555556a9feec0f3c79ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f7bd5555555555555555555555555555555555555555555555555555555555555555557d1feecf1f5555555555555555555).1
private def s96 : State := .scan 3241340739 6441600000 283 2
private def z96 : Certificate := (decode 4096 0x1e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf4ff760f01e79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf55555555555555555555555555555555555555555555555555555555555555555555771feec01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1ef55555555555555555555555555555555555555555555555555555555555555555555801e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e079e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef007bd5555555555555555555555555555555555555555555555556f07878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e03c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3cf5555555555555555555555555555555555556079e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3cf555555555555555555555555555555555558f07879e1e0f783de3cf1e1e7bcf03c3cf3d55555555555555555555555555563c0f0f07bc1ef1e78f0f3de781ef55555555555555555555581e0f783de3cf1e1e7bcf03deaaaaaaaaaaaaaaaaaaab007bc1ef1e78f0f3de787aaaaaaaaaaaaaaaab0781ef1e78f0f3de79eaaaaaaaaaaaac1ef078f0f7aaaaac1ef55bd5555555555555555555555555555555555555555).1
private def s97 : State := .scan 3241340739 6441600000 239 2
private def z97 : Certificate := (decode 4096 0x1ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555564dfeec1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555837fbb0781e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab92ff7603cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555685feec7879e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad73fdd81e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacb3fdd87878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03d555555555555555555555555555555555555555555555555555555555555555555555555555555719feedf55555555555).1
private def s98 : State := .scan 29737071 58560000 109 3
private def z98 : Certificate := (decode 4096 0x3de3cf1e3de0f7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c78f5555555555555555555555555555555555555555555555555555555555555557daffbb780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc57fdd9e0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555e73feec03de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad31ff76079e3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e0f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555573dfeecf27f55555555555555555555763fbb3c00f783de3c79ef555555555c0feede3de0f1ef07bc7803cf79e3c7878f1e003de0f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae40ffddbc79e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab017fdd83faaaaaaaac07f760f783de3c79ef55555555563de0f78f3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab227fdd8f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555cc3feeefd555555558f783de3c3c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad41ff761faaaaaab7d5555555).1
private def s99 : State := .scan 3003444171 5973120000 313 2
private def z99 : Certificate := (decode 4096 0x1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e783d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555e97fbb3c03c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadf3fdd8f07bcf1e03c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79ef55555555555555555555555555555555555555555555555555555555555555555555556079e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f7bd555555555555555555555555555555555555555555555555555555555555555555563cf1e078783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f7bd5555555555555555555555555555555555555555555555555559e00f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f3d55555555555555555555555555555555555555555555583c0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc7bd55555555555555555555555555555555555555583de0f1e1e7bcf03c3cf0f3c781ef0078f07bd55555555555555555555555555555678f03de781e1e7879e3c0f7803deaaaaaaaaaaaaaaaaaaaaacf1e07879e1e78f03de00f7aaaaaaaaaaaaaaaaaaaacf03c0f0f3c783d55555556781e3cf5556f55555555555555555555555555555555555555555555555).1
private def s100 : State := .scan 29737071 58560000 97 3
private def z100 : Certificate := (decode 4096 0x1ef1eaac17f7663c1ef3de3d55555733fbb3de0f79ef00f1e1e3deaaaaaba43ff76079e0f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf7bd555555555555555555555555555555555555555555555555555555555555555555555555555555d0bfeecf1e1e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc78f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555764ffbb078f1e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffbfdd80f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaebbfdd9e1e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555566dfeec1e03cf3f5555555555555555555555555555555555f4feec3de0f79ef3d5555556d3fbb33df555).1
private def s101 : State := .scan 29737071 58560000 73 3
private def z101 : Certificate := (decode 4096 0x781e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e0f555555555555555555555555555555555555555555555555555555555555555883feec79ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f0f63de079ef557caffbb078f03de0f79ef0780f7aaaaaaaaaaaab897fddbc780f0781ef07bcf783c07aaaaaaaaaaaaaaaaaae85ff7600f0781ef07bcf783c07aaaaaaaaaaaaaaaaaaab417fdd8f01e0f03de0f79ef0780f55555555555555555555602ffbb03c07878f3c3cf01e0f03de0f79ef1eaaaaaaaaaaaaaaaaaaaaaaae39ff76f3c1e3c79e1e3cf0f3c0783c0f783de7bdeaaaaaaaaaaaaaaaaaaaaaaaaaae59ff760f0f1e3cf0f1e7879e03c1e07bc1ef3def555555555555555555555555555574cffbb0f0f1e3cf0f1e7879e03c1e07bc1ef3def55555555555555555555555555555933feec078783c3c78f3c3c79e1e780f0781ef07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaee9ff760f0f07878f1e7878f3c3cf01e0f03de0f7bd55555555555555555555555555555557b4ffbb1e00f0f07878f1e7878f3c3cf01e0f03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07803c3c78f3c3c79e1e780f079eaaaaaaaaaaaaaaaaaaaaaab078781e7878f3c3cf01e0f7aaaaaaaaaaaaaaaab07878f3c3cf01e0f7aaaaaaaaaaaaaaac0f1e7879e03c1ef5555555555555580f3c3cf01e1eaaaaaaaaaab07879e03c7aaaaaaaaac0f3c078f55555555879e0f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557a9feecf1e1f555555).1
private def s102 : State := .scan 1565109 2928000 19 4
private def z102 : Certificate := (decode 4096 0x7bcf1e1e7bcf7bd55555556c7eede78f0f3de79ef1e7bc1e03cf79e7aaaaaaaaaaaaae83fdd9e03cf1ef07bc0f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e3de0f1ef03c0f3c7ba8ff7678f3de0f07aaaaabd0ff760f1e3c7879ef7aaab07bdeab3cf6f555555555555555555555559e03c0f3c1e0f5555b87fbb3c79e3cf78f55556c1feec1e3c78f0f3def55560f7bd567bdeaaaaaaaaaaaaaaaaaaaaac003cf0f78f3de3d55555781feecf1e78f1e3de3cf78f55555555567bfbb078f1e3c3cf7aaac3dbd55555555555555556079e3c781e3c78f78f3def5555555555583c78f3d5555555559e3c0f1eaaab078f555555555555555555555555555555555555555555556c7eecf3d7f55fbeecf3c78f787b3c03cf55558dfbb0f3de781eaaaaad2fdd9e3c3cf79e7b7aaaaaaaaaaaaaaaaba7dd9bdef07bcf783c07bd5555555555652ffbb3c78f07bc78f3c78f783de7bc0f03cf79e3de0f1e3cf5555555555555555555555555555555743fbb378f7bcf027f5555595fbb0feaaaaaaaf1f763c79ef0f5637eecf1e3de0f78f3c7879ef3def555555555559e1e78f0f3de79edeaaaaaaaaac1e3c3cf79ef7aaaaaaaadeaaaaaaaaaaabef766f7b1e79e3c7bc1ef03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555ddbfeecfbf5555555557e3fbb1faaadf555).1
private def s103 : State := .scan 264503421 495056000 43 4
private def z103 : Certificate := (decode 4096 0x3deacf1e3c1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555acfeedef1e3de0f79ef03c0f3de78f783c78f1ef1e7bd5555555555555555555555555555693fbb1e7bc1ef1e3cf1e3de0f79ef03c0f3de7bd555555555555555555555555683fbb3c03cf1ef07bc78f3c78f783de7bd55555555555555555555637eec3cf79e03cf1ef07bc78f3cf55555555555555555a5fbb3c7878f3de780f7aaaaaaade78f0f5559eaaaaaaaaaaaaaaaac78f7bcf79ef3c079e3de0f78f1ef55555555555555555f9fbb03c3cf79ef3c079e3deaaaaaaaaaaaaae4fdd9e3cf1e1e7bcf79e0f55555555555747eec1e3c3cf79ef5555555679eaaaaaab078f0f3de7bcf01ef55555555555627eec3cf1e1e7bcf79e1eaaaaaaaaaaba3f761e78f0f3de7bdeaaaaaaaaac1e3c3cf79ef5555555679eaaaaaac0f1e78f0f3de7bd555555555879e3c3cf7aaaaaaab07bd59eaaab03cf7aaac1ef56f5560f6f559eaaaaaaaacf1e3def1e1e7bcf79e03deaaaaaaaaaaac4fdd878f3c7879ef3def555555555787eecf0f3c7879ef555555560f7ab7aaaaab07bc79e3c3cf79ef555555555687eecf0f3c787bd55555583deadeaaaab0787bd561edeaaacf1eb7aaaaaaac7803de3d5567bdeaaacf563d6f55555).1
private def s104 : State := .scan 9786626577 18812128000 43 3
private def z104 : Certificate := (decode 4096 0x1ef1e7bc078f1e3de3deaaaaaaaae77f767807bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaad67f761e1ef1e3cf1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaaaaaac47f76f3c3de0f78f1e78f1ef07bcf781e079ef555555555555555555555555c0feec79e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaaadefdd803c7bc1ef1e3cf1e3de0f7bd555555555555555560f783de3c79e3c7bdeaaaaaaaaaaaab0f07bc78f3cf555555556f03c78f3deaaaab0f1e7bd555581eadeaaaaaaaaaaaaaaaaaaaaaaaaedf7678f78f1ef1e7bdeaaaabc0ff767bc3c78f783de7bc0f03cf79e3de0f3d555555555555555555555693fbb3c787803cf1ef07bc78f3c78f783de7bd55555555555555555555637eede78f01e78f783de3c79e7aaaaaaaaaaaaaaab0079e3de0f78f1e7bd5555555555555600f1ef07bdeaaaaaac1ef07bd555561e3d56f555555555555555555555abeec78f78f1e78f1ef07bcf781e079ef3c7bc1e3c7bd5555555555555555555555555557a3fbb1e79e3de0f78f1e78f1ef07bcf781ef5555555555555555555555ddfbb3de1e7bcf79e03cf1ef07bc78f7aaaaaaaaaaaaaaaaafcfdd9e3c3c79ef3c1eaaaaade79edeaaaaaaaaaaaab7803cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaab9bf763de780f3c7bc1ef1e3cf3d555555555555555657eede079ef3de780f3c7bc1ef55555555555555767eecf01e7bcf79e03deaaaaaaaaab0f1e7bdeaade7bdeaaaaaaaaaaaac03cf79ef3c079e3de0f7aaaaaaaaaaaaaabb3f76f0f1e1e7bcf79e03deaaaaaaaaaaac4fdd9e03cf79ef7aaaaab0f3d555555558f078f0f3de7bcf0f5555555555679eaaab783cf55bd555555555).1
private def s105 : State := .scan 8199606051 15841792000 59 3
private def z105 : Certificate := (decode 4096 0x1ef1e79e0f1e3deaaaaabedfdd879ef03c0f3de78f783cf5555555555555557f3fbb3c7878f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaadefddbcf01e78f783de3c79e3c7bc1ef3def555555555555555555555cdfbb0079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaab0078f783de3c79ef555555555560f783de3c7bd555555558783def5555bc0f6f55555555555555555555555bc0f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaba9fdd9e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaac27f761e0f78f1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaab21fdd9e00f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaae6fdd878f3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaade78f01e78f783def55555555555803cf1ef07bd555555555803cf559eaaaaaaaaaaaaaaab01ef1e3cf1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaaaaaaad87f760f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaabbbf7678f0f3de78f01e78f7aaaaaaab3c0f5555555555555600f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaaad6fdd9e1e7bcf01e78f783de3c79ef5555555555555555697eec3c79ef3c079e3de0f7aaaaaaaaaaaab79e3c079e7aaaaaab007bd55560f55555555555560f03cf79ef3c079e3de0f7aaaaaaaaaaaaaabb3f761e3cf79e03cf3d55555555bcf1e0f555607aadeaaaaaaaab3c079ef3def555556f55555555).1
private def s106 : State := .scan 264503421 495056000 31 4
private def z106 : Certificate := (decode 4096 0x79ef3c7bd5555563de78f783de3c79e3c7bc1ef3de3d5555555555555555555bdfbb3de7879ef3de780f3c3c7bd579bfbb7803c0f3de7bd5555555d2feec0781e7bd55555578bfbb0f79ef03c0f3deaaaaaaaaade7f7601ef3de0781eaaaaaaaaab59fdd9e07bc1ef3de07bd55555555561e0f79ef03deaaaaaaaade079ef03d555563de07aaaab1e07aaab01eaab0f555555555555555555555555555555a9fbb3c79e3c3cf79e7bcf1ef07bd55555586feec03cf79e3de0f7aaaaaaaaaae57f7600f783de7bc0f03cf79e3deaaaaaaaaaaaaaaabe9fdd83c7bc1ef3de0781e7bcf1ef555555555555555555e4feec1e78f1ef07bcf781e079ef55555555555555555f8feede078f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaab0f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaac0f3c78f783de7bc0f7aaaaaaaaaaaaaac1e3c7bc1ef3de07bd5555555555559e07bc1ef3de07aaaaaaaaab1ef03cf78f55563de3d55679edeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac8fdd8f2fd55555563cf3f561ecf7aacdf555).1
private def s107 : State := .scan 7670599209 14851680000 61 3
private def z107 : Certificate := (decode 4096 0xf1e7bc79e3c3c1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaab71fddbcf07bc78f3c78f783de7bc0f03cf79ef55555555555555555555555b0feec7bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaabc1fdd803c7bc1ef1e3cf1e3de0f79ef03d5555555555555555555560f783de3c79e3c7bc1ef3def5555555555555555561e0f78f1e78f1ef07bdeaaaaaaaaaaaaaade078f1e79eaaaaac3c79e7aaaaac0f3deaab07bd5bd555555555555555555555555560f1e7abddfdd8781e079ef3c7bc1e7aaaaaaaaaaaaaad17f7678f0f0f1ef07bc78f3c78f783de7bc0f03d55555555555555555555555fdfbb79e079e3de0f78f1e78f1ef07bcf78f5555555555555555555556b7eec01e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaaaaab0078f783de3c79e7aaaaaaaaaaac1ef07bc78f3deaaaaaaaaac3c1ef1e3d555555bc0f6f7aaaaaaaaaaaaaaaaaaaaab3c0f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaafc7f7678f0f0f01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaab6bf76f3c780f3c7bc1ef1e3cf3d555555555555555803cf1ef07bc78f3deaaaaaaaaaaaaab0078f783deaaaaab07bc7aaab0f6f555555555555555560f1e1e3cf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaab79e3c079e3de0f7bd5555555555600f3c7bc1ef555555555600f3d567aaaaaaaaaaaaacf1e1e3cf3dbd55bcf3d9555555555555).1
private def s108 : State := .scan 6083578683 11881344000 67 3
private def z108 : Certificate := (decode 4096 0x7bc079e3de0f78f1e78f1ef3d555555555555555557d7eecf1ef3de780f3c7bc1ef1e3cf1e3de0f7aaaaaaaaaaaaaaaaaaaaaaab0bf761e1e7bcf79e03cf1ef07bc787bdeb85fdd9e03de7bd555ecfeec7bcf555555555555555555555555e9fbb3c7878f3c7be5fdd9e00f1e3de0f79ef7aaaaaaaaae27f7678f783c3c79e3c7bdeaaaaaaab03cf3d55583cf559e7aaaaaaaaaaaaaaaaab79e1e3de0f79ef1eaaaaaaaba9fdd803de3c79e3c7bc1ef7aaaaaaaaaaaac47f7607bc78f3c78f783def5555555555555b0feec7bc0f1e3cf3d55555878f3cf5555581e79eaaac1e7aacf3d5555555555555558001ef1e3cf1e3def5555555555743fbb3c7bc1e1e3cf3d55556079e7aaab079eab7aaaaaaaaaaaaac003de0f78f1e79eaaaaaaaaab1ef03c78f3deaaaab0f1e7bd555581e7bd5560f7ab7aaaaaaaaab07bc1e1e3cf7aaaab03cf7aaac3dbd555555558f780f67ab3dbd555555555555555555555).1
private def s109 : State := .scan 9261 16000 13 5
private def z109 : Certificate := (decode 4096 0xf3de7aab33def3de3cf1e1e7bcf1ef27f76780783de3c79eaaaaaab21fdd87bc1ef1e3cf55555555a0feec3c1ef1e3deaaaaaab781ef5bcf555555555555555555555581fbb3de78f1e3de3c79e3c7bc1ef7aaaaaaaaaaaabe1fddbc7bc1ef1e3cf1e3de0f7bd555555555555555c0feec2ff55555593eec7bc78f783de7bc7aaaaaaab69fdd9ef7bcf01e78f783de3c79e3c7bc1ef3de07bd5555555555555555555555555595fbb3de1e7bcf79e03cf1ef078f03cf7aaaaaf97f761e0781eaaaaab45fdd87bcf781e07aaaaaaaade7f7678f1ef078f781eaaaacf01eaab3d5555555555555555555555555555e9fbb1e3cf3de3cf1e1e7bcf1e3cf1e3de0f79ef03c0f3de78f7aaaaaaaaaaaaaaaaaaaaab31fdd9e00f1ef07bc78f3c78f783de7bc0f03d55555555555555555555555678f783c3c79e3c7bdeaaaaaaab03cf3d55583cf55bd5555555555555555555555557efbbcff55555555a7faaaab33de3cf1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaaabb1fdd9c7fab33cc3fd9efe5fc7879e3de0f78f01ef55837fbb3c78f783c780f1e0f79e3c3c78f3c7879e1e0f783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaace3fdd9e0f3de780f1e0f79e3c3c78f3c7879e1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaea3fdd80f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab90ff76079ef3c781e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f3d555555555555555555555555555555555555560f1e3c7bc1ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaacf03c079ef3c078f07bcf1e1e3d555555555555555555555583c079e3c078f07bcf7aaaaaaaaaab3c00f0f55561edeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf6fdd9bcf3de7bdeaaab73f7667879f3faaaad4fdd83faaab2fd55667e7d55).1
private def s110 : State := .scan 101871 192000 59 4
private def z110 : Certificate := (decode 4096 0x3de3de1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f760f0f3de7bcf01e79eaaaaaaaaaaaae4fdd9bcf1e1e7bcf79e03deaaaaaaaaaaabe3f763cf1e1e7bcf79eaaaaaaaac1e1e7bcf7bd5555556603cf7aaab37aaaaaaab1e0f3c7879ef3de787aaaaaaaaaaab23f766f1e78f0f3de7bcf55555555558f3c7879ef7aaaaaab0787bd555663d5555581e78f0f3de7bd5555555560f1e1ef55555bd559bc79e7aac7b37aaac79ef56f555556607879e3c3cf79ef55555555583c787bd55556f5556781ef56f55bd555983c3cf1e1e7bcf7aaaaaaaaac1e3c3deaaaab7aaab33de3cf1e1e7bcf7bd555555555661e78f0f3de7bd55555555663cf1e1e7bdeaaaaaaab078f0f7aaaaaccf1eaacf3d667aaaaacf78f3c7879eaaaaaab1e79eab3deaaacc0f7ab7aacc1ef5667bd59e6f5558f3deadeaaaab0787bd56f5599ef1e79eaaac79eb3d55661ef5598f33d6f559eaacf78f56f59bd555).1
private def s111 : State := .scan 171245151 330816000 67 3
private def z111 : Certificate := (decode 4096 0x3c3de0f79ef03c0f555555555557d3fbb379e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def5555555555555555555555555555555f8feec7bde0f78f1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaf07f761e3de0f78f1e78f1ef07bcf7bd555555555555555557f7eecc01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaae6fdd9878f3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaacde7bcf01e78f783de3c7bd5555555555555559ef0079e3de0f7aaaaaaaaab301e79eab3deaaaaaaaaaaaaaaaac0f78f1e78f1ef07bcf781ef55555555555555555f0feec3cf1ef07bc78f3c78f783de7bc0f555555555555555555555bdfbb3c7879e3de780f3c7bc1ef5555555555559ef3c0f555555555555566f1e0f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaab5bf763c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaabebf7661e7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaaad2fdd9878f3de780f3c7bc1ef55555555555566f3de780f3c7bd5555555567bc01ef5555981eaaaaaaaaaaaab1e3de7bcf01e78f783de3c79ef55555555555555555c5fbb303cf79ef3c079e3de0f7aaaaaaaaaaaaaabb3f7661e3cf79e03cf3d555555559bcf79e03cf55555559ef03d566f55555555583c3cf1ef3c1eaaaab7aaaaab301e78f7bd56f55559879e6f555555555).1
private def s112 : State := .scan 171245151 330816000 43 3
private def z112 : Certificate := (decode 4096 0xf3cf3c7879ef3de7801ef3de0781e7bcf1ef7aaaaaaaaaaaaaace7f7678f783c3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaab03cf1e3de0f79ef03c0f555555555555555563cf1e3de0f1ef1eaab3cf67aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba3f7663c7bc79e7bd9efeec3c0f03cf79e3def55555555555a2feecf1e1e79e78f783de3c79e3c7bc1ef3de07bd555555555555555555555bdfbb3de7803c7bc1ef1e3cf3d5555555555678f783def5555555555555555555555566f1ef3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab90ff767bcf03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf97f763cf1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01ef5555555555555555555555555555555555653fbb079e3c7bc1ef3de07aaaaaaaaaaaaadc7f76601ef1e3cf1e3de0f79ef55555555555555743fbb30f01e78f783de3c79e7aaaaaaaaaaaaad6fdd9bc079e3de0f78f1e78f1ef07bcf7aaaaaaaaaaaaaaaaaaaaac6fdd9ef0079e3de0f78f1ef5555555555555980f3c7bc1ef7aaaaaab07bc7aaab31eaaaaaaaaaaaaaaaaaab1f555555).1
private def s113 : State := .scan 101871 192000 41 4
private def z113 : Certificate := (decode 4096 0xf3c7bd55599fb31ef5666678f1ef03c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaabc9fdd9e07bc78f3c78f783de7bc0f03d55555555555555555555d0feec0f3c7bc1ef1e3cf1e3de0f79ef03d555555555555555555555677eecf1e1e78f79e03cf1ef07bd5555555555567bcf03d55555555555555559bc78f01e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaaaaabebf766f7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaacafdd8f79ef3de780f3c7bc1ef7aaaaaaaaaaaaaafcfdd83cf79ef3c079e3de0f7aaaaaaaaaaaaaabb3f76603cf79ef3c079e3deaaaaaaaaaaaacc3c79ef3c3d555566f3de7aab3de7aaaaaaaaaaab07bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaaac2fdd80f3de7bcf01e78f783deaaaaaaaaaaaaaab33f7678f0f3c7bd5bd555555559bc79e1e7bcf79e03cf1ef5555555555555a9fbb07879ef3de780f3cf5555555555555980f3de7bcf07aaaaaaaab30f1e7bd566f7b7aaaaaaaac783c3cf79ef3c3d555555555980f3de7bd5555661e7bd5555561eb33d555555555663c7d5555).1
private def s114 : State := .scan 3769227 7296000 67 3
private def z114 : Certificate := (decode 4096 0x1ef1e78f0f3c79e3de0f78f1e7bd5555555555777eecf79e00f1ef07bdeaaaaaacf1ef0f5555555555555555555599ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf55555555555555555555555555555555555555555555555555555555b07fbb378f3de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f555555555555555555555555555555555555555773fbb3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c07bd555555555555555555555555555555555b4feecc78f1e78f1ef07bcf781e079ef3c7bc1e3c7bd5555555555555555555555555557a3fbb30f3de78f783de3c79e3c7bc1ef3de07bd555555555555555555555bdfbb33d98f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaaacefdd9ef3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaab301e78f783de3c79e7aaaaaaaaaaac1ef07bc78f7aaaaaaaab31ef07aaaaaaaaaaaaaaaaaaaab3de3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d555555555555555555555555555555555e4feec78f7aaec7f7661e0f7bd55590feecc3c03cf1ef55555737eecdef01e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaaaaabebf767bc07aab301e78f783def555555678f555555555555555566f078f0f3c7bcf01e78f7aaaaaaaaacf79e01edeaaaaaaaaaaaaccf3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaaaeefdd98f780f3c7bc1ef1e3cf1e3de0f7bd55555555555555555555f5fbb30f3de7bcf01e78f783de3c7bd555555555555555663deaccf79e03cf1ef07bcf55555555555559ef3c079e3de3d55555556603cf59ef555555555555567879e03cf3d555555d5fbb30f1e7bcf07aaaaab379ef3c079e3de0f7aaaaaaaaaaaacf79e07aaaaaaaaaab31e1e3cf7bd559bcf79e03cf1ef5555555559ef3d55555661e7bcf79e1eaaaadeb379ef3d55bd555555555).1
private def s115 : State := .scan 229922847 452352000 67 2
private def z115 : Certificate := (decode 4096 0x3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab2c7fdd9e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbaff766f1e78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07bd555555555555555555555555555555555555555555555555555555701feecf78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf37f7663cf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab05fdd9879e78f3c78f783de7bc0f03cf79e3de0f1e3c7bc7bd555555555555555555555555555555663fbb37bde3c79e3c7bc1ef3de0781e7bcf1ef078f555555555555555555555555555c8feecf79e3de0f78f1e78f1ef07bcf781e079ef555555555555555555555555c0feecc079e3de0f78f1e78f1ef07bcf79eaaaaaaaaaaaaaaaaaab07bc1ef1e3cf1e3de0f79ef5555555555555555598f783de3c79e7aaaaac78f3cf55563decf5555555555555555555555555).1
private def s116 : State := .scan 6336070587 12571008000 157 2
private def z116 : Certificate := (decode 4096 0x7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf51ff763cf1e3de0f3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf4ff7678783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae93fdd8079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f7bd5555555555555555555555555555555555555555555555555555555555555555557d1feec0f3c79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac43fdd9e3de0f1e3c7879ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf03c079ef3c078f07bcf1e1e3c79e3c3cf0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaacf003c1ef3c787bd555555555807bcf1ef55555583d55555555555555555555555555555555555555555555555).1
private def s117 : State := .power 101871 192000 37 1 3
private def z117 : Certificate := (decode 4096 0x3cf79e3c7bcf3de3cf1e1e79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaad27f767bcf0078f783de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaaaaaab3c7bc1e1e3cf1e3def5555555581e79eaaac1e7aadeaaaaaaaaaaaaaaaaaaaaaaaabf7dd8f3de079ef3c7bc1e3c78f78f3de3d555555555555555559afeecf1e1e78f783de3c79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaaaaaaaad07f767bcf0078f783de3c79e7aaaaaaaaaaacf1ef079edeaaaaaaaaaaaaaaaaaaaaacf783c7879e3de780f3c7bc1ef1e3cf3d555555555555555567bcf0078f7aaadeaaaaaaaaaaaacf1e1e78f7bd56f5555555555555555599e79e3de0f7bc1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f3d555555555555555555555555555555555555555555555555555555555555555555570cffbb2fd5555555777eecde78f1e79ef1ef1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03d55555555555555555555555555555555555555555555555555555555555555555555555555649feecf1e1e7bc78f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d555555555555555555555555555555555e4feecf78f7b91fdd980f3c7bc1ef1e3cf1e3de0f79ef03c0f5555555555555555555555559e3de0f0f1e78f1ef7aaaaaaaac0f3cf55560f3d56f5555555555555555555555555fbeecc3cf78f3c7879e3c79e3c7bdeaaaaaab31fdd9ef3c01e3de0f78f1e79eaaaaaaaaaab3c7bc1e1e3deaaac0f563deaaaaaaaaaaaaaaaaaaaaaaaaab30fd58faaaaaaab).1
private def s118 : State := .scan 3158001 6144000 79 3
private def z118 : Certificate := (decode 4096 0x78f0f3de7bcf01e7aaaaaaaaaaaaaccf1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad53fdd98f7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d55555555555555555555555555555555555555555555555555555555d07fbb30f3def03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae17f766f1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f3d555555555555555555555555555555555555559cfeecf79ef3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac27f76603de0f78f1e78f1ef07bcf781e079ef3c7bcf55555555555555555555555555643fbb1ef07bc78f3c78f783de7bc0f03cf79e3deaaaaaaaaaaaaaaaaaaaaaaaaabc1fdd98f783de3c79e3c7bc1ef3de1eaaaaaaaaaaaaab1e3cf1e3de7aaaaab078f7bd5556607bdeaacdeaaaaaaaaaaaaaaaaaaaaaaab3c7879ef78f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaea7f767bcf01ef1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaab01fdd9e3de0f0f1e78f1ef07bdeaaaaaaaaaab03cf1e3def55555560f3d56f55555555555555555555663c3cf7bc78f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaad47f767bcf01e78f783de3c79e3c7bc1ef3de3d55555555555555555559e3de0f0f1e79eaaaab03cf7aaac3dbd555555555555555555661e7bcf3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaabbbf767bcf0078f783de3c79ef5555555555678f783def55555555555559bcf7803cf1ef07bc78f3c78f7bd55555555555555555980f3c7bc1ef1e3cf3d555555555560f783de3c7aaaaaaaacc7bc1eaaaaaaaaaaacf7800f1ef07bd55555678f555555980f0f59bd5bd555555555555).1
private def s119 : State := .scan 230534073 454656000 83 2
private def z119 : Certificate := (decode 4096 0xf03c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783def5555555555555555555555555555555555555555555555555555555555555555555555555620ffbb31e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783cf555555555555555555555555555555555555555555555555555555555555555555555555555555555555f67fbb30f3c78f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad77f766f3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef0f555555555555555555555555555555555555555555555555569bfbb3de79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd55555555555555555555555555555555555555560bfbb301ef3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef0f5555555555555555555555555555555584feec1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def55555555555555555555555555555556e3fbb31ef07bc78f3c78f783de7bc0f03cf79e3def555555555555555555555558f1e78f1ef07bcf781e079ef7aaaaaaaaaaaaaaaaaab1e78f1ef07bcf781e07bd55555555555555583c7bc1ef3de07bd55555555555981ef07bcf781eaaaaaaaaacc7bc1ef3d6f5555555555555555555555555555).1
private def s120 : State := .scan 211586067 417792000 101 2
private def z120 : Certificate := (decode 4096 0xf3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadd3fdd9bc078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade3fdd9ef3de3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf0f5555555555555555555555555555555555555555555555555555557fbfbb301e0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3cf55555555555555555555555555555555555555555592feec3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac17f7663de0f79e78f1ef07bcf781e079ef3c7bc1e3c78f78f3de7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf1fdd8f1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3d55555555555555555555555555555563cf1e3de0f79ef03c0f3de78f783c78f3d555555555555555555555555560f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaacc0f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaacc7bc1ef3de0781e7bdeaaaaaaaaac781e079ef555555559bc0f03deaaaaaac0f3d6f5555555555555555555555555555).1
private def s121 : State := .scan 3158001 6144000 59 3
private def z121 : Certificate := (decode 4096 0x79e7bcf79e03de3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555ce7fbb3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab7dfdd8783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f55555555555555555555555555555555555555555555555557dbfbb0f79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0dfdd9e3c7bc1e3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0781e7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac003cf79e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaab03cf1e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaab3c7bc1e3d5555555555555555555555555555555555555555b9fbb3783c7879ef3de780f3c7bc1ef3d555555555555555555f1fbb379e3c79e3c3c1e1e0f0f1e3cf0f1e7879e03c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaec9ff7661ebf555556c7eecf1e78f0f3de3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd55555555555555555555555555555555555555555555555555555555781feecf79e03def07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f555555555555555555555555555555555555633fbb3c7bc1e1e3cf1e3de0f79ef03c0f3de78f783cf5555555555555555555555555581e78f1ef07bcf781e079ef3c7bc1ef55555555555555555555555583c78f783de7bc0f03cf79e3def555555555555555555559e3c7bc1e3de07aaaab3c3d5bd555555555555555555555555555555591fbb30f3c7879ef3de780f3c7bdeaaaaaaaaaaaaaaaab31ef0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc78003d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555774ffbb1faab1f55555).1
private def s122 : State := .scan 6976024209 13867008000 277 2
private def z122 : Certificate := (decode 4096 0x3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad8bfdd9e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555817fbb0780f3c3de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab54ff767801e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c7bd5555555555555555555555555555555555555555555555555555555555555555555555601ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bcf1e03c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e0f1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01ef555555555555555555555555555555555555555559e3c0f0f07bc1ef1e78f0f3de781e1e7879e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf007bc1ef1e78f0f3de781e1e7879e3cf5555555555555555555555555583c0f78f3c7879ef3c0f0f3cf55555555555555555560f78f3c781ef3c3d55559e3c3d556f55555555555555555555555555555555555555555555555).1
private def s123 : State := .scan 3034838961 5910528000 67 3
private def z123 : Certificate := (decode 4096 0x3c7879ef3de78078f1ef1e7bc1e0f555555555557fbfbb3c7bc1e3de0781e7bcf1ef078f1e3de3cf7bd555555555555555555555582feec07bcf781e079ef3c7bc1e3c78f78f3deaaaaaaaaaaaaaaaaaaaaaaaaf67f760f783de7bc0f03cf79e3de0f1e3c7bc7bd5555555555555555555555555f4feecf1e3de0f1ef03c0f3de78f783cf5555555555555556780f03cf79e3de0f3d55555555555556001e7bcf1ef07bd555555555581e78f1ef555bd555555555555555555555555555555555555c9fbb3de79e3c3cf0f3de79eaaaada3fdd9ef3c01ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaab05fdd9e3de0f3c79e3c7bc1ef3de0781e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaec7f76079e3c7bc1ef3de0781e7bcf1ef078f1ef55555555555555555555555555583c78f783de7bc0f03cf79e3de0f3d5555555555555555555555678f1ef078f781e07aaaaaaab3c07bd55581ef5555555555555555555555555555555555d1fbb078f0f3c78f783c78f1ef1e7bc1e0f555555555555555555a6feecf79e01e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def555555555555555555555555555555613fbb3c7bc1e1e3cf1e3de0f79ef03c0f3de78f7aaaaaaaaaaaaaaaaaaaaaab1e0f1e3de0f79ef03c0f5555555555555559e3c7bc1e7b7aaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e1e78f79e00f1ef07bc78f3c78f7bd5555555555555678f783c3c7aaacf55555555555559ef3c01e3d55bd555555555555555).1
private def s124 : State := .scan 85673511 167232000 79 3
private def z124 : Certificate := (decode 4096 0xf1e1e7bcf3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8eff767bcf01ef1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781ef55555555555555555555555555555555555555555555555555555555fefeecf1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab05fdd8f1ef783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab19fdd9e3c7bc1e3de0781e7bcf1ef078f1ef5555555555555555559e03c0f3de78f783cf5555555555555580079ef3c7bc1ef55555555556079e3c7bd556f555555555555555555555555555555555555727eec1e1e7bcf79e03cf1ef079ef7ac67f760f1ef7aaaca7f760f3d5679eaaaaaaaaaaaaaaaaaaaaab301e7bcf79e01f05fdd9e3de0f3c79e7aaabb1fdd81e79eaaac1e7aadeaaaaaaaaaaaaaaaaaab30f1e7bcf003c79e7aaaabd1fdd9e3de0f0f1ef555607ab7aaaaaaaaaaaaaab379ef3cc079ef1e3cf1e3de0f79ef03c0f3de78f783cf55555555555555555555555555588feec0f7bd55b0feecc7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaac78f3c78f783de7bc0f555555555555560f1e3de0f79ef7aaaaaaaaab3c7aaaaaaaaaaaaaaaaab3de001ef07bc78f5555555703fbb3c7bc1ef7aaaaaaaaaacc0783deab31ef07878f3deaaaac0f3deaab1ef5555555556798f783d55555555555555555).1
private def s125 : State := .scan 5226084171 10368384000 163 2
private def z125 : Certificate := (decode 4096 0x1e7bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555680ffbb3c78f783cf79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c7bd5555555555555555555555555555555555555555555555555555555555555555555555555555669feecf1e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de3d5555555555555555555555555555555555555555555555555555555555555555555555555789feec00f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef5555555555555555555555555555555555555555555555555555555555555555555751feec0f3cf1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf55555555555555555555555555555555555555555555555555555555b07fbb3c7bc1e3c78f0f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef555555555555555555555555555555555555560f783c079ef3c078f07bcf1e1e3c79e3c3cf0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf03c079ef3c078f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e03cf1e03c783de78f0f1eaaaaaaaaaaaaaab3c00f07bcf1ef5555555601ef3c7bd555556f55555555555555555555555555555555555555555555).1
private def s126 : State := .scan 85673511 167232000 61 3
private def z126 : Certificate := (decode 4096 0x1e79e3de0f7bc1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1a7fdd8f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783def555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555748ffbb0fd555555555ddfbb1e1ef3de780f3c7bc1ef1e3cf1e3de0f79eaaaaaaaaaaaaaaaaaaaaaaaac2fdd9bc79ef0f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3d5555555555555555555555555555555555555555fdbfeecf79e03cf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab74ff7678f783de1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae77f763cf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc3d5555555555555555555555555555555555555555555555555a6feec78f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacd7f7678f1ef078f781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f5555555555555555555555555555555559e03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab000f3de78f783c78f1ef1e7bc1e0f5555555555555555555555581e78f1ef078f1e3de3cf7bd5555555555555678f783cf5555555555555555555555555555555555555555767eec7d5555).1
private def s127 : State := .scan 1935549 3840000 367 3
private def z127 : Certificate := (decode 4096 0x1e3cf1e078783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf007bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de07bd555555555555555555555555555555555555555555555555555560f78f3c781ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf555555555555555555555555555555555678f03c3cf0f3c781ef0078f078f1ef1e0f3d55555555555555555555555555555556781e07879e3c0f7803c783c78f7bd5555555555555555555559e078f03de00f1e0f1ef5555555555555555678f03c00f1ef555555600f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac78f3c781e00f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc79e3c0f79e07879e1e78f03de00f1e0f7aaaaaaaaaaaaaaaaaaaaaaaaab3c781e1e7879e3c0f7803c783deaaaaaaaaaaaaaaaaaaaaaaab3c0f03c3cf1e07bc01eaaaaaaaaaaaaacf03c781ef1eaaaaaaacf1e3d555555555555555555555555555559e00f03de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc79e3c0f79e07879e1e78f03de00f1ef555555555555555555555559e3c0f0f3c3cf1e07bc01ef555555555555555555559e0781e1e78f03de3d55555555559e078f07aaaaadeaaaaaaaaaaaaaaaaaaaaaab0781ef1e78f03de781e1e7879e3c0f7803d55555555555555555555678f03c3cf0f3c781ef03d555555555555555556781e07879e3cf555555678f555555555555555555583de3cf1e078f03c3cf3d55555556781e07bd5bd5555555678f03cf55555bd555555555555555555555555).1
private def s128 : State := .scan 652280013 1297920000 367 2
private def z128 : Certificate := (decode 4096 0x783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8aff763c79e3c0f0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555567803de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e3d555555555555555555555555555555555555555555555555555555555555555555555555555583c0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c3d55555555555555555555555555555555555555555555555555555555555555555555583de3cf1e07bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f7bd5555555555555555555555555555555555555555555559e0781e1e78f03de00f1e0f1e3de3c1e3c7bc78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f1e07bc01e3c1e3c7bc783c78f78f1ef555555555555555555555555555559e3c0f003c783c78f78f079eaaaaaaaaaaaaaaaab000f078f1ef1ef555555555601e3c7bc7bd555555560f3d555555555555555555555555555555555555555555555555).1
private def s129 : State := .scan 640666719 1274880000 367 2
private def z129 : Certificate := (decode 4096 0xf78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadabfdd8f1e78f03c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555567803de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0781ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc79e3c0f79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f03c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f1e07bc01e3c1e3c7bc783c78f78f1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e0078f078f1ef1e0f1e3def55555555555555555555800783c78f78f079eaaaaaaaaaaaac03c78f78f07bd555555555583c78f7bd555555555555555555555555555555555555555555555555555).1
private def s130 : State := .scan 605826837 1205760000 397 2
private def z130 : Certificate := (decode 4096 0x7bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf2bfdd9e00f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0781ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef1e78f03de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f3d5555555555555555555555555555555555555555555555555555555555559e0781e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03d55555555555555555555555555555555555555555555559e078f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e07801e3c1e3c7bc783c78f78f1e7bc0f7aaaaaaaaaaaaaaaaaaaaaaaaaaab000f078f1ef1e0f1e3de3c79ef03d55555555555555555555558078f1ef1e0f1e3de3c79ef1eaaaaaaaaaaaaaaaaaaac1e3c7bc03c78f7bd555555bd555555555555555555555555555555555555555555555).1
private def s131 : State := .scan 547760367 1090560000 421 2
private def z131 : Certificate := (decode 4096 0x79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab66ff760f78f3c781ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555559e3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f03c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac003c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1ef555555555555555555555555555555555555555555601e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f1ef00f1e3de3c79ef03c1ef3c78f781eaaaaaaaaaaaaaaaaaaaaaaab078f1ef1e0f781e0f79e3deaaaaaaaaaacf01e0f79ef55555556003def5556f55555555555555555555555555555555555555555555555555555).1
private def s132 : State := .scan 547760367 1090560000 331 2
private def z132 : Certificate := (decode 4096 0x3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557c4ffbb01ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555678ffbb07bcf1e01e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad21ff763c79e3c079e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadbbfdd9e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb6ff760f7d5555555555555555555555).1
private def s133 : State := .scan 1935549 3840000 283 3
private def z133 : Certificate := (decode 4096 0x1e03cf1e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555571cffbb3c09fd5555555555560f01e78f0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783def5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555983feec3c01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e07bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555640ffbb07bcf1e0781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe6ff763c79e3c0feaaaaaaaaaaaaaaaaaaaab3c007879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaddbfdd83de78f17eaaaaaaaab00f79e3c1faaaaaaab07bcf1e1f555555555555555555555).1
private def s134 : State := .scan 536147073 1067520000 457 2
private def z134 : Certificate := (decode 4096 0x3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e0f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555559e3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3def555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555559e0781e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf03c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac003c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f0787bd55555555555555555555555555555555555555555555583c78f78078f1ef1e3cf781e0f79e3c7bc0f3c78787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f1ef1e0f781e0f79e3c7bc0f5555555555555559e03c1ef3c78f7bd55555555556003de78f7aaaaaac1ef3d55555555555555555555555555555555555555555555555).1
private def s135 : State := .scan 536147073 1067520000 337 2
private def z135 : Certificate := (decode 4096 0x79e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc9ff760f79e3c0f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555bc3feec78f3c7807bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab007fdd9e03cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556ddfeec1e7879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaddbfdd83de3cf1e1f555555555555555555555555555555).1
private def s136 : State := .scan 524533779 1044480000 457 2
private def z136 : Certificate := (decode 4096 0xf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf03c0f0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac01e01e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f1ef00f1e3de3c79ef03c1ef3c78f781e78f0f078783cf55555555555555555555555555555555555560f1e3de3c1ef03c1ef3c78f781e78f0f55555555555555555556780f07bcf1e3de079e7aaaaaaaaaaaaaaab001ef3c78f781e79eaaaaaaaaaaaac1ef3c78f3dbd555555555555555555555555555555555555555555555555555).1
private def s137 : State := .scan 524533779 1044480000 337 2
private def z137 : Certificate := (decode 4096 0xf07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafe9ff760f79e3c078f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555668ffbb1e3cf1e03c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd07fdd9e01ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac01ff760f1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafbbfdd83de3cf1e1f555555555555555555555555555555).1
private def s138 : State := .scan 524533779 1044480000 277 2
private def z138 : Certificate := (decode 4096 0xf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3c01e3cf781e0f03c3c03c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae04ffdd9e3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555f11ffbb0780f3cf01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555a2bfeecf00f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c07bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555576cffbb1f555555555555555).1
private def s139 : State := .scan 443240721 883200000 577 2
private def z139 : Certificate := (decode 4096 0xf1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c7bc783de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e7878f5555555555555555555555555555555555555555555555555555555555555555555555555555559e03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3d555555555555555555555555555555555555555555555555555555555555555555555555556003de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801ef55555555555555555555555555555555555555555555555555555555555555555555560f79e3c780f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac03c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c7803c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03d555555555555555555555555555555555555555583c01e1e3c79e1e3cf0f3c0783c0f783de7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078781e7878f3c3cf01e0f03deaaaaaaaaaaaaaaaaaaac1e1e3cf0f3c0783c0f7aaaaaaaaaaaaaaaaaacf01e7879e03c1e7aaaaaaaaaaaab07879e03c1e7aaaaaaaaaaacf0f3c0f5555555555555555555555555555555555555555555555555555).1
private def s140 : State := .scan 443240721 883200000 487 2
private def z140 : Certificate := (decode 4096 0xf1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacd1ff76783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c78f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555923feecf1e079e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555d43feec003c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555558078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c7bc7d5555555555555555555555).1
private def s141 : State := .scan 443240721 883200000 397 2
private def z141 : Certificate := (decode 4096 0xf01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555a2bfeecf00f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad45ff760f1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc78f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555d73feec1ef1e78f0f3c78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab827fdd9e0787d5555555555555555555555).1
private def s142 : State := .scan 1935549 3840000 229 3
private def z142 : Certificate := (decode 4096 0x3de3cf783c079ef3c01e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bc003cf783c0f783c3c78f1e00f1e7bc0f0781e1e01e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8b3ff7600078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaee4ffdd83de78f078f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3c01e3cf78f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555573effbb1e3cf1e07f55555555555555555555555555555556c1feecf1ef00f5663cc78f797eac1e0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f03de0f0f1e3c7803c79ef03c1e078781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab683ff760f01e79e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab117fdd9e001e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f007aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae69ff761faaaaaaaaaaaaaaacf7d5555555555555).1
private def s143 : State := .scan 408400839 814080000 673 2
private def z143 : Certificate := (decode 4096 0xf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555678f0078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555560f007878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f0f5555555555555555555555555555555555555555555555555555555555555555555555555583c3c0f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01ef5555555555555555555555555555555555555555555555555555555556780f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c7bd55555555555555555555555555555555555555555555555559e1e7800781ef07bcf783c079ef3c079ef3c00f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0781ef078f783c079ef3c079ef3c00f7aaaaaaaaaaaaaaaaaaaaab3c0f01e7bcf01e7bcf01eaaaaaaaaaaaaaaaaab0780f3c780f3deaaaaab3c03dbd555555555555555555555555555555555555555555555555555).1
private def s144 : State := .scan 408400839 814080000 577 2
private def z144 : Certificate := (decode 4096 0x783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555b63feec1e3c7bc783de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556003de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3cf55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555560f79e3c780f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783def5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555581f555555555555555555555555).1
private def s145 : State := .scan 408400839 814080000 499 2
private def z145 : Certificate := (decode 4096 0x78f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555575cffbb3c781e78783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c001eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabba7fdd800f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f7bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555b93feec01e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555a93feec1e3c7bc7d5555555555555555555).1
private def s146 : State := .scan 408400839 814080000 409 2
private def z146 : Certificate := (decode 4096 0x78f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaed0ffdd83de0f78f3c7803cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bc003deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae35ff76783cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556caffbb3c0f003c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf05ff76787d5555555555555555555555).1
private def s147 : State := .scan 385174251 768000000 739 2
private def z147 : Certificate := (decode 4096 0xf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c780f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555559e03cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c7bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555583c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf0f3c003c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01ef55555555555555555555555555555555555555555555555555555555555555555555555555560f03de0f1ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc7bd5555555555555555555555555555555555555555555555555555559e0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc7bd555555555555555555555555555555555555555555555555555560f01e78f01e7bcf003cf0f07879e3c780f3c78f0f1e079e3def555555555555555555555555555555555555555559e00f79e0079e1e0f0f3c78f01e78f1e1e3c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c7801e78783c3cf1e3c079e3c7878f0f5555555555555555555555555555556780078783c3cf1e3c079e3c787aaaaaaaaaaaaaaaaaaaaacf007879e3c780f3c78f7aaaaaaaaaaaaaaaab07879ef555555555555555555555555555555555555555555555555555).1
private def s148 : State := .scan 385174251 768000000 661 2
private def z148 : Certificate := (decode 4096 0x79e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783cf555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555601e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555678f0078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e00f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e1e079e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac7d5555555555555555555).1
private def s149 : State := .scan 385174251 768000000 577 2
private def z149 : Certificate := (decode 4096 0x1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555573cffbb078f1ef1e03c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade9ff76783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e000f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556b4ffbb00f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555794ffbb07bcf1e3df555555555555555555555).1
private def s150 : State := .scan 385174251 768000000 499 2
private def z150 : Certificate := (decode 4096 0x780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555adbfeecf1e078f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacb5ff7600783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb97fdd80f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e783d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555b4bfeec1e3c7bc7d5555555555555555555).1
private def s151 : State := .scan 385174251 768000000 337 2
private def z151 : Certificate := (decode 4096 0x783de78f0f1e3cf1e1e783c00f1e7bc003cf783c0f783c3c78f1e00f1e7bc0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8cbff760f1e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bc003cf783c0f783c3c78f1e00f1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbb3ff760f78f3c783c1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f03de0f0f1ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555fe1ffbb3cf1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f03de1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaed0ffdd9e07801e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad3dff76787d5555555555555555555555555555555555555555).1
private def s152 : State := .scan 373560957 744960000 787 2
private def z152 : Certificate := (decode 4096 0x3c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e07bc1e3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c780f55555555555555555555555555555555555555555555555555555555555555555555555555555560f01e78f01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3d5555555555555555555555555555555555555555555555555555555555555555567803de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf000f0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c01e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07879e3c780f3c78f01e079e3def55555555803cf1ef55555580f6f55555555555555555555555555555555555555555555555555555555).1
private def s153 : State := .scan 373560957 744960000 709 2
private def z153 : Certificate := (decode 4096 0x3c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555560f0f03cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c079e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555560f0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf0f3c07d5555555555555555555).1
private def s154 : State := .scan 373560957 744960000 631 2
private def z154 : Certificate := (decode 4096 0x7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555ef3feec1ef3c78f078f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf99ff7603c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab867fdd9e3c01e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f007aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0787d5555555555555555555).1
private def s155 : State := .scan 373560957 744960000 547 2
private def z155 : Certificate := (decode 4096 0x79e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae2dff760f1e3de1ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f0f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557aaffbb078f1ef1e01e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555722ffbb3c0f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab217fdd81f555555555555555555555).1
private def s156 : State := .scan 373560957 744960000 477 2
private def z156 : Certificate := (decode 4096 0xf078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaec8ffdd9e0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557687feecf1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab9f7fdd800f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555adbfeec7d55555555555555555).1
private def s157 : State := .scan 315494487 629760000 1069 2
private def z157 : Certificate := (decode 4096 0x79ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f007bd55555555555555555555555555555555555555555555555555555555555555555555555555555555556003de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f5555555555555555555555555555555555555555555555555555555555555555555555555555559e3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e3c078f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3cf5555555555555555555555555555555555555555555555555555555555556003c0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c001eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07803c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e000f55555555555555555555555555555555555555555555560f1e3c00f3c78f78f03c1e00f79e3de3cf79e07bc7803d55555555555555555555555555555555555601e3c7bc781e0f007bcf1ef1e7bcf03de3c0f5555555555555555555555555555555678f1ef00783c01ef3c7bc79ef3c0f78f1eaaaaaaaaaaaaaaaaaaaaaaab001e00f79e3de3deaaaaaaaaaaaac1e00f1e3de3deaaaab3c7bd5555555555555555555555555555555555555555555555555555555).1
private def s158 : State := .scan 315494487 629760000 907 2
private def z158 : Certificate := (decode 4096 0x3c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaec8ffdd9e078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf08ffdd83c3cf1e3c079e3c783c7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf7bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556907feec0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf03ff76007bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab103ff7678f783de01ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e0f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555583c0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc7d5555555555555555555555555555555555555555).1
private def s159 : State := .scan 1935549 3840000 163 3
private def z159 : Certificate := (decode 4096 0x3c1ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780783de7bcf1e0781e1e078f7aaaaaaaaaaaaaaaaaaaadecffdd83c0f783cf1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e0787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe53ff767801e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafe4ffdd83c079e1ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3cf5555555555555555555555555555555555555555555555555555555557bc7feecf00781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de7bd555555555555555555555555555555555555555555555555555555555555555562c7feecf3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de7bd555555555555555555555555555555555555555555555555555555555555555555568c7feecf004feaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffbfdd9e3c7bc1ef3de78f0f1e3cf1e1e78783de0f78f3c780f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bc003cf783c0f783c3c78f1ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555de9ffbb3c078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555a29ffbb3c07f555555555555555555555555555555555ea7fbb3de797eabc4ff7607879ef3c078f07bcf1e03c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab54bff763c79e3c1e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3c01e3cf78f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557f47feecf07eaaaaaaaaaaaaaaaaaaaaaaaaaaba8ff7607879ef55887fbb37d5555555555555555).1
private def s160 : State := .scan 303881193 606720000 1051 2
private def z160 : Certificate := (decode 4096 0x781ef1e0000f1e3c3c01e0f01ef555555555555555555555555555556627feec1ef0f3c7bc79ef3c0f78f000078f1e1e00f0780f555555555555555555555555555555555555bf1ffbb000f007bcf1ef1e7bcf03de3c0001e3c787803c1ef555555555555555555555555555555555555555a71ffbb3c783c01ef3c7bc79ef3c0f78f000078f1e1e00f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadd8ffdd9e3c783c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f007bd5555555555555555555555555555555555555555555557f47feec1e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f555555555555555555555555555555555555555555555559d1ffbb0079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803d5555555555555555555555555555555555555555555555556347feec007878f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf48ffdd83c01e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f3d555555555555555555555555555555555555555555555555560f1e3c00f3c78f78f03c1e00f79e3de3cf79e07bc78003d5555555555555555555555555555555555555601e3c7bc781e0f007bcf1ef1e7bcf03de3c001eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c78f7803c1e00f79e3de3cf79e07bc7803d555555555555555555555555556003c01ef3c7bc79ef3c0f78f007aaaaaaaaaaaaaaaaaaaaaaaac1e00f1e3de3cf79e07bc78f5555555555555678f78f3d55555555555555555555555555555555555555555555555555555555555555).1
private def s161 : State := .scan 101871 192000 19 4
private def z161 : Certificate := (decode 4096 0x3cf79ef03c0f3deaaaaaaaaabb9fdd99e78f783de3c78f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e0079ef3c7879ef1ef555555555555c19ffbb00f01e7bcf1e1e7bc7aaaaaaaaaaaaaabdd3ff7600f00783c079ef3c7879ef5555555555555555555fa9ffbb3c7bc1ef0780003c78f0f00783c079ef7aaaaaaaaaaaaaaaaaaaaaaaaaaba93ff760f0ff555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555a23feecdfd555555555ddfbb3de7bc7bd55581fbb3331ef79e3c7bc79ef3d5555555578fbb37bcf1e3de0f78f1e78f1ef07bcf78f5555555555555555643fbb35fd555578fbb379ef3c78f793faaaaaaad1f766f7bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae20ffdd9e1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de3d5555555555555555555555555555555555555555555555555555555555555555555555729feecde79e3c7bc1ef3de00f1e3cf0f1e7879e03c1e07bc1ef3de3d55555555555555555555555555562cffbb03cf3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf61ff7678f783c78f1e07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555665feec1fd555555555555555555555555555713fbb31e5faaaaab87dd87e7d55555).1
private def s162 : State := .scan 12326391 23424000 41 4
private def z162 : Certificate := (decode 4096 0xf79e3c7bc1e1e7bcf79e03cf55555555555a9fbb3cf3c7879ef3de781eaaaaaaaaaaad8fdd83c7879ef3de787aaaaaaaaaab3c7879e3de783d55556f55555555555555559bc1e3de0f78f3c7879ef3de78f55555555555559e1e78f0f3de7bcf03d55555555555560f1e1e7bcf79e0f555555555559e3c3cf1ef7aadeaaaaaaaaaaaaaacc78783de3cf1e1e78f7bd567bdeaaaaaaaaaab3c3cf1e1e78f7bd56f5555555583c7879e3deadeaaaaaacf5555559bc78f07bd797eecf1e1e7aaaaaaab378f3de7bcf01e78f783de3c7bd555555555555555585fbb0f7adcfdd98f0f3de7bcf0f55556f555555558f0f0f7aaad4fdd98f0f3de7bd5bd5555559e67aaaaac01e7bcf7aaaaecfdd9e7aaab079eab7aab378f1ecc7879eaaaaacf37aaac79e6f56f5555555555).1
private def s163 : State := .scan 456076467 890112000 67 3
private def z163 : Certificate := (decode 4096 0xf3de7803c78f78f079eaaaaaaaab287fdd9e3de0f1e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf13fdd81e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaada3fdd8783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab30ff7678f1ef079e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab75fdd9e0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e7bd5555555555555555555555555555555555555555555555eafeec003cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf1e3de0f1e3c7bc79ef0780f3de780f1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c7bc1e3c78f0f3de0f07aaaaaaaac1ef1eaab3c3d5bd55555555555555555555555555555555555555555555797eec79ef3deaabf3f766f1e3c3cf7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1ef55555555555555555555555555555555555555555837fbb3de7803c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef555555555555555555555555555555555555555555555555555557bbfbb3c7bc1e3de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb9fdd8f0f1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01ef5555555555555555555555555555555555d4feecf1e3de0f1ef03c0f3de78f783cf5555555555555556780f03cf79e3de0f3d55555555555556001e7bcf1ef0f5555555556079e3deadeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae4fdd83c3cf5555663c3cf79ef3c00f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaabe1fdd9e3de0f0f1e78f1ef07bcf781eaaaaaaaaaaaaaab03cf1e3de0f79ef1eaaaaaaaaaaab078f1ef07bcf7aaaaaaaaacf1eaaaaaaaaaaaaaaaaacf79e00f1ef07878f3deaaaac0f7aadeaaaaaaab3c7bcf5555555555555555555).1
private def s164 : State := .scan 382118121 749568000 103 3
private def z164 : Certificate := (decode 4096 0x79ef3c003c7bd555720ffbb3c7bc1e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafe3fdd803cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf5555555555555555555555555555555555555555555555555791feec1ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d555555555555555555555555555555555555555555555555555556a1feecf1e3de0f1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf3d55555555555555555555555555555555555555555555576bfbb3c079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab95fdd80079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c787bd55555555555555555555555555555555555555581e78f1ef078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaaaaab3c7bc1e3c78f0f3de3d555583de3d55679edeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf79e00f1ef0781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f55555555555555555555555555555555555555555564bfbb0f3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf9fdd80f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03d555555555555555555555555555555555555ecfeecf1e3de0f1ef03c0f3de78f783c78f1ef1e7bd55555555555555555555559e03c0f3de78f783c78f7aaaaaaaaaaaaaaaab000f3de78f783cf5555555555581e78f1ef0f55555bd5555555555555555555555555678f783c079e3c7bc1ef3de0781e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c7bc1ef3de0781e7bcf1ef078f1ef5555555555555555555555555678f1ef078f781e079ef5555555559e03c0f55555580f6f555555555555555601e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaab3c78f783c7bc0f03d55555559e03deaaac0f7aaaaaaaaaaaaaac1e3c7bc1e3de07bd55556780f5559eaaaaaaaaab3c78f78f555555555555555555555).1
private def s165 : State := .scan 382118121 749568000 73 3
private def z165 : Certificate := (decode 4096 0x7bc7bc1ef3de0781e7bcf1ef078f1e3de1ef3cf5574dfeecf0f0f3de79eaaaaaaeebfdd83c079e3c3cf0f07bc1ef1e78f7aaaaaaaaaaaaaaaac0bfdd9e0078f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaacb3fdd83c3c78f3c7879e1e0f783def5555555555555555555719feec1ef3c780f1e78f0f3c3c1ef0f55555555555555563c1e3c3cf0f07bd55555555559e3c0f0f1eaaaacf07b7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba9fdd8f3de3c79e3c7bc1ef3de00f3cf555877fbb03cf3c1ef07bc79e3c3cf79e07879ef555555555555555555555e97fbb3c7bc1e3c78f01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafe3fdd879e03c783de78f0f1e3cf1e1e78783de0f78f3c787bd555555555555555555555555555555555555ec7fbb3c79ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe8ff760f01e78f01e3c1ef3c7878f1e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf003c1ef3c7878f1e78f0f3c3c1ef07bd5555555555555555555555555807bcf1e1e3c79e3c3cf0f07bc3d555555555555555555555560f79e3c078f3c7879e1e3d5555555555563c1e3c3cf0f7aaaaaaaacf1e07bd59e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab11fdd9e3c3cf7d5555555).1
private def s166 : State := .scan 135590301 257680000 59 4
private def z166 : Certificate := (decode 4096 0xf78f3cf3c7bc1e3c7bd5555555571bfbb01ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaf67f7678f0f3c1e78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaaabdbf767bcf0078f783de3c7bd5555555559e3de1eaaaaaaaaaaaaaaaaaaaaac1e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaab29fdd83de3c79e3c7bc1ef3de0781e7bcf1ef07bd5555555555555555555555555588feecf1e1e78f79e03cf1ef07bc78f3cf555555555555555559ef3c01e3deaab7aaaaaaaaaaaaaaab3c0f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaabbbf7678f0f3c7bcf01e78f783deaaaaaaaaaaab3de781eaaaaaaaaaaaab078f0f3c7bcf01e79eaaaaaaab3de7aaaaaaaab3d555556079e3cf1e3de0f79ef03c0f3de78f783cf555555555555555555555555763fbb07bc1ef1e3cf1e3de0f79ef03c0f3de78f7aaaaaaaaaaaaaaaaaaaaaaaaaab41fdd9e3c3c79ef3c079e3de0f78f1ef55555555555555558f79e03cf1ef07bc78f5555555555555559ef0079e3de3d5555555600f3d56f55555555555555567801e78f783de3c79e3c7bc1ef3def555555555555555555555cdfbb3c7878f3de780f3c7bc7aaaaaaaaaaac7bcf01e78f7aaaaaaaaacf7803deaaab07aaaaaaaaaaaab078f0f1e7bcf01ef55555558f79e0f555559ef3d555555559e3c3cf7aaaaaaaaaab0781ef3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaab0bf7678f0f1e7bcf07aaaaab1ef3c1eaaaab3de7aaaaaaaaaac1e3c3c79ef7aab1ef56f555555678f555556781e3c3cf5555567bd556f5555).1
private def s167 : State := .scan 5016841137 9791840000 79 3
private def z167 : Certificate := (decode 4096 0xf0f3de7bcf01e783cf7aaed7f76f01ef03c0f555555582feecf3de0781eaaaaaaafe7f763c0f783de7bc0f7aaaaaaaaab69fdd9e07bc1ef3de07aaaaaaaaab1ef03cf7bd558f7bd5679edeaaaaaaaaaaaaaaaaaaaaaaaaaaaab93f7678f0f01e079ef3deaaaaaaae97f767bcf00f78f1e78f1ef07bcf781ef5555555555555555c8feecf1ef07878f3c78f783de7bdeaaaaaaaaaaaac0f3c78f783de7bdeaaaaaaaaaab078f1ef07bcf7aaaaaaaaacf1eaaaaaaaaaaaaaaaaab1ef078f783de7bc0f03d5555555555555e4feec00f78f1e78f1ef07bcf781ef55555555555555555f0feecf0f07bc78f3c78f783de7bc0f5555555555555555556f03c78f3c78f783de7bdeaaaaaaaaaaaab0f1e78f1ef07bcf7bd55555555555581e78f1ef07bcf7aaaaaaaaaab078f1ef07bdeaaaaaaab3c0f7bd55bd5555555555555555567bc0078f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaacf1ef07878f3c78f7bd55555556079e3c7bdeaaaaaac1e7aadeaaaaaaaaaaaab0078783de3c79e7aaaaaaaab781e3c79ef55555878f3deaaaac0f7aac7bd5555555559e1e0f3d9eaaaade07bd6f555555555555555555).1
private def s168 : State := .scan 135590301 257680000 37 4
private def z168 : Certificate := (decode 4096 0x7bde78f1e3de0f78f1e78f1ef07bcf78f555555555555555555c0feede3cf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaaab3bf763cf79e03cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaf2fdd9ef0fd555555555e3eec79e3d55663c7bd55663d8f1ef78f3c7879e0f3d55cefeecf79e0078f783de7bc0f03cf79e3deaaaaaaaaaaaaaaaaabc9fdd9e3de0f0f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaac0f3c78f783de7bc0f7aaaaaaaaaaaaaac1e3c7bc1ef3de07bd5555555555559e3c7bc1e3def559ef2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf0fdd8f3de3cf1e1e79e0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaab99fdd9ef3c03de0f78f1e78f1ef07bcf781e079ef55555555555555555555555e0feecf1ef07878f3c78f783de7bdeaaaaaaaaaaaac0f3c78f783def55555555560f1e3def555559e7aaaaaaaaaaaaaaaaaaaaaaaaaacf0f3c7879e7bc78f3c78f783de7bc0f03cf79e3def55555555555555555555555723fbb3de7803c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaab3c7bc1e1e3cf7aaaab03cf7aaac7bd555555555555555555555560f1e1e78f1ef07bc78f3c78f783de7bc0f03d55555555555555555555555fdfbb3de7803c7bc1ef1e3cf3d5555555555678f783def555555555555555555678f0f3c7bcf00f6f5555556f5555555555555563c7d55555).1
private def s169 : State := .power 9261 16000 11 4 4
private def z169 : Certificate := (decode 4096 0x3cf1ef1eaaab8f766783cf1ef07bc78f55555555555adfbb1ef78f3de3cf1e1e787bc1ef1e3cf1e3de7aaaaaaaaaaaaae07f767bcf0078f783de3c79ef5555555555678f783c3c79e7aaaaac0f3cf55560f3d56f5555555555555555555555555566fbb7beafbb78f78f3c3de0f79ef1eaaaaaaada7f761ef1e3cf1e3de0f79ef7aaaaaaaaaaaaae47f7678f0f1ef3c079e3de0f78f1e78f5555555555555555657eec7bcf01e78f783de3c79e3c7bcf5555555555555555555567bc01e78f783de3c79e3c7bcf555555555555555555803c7bc1ef07bd60bfbb03def559cfeecf03def556f5555555555559e1e0f07bdeaaf67f760f7bd5f4feec0f1ef7aaabc9fdd9e3d555555556f01e3c7bdeaaab49fdd81e79eaaac1e7aacf3d5555580f3cf55560f3d5678f55555601e7aacf3d55583cf55bd55555555555555555555555555572fbb1f5555c7bb).1
private def s170 : State := .power 1491021 2688960 29 2 3
private def z170 : Certificate := (decode 4096 0xf3de7aaaac1e7b0f5bd55678f5bd5556f1ef79ef3c079e3de0f78f1e7bd5555555555555555717eecf7bc79e3c3cf79ef7aaaaaaaaabc3f7678f3d5555558f3def1ef1e7bdeaaaaae5f767aab1ecdeaaac3cf7bd5558f3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaadafdd9ef79e3c3cf79ef3c1eaaaaaaaaaab63f7678f3d5555558f7bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaab8bf767bc7879ef3de780f3cf555555555555589fbb379e78f0f3de7bcf0f55555555555d1fbb78f3c7879ef3de7aaaaaaaaaaf0fdd9ef3de3cf1e1ef5555555581fbb3cf78f3cf555557efbb1e1e3cf7aaab78f3d5561ef559bd555555563cf7bc79ef1ef5555566fbb378f78f3de3d555556afbb78f78f3de7aaaaaae5f7678f1ef7aaaac7bd55559ef1e3deaabe7dd9e3deab7aacde1eb1eadeadeaaab).1
private def s171 : State := .scan 1491021 2688960 29 4
private def z171 : Certificate := (decode 4096 0x3e7b1e7bde3cf1e1e7bcf7bd555555555e1fbb3c79eaaaaaacc7bcf79ef3c079e3de0f78f1eaaaaaaaaaaaaaaaafcfdd9879ef3de780f3c7bc1ef7aaaaaaaaaaaaaaab33f7679e78f0f3de7bcf0f55555555555d1fbb37bde3cf1e1e7bcf7aaaaaaaaab43f7667bc79e3c3cf7bd55555555707eecf78f3de3cf3d555555dbeecc78f7bd66f555555563cf7bc7bc79ef55555cbeecf556678f78f3de3deaaaaaad5f766f3c7bc79ef5555562fbb3cf55567bde3cf556cfbb07bd566f559bcf37ab7aaaac0f7bd567bd5563cf7bdbd5558f3de3de3cf7aaaaae5f766f1e3def5557cfbb3d559ef3c7bd556f59bcf7ab7aaab1e7bde3c7bd555b3eecf1ef55bd556678f1ef7aaabe7dd9bde3c7bdeaaab67dd9e3c7aaaac3d663deab7aaacf79e7aacf1eaacf7aaccf67acf7ab7aaab1e7bd9bd5bd55).1
private def s172 : State := .power 64827 112040 23 3 4
private def z172 : Certificate := (decode 4096 0x79e3deba3f763cf78f55581fbb1e1e3deaadef5555555583c7bc79ef7aaaabd7dd878f78f7aaaab17dd8f55559e0f5bd5bd5556078f1ef1ef555562fbb07bd56f5559e3d6f55563deaaab01e7bcf1e7aaaaaab079ef66fbb1e3deab97dd8f3d55556781ef55bd5bd5556f1ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaeafdd9ef3cf1e1e7bcf79e0f55555555555747eecf1e3def555555558f3de7bc79ef1ef555555ebeecf1eaaab0f8beedeb379ef56f555581e7bdcbeedeab7aac78fabeeccf8beecf1ef1ef555562fbb3c7bd56f55583cf559eacde7adeaaac78f7acdeadeaaab).1
private def s173 : State := .scan 64827 112040 23 5
private def z173 : Certificate := (decode 4096 0x1f8f78f1e78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaaacefdd9ef1e1e7bcf79e03cf3d555555555555c9fbb3c78f7bd555555563cf7bde3cf78f7aaaaab37dd9e3d555679bdedeaaab33d983d6678f78f3de3d555556afbb378f1ef1e7aaaaabe7dd9ef5559ef3c7bd556f59bcf7ab7aaab1e7bdeb37ab7aaaac7d580f56f581eb7aac7bd56f5bc79eb7aac79ef66f56f55bd61eac7ab1e7bd5bd563cf37ab7aadeb7955).1
private def s174 : State := .power 1231713 2240800 31 1 3
private def z174 : Certificate := (decode 4096 0x79ef5558f3de79ef1e7bc7bd555557afbb1e7aaab3c7ab7aaaab1e7bdef1e78f0f3de7bd555555555a1fbb3c79ef1e7bd55555bbeec787b7aaaaacde78f55679ef1e7bc7bd555557afbb3de3cf78f3d555555ebeec78f555583d58f7aadeaaaac79ef3de3cf1e1e7bd55555555c1fbb3cf78f3c7879eaaaaaaaabf7dd8f1e7bc7bd555576fbb7bc79ef1e7aaaaaacdf7607bc79ef55555987b7bd6f55555981ef1e7bc7aaaaaad5f763cf55561ef1e7bc7bd555557afbb1ef1e7bc7bd555555abeec78f555583de3cf78f555555abeec7bc79ef1ef5555556afbb78f78f3de3d555555cbeec78f7bd5598f7aaaab07ab0f66f558f3d559eaaaab).1
private def s175 : State := .power 35719677 67224000 31 1 2
private def z175 : Certificate := (decode 4096 0xf3d70fbb79ef781e079ef3c7bdeaaaaaaaaaab45fdd9e1ef1e3cf1e3de0f79ef03c0f3de78f7aaaaaaaaaaaaaaaaaaaaaaaab61fdd8f0f0f3de7bcf01e78f78f55555555555555e9fbb783cf1e1e7bcf79e1eaaaaaaaaaaba3f767879e3c3cf79ef55555555583c787bd55556f55555555555c3eede7bdef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae17f7678f1e78f1ef07bcf7bd555555555557a3fbb31e03cf79ef3c079e3de0f7aaaaaaaaaaaaaaaccfdd9bc78f3c7879ef3de787aaaaaaaaaaab23f763c79e3c3cf79ef7aaaaaaaaaacde3cf1e1e7bcf7bd5555555558f3c7879eaaaaacf1eaaaaaaaaaaaab87dd9e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bd5555555555555555555555555555555555555555555555571bfbb37bdee67f76f07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f555555555555555555555555555555555555ccfeecf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc3d5555555555555555555555555555555c4feecf1ef07bc78f3deaaaaaaaab81fdd8f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555703fbb3cf1ef07bc78f3c78f783de7bc0f3d5555555555555555555555ddfbb1e07879ef3de780f7aaaaaaaaaaae4fddbc7879ef3de780f3cf555555555555589fbb78f0f3de7bcf01e7aaaaaaaaaaaac4fddbcf1e1e7bcf79e0f55555555557c7eecc3de3cf1e1e7bcf7aaaaaaaaab43f766f78f3c7879ef3def5555555555a1fbb3de3cf1e1e7bd5555555661e78f0f7aaaaaab1e78f0f7aaaaaab1e78f0f3d55555560f7ab33cf559ef55555555555560fbb).1
private def s176 : State := .scan 1035870633 1951736800 31 3
private def z176 : Certificate := (decode 4096 0xf3def55c3eede7bdecf3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaca7f763c79ef3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaab0bf76f1e7879e3c3cf79ef3c3d5555555555560f1e1e7bcf7aaaaaaab3d55555555555c3eede7bc1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f55555555555555555555555555555555555555555564bfbb3de3cf1e3de0f79ef03d5555555555555d8feecf78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaac47f761e03cf1ef07bc78f3c78f7bd55555555555555555f5fbb303cf79ef3c079e3de0f7aaaaaaaaaaaaaabb3f761e7bcf79e03cf1ef07bd55555555555555667eecf0f3de7bcf01e78f78f55555555555555e9fbb31e3c79e3c3cf79ef7aaaaaaaaaade3cf1e1e7bcf79eaaaaaaaaaac3cf1e1e7bcf7aaaaaaaaac79e3c3cf79ef7aaaaaaaaab1e78f0f3d555559e3d55555555555570fbb1e7bde3c3cf79ef3c079e7aaaaaaaaaaaaac4fdd9ef1e78f0f3de7bdeaaaaaaaaaf0fdd8f0f1e7bc7aaaaac3cf7bd555bd555559bcf79ef1e78f0f7aaaaaaaac0fdd8f0f1e7bd55587bd56f555559ef3de3cf1e1ef5555555581fbb3cf78f3cf555557efbb07bc79ef1ef555555ebeecc3c79ef5556f1e7aaac3deab7b7aaaaac1e1edeaaac787b7b7aaab1e6f555555).1
private def s177 : State := .power 1231713 2240800 29 1 3
private def z177 : Certificate := (decode 4096 0x3cf79eaae1f763cf3d9eaaaacf3deae1f76f3de1e079ef3c7bc1e7aaaaaaaaaaaaba5fdd9e7bc78f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaaab11fdd8f1e1e7bcf79e03cf1ef07bd55555555555555667eede0f3c7879ef3de787aaaaaaaaaaae8fdd9e1e78f0f3de7bd5555555560f1e1ef555559eaaaaaaaaaaae1f763cf79e79ef1e7bd55557efbb1e1e3deaadef555559e3cf556f555559fb7c79ef79e3c3cf79ef3c1eaaaaaaaaaab63f7679e3c3cf79ef3c3d5555555555747eec3de3cf1e1e7bd55555555c1fbb79ef1e78f0f3d5555555581fbb1e1e3cf7bd5556f1e7bdeaaab0f3deaab1e7aab3d5555566079ef1e7bd55555bbeec787b7bd555560f3de3cf7aaaaab77dd98f0f1ef5566f7b7aaaaac78f3de3cf7aaaaaaedf76f1e7bc79e7aaaaaabb7ddbc79ef1e79eaaaaaaedf763c3dbdeb79eadef67adeaaaab079eaac78f5558f1ef55567aaaaab).1
private def s178 : State := .scan 28329399 53779200 47 3
private def z178 : Certificate := (decode 4096 0xf1e3de3cf1e1e7bcf7aaaaaaaaaae0fdd83de3cf7aaaab3c3deab0f6f5555555563c0f3c7879ef3def55555555591fbb78f3c7879ef3def555555555787eede3cf78f3cf555558f1e7bd555987bd563cf5563cf5bd555555558f1ef78f3c7879ef3deaaaaaaaaad0fdd98f78f3c7879ef55555555707eecde7bc79e3c3cf7bd55555555581fbb07bc79ef5555667bc79e7aaaaacf78f7aab30f7aacc79eaac79bdbd555555558f01e7bdeaaac3dbd55879ef1eaaaac79ef3d55563cf5bd55879ef7aaab31e7bcf55558f559ecf58f56f5555).1
private def s179 : State := .power 28329399 53779200 43 1 2
private def z179 : Certificate := (decode 4096 0x79e3de0f78f1e79eaaaaaaaaae07f763c0f0f3de7bcf01e79eaaaaaaaaaaaae4fdd8f1e1e7bcf79e03deaaaaaaaaaaabe3f761e3cf1e1e7bcf7bd555555555e1fbb3c3cf1e1ef55555560f7ab7aaaaaaaaab01ef1e3cf7aaaaaaae87f7663c1e1e7bcf79e03cf1ef5555555555555a9fbb379e3c3cf79ef3c07bd555555555557c7eec7bc79e3c3cf79ef7aaaaaaaaabc3f763c79e3c3cf79ef55555555566f1e78f0f7aaaaaab1e79eab3deaaaaaaaaaac78f783de3c79ef555555555603fbb78f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555580feec79e3de0f78f1e78f1ef07bcf781e7aaaaaaaaaaaaaaaaaaaaaaacefdd8f0f1e1e7bcf79e0f555555555589fbb78f0f3de7bcf01e79eaaaaaaaaaaaab13f7678f0f3de7bcf01e7aaaaaaaaaaaabe3f7679e3c3cf79ef3c3d5555555555b1fbb79e3c3cf79ef3c1eaaaaaaaaaab63f7679e3c3cf79ef3c0f555555555555d1fbb0f78f3c7879ef3deaaaaaaaaad0fdd9bde3cf1e1e7bcf7bd555555555687eecf78f3c787bd555555661e7bd5563cf1e1ef55555563cf1e1e7aaaaaaac3d99e7aacf7aaaaaaaaaab).1
private def s180 : State := .scan 878211369 1720934400 59 2
private def z180 : Certificate := (decode 4096 0x1e1e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaea3fddbcf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae43fddbde3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabfdfdd98f7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab19fdd9e79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555557e3fbb37bc78f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaad47f767bc78f3c78f783de7bc0f03cf79e3de0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaac47f763cf1ef07bc78f3c78f783de7bc0f03deaaaaaaaaaaaaaaaaaaaaaaabfbf7678f3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaadafdd987bde7bcf01e78f783de3c79ef55555555555555555c5fbb31e7bcf01e78f783def5555555555555bcf79e03cf1ef07bcf555555555555563de780f3c7bc1ef7aaaaaaaaaaaab3de780f3c7bc1ef3d55555555555567bcf01e78f787aaaaaaaaab0079e3deaaaaaacc03dbdbd55555555555555555).1
private def s181 : State := .scan 28329399 53779200 31 3
private def z181 : Certificate := (decode 4096 0x3de3de07acd7f7679e3de0f79ef03deaaaaaaaaaba9fdd83de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaac47f7678f0f0f79e03cf1ef07bc78f3cf5555555555555555797eec7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaaacf1e03cf1ef07bc78f7aaaaaaaaaaaaaacf0078f7aaac1ef55bd555555555555555555572fbb78f78f1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf3d55555555555555555555555555555555555555555555559afeecf7bc7bc1ef3de0781e7bcf1ef078f1e3de3cf783c07bd555555555555555555555555555555555753fbb1e7bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555623fbb3c0f3cf5559dfbb30f1ef3c3d55595fbb379ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaab3de780f3c7bc1ef1e3deaaaaaaaaaaaaab3c01e3deaab7aaaaaaaaaaaaaaaaaaae5f763cbf557cfbb1e67bde7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadd7f767bcf5a4feede3cf1e3de0f79ef03c0f3de78f783c78f1ef1ef555555555555555555555555555555763fbb1e1e7bcf79e03cf1ef07bd5555555555555f9fbb3cf79ef3c079e3de0f7bd55555555555555b9fbb079ef3de780f3c7bc7aaaaaaaaaaaaab33f76f0f3de7bcf01e78f78f55555555555555e9fbb1ef3c7879ef3de783d55555555556c7eec1e78f0f3de7bcf0f55555555555647eecc3cf1e1e7bcf7bd5555555558f3c7879ef3def55555555563cf1e1e7bd55555678f55555555555599f9f5555).1
private def s182 : State := .scan 821552571 1613376000 57 2
private def z182 : Certificate := (decode 4096 0x1ef3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e0f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555573dfeec79e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01ef555555555555555555555555555555555555555555555555555555555555555847fbb3c3c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c787bd55555555555555555555555555555555555555555555555555555cefeecde0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab55fdd8f3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e3d555555555555555555555555555555555555f4feecf1e3de3c79e3c7bc1ef3de0781e7bcf1ef07bd555555555555555555555555557c3fbb30f3c3cf1ef07bc78f3c78f783de7bc0f55555555555555555555557b7eecde079e3de0f78f1e78f1ef07bcf79eaaaaaaaaaaaaaaaaaaaaae6fdd9ef3c079e3de0f78f1e78f1ef3d555555555555555555600f3c7bc1ef1e3cf3d55555555555555980f3c7bc1ef1e3deaaaaaaaaac1ef07bdeaaaaacc7bd55555555555555555555).1
private def s183 : State := .scan 651576177 1239162400 31 3
private def z183 : Certificate := (decode 4096 0x3c7bc78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef555555555555555555555555555555555555555555555555555555555e07fbb3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1ef555555555555555555555555555555555555555555e2feec79e1ef07bd555e0feecc3c03cf3d5555cdfbb37bc079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaabebf767bcf01e78f783de3c79e7aaaaaaaaaaaaaaab01eaacc079e3de0f7bd555555bd555555555555555555abeec79ef3c78f3de780f3c7bc1ef1e3cf3d555555555555555657eec0f3de7bcf01e78f783deaaaaaaaaaaaaaaecfdd9e78f0f3de7bcf01e79eaaaaaaaaaaaab13f763cf3d555555555559bcf3c7bc1ef3de07bd555555555594feecc7879ef3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaaabf3f766f0f3de7bcf01e78f783deaaaaaaaaaaaaaab33f763cf1e1e7bcf79e0f55555555557c7eec3cf1e1e7bcf79e1eaaaaaaaaaaba3f766f1e78f0f3de7bcf55555555558f3c7aaaaaaaaaaab3c78f787bc79e3c3cf79ef555555555687eecf0f3c787bd555555bd555555663c079ef1ef5555583de3d5567bdeaaab378f3def559ef5558f555555555).1
private def s184 : State := .scan 14986252071 28502976000 29 3
private def z184 : Certificate := (decode 4096 0x7bc79ef0fe07fbb3c7879e7bc78f3c78f783de7bc0f03cf79e3de1eaaaaaaaaaaaaaaaaaaaaaaaab91fdd9e783de3c79e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaaaaaaaac87f767803c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaab3c7bc1ef03cf7aaac3dbd555555555555555555555555576fbb78f78f78f3def5556c1feecf03c0f3de78f783c78f7aaaaaaaaaaaaaaab25fdd81e3de0f79ef03c0f3de78f783cf555555555555555555555793fbb3c787803cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaaac6fdd9e03cf1ef07bc78f3c78f783def555555555555555555557d7eecf1e03cf1ef07bc78f3cf55555555555555567803c7bc1ef7aaaaaab07bc1ef555558f555555555555555555556afbb1e3d9bcf3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf1fdd8f1e79ef3de780f3c7bc1ef7aaaaaaaaaaaaaab73f76f0f3de7bcf01e78f783deaaaaaaaaaaaaaab33f760f1e1e7bcf79e03deaaaaaaaaaaabe3f767879e3c3cf79ef7aaaaaaaaab078f0f3deaaaaab3d555555555678f1ef3cf1e1e7bcf79e0f55555555555747eec1ef1e78f0f3de7bd55555555559e1e7bd5560f7ab7aaaaaaaab1e03cf78f7aaaaac1ef7aacf55581ef56f55bd55555555).1
private def s185 : State := .power 1231713 2240800 23 1 3
private def z185 : Certificate := (decode 4096 0x1e3dfb7ddbc7bdeab57dd8f3c78f1ef7aaaaac1e3def55558f1eaaaaaaaab07f563cf3de3cf1e1e78f783de7bc0f03d55555555555f4feecf3cf1e3de0f79ef03c0f55555555555555584feecf007bc1ef1e3cf1e3de0f79ef03d555555555555555555683fbb3c7bc1ef03cf1e3def55555560f1e3def55555bd5555555555555555555555557efbb3bf558f7bc79ef0f3deadd7f7678f0f3c7bc1ef1e3cf1e3de0f79ef03d555555555555555555683fbb3cf3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaab7bf767803c7bc1ef1e3cf1e3def555555555555559e3de0f79eaaaaaaaaaaaaaaaaaaaaaaab37ddbde3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803d555555555555555555555555555555555555555555555555555555555555555761feec79e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb5fdd9e3c3cf783de3c79e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaaaaaaaac87f76f3de0f78f1e78f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaaaaaaaaaab41fdd9ef3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaaaeefdd9e03cf1ef07bc78f3cf5555555555583de0f78f1e79eaaaaaaaaab1ef03c78f5556f3d5555555555555555555555566fbb1fb57ddbeab).1
private def s186 : State := .power 23402547 42687240 29 1 3
private def z186 : Certificate := (decode 4096 0x7bcf1e7aaaaf1f763cf1e3cf55567aaaab3de78f555e3eedef3cf783c78f1ef1e7bc7aaaaaaaaaaaaaeb7f763c783cf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaaaab5bf76f1e78f0f3de7bcf01e78f7aaaaaaaaaaaaad4fdd83c7879ef3de783d5555555555678f0f3d5555555555555578fbb1e3cf5667b3cf3c7879ef3de783d55555555555d1fbb1e3de3cf78f7aaaaab0f3de3deaaaab7aaaaacf1e3c3deab7aaaac7bd5555558f79eab47dd99ef3c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab08ff76783c0f3de78f7bd55555555564bfbb31e1ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaab2bf766f1e7879ef3de780f3c7bd5555555555556a7eec78f0f3de7bcf01ef55555555555627eecdef3c7879ef3de781eaaaaaaaaaaad8fdd8f3c7879ef3de7aaaaaaaab3c07bd559bd55555555555568fbb1e7bcf3de7bcf01e78f783def555555555555556e7eecf1e3c3cf78f7aaaaac1ef7aacf555555566f3de3cf1e1e7bcf7bd555555555e1fbb31e1e3cf78f555559bc79ef3d55567aaaaab3c79eaacc79eaaaaaab).1
private def s187 : State := .scan 538258581 1024493760 31 3
private def z187 : Certificate := (decode 4096 0x1e7bc7bc1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de07bd55555555555555555555555555555555555555555555555555555555555555555555555557c9feecf7bde0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3d55555555555555555555555555555555555555555555555556dbfbb1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafe7f76783c7bd5598feecc3c3c7bc1ef555557f7eecde3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaaab3bf767bc0f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaae6fdd803cf3d55555980f3c7bdeaaaaaaaaaaaaaaaaaaaabd7dd8f3de78f1e03cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaab9bf761ef3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaae2fdd9e7879ef3de780f3c7bc7aaaaaaaaaaaaaaf4fdd83c7879ef3de780f7aaaaaaaaaaaab3c7879eaaaaaaaaaaaaaab379ef03c0f3de7bd5555555568bfbb31e1ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaab2bf766f79ef3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaaabf3f763c7879ef3de780f3c7bd5555555555555c9fbb0f1e1e7bcf79e03deaaaaaaaaaaabe3f766f3cf1e1e7bcf79e07aaaaaaaaaaaae8fdd8f3c7879ef3def555555559e03deaacdeaaaaaaaaaaab3c78f783cf1e1e7bcf79e1eaaaaaaaaaaba3f767879e3c3cf79ef55555555583c787bd55556f55555555663c079ef1e7bd5555560f78f7aaab3cf6f55559bc79ef1ef55563deb37bdbd5558f555555555).1
private def s188 : State := .scan 444648393 811169600 29 4
private def z188 : Certificate := (decode 4096 0x79ef3c78f78f3def5555555578fbb1e787d8fdd8f0f1ef5561ef55bd555560f0f6f7aaaac7bd5555559ef3c78f78f3d5555555e3eecf78f3de780f1e0f79ef5555555555555b47fbb3def3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade7f763c79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaaf2fddbc79e1e7bcf79e03cf1ef5555555555555a9fbb3cf3c7879ef3de783d55555555556c7eec1e3c3cf79ef7aaaaaaaacf3d5555555555568fbb1e3cf1e7aaaacc78f3d5559ef78f3c7879ef3deaaaaaaaaad0fdd8f1ef1e7bc7aaaaade3cf7bd5558f7b7aaaaaab07ab1e3def5555bd555561e7879ef5607eec787b7aaaab079eaadeaaaac78f3c79eaaab31e3cf555678f3de3cf7aaaaab77dd8f1ef6f555560f563cf556f555560f1eb7aacc03deab7ab7acdef65555).1
private def s189 : State := .scan 10226913039 19468070400 31 3
private def z189 : Certificate := (decode 4096 0x1efdbeecf78f3de78f1e3de3cf783c079ef3deaaaaaaaaaaaaaaaaaf77f761ef03c0f3de78f783c78f1ef1e7bc1e0f5555555555555555555555555570bfbb3c787878f783de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaaaaaafefdd8f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaabbbf76780f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaae6fdd9e00f1ef07bc78f3deaaaaaaaaaac1ef07bc78f3deaaaaaaaaac7bc0f6f555555555555555555555557afbb1e3cf1e7aaaacc78f3d5559e3de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f5555555555555555555555555555555555559cfeec78f3de780f3c7bc1ef1e3cf3d5555555555555555e5fbb79ef3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaaac2fdd8f3c3cf79ef3c079e3deaaaaaaaaaaaab53f7679e78f0f3de7bcf07aaaaaaaaaaad8fdd83c7879ef3def555555559e7aaaaaaaaaaac1eac78f7bc7879ef3de780f3cf555555555555589fbb1e3cf1e1e7bcf7bd55555555647eecf0f3c7879ef555555560f7ab7aaaaaaaab1e3de3cf78f3deaaaaab07bc7bd5559e7b7aaaade0f78f5559ef7aaab3d55555555).1
private def s190 : State := .power 64827 112040 19 3 4
private def z190 : Certificate := (decode 4096 0x1e78f3cf78f5557efbb79ef1e7bc7aaaaabd7dd8f3c78f1ef1e79ef6c7eec3dbd55555555583c79ec0f7ab23f76787bd563deaaaaaaaac780f3de3deaaaab07bc7aaacf3dbd555607bdeab3def55567aaaaaaaaaab1ef3de78f1ef0f679ef6c7eec3dbd5555555555a3eec79e1ef1e7bd555a1fbb1e1e3cf78f55555879ef7aaab0f6f55555560f1ef7aaaadeaaaab0f3c0f3de3cf7aaaaab77dd8f0f6f555560f3d55bd55558f7aaaaacf1ef1e7bcf5556efbb1e78f1e3de3d55555678f1e0f6f559eaaaaaaaaaac7bd9e7bc79e3c3cf3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd555555555555555555555555555753fbb3cf1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaec7f7678078f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555580feecf1ef07bc0f3c78f7bd55555583cf55bd5555555555555555555555557efbb3f558faab).1
private def s191 : State := .power 64827 112040 19 1 4
private def z191 : Certificate := (decode 4096 0x5fcf1ef1ef56efbb1e78f1e3de3cf55555559e3c79edeaaaaaaaaab31e7bc79e3c3cf0f03cf79e3def555555555b2feecf0f79ef03c0f3de78f7aaaaaaaaaaaaab39fdd9e03cf1ef07bc0f3c78f783de7bc0f555555555555560f1e3de0f79ef1eaaaaaaaaaacf1eaaaaaaaaaaaaaaaaaaaaaaaaab83f7673faac1fc3cf1e3d559eaaab1e3deb379e3c7bdeaaaab7aaab1e7bde78f0f3de7bcf07aaaaaaaaaaad8fdd9e7bc79e3c3cf7aaaaaaaab83f763c3c79ef7aaaadef5555566f3c79eaaacf1e7bc79ef555556efbb78f3de3cf3d555555dbeec7878f7aab7bd6f37aaaaacf1e7aab1e3d556f555563cf79e3deab7ab7acdeaaaaab5f87ef8f3de7adeab33c7acf7ab7acdeaaaaab).1
private def s192 : State := .scan 580785093 1100680960 37 3
private def z192 : Certificate := (decode 4096 0x7bd599ef7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadb7f767bcf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab09fdd8f1e78f783de3c79e3c7bc1ef3de07bd55555555555555555555559dfbb307bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaaac2fddbcf79ef3c079e3de0f78f1eaaaaaaaaaaaaaaaafcfdd8f3de7bcf01e78f783def555555555555556e7eecc7879e3c3cf79ef3c1eaaaaaaaaaaae8fdd9879e3c3cf79ef7aaaaaaaaab31e78f0f3def55555560f0f7aaaacc7aaaaaaaaaaaaacf7bcf1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaac27f7678f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaaacefdd8f1e78f0f3de7bcf01ef555555555555f1fbb78f3c3cf1e1ef55555560f7ab7aaaaaaaaaacde78f1ef1e7879ef55587b7aaaaaaaaab3def3c079e3de0f78f1e79eaaaaaaaaaaaaaaab2bf76f3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaab4bf763c7879ef3de780f3cf555555555555727eecc3c79e3c3cf79ef7aaaaaaaaabc3f76f78f3c7879ef3def5555555555a1fbb3de3cf1e1e7bcf7aaaaaaaaab43f7663c78f3deaaacc3deab1e7aab1ef6f555555555678f079ef1e78f0f7aaaaaaaabf7ddbc79e7b7aaaaaaac783cf78f3deaaaabf7dd9bc78f7acdef6f555555581ef7aab31ef555555).1
private def s193 : State := .scan 543315087 1031888400 37 3
private def z193 : Certificate := (decode 4096 0x3def1f766f7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555575dfeecf1e1e78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaadefdd9bc079e3de0f78f1e78f1ef07bcf7aaaaaaaaaaaaaaaaaaaaac6fdd8f079ef3de780f3c7bc1ef55555555555555767eecde3cf1e1e7bcf79e03deaaaaaaaaaaaac1e1e7bcf79e0f5555555555980f3de7bdeaaaaacc3cf7aaaaaaaaaaaaaaabc7dd9ef3cf57bbfbb3c78f0f3de7bcf01e78f783def555555555555555d9fbb1e7879e3c3cf79ef7aaaaaaaaab078f0f3de7bd55555559eaaaaaaaaaacde7bc1ef1e3cf1e3de0f79ef03c0f3de7bd55555555555555555555555643fbb31e0f0f3de7bcf01e78f7aaaaaaaaaaaaad4fdd9bcf1e1e7bcf79e03cf5555555555557c7eec78f1e78f0f3de7bd5555555559bc79e3c3cf55555558f3cf558f66f5555555555678f1ef1e7879ef55587b7aaaaaaaab31e03cf78f55556f59bcf5bd555555).1
private def s194 : State := .scan 15756137523 29959159880 31 3
private def z194 : Certificate := (decode 4096 0x3de3de3cf3cf781e079ef3c7bc1e3c7bd555555555555555557f3fbb079e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaafc7f7678f0f3c780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb3c780f3c7bc1ef1e3cf3d555555555555555803cf1ef07bc78f3deaaaaaaaaaaaaab0078f783deaaaaab07bc7aaab0f6f7aaaaaaaaaaaaaaaaaaaaaae5f763de78f1e1ef1e3cf1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaaaaaaad87f76f78f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555580feec79ef0f0f3de7bcf01e78f78f55555555555555e9fbb3c7879e3deadeaaaaaaaaaaaaaaac9f763d9bcf3c79e3c7bc1ef3de0781e7bcf1ef078f1ef555555555555555555555555555663fbb1e3c79ef3de780f3c7bc1ef7aaaaaaaaaaaaaaaecfddbde1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f763cf0f3c7879ef3def55555555560f1e1e7bd5555567aaaaaaaaaacf1e3de79e3c3cf79ef3c3d5555555555747eec79e1e7bd5561edeaaaaaaaac780f3de3deaaaab1e7aaacf6f55555555).1
private def s195 : State := .scan 18735003 34396280 29 4
private def z195 : Certificate := (decode 4096 0x7bdcbeec3cf1eaac9f7678f1e7aaab7aaaaefd9f97dd99e3de3c1ef07bdeaaaab69fdd9bc79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555555b8feec7bde0f78f1e78f1ef07bcf781e079ef3c7bd5555555555555555555555555783fbb0f1ef07bc78f3deaaaaaaaaabfbf76600f3c7bc1ef1e3deaaaaaaaaaaab9bf7661e3cf79e03cf1ef1eaaaaaaaaaab379ef3c079e3de0f78f1ef55555555555555567bcf01e78f783deaaaaaaaaaac01e79eaaaaacc079e7aadeaaaaaaaaaaaaaaaaaaac5f761faac3cf1e3d55bd5558f3de78f1ef1e7bc1e3c3cf79ef7aaaaaaaacf3d5555555555558f66f3c78f78f3c3cf7aaac3dbd555555555bd5558fab079edeab33def0f3de7bcf01e78f78f55555555555555e9fbb3cf3c7879ef3de787aaaaaaaaaaae8fdd8f0f1e7bc7bd55555879ef1ef55555bd555559bcf1e3c3cf7bd555bd555567bcf78f3c7879ef7aaaaaaaaab03f763def1e7bc7bd555559beecc3c79ef7aaaade3cf79eaaaac3cf7aaac79ef7aaab7aaaaacf1e1ecdef6f55558f37aaaab3de7bde3cf78f7aaaaab37dd8f0f6f5555678f56f559bcf1eac7bd56f56f5555).1
private def s196 : State := .scan 430905069 825510720 43 3
private def z196 : Certificate := (decode 4096 0x1e78f78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef555555555555555555555555555555555555555555555555555555555e07fbb1e1e3def55594feecde78f3c78f783de7bc0f03cf79e3de0f1e3c7bc7bd555555555555555555555555555555663fbb1e7bc1ef1e3cf1e3de0f79ef03c0f3de7bd555555555555555555555555683fbb1e78f783de3c79ef55555555556f7eecc00f3c7bc1ef7aaaaaaaaab1bf7661e3cf79e03cf1ef55555555566f3de780f3c7bc1ef1e3d5555555555555567bcf01e78f783deaaaaaaaaaac01ef5555980f7b7aaaaaaaaaaaaaaaaaaab17dd9e3c7bc79e79e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaab7bf761e03cf1ef07bc78f3c78f7bd55555555555555555f5fbb3c7879e3de780f3cf555555559e3c07bd555567aaaaaaaaaaaaaaaab31e0f3de780f3c7bc1ef1e3cf3d5555555555555555697eec79e3c7879ef3de780f7aaaaaaaaaaaaf8fdd83c7879ef3de787aaaaaaaaaab3cf55555559bc78f3c7879ef3de783d55555555556c7eecde79e3c3cf79ef3c1eaaaaaaaaaaae8fdd8f3c7879ef3def5555555583c3cf7aaaaacc07bd559bd55555558f03cf1e1ef55555560f7ab7aab378f3d67bd5563cf5bd555555555).1
private def s197 : State := .scan 430905069 825510720 31 3
private def z197 : Certificate := (decode 4096 0x7bc3cf7bde0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabcc7fdd9ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf9bfdd9e03cf01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac23fdd9e3de0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad57f7601e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f55555555555555555555555555555555555555555564bfbb07bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79ef555555555555555555555555555555555555555582feecf1e3de0f1ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaacf01e079ef3c7bc1e3c78f78f3def5555555555555555555556001e7bcf1ef078f1ef55555555555556079ef3c783d56f555555555555555555555555555555555555557a7eec7bc79ef1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd55555555555555555555555555555555555555555555555555555555781feecf1e1e7bdef1e3cf1e3de0f79ef03c0f3de78f783cf55555555555555555555555555723fbb3def07bc78f3c78f783de7bc0f03cf79e3def5555555555555555555555555590feec7d07f76603cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaacf1ef07878f3cf5555581e7bd5561edeaaaaaaaaaaaaaaaaaaaaaaaaabb7dd9e3de3cf3c0f3deaaaac57f761e3de0f79ef03c0f555555555555753fbb3c7879e01e78f783de3c79e3c7bc1ef3deaaaaaaaaaaaaaaaaaaaab1bf7678f01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaaacf0078f783def555555678f7bd555555555555555555555abeecdf555).1
private def s198 : State := .scan 355965057 687925600 61 3
private def z198 : Certificate := (decode 4096 0x3cf78f3c7879e1e78f783de3c7aaaaaaaaaacefdd9e03cf1ef07bdeaaaaaaaab9bf767803c7bc1ef5555559e3d55555555555555555563cf7bde78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e7878f5555555555555555555555555555555555555555555555586feec783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f5555555555555555555555555555555555555acfeecf1e60f3d603fbb30f7aeefdd983deabdbf760f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaaad6fdd81eae6fdd9bde03cf1ef07bc78f3c78f783def555555555555555555557d7eec0f55980f3c7bc1ef1e3deaaaaaaaaacf1ef07bc78f555555558783def555581ef55587aaaaaaaaaaaaaaaaaaaaab1e0f1ef55663fbb03de0f7bd5555703fbb3c7879e3de780f3c7bd55555555678f01e78f7aaaaaaab3c03d9eaaaaaaaaaaaaaab3079e3de0f7bd555555bdfbb3c7879e3de780f3c7bd55555555678f01e79eaaaaaacf03d55555555555563c79e3de0f78f1e78f1ef07bcf781ef5555555555555555555555677eecf0f79e03cf3d555555657eecc0f79ef3c1eaaaaaacc79ef3c1eaaaaacc7bcf0f555567bcf01e78f783deaaaaaaaaaaab1ef59bcf01e78f7aaaaaaab3c0f55555555555558f3c3cf79ef3c07bd55555557e7eecc0f79ef3c1eaaaaaacc79ef3c3d5555663def559ef3c079e7aaaaaaaac7bd66f3c1eaaacf555555556780f3c7bcf0f5555679edeaaaaacc0f1ef56f5598f7acdef55555555555).1
private def s199 : State := .scan 355965057 687925600 47 3
private def z199 : Certificate := (decode 4096 0x3de78f0f3de7bcf01e78f780f7ae27f76f03cf7aaac1ef56f5555555555555555555556c7eec79e3c3cf79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c783d555555555555555555555555555555555555555555555555555555555556a1feecf783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7bd55555555555555555555555555555555555555555555555555563bfbb3c0787bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf67f7678f783de079e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaac1e3c7bc1ef3de0781e7bcf1ef0f555555555555555555555678f1ef078f781ef555559e03d5567aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac8fdd8f79ef1e78f0f3de79e79eab09fdd9e00f783de3c79ef55555555683fbb3c7bc1ef7aaaaaaaaaaaaaaaaaaaaab03f7661e3cf78f3c7879e1ef07bc78f3deaaaaaaaab81fdd9e3cf1ef07bc78f555555555777eecf0078f783deaaaaab07bc1ef555558783deaaac3d5bd55555555555555555555bc1ef3de0f01e7bcf01e7bd55555555555555555d4bfeec79ef78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaff7f763c3c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba5fdd9e3c3c3dc0feecde78f783de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaaaaaafefdd9ef0f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaabdbf7607ab9bf76603cf1ef07bc78f3cf555555555559e3de1eaaaaaaaaaaaaaaaaaaaaab7d555).1
private def s200 : State := .scan 15306497451 30268726400 127 2
private def z200 : Certificate := (decode 4096 0xf1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01ef5555555555555555555555555555555555555555555555555555555555555557e1feecf78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad83fdd8f3c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef555555555555555555555555555555555555555555555555555557bbfbb3c1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafb7f7600f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e7bd5555555555555555555555555555555555555555555555eafeede01e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c787bd5555555555555555555555555555555555555555592feec3cf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf9fdd9e1e0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab99fdd8f03de7bc0f03cf79e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f3de0781e7bcf1ef078f1e3de3cf78f55555555555555555555555563de0781e7bcf1ef078f1e3de3cf78f5555555555555555555555559e03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaac003cf79e3de0f1e3deaaaaaaaaaaaaac03de78f783cf555555559e3c7bc1e7aaaaaab3c3c3d5583d56f55555555555555555555555555555).1
private def s201 : State := .power 18735003 34396280 19 1 3
private def z201 : Certificate := (decode 4096 0xf1e7bcf1e0f79eab83f763cf7aafdf763cf5555555557deec79ef01e78f783de3c79e3c7bc1ef3de07bd5555555555555555555555558dfbb3c78f79e7bc79e3c3cf0f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaab69fdd9e1e78f1ef07bcf781e079ef3c7bc3d5555555555555555555555b8feecf01e78f783de079e3c7bdeaaaaaac1e7aadeaaaaaaaaaaaaaaaaaaaaaaaabf7dd8f3c01ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaab59fdd9e3c3cf03cf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaaaab5bf7679e03cf1ef07bc78f3c78f7bd55555555555555555f5fbb3c079e3def5555555555555555583c7879e7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaacafdd9e3c079e3de0f78f1e7bd555555555555556783d5555555555678f0f3c78f07aaab7aadeaaaaaaaaaaaaaaaaabef76f78f3c3c1ef07bc79e3c3cf79e07879e3d5555555555555555555555555785feec79e7bcf01e78f783de3c79eaaaaaaaaaaaaaaaf2fdd9bc79ef3de780f3c7bc1ef1e3cf3d5555555555555555555d9fbb7879ef78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef55555555555555555555555555555555555555555555555555555556e8ffbb3de7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac9bfdd9e01faaaaaaaaabd3f767d5555d7bb).1
private def s202 : State := .power 64827 112040 17 2 4
private def z202 : Certificate := (decode 4096 0x7bdef1e7bc3cf5747eec7878f3de3d555561e7bc7aaaab1e787bd56f5555555555575eecf1ef1e3cf78f3d55556efbb3c78f78f3de3cf555555558beecf1e3c3cf1ef5d1fbb0f6f555558f3c1edeab7aaaaaaaaaaaaac7bcf1ef1e7bc79e7aaaaaaaaac5f763def3c78f78f3de1ef627eecf555555555578fbb3c78f1e78f0f7aaaac4fdd8f3c3cf7aaac1ef56f555555555678f1e7b7aaaaaaaab78f3de78f07bcf7aab0bf76f1e7bc1ef567aaaaaaaaaaab3c1ef5e5fbb1e1e3cf1e1ef555555787eede3cf0f7aac3dbd55555555583c7bc79e7b7aaaaaaac78f555555583c1ef1e78f0f3deaaaaaaaae0fdd8f0f1e7bdeaaab0f3deaab7aaaaac1e3def5555bd55678f7ab7aaaaaaacefcf1ef0fc1fbb3c3dead5f7678f1e7b7aaaaaaaaaac7bdef3c079e3de0f78f1e78f1ef07bcf780f6f55555555555555555555555555657eec79ef1e78f0f3c1e079ef3c7bc1e7aaaaaaaaaaaaba5fdd9e0f79ef03c0f3de78f783cf555555555555555557b3fbb3c03de3c79e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaaaaab91fdd9e3de0f0f1e78f1ef07bcf781ef5555555555555556079e3c7bc1ef3de07aaaaaaaaaaaaab078f1ef07bcf78f5555555555678f55555555555555555555555555c1fbb3de3de3cf079ef3c7bc1e3c78f78f3def55555555555555555eafeec79e3c3cf01e78f783de3c79e3c7bc1ef3def555555555555555555555cdfbb3c780f3c7bc1ef1e3cf1e3def55555555555555555567803c7bc1ef1e3d55555555678f7bd555555555555555555555abeecf31e3de3cf3c3cf79ef3c079e3de3d55555555555557a7eec79e3c3cf55555555558f3c3cf556f55555555555558f3cf1ef07bc78f3c78f783def55555555555555555777eeccfd563eaab).1
private def s203 : State := .scan 471097809 902146080 47 3
private def z203 : Certificate := (decode 4096 0x3c78f3de07bd555582feede01ef1e3cf1e3de0f79ef03d55555555555555555d0feecf079e3de0f78f1e78f1ef07bcf7bd55555555555555555557b7eec3de780f3c7bc1ef1e3cf3d555555555555555657eecf1e1e3cf79e03cf3d55555555bcf1e0f555607aadeaaaaaaaaaaaaaaaab1e0f79ef7aaaee7f766f1e3de0f78f1e78f1ef07bcf781e079ef555555555555555555555555c0feec1e78f783de3c79e7aaaaaaaaaaaacefdd9bc079e3de0f78f1e78f1ef07bcf7aaaaaaaaaaaaaaaaaaaaac6fdd8f79ef3c079e3de0f78f1e7bd5555555555555555a5fbb1e7bcf79e03cf1ef07bd5555555555555f9fbb301e7bcf79e03cf1ef1eaaaaaaaaaaaaab30f1e7bcf01ef55555559bcf79e1eaab7aaaaaaaaaaaaaaaac78783c3cf79ef3c079e3deaaaaaaaaaaaab53f7679e78f0f3de7bcf07aaaaaaaaaaad8fdd83c7879ef3def555555559e7aaaaaaade3c7879ef3de780f3cf555555555555727eec3c7879ef3de780f7aaaaaaaaaaaaf8fdd9bcf3c7879ef3de783d55555555555d1fbb1e78f0f3de7bdeaaaaaaab07879ef3deaaaaaacc07bd559bd55555556f1e3c79e3c3cf79ef555555555661e78f0f3deaaaaaaac79e3c3cf55555558f3cf558f66f55556079ef55583deadeaacc1edeab1e7acf7aaac7bd55555555).1
private def s204 : State := .scan 10955763 20503320 41 4
private def z204 : Certificate := (decode 4096 0x3def1ef1e78f781e07aaaaaaac17f761e78f1ef07bcf781ef555555555555613fbb3c7878f01e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaaaaabebf76f3c780f3c7bc1ef1e3cf3d555555555555555803cf1ef07bc78f3deaaaaaaaaaaaaab0078f783deaaaaab07bc7aaab0f6f55555555555555555555572fbb3c78f783c7bc1ef3de0781eaaaaaaaaaaaab29fdd9e07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaae87f76079e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaab3bf7678f0f3de78f01e78f7aaaaaaab3c0f555555555555555555563c3c1ef3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaab0bf7679e1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f760f1e1e7bcf79e03deaaaaaaaaaaaacf3d5555556f07879e3c3cf79ef3c3d5555555555560f1e1e7bcf7aaaaaaab3d5556781e3c3deaaaab7aadeaaaaaaaacde78f1ef07879e3c3cf79ef55555555583c787bd55556f5556781ef56f55bd555555567d678f0f03cf1e1e7bcf79e1eaaaaaaaaaaac8fdd9e1e78f0f3de7bd5555555560f1e1ef55555bd55555bc1e1e7bd5561edeaaacf1eb7aaaaaaac78781e78f0f3de7bdeaaaaaaaab23f767879e3c3cf7aaaaaaab07bd5bd555559bc78f1e7bd5559bc79eaac79eb3d555607bd567ab379eb7aaaaaaac7879eade3d56f55555).1
private def s205 : State := .scan 405363231 779126160 47 3
private def z205 : Certificate := (decode 4096 0x1ef1ef1ef1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabfdfdd9ef1ef3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac27f760f1ef555e8feecc1ef07bdeaaaad07f7661e00f3c7bd55555637eecde7bcf01e78f783de3c79e7aaaaaaaaaaaaaaab3c079e3de0f7aaaaaacf1eaaaaaaaaaaaaaaaaaaaab97dd8f0f0f3c7bc1ef1e3cf1e3def55555555555555bdfbb3de0f79ef3c079e3de0f78f1e7bd5555555555555555585fbb3c7878f3de783d55555bcf3d9eaaaaaaaaaaaaade3c79e3de0f78f1e78f1ef07bcf781ef5555555555555555555555677eec01e78f783de3c79ef5555555555555637eecde3de7bcf79e03cf1ef07bc78f55555555555555557e7eec1e7bcf79e03cf1ef07bd55555555555555d9fbb301e7bcf79e03cf1ef555555555555661e3cf79e0f5555566f3def6f5555555555555bc783cf79ef3c079e3de0f7bd55555555555555767eecc1e7bcf79e03cf1ef1eaaaaaaaaaaaaaccfdd98f3c7879ef3de780f7aaaaaaaaaaaab07879ef3de783d5555555556603cf79ef7aaaaab303deaccf7aaaaaaaaac783c7879ef3de783d5555555555679eaaab303c7879ef3def55555555bd5663c1e1ef555598f55679bd555555555).1
private def s206 : State := .scan 405363231 779126160 41 3
private def z206 : Certificate := (decode 4096 0xf79ef1e78f0f1ef3de07aaaaade7f76f3c3c7bc1ef3de3d55555555793fbb0f3c78f783de7bdeaaaaaaaaabf1fdd80783de3c79e3c7bc1ef7aaaaaaaaaaaaaac87f761ef07bc78f3c78f7bd55555555555683fbb0f07bc78f3c78f7bd55555555555bc0f1e3cf3d55555878f3cf5555581e79eaaac79e7aaaaaaaaaaaaaaaaaaaaaaaaaac0fdd9bc79ef1e78f0f3de781ef1e3cf1e3de0f79ef55555555555555743fbb3c01e3de0f78f1e78f1ef7aaaaaaaaaaaaaacf1ef07878f3deaaaac0f3deaab07bd5bd5555555555555555555555555bbeede3c1ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabfeff767bc7bde0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3d55555555555555555555555555555555555555555555555556dbfbb3c7878f63de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaaaf87f76f33def1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaab01fdd9ef3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaadefdd80f3c7bc1ef1e3cf1e3def555555555555559e3de0f78f1e78f1ef7aaaaaaaaaaaaac3c1ef1e3cf3d55555555bc0f1e3cf7aaaaac3c7bd55581eadeaaaaaaaaaaaaaaaaaaaaaaaaedf767d5).1
private def s207 : State := .scan 339628653 656106240 67 3
private def z207 : Certificate := (decode 4096 0x3cf1ef5c4feecf3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafc7f763def07bc78f3c78f783de7bc0f03cf79e3def55555555555555555555555555783fbb0f1ef07bd55555fdfbb30079e3de3d555555737eecc0f79e03cf3d5555555e5fbb31e7bcf01ef5555555bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaab1ef3c1eaaaab33de780f3c7bc1ef7aaaaaaaaaaacf01e78f783deaaaaaaaaac079e7aacf555555555555555581ef1e3cf7aaaaaaf87f761e78f783de3c7aaaaaaaaadefdd9e3c3c79ef3c079e3de3d55555555556f3c780f3c7bd5555555803cf1ef555555607aaaaaaaaaaaaab300f3c7bc1ef7aaaaaaaaf6fdd9e3c3cf79e3c079e3deaaaaaaacf07aaaaaaaaaaaab1e0f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaaad6fdd8f01e78f78f55555555f5fbb30f3de780f3c7bd55555555697eecc0f79ef3c07bd5555555663cf79e0f555556f3de780f3c7bc7aaaaaaaaaaac7bcf07aaaaaccf79e03cf3d5555559e03deaaab07aaaaaaaaaaaab1e3de7bcf01e78f7aaaaaaaaab8bf766079ef3de780f3cf5555555555767eecc0f79ef3c1eaaaaaacc79ef3c3d55556f3de780f7aaaaaaac7bcf0f5555667bcf07aaab3c3d56f55555555583c3c79ef3c1eaaaaade79ecf55555556603c79ef7aab79ef7aaaaab303d66f55555555).1
private def s208 : State := .scan 339628653 656106240 47 3
private def z208 : Certificate := (decode 4096 0x79e78f0f3de7bcf01e783de4feede03c79e7aaaacc7f761e3cf7aaaab03cf7aaac1ef567aaaaaaaaaaaaaaaaaaaaaaba3f76f1e78f0f3de7bde7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadd7f76780f78f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaea7f7678f783c3c79e3c7bc1ef3de0781e7bcf1ef07bd555555555555555555555555581e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaac1e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaacf1e3de0f1ef1eaab3cf6f55555555555555555555555555555555e1fbb1e1e3cf78f3c787878f783de3c79ef5555555555fdfbb79e079e3de0f78f1ef555555555556b7eec01e78f783de3c7aaaaaaaaaaaab0078f783def55555560f783deaaaab0f07bd555bc3d5555555555555555555556f1e3c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bd555555555555555555555555555555555555555555555555555555555555555555555555689feecf78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7bd555555555555555555555555555555555555555555555555565bfbb1e7bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c3d55555555555555555555555555555555555555773fbb3c3d9878f3cf55bdfbb379ef01e78f783de3c79e3c7bc1ef3deaaaaaaaaaaaaaaaaaaaab1bf76780f3c7bc1ef1e3cf7aaaaaaaaaab3c7bc3d5555555555555555555556f1f55555).1
private def s209 : State := .scan 14604032079 28868674560 113 2
private def z209 : Certificate := (decode 4096 0x3de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1ef5555555555555555555555555555555555555555555555555555555555555555555555555555769feec079e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781ef5555555555555555555555555555555555555555555555555555555c07fbb3c3c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c787bd55555555555555555555555555555555555555555555555555555cefeec7bde78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac37f76f001e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c787bd5555555555555555555555555555555555555555578bfbb3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1ef55555555555555555555555555555555555555555c2feec0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c7bd5555555555555555555555555555555555555673fbb0f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab19fdd9e07bc1ef3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac7bc0f3de0781e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaaaaaaab1ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaacf01e079ef3c7bc1e3c7bd555555555555555580079ef3c7bc1ef55555555556078f3c7bdeaaab1e3deaab3cf5555555555555555555555555555555).1
private def s210 : State := .scan 12566260161 24932037120 227 2
private def z210 : Certificate := (decode 4096 0x3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae43fdd8f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f3d55555555555555555555555555555555555555555555555555555555555887fbb3c1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd555555555555555555555555555555555555555555555555555555555701feec3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac03fdd83c0f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7bd55555555555555555555555555555555555555555555555581ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f555555555555555555555555555555555555555555558f0f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bd555555555555555555555555555555555555555583de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef5555555555555555555555555555555555558f0780f3de780f1e0f79e3c3c78f3c7879e1e3d55555555555555555555555555555555581e03cf79e03c783de78f0f1e3cf1e1e7878f55555555555555555555555555555555583c079e3c078f07bcf1e1e3c7bd5555555555555555600f1e0f79e3c3c7aaaaaaaaaaaaaac00f07bcf1e1ef55555555563c0f3deab78f6f55555555555555555555555555555555).1
private def s211 : State := .scan 339628653 656106240 37 3
private def z211 : Certificate := (decode 4096 0x79e78f780f0f3c3d55555af3feec0f0f1e3cf0f1e787aaaaaaaaaaaaaab467fdd81e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab347fdd801e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf81ff76781e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaeebfdd8f781e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3cf55555555555555555555555555555555555555555555555555555555555555555555555555555555699feecf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafd3fdd9e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de07bd55555555555555555555555555555555555555555555555555555555555555555555555555b27fbb00f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1ef555555555555555555555555555555555555555555555555555555555555555555557d1feec0f5faaaaaaaaaaaaaaaaaaaaaaaaabbbf767bde7bcf01e78f783de3c79ef55555555555555555c5fbb37879ef3de780f3c7bc1ef1e3cf3d5555555555555555555667eecf0f3cf078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf78f5555555555555555555555555555555555555555555555555555555555555555555555557e0ffbb79ef0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555a17fbb1faaaaaab53f767d55).1
private def s212 : State := .scan 317717127 615099600 59 3
private def z212 : Certificate := (decode 4096 0xf3de3cf1e1e7bcf0f3deaadc7f767801ef07bc78f5555555703fbb3c7bc1ef7aaaaaaaaaaaaaaaaaaaaaafdf766f1e7bc3c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7bd555555555555555555555555555555555555555555555555555cefeec79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd55555555555555555555555555555555555555560bfbb3c787879eafefdd9bcf781e78f783de3c79e3c7bc1ef3def555555555555555555555cdfbb3c079e3de0f78f1e7bd55555555559e3de0f7bd5555555555555555555558f1e78f0f3de78f01e78f78f5555555559e00f3d56f5555555555555566f1e3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadc7f761ef588feecc3c7bd5603fbb30f0f01ef55556d7eecde7bcf01e78f783de3c79e7aaaaaaaaaaaaaaab3c079e3de0f7aaaaaacf5555555555555563c3c7bc7aaaafefdd9803cf1ef55555737eecc3c79ef3c1eaaaaacde7bcf01e78f783deaaaaaaaaaacf01e79eab7aaaaaaaaaaaab07879ef3c780f7aaaaacf07aaaaaaaaaacc079ef3c787aaacf5555559878f3def5566f55555555555).1
private def s213 : State := .scan 317717127 615099600 43 3
private def z213 : Certificate := (decode 4096 0x1e7bcf01e78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1ef5555555555555555555555555555555555555555555555555555b23feecf1ef0783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae53fdd83c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab38ff761e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab88ff7678f1ef079e78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8dfdd9e3cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1ef5555555555555555555555555555555555555555555555576bfbb000f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f3c78f783c78f1ef1e7bc1e03cf79e03c783de7bd55555555555555555555555555555559e3c0f1e3c7bc79ef0780f3de780f1ef55555555555555555555555560f1e3c7879ef0780f7aaaaaaaaab07bc1e0f5555556787ab7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf2fdd9e1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaaaccfdd98f1f5555).1
private def s214 : State := .scan 11755533699 23373784800 277 2
private def z214 : Certificate := (decode 4096 0xf0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781ef55555555555555555555555555555555555555555555555dd7fbb3c7bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de07bd55555555555555555555555555555555555555555555555555755feec1e03cf0f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c7bd555555555555555555555555555555555555555555555555555555555556b9feecf00f1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafd3fdd8f07bcf1e03c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f7bd5555555555555555555555555555555555555555555555559e3c0f0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c7bd5555555555555555555555555555555555555555567803de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0781ef1e78f0f3de781e1e7879e3c0f7803deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef078f0f3de781e1e7879e3c1eaaaaaaaaaaaaaaaaaaab3c781ef3c0f0f3c3cf1e7aaaaaaaaaaaaaacf79e0781ef56f55555555555555555555555555555555555555555555555555555).1
private def s215 : State := .scan 251982549 492079680 79 3
private def z215 : Certificate := (decode 4096 0x1ef0f3de7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf9bfdd9e03cf01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac23fdd9e3de0f01e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3cf555555555555555555555555555555555555555555555cafeec7879ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd5555555555555555555555555555555555555555fcfeecf1e3de0f1ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaacf01e079ef3c7bc1e3c78f78f3def5555555555555555555556001e7bcf1ef078f1ef55555555555556079ef3c783d56f555555555555555555555555555555555555557a7eec1e1e7bcf79e1eaaaaaaaaacc079ef3def55555661e3d9bcf79e007bc78f3c78f783de7bc0f03cf79e3de0f3d555555555555555555555555555f0feecf1ef07878f3c78f783de7bc0f7aaaaaaaaaaaaaaab03cf1e3de0f79ef1eaaaaaaaaaaab078f1ef07bcf7bd5555555559e3d55555555555555567803c7bc1e1e3cf3d55556079e7aaab07bd5bd5555555559e3de0f3dbd555555555555555555).1
private def s216 : State := .scan 251982549 492079680 67 3
private def z216 : Certificate := (decode 4096 0x3cf01e78f783cf07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd2ff760f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf3d555555555555555555555555555555555555555555555555555555555555555555555555555558e7fbb01ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de7bd5555555555555555555555555555555555555555555555555555555555555555555555555555729feecf1e3de0f0f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00ff7678f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bd55555555555555555555555555555555555555555555555555555eefeec03c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bd55555555555555555555555555555555555555555555555555a6feec0f3de78f03c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f1e3c3cf783c079ef3c078f7aaaaaaaaaaaaaaaaac1ef0780f3de780f55555555555556781e03cf79e1eaaaaaaaaaac1e07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab6bf763cf79e03cf5555555a5fbb37bcf79ef3c078f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f07878f555555555555555555555555555555555555555555555555555555555555555555555555555b97fbb3c7bc1e1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf83fdd878f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c3d555555555555555555555555555555555555555555555555555555fefeec3c1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafb7f7678f1ef079ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae17f76780f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f7bd55555555555555555555555555555555555556001e7bcf1ef078f1e3de3cf783c079ef3c3d555555555555555555555555555581e7bcf1e078f1e3de3cf78f55555555555583c78f3d555555555555555555555555555555555555555555f9fbb1f555).1
private def s217 : State := .scan 208159497 410066400 193 3
private def z217 : Certificate := (decode 4096 0x3c0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac97f76001e7bcf1ef078f1e3de3cf783c079ef3c078f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf1e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaacf0f078f1e3de3cf783c07bd5555555555555555581e3c78f78f3de0f01ef5555555555555555583c0f1ef1e7bc7aaaaaaaac0f78f3de3d5555558f0f3def55560f7ab1edeaaaaaaaaaaaaaaaaaaaaaacf00079ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf1e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaacf0f078f1e3de3cf783c1eaaaaaaaaaaaaaaab03c78f1ef1e7bc1e0f55555555555555560f03c7bc79ef7aaaaaaac0f78f3def5555563c3deab7aaaaaaaaaaaaaaaaaab000f3c78f783c78f1ef1e7bc7aaaaaaaaaaaaaaacf0f078f1e3de3cf7bd5555555555581e3c78f78f3def5555555555583c0f7aac3dbd555555555555581e78f0f078f1ef5555556078f1ef55555583c7aaaaaaacf0079eaaadeb03d55bd555555555555).1
private def s218 : State := .scan 33929998011 67250889600 167 2
private def z218 : Certificate := (decode 4096 0x7879ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab18ff763de01ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc0ff763c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab80ff7679e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf7f7603c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf37f76079e3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f3d5555555555555555555555555555555555555555678783c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e078f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaac0f78f3de0f01e7bcf01e3c1ef7aaaaaaaaaaaaaaaaaaaaaac7879ef0780f3de780f1ef5555555555555555583de0f01e7bcf01e3deaaaaaaaaaaaaaaac783c079ef3c07aaaaaaaaaaaab03c079ef3c07aaaaaaaaaaaac1e03cf555555555555555555555555555555555555).1
private def s219 : State := .scan 32681041029 64790491200 173 2
private def z219 : Certificate := (decode 4096 0x3c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab24ff763de07bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf555555555555555555555555555555555555555555555555555557a1feecf3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab90ff76787bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf03fdd803c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c787bd55555555555555555555555555555555555555555555555555556bbfbb03cf1e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e3d55555555555555555555555555555555555555555555559e1e0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879ef5555555555555555555555555555555555555555581e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f3d555555555555555555555555555555555555560f03c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f78f3de0f01e7bcf01e3c1ef3c787bd555555555555555555555555558f0f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaab07bc1e03cf79e03c783de7bd55555555555555555558f0780f3de780f1e0f7bd5555555555555555581e03cf79e03c783def5555555555555555583c079ef0f5bd555555555555555555555555555555555555).1
private def s220 : State := .scan 208159497 410066400 157 3
private def z220 : Certificate := (decode 4096 0xf3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef007aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5cff76797eaaab03f59e07bc1e7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadb7f7678f1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc3d5555555555555555555555555555555555555555555555555a6feec0079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f3d55555555555555555555555555555555555555555555aafeec0f3c78f783c78f1ef1e7bc1e03cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e078f1e3de3cf783c079ef3c078f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c78f0f3de0f01e7bcf3d55555555555583de0f01ef555555559e0780f7aaaaaab0f5555555555555555555555555555563de03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1ef5555555555555555555555555555555555555555555558afeecf0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d5555555555555555555555555555555555555555574bfbb000f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd555555555555555555555555555555555556079e3c7bc1e3c78f78f3de0f01e7bcf0f5555555555555555555555559e3c0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaac1e3c78f0f3def55560f7bd567bcaaaaaaaaaaaaaaaaaaaaaaadf555555555).1
private def s221 : State := .scan 208159497 410066400 137 3
private def z221 : Certificate := (decode 4096 0x783de3c79e3c7bc1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f78f555555555555555555555555555555555555555639feecf1e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c783d555555555555555555555555555555555555555556e9feec001e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f3d555555555555555555555555555555555555555555555555bc7fbb03cf0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d5555555555555555555555555555555555555555555555555556e1feecf1e7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae83fdd83c78f1e1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f55555555555555555555555555555555555555555583de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf03c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef555555555555555555555555555555555555560f01e78f01e3c1ef3c7878f1e78f3d555555555555555555567801e0f79e3c3c7aaaaaaaaaab1e0f79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade0783c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaedbfdd87bc79e3c3cf79e07879e1e78f03de00f7aaaaaaaaaaaaaaaaaaaaaaaaaaaadabfdd9e3c7bc1e3cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafa3fdd9e3c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3cf5555555555555555555555555555555555555555555555555555555611feec07bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae83fdd81e783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c787bd55555555555555555555555555555555555555555555555555555cefeecf1e078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f1e3c3cf783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaab3c0f01e7bcf01e3c1ef3c7878f555555555555555555555560f01e78f01e3c1ef7aaaaaaaaab3c07bd5555555555555555555555555555555555555555555556f1f55555).1
private def s222 : State := .scan 26436256119 52488499200 241 2
private def z222 : Certificate := (decode 4096 0x1e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade3fdd83c00f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab48ff7603c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd555555555555555555555555555555555555555555555555555b87fbb1e79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab90ff760f783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3c3c78f3c7879e1e0f783de3cf1ef5555555555555555555555555555555555600f1e0f79e3c3c78f3c7879e1e0f783de3cf1ef555555555555555555555555555555555600783de78f0f1e3cf1e1e78783de0f7bd555555555555555555555555563c0f3c7878f1e78f0f3c3c1ef5555555555555555556f07878f1e78f0f3c3c7aaaaaaaaaaaaaaab1e03c79e3c3cf3d55555555581e78f0f3deaaaaaaac783cf556f555555555555555555555555555555555555).1
private def s223 : State := .scan 208159497 410066400 127 3
private def z223 : Certificate := (decode 4096 0x7bc1ef1e3cf1e3de03cf0f3c781ef007bd55555555555555c77fbb03c3cf0f3c781ef007bd555555555555555556adfeecf3cf1e1e7bcf03c3cf0f3c781ef007aaaaaaaaaaaaaaaaaaaaaaaaab5aff760079e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad0bfdd81e783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae53fdd9e00f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d5555555555555555555555555555555555555555555fc7fbb3f55555555555555555555555555e0feec1ef07bc78f3c78f783c1ef1e78f0f3de781e1e7879e3c0f7803d5555555555555555555555555555795feecf1e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef03d5555555555555555555555555555555556c5feec03c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c783d5555555555555555555555555555555555555555c67fbb03cf1e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf5555555555555555555555555555555555555555555559c7fbb3c78079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd5555555555555555555555555555555555555555555555555a47fbb078f1e3c3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf0f55555555555555555555555555555555555555555555555556781e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef55555555555555555555555555555555555555555555583c079e3c078f07bcf1e1e3c79e3c3cf0f07bc3d555555555555555555555555555567801e0f79e3c3c78f3c7879e1ef555555555555555555558f07bcf1e03c7bd5558f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac7d55).1
private def s224 : State := .scan 208159497 410066400 101 3
private def z224 : Certificate := (decode 4096 0xf3de7bc0f03cf79e3de0f1e3c7bc79ef0780f3cf0f3deaaaddbfdd9e01e3c3cf79e07879ef555555555555675feec783de78f00f3c3c1ef07bc79e3c3cf79e7aaaaaaaaaaaaaaaaaaaad0bfdd81e1e78783de0f78f3c7879ef3cf5555555555555555555557f9feec79e3c0f0f07bc1ef1e78f0f7aaaaaaaaaaaaaaab3c01ef07bc79e3deaaaaaaaaaac1e07bc7aaaab07bc7bd55555555555555555555555555555555555555555555555555555555555555773fbb79ef78f1ef07bcf781e079ef3c7bc1e03c3cf0f3c783d55555555555eb7fbb03cf79e07879e1e78f3d5555555555555570dfeec79e3cf1e1e7bcf03c3cf0f3c79eaaaaaaaaaaaaaaaaaaabeaff760f783de3cf1e1e7bcf03c3cf3d5555555555555555555f97fbb1e0f783de3cf1e1e7bcf03c3cf3d555555555555555555555e97fbb0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaae4bfdd83c079e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8cff761e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadd3fdd803c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab64ff763c0f3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade0f0f1e3cf1e1e78783de0f78f3c7879ef55555555555555555555555555563c078f3c7879e1e0f783de3cf1e1ef5555555555555555555555581e78f0f3c3c1ef07bc79e3c3deaaaaaaaaaaaaaaaaaaaaac783c3cf0f07bc1ef1e78f7aaaaaaaaaaaaaaaaac781e1e0f783de3d555555555581e0f783de3d555555555803de0f78f555555560f03def55560f7bd555555555555555555555555555555555555555555555555555555555555555555693fbb3c07d555555).1
private def s225 : State := .scan 10955763 20503320 19 4
private def z225 : Certificate := (decode 4096 0x79e3c3cf79ef3c079e3de0f7879eb09fdd83d6f555555555555555555555f1fbb79ef1e3cf0f07bc1ef1e78f0f3d5555555555555555785feecf1e1edfd5555555581fbb3de3deab67dd9bcf1e3cde2feaaaaab27dd8f1e7bcf1ef555557deecde3cf1ef07bcf781e079e0f3cf555664ffbb3c7878f1ef1e3cf781e0f79e3c7bc0f5555555555555555555555688ffbb078f1e3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783def5555555555555555555555555555555555555555555555d37fbb27f55555555555555555555555555653fbb3de78f783de3c79ef55555555556f7eecc7f5556f1e1ef1e3cf1e3de7aaaaaaaaaab61fdd9ef3cf79ef3c079e3de0f78f1e78f1ef3d5555555555555555555555b9fbb3c78f783cf79ef03c0f3de7bd55555555556f3fbb03cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaadc7f7678f0f3de78f01e78f783de3c79e7aaaaaaaaaaaaaaab3c01e3de0f7aaaaaacf55555555555555559e07bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaad07f7678f0f3de78f01e78f783deaaaaaaaaaacf00f6f5555555555555583c7879ef3c780f3cf5555556783d55555555556f55555555555565fab07bd598fd67d55555).1
private def s226 : State := .scan 1851523947 3466629640 37 4
private def z226 : Certificate := (decode 4096 0xf3cf1e7bc79e3c3cf79ef7aaaaaaaaaaaabb7dd83de3cf78f3c7879ef3def55555555555555abeec7878f3de1ef3def55717eecf1e1e7aaaaaaaaaab07b1f6bf76f0f3de7bd557e7eecf01e7bcf7aaaaac3cf555555555580f3de7bd555b9fbb781e1e7bcf7aaaaaae4fdd9e03deaadeaaaaab1e0f1e1e7bd55555679eaaab783cf55bd55555555556781e3de3cf3fb7eec3def595fbb3c7878f6f555555555555558f07bcf79e1eaaaab8bf761e1e7bcf7bd55555e9fbb3c78f0f3de7bd5555557c7eec1e3c3cf79ef5555555679eaaaaaab01e1e7bcf7aaaaaae4fdd8f3c7879ef3deaaaaaaad8fdd8f3c7879ef3deaaaaaaaba3f760f1e1e7bd555556780f7aab7aaaaaaab03c79e3c3cf7aaaaaaaac3cf1e1e7bd555555583deacf555581e78f0f7aaaaaab07bd5bd5583dbd567aaaaaaaab0780f0f3de7bdeaaaaaae4fdd81e78f0f3de7bd5555555591fbb3c3cf1e1e7bcf7aaaaaaaaac1e3c3deaaaab7aaaaab078f3c7879ef3deaaaaaaaabc3f767879e3c3deaaaaaac1ef56f5555583c3cf7aaac3dbd5559e3d6f55555558f007bc7bd5559ef7aaab3d58f5bd555555).1
private def s227 : State := .scan 713097 1344480 47 4
private def z227 : Certificate := (decode 4096 0x78f0f1e7bc79eaaaaab378f3de780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb1e7bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaaac2fdd9e3c3cf1ef3c1eaaaab7aaaaaaaaab1ecde3de1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f7678f0f3c7bd5bd555555563cf1e1e7aaaaab7aaaaaaaab31e3de3c79ef3de780f3c7bc1ef55555555555555767eecf7bc7879ef3de780f3cf555555555555589fbb1e78f0f3de7bcf0f5555555555679eaaaaaac78f66f1e78f0f3de7bdeaaaaaaaaac79e3c3cf79ef555555567aaaac7bd66f1e7bd5bd56f5555981e7b7aacf7aaacc1eb33de3cf1e1e7bcf7bd55555555566f1e78f0f3de7bdeaaaaaaaaac79e3c3cf5555563d98f5555567bc79e3c3cf7aaaaaaab1e7bd5bd559bc79e7aacf7aaac79ef56f555558f3de3cf7aaac7bdbd559bc79eb3d558f5559ef3d6f59bd555555).1
private def s228 : State := .scan 26384589 51090240 67 3
private def z228 : Certificate := (decode 4096 0xf7ab33c3cf79e03c783de78f0f1e3cf1e1e78783de0f78f5555555555555555555555555555555555751feecde3c1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f55555555555555555555555555555555555555555564bfbb3c3de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1ef555555555555555555555555555555555555557b3fbb3079e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555557e3fbb30f07bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaab81fdd9bde78f783de3c79e3c7bc1ef3de0781ef5555555555555555555555556f7eecf78079e3de0f78f1e78f1ef07bcf7bd55555555555555555555737eecc079e3de0f78f1e78f5555555555560f783de3c79ef555555555663de0f7bdbd5555555555555555555559ef1ef783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab19fdd9e3c3cf03cf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaaaab5bf767bcf0078f783de3c7aaaaaaaaacf1ef7aaaaaaaaaaaaaaaaab378f3de3de0f78f1e78f1ef07bcf781e079ef555555555555555555555555603fbb300f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaaad6fdd9878f3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaacde7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaaacf7803cf1ef07bd555555555980f3c7aab0f59bd555555555555583c3cf1ef3c079e3de0f7bd5555555555559ef3c03dbd55555555555980f3c7bcf01e78f78f555555555567bcf07aaaaaaaab30f07bcf07aaaaacf7bd559bcf79ef555bd555555555).1
private def s229 : State := .scan 1609459929 3167594880 67 2
private def z229 : Certificate := (decode 4096 0x3cf03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab317fdd9ef1e1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadc3fdd9e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbdfdd983c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe5fdd9878f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac27f766f78f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef5555555555555555555555555555555763fbb3de3c1ef1e3cf1e3de0f79ef03c0f3de78f7bd5555555555555555555555555643fbb301e78f783de3c79e3c7bc1ef3de07bd55555555555555555555583de0f78f1e78f1ef07bcf78f555555555555555555663de0f78f1e78f5555563c79e3d55563cf3d563d9bd5555555555555555555555555).1
private def s230 : State := .power 713097 1344480 37 1 3
private def z230 : Certificate := (decode 4096 0xf3de78f1e3cf78f3c7879ef3de787aaaaaaaaaaaaaafdf760f78f3c7879ef3de7aaaaaaaaaaab3de0f1e1e79ef3c3d55595fbb3def555555559e7aaaaaaaaaaaab33de3de0f78f1e78f1ef0783c1ef07bc79e3deaaaaaaaaaaab12ff7679e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaacf3fdd803de78f0f1e3cf1e1e78783de0f7bd55555555555555555555556a9feec0f3c3cf79e03c783de78f0f1e3cf1e1e78783de1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaada3fdd9e3de0f1e3c7879ef0780f3de780f1e0f79e3c3c78f3c7879ef55555555555555555555555555555555583de0f01e7bcf01e3c1ef3c7878f1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf03c079ef3c078f07bcf1e1e3c79e3cf55555555555555555555555555560f01e78f01e3c1ef3c7878f1ef555555555555555559e00783de78f0f1eaaaaaaaaaac03de78f0f7aaaaaaaac1ef3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab01fdd9bcf1e3de7bc78f3c7879e1e0f783de3cf1e1e7bcf0f5555555555555555555555555ae7fbb3c7879e7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c3d5555555555555555555555555555555555558cfeecf79e00f783de3c79e3c7bc1ef3de0781e7bcf1ef55555555555555555555555555683fbb3c7bc1e1e3cf1e3de0f79ef7aaaaaaaaaaaab03cf1e3de0f7bd55555555583c78f7bd5555679eaaaaaaaaaaaaaaaaaaaaaaaaab03f7661e7bc7aaaab30fd58faaaaaaab).1
private def s231 : State := .scan 22106007 43023360 79 3
private def z231 : Certificate := (decode 4096 0x1e7879ef555a17fbb30079ef3c078f07bcf1e1e3c7bd55555555555555555555791feecc3c03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f7bd5555555555555555555555555555555555cafeecdef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab45fdd9ef1e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba9fdd980f3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaab11fdd81ef1e3cf1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaaaaaaad87f7663de0f78f1e78f1ef07bcf781e7aaaaaaaaaaaaaaaac78f3c78f783de7bcf555555555583c7bc1ef3def555555556607bc1ef7aaaaab37aaaaaaaaaaaaaaaaaaaaaaaac1e1e781ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad67f767bcf00f783de3c79e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaaaaaaaabc1fdd9e3de0f0f1e78f1ef07bcf7bd55555555555581e78f1ef07bcf7aaaaaaaaaab078f1ef7aaaaacf3d5555555555555555555556603cf0f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab71fdd9ef3c01e3de0f78f1e78f1ef07bcf781ef555555555555555555555678f783c3c79e7aaaaac0f3cf55560f7ab7aaaaaaaaaaaaaaaaaaacc3c3c7bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaaac07f767bcf0078f783de3c79e7aaaaaaaaaaacf1ef079edeaaaaaaaaaaaab379ef0079e3de0f78f1e78f1ef07bcf7aaaaaaaaaaaaaaaaaaaaab301e78f783de3c79e3d5555555555583de0f78f1e7bd55555555598f783def6f55555555555567bc0078f783def555555678f7bd5555556603c1ef559bd5bd555555555555).1
private def s232 : State := .scan 1613738511 3183728640 79 2
private def z232 : Certificate := (decode 4096 0x3de78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3c01e3cf781e0f03c3c3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555e5bfeecf1e1e3c79ef0780f3de780f1e0f79ef555555555555555555555b07fbb37bc78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3cf55555555555555555555555555555555555555555555555555555559efeecf78f03cf79e3de0f1e3c7bc79ef0780f3de780f5555555555555555555555555555558afeecc07bc7bc1ef3de0781e7bcf1ef078f1e3de3cf783c07bd555555555555555555555555555555555753fbb1e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f555555555555555555555555555555693fbb31ef07bc78f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaab1e3cf1e3de0f79ef03c0f3de78f7bd5555555555555555555558f3c78f783de7bc0f03cf79ef55555555555555555583c7bc1ef3de0781e7bd555555555555555981ef07bcf781e07aaaaaaaaaaaab31ef07bcf787aaab1ef59bcf5bd555555555555555555555555555555).1
private def s233 : State := .scan 22106007 43023360 67 3
private def z233 : Certificate := (decode 4096 0x3ccf1e1e7bc3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabccff767bc783c079ef3c078f7aaaaaaaaaaaaaacc3fdd980f1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacd7f761e079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaabe5fdd98f783de78f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab29fdd8f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab89fdd8f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaab303de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaab31ef07bcf781e079ef3c7bdeaaaaaaaaaaaac781e07aaaaaab3781e079ef3deaaaaaaaab03c0f5559eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf8fdd9e79e3c3cf3c079ef3c078f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaab88ff767bcf00f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783def5555555555555555555555555555555555555555bcfeecf1ef078f1e78f1ef07bcf781e079ef3c7bc1e3c78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc7f76079e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaac1e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaab3c78f783c7bc0f7aaaaacf01ef555607bd555555555555555555555555555555555747eecde1fab1f555).1
private def s234 : State := .scan 713097 1344480 31 4
private def z234 : Certificate := (decode 4096 0xf3de78f1ef0f0f3de7bcf03d555555557a7eecf3cf1e1e7bcf79e07aaaaaaaaaaab63f760f1e1e7bcf79e1eaaaaaaaaaacf1e1e78f79e0f55555bd5555555555555555a3eecde7bcf1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3d55555555555555555555555555555555555555555555b4feecc78f3de7bcf00f7bd6d5feecf1ef079ef0780f3de780f1e0f79e3c3c78f3c7879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf43fdd878f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab40ff76078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3cf5555555555555555555555555555555555556bbfbb3c78f783c0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1ef555555555555555555555555555555555555555555e2feecf01e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab000f3de78f783c78f1ef1e7bc1e03cf79e03d555555555555555555555555555556079e3c7bc1e3c78f78f3de0f01ef555555555555555555559e3de0f1e3c787bd56f5555555555555555555555555555555555555555555617eecde5faaaaaaab87dd87e7bc79e3c3cf7aaaaaad8fdd98f0f1e7bc7bd555559bc79ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c7bd55555555555555555555555555555555555555555555555555555555555731feecf79ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf5fdd8f07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab59fdd9e3c3cf783cf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaaaab5bf767bcf0078f783de3c7bd5555555559e3def555555555555555555558f3de3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf27f763c7bc78f3c78f783de7bc0f03cf79e3de0f3d555555555555555555555555555f0feecf1e1e78f79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaacf79e00f1ef555bd5555555555555558f1e7aaacde3c79e3de0f78f1e78f1ef07bcf781ef5555555555555555555555677eecf1e1e78f79e03cf1ef07bd5555555555567bcf03d55555555555563cf1e1e78f79e03cf3d555555567bcf5555555567aaaaaaaaaab379f5555).1
private def s235 : State := .scan 599714577 1171042080 73 3
private def z235 : Certificate := (decode 4096 0x3de7bcf79e01e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe2ff7678f783c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab20ff761e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf7f760f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f5555555555555555555555555555555555555555555555555575bfbb3c78f783c7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79ef55555555555555555555555555555555555555556780f03cf79e3de0f1e3c7bc79ef0780f3de780f1ef5555555555555555555555555555555555580079ef3c7bc1e3c78f78f3de0f01e7bcf0f55555555555555555555555555556079e3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaab3c7bc1e3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafcfdd8f7879ef3de780783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3cf555555555555555555555555555555555555555555555555555555555661feecf1ef079e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1ef55555555555555555555555555555555555555555562bfbb1e1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f0f555555555555555555555555555555555555556f3fbb3c78f783c7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaacf01e079ef3c7bc1e3c78f78f3deaaaaaaaaaaaaaaaaaaaab000f3de78f783c78f7aaaaaaaaaaaaab03cf1e3de0f7aaaaaadeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf4fdd9e3c3cf79ef3c01e3cf1e3de0f79ef03c0f3de78f783c78f1ef1ef555555555555555555555555555555598feecf1ef07878f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaab03cf1e3de0f79ef03deaaaaaaaaaaaaab078f1ef07bcf781eaaaaaaaaaaab3c78f79eaaaaaaaaaaaaaaaaaaaacf79e00f1ef07878f3cf5555581e79eaaac1ef56f555555555678f783cf6f55555555555555555555).1
private def s236 : State := .scan 13548843 26889600 409 3
private def z236 : Certificate := (decode 4096 0x781ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef1e78f03de781e1e7879e3c0f7803c783c78f78f078f1ef1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f55555555555555555555555555555555555556781e07879e3c0f7803c783c78f78f07bd55555555555555555555555559e078f03de00f1e0f1e3de3deaaaaaaaaaaaaaaaaaaab3c781e0078f078f7aaaaaaaaaab000f7aacf555555555555555555555555555555555583c0f78f3c781ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf555555555555555555555555555555555678f03c3cf0f3c781ef0078f078f1ef1e0f3d55555555555555555555555555555556781e07879e3c0f7803c783c78f7bd5555555555555555555559e078f03de00f1e0f1e3deaaaaaaaaaaaaaaaaab3c781e0078f7aaaaaab007bd55555555555555555555555555555583de3cf1e078f03c3cf0f3c781ef0078f07bd555555555555555555555556781e07879e3c0f7803deaaaaaaaaaaaaab3c0f1e07bc0f5555555559e3c0f55555555555555559e3c0f03c3cf1e07bc01eaaaaaaaaaaaaacf03c781ef1eaaaaaaacf1e3d5555555555556781e0781e3cf5556f5556f55555555555555555555).1
private def s237 : State := .scan 13548843 26889600 367 3
private def z237 : Certificate := (decode 4096 0x78f3c780f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae4bfdd9e00f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0781ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3d5555555555555555555555555555555555555555555555555555555555555555555555555555560f78f3c781ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03d55555555555555555555555555555555555555555555555555559e0781e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de7bd55555555555555555555555555555555555555559e078f03de00f1e0f1e3de3c1e3c7bc78f3de07bd5555555555555555555555555555555559e3c0f003c783c78f78f078f1ef1e3cf7aaaaaaaaaaaaaaaaaaaaaaaac003c1e3c7bc783c78f7bd5555555555555558078f1ef1e0f3d555555555560f1e3de1edeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e3cf1e07803de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3d555555555555555555555555555555555555555555555555555555555555555555555583c0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef1e78f03de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de3d55555555555555555555555555555555555555559e0781e1e78f03de00f1e0f1e3de3c1e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f1e07bc01e3c1e3c7bc783cf555555555555555555555559e3c0f003c783c78f7bd555555555555800783c7bd55555601ef555bd55555555555555555555555555555555555556787d5555555555).1
private def s238 : State := .scan 4565960091 9088684800 409 2
private def z238 : Certificate := (decode 4096 0x1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555558d7fbb0781ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef1e78f03de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79ef5555555555555555555555555555555555555555555555555555555555555555555555559e3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf03c0f0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f0787bd55555555555555555555555555555555555555555555555555555556781e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e07801e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab000f078f1ef1e0f1e3de3c79ef03c1ef3c7bd55555555555555555555555555558078f1ef1e0f1e3de3c79ef03c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaac1e3c7bc03c78f78f1e7bc0f555555555555560f1e3de3c7bd555555555555555555555555555555555555555555555555555).1
private def s239 : State := .scan 4484667033 8927347200 409 2
private def z239 : Certificate := (decode 4096 0x1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaeebfdd83cf78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab6aff760f78f3c781ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7bd55555555555555555555555555555555555555555555555555555555555555555555559e0781e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1ef555555555555555555555555555555555555555555555555555559e3c0f003c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3cf5555555555555555555555555555555555555556001e0f1e3de3c1e3c7bc78f3de0783de78f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00f1e3de3c1e3c7bc78f3de0783de78f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c7bc03c78f78f1e7bc0f07bdeaaaaaaaaaaaaaaaab078f1ef1e0f7ab3def55555555555555555555555555555555555555555555555555555).1
private def s240 : State := .scan 4240787859 8443334400 421 2
private def z240 : Certificate := (decode 4096 0x781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c078f55555555555555555555555555555555555555555555555555555555555555555555555555555555562dfeec1ef1e78f03de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf03c0f0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf03c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab000f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f07878f5555555555555555555555555555555555555555555601e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1ef5555555555555555555555555555555555555555583c78f78078f1ef1e3cf781e0f79e3c7bc0f3cf5555555555555555555555555583c78f78f07bc0f07bcf1ef55555555556780f07bcf1ef555555555800f79ef55556f55555555555555555555555555555555555555555555555555555).1
private def s241 : State := .scan 13548843 26889600 313 3
private def z241 : Certificate := (decode 4096 0xf001e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c07bd5555555555555555555555555555555555555555555555664ffbb0f3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c07bd5555555555555555555555555555555555555555555555555555604ffbb07bcf1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba87fdd8f1e78f079e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783cf55555555555555555555555555555555555555555555555555555555555555555555555555563dfeecf00f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1ef55555555555555555555555555555555555555555555555555555555555555555555555555555557edfeec1e3faaaaaaaaaaaaaaaaaaaaaaaaaaacf0001e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac11ff760f79e3c0f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f3d55555555555555555555555555555555555555555555555555555555555555555555555559f7fbb1e3cf1e07bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac9bfdd9e2fd5555555555555555555807bcf1e03cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab6eff763c79e3c1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e783d55555555555555555555555555555555555555555555555555555555555555555555555555555555555fd7fbb3c1faaaaaaaaaaaaaaaaaac1ef3c787d5555555555555).1
private def s242 : State := .scan 3834322569 7636646400 457 2
private def z242 : Certificate := (decode 4096 0x3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f07bd55555555555555555555555555555555555555555555555555555555555555555555555555cf7fbb3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c3d555555555555555555555555555555555555555555555555555555555555555555555555556ddfeecf03c0f0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac003c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac03c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c7bd55555555555555555555555555555555555555555555555583c78f78078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3d5555555555555555555555555555555555555560f1e3de3c1ef03c1ef3c78f781e78f0f07878f55555555555555555555555556780f07bcf1e3de079e3c3c1e1e3d555555555555555555555556003de78f1ef03cf1e1e0f0f7aaaaaaaaaaaaaaaaaaaac1ef3c78f01e78f0f0f555555555601e3c3d55559e3d55555555555555555555555555555555555555555555555555555555).1
private def s243 : State := .scan 3753029511 7475308800 463 2
private def z243 : Certificate := (decode 4096 0x7bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1ef555555555555555555555555555555555555555555555555555555555555555555555557fdfeecf03c0f0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e783d55555555555555555555555555555555555555555555555555555555555555555555555556781e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c3d55555555555555555555555555555555555555555555555555555555555555555555559e3c0f003c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab000f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7bd555555555555555555555555555555555555555555555555583c78f78078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c7bd555555555555555555555555555555555555555560f1e3de3c1ef03c1ef3c78f781e78f0f078783cf5555555555555555555555555556780f07bcf1e3de079e3c3c1e1e0f3d55555555555555555555555556003de78f1ef03cf1e1e0f0f1eaaaaaaaaaaaaaaaaaaaab07bcf1e3c079e3c3c1e7aaaaaaaaaaac03c78787aaaaaab3c787bd555555555555555555555555555555555555555555555555555555555).1
private def s244 : State := .scan 13548843 26889600 277 3
private def z244 : Certificate := (decode 4096 0x3de0f01e7bcf01e1e7bd5d6bfeec1ef3c780f1e3cf0f1e7879e03c1e07bc1ef3de0f01ef5555555555555555555555555555555558b3feec78f3c781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab9c7fdd9e0f1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf51ff760f3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef555555555555555555555555555555555555555555555555555555555555555fc3feec1ef1e78f07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1ef555555555555555555555555555555555555555555555555555555555555555555555780ffbb3efd55555555555555555555555555555555555555555555559e0780f3de78079e03cf7aaaaaacd5ff761ef3de0f01e7bcf01e7bd555555555555555ccbfeec1ef3c780783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaea9ff763c79e3c1e3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf7bd555555555555555555555555555555555555555555555555555555555ea3feecf03c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef5555555555555555555555555555555555555555555555555555555555555556f0ffbb07878f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef5555555555555555555555555555555555555555555555555555555555555555790ffbb07bc79e3c1faaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3df555555555).1
private def s245 : State := .scan 3671736453 7313971200 457 2
private def z245 : Certificate := (decode 4096 0x1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f3d5555555555555555555555555555555555555555555555555555555555555557e0ffbb3c1e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab507fdd9e0781e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3eff76781e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c3d55555555555555555555555555555555555555555555555555555555555555555555559e3c0f003c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0078078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c7bc03c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f1ef1e0f781e0f79e3c7bc0f3c78783c3c1e1ef555555555555555555555555555559e03c1ef3c78f781e78f0f078783c3deaaaaaaaaaaaaaaaaaaaaaaaaaaac007bcf1e3de079e3c3c1e1e0f3d555555555555555555555560f79e3c780f3c78783c3deaaaaaaaaaaaac03c78783cf555555559e3c03d56f55555555555555555555555555555555555555555555555555555555555).1
private def s246 : State := .scan 13548843 26889600 229 3
private def z246 : Certificate := (decode 4096 0x3cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879e780f7aaaad15ff76781e0f3c0783c0f783de7bdeaaaaaaaaaaaaaaaff9ff76781e1e3cf0f3c0783c0f783de7bdeaaaaaaaaaaaaaaaaaaaaaae39ff7678f03c1e1e0f0f1e3cf0f1e7879e03c1e07bd55555555555555555555555555556b4ffbb0003cf1e1e0f0f07878f1e7878f3c3cf01e0f3d5555555555555555555555555555555557a4ffbb07bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783cf555555555555555555555555555555555555f13feec1e3c7bc3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e3d5555555555555555555555555555555555555555555798ffbb078f1ef1e0f781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f5555555555555555555555555555555555555559e03c1ef3c78f781e78f0f078783c3c78f3c3c7bd55555555555555555555555555555555556003de78f1ef03cf1e1e0f0f07878f1e7878f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef3c78f01e78f0f078783c3c78f3deaaaaaaaaaaaaaaaaaaaab00f1e1e0f0f07878f1e7bd55555555555555555678f0078783c3c78f7aaaaaaaaaaaab07803c3c7aaaaaac1e1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaca3fdd9e3de0f1e3c7879ef0780f3de780f1e0f79e3c0f3c0783c0f783de7bc1e03cf7aaaaaaaaaaaaaaaaaaaaaaadf9ff763c79e3c00f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e0f55555555555555555555555555555555555555555555556a4ffbb3c01ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf78f555555555555555555555555555555555555555555555555557b8ffbb078f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3def55555555555555555555555555555555555555555555555555555555768ffbb07bc79e3c1faaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1f555555555555).1
private def s247 : State := .scan 13548843 26889600 149 3
private def z247 : Certificate := (decode 4096 0x1ef1e79e1e3cf0f3c0783d555555555555557ecffbb1e783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab9c7fdd9e3c7bc1ef3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c7bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555917fbb3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c3c7bd56dcffbb01e3deaaaf39ff7679eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1cff7603c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de1ff17fdd83c78f78f07878f3c3cf01e0f7aaaaaaaaaaaaaab8e7fdd9e78f3c3c79e1e780f0f55555555555555576cffbb00f0f1e3cf0f1e7879e0f555555555555555574cffbb07bcf1e3c78783c3c1e1e3c79e1e3cf0f5555555555555555555555e53feec03c78783c3c1e1e3c79e1e3deaaaaaaaaaaaaaaaaaaaaacf1e00f0f07878f1e7878f7aaaaaaaaaaaaaaaaac1e00f0f1e3cf7aaaaaaaaac1e1e07bd561ecf555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557c9feec0f3df55555555555555555555).1
private def s248 : State := .scan 86284737 164026560 37 4
private def z248 : Certificate := (decode 4096 0x1ef79e3c7bc7bcf01e78f783de3c79e3c7bc1e07bd558efeecf0f783deaaaacb7f7600f3de78f787aaaaaaab35fdd81e78f1ef555bd555555555555555555555555555555d5fbb3de0f0f3de7bcf003cf7aabe0ff7678f783c0f03cf79e3de0f3d55555555555564bfbb1e03de7bc0f03cf79e3de0f3d55555555555555555ecfeecf1e3de0f1ef03c0f3de78f7aaaaaaaaaaaacf01e079ef3c7bd555555555580079ef5555607bd5555555555555555555555555555555555a9fbb3c7879e3de7801e3cf1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaaaabd1fdd9e3de0f0f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaac0f3c78f783de7bc0f7aaaaaaaaaaaaaac1e3c7bc1ef3de07aaaaaaaaaaaacf1eaaaaaaaaaaaaaaaaacf79e00f1ef07878f3cf5555581e7bd5561edeaaaaaaaaacf1ef07aaaaaaaaaaaaaaaaaaaaaaaaaaaf1f763cf1e3d55559bc1e7aab31e3de0f079ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaab4bf7678f0f3c7bcf07aaaaacf7bd55555555583c7879e3def55bd555555bd5559e078f0f3def5555556f55bd555555555).1
private def s249 : State := .power 64827 112040 11 3 4
private def z249 : Certificate := (decode 4096 0xf3c7bde3cf78f3deaaaaaacdf76f78f78f3de3cf1e1e7aaaaaaaaaaaae5f763de78f1ef0f7babf767bc1e1e7bd5556a7eecf1eaaaaaaaaaaac9f767bc1e3c3cf1e1e7bd555555647eec1ef1e78f0f3d555555559e1e7bd5560f7ab3d5555555563c079ef1e78f3d555555560f78f3c7879ef7aaaaaaaaab3c3cf1e1e7aaaaaaac1e3c3cf555556f55555607bc79e3c3c7b7bd5555555559e1e78f0f3d55555560f3d567bd5555560f079ef5697eecf3d55583cf559ef55556781eb3d558f5555555555555571eecf1e79ef55fbeecdef1ef1e7bc3de7bc0f03cf7aaaaaaaaaaaf67f760f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaacc7f7678f0f3cf79e03cf1ef07bc78f3c78f783de79ec00f57abfbb3d55555555555555555555555555657eecf79e00f1ef07879ef3deaaab35fdd81e079ef555556cbfbb0f781e079ef55555555c2feecf1e3de0f1ef03deaaaab3c07aaac0f7aaaaaaaaaaaaaaaaaaaaab3c7bc1e078f1ef07bcf781ef555555555555c4feec1e3c7bc1ef3de07bd5555555555559e3c7bc1e3def559e7b7aaaaaaaaaaaab00f1e3de0f79ef03d55555555555678f1ef078f7ab3de5555555555583c78f783cf67aaaaaaaab3cf5555555555555555555555555555572fbb1f5555c7bb).1
private def s250 : State := .scan 64827 112040 11 5
private def z250 : Certificate := (decode 4096 0x47f9bdef1ef00ff5555603fbb3c7bcf1e3def1ef07bc78f3c78f783cf3c3c1ef07bc79e3c3cf79e07bd55555555555555555555745feecf3c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaab9cff7603c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe4ff76079e0f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1ef555555555555555555555555555555555555555751feecf1ef078f1e3c3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef555555555555555555555555555555555555555560f783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc3d55555555555555555555555555555555555556781e03cf79e03c783de78f0f1e3cf1e1e78783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e03cf1e03c783de78f0f1e3cf1e1e787bd5555555555555555555555559e00783de78f0f1e3cf1e7aaaaaaaaaaaaaaab00f79e3c3c78f3c7bd555555555555583de78f07b7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab01fdd8f1ecf7f555555564fbb35fd555eeede7bcf78f3d555c1fbb3de78f1ef1e79ec79ef555555555564fbb1ef1e7bdf6bf76079ef55599fbb1e1e7bc79e3c3cf55555555607eec3cf78f3cf55555560f78f3c7879ef5555555559e1e78f0f3d55555560f1e1e7aaaaab7aaaaaaaaaaaaade3cf7bc3cf7bd5557a7eec3cf1e1e7bdeaaaaaaba3f763c3c79ef1e78f0f3def555555555556f07bc79e3c3c7b7aaaaaaaaac78f3c7879eaaaaaaac3cf0f7b2bf761e7aaaaaaac1e0f3deab73f761e7aaaaab7aaaaaaaaaaaab27f55555599e63fab35f99f9f555).1
private def s251 : State := .scan 453789 784320 17 5
private def z251 : Certificate := (decode 4096 0x1ef3c78f5bd55566f3c7bde3de3cf78f3c7879e7b3def5555555555555572fbb1ef3c78f78f3de1e1e7bcf7bd55555e9fbb3c7879eaaaaaaaaaaaaaac9f767bcf1e3cf6f5555555566f1e7bcf1e3de3c3dd1fbb378f3c7879ef3deaaaaaaacf5555555555563cf1e3de3cf0f3deaab07bd5bd55555555566f078f78f3cf6f555555598f1ef555555563c79e3c7879ef1ef55555bd555559bcf3d555bd555559bcf1ef3d6f55663de3def3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaae2fdd83c3deaaae4fdd9bc79ef1ef555607eecc7878f7aab37aaaaaaab1e3de3cf78f7aaaaab37dd9bcf1ef555563deb37aaab378f3c78f78f7aaaaaf9f766f3d559ef3deab37aaadeaac7bc78f66f56f55bd6f1e79bd5bd56f5bd555).1
private def s252 : State := .scan 76690341 143530560 31 4
private def z252 : Certificate := (decode 4096 0x78f79e3de0f78f1e78f1ef07bcf07bdeaae53fdd80f79e03c787aaaaaaaab58ff76079e3de0f01e7bcf01eaaaaaaaaaaaab50ff7678f3c7bc79ef0780f3de787aaaaaaaaaaaaaaab40ff760f1e3c7879ef0780f7aaaaaaaaab07bc1e03deaaaaaaab3c0f07aaaaac3d55555555555555555555555555555555555555556f7eecf787ba3f7663c3c79ef55566f1e7bcf3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafc7f763de0f78f1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaab21fdd9e3c3cf79e3c079e3de0f7bd555555555567803cf55bd5555555555555559ef1e0f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaaad6fdd9e3c3cf79e3c079e7aaaaaab3c1eaaaaaaaaaaaac1e3c3cf79e3c1eaaadeaaaaaaab7aaaaaaaaaaaab1e3cf78f3d555607eecde78f0f7acde3cf78f3c7879ef3de780f7aaaaaaaaaaaab3cf555559ef1ef555555555558f3c78f783c3deab0f6f5556787bd56f5555555566f078f783cf6f559ef555555663c79bd5555555).1
private def s253 : State := .scan 1388140551 2635334400 43 3
private def z253 : Certificate := (decode 4096 0x1e78f1e3c7879ef3de780f7aaaaaaaaaaaaf8fdd878f3c7879ef3def555555555787eecf0f3c7879ef555555560f7ab7aaaaaaaaab1e3de0f78f1ef55555555603fbb3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaaaeefdd8f0f1e1e7bcf79e03cf3d555555555555627eecf1e1e7bcf79e03deaaaaaaaaaaabe3f7679e3c3cf79ef3c1eaaaaaaaaaab63f76f3c7879ef3de783d55555555556c7eec7bde3cf1e1e7bcf7aaaaaaaaab43f763c79e3c3cf7aaaaaaaacc3cf1e1ef55555563cf1e1ef55555563cf3d567bd555555555583c3c79e3c3cf79ef7aaaaaaaaabc3f76f07bc79ef55556787bd561edeaaaaaaaac7878f3c7879ef3deaaaaaaaabc3f766f3de3cf1e1e7bd55555555c1fbb1e7bc79e7aaaaac78f7aab378f3d558f7b7aaaaaaaab1e03cf7bd55587b7aab78f3de7aaaacf567b3d6f55555).1
private def s254 : State := .power 60353937 109805600 23 1 3
private def z254 : Certificate := (decode 4096 0x3c7bc79ef3d5555563de3de3cf1ec97f763cf1e1e79e03cf1ef07bc78f3cf555555555555557d7eecf1e03cf1ef07bc78f3cf55555555555555567803c7bc1ef7aaaaaab7aaaaaaaaaaaaaaaaaab57dd8f3de78f1e0f3de7bcf01e78f783deaaaaaaaaaaaaaab33f760f1e1e7bcf79e03deaaaaaaaaaaabe3f767879e3c3cf79ef7aaaaaaaaab1e7aaaaaaaaaacf1e3c0f7ab7aadeaaaaaaaaab1ef78f78f3de1ef1e3cf3d55555c8feecf1e1e78f79e03cf1ef07bc78f5555555555555559e3c079e3de0f7bd555555555567803c7bd556f5555555555555555555cbeec78f783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f78f5555555555555555555555555555555555555555555555555555555555555661feede3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab99fdd9ef7bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555c8feec79e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaabfbf76787b307bdc5fbb33de7bcf01e78f783def5555555555555bcf79e03cf1ef07bdeaaaaaaaaaaaacf79e03cf1ef1eaaaaaaaab3c03dbd55555555555555555557cfbb1e7bcf78f3cf555763fbb1e0f3de7bcf01e78f783def555555555555556e7eec1e7bcf79e03cf1ef1eaaaaaaaaaaaaaccfdd879e3c3cf79ef3c1eaaaaaaaaaab63f767879e3c3cf79ef7aaaaaaaaab078f0f3deaaaaab3d55555555559beaaaab).1
private def s255 : State := .power 3176523 5490280 19 1 4
private def z255 : Certificate := (decode 4096 0x1e78f78f3c79eab07ab1ef555555558f0f3c78f5567bd55558f7aaaaacf1ef3de3cf783de07bd555582feecf1e1e78f3c7bc1ef1e3cf1e3de0f7bd55555555555555555ddfbb3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaab9bf76780f3c7bc3d5555555555555555555555ebeec79ef3c78f1ef3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaaac2fdd83c3cf79ef3c079e3deaaaaaaaaaaaab53f7679e78f0f3de7bcf07aaaaaaaaaaad8fdd83c7879ef3def555555559eaaaaaaaaab3c78f03de3d5567bdeaaacf555555555563c7ac79ef3c79ef1e7bd55555bbeec787b7aaaab3c7ab7aaaab1ef555559f1ef1e7bc3de3cf78f7aaaaaaf5f763cf55567bd55558f3def3de3cf1e1ef5555555581fbb1ef1e7bc7bd555559beec787b7aaaaacc0f78f3de3d555556afbb1e7aaab07bc79ef1eaaaaab57ddbc7bc79ef3d5555572fbb03deab31eaaab07ab1ef55bd55558f3deacc1eb7acdeaaaaab).1
private def s256 : State := .scan 918015147 1685515960 23 4
private def z256 : Certificate := (decode 4096 0x78f78f3def5555563def0f3de7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaaaaaabd3f763de3cf78f3c7879e78f1e78f1ef07bcf7aaaaaaaaaaaad47f7679e0f78f1e78f1ef07bdeaaaaaaaaaaaaab21fdd9e00f1ef07bc78f3cf555555555559e3de0f0f1e7bd555581e7bd5561edeaaaaaaaaaaaaaaaaaaaaaaaaabb7dd9ef3c7bc79e78f3c78f783de7bc0f5555555555555763fbb07bc1ef1e3cf1e3de0f79ef03d555555555555555555683fbb3c7879e3de780f3c7bc1ef1e3d55555555555555678f01e78f783deaaaaaaaaaacf0079eab7aaaaaaaaaaaaaaaaaaab17dd9e3c7879e3cf1e1e7bcf79e1eaaaaaaaaaaba3f760f1e1e7bcf7aaaaaaab3d555558f3c0f7ab7aadeaaaaaaaaaaaab1e0f67aab1e7bc3d58efeecf3c78f783de7bc0f03cf79e3deaaaaaaaaaaaaaaaaaab89fdd8f0f3de7bcf01e78f783de3c7aaaaaaaaaaaaaaaabf3f76f1e7bc1e3c3cf79ef555555567aaaaaaaaaaab3de7bcf79e03cf1ef07bc78f3cf55555555555555555a5fbb1e1ef1e78f0f3de7bd555555555a1fbb78f3c3deab1ef555555555678f1ef1e79edeaaaaaab1e3d55555563cf79ef3de3cf1e1e7bd55555555607eec7878f3def5555879ef555bd5555678f1ef7aaaadeaab3de7bd5bd55555).1
private def s257 : State := .scan 3176523 5490280 17 5
private def z257 : Certificate := (decode 4096 0xf78f3de7bd5557deedef1e7bde1e7bcf79e03cf1ef07bc78f7aaaaaaaaaaaaaaaaaaaf4fdd9e79e3c3cf79ef3c079e3de0f781ef558f7aaaaaaaaaaaaaaaaaaaaaae8fdd8f0f1e7bc79e3c3cf1e3de0f78f1e79eaaaaaaaaaafefdd9e0f3c7bc1ef1e3cf3d555555555555edfbb3c01e3de0f78f1ef555555555678f783def5555555555555555555555561e7bc07bdeaaf67f7678f0f3c1e78f783de3c79e7aaaaaaaaaaaabdbf7679e03cf1ef07bc78f3deaaaaaaaaaaaaabebf767803c7bc1ef1e3d5555555560f783de3c7aaaaaaaac3c1ef7aaaac0f7aaac3d5555555555555555555558f3c0f3c7bc1ef1e3cf3d55555555555ddfbb3c7879e3de780f3c7bc1ef5555555555559e3c079e3deaaaaaaacf03d55555555555560f1e1e78f79e03cf3d5555555678f01ef555559eaaaaaaaacf1e1e7bd555555555555555555d7bb1fab37c1e07bcf55679edeaaac7bd55563de3cf79e3de3deaaaac5f76f55bd563deaaab1e3d63cf78f1ef555f3eedeab7aac79e3c7bc7bd55557cfbb37bc78f7aaab67dd9e3cf555678f56f5559ef3cf559eacde7adeaaac79e6f56f55558f555).1
private def s258 : State := .scan 536832387 1004721240 37 4
private def z258 : Certificate := (decode 4096 0x3cf7bc79ef1e78f0f0f78f1e78f1ef07bdeaaaaaaaaaaab11fddbcf0f783de3c79e3c7bdeaaaaaaaaaaaae07f763cf1ef07bc78f3cf55555555555bdfbb0078f783de3c79e7aaaaaaaaaaac1ef07bc78f3cf55555555558783de3c79ef55555555bc0f1e3cf7aaaaac3c7bd55581eadeaaaaaaaaaaaaaaaaaaaaaaaaedf7678f78f3de0f1e3de0f79ef1eaaaaaaaaab89fdd9e3c3cf79e3c079e3de0f78f1e79eaaaaaaaaaaaaaaacf0078f783deaaaaab3c7aaaaaaaaaaaaaaaaaaaab57dd8f0f079e3de0f78f1e78f1ef07bcf7bd555555555555555555777eecf7879ef3de780f3c7bc1ef1e3d5555555555555555f9fbb3c7879ef3cf6f5555555555555bc1ef078f0f3de7bcf01ef555555555555678f0f3d555555559ef07adeaaaaaaaaaab3de78f1ef03de0f78f1e78f1ef07bcf78f555555555555555555c0feecf00f3c7bc1ef1e3cf1e3de0f79ef5555555555555555555558dfbb0f3de780f3c7bc1ef1e3cf3d5555555555555555697eecf1e1e7bcf1e1eaab7aaaaaaaaaaaaaaaac78781e1e7bcf79e03cf1ef5555555555555727eecf1e78f0f3de7bcf07aaaaaaaaaaaba3f760f1e1e7bcf7aaaaaaab7aaaaab783c3cf1e1e7bd555555583deadeaaacf07b7aadeaaaaaaab078f783c3deab0f6f555678f5bd55555563c3cf56f555555).1
private def s259 : State := .scan 536832387 1004721240 23 4
private def z259 : Certificate := (decode 4096 0xf79e3c7bc1e03cf1ef07bd5555555556d7eecf1ef3de780f3c7bc7aaaaaaaaaaab0bf761e1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f7678f0f3de78f00f678f55555559e00f5bd55555555555555555555593eec79ec7bcf1ef07bc78f3d5555555556f7eecf79e1e7bcf79e03cf1ef07bc78f3cf555555555555555555555a9fbb3c79e3c3cf79ef3c079e3de0f0f1e7bd555581e7bd5560f7ab7aaaaaaaaaaaaaaaaaaaaaab23f763c3c79ef0f79ef7aab79fdd9e3c3cf79e01e78f783de3c79e7aaaaaaaaaaaaaac6fdd9e00f1ef07bc78f3deaaaaaaaaaacf1ef0f5555555555555555555555bc1e3cf1e3de0f79ef5555555557e3fbb0f07bc78f3c78f7bd5555555555643fbb3c7878f3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaade78f01e78f783def55555555555803cf1ef07bd555555555803cf559eaaaaaaaaaaaaaaab3c01e78f783de3c79e7aaaaaaaaaaaaad6fdd9e3c3c79ef3c079e3de3d55555555556f3c780f3cf555555600f7aaaac1eaaaaaaaaaaaac1e3c3c79ef3c07bd5555556f3c783d55581eab7aaaaaaaaacf1eaaaaaaaaaaaaaac7d555).1
private def s260 : State := .scan 34941753 65883360 37 4
private def z260 : Certificate := (decode 4096 0x79ef3c7879ef1ef555607eecde3cf78f3c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab08ff7678f0f3cf1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def55555555555555555555555555555555d8feecf79e00f1ef07bc78f3c78f783de7bc0f5555555555555555555559e3de0f0f1e79eaaaab03cf3d55583deadeaaaaaaaaaaaaaaaaaaaaaaaaab1e7bc78781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d5555555555555555555555555555555555555555574bfbb3c7879e3c7bc1ef1e3cf1e3de0f79ef03c0f555555555555555555555557f7eecf79e00f1ef07bc78f3cf555555555559e3de0f7bd5555555555555555555558f1eab378f3c7879e3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaab3de7803cf55bd5555555555559e3c3cf3dbd555555555555555567bcf1e3c3cf78f3c787aaaaaaaaac1ef1e78f0f3def55555555567879e3c3cf555555583cf55bd55555555566f078f783cf61f0bf7679eaaaab3c1e1ef557a7eecf5560f5bd5555555598f01e79ef627eec3dbd555560f0f7aac3dbd5559e0f6f55bd55566f1e3c7aacde3cf1e1e7bcf7aaaaaaaaac79e3c3deaaaab7aaab03d5bd66f1e7bd5bd56f55563c7bd66f1ef6f55bd56f55555555).1
private def s261 : State := .scan 1083194343 2108267520 67 3
private def z261 : Certificate := (decode 4096 0x1e78f0f3de3c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaaabecff767bcf0079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaed7f7678f783cf1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01ef5555555555555555555555555555555555d4feec3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad27f760f1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e3de0f1ef03c0f3de78f7bd5555555555559e03c0f3de78f7aaaaaaaaaab000f3deaaaacf5555555555555555555555555555555557c7eec3dd1fbb378f3c7879e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadf7f767bcf003de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79ef555555555555555555555555555555555555b4feecf1ef07878f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaab03cf1e3de0f79ef03c0f3de78f7bd55555555555555555555583c78f783de7bc0f03cf79ef5555555555555555559e3c7bc1e3de3d55679edeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e78f0f3c0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac97f767bcf00f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaab91fdd9e3de0f0f1e78f1ef07bcf781ef55555555555555563c1e3c7bc1ef3def555555555678f55555555555555555555555678f0f3c7bcf0078f783de3c79e7aaaaaaaaaaacf1ef07bdeaaaaaaaaaaaacf79e0f55555555555555).1
private def s262 : State := .scan 22235661 38432000 23 5
private def z262 : Certificate := (decode 4096 0x3c781e3c7bc7bd55558beedeab7aadeaac079e78f7aaf0fdd879ef1ef5555fbeec7878f7aab7aaaaaaab0787bc79ef7aaaaad5f760f1ef5556f5559e0f5bd5bd5556f1e1e7bcf79e03cf1ef07bd55555555555555667eec3dd1fbb379ef1e78f0f3deaaaaaaaae0fdd8f663cf55555563c1ef1e7bd5555abeecde78f78f7aaaab17dd9ef555878f7aad9f76f59bcf7ab7aaaac0f0f1ef555f3eedeab7aac783c7bc7bd55557cfbb33c78f7aaab67dd9e3deaab3cf5bd5560f3d567ab379eb7aaab1e79bd5bd555603d5bd61eac79ef56f55bd6f55).1
private def s263 : State := .scan 422477559 768640000 29 4
private def z263 : Certificate := (decode 4096 0xf7bcf79e3c7bc78f1eab3dbd555555555c3eec79e0f3de3deaaabf7dd8f0f1ef556f7aaaaac1e7aab7aaaaacf3de78f1ef0f67bdeaaaaaaaaae1f7679ef78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555a4feecf79e3de0f78f1e78f1ef07bcf781ef5555555555555555555556f7eec78f78f0f3de7bcf01ef55555555555627eede3def1e78f0f3de7bd555555555a1fbb3c3cf1e1ef55555560f7ab7aaaaaaaaaaab07dd8f1e3dec0fdd8f3d555663c79eaaac7edf76f1e7bc79ef555555dbeec78f7b7bd555560f563d5bd555561e783de3cf7bd5555ebeec79eaaacf7aaaab1e1ef607eec7bd9beec79eaaab303dead5f763cf55563eafbb78f78f3def5555572fbb1e7aaab07ab7b7aaaab07bd5983d6f59bd555).1
private def s264 : State := .scan 9716983857 18447360000 29 3
private def z264 : Certificate := (decode 4096 0x7bde3cf7bd55566fbb1ef1e03cf79e03c7bd5555555555691feecf78f3de78f783c78f1ef1e7bc1e03cf79e03d55555555555555555555555555566bfbb0f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac67f7678f0f3c079e3de0f78f1e78f1ef07bcf7bd55555555555555555555737eecf1e03cf1ef07bc78f3c78f7bd5555555555555555559e00f1ef07bc78f5555555559e3d55555555555555555555abeedef1ef1ef5555cbeec78f783c079ef3c078f07bdeaaaaaaaaaaaaaaaab30ff76f1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f555555555555555555555555555555555555ccfeecf7bde3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaae47f760f1ef07bc78f3c78f783de7bc0f03d55555555555555555555555fdfbb3c7878f3de780f3c7bc1ef7aaaaaaaaaaaaac7bcf01e78f783def555555555555678f01e78f78f5555555559e01edeaaaaaaaaaaaaaaaaaaabe7dd8f1e78f1ef7aaaaab31e3cf555679e78f783de3c79e3c7bc1ef3de07bd555555555555555555555777eec78f3c7879ef3de780f7aaaaaaaaaaaaf8fddbde78f0f3de7bcf07aaaaaaaaaaad8fdd8f7bc79e3c3cf79ef555555555687eecf0f3c787bd55555583deadeaaaaaaaaac1e7aab1e3de7bc79e3c3cf7aaaaaaaab83f763cf78f3deaaaacf0f7aac7bd555555558f1ef1e7bdeaaadeb7bdbd55555555).1
private def s265 : State := .scan 22235661 38432000 17 5
private def z265 : Certificate := (decode 4096 0x1ef7bc79ef0f747eec7878f3de7aaaab0f3de7aaaac79eaaaaaaaaaaebdd9e3de3de3cf78f555576fbb3c78f78f3de3cf555555558beecf1e3c3cf1ef5d1fbb0f6f555558f3cf6f55555555555558f79e3de3cf78f3d555555562fbb1ef79e3c7bc79ef07bd59eaaaaaaaaaaf1f7678f1e3c7bd7c7eec79e1ef5587b7aaaaaaaaab3c78f55555556f07bcf1e1ef7e7eede3cf787b7aaaaaaaaaaacf0fa5fbb1e1ef1e7bd555a1fbb78f3c3deab1ef55555555560f1ef1e79edeaaaaaab1e3d55555560f0f3de3cf7aaaab03f763c3c79ef7aaaac3cf7aaadeaaaab078f7bd5556f5559e3deadeaaaaaab379e3de7bc79ef1eaaaaaf5f763cf1e3c7bc3d9e7bdb1fbb0f6f555555555678f1e07bc7aaacf7bd5559eaaaaaaaaaac7bcf79e3c7bc3d9e79ef56c7eec3dbd5555555555a3eec79e3c78f0f3def5556f555559eaaaac3cf03cf78f3deaaaaaddf763c3dbd555583d5bd55559eaaab3c7bc7bc79ef3d55555abeec79e3c78f787f8fdd9e1ef55bd5555555678f1e07bd5bd56f555555555597eac3f5567d5).1
private def s266 : State := .scan 244592271 461184000 31 4
private def z266 : Certificate := (decode 4096 0xf79ef3c78f783c7879ef3de780f3c7bc1e78f783de7bdeaaaaaaba9fdd878f1ef07bcf7bd55555555a4feec1e3c7bc1ef3deaaaaaaaab3c7aaaaaaaaaaaaaaaaaaaaaaaf8fdd9e1e78f0f3de7bcf003de0f79ef03d555555556d3fbb3c7bc1e1e3cf1e3de0f79ef55555555555581e78f1ef07bdeaaaaaaaaac1e3c7bdeaaaab3c7aaaaaaaaaaaaaaaaaaaaaaaaac1e3c3cf03deaac97f767bcf00f78f1e78f1ef07bcf7bd555555555555723fbb3c7bc1e1e3cf1e3def555555558f079eab3cf555555555555555555555559e3c3cf1ef3c01e3de0f78f1e79eaaaaaaaaaab3c7bc1ef7aaaaaaaaaaaab3de783d555555555555555555555c3eec79ef3c78f78f3de3cf1e1e79e3cf1e3de0f79ef03c0f5555555555555555763fbb3de7803c7bc1ef1e3cf1e3de0f79ef03d55555555555555555555678f783c3c79e7aaaaac0f3cf55560f7ab7aaaaaaaaaaaaaaaaaaaaaaaaaac1ef01e079ef3c7bdeaaaaaaaaae97f7678f0f3c78f783de3c79e3c7bc1ef3de07bd555555555555555555557f7eecf79e00f1ef07bc78f3cf555555555559e3de0f7bd5555555555555555555559ef078f0f3c7bcf01e78f783de3c79ef555555555555555567bcf0079eab7aaaaaaaaaaaab3c7879e7b7aaaaaaaaaaaaaaaaac79ef559bcf1e3c0f0f3c7879ef3deaaaaaaaab078f0f7aaaaadeaaacf03deadeab7aaab0783dbd56f55bd555555555).1
private def s267 : State := .power 27 40 7 7 5
private def z267 : Certificate := (decode 4096 0x79ef6f3cf67aaaacf799ef3c7beafbb0f5f3eec79e3c79eaaac1e7aab1ef5555555581e7bcf1e7aaaaab07dd8f3c78f5560f56f55555879e1ef72fbb1eaacf7aaaab7aaab0079e7e0fdd9e3cf55555560f1e3deaac5f76f55bd5581e3c7bd5561eb7aaacf3dbd5558f555603d5bd6f5555559ef3deaab3cf7ae3dd9bdef1ef1eaaac07f7678f79eb27dd99faaabdddbcf7bcf7bd5607eecf79e3c7bc79eaaaaaab27dd8f78f3de78f1ef07bdeab3def555555555556f1e7bc1eb23f763c3c79ef7aaaade0f79eaacf555555555583cf1e7bc7aaaabb7dd83de3cf78f555555abeec7878f3deaaade0f78f7aaab7aaaaaaaacf03c7bc79ef7aaaaaaac7878f3c7bd747eec7bd55555bc1e7b7aacf3dbd555555560f1ef07bdeab7aaaaab1e1e7ab7aaaaaaaaaaaaccfaab).1
private def s268 : State := .power 27 40 7 3 5
private def z268 : Certificate := (decode 4096 0xdfe7bf1eecf1ef7bdcbeec3cf1eaac9f767bdeaaaaab8f766f7bc7bc1ef1e3cf1e3de0f79ef03c0f3de7bd5555555555555555555555555603fbb3c7bde7bcf1e3de57faaaaaaab87dd85feaaaabdddbdeccf7bcf78f3c7879ef3de780f3deaaaaaaaaaaaaaaaac0fddb3fd55993fd559e78f787bd93eecf79eaaaaaae3dd999bcf79ef93eec7bc79ef3deaaaab0f3de7bd555583def559ef7aaaaaaaaccf79e3e3fd5555983fd55b7f597f3c78f3de3cf1e1e7bcf79e00f5bd5555555555555555bbeecdef1ef1e3cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab35fdd9f3faaaaae5f763def3c78f783faaaaaabc7ddafd555571eecde7ef776fab).1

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
  fcheck_sound z2 s2 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h3 : s3.Closed :=
  fcheck_sound z3 s3 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h4 : s4.Closed :=
  fcheck_sound z4 s4 [s3] ⟨h3,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h5 : s5.Closed :=
  fcheck_sound z5 s5 [s0,s1,s2,s4] ⟨h0,⟨h1,⟨h2,⟨h4,True.intro⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z9 s9 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h10 : s10.Closed :=
  fcheck_sound z10 s10 [s8,s9] ⟨h8,⟨h9,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h11 : s11.Closed :=
  fcheck_sound z11 s11 [] True.intro (by decide +kernel)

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
  fcheck_sound z14 s14 [] True.intro (by decide +kernel)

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
  fcheck_sound z17 s17 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h18 : s18.Closed :=
  fcheck_sound z18 s18 [s14,s15,s16,s17] ⟨h14,⟨h15,⟨h16,⟨h17,True.intro⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z21 s21 [s19,s20] ⟨h19,⟨h20,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z24 s24 [s23] ⟨h23,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h25 : s25.Closed :=
  fcheck_sound z25 s25 [s22,s24] ⟨h22,⟨h24,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z30 s30 [s29] ⟨h29,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z33 s33 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h34 : s34.Closed :=
  fcheck_sound z34 s34 [s33] ⟨h33,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h35 : s35.Closed :=
  fcheck_sound z35 s35 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h36 : s36.Closed :=
  fcheck_sound z36 s36 [s32,s34,s35] ⟨h32,⟨h34,⟨h35,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h37 : s37.Closed :=
  fcheck_sound z37 s37 [s6,s7,s10,s11,s12,s13,s18,s21,s25,s26,s27,s28,s30,s36] ⟨h6,⟨h7,⟨h10,⟨h11,⟨h12,⟨h13,⟨h18,⟨h21,⟨h25,⟨h26,⟨h27,⟨h28,⟨h30,⟨h36,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z40 s40 [s39] ⟨h39,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z43 s43 [s42] ⟨h42,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h44 : s44.Closed :=
  fcheck_sound z44 s44 [s38,s40,s41,s43] ⟨h38,⟨h40,⟨h41,⟨h43,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h45 : s45.Closed :=
  fcheck_sound z45 s45 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h46 : s46.Closed :=
  fcheck_sound z46 s46 [s45] ⟨h45,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z49 s49 [s48] ⟨h48,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h50 : s50.Closed :=
  fcheck_sound z50 s50 [] True.intro (by decide +kernel)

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
  fcheck_sound z54 s54 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h55 : s55.Closed :=
  fcheck_sound z55 s55 [s54] ⟨h54,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h56 : s56.Closed :=
  fcheck_sound z56 s56 [s50,s51,s52,s53,s55] ⟨h50,⟨h51,⟨h52,⟨h53,⟨h55,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h57 : s57.Closed :=
  fcheck_sound z57 s57 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h58 : s58.Closed :=
  fcheck_sound z58 s58 [s57] ⟨h57,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h59 : s59.Closed :=
  fcheck_sound z59 s59 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h60 : s60.Closed :=
  fcheck_sound z60 s60 [s56,s58,s59] ⟨h56,⟨h58,⟨h59,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h61 : s61.Closed :=
  fcheck_sound z61 s61 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h62 : s62.Closed :=
  fcheck_sound z62 s62 [s61] ⟨h61,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h63 : s63.Closed :=
  fcheck_sound z63 s63 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h64 : s64.Closed :=
  fcheck_sound z64 s64 [s63] ⟨h63,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z68 s68 [s66,s67] ⟨h66,⟨h67,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h69 : s69.Closed :=
  fcheck_sound z69 s69 [] True.intro (by decide +kernel)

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
  fcheck_sound z72 s72 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h73 : s73.Closed :=
  fcheck_sound z73 s73 [s72] ⟨h72,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h74 : s74.Closed :=
  fcheck_sound z74 s74 [s69,s70,s71,s73] ⟨h69,⟨h70,⟨h71,⟨h73,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h75 : s75.Closed :=
  fcheck_sound z75 s75 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h76 : s76.Closed :=
  fcheck_sound z76 s76 [s75] ⟨h75,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h77 : s77.Closed :=
  fcheck_sound z77 s77 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h78 : s78.Closed :=
  fcheck_sound z78 s78 [s64,s65,s68,s74,s76,s77] ⟨h64,⟨h65,⟨h68,⟨h74,⟨h76,⟨h77,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z81 s81 [s79,s80] ⟨h79,⟨h80,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h82 : s82.Closed :=
  fcheck_sound z82 s82 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h83 : s83.Closed :=
  fcheck_sound z83 s83 [s82] ⟨h82,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h84 : s84.Closed :=
  fcheck_sound z84 s84 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h85 : s85.Closed :=
  fcheck_sound z85 s85 [s84] ⟨h84,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h86 : s86.Closed :=
  fcheck_sound z86 s86 [s85] ⟨h85,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z90 s90 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h91 : s91.Closed :=
  fcheck_sound z91 s91 [s89,s90] ⟨h89,⟨h90,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h92 : s92.Closed :=
  fcheck_sound z92 s92 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h93 : s93.Closed :=
  fcheck_sound z93 s93 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h94 : s94.Closed :=
  fcheck_sound z94 s94 [] True.intro (by decide +kernel)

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
  fcheck_sound z98 s98 [s91,s92,s93,s95,s97] ⟨h91,⟨h92,⟨h93,⟨h95,⟨h97,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h99 : s99.Closed :=
  fcheck_sound z99 s99 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h100 : s100.Closed :=
  fcheck_sound z100 s100 [s98,s99] ⟨h98,⟨h99,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h101 : s101.Closed :=
  fcheck_sound z101 s101 [s100] ⟨h100,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h102 : s102.Closed :=
  fcheck_sound z102 s102 [s78,s81,s83,s86,s87,s101] ⟨h78,⟨h81,⟨h83,⟨h86,⟨h87,⟨h101,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h103 : s103.Closed :=
  fcheck_sound z103 s103 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h104 : s104.Closed :=
  fcheck_sound z104 s104 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h105 : s105.Closed :=
  fcheck_sound z105 s105 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h106 : s106.Closed :=
  fcheck_sound z106 s106 [s103,s104,s105] ⟨h103,⟨h104,⟨h105,True.intro⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z109 s109 [s5,s37,s44,s46,s47,s49,s60,s62,s102,s106,s107,s108] ⟨h5,⟨h37,⟨h44,⟨h46,⟨h47,⟨h49,⟨h60,⟨h62,⟨h102,⟨h106,⟨h107,⟨h108,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z112 s112 [s111] ⟨h111,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h113 : s113.Closed :=
  fcheck_sound z113 s113 [s110,s112] ⟨h110,⟨h112,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h114 : s114.Closed :=
  fcheck_sound z114 s114 [] True.intro (by decide +kernel)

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
  fcheck_sound z117 s117 [s114,s115,s116] ⟨h114,⟨h115,⟨h116,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h118 : s118.Closed :=
  fcheck_sound z118 s118 [] True.intro (by decide +kernel)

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
  fcheck_sound z121 s121 [s118,s119,s120] ⟨h118,⟨h119,⟨h120,True.intro⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z130 s130 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h131 : s131.Closed :=
  fcheck_sound z131 s131 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h132 : s132.Closed :=
  fcheck_sound z132 s132 [s131] ⟨h131,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h133 : s133.Closed :=
  fcheck_sound z133 s133 [s127,s128,s129,s130,s132] ⟨h127,⟨h128,⟨h129,⟨h130,⟨h132,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h134 : s134.Closed :=
  fcheck_sound z134 s134 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h135 : s135.Closed :=
  fcheck_sound z135 s135 [s134] ⟨h134,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z138 s138 [s137] ⟨h137,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z141 s141 [s140] ⟨h140,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h142 : s142.Closed :=
  fcheck_sound z142 s142 [s133,s135,s138,s141] ⟨h133,⟨h135,⟨h138,⟨h141,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h143 : s143.Closed :=
  fcheck_sound z143 s143 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h144 : s144.Closed :=
  fcheck_sound z144 s144 [s143] ⟨h143,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h145 : s145.Closed :=
  fcheck_sound z145 s145 [s144] ⟨h144,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h146 : s146.Closed :=
  fcheck_sound z146 s146 [s145] ⟨h145,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z149 s149 [s148] ⟨h148,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h150 : s150.Closed :=
  fcheck_sound z150 s150 [s149] ⟨h149,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z153 s153 [s152] ⟨h152,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h154 : s154.Closed :=
  fcheck_sound z154 s154 [s153] ⟨h153,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h155 : s155.Closed :=
  fcheck_sound z155 s155 [s154] ⟨h154,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h156 : s156.Closed :=
  fcheck_sound z156 s156 [s155] ⟨h155,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z159 s159 [s142,s146,s151,s156,s158] ⟨h142,⟨h146,⟨h151,⟨h156,⟨h158,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h160 : s160.Closed :=
  fcheck_sound z160 s160 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h161 : s161.Closed :=
  fcheck_sound z161 s161 [s113,s117,s121,s122,s123,s126,s159,s160] ⟨h113,⟨h117,⟨h121,⟨h122,⟨h123,⟨h126,⟨h159,⟨h160,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z164 s164 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h165 : s165.Closed :=
  fcheck_sound z165 s165 [s164] ⟨h164,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z168 s168 [s166,s167] ⟨h166,⟨h167,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h169 : s169.Closed :=
  fcheck_sound z169 s169 [s168] ⟨h168,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z172 s172 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h173 : s173.Closed :=
  fcheck_sound z173 s173 [s171,s172] ⟨h171,⟨h172,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z177 s177 [s175,s176] ⟨h175,⟨h176,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h178 : s178.Closed :=
  fcheck_sound z178 s178 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h179 : s179.Closed :=
  fcheck_sound z179 s179 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h180 : s180.Closed :=
  fcheck_sound z180 s180 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h181 : s181.Closed :=
  fcheck_sound z181 s181 [s178,s179,s180] ⟨h178,⟨h179,⟨h180,True.intro⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z184 s184 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h185 : s185.Closed :=
  fcheck_sound z185 s185 [s181,s182,s183,s184] ⟨h181,⟨h182,⟨h183,⟨h184,True.intro⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z189 s189 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h190 : s190.Closed :=
  fcheck_sound z190 s190 [s188,s189] ⟨h188,⟨h189,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h191 : s191.Closed :=
  fcheck_sound z191 s191 [s174,s177,s185,s186,s187,s190] ⟨h174,⟨h177,⟨h185,⟨h186,⟨h187,⟨h190,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h192 : s192.Closed :=
  fcheck_sound z192 s192 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h193 : s193.Closed :=
  fcheck_sound z193 s193 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h194 : s194.Closed :=
  fcheck_sound z194 s194 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h195 : s195.Closed :=
  fcheck_sound z195 s195 [s192,s193,s194] ⟨h192,⟨h193,⟨h194,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h196 : s196.Closed :=
  fcheck_sound z196 s196 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h197 : s197.Closed :=
  fcheck_sound z197 s197 [s196] ⟨h196,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h198 : s198.Closed :=
  fcheck_sound z198 s198 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h199 : s199.Closed :=
  fcheck_sound z199 s199 [s198] ⟨h198,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h200 : s200.Closed :=
  fcheck_sound z200 s200 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h201 : s201.Closed :=
  fcheck_sound z201 s201 [s199,s200] ⟨h199,⟨h200,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h202 : s202.Closed :=
  fcheck_sound z202 s202 [s195,s197,s201] ⟨h195,⟨h197,⟨h201,True.intro⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z208 s208 [s207] ⟨h207,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h209 : s209.Closed :=
  fcheck_sound z209 s209 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h210 : s210.Closed :=
  fcheck_sound z210 s210 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h211 : s211.Closed :=
  fcheck_sound z211 s211 [s208,s209,s210] ⟨h208,⟨h209,⟨h210,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h212 : s212.Closed :=
  fcheck_sound z212 s212 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h213 : s213.Closed :=
  fcheck_sound z213 s213 [s212] ⟨h212,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z216 s216 [s215] ⟨h215,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z219 s219 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h220 : s220.Closed :=
  fcheck_sound z220 s220 [s217,s218,s219] ⟨h217,⟨h218,⟨h219,True.intro⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z223 s223 [s221,s222] ⟨h221,⟨h222,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h224 : s224.Closed :=
  fcheck_sound z224 s224 [s223] ⟨h223,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h225 : s225.Closed :=
  fcheck_sound z225 s225 [s204,s206,s211,s213,s214,s216,s224] ⟨h204,⟨h206,⟨h211,⟨h213,⟨h214,⟨h216,⟨h224,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z229 s229 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h230 : s230.Closed :=
  fcheck_sound z230 s230 [s228,s229] ⟨h228,⟨h229,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h231 : s231.Closed :=
  fcheck_sound z231 s231 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h232 : s232.Closed :=
  fcheck_sound z232 s232 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h233 : s233.Closed :=
  fcheck_sound z233 s233 [s231,s232] ⟨h231,⟨h232,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h234 : s234.Closed :=
  fcheck_sound z234 s234 [s227,s230,s233] ⟨h227,⟨h230,⟨h233,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h235 : s235.Closed :=
  fcheck_sound z235 s235 [] True.intro (by decide +kernel)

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
  fcheck_sound z240 s240 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h241 : s241.Closed :=
  fcheck_sound z241 s241 [s237,s238,s239,s240] ⟨h237,⟨h238,⟨h239,⟨h240,True.intro⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z244 s244 [s241,s242,s243] ⟨h241,⟨h242,⟨h243,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h245 : s245.Closed :=
  fcheck_sound z245 s245 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h246 : s246.Closed :=
  fcheck_sound z246 s246 [s244,s245] ⟨h244,⟨h245,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h247 : s247.Closed :=
  fcheck_sound z247 s247 [s246] ⟨h246,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h248 : s248.Closed :=
  fcheck_sound z248 s248 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h249 : s249.Closed :=
  fcheck_sound z249 s249 [s248] ⟨h248,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h250 : s250.Closed :=
  fcheck_sound z250 s250 [s173,s191,s202,s225,s226,s234,s235,s247,s249] ⟨h173,⟨h191,⟨h202,⟨h225,⟨h226,⟨h234,⟨h235,⟨h247,⟨h249,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z254 s254 [s253] ⟨h253,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h255 : s255.Closed :=
  fcheck_sound z255 s255 [s254] ⟨h254,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h256 : s256.Closed :=
  fcheck_sound z256 s256 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h257 : s257.Closed :=
  fcheck_sound z257 s257 [s255,s256] ⟨h255,⟨h256,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h258 : s258.Closed :=
  fcheck_sound z258 s258 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h259 : s259.Closed :=
  fcheck_sound z259 s259 [s258] ⟨h258,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z263 s263 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h264 : s264.Closed :=
  fcheck_sound z264 s264 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h265 : s265.Closed :=
  fcheck_sound z265 s265 [s262,s263,s264] ⟨h262,⟨h263,⟨h264,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h266 : s266.Closed :=
  fcheck_sound z266 s266 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h267 : s267.Closed :=
  fcheck_sound z267 s267 [s265,s266] ⟨h265,⟨h266,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h268 : s268.Closed :=
  fcheck_sound z268 s268 [s109,s161,s162,s163,s165,s169,s250,s251,s252,s257,s259,s260,s261,s267] ⟨h109,⟨h161,⟨h162,⟨h163,⟨h165,⟨h169,⟨h250,⟨h251,⟨h252,⟨h257,⟨h259,⟨h260,⟨h261,⟨h267,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem close0 : (State.power 27 40 7 3 5).Closed := h268

end OddWeirdThreeEightSevenCubedCertificateArithmetic

private theorem sameNumbers {oldN : List (ℕ×ℕ) → ℕ}
    (step : ∀ x xs, oldN (x::xs) = x.1^x.2*oldN xs) (empty : oldN [] = 1)
    (xs : List (ℕ×ℕ)) : oldN xs = OddWeirdThreeEightSevenCubedCertificateCoordinates.number xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih => rw [step,OddWeirdThreeEightSevenCubedCertificateCoordinates.number_cons,ih]

private theorem sameDivisorSums {oldS : List (ℕ×ℕ) → ℕ}
    (appendEq : ∀ xs ys, oldS (xs++ys) = oldS xs * oldS ys) (empty : oldS [] = 1)
    (one : ∀ x, oldS [x] = OddWeirdThreeEightSevenCubedCertificateCoordinates.divisorSum [x])
    (xs : List (ℕ×ℕ)) : oldS xs = OddWeirdThreeEightSevenCubedCertificateCoordinates.divisorSum xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih =>
    calc
      oldS (x::xs) = oldS [x]*oldS xs := appendEq [x] xs
      _ = OddWeirdThreeEightSevenCubedCertificateCoordinates.divisorSum [x] *
          OddWeirdThreeEightSevenCubedCertificateCoordinates.divisorSum xs := by rw [one,ih]
      _ = _ := (OddWeirdThreeEightSevenCubedCertificateCoordinates.divisorSum_append [x] xs).symm

private theorem sameTerminalSums {oldS : ℕ → ℕ → ℕ}
    (step : ∀ p e, oldS p (e+1) = p*oldS p e+1) (empty : ∀ p, oldS p 0 = 1)
    (p e : ℕ) : oldS p e = OddWeirdThreeEightSevenCubedCertificateTerminal.powerSum p e := by
  induction e with
  | zero => exact empty p
  | succ e ih => rw [step,OddWeirdThreeEightSevenCubedCertificateTerminal.powerSum_succ_mul,ih]

private theorem transport (h : (OddWeirdThreeEightSevenCubedCertificateArithmetic.State.power 27 40 7 3 5).Closed) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  change OddWeirdThreeEightSevenCubedCertificateArithmetic.Power 27 40 7 3 5 at h
  intro a aLower
  have run := h a aLower
  intro xs hlen q e hexp fits candidate
  have localFits : OddWeirdThreeEightSevenCubedCertificateCoordinates.TailFits (7 + 2) (xs ++ [(q,e)]) := by
    generalize hp : ((7 + 2):ℕ) = p at fits ⊢
    generalize ht : xs ++ [(q,e)] = factors at fits ⊢
    clear hp ht
    induction factors generalizing p with
    | nil => trivial
    | cons head rest ih =>
      rcases head with ⟨r,k⟩
      rcases fits with ⟨lower,large,prime,odd,pos,tail⟩
      exact ⟨lower,large,prime,odd,pos,ih _ tail⟩
  have numberEq := sameNumbers OddWeirdThreeEightPrimeHigherSevenSplitCoordinates.number_cons (by rfl) xs
  have coordinateSumEq (p a : ℕ) := (OddWeirdThreeEightPrimeHigherSevenSplitCoordinates.powerSum_eq_sum p a).trans
    (OddWeirdThreeEightSevenCubedCertificateCoordinates.powerSum_eq_sum p a).symm
  have divisorEq := sameDivisorSums OddWeirdThreeEightPrimeHigherSevenSplitCoordinates.divisorSum_append (by rfl) (by
    rintro ⟨p,a⟩
    exact congrArg (fun s : ℕ => s*1) (coordinateSumEq p a)) xs
  have terminalEq := sameTerminalSums OddWeirdThreeEightPrimeHigherSevenSplitTerminal.powerSum_succ_mul (by intro p; rfl) q e
  obtain ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩ := candidate
  simp only [numberEq,divisorEq,terminalEq,coordinateSumEq]
    at noSubset lo deficient primeEq size positive small
  exact run xs hlen q e hexp localFits ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  exact transport OddWeirdThreeEightSevenCubedCertificateArithmetic.close0
