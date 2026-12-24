import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
The kernel checks this finite certificate by evaluating the exact integer
bounds and divisor subset residues at each leaf.

Checker, soundness proofs and transport by Maurizio Parton with Codex, taken from
the accepted proofs of the sibling steps. Uses the coordinate lemmas from #15985.
The certificate data below were generated with Claude Code.
-/

-- Credit: Maurizio Parton with Codex (checker, soundness proofs, transport)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H4.R1.H1.R1.H3.lean

namespace OddWeirdThreeEightElevenCertificateCoordinates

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


end OddWeirdThreeEightElevenCertificateCoordinates

namespace OddWeirdThreeEightElevenCertificateCoordinates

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

end OddWeirdThreeEightElevenCertificateCoordinates


/-
Tail bounds of the search calculus used by the certificate checker.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

Adapted from the verified Core module of the original search (itself extending H4,
PR #149992). This file uses it for `Power 189 320 11 1 4`.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdThreeEightElevenCertificateCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdThreeEightElevenCertificateCoordinates

namespace OddWeirdThreeEightElevenCertificateCoordinates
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

end OddWeirdThreeEightElevenCertificateCoordinates

namespace OddWeirdThreeEightElevenCertificateCoordinates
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

end OddWeirdThreeEightElevenCertificateCoordinates






namespace OddWeirdThreeEightElevenCertificateIntervals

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


end OddWeirdThreeEightElevenCertificateIntervals

namespace OddWeirdThreeEightElevenCertificateResidues

open OddWeirdThreeEightElevenCertificateIntervals Finset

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

end OddWeirdThreeEightElevenCertificateResidues


namespace OddWeirdThreeEightElevenCertificateTerminal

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

end OddWeirdThreeEightElevenCertificateTerminal

namespace OddWeirdThreeEightElevenCertificateArithmetic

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

end OddWeirdThreeEightElevenCertificateArithmetic

namespace OddWeirdThreeEightElevenCertificateFloors

open OddWeirdThreeEightElevenCertificateCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdThreeEightElevenCertificateArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdThreeEightElevenCertificateArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdThreeEightElevenCertificateFloors

namespace OddWeirdThreeEightElevenCertificateFloors

open OddWeirdThreeEightElevenCertificateCoordinates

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

end OddWeirdThreeEightElevenCertificateFloors

namespace OddWeirdThreeEightElevenCertificateFloors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdThreeEightElevenCertificateArithmetic.primeTest p = true := by
  change (if OddWeirdThreeEightElevenCertificateArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdThreeEightElevenCertificateArithmetic.primeTest p = true
  by_cases test : OddWeirdThreeEightElevenCertificateArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdThreeEightElevenCertificateArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdThreeEightElevenCertificateArithmetic.primeTest_true]
  · exact OddWeirdThreeEightElevenCertificateArithmetic.primeTest_true p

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

end OddWeirdThreeEightElevenCertificateFloors

namespace OddWeirdThreeEightElevenCertificateArithmetic

open OddWeirdThreeEightElevenCertificateCoordinates OddWeirdThreeEightElevenCertificateFloors Finset

private def Candidate (b s q e : ℕ) : Prop :=
  (¬ ∃ S⊆b.divisors,∑ d∈S,d = s*OddWeirdThreeEightElevenCertificateTerminal.powerSum q e-2*(b*q^e)) ∧
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdThreeEightElevenCertificateTerminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdThreeEightElevenCertificateTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdThreeEightElevenCertificateTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdThreeEightElevenCertificateTerminal.powerSum q e := by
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

private theorem close_common {a b n s p r : ℕ} (check : OddWeirdThreeEightElevenCertificateResidues.closed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*OddWeirdThreeEightElevenCertificateTerminal.powerSum q e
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
  exact candidate.1 (OddWeirdThreeEightElevenCertificateResidues.closed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

private theorem close_gcd {n s p r : ℕ} (check : OddWeirdThreeEightElevenCertificateResidues.closed n s=true) : Search n s p r :=
  close_common check (dvd_refl _) (dvd_refl _)

private theorem close_power_gcd {n s p e r : ℕ} (check : OddWeirdThreeEightElevenCertificateResidues.closed n s=true) : Power n s p e r := by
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
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdThreeEightElevenCertificateTerminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdThreeEightElevenCertificateTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdThreeEightElevenCertificateTerminal.checkTerminal_sound check current.2.1 current.2.2.1.le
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
  OddWeirdThreeEightElevenCertificateResidues.closed n s || OddWeirdThreeEightElevenCertificateTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdThreeEightElevenCertificateTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdThreeEightElevenCertificateTerminal.lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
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
      OddWeirdThreeEightElevenCertificateResidues.closed n s || decide (10^21 ≤ n*cachedMinimum p (r+1)) || decide (2*n ≤ s) ||
      decide (1<p ∧ s*cachedNumerator p (r+1) ≤ 2*n*cachedDenominator p (r+1))
  | .power n s p e r =>
      OddWeirdThreeEightElevenCertificateResidues.closed n s || decide (0<p ∧ 10^21 ≤ (n*p^e)*cachedMinimum (p+2) (r+1)) ||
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

end OddWeirdThreeEightElevenCertificateArithmetic


namespace OddWeirdThreeEightElevenCertificateArithmetic

open OddWeirdThreeEightElevenCertificateCoordinates OddWeirdThreeEightElevenCertificateFloors ArithmeticFunction Finset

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
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdThreeEightElevenCertificateTerminal.powerSum q e := by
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
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdThreeEightElevenCertificateTerminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdThreeEightElevenCertificateTerminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  apply branches _ slotsLo slotsHi allowedHere ys rfl q e repeatPower fits
  simpa only [num,sumB] using candidate

end OddWeirdThreeEightElevenCertificateArithmetic

namespace OddWeirdThreeEightElevenCertificateArithmetic
open OddWeirdThreeEightElevenCertificateCoordinates
open OddWeirdThreeEightElevenCertificateFloors OddWeirdThreeEightElevenCertificateResidues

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
  OddWeirdThreeEightElevenCertificateTerminal.checkTerminal (10^21) n s p || (fclosed n s || !(primeFast (OddWeirdThreeEightElevenCertificateTerminal.lastPrime n s)))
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
  let total := sigma*OddWeirdThreeEightElevenCertificateTerminal.powerSum q e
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


private def s0 : State := .scan 76923 145920 41 3
private def z0 : Certificate := (decode 4096 0x3de78f1ef1e1e7bcf79e03cf3d555555555555c9fbb1e3cf1e1e7bcf7bd55555555647eecf78f3deadeaaaaaaaaab379e3c7879ef3de780f3c7bc1ef7aaaaaaaaaaaaaaab33f766f3c3cf79ef3c079e3deaaaaaaaaaaaab53f7663c3cf79ef3c079e3deaaaaaaaaaaaaae4fdd8f3cf1e1e7bcf79e1eaaaaaaaaaaba3f7663cf1e1e7bcf79ef555555555591fbb3de3cf1e1e7bcf7bd55555555566f078f0f7aaaaaccf1eaacf3d667aaaaaaaaaaab379e3c7bcf3c7879ef3de787aaaaaaaaaaae8fdd8f3de3cf1e1e7bd5555555567bc1ef56f555555555666678f1e1e7bd55663cf79eaaab1eab33d9eb31ef55bd55555).1
private def s1 : State := .scan 2079 3840 37 4
private def z1 : Certificate := (decode 4096 0x3cf79e3c7bde1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f763de78f0f3de7bcf07aaaaaaaaaaad8fdd8f66f1e78f0f3deaaaaab3d55555555559bcf1e3de3cf7bd5558f7b7aab379eb7aaaaaab33eb3de0f1ef07bd59eaaaaab31e3deaaaab31e3c79e7bc7aaac0fdd83def559ef7aaaaaaaaccccf1e3de3cf78f3deaaaaaacde3cf78f7aaab1ecdeaaaaaacc78f7bdbd66f555559bc1e3def555598f1ef5555666678f566f555).1
private def s2 : State := .scan 64449 122880 59 3
private def z2 : Certificate := (decode 4096 0x3de0f78f3deaaaaccf78f3c7aaaaab3de3cf3d555661ef5598f3deaab0f667acf7aaaaaab303de3cf7aaaab3c3deab3d55566660f7bd563c7aacdef6f5599ef1eab37bd98f567aab3def59bd555).1
private def s3 : State := .scan 64449 122880 43 3
private def z3 : Certificate := (decode 4096 0x3cf1e3de3def3c079e3de0f78f1e79eaaaaaaaaaaaaaaab2bf767bcf3de7bcf01e78f783def555555555555556e7eec78f0f3de7bcf01e78f7aaaaaaaaaaaaab93f7678f0f3def555555555555555666678f1ef3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaababf766f0f0f3de7bcf01e78f78f55555555555555e9fbb33c3cf79ef3c079e3def55555555555556a7eecf78f0f3de7bcf01e78f5555555555555627eecc78f0f3de7bcf01ef555555555555f1fbb379e3c3cf79ef3c07aaaaaaaaaaaad8fdd83c7879ef3def5555555599e3c3cf79ef3deaaaaaaaab3c7879ef3def555555598f0f3d5566f5555555555598f1f5555).1
private def s4 : State := .scan 108338769 211722240 59 2
private def z4 : Certificate := (decode 4096 0x3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae27f766f1e79e3de0f78f1e78f1ef07bcf781ef5555555555555555555555ddfbb30f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaaabdbf767bc079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaabebf766f3de780f3c7bc1ef1e3cf1eaaaaaaaaaaaaaaaabcbf761e7bcf79e03cf1ef07bc78f55555555555555557e7eeccf3de7bcf01e78f783de7aaaaaaaaaaaaaaadcfdd9e1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaaaccfdd98f0f3de7bcf01e78f5555555555559879ef3de783d5555598f7bd5667bcf7aaacf79e55555555555555).1
private def s5 : State := .scan 2384613 4669440 79 2
private def z5 : Certificate := (decode 4096 0xf3c7bc1ef1e3cf1e3def5555555555555555adfbb079e3de0f78f1e78f1ef07bcf78f5555555555555555555556b7eecc0f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaaab9bf761e03cf1ef07bc78f3deaaaaaaaaaaaaaadafdd99e03cf1ef07bc78f3c78f79eaaaaaaaaaaaaaaaaaadafdd9879ef3c079e3de0f7bd555555555555a5fbb379ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaab4bf7661e7bcf79e03cf1ef0f5555555555566f3de780f3c7bc7aaaaaaaaaab33de780f3c7bcf55555555558f7acccde780f3d5555980f555555555555).1
private def s6 : State := .power 64449 122880 37 1 2
private def z6 : Certificate := (decode 4096 0x78f1e1e7bcf01e3c1ef3c7878f1e78f0f3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaea3fdd9bc7bde0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac67f7679e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def5555555555555555555555555555555f8feecde3cf1ef07bc78f3c78f783de7bc0f03d55555555555555555555555fdfbb03cf1ef07bc78f3c78f783de7bc0f55555555555555555555557b7eecc1e03cf1ef07bc78f3c78f7bd555555555555555556d7eecc3c79ef3c079e3de0f7bd55555555555566f3de780f3c7bc1ef3d55555555555567bc01e78f7aaaaaab301eaaaaaaaaaaaaaaaaaaaf9f766f1e3c78f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3d55555555555555555555555555555555555555555555555555555aefeecde1e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaf57f766660f1e3de0f79ef03c0f3de78f7bd5555555555555555555c4feecf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae27f7663cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab71fdd9e3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaaaf87f7667bc1ef1e3cf1e3de0f79ef03d555555555555555555e0feecccc7d55555556cfbb).1
private def s7 : State := .scan 61935489 118210560 41 3
private def z7 : Certificate := (decode 4096 0x3cf1e3de3def07bc78f3c78f783de7bc0f03cf79e3def55555555555555555555555555783fbb3de0f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaaad6fdd8f3de780f3c7bc1ef1e3cf3d5555555555555555e5fbb3c7879e3de780f7aaaaaab3def555555555555555574fbb379e3c7bc7bcf79ef3c079e3de0f7bd55555555555557e7eecf79e1e7bcf79e03cf1ef5555555555555a9fbb1e78f0f3de7bcf07aaaaaaaaaaacf3d555555555663c7bc79ef1e78f0f3deaaaaaaaab3de3cf7aaac7bdbd555559bc79ef1ef5566f1ef559eaacf7bdbd66f55555555).1
private def s8 : State := .scan 1748439 3344640 59 3
private def z8 : Certificate := (decode 4096 0x7bc3cf79ef3c079e3de1eaaaaaaaaaaaaab33f763cf3cf1e1e7bcf79e1eaaaaaaaaaaba3f766f1e78f0f3de7bcf55555555558f3c7879ef7aaaaaab0787bd555663d55555559bc79e1e78f0f3de7bd5555555560f1e1ef55555bd5555663cf78f3c7879ef3def55555555559879e3c3cf79ef55555555598f3c7879ef3d5555555583c787bd55556678f55679eb33d5555558f3de3cf3d5558f3d67aaacc3deab31e67adeab3d5555).1
private def s9 : State := .scan 2939125959 5762814720 61 2
private def z9 : Certificate := (decode 4096 0x3def0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd0ff763cf3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafa7f766f3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf1fdd8f783de3c79e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaaaaaaaac87f763c7bc1ef1e3cf1e3de0f79ef03c0f5555555555555555555555580feecc01e78f783de3c79e3c7bc1ef3def555555555555555555555cdfbb30f1e7bcf01e78f783de3c79ef555555555555555559bcf79e03cf1ef07bc78f3d55555555555555567bc01e78f783deaaaaaaaaacc079e3d559ef555555555555555555).1
private def s10 : State := .scan 64692243 127096320 79 2
private def z10 : Certificate := (decode 4096 0x3de0781e7bcf1ef078f1e3de3cf7aaaaaaaaaaaaaaaaaaaaab85fdd9bde7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f555555555555555555555555555555555555555bcfeecf1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaada7f7663c78f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaabd1fdd9879ef3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaadefdd98f3c7bc1ef1e3cf1e3de0f79ef03d555555555555555555555ddfbb31e78f783de3c79e3c7bc1ef3de07bd55555555555555555555559dfbb3de780f3c7bc1ef1e3cf1e3def555555555555555556600f1ef07bc78f7aaaaaaaaab33c7bc1ef1e3cf3d5555555555678f783de3c7bd5555555598f783d55555555555555555).1
private def s11 : State := .power 1748439 3344640 37 1 2
private def z11 : Certificate := (decode 4096 0x7bde3cf78f3cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1ef5555555555555555555555555555555555555555555555576bfbb3c7879e3de0f78f1e78f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaaaaaaaaaab41fdd9ef3c01e3de0f78f1e79eaaaaaaaaaab3c7bc1e7b3d5555555555555555555555566fbb33de0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab693ff766f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabdc7fdd8f3c79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe0ff766f1f555557afbb).1
private def s12 : State := .scan 54201609 107028480 131 2
private def z12 : Certificate := (decode 4096 0x7bde0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab85fdd98f783def3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef0f5555555555555555555555555555555584feec78f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac79e3c7bc1ef3de0781e7bcf1ef078f1e7aaaaaaaaaaaaaaaaaaaaaaaaaac1e3de0f79ef03c0f3de78f783cf5555555555555555555555981ef07bcf781e079ef3c7bc1ef5555555555555555555598f783de7bc0f03cf7bd5555555558f03c0f3deaaaaaaab3781e07bd55555581e7acf555555555555555555555).1
private def s13 : State := .scan 54201609 107028480 89 2
private def z13 : Certificate := (decode 4096 0x1ef0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab2a7fdd9879e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac33fdd9bc1e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3d5555555555555555555555555555555555555555555555555555555555555555555555555827fbb3de78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00ff76603c1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac97f767d5555555555).1
private def s14 : State := .power 1748439 3344640 31 1 2
private def z14 : Certificate := (decode 4096 0x3c7879ef3cf0f3c781ef007aaaaaaaaaaaaaae3bfdd9ef3c00f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00ff7678f783c7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79ef555555555555555555555555555555555555555582feec0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c7bd5555555555555555555555555555555555555673fbb0f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab19fdd9e3c7bc1e3de0781e7bcf1ef078f1ef5555555555555555559e03c0f3de78f783cf5555555555555580079ef3c7bc1ef55555555556079e3c7bd556f555555555555555555555555555555555555727eecde79ef1e003c7bcf007bcf03de3cf00078f1e78783c0003c03de3cf79ef0780f1e78783c7801e7bc78000f3c3c1e3c7878f03cf1ef1e78f783de01e3c00f3c0f01e00078f003cf007878f3c780f1e3c1ef0781ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555559ca7ffbb3c7d55b1fbb).1
private def s15 : State := .scan 1470437199 2812957440 47 3
private def z15 : Certificate := (decode 4096 0x1e3de079e7aaacefdd9e7bcf01ef55555657eec3cf79ef3c1eaaaaaafcfdd9e3c3cf1ef56f55555555555555663c03cf79ef7aaaaaccfdd83c7879ef3deaaaaaabe3f767879e3c3cf79ef55555555583c7879ef5555559eaaaaab378f1e78f0f3de7bdeaaaaaaaab23f763c79e3c3deaaaaaab378f3c7879ef555555563cf7ab3deaaaaab1e3c79ef55566f1e7bd5563decf7aaaab03cf7aaac3dbd559bc7bd56f5555555).1
private def s16 : State := .scan 1470437199 2812957440 31 3
private def z16 : Certificate := (decode 4096 0xf79e3c3cf78f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab44ff767bcf001e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f555555555555555555555555555555555555555555d2feecf1ef079e78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555584feec0f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef555555555555555555555555555555560f1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaab3c78f783c7bc0f03cf7aaaaaaaaacf01e07aaaaaac07b7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab63f763cf78f3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad93fdd9ef1ef79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783def5555555555555555555555555555555555555555bcfeecf1e1e7bc79e3de0f78f1e78f1ef07bcf781ef5555555555555555555555677eecf79e00f1ef07bc78f3deaaaaaaaaaacf1ef0f55555555555555555555557afbb3cf1ef1e7bc3e43fbb3c7879e3de783d555567bcf55555555555555562fbb379f5555).1
private def s17 : State := .scan 2079 3840 29 4
private def z17 : Certificate := (decode 4096 0xf4ff671fe07f878f78f3de3cf3d5555555562fbb33c79e3c79e3c3cf0f07bc3d555555555555555759feecf7f5562fbb30f1ef1e7bc79eaaaaaaaaf9f7666678f1e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf27f766f1e7bc079e3de0f78f1e78f1ef07bdeaaaaaaaaaaaaaaaaaaaafafdd9bdef3c079e3de0f78f1e78f5555555555555555657eec7bcf79ef3c079e3de0f78f1ef55555555555555555f9fbb079ef3de780f3c7bc1ef55555555555555767eecc079ef3de780f3c7bd5555555555559878f3de787aaaaacde7bcf07aaaaacf79eaaaaaaaaaaaaaaaacc78bfaaaaaaab378f4feaacc1fcf79e3c7bc7879e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaaaf6fdd9ef3de780f3c7bc1ef1e3cf3d5555555555555555e5fbb1e79ef3de780f3c7bc1ef7aaaaaaaaaaaaaab73f7678f0f3c7bdeab7aaaaaaaaaaaaaaaacde79e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac31ff7663cbf5555667eaab1f55).1
private def s18 : State := .scan 581789439 1123434240 67 3
private def z18 : Certificate := (decode 4096 0xf3def78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaab91fdd8f78f783de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaaaaab01fdd8f9dfbb30fb5fbb30f1ecde7bcf01e78f783def55555555555567bcf00f6f55555555555555561ec07bd57b7eecf1e1e78f7bd567bdeaaaaaaaaab378f780f3c7bc1ef1e3cf1e3def555555555555555557d7eec7bcf0f555657eecc1ef3deaac2fdd9879ef3de780f3cf555555559ef3d55555555563c79ef3def5557e7eecc079ef3deaaaab30f3de7bcf07aaaaadeaaaaaac1e1e7aaaab31ef555555).1
private def s19 : State := .scan 21526209243 42690501120 181 2
private def z19 : Certificate := (decode 4096 0x1e0f1e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafa3fdd9e780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae23fdd80f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba0ff76079ef3c7bc1e3c78f0f3de0f01e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaacf03c079ef3c078f07bcf1e1e3d555555555555555555555583c079e3c078f07bdeaaaaaaaaacf01ef55555555555555555555555555555555555555).1
private def s20 : State := .scan 581789439 1123434240 37 3
private def z20 : Certificate := (decode 4096 0x3c1e78f783c3c1e3c7bc783c78f78f1e7bc0f7aaaaaaaaaaaaaaaaaaaaaab707fdd87879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaddbfdd87bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de3d555555555555555555555555555555555555555555555555b57fbb3c78f3f5555555555555556b7eecf79ef3de780f3c7bc7aaaaaaaaaaaafcfdd9bcf78f3c7879ef3de780f3c7bdeaaaaaaaaaaaaaaaabc3f7663c3c79ef1e78f0f3c1e79eaaaf6fdd9ef3c0f555555555555555566f1e78f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf77f767bdef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab79fdd8f1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def55555555555555555555555555555556e3fbb3c7879e6f79e03cf1ef07bc78f3c78f7bd555555555555555555d5fbb3de7803c7bc1ef5555559eaaaaaaaaaaaaaaaaac7d5555555).1
private def s21 : State := .scan 39501 76800 89 3
private def z21 : Certificate := (decode 4096 0x79ef3de7aaaaaacc3cf0f78f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555556c3fbb37bde0f78f1e78f1ef07bcf781e079ef3c7bcf555555555555555555555555555e0feecf79e79e3de0f78f1e78f1ef07bcf781ef5555555555555555555555ddfbb301e78f783de3c79e3c7bcf5555555555555560f783de3c79e7aaaaaaaaaacc7bc1ef1eaaaaaaaaaaaaaaaab30f3de079e3de0f78f1e78f1ef07bcf79eaaaaaaaaaaaaaaaaaaaaae6fdd9ef0079e3de0f78f1e79eaaaaaaaaaaaaaacc079e3de0f79eaaaaaab07bc1ef7aaaaab31ef55555555566f3de7803c7bc1ef7aaaaaab7aaaaaab33de780f3c7bc1ef1e3cf1eaaaaaaaaaaaaaab30078f783def5555556678f783de3d55555559e3de0f7bd555559bd55555559ef3c079e3def55560f7aacdeaaaab301ef6f5555555555).1
private def s22 : State := .scan 3120579 6144000 103 2
private def z22 : Certificate := (decode 4096 0x3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d555555555555555555555555555555555e4feecde3c7bc1ef3de0781e7bcf1ef078f1e3de3cf787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad27f767bcf3de3c79e3c7bc1ef3de0781e7bcf1ef078f555555555555555555555555555623fbb30078f783de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaaaaaab33c7bc1ef1e3cf1e3de0f79ef03c0f3d555555555555555555555555678f783de3c79e3c7bc1ef3de079eaaaaaaaaaaaaaaaaaaaab31ef07bc783cf5599e3deaab3c7ab31ef555555555555555555).1
private def s23 : State := .scan 2883573 5683200 113 2
private def z23 : Certificate := (decode 4096 0x3de3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf5555555555555555555555555555555555753fbb300f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaab91fdd99ef1e3cf1e3de0f79ef03c0f3de78f783c7bd555555555555555555555555555623fbb3c3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaaab61fdd98f783de079e3c7bc1ef3de07aaaaaaaaaaaaab31e78f1ef07bcf781e7aaaaaaaaaaaaaab078f1ef07bcf7bd55555555599e3c7bc1ef3de3d55555555559e3c7bc1ef3de7aaaaaaaaacc78f783de7aaaaaaccf5555555555555555).1
private def s24 : State := .scan 2883573 5683200 79 2
private def z24 : Certificate := (decode 4096 0x3def0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c07bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555e03feecc3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555fb7fbb3c781e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc8ff7661e781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3cf555555555555555555555555555555555555555555555cafeecde1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f555555555555555555555555555555555555555555d2feecc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3cf55555555555555555555555555555555555555555578bfbb3de7d55555555).1
private def s25 : State := .scan 39501 76800 73 3
private def z25 : Certificate := (decode 4096 0xf3c7879ef3de7807bda8feecf1ef0f55555555555555555563c03c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e03d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555b03feecf1e1e7bcf03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf97f767bcf01ef1e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaab51fdd9e3de0f781e78f1ef07bcf781ef5555555555555583c78f783de7bc7aaaaaaaaaab3c7aaaaaaaaaaaaaaaaaaaaaaaaaccbf560f1e1e7bcf79e01e3deab01fddbd5555555555559e3c3cf79e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e0f55555555555555555555555555555555594feecf79e03de3de0f78f1e78f1ef07bcf781e079ef555555555555555555555555603fbb3c7bc1ef1e0f3d56f5555555555555555555556678f79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae37f7661e78f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaada7f7667eaaaaab07879ef3de7807b7aaaaaaaaaaab3331f5555).1
private def s26 : State := .scan 199124541 392678400 101 2
private def z26 : Certificate := (decode 4096 0xf078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac77f766f7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f0f5555555555555555555555555555555555555555555555561bfbb3de7bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf9fdd980f3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bcf55555555555555555555555555555557e3fbb1e3cf1e3de0f79ef03c0f3de78f783c78f1ef1ef555555555555555555555555555555763fbb31ef07bc78f3c78f783de7bc0f03deaaaaaaaaaaaaaaaab1e78f1ef07bcf781e7aaaaaaaaaaaaac1e3de0f79ef03deaaaaaaaaaaacc0f783de7bc0f555555555663de3d555555555555555555555).1
private def s27 : State := .scan 14536091493 29058201600 2375 1
private def z27 : Certificate := (decode 4096 0x3cf78f3c781e3c780f3c781e1e3cf0007803c1e1e78f78f001e07bc03c3cf03c0783de7878f1e7bcf1e1e7bc783de0f0f3c0783c0f78f3de01e03cf1e1e3cf0078783c78f0f0781e03cf1e3de0007bc1e1e780f3c3c0f1e079e3c00f07bc03c001e7bc0f1e781e3c3cf0f001ef3de078001ef1e3c79e3de079e07bc1ef00f78078f003c03c3cf79ef001e1e078f07bcf1ef1e0f781e0f783c078f3c7878f1e01e07bcf01e3cf0f07878f1e003c7bc1e03cf1e00f783c079ef0780f3c3c01e78f79e3de079e007800f03de78f1ef1e003de3c3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555).1
private def s28 : State := .scan 2646567 5222400 131 2
private def z28 : Certificate := (decode 4096 0xf78f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3d5555555555555555555555555555555555d4feecc7bc1ef03cf1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaaab31e78f1ef07bcf781e079ef3c7bc1e3d55555555555555555555555560f1e3de0f79ef03c0f3de78f7bd55555555555555555556678f1ef07bcf781e079ef3c7bcf55555555555555555555678f1ef07bcf781e079ef3cf55555555555555555663c7bc1ef3de0781e7bdeaaaaaaaaaaaaaacc7bc1e3de07aaaab33de079eaaaaacf0f5660f5563d555555555555555555).1
private def s29 : State := .scan 2646567 5222400 101 2
private def z29 : Certificate := (decode 4096 0xf0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef007aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaec3fdd9bde3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab60ff7663de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf03fdd9ef3c79ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3cf555555555555555555555555555555555555555555555566bfbb300f07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f555555555555555555555555555555555555ccfeecdef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac67f767d5555555).1
private def s30 : State := .scan 2646567 5222400 79 2
private def z30 : Certificate := (decode 4096 0xf07bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f03de0f0f1e3c7803c79ef03c1e078780780f1e7bcf783c0f1e3c01ef00f7800f1e1e3cf79e1e3c1ef0780f078f03de7bc1e07bc03de3cf783c3c01e001e78f0f00f79e1ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556b87feecf1e781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe6ff7661e7d55555).1
private def s31 : State := .scan 39501 76800 67 3
private def z31 : Certificate := (decode 4096 0x1e78f0f3de7bcf01e78f783de079ef55587b7aaaaaaaaaaaaaaaaaaaaaae8fdd9e78f0f3def783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f78f55555555555555555555555555555555555555555555555555555555555555e87fbb3de780f1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaace7f7678f783de079e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaac1e3c7bc1ef3de0781e7bcf1ef0f555555555555555555555678f1ef078f781ef555559e03d5567aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba3f7660feb23f767bcf79ef0781ef00f78f3de0f0f00780079e3c3c03de787807bcf0f1e3cf03de003c7bc79e3c07afd55555555555555555555555555555555555555555555555555555555555555555555555556e03ffbb1e079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad49ff7678f7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf3d55555555555555555555555555555555555555555555555555555555555555555555555555555555a67fbb30f1faaaaaaab37d5).1
private def s32 : State := .scan 2409561 4761600 163 2
private def z32 : Certificate := (decode 4096 0x78f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab29fdd99e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab29fdd9e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc78f783de7bc0f03cf79e3de0f1e3c7bc79ef3d555555555555555555555555555598f783c7bc0f03cf79e3de0f3d55555555555555599ef03c0f3de78f783c7bd55555555555555559e03c0f3de78f783deaaaaaaaaaaaaacc0f03cf79e3de0f1eaaaaaaaaaaaaaac003cf79e3def55555555981e7bcf1ef1eaaaaaaaab03cf7bd66f33d6f55555555555555555).1
private def s33 : State := .scan 2409561 4761600 113 2
private def z33 : Certificate := (decode 4096 0x781e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafe3fdd9800f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1ef55555555555555555555555555555555555555555555555555573bfbb3783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafb7f7679e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab4dfdd98f783de1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f555555555555555555555555555555555555633fbb33de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e3d555555555555555555555555555555555555f4feec7d555555555555).1
private def s34 : State := .scan 2409561 4761600 89 2
private def z34 : Certificate := (decode 4096 0x1ef01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bc003cf783c0f783c3c78f1e00f1e7bc0f0781e1e01e03c79ef3de0f03c78f007bc03de003c7878f3de7878f07bc1e03c1e3c0f79ef0781ef00f78f3de0f0f00780079e3c3c03de787807bcf0f1e3cf03de003c7bc79e3c078f3de3cf1e078f1e03cf1e07878f3c001e00f07879e3de3c00781ef00f0f3c0f01e0f79e1e3c79ef3c7879ef1e0f783c3cf01e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaff4ffdd9879ef3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f0787bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555569dfeecde3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf3d5555555555555555555555555555555555555555555555555555555555775feecc7bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03def555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555655feecf79f555555).1
private def s35 : State := .scan 8965976481 17722675200 103 2
private def z35 : Certificate := (decode 4096 0x7879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e7878f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555fb7fbb3de780f78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c3d555555555555555555555555555555555555555555555555555555fefeecf1ef07bc0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c7bd5555555555555555555555555555555555555673fbb0f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab19fdd9e3c7bc1e3de0781e7bcf1ef078f1ef5555555555555555559e03c0f3de78f783cf5555555555555580079ef3c7bc1ef55555555556079e3c7bd556f55555555555555555555555555555555).1
private def s36 : State := .scan 137502981 271948800 157 2
private def z36 : Certificate := (decode 4096 0x78f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3d55555555555555555555555555555555555555555556cbfbb1ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f3d555555555555555555555555555555555555555568bfbb1e7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79ef55555555555555555555555555555555555555557f3fbb303de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1ef555555555555555555555555555555555555559cfeecc7bc1ef3de0781e7bcf1ef078f1e3de3cf787aaaaaaaaaaaaaaaaaaaaaaaab3de0781e7bcf1ef078f1e3de3cf787aaaaaaaaaaaaaaaaaaaaaaac0f03cf79e3de0f1e3c7bc79eaaaaaaaaaaaaaaaaac0f1e78f783cf55555559bcf1ef078f55555559e3de3d5555555555555555555555).1
private def s37 : State := .scan 137502981 271948800 103 2
private def z37 : Certificate := (decode 4096 0x1ef781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555624ffbb3de79e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae6bfdd980f0f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef5555555555555555555555555555555555555555555555555555555555555555555751feecf0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef03d55555555555555555555555555555555555555555555555555555555555555d87fbb31ef07bc7d5555555555555).1
private def s38 : State := .scan 87257709 173337600 283 2
private def z38 : Certificate := (decode 4096 0x1e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c3d55555555555555555555555555555555555555555555555555555555555555555555731feec00f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf0f55555555555555555555555555555555555555555555947fbb301e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef3c7878f1e78f0f3c3c1ef07bc79e3c3deaaaaaaaaaaaaaaaaaaaaaab1e3c1ef5598f0f3c3c1ef07bdeaaaaaaaaacf007bc1ef55555583def55555555555555555555555555555555555).1
private def s39 : State := .scan 87257709 173337600 251 2
private def z39 : Certificate := (decode 4096 0x78f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de3d55555555555555555555555555555555555555555799feecc3cf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaed3fdd98f078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf13fdd9bc3c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1ef555555555555555555555555555555555555555555555555555555555555555555555555709feec7bc078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaee3fdd8f3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd555555555555555555555555555555555555555555557b1feecdf55555555).1
private def s40 : State := .scan 87257709 173337600 199 2
private def z40 : Certificate := (decode 4096 0x1ef78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf61ff76079e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabceff760781ef1e78f0f3de781e1e7879e3c0f7803c783c78f7bd555555555555555555555555555555555555795feecde3de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555b97fbb3c7bc1f5555555555555).1
private def s41 : State := .scan 87257709 173337600 163 2
private def z41 : Certificate := (decode 4096 0x3c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f01e3cf79ef0781e3c7803de01ef001e3c3c79ef3c3c783de0f01e0f1e07bcf783c0f7807bc79ef0787803c003cf1e1e01ef3c3c03de7878f1e781ef001e3de3cf1e03c79ef1e78f03c78f01e78f03c3c79e000f00783c3cf1ef1e003c0f7807879e0780f07bcf0f1e3cf79e3c3cf78f07bc1e1e780f0781ef1e7bc03c079e3c3c79e00f0f078f1e1e0f03c079e3c7bc000f783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab9f3ff7678f1ef07bc1e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f0f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556d8ffbb3df555555555).1
private def s42 : State := .scan 13699460313 27387340800 2437 1
private def z42 : Certificate := (decode 4096 0x1e78f03c3c79e000f00783c3cf1ef1e003c0f7807879e0780f07bcf0f1e3cf79e3c3cf78f07bc1e1e780f0781ef1e7bc03c079e3c3c79e00f0f078f1e1e0f03c079e3c7bc000f783c3cf01e78781e3c0f3c7801e0f78078003cf781e3cf03c7879e1e003de7bc0f0003de3c78f3c7bc0f3c0f783de01ef00f1e007807879ef3de003c3c0f1e0f79e3de3c1ef03c1ef0780f1e78f0f1e3c03c0f79e03c79e1e0f0f1e3c0078f783c079e3c01ef0780f3de0f01e787803cf1ef3c7bc0f3c00f001e07bcf1e3de3c007bc78078f03de3c0f00f7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555).1
private def s43 : State := .scan 66401181 132326400 661 2
private def z43 : Certificate := (decode 4096 0xf3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e3d55555555555555555555555555555555555555555555555555555555555555555601e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f5555555555555555555555555555555555555555555555555555555555555678f0078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07803c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef555555555555555555555555555555555555555555560f0f03cf0f1e7879e03c1e07bc1ef3de0f01e7bd555555555555555555555555555555583c3c79e1e780f0781ef07bcf783c07bd55555555555555555555555555556780f3c3cf01e0f03de0f79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaac1e1e780f0781ef07bcf783c1eaaaaaaaaaaaaaaaaaaaaaab3c3cf000f03de0f79ef7aaaaaaaaaaac1e3d55555555555555555555555555555555555).1
private def s44 : State := .scan 66401181 132326400 577 2
private def z44 : Certificate := (decode 4096 0x1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c7bc783de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3cf5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556003de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bcf1e3df555555555555555555555).1
private def s45 : State := .scan 66401181 132326400 523 2
private def z45 : Certificate := (decode 4096 0x3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555628ffbb000f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555770ffbb07bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3def555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555ac3feec1e3c7bc7d5555555555555).1
private def s46 : State := .scan 66401181 132326400 463 2
private def z46 : Certificate := (decode 4096 0x78783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c001eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaace9ff76781e078f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab227fdd9e0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad71ff7678f03df555555555555555).1
private def s47 : State := .scan 66401181 132326400 397 2
private def z47 : Certificate := (decode 4096 0x3c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f03de0f0f1e3c7803c79ef03c1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0b7fdd9e1e0f7bde7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae65ff760f78f3c7807878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555e33feecf7d5555555555555555).1
private def s48 : State := .scan 66401181 132326400 337 2
private def z48 : Certificate := (decode 4096 0x1e79e3de78f78f07801e3cf780079ef0781ef07878f1e3c01e3cf781e0f03c3c03c078f3de7bc1e078f1e00f7807bc0078f0f1e7bcf0f1e0f783c0783c781ef3de0f03de01ef1e7bc1e1e00f000f3c787807bcf0f00f79e1e3c79e07bc0078f78f3c780f1e7bc79e3c0f1e3c079e3c0f0f1e78003c01e0f0f3c7bc7800f03de01e1e781e03c1ef3c3c78f3de78f0f3de3c1ef07879e03c1e07bc79ef00f01e78f0f1e7803c3c1e3c78783c0f01e78f1ef0003de0f0f3c079e1e078f03cf1e00783de01e01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaace2ffdd83de78f0f7bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f03de0f0f1e3c7803c79ef03c1e078780780f1e7bcf783c0f1e3c01ef00f7800f1e1e3cf79e1e3c1ef0780f078f03de7bc1e07bc03de3cf783c3c01e001e78f0f00f79e1e03d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555be1ffbb1e3cf1e1f555555555555555).1
private def s49 : State := .scan 21978790911 43932364800 1757 1
private def z49 : Certificate := (decode 4096 0x1e00f1e7bc0f0781e1e01e03c79ef3de0f03c78f007bc03de003c7878f3de7878f07bc1e03c1e3c0f79ef0781ef00f78f3de0f0f00780079e3c3c03de787807bcf0f1e3cf03de003c7bc79e3c078f3de3cf1e078f1e03cf1e07878f3c001e00f07879e3de3c00781ef00f0f3c0f01e0f79e1e3c79ef3c7879ef1e0f783c3cf01e0f03de3cf780780f3c7878f3c01e1e0f1e3c3c1e0780f3c78f78001ef07879e03cf0f03c781e78f003c1ef00f00079ef03c79e078f0f3c3c007bcf781e0007bc78f1e78f781e781ef07bc03de01e3c00f0f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555).1
private def s50 : State := .scan 39501 76800 41 3
private def z50 : Certificate := (decode 4096 0x3cf783c079ef0f00783c3cf1ef1e003c0f7807879e0780f07bcf0f1e3cf79e3c3cf78f07bc1e1e780f0781ef1e7bc03c079e3c3c79e00f0f078f1e1e0f03c079e3c7bc000f783c3cf01e78781e3c0f3c7801e0f78078003cf781e3cf03c7879e1e003de7bc0f0003de3c78f3c7bc0f3c0f783de01ef00f1e007807879ef3de003c3c0f1e0f79e3de3c1ef03c1ef0783d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555fd8ffeecf01e3c783fd555b35ffbb37f555555555555556a1feecdef03cf79e3de0f7aaaaaaaaaab15fdd9999ef78f1e3cf78f3c781e3c780bfaaaaaaaaaaaaaaaaab791ffdd93faaab91fdd98f1ef0f3c1ef3de0f01ef5555555555752ffbb31fd555e9fbb378f0f3de7bcf01e78f783de07bdeab39fdd87bdeb19fdd9e3d555555555555555555555727eec7879f7eaaaae4fdd9bc3f5627eec7d555555).1
private def s51 : State := .scan 14259861 27801600 101 3
private def z51 : Certificate := (decode 4096 0x3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab29fdd9ef3c03c7bc1ef1e3cf1e3de0f79ef03c0f5555555555555555555555580feecf1ef07bc0f3c78f7bd55555583cf55bd55555555555555566f3de0f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaabe1fdd980f3c7bc1ef1e3cf1e3de0f79ef03cf555555555555555555555583de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaab31ef07bc78f3c7aaaac79e3d558f663d555555555555555559ef001e3de0f78f1e78f1ef07bcf7aaaaaaaaaaaaaaaaaacf1ef07bc0f7aadeaaaaaaaaaaacc0783de0f78f1e7bd55555555598f783d5555583def5566f55555555).1
private def s52 : State := .scan 1126529019 2224128000 103 2
private def z52 : Certificate := (decode 4096 0x3de7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab18ff767bc3c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabddfdd980f7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab85fdd8f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c7bd5555555555555555555555555555555555556f3fbb31ef07bc78f3c78f783de7bc0f03cf79e3de0f3d555555555555555555555560f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaacc0f783de7bc0f03cf79e3de1eaaaaaaaaaaaaaaaaaab31ef07bcf781e07bd555555567bc0f3d555607bdbd555555555555555555555555555).1
private def s53 : State := .scan 1040969853 2057318400 127 2
private def z53 : Certificate := (decode 4096 0x1e3c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c787bd55555555555555555555555555555555555555555555555555556bbfbb0f783c78f1ef1e7bc1e03cf79e03c783def555555555555555555555555555575bfbb31ef07bc7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c3d55555555555555555555555555555555555733fbb1ef1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01ef5555555555555555555555555555555555d4feec3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd555555555555555555555555555594feecc0f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaacc7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaacf781e079ef3c7bc1e7aaaaaaaaaaaaaac0f03cf79e3de1eaaaaaaaaac0f3def55555555555555555555555555).1
private def s54 : State := .scan 14259861 27801600 73 3
private def z54 : Certificate := (decode 4096 0x78f0f3de7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555bd7fbb3de0f07bcf1e1e3c79e3deaaaaaaaaaaaaaae93fdd9817eaaaaaaaaaae4fdd8f3c7878f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaabe4ff7667eaaaaab3c079e3cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaed7f767bcf00f1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaec7f7678f783de079e3c7bc1ef3de0781eaaaaaaaaaaaaaaaac1e3c7bc1ef3de07bd5555555555559e3c7bcf5555555555555555555555559879f5555555).1
private def s55 : State := .scan 955410687 1890508800 157 2
private def z55 : Certificate := (decode 4096 0x1e78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad37f763c79ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3cf555555555555555555555555555555555555555555555566bfbb01e7bcf1ef078f1e3de3cf78f5555555555555555556abfbb301e079ef3c7bc1e3c78f78f3de3d5555555555555555555574bfbb31ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f5555555555555555555555555555555559ef03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03c0f3de78f783c78f1ef1e7bc1e0f5555555555555555555555581e3cf1ef55566f3c7bc1e3c78f78f3def555555555555559e3de0f3d555555555555555555555555).1
private def s56 : State := .scan 14259861 27801600 67 3
private def z56 : Certificate := (decode 4096 0x1e79ef3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f03de0f0f1e3c7803c79ef03c1e078780780f1e7bcf783c0f1e3c3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555b3bfeecf79e03de3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f7bd55555555555555555555555555555555555555555555555555555555555555555555555555555fa7fbb1e3c1ef3deaaaaab24ff7663de0f787eaaaaaaaaaaaaaaadcfdd9ef0f3de7bcf003c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafc3fdd9e3de0f7803c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf17f761e7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f7bd555555555555555555555555555555555555555fcfeecf1e3de0f1ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaacf01e079ef3c7bc1e3c78f78f3def5555555555555555555556001e7bcf1ef078f1ef55555555555556079e3c7bc1ef555555bd55555555555555555555555555555555555e9fbb37d5).1
private def s57 : State := .scan 869851521 1723699200 163 2
private def z57 : Certificate := (decode 4096 0x3c0f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3def55555555555555555555555555555555555555555555555555555555555555555555557f1feec7e63fdd983c1eaab08ff7663de0f7878f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab9dfdd9ef3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3d55555555555555555555555555555555555555555555555555d6feec0f79ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab75fdd81e3cf1ef0f5555566f3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f5555555555555555555555555555555555559e3de0f1e3c7879ef0780f3de787aaaaaaaaaaaaab07bc1e03cf79e7aaaaaaaaaaacf03c079ef3deaaaaaaaab0f55555555555555555555555555555555).1
private def s58 : State := .scan 49638576141 98445465600 149 2
private def z58 : Certificate := (decode 4096 0xf78f03cf1e1e7bd555555635feecf1e3de0f1ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab98ff7678079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad23fdd80f1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad83fdd81e7878f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad77f7678f783c78f1e1e7bc1e03cf79e03c783de78f0f1e3cf1ef55555555555555555555555555555583de0f01e7bcf01e3c1ef3c7878f1ef555555555555555555555555559e0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f7bd5555555559e007bd56f5555555555555555555555555555555555555555555555).1
private def s59 : State := .scan 270937359 528234240 75 3
private def z59 : Certificate := (decode 4096 0xf3c7879ef79ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f0f555555555555555555555555555555555555555555555555555555555555555555555631feecf79e03def03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae17f7678f783de3c1e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaab3c78f783c7bc0f03d55555559e03deaaac0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c079ef3deaaaab30f1e7bdeaacde7bcf0078f783de3c79e3c7bc1ef3de07bd5555555555555555555559e3de0f781e79eaaac1e7aadeaaaaaaaaaaaaaaacf79e00f1ef0f55555bd5555555555555).1
private def s60 : State := .scan 18152803053 35919928320 127 2
private def z60 : Certificate := (decode 4096 0x1ef1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f55555555555555555555555555555555555555555555555555555555555555555555555555555555fa7fbb3c7bc1ef078f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab4dfdd81e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf3d55555555555555555555555555555555555555555555559afeecf1e3de0f1ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03d55555555555555555555555555555555559e03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab000f3de78f783c78f1ef1e7bc1e0f5555555555555555555555581e78f1ef078f1e3de3cf7bd5555555555555678f783cf55555555555555555555555555555555).1
private def s61 : State := .scan 270937359 528234240 67 3
private def z61 : Certificate := (decode 4096 0xf3cf79ef3c03f55555555b9fbb1e1e7bcf79e03cf55555555557a7eecde3c3cf7bc3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7bd55555555555555555555555555555555555555555555555555555555555555555555555557f5feecf79e03c78f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad77f7678f783de1e0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab99fdd878f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaea7f7678f1ef078f781e079ef3c7bc1e7aaaaaaaaaaaaaaab3c0781e7bcf1ef079eaaaaaaaaaaaaab000f3de78f787aaaaaaaaab03cf1ef56f555555555555555555555555555555555555727eedf55).1
private def s62 : State := .scan 16527178899 32750522880 163 2
private def z62 : Certificate := (decode 4096 0x78f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf8ff7678f1ef07878f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad77f7678f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f5555555555555555555555555555555555555555555555555575bfbb01e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadd7f76079e3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f5555555555555555555555555555555555559e3de0f1e3c7879ef0780f3de787aaaaaaaaaaaaab07bc1e03cf79e7aaaaaaaaaaacf03c079ef3deaaaaaaaab0f55555555555555555555555555555555).1
private def s63 : State := .power 2079 3840 19 3 3
private def z63 : Certificate := (decode 4096 0x3cf79e3c7bc79ef7aaaaaaaaad1f7667bcf1e01e78f78f5555556b7eecdef3c07bc3c78f7aaaaab667fdd9e3de0f787bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab34ff764feaaaaaaaaaaaaaeafdd83faaaaaaad1f767bcf78f1e3de3cf783c079ef3c078f07bcf1e1e3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3dfdd98f1e0f3c7bc2fd5555555adfbb37bcf01e3c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555564cffbb3c7bc1ef1ef79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c7bd5555555555555555555555555555555555555555555555555555555555555555555555555555669feec3f5555555555555757eec7d55555568fbb).1
private def s64 : State := .scan 600831 1178880 157 3
private def z64 : Certificate := (decode 4096 0x78f3c78f783de7bc0f03cf79e3de0f1e3cf5555555555555555555555555583c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaab303de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaab31ef07bcf781e079ef7aaaaaaaaab1e0781e7bd555555566f03c0f7aaaaaab03cf5bd555555555555563c1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaacc0f783de7bc0f03cf79e3def55555555555555555663de0f79ef03c0f7aaaaaaaac781ef55559bc0f3d555607bdbd55555555555583c7bc1e3de07bd55556780f7aaab0f5555555555981ef078f781eaaaacf01eaab3d555555598f783de7bd5bd555555555).1
private def s65 : State := .scan 600831 1178880 131 3
private def z65 : Certificate := (decode 4096 0x78f783de1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f555555555555555555555555555555555555555555d2feec1ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd55555555555555555555555555555555555555560bfbb03de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1ef555555555555555555555555555555555555559cfeecf1e3de0f1ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaab3c0781e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaaaaab000f3de78f783cf5555555555581e78f1ef0f55555bd555555555555555555555555663de0f78f79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab09fdd8f3c78f783de7bc0f03cf79e3de0f1e3c7bc79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaab303de0f79ef03c0f3de78f783cf55555555555555555555663de0f79ef03c0f3de78f7bd5555555555558f03c0f3de7bd5555555559bc0f03cf79e7aaaaaaaaab03c0f7aaab1eaaaaaaaaaaaaaaaac7d555555).1
private def s66 : State := .scan 76305537 150896640 163 2
private def z66 : Certificate := (decode 4096 0xf79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf9fdd87bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c3d55555555555555555555555555555555555555773fbb300f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03d5555555555555555555555555555555555556b3fbb31ef07bcf781e079ef3c7bc1e3c78f78f3de1eaaaaaaaaaaaaaaaaaaaaaaaac781e079ef3c7bc1e3c78f78f3def55555555555555555555559bc0f03cf79e3de0f1e3c7bc79ef3d55555555555555555555560781e7bcf1ef078f1e7aaaaaaaaaaaaaac0f1e78f783cf55555559bcf1ef078f55555559e1e0f7aaab378f555555555555555555555).1
private def s67 : State := .scan 7672011039 15187511040 151 2
private def z67 : Certificate := (decode 4096 0x79e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab10ff763de3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf0f5555555555555555555555555555555555555555555555555555557fbfbb00f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1ef55555555555555555555555555555555555555555555555555558efeecf1e3de0f3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1ef55555555555555555555555555555555555555555c2feecf01e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac003cf79e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf1e3de0f1e3c7bc79ef0783d5555555555555555559e3de0f1e3cf55555555555555555555555555555).1
private def s68 : State := .scan 61885593 122603520 199 2
private def z68 : Certificate := (decode 4096 0xf3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafd7f760781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3cf5555555555555555555555555555555555555555555556078f3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7bd5555555555555555555555555555555559bcf1ef078f1e3de3cf783c079ef3c078f07bcf3d5555555555555555555555555555555678783c78f1ef1e7bc1e03cf79e03c787aaaaaaaaaaaaaaaaaaaaaaaaaab378078f1ef1e7bc1e03cf79e03d555555555555555555566078f78f3de0f01e7bcf0f5555555555555555598f0f1e7bc1e03cf79ef55555555555566f1e7bc1e07aaaaaaac783c1eaaaaacde0f03d5555583d55555555555555555555555).1
private def s69 : State := .scan 61885593 122603520 157 2
private def z69 : Certificate := (decode 4096 0x781e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafe3fdd8f03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1ef55555555555555555555555555555555555555555555555555555555555555555791feec1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01ef5555555555555555555555555555555555555555555555555555555555555557e1feecc0f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe0ff7663de0f7bc7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf37f763cf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bd5555555555555555555555555555555555555555555555571bfbb37d5555555555).1
private def s70 : State := .power 600831 1178880 103 1 2
private def z70 : Certificate := (decode 4096 0x1ef3c079e3de0f78f1e7aaaaaaaaaaaaaaacafdd99ef3c079e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac31ff767878f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555690ffbb31ef07bdef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacd3fdd8faaaaaaaaaaaaab).1
private def s71 : State := .scan 6129077031 12146000640 163 2
private def z71 : Certificate := (decode 4096 0x1e1e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae13fdd9e3c7bc1e3c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef555555555555555555555555555555555555555555555555555557bbfbb3cf783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f55555555555555555555555555555555555555555555555555b6feec03de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e7878f555555555555555555555555555555555555555555555557ebfbb03cf1e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1ef078f1e3de0f783c079ef3c3d555555555556781e03cf79e7aaaaaaaaab0f55555555555555555555555555555555).1
private def s72 : State := .scan 600831 1178880 101 3
private def z72 : Certificate := (decode 4096 0x3de780f7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc7bd55555555555555555555555555555555555555555555555555555555555555555555555555a73feecf1ef07bcf0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555605feec7bc7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf4ff764feaaaaaaaaaaaaaeafdd98fe7bcf01e3de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555b97fbb3c7bc1f7eaaaaaaaaacc01eb33cf3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f3d55555555555555555555555555555555555555555555555555555555555887fbb31ef07bc0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e3d555555555555555555555555555555555555555555555cafeec783c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f3d5555555555555555555555555555555555555555564bfbb0fd5555555567d5555555).1
private def s73 : State := .scan 4759182351 9444007680 199 2
private def z73 : Certificate := (decode 4096 0x1e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf4ff76001e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f5555555555555555555555555555555555555555555555555555555555555555555555555fc7fbb03cf0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef007bd5555555555555555555555555555555555555555555555555555555555555556e1feecf1ef078f1e3de0f783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bd555555555555555555555555555555555555583c079e3c078f07bcf1e1e3c79e3cf555555555555555555559e00783de78f0f1e3deaaaaaaaaaaaac03de78f0f1eaaaaaaaab07bcf3d555555555555555555555555555555555555555).1
private def s74 : State := .scan 4759182351 9444007680 151 2
private def z74 : Certificate := (decode 4096 0x1e3de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f03d55555555555555555555555555555555555555555555555555555555555555555555712ffbb1e79e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadc9ff763c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555823feecf1e3de0f0f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f07878f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555ae7fbb3df555555555555).1
private def s75 : State := .scan 4139124759 8220330240 229 2
private def z75 : Certificate := (decode 4096 0x79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad73fdd9e3de0f1e3c7bc3c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c7bd555555555555555555555555555555555555555555555555555555555555555711feecf0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef007aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab70ff760f01e78f01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef5555555555555555555555555555555555555555555559e03c03de78f0f1e3cf1e1e78783de0f78f3c787bd55555555555555555555555555555583de78f0f1e0f1e1e78783deaaaaaaaaaacf1e0787bd5559e3d55555555555555555555555555555555555555555555).1
private def s76 : State := .scan 4139124759 8220330240 151 2
private def z76 : Certificate := (decode 4096 0x1e3c79e3c7bc1e78f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783def555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555760ffbb3cf3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e0f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555558f7fbb00f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555cd7fbb03cf7d5555555555555555555).1
private def s77 : State := .scan 47465649 94310400 331 2
private def z77 : Certificate := (decode 4096 0x1e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de3d55555555555555555555555555555555555555555555555558f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef07878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab31e1e3c79e3c3cf0f07bc1ef1e78f0f3de781ef555555555555555555555555555563c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaac1e1e78783de0f78f3c7879ef3c3d5555555555555555555555663c3cf0f07bc1ef1e78f0f7aaaaaaaaaaaaaaab3c3c1ef07bc79e3deaaaaaaaaaac0f07bc7aaaaacde0f78f7aaaaac1ef3d55555555555555555555555555).1
private def s78 : State := .scan 47465649 94310400 281 2
private def z78 : Certificate := (decode 4096 0xf07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3d555555555555555555555555555555555555555555555555555555555555555555555b27fbb37bc783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab24ff76001e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1ef55555555555555555555555555555555555555555555555555555555555555555556f1feecc078f3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c7bd5555555555555555555555555555555555555555555555555555555555555559bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c07d555555555555).1
private def s79 : State := .scan 47465649 94310400 239 2
private def z79 : Certificate := (decode 4096 0x1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3cf5555555555555555555555555555555555555555555555555555555555555555695feecde07879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c7bd555555555555555555555555555555555555555555555555555555555555555555c17fbb303cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5cff7663c3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf4ff766f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab14ff767d5555555555).1
private def s80 : State := .scan 47465649 94310400 199 2
private def z80 : Certificate := (decode 4096 0xf3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae09ff76079e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafc1ff76078f03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f0787bd55555555555555555555555555555555555555555555555555555555555562dfeecde79ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555568dfeecf1f5555555555).1
private def s81 : State := .scan 7736900787 15466905600 2739 1
private def z81 : Certificate := (decode 4096 0x3c3cf01e0f03de3cf780780f3c7878f3c01e1e0f1e3c3c1e0780f3c78f78001ef07879e03cf0f03c781e78f003c1ef00f00079ef03c79e078f0f3c3c007bcf781e0007bc78f1e78f781e781ef07bc03de01e3c00f00f0f3de7bc0078781e3c1ef3c7bc783de0783de0f01e3cf1e1e3c780781ef3c078f3c3c1e1e3c7800f1ef0780f3c7803de0f01e7bc1e03cf0f0079e3de78f781e7801e003c0f79e3c7bc7800f78f00f1e07bc781e01ef3c780f3de00f000f078f783de0f783c7bc1ef078f0f0001e0f783c3c783c01e3c0f03de00f1e7bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555).1
private def s82 : State := .scan 43860663 87237120 383 2
private def z82 : Certificate := (decode 4096 0x3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaab31e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f5555555555555555555555555555555555555555555555555555555555678783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1ef55555555555555555555555555555555555555555555555555560783de3cf1e1e7bcf3d55555555555566f07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc79e3c3cf79e07879e1e78f03de00f1e0f1ef5555555555555555555555555559e3c0f0f3c3cf1e07bc01e3c1ef5555555555555555555555559e0781e1e78f03de00f7aaaaaaaaaaaaaacf03c781ef03d55555555678f03d5555555555555555555555555555555555).1
private def s83 : State := .scan 43860663 87237120 331 2
private def z83 : Certificate := (decode 4096 0x3de78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555745feec7bc3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555705feec1ef0f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac73fdd98f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1ef5555555555555555555555555555555555555555555555555555555555555555555559f5555555555555).1
private def s84 : State := .scan 43860663 87237120 277 2
private def z84 : Certificate := (decode 4096 0x1e7bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555680ffbb1e07bc01e3c1e3c7bc783c78f78f1e7bc0f55555555555555555555555555555577dfeecdef3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e0f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555558f7fbb007879e1e78f03de00f1e0f1e3de3c1e3c7bc78f55555555555555555555555555555555555eb7fbb301e3c79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c3d55555555555555555555555555555555555557d5feecde3de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555957fbb3c07d5555555555555).1
private def s85 : State := .scan 43860663 87237120 211 2
private def z85 : Certificate := (decode 4096 0xf03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f03de0f0f1e3c7803c79ef03c1e078780780f1e7bcf783c0f1e3c01ef00f7800f1e1e3cf79e1e3c1ef0780f078f03de7bc1e07bc03de3cf783c3c01e001e78f0f00f79e1e01ef3c3c78f3c0f7800f1ef1e78f01e3cf78f3c781e3c780f3cf55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556ac7feec0f3de3cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557caffbb3c7bc03c7bc0f555555e13feecc1e7bc0f07bcf1e3def5555555555555863feecc781e3c7bc783c78f78f1e7bc0f07bdeaaaaaaaaaaaaaaaaaaaaaabc87fdd9bc7d5555555555555555).1
private def s86 : State := .scan 8728271937 17447424000 2103 1
private def z86 : Certificate := (decode 4096 0x7bc03de3cf783c3c01e001e78f0f00f79e1e01ef3c3c78f3c0f7800f1ef1e78f01e3cf78f3c781e3c780f3c781e1e3cf0007803c1e1e78f78f001e07bc03c3cf03c0783de7878f1e7bcf1e1e7bc783de0f0f3c0783c0f78f3de01e03cf1e1e3cf0078783c78f0f0781e03cf1e3de0007bc1e1e780f3c3c0f1e079e3c00f07bc03c001e7bc0f1e781e3c3cf0f001ef3de078001ef1e3c79e3de079e07bc1ef00f78078f003c03c3cf79ef001e1e078f07bcf1ef1e0f781e0f783c078f3c7878f1e01e07bcf01e3cf0f07878f1e003c7bc1e03d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555).1
private def s87 : State := .scan 8465107959 16924001280 3141 1
private def z87 : Certificate := (decode 4096 0x1e7bc0f1e781e3c3cf0f001ef3de078001ef1e3c79e3de079e07bc1ef00f78078f003c03c3cf79ef001e1e078f07bcf1ef1e0f781e0f783c078f3c7878f1e01e07bcf01e3cf0f07878f1e003c7bc1e03cf1e00f783c079ef0780f3c3c01e78f79e3de079e007800f03de78f1ef1e003de3c03c781ef1e07807bcf1e03cf7803c003c1e3de0f783de0f1ef07bc1e3c3c000783de0f0f1e0f0078f03c0f7803c79e3c7803de0f01e3cf79e001ef03c7807878f1e00f00f79e3de3c783c781e07803de3cf0078780079ef3c7bc0f3c078000f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555).1
private def s88 : State := .scan 600831 1178880 73 3
private def z88 : Certificate := (decode 4096 0xf1ef3de07bd5555559cfeecde0f78f783c3cf01e0f03de3cf780780f3c7878f3c01e1e0f1e3c3c1e0780f3c78f78001ef07879e03cf0f03c781e78f003c1ef00f07faaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae2a7ff767bc01ef00f7800f1e1e3cf79e1e3c1ef0780f078f03de7bc1edfd555555555555555555555555555555555555555555555567b7feec0bfaaaaaaab99fdd878f3c78f783de7bc7aaaaaaaaaaaaec7f7663c7bc3c03de7878f1e781ef001e3de3cf1e03c79ef1e78f03c78f01e78f03c3c79e000f00783c3cf1ef1e003c0f7807879e0780f07bcf0f1e3cf79e3c3cf78f07bc4feaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab061ffdd9e3c7bc1ef3c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba67fdd83c3c1e1e0f0f1e3cf0f1e7879e1eaaaaaaaaaaaaaaaaaaaaaaaaad29ff7663faaaaaaaaaaabd1fdd9e1f7eab61fdd98f3c7bc1e7eaaaaafefdd9879f5555555).1
private def s89 : State := .scan 3028789071 6027613440 421 2
private def z89 : Certificate := (decode 4096 0x7bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1ef5555555555555555555555555555555555555555555555555555555555555555555555555555555583de3cf1e07bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3cf5555555555555555555555555555555555555555555555555555556781e07879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e07801e3c1e3c7bc783c78f78f1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaab000f078f1ef1e0f1e3de3c7aaaaaaaaaaaaaaaaaac03c78f78f078f1ef7aaaaaaaaaaaaaac1e3c7bd5555555555555555555555555555555555555).1
private def s90 : State := .scan 3028789071 6027613440 367 2
private def z90 : Certificate := (decode 4096 0x3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadebfdd8f0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3def5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555b57fbb3c783c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd2ff767803de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555560f7d5555555555555).1
private def s91 : State := .scan 3028789071 6027613440 277 2
private def z91 : Certificate := (decode 4096 0x3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3def55555555555555555555555555555555555555555555555555555555555555555555555873feecf783c079e1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab987fdd9e003de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab007fdd83c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555573dfeec1ef3c787d5555555555555555555555).1
private def s92 : State := .scan 36650691 73090560 829 2
private def z92 : Certificate := (decode 4096 0x780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1ef55555555555555555555555555555555555555555555555555555555555555555567803de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3cf555555555555555555555555555555555555555555555555555555559ef3c003c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf007879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07879e3c780f3c78f01e079e3de0f7bd5555555555600f3c7bc1ef5555555558078f7bd555bd555555555555555555555555555555555555555555555).1
private def s93 : State := .scan 36650691 73090560 751 2
private def z93 : Certificate := (decode 4096 0x3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555583c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf0f3c003c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e07bc1e3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf7d5555555555555555555).1
private def s94 : State := .scan 36650691 73090560 709 2
private def z94 : Certificate := (decode 4096 0x3c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555560f0f03cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555560f0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c03d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556787d5555555555).1
private def s95 : State := .scan 36650691 73090560 661 2
private def z95 : Certificate := (decode 4096 0x78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacd9ff7601e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555d33feecf1e03c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e000f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555ed3feec1e1f555555555555).1
private def s96 : State := .scan 36650691 73090560 613 2
private def z96 : Certificate := (decode 4096 0x7bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafc5ff76783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab517fdd80780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555602ffbb07bcf1e3df555555555555).1
private def s97 : State := .scan 36650691 73090560 547 2
private def z97 : Certificate := (decode 4096 0x1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3c01e3cf781e0f03c3c03c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae6dff760f1e3de3c1e3c7bc3c1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf0f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555594bfeec7d5555555555555555).1
private def s98 : State := .scan 36650691 73090560 523 2
private def z98 : Certificate := (decode 4096 0xf78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f01e3cf79ef0781e3c7803de01ef001e3c3c79ef3c3c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab403ff76003c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f01e3cf79ef0781ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555578effbb1f555555).1
private def s99 : State := .scan 36650691 73090560 463 2
private def z99 : Certificate := (decode 4096 0x3c03c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3c01e3cf781e0f03c3c03c078f3de7bc1e078f1e00f7807bc0078f0f1e7bcf0f1e0f783c0783c781ef3de0f03de01ef1e7bc1e1e00f000f3c787807bcf0f00f79e1e3c79e07bc0078f78f3c780f1e7bc79e3c0f1e3c079e3c0f0f1e78003c01e0f0f3c7bc7800f03de01e1e781e03c1ef3c3c78f3de78f0f3de3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf34ffdd9e07879e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3c01e3cf781e0f03c3c03c078f3de7bc1e078f1e00f7807bc0078f0f1e7bcf0f1e0f783c0783c781ef3de0f03de01ef1e7bc1e1e00f000f3c787807bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1c3ff7678f03df555555555555555).1
private def s100 : State := .scan 15429940911 30844216320 2225 1
private def z100 : Certificate := (decode 4096 0x7bcf0f00f79e1e3c79e07bc0078f78f3c780f1e7bc79e3c0f1e3c079e3c0f0f1e78003c01e0f0f3c7bc7800f03de01e1e781e03c1ef3c3c78f3de78f0f3de3c1ef07879e03c1e07bc79ef00f01e78f0f1e7803c3c1e3c78783c0f01e78f1ef0003de0f0f3c079e1e078f03cf1e00783de01e000f3de078f3c0f1e1e787800f79ef03c000f78f1e3cf1ef03cf03de0f7807bc03c7801e01e1e7bcf7800f0f03c783de78f78f07bc0f07bc1e03c79e3c3c78f00f03de780f1e78783c3c78f001e3de0f01e78f007bc1e03cf783c079e1e03d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555).1
private def s101 : State := .scan 36650691 73090560 421 2
private def z101 : Certificate := (decode 4096 0x1e3c7878f3de7878f07bc1e03c1e3c0f79ef0781ef00f78f3de0f0f00780079e3c3c7eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabebbff760f78f3c787879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f03de0f0f1e3c7803c79ef03c1e078780780f1e7bcf783c0f1e3c01ef00f7800f1e1e3cf79e1e3c1ef0780f078f03de7bc1e07bc03de3cf783c3c01e001e78f0f00f79e1e01ef3c3c78f3c0f7800f1ef1e78f01e3cf78f3c781e3c780f3c781e1e3cf0007803c1e1e78f78f001e07bc03c3cf03c0783de7878f1e7bcf1e1e7bc783de0f0f3c0783c0f78f3de01e03d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557e67feecf7d5555555555).1
private def s102 : State := .scan 14990132619 29967129600 2339 1
private def z102 : Certificate := (decode 4096 0x3de3cf1e03c79ef1e78f03c78f01e78f03c3c79e000f00783c3cf1ef1e003c0f7807879e0780f07bcf0f1e3cf79e3c3cf78f07bc1e1e780f0781ef1e7bc03c079e3c3c79e00f0f078f1e1e0f03c079e3c7bc000f783c3cf01e78781e3c0f3c7801e0f78078003cf781e3cf03c7879e1e003de7bc0f0003de3c78f3c7bc0f3c0f783de01ef00f1e007807879ef3de003c3c0f1e0f79e3de3c1ef03c1ef0780f1e78f0f1e3c03c0f79e03c79e1e0f0f1e3c0078f783c079e3c01ef0780f3de0f01e787803cf1ef3c7bc0f3c00f001e07bcf1e3def5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555).1
private def s103 : State := .scan 600831 1178880 61 3
private def z103 : Certificate := (decode 4096 0xf7bcf1e1e3c7bc0f78f03c03deaaaaaaaaaaaadbf7ff7678f0f0f3c0783c0f78f3de01e03cf1e1e3cf0078783c78f0f0781e03cf1e3de0007bc1e1e780f3c3c0f1e079e3c00f07bc03c001e7bc0f1e781e3c3cf0f001ef3de078001ef1e3c79e3de079e07bc1ef00f78078f003c03c3cf79ef001e1e078f07bcf1ef1e0f781e0f783c078f3c7878f1e01e07bcf01e3cf0f07878f1e003c7bc1e03cf1e00f783c079ef0780f3c3c01e78f79e3de079e007800f03de78f1ef1e003de3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad6a7ff767878f1e781ef001e0feaaaaaaaaaaaaab2e1ffdd83efd5555555555555555559a7fbb1e783c0f3de78f783c78f1ef0fd55555555555555555592feecdf555).1
private def s104 : State := .scan 173640159 340765440 127 3
private def z104 : Certificate := (decode 4096 0x1e78f783cf3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e787bd55555555555555555555555555555555555555555555556ebfbb0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7bd5555555555555555555555555555555555555555555562bfbb00781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1ef555555555555555555555555555555555555555555e2feecf1e3de0f1ef03c0f3de78f783c78f1ef1e7bc1e0f5555555555555555555555555556780f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaac003cf79e3de0f1e3c7bc79ef55555555555555555581e78f1ef079eaaaaaacf7aaaaaaaaaaaaaaaaaaaaaaaaaaacf1ef0783c78f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d555555555555555555555555555555555693fbb078f1ef07bcf781e079ef3c7bc1e3c78f78f3def555555555555555555555555555555678f1ef078f781e079ef3c7bc3d55555555555556780f03cf79e3deaaaaaaaaaac003cf7aaaab3d555555555555555601e3c7bc1ef3de0781e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c78f783c7bc0f03cf79e3deaaaaaaaaaaab3c0781e7bd55555558007aaadeaaaaaaaaaaaaab078f1ef078f781e079ef5555555559e03c0f55555580f6f555555555555678f1ef078f7956f55555555555555555).1
private def s105 : State := .scan 17884936377 35439605760 157 2
private def z105 : Certificate := (decode 4096 0x3de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab54ff761e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf55555555555555555555555555555555555555555555555555555555555555555555771feecf1e3de0f03c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7bd55555555555555555555555555555555555555555555555555563bfbb3c3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783def5555555555555555555555555555555555555555555555555596feec03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaed7f76079e3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f5555555555555555555555555555555555559e3de0f1e3c7bc1ef0780f3de79eaaaaaaaaaab3c0f01e7bcf7aaaaaaaaac3d555555555555555555555555555555555).1
private def s106 : State := .scan 13717572561 27261235200 313 2
private def z106 : Certificate := (decode 4096 0x3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb8ff767801e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef3c780f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f3d5555555555555555555555555555555555558f078f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e078783de0f78f3c7879ef3c0f7aaaaaaaaaaaaaaaaaaaaacf007bc1ef1e78f0f3de787aaaaaaaaaaaaaaaab0781ef1e78f0f3de79eaaaaaaaaaaaac1ef1ef55555555555555555555555555555555).1
private def s107 : State := .scan 173640159 340765440 79 3
private def z107 : Certificate := (decode 4096 0xf78f3c78f783de7bc079ef03c1ef3c78f7bd555555555555c63feec0f3c78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de7bd55555555555555555555555555555555555573dfeecf1ef078f1e3de078f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab2cff7679e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f3d55555555555555555555555555555555555555555555555555555555555fa7fbb0780f3efd55555555555555555555555555555555555555763fbb3c3e03fbb30f0f0f556d7eecdef3c079e1e0f0f7aaaaaaab3a7fdd9e3de0f0f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad73fdd87eaaaaaaaaaaababf767bcf01f555555555555).1
private def s108 : State := .scan 12675731607 25216642560 331 2
private def z108 : Certificate := (decode 4096 0x3c79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1ef555555555555555555555555555555555555555f57fbb00f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab4aff760f79e3c1e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c7bd555555555555555555555555555555555555555555555be7fbb1e0f1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1ef5555555555555555555555555555555555555555555559e3c0f0f07bc1ef1e78f0f3de781e1e7879e3c0f7803deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf007bc1ef1e78f0f3de781e1e7879e3c0f7803deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e07bc79e3c3cf79e07879e1e78f03de00f55555555555555555555555555555583de3cf1e07bcf03c3cf0f3c783d5555555555555559e3c0f0f3c3cf1e0f555555555555559e0781e1e78f3d5555559e3d55555555555555555555555555555555555555555).1
private def s109 : State := .scan 9307683 17802240 41 3
private def z109 : Certificate := (decode 4096 0x3cf1ef1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf9fdd8f1ef07bcf7bd555555753fbb378f3de0f78f1e78f1ef07bcf781e079ef3c7bd55555555555555555555555555a0feec79e3de0f78f1e79eaaaaaaaaaab7bf7660079e3de0f78f1e7bd55555555555558dfbb30f1e7bcf01e78f783deaaaaaaaaaaaacde7bcf01e78f783de3c7aaaaaaaaaaaaaaacf7803cf1ef5555556603cf3d56f555555555555555555562fbb37999e3c7bc7bcf1e1e7bcf79e0f55555555555b1fbb079e3c3cf79ef7aaaaaaaaac8fdd9bc79e3c3cf5555560f0f7aaaacc7aaaaaaab3783de1edeaaaccf78f3cf55559bc3d99ef5679bd55559ef1e7acf5559bcf555555555).1
private def s110 : State := .scan 7798329 14991360 67 3
private def z110 : Certificate := (decode 4096 0x3c1e7bcf79e03cf1ef1eaaaaaaaaaaaaaccfdd81e1e7bcf79e03cf3d555555555555c9fbb3c7879ef7aaaaaaaaab33cf3de7bcf01e78f783def555555555555556e7eecc1e7bcf79e03cf3d5555555555667eecc3cf79ef3c079e3de1eaaaaaaaaaaaaab33f761e3c3cf79ef3c1eaaaaaaaaab13f766f1e1e7bcf79e03cf55555555555589fbb3c7879ef3de783d555555555663c3cf79ef7aaaaab30f3decdeaaaaaaaab3de3c3cf79ef3c079e3deaaaaaaaaaaaaae4fdd8f3c7879ef3de783d555555555560f0f3de7bcf0f5555555556603cf79ef555559879ef55555555981e3c3cf79ef3c3d55555555559e7aaab3078f0f3de7bcf0f55555555556678f0f3de7bcf55555555678f0f3de7bdeaaaaaab31e1e7bd5559bd555583d6678f0f3deaaaab31eaacf1eaccf55555).1
private def s111 : State := .scan 7798329 14991360 47 3
private def z111 : Certificate := (decode 4096 0x1e3de3de7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab18ff767bde7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab75fdd8f07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab59fdd8fe4feecc1ef1e3d555623fbb30f079e3de3d555559dfbb3783cf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaaaab5bf767bc01e79eaaaaacc079e3de0f78f1ef555555555678f7bd555555555555555555555abeecc78f78f78f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555580feec0f3c7bc1ef1e3d5555555555edfbb37bc079e3de0f78f1e78f1ef07bdeaaaaaaaaaaaaaaaaaaaafafdd8f7bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaab8bf763cf79ef3c079e3deaaaaaaaaaafcfdd980f3de7bcf01e79eaaaaaaaaaaacc3c79ef3c3d555566f3de783d555567bcf555555555555566f1f55555).1
private def s112 : State := .scan 288538173 569671680 127 2
private def z112 : Certificate := (decode 4096 0x1ef781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae17f763de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f7bd5555555555555555555555555555555555555556f3fbb31ef07bc79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab71fdd8f1e78f1ef07bcf781e079ef3c7bc1e3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaac79e3c7bc1ef3de0781e7bcf1ef078f5555555555555555555555560f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaacc0f783de7bc0f03cf79e3de1eaaaaaaaaaaaaaaaaaab31ef07bcf781e07bd555555563c0f03d5555559bc0f3d555607bdbd555555555555555555555).1
private def s113 : State := .scan 288538173 569671680 79 2
private def z113 : Certificate := (decode 4096 0x3c00f783c3cf01e78781e3c0f3c7801e0f78078003cf781e3cf03c7879e1e003de7bc0f0003de3c78f3c7bc0f3c0f783de01ef00f1e007807879ef3de007aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae2e7ff7678f781e0f79e3c7bc0f3c78783c3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaacb1ff7661e7bc1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783def55555555555555555555555555555555555555555555555555555555555555555555555555555f27fbb37bcf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab18ff767bcf3c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef555555555555555555555555555555555555555555555555555557bbfbb301f555555555555).1
private def s114 : State := .scan 7798329 14991360 37 3
private def z114 : Certificate := (decode 4096 0xf78f0f3de7bcf0078f7aab4dfdd9e3de0f3de0f79ef03c0f555555555558cfeec1e3de0f79ef03deaaaaaaaaaaca7f760f1e3de0f79ef03deaaaaaaaaaaaacf1e3de0f1ef7aacf3dbd5555555555555555555555555555589fbb31fba3f767bcf79e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac05ff763def1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555b57fbb3c7879ef7bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade7f767bcf01e1ef1e3cf1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaaaaaaad87f7678f783c3c79e3c7bc1ef3de07aaaaaaaaaaaaaaac0f3c78f783de7bdeaaaaaaaaaab1e78f55555555555555555555555555607eecde7d55).1
private def s115 : State := .scan 251559 468480 31 4
private def z115 : Certificate := (decode 4096 0x1e3cf79e3c7bc1e3de7bcf01e78f783de3c79ef55555555555555555617eec079ef3de780f3c7bc7aaaaaaaaaaaaab33f7678f0f3c7bd5bd5555555559e078f0f3de7bcf01ef555555555555678f0f3d55555560f3d56f555555555555661fab1e7bcf1e3de0f783deadeaaadeaaaaaaab33eb3de78f1ef0f3de7bcf01e78f783de3c7aaaaaaaaaaaaaaaabf3f7678f0f3de7bcf01e78f7aaaaaaaaaaaaad4fdd83c7879ef3de783d5555555555678f0f3d555555555555598f0f07bc79e3c3cf7aaaaaaaaacf0f3deaab0f6f5555566f1e3c7bd559bc7bd567aab0f6f59bd555555566f3c78783de3deaaacf3dbd55566f1eaaaab31ef555555).1
private def s116 : State := .scan 211561119 408046080 59 3
private def z116 : Certificate := (decode 4096 0x1ef1e79ef07bcf781e079ef555555555555633fbb0f1e3cf1e3de0f79ef03c0f555555555555555555a8feecf1e1e78f79e03cf1ef07bc78f3cf555555555555555559ef3c01e3de3d5555bd555555555555555559bc78079e3de0f78f1e78f1ef07bcf7bd55555555555555555555adfbb07bcf01e78f783de3c79e7aaaaaaaaaaaaaaaabcbf7678f0f3c7bcf01ef55555567bdeaaaaaaaaab378f3de7bcf01e78f783de3c79ef55555555555555555617eec3cf79ef3c079e3de0f7bd55555555555555b9fbb301e7bcf79e03cf1ef1eaaaaaaaaaaaaab30f1e7bcf07aaaaab379ef3c0f5555567bcf7aaaaaaaaaab1e1e1e7bcf79e03cf1ef5555555555555a9fbb301e7bcf79e03deaaaaaaaaab30f1e7bdeaacde7bdeab3d55555560f0f3c7bd5bd55555980f3d5566f55555555).1
private def s117 : State := .scan 7827761403 15505751040 157 2
private def z117 : Certificate := (decode 4096 0x7bcf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc7bd5555555555555555555555555555555555555555555555555555555555555555555631feec0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef007aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab70ff7678f1ef078f79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e3d55555555555555555555555555555555555555555555555fafeecf079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf57f76001e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d555555555555555555555555555555555555555581e78f1ef078f1e3de3cf783c079ef3c078f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1ef078f1e3c3cf783c1eaaaaaaab07bc7aaacf0f56f55555555555555555555555555555555).1
private def s118 : State := .scan 211561119 408046080 37 3
private def z118 : Certificate := (decode 4096 0xf3de780f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e0f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555730ffbb3c7bc1ef1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03d55555555555555555555555555555555555555555555555555555555555555555555555555d27fbb0fd555555555555797eecf3c3cf79ef3c079e3de0f01e079ef5555555e2feec3de7bc0f03cf7aaaaaaaaab79fdd8f3c78f783c7bc0f55556780f55587aaaaaaaaaaaaaaaaaaaaaaaaaaaaaad4fdd9bcf3de3cf1e1e78f781e079ef3c7bd5555555555582feecf79e007bc78f3c78f783de7bc0f03d5555555555555555555f0feecf1ef07878f3c78f783de7bc0f55555555555555581e78f1ef07bcf78f55555555555583c78f783de7bdeaaaaaaaaacf1eaaaaaaaaaaaaaaaaaaaaaaaaab83f7663c7d55555).1
private def s119 : State := .scan 6558394689 13057474560 409 2
private def z119 : Certificate := (decode 4096 0x7879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf3d55555555555555555555555555555555555555555555555555bb7fbb079e781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f55555555555555555555555555555555555555555555555555556cdfeec1ef1e78f03de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf79e0781e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783def5555555555555555555555555555555555555556781e3c0f7803c783c78f78f078f1ef1e3cf781ef555555555555555555555555555555555678f03c00f1e0f1e3de3c1e3c7bc78f3de07aaaaaaaaaaaaaaaaaaaaaaaaaaac003c1e3c7bc783c78f78f1e7bd55555555555555555558078f1ef1e0f1e3de3c79ef55555555555555555583c78f78078f1ef7aaaaaab078f5555555555555555555555555555555555555555555555).1
private def s120 : State := .scan 4779621 9369600 131 3
private def z120 : Certificate := (decode 4096 0x1ef07bc3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad27f760f1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e3de0f1ef03c0f3de78f7bd5555555555559e03c0f3de78f7aaaaaaaaaab000f3deaaaacf55555555555555555555598f783de3c79e3c7bc1ef3de0781e7bdeaaaaaaaaaaaaaaaab078f783de7bc0f03cf7aaaaaaaaaaaaaaab303de0f79ef03deaaaaaaaaab31ef07bcf79eaacf79eb2aaaaaaaaaac783c7bc1ef3de07bd55555555555981ef07bcf781ef555555555598f783de7bdeab3deaaaaaaaab078f783cf6f5555555981ef3d5566f55555555555).1
private def s121 : State := .scan 4779621 9369600 113 3
private def z121 : Certificate := (decode 4096 0x3cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3cf555555555555555555555555555555555555555555b47fbb3c7bc1ef0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c7bd5555555555555555555555555555555555555555557cbfbb0f03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab45fdd9e3c7bc1e3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaacf01e079ef3c7bc1e3c78f78f3de3d555555555555555555555580079ef3c7bc1e3c78f78f7aaaaaaaaaaaaaaaaac0f3c78f783cf55555567bd555555555555555555555555555555980f0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e787bd55555555555555555555555555555555555555555555555dafeecc7bc1ef1e78f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab29fdd8f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc0f783de7bc0f03cf79e3de0f1e3c7bc79ef555555555555555555555555555663de0f79ef03c0f3de78f783cf55555555555555567bc0f03cf79e3de7aaaaaaaaaaab03c0f3de79eaaaaaac0f3d55555555555555555555555567d5555).1
private def s122 : State := .scan 492300963 974438400 167 2
private def z122 : Certificate := (decode 4096 0x1e78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8dfdd981e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d555555555555555555555555555555555555559afeecc7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaab03c79e3de0f1e3c7bc79ef0783d55555555555555555566f3c7bc1e3c78f78f3de3d55555555555555678f78078f1ef1e7bd555555566078f78f7aaaaab31e3d5555555555555555555555555).1
private def s123 : State := .scan 4779621 9369600 101 3
private def z123 : Certificate := (decode 4096 0xf79ef3c00f0f3de781e1e79eaaaaaaaaaaaaeebfdd9e3de0f783de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac83fdd81e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bd5555555555555555555555555555555555555555555555555555defeecf1e3de0f03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac97f76780f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac003cf79e3de0f1e3c7bc79ef0780f3de780f1ef5555555555555555555555555555555581e78f1ef078f1e3de3cf783c079ef3deaaaaaaaaaaaaaaaaaaaaaacf1ef078f1e3c3cf7aaadeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab379ef3c079e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab22ff760f1e78f0f3c3c1ef07bc79e3c3deaaaaaaaaaaaaaaaaaaaaaafb3fdd98f783de3cf1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bd55555555555555555555555555555555555555555555555555555eefeec78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7bd555555555555555555555555555555555555555555555555565bfbb1faaaaaaaaaaaaaaaacf79f555).1
private def s124 : State := .scan 37859377941 75059865600 163 2
private def z124 : Certificate := (decode 4096 0x1e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3cf555555555555555555555555555555555de7fbb3c78f783cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd0ff7679ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c3d555555555555555555555555555555555555555555555555555d07fbb00f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bd55555555555555555555555555555555555555555555555555555eefeec0f3c78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c7bc1e3c78f0f3de0f01e7bcf01e3c1ef3c7bd555555555555555555555583de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaacf03c079ef3c078f07bdeaaaaaaaaaaaaaaaab0780f3c787aaacf3d555555555555555555555555555555555555555).1
private def s125 : State := .scan 377590059 749568000 249 2
private def z125 : Certificate := (decode 4096 0x3c07bd55557e1feecc3de0f07aaaaabd0ff7663c3c79ef1eaaaab378f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef555555555555555555555555555555555555555555555555555555563cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781ef5555555555555555555555555555555555555555555555555558f7acde0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3c3c78f3c7879e1e0f783def55555555555555555555555555555567801e0f79e3c3c78f3c7879e1e3d55555555555555555555601ef3c7878f1e78f0f3c3deaaaaaaaaaaaaaaaaaac1ef3c780f1e78f7aaaaaac7bd5555555555555555555555555555555).1
private def s126 : State := .scan 377590059 749568000 193 2
private def z126 : Certificate := (decode 4096 0x79e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab9aff767bde0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e783d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555e97fbb03de3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadb3fdd81e1e3deaaf13fdd9bc1e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac13fdd9e3de1f55555555555555).1
private def s127 : State := .scan 348912333 693350400 283 2
private def z127 : Certificate := (decode 4096 0x79ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd4ff760f01e78f01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c3d555555555555555555555555555555555555555555555555555555555555555555567801e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef007bd55555555555555555555555555555555555555555555555555583de78f01e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf555555555555555555555555555555558f1e78f03c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaacf007bc1ef1e78f0f3de79eaaaaaaaaaaaaaaac1e07bc79e3c3deaaaaaaaaac1ef3d55555555555555555555555555555555555555).1
private def s128 : State := .scan 348912333 693350400 211 2
private def z128 : Certificate := (decode 4096 0x3de3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac91ff76079ef1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555877fbb3c7bc1e3c78f79e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabacff763c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03d5555555555555555555555555555555555555555555555555555555555555555555555555555555867fbb3df555555555555555555).1
private def s129 : State := .scan 4779621 9369600 73 3
private def z129 : Certificate := (decode 4096 0x1e78f3c78f783de1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555a8bfeecf78f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafe9ff7601fd5555555555555663fbb1e7bc1ef1e3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555579cffbb3c78f783efd55555555555555a0feecf1e03cf1ef07bc3de0f78f3c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaaaaaaab0aff761faaaaaaaaaaaac6fdd9879f5555555).1
private def s130 : State := .scan 320234607 637132800 397 2
private def z130 : Certificate := (decode 4096 0x78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf007bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3cf5555555555555555555555555555555555555555555555555555555555555555555583c0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3def55555555555555555555555555555555555555555555555555555555555560f78f3c781ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f03c3cf1e07bc01e3c1e3c7bc783cf555555555555555555555555559e078f03de00f1e0f1e3de3c1ef5555555555555555555555678f03c00f1e0f1e3def5555555555556001e0f7aaaab0f6f55555555555555555555555555555555555555).1
private def s131 : State := .scan 320234607 637132800 313 2
private def z131 : Certificate := (decode 4096 0x79e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555575dfeecf003cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae1bfdd878f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3aff760f79e3c1e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c7bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555f17fbb1e3cf1e1f555555555555555555555).1
private def s132 : State := .scan 320234607 637132800 271 2
private def z132 : Certificate := (decode 4096 0x78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e0f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555e13feec7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c787bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555658ffbb3de78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c780f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555b23feec1e03cf7d5555555555).1
private def s133 : State := .scan 320234607 637132800 211 2
private def z133 : Certificate := (decode 4096 0x787bc1e03c1e3c0f79ef0781ef00f78f3de0f0f00780079e3c3c03de787807bcf0f1e3cf03de003c7bc79e3c078f3de3cf1e078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8fbff76079ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bc003cf783c0f783c3c78f1e00f1e7bc0f0781e1e01e03c79ef3de0f03c78f007bc03de003c7878f3de7878f07bc1e03c1e3c0f79ef0781ef00f78f3de0f0f00780079e3c3c03de787807bcf0f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556047feecf1ef078f1e3df555555555555555).1
private def s134 : State := .scan 1725443181 3391795200 73 3
private def z134 : Certificate := (decode 4096 0xf1e079ef3c7bc1ef5555555555cafeecf1e1e79e3de0f78f1e78f1ef07bcf781e079ef3c7bd55555555555555555555555555580feecf79e00f1ef07bc78f3c78f783c3de0f7aaaab2dfdd9e7bcf1ef07bd55555586feec003cf79e3def5555555581e78f1ef555bd5555555555555555555555555678f783de01e079ef3c7bc1ef55555555555f2feecf1e3de0f1ef03c0f3de7bd55555555559e03c0f3deaaaaaaac003d5567aaaaaaaaaaaaaab078f1ef078f781e079ef5555555559e03c0f3deaaaaaaac003d5567aaaaaaaaaaaaacf1e3de0f1e03d55607bd55556783d56f55555555555555555555555555555555).1
private def s135 : State := .scan 251559 468480 19 4
private def z135 : Certificate := (decode 4096 0x3def1e7bc7bd555559beedef1e7afeaaacdf76678f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3d5555555555555555555555555555558a7fbb378f7bcf7827f55555bcfeecf3c7bc1ef3de0781e7bcf1ef078f1e3cf79e07879e7aaaaaaaaba6ff7607879ef3c0f0f3deaaaaaaaaaaabbaff767bc1e03cf0f3c7879e1e0f783de3cf1e1e7bcf0f5555555555555555555555555ae7fbb3c03c7878f1e78f0f3c3c1ef07bc79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaabf4ff761ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaacd3fdd83de78f01e3cf1e1e78783de0f78f5555555555555555558f1e78f03c3c1ef07bdeaaaaaaaaacf007bc1ef7aaaaaab0783d56f55555555555555555555555555555555555555555555555555555555555555594feecc7f5555562fbb3de7bcf1e3de1ecf0f563deaaaaaaaaaab87dd9998f78f3de78f3d55555566f3cf79e3de0f1e3c7bc79ef0780f3cfe73feecf00f03cf1e1e0f0f07878f1ef55555555555555555555c93feec0f79e3c7bc0f3c78783c3c1e1e3d55555555555555555555555778ffbb07bcf1e03c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf21ff763c0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad81ff7678f03cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3d555555555555555555555555555555555555555555555555f77fbb3c5faaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaed7f761faacdf555).1
private def s136 : State := .scan 72700551 143823360 277 3
private def z136 : Certificate := (decode 4096 0x1e0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3c3c78f3c7879e1e0f783de3cf1ef555555555555555555555555555555555567801e0f79e3c3c78f3c7879e1e0f783def55555555555555555555555555807bcf1e1e3c79e3c3cf0f07bc3d555555555555555555555560f79e3c078f3c7879e7aaaaaaaaab1e0f1e7aaab3d555555555555555555555555559e0780f3c780f1e0f79e3c3c78f3c7879e1e0f783de3d55555555555555555555555555555559e00783de78f0f1e3cf1e1e78783deaaaaaaaaaaaaaaaaaaaaaac03de78f0f1e3cf1e1e78783deaaaaaaaaaaaaaaaaaaaab07bcf1e03c79e3cf55555563c1e3deaab7aaaaaaaaaaaaaaaaaaaaaaaab0780f3c7801e0f79e3c3c78f3c7bd55555555555555601ef3c7878f1e78f7aaaaaaaaaaaaab07bcf1e0f6f555555555555559e0003de78f0f1eaaaaaaaab07bcf3d555555807bcf5555bd555555555555555).1
private def s137 : State := .scan 16648426179 33079372800 283 2
private def z137 : Certificate := (decode 4096 0x1e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac93fdd83c079e3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf003c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de3d5555555555555555555555555555555555555555555555555807bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef3c780f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef555555555555555555555555555555563c1e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaacf1e078783de0f78f3c7879ef555555555555555567803de0f78f3c7bd555555555583c0f78f55556f55555555555555555555555555555555555).1
private def s138 : State := .scan 15339816261 30490552320 313 2
private def z138 : Certificate := (decode 4096 0x3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad93fdd9e00783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01ef55555555555555555555555555555555555555555555555555555807bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef3c780f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de3d55555555555555555555555555555555555555558f078f0f3c3c1ef07bc79e3c3cf79e07879e1e78f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e078783de0f78f3c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaacf007bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaac1ef07bc79e3c0f7ab3def55555555555555555555555555555555555555).1
private def s139 : State := .scan 14467409649 28764672000 313 2
private def z139 : Certificate := (decode 4096 0x3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabecff767807bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab34ff7603de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab94ff760f79e3c078f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef007aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e0f1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc0f5555555555555555555555555555555555555559e3c3cf007bc1ef1e78f0f3de781e1e7879e3cf5555555555555555555555555583c0f78f3c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaaaaaaac1ef1e78f03de781e1e7bd55555555678f03c3cf7aaaaaaab3c0f3d555555555555555555555555555555555555555555).1
private def s140 : State := .scan 72700551 143823360 199 3
private def z140 : Certificate := (decode 4096 0x3c0f3de78f783c78f1ef079e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab9aff76781ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f07bd55555555555555555555555555555555555555555a57fbb0780f3c7f55555555555555555555555555556001e781e3c7bc783c78f78f1e7bc7aaaaaaaaaaaaaaaaaaae21ff7678f783c78f1ef0f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c3d555555555555555555555555555555555555555555555555705feecf1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf73fdd83c079f7eaaaaaaaaaaaaaaaaaaaaaaaaac0f3c78f783c78f1ef00f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef55555555555555555555555555555555555555555555555555555555558a7fbb3cfd55555555555559e3de0f1e3c7bc7d5555555555555555555).1
private def s141 : State := .scan 14031206343 27901731840 331 2
private def z141 : Certificate := (decode 4096 0x78f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1ef55555555555555555555555555555555555555555555555556d9feec078f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabccff760f79e3c078f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef007bd555555555555555555555555555555555555555555563c1e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803d55555555555555555555555555555555555555559e3c0f0f07bc1ef1e78f0f3de781e1e7879e3c0f78f5555555555555555555555555555555559e00f783de3cf1e1e7bcf03c3cf0f3c783d55555555555555555555555555583c0f78f3c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaaaaaaac1ef1e78f03de781e1e79eaaaaaaaaacf1e07879e7aaaaaaaacf03c0f7ab3cf55555555555555555555555555555555555555555).1
private def s142 : State := .scan 72700551 143823360 163 3
private def z142 : Certificate := (decode 4096 0x3c0f3de78f783c78f1ef1e7bc1e03cf79e01e3de3c1e7aaaaaaac61ff761e0f1e3de3c1e7aaaaaaaaaaac21ff760f79e3c079e1e78f03de00f1e0f1e3de3deaaaaaaaaaaaaaaaaaaaaaaab0eff763c3cf03c3cf0f3c781ef0078f078f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaab66ff7678f079e3c3cf79e07879e1e78f03de00f1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaad6bfdd9e01ef1e78f0f3de781e1e7879e3c0f7803c7bd555555555555555555555555555555795feec1e07bc79e3c3cf79e07879e1e78f03de00f1ef5555555555555555555555555555555583de3cf1e07bcf03c3cf0f3c781ef03d55555555555555555559e3c0f0f3c3cf1e07bc7aaaaaaaaaaaaaaaab3c0f03c3cf1e0f555555559e078f3d555bd5555555555555555555555555555555555555555555555555555555555555555555555557cbfbb3c78f783c7bc0f03cf79e3de0f1e3c7bc01e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae5bfdd9e0f3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab06ff760f01e7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf0bfdd9e01faaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3df555555555).1
private def s143 : State := .scan 72700551 143823360 151 3
private def z143 : Certificate := (decode 4096 0x1e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c783c78f78f7aaaaaba87fdd9e01e3c1e3c7bdeaaaaaaaaad41ff760f0f7803c783c78f7aaaaaaaaaaaaab807fdd83de3cf1e00f0f3c3cf1e07bc01e3deaaaaaaaaaaaaaaaaaaad5bfdd9e3c0f0f3c3cf1e07bc01ef555555555555555555559e0781e1e78f03de00f55555555555556781e3c0f781eaaaaaaaab3c781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabcdfdd81e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e03c1e3c7bc783deaaaaaaaaaaadc1ff763c1ef0078f078f1ef1ef555555555555555a03feecf1e07879e3c0f7803c783c78f7aaaaaaaaaaaaaaaaaaaabceff767807879e1e78f03de00f1e0f1ef55555555555555555555555eb7fbb079e7bcf03c3cf0f3c781ef0078f07bd5555555555555555555555555e37fbb07bc79e3c0f79e07879e1e78f03de00f7aaaaaaaaaaaaaaaaaaaaab3c781e1e7879e3c0f7803d55555555555555555559e0781e1e78f03de3d55555555559e078f07aaaaacf1e3d555555555555555555555555555555555555555555555555555555555555555555555555566bfbb1f555).1
private def s144 : State := .scan 2767149 5153600 43 4
private def z144 : Certificate := (decode 4096 0x3c1e3de3cf7bd555555663c3deb378f3de3cf7aaaab3de3deab3d55563cf7bd56f555555660f1e7b7aaaac78f78f3de3d5567bdeaaab79eaaaac78f78f3de3deaaaab1e7bc7aaacf7bd55566f1e7bcf5567bd5563d555563c7bdbd5555).1
private def s145 : State := .scan 4651577469 8879652800 43 3
private def z145 : Certificate := (decode 4096 0x78f1ef1e7aaaaaaacc1e3de3cf79eaaaaaaac78f7bcf01e78f783de3c79e7aaaaaaaaaaaaaaababf763c79ef3de780f3c7bc1ef7aaaaaaaaaaaaaaaecfdd9ef1e1e7bcf79e03cf3d555555555555c9fbb1e78f0f3de7bcf07aaaaaaaaaaacf3d55555555563c3deb78f3c7879ef3def55555555591fbb1e7bc79e3c3cf7aaaaaaaaacf78f3deaab0f6f5555567b1e7bc79e3c3deaaaaaaab3de3cf7aaac3dbd555563cf78f56f55bd555555).1
private def s146 : State := .scan 102384513 195836800 59 3
private def z146 : Certificate := (decode 4096 0x7bde1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f763de78f0f3de7bcf07aaaaaaaaaaad8fdd9ef078f0f3deaaaaab3d555556f3c3cf79ef3c079e3def55555555555556a7eec79e78f0f3de7bcf03d55555555555747eecf78f3c7879ef3def55555555559bc79e3c3cf5555563d98f55555556f1e3cf1e1e7bcf79e1eaaaaaaaaaaac8fdd9ef078f0f7aaaaadeaaaab1e3cf1e1e7bcf79eaaaaaaaaac8fdd8f1e78f0f3de7bd5555555559879e3c3cf7aaaaaaab31e79eab1ecdeaaaaab1e3c79ef555661e7bd55663cf59ef555563c3dbd55987bd566f5555).1
private def s147 : State := .scan 102384513 195836800 43 3
private def z147 : Certificate := (decode 4096 0x3de3c7bc781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c7bd5555555555555555555555555555555555555555555b2feec79e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def5555555555555555555555555555555f8feecf78f079e3de0f78f1e78f1ef07bcf7bd55555555555555555555adfbb3c7879e3de780f3c7bd5555555567bcf07aaaaaaaaaaaaaaaaaaad9f7660f1ef3d555598f1e78f3c78f783de7bc0f03cf79e3de0f1e3c7bc7bd555555555555555555555555555555663fbb37bde0f78f1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaf07f763c079e3de0f78f1e78f1ef07bcf7bd5555555555555555555558dfbb3def3c079e3de0f78f1e79eaaaaaaaaaaaaaaab2bf766f1e1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaaaccfdd8f0f3de7bcf01e78f7aaaaaaaaaaaabd3f76603cf79ef3c07bd555555555661e3cf7bd559bcf79eaacf5555555555555558f1f5555).1
private def s148 : State := .power 2767149 5153600 37 1 3
private def z148 : Certificate := (decode 4096 0x1ef078f78f3de3cf5555555558f0f0f67bc3dbd5555583ded8fdd9ef0f6f5555583de3deaaadeaaaaaaab33cf1e078f07bcf1e1e3c79e3c3cf0f07bc3d555555555555555555555555557f1feede3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bd5555555555555555555555555555555555557c1feec7bde0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab85fdd9ef1ef783de3c79e3c7bc1ef3de0781e7bcf1ef55555555555555555555555555e0feecf1e1e3cf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaab1ef3c079e3de0f78f1ef55555555555555567bc01e78f783deaaaaaaaaac01e7aadeaaaaaaaaaaaaaaaaaaac5f766fab).1
private def s149 : State := .scan 85781619 164915200 67 3
private def z149 : Certificate := (decode 4096 0x3cf3cf79ef3c079e3de0f7bd55555555555555b9fbb30f3de7bcf01e78f783deaaaaaaaaaaaaaaecfdd879ef3de780f3c7bc1ef7aaaaaaaaaaaaaaab33f763de3c3cf79ef3c079e3d555555555555589fbb07879ef3de783d5555555556603cf79ef7aaaaab303de7bd55663dbdeb7bdbd55555555581e1e7bcf79e03cf1ef5555555555555727eec1e3c3cf79ef3c1eaaaaaaaaaab3c7879eaaaaaaacc0f1e1e7bcf79e1eaaaaaaaaaacf3d5558f3c7879ef3de783d555555555560f0f3de7bdeaaaaaab301e7bd555983d9bd5555558f07879ef5555598f55679bd5555).1
private def s150 : State := .power 85781619 164915200 59 1 2
private def z150 : Certificate := (decode 4096 0x7bc7bc7bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaaac07f767bde03cf1ef07bc78f3c78f783def555555555555555555557d7eec3cf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaad2fdd9e3c3c79ef3c1eaaaaac7bcf07aaaaacf79eaaaaaaaaaaaaade3de78f783de3c79e3c7bc1ef3de07bd555555555555555555555bdfbb3c0f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaae6fdd9bcf01e78f783de3c79e3c7bcf5555555555555555556d7eec79ef3de780f3c7bc1ef1e3cf5555555555555555585fbb0f3de7bcf01e78f783def555555555555556e7eecc079ef3de780f3c7bd5555555555559878f3de783d555559bcf79e0f555559ef3deaaaaaaaaaaaaab).1
private def s151 : State := .scan 4031736093 7915929600 67 2
private def z151 : Certificate := (decode 4096 0x79e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab10ff767bc7bc1e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaf37f766f1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f555555555555555555555555555555555555555556cbfbb1e78f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d55555555555555555555555555555555653fbb079e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555555b8feecc3c1ef1e3cf1e3de0f79ef03c0f3de78f787aaaaaaaaaaaaaaaaaaaaaaaaaaab21fdd9878079e3de0f78f1e78f1ef07bcf7bd55555555555555555555737eecde03cf1ef07bc78f3c78f783def555555555555555555558dfbb3de00f3c7bc1ef1e3cf3d55555555555555980f3c7bc1ef3d55555560f783deaaaab31ef555555555555555555).1
private def s152 : State := .scan 85781619 164915200 47 3
private def z152 : Certificate := (decode 4096 0x1ef1ef555ebeec7bc7bcf01e3c1ef3c7878f1e78f3d55555555555555555557b1feecf7bde78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac37f763c3de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f5555555555555555555555555555555555557b3fbb3c78783cf1ef07bc78f3c78f783de7bc0f55555555555555555555559dfbb079e3de0f78f1e78f1ef07bcf78f555555555555555555555edfbb3de00f3c7bc1ef1e3cf1e3def55555555555555555600f1ef07bc78f7aaaaaaaaab3c3c1ef7aaaade1eaaaaaaaaaaaaaaaaaaaaaab57dd8f797eaab57dd8f0fde3c79e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaab3bf767bdef3c079e3de0f78f1e79eaaaaaaaaaaaaaaab2bf761e7bcf79e03cf1ef07bc78f55555555555555557e7eecf1e1e78f79e1eaaaadeaaaaaaaaaab31f55555).1
private def s153 : State := .scan 85781619 164915200 41 3
private def z153 : Certificate := (decode 4096 0x3de7bc79e3c3c03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf17f7679ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd5555555555555555555555555555555555555555fcfeecf78f1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab49fdd800f78f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555556c3fbb3c3c1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaab781e3c79e3c7bc1ef3de07aaaaaaaaaaaaaaab0f1e78f1ef07bcf781eaaaaaaaaaaaaaab03cf1e3de0f79ef1eaaaaaaaaaaab1e781ef7aab7aaaaaaaaaaaaaaaaaaaaaaaaaaac0fdd9bc79ef1ef01e7bcf01e3c1ef3c7878f1e78f3d555555555555555555555555711feecf1e1e7879e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555555b8feecf79e00f1ef07bc78f3c78f783de7bc0f5555555555555555555559e3de0f0f1e79eaaaab03cf3d55583deadeaaaaaaaaaaaaaaaaaaaaaaaaaddf7667d5).1
private def s154 : State := .scan 3173919903 6266777600 137 2
private def z154 : Certificate := (decode 4096 0xf7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c3d5555555555555555555555555555555555558cfeecf783de7bc0f7aaaaaaaab19fdd983de78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555584feede79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555557e3fbb03cf1e3de0f79ef7aaaaaaaaaaac79e3c7bc1ef3de0781e7bcf1ef078f1ef5555555555555555555555555558f3c78f783de7bc0f03cf79e3de0f3d555555555555555555555560f1ef7aaaacc0f7bd558f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaac7bc1ef3de0781e7bd555555555bcf781e079ef5555555559e03c0f55555580f6f5555555555555555555).1
private def s155 : State := .scan 2659230189 5117524800 37 3
private def z155 : Certificate := (decode 4096 0x3c7879ef3de78078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3cf5555555555555555555555555555555555567bfbb3c7bc1e7bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade7f7601ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad67f7607bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab69fdd9e3c7bc1e3de0781e7bcf1ef078f1ef5555555555555555559e03c0f3de78f783cf5555555555555580079ef3c7bc3d55555555581e78f7ab7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab93f763c7bd5787eecde3de3cf78f555559beecc7878f7aab378f3de7bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaaac2fdd8f0f3de7bcf01e78f783deaaaaaaaaaaaaaab33f7678f0f3c7bd5bd5555555559ef1e78f0f3de7bcf01ef555555555555678f0f3d55555560f3d56f55555555555).1
private def s156 : State := .power 2767149 5153600 31 1 3
private def z156 : Certificate := (decode 4096 0xf1e7bc3de3cf78f3deaaaaaabd7dd8f0f1e7bc79e7aaaaaaade0f1ef585fbb01ef5599fbb3d5556781ef567aab07adeaaaaaaaaaaaacbf563decde78f0f3c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae93fddbde780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f3d555555555555555555555555555555555555555555555555555555555555555555555ec7fbb3de1eef7f763c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef555555555555555555555555555555555555555555555555555555aefeec003c0f3de7bd555555564bfbb03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf17f763cf781e079ef555555555fcfeecc3f555555555555556c7eecfaab).1
private def s157 : State := .scan 80247321 154608000 67 3
private def z157 : Certificate := (decode 4096 0xf3c1e78f783de3c79e3c7bc1ef3de3d555555555555555555555adfbb37bc079e3de0f78f1e78f1ef3d555555555555555557d7eec7bde7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaaab8bf763cf79ef3c079e3de0f78f1eaaaaaaaaaaaaaaaafcfdd980f3de7bcf01e78f78f555555555555559878f3de783d555559bcf79e07aaaaab3de7bd5555555555560f79e03cf1ef07bc78f3cf5555555555555555797eec1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaadcfdd9e3c3cf1ef7aadeaaaaaaaacde3de1e7bcf79e03cf1ef0f555555555555557a7eec3c3cf79ef3c079e3deaaaaaaaaaaaab53f76603cf79ef3c07bd555555555661e3cf7bd559bcf7bd567aaaaaaaab1e0f0f3de7bcf07aaaaaaaaaacc079ef3def55555661e3d9bd5555561eb31ef555555).1
private def s158 : State := .scan 80247321 154608000 59 3
private def z158 : Certificate := (decode 4096 0x1ef3c78f1ef1e7bc1e03cf79e03c783de7bd55555555555555555555555555eefeec783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f5555555555555555555555555555555555555acfeecf7bc78f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaad47f761e3de0f78f1e78f1ef07bcf781e079ef555555555555555555555555603fbb3c7879e3de780f3c7bc1ef7aaaaaaaaaaaab3de7807b7aaaaaaaaaaaaaaaaab378f1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def55555555555555555555555555555556e3fbb3c7bc78f3c78f783de7bc0f03cf79e3de0f3d555555555555555555555555555f0feecde3de0f78f1e78f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaaaaaaaaaaae07f763c0f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaae6fdd8780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb30f3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaab4bf7661e3cf79e03cf1ef1eaaaaaaaaaab379ef3c079e3def55555555567bc01ef5555981eaaaaaaaaaaaaaaab1f55).1
private def s159 : State := .scan 80247321 154608000 41 3
private def z159 : Certificate := (decode 4096 0x7bcf1e1e79e3c1ef3c7878f1ef555555555555649feecf79e00781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad97f7678f783c78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555713fbb03cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e78f1ef078f781e079ef3deaaaaaaaaaacf01e079ef5555555603dbd555555555555555555555555555555555b1fbb379e3cf78f3cf79e03c783de78f0f1eaaaaaaaaaaaaaaaabe8ff7678f0f3c79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555557e3fbb3de7803c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaacf1ef07878f3cf5555581e79eaaac1e7aadeaaaaaaaaaaaaaaaaaaaaaaaaaddf7663c7d5555).1
private def s160 : State := .scan 2969150877 5875104000 127 2
private def z160 : Certificate := (decode 4096 0x3cf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab74ff7678f783de1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae77f763cf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc3d5555555555555555555555555555555555555555555555555a6feec78f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacd7f7678f1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f5555555555555555555555555555555559e03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab000f3de78f783c78f1ef1e7bc1e0f5555555555555555555555581e78f1ef078f1e3de3cf7bd5555555555555678f783cf55555555555555555555555555555555).1
private def s161 : State := .scan 2487666951 4947456000 367 2
private def z161 : Certificate := (decode 4096 0x1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1ef5555555555555555555555555555555555555555555555555555555555555555555555558f078f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de07bd5555555555555555555555555555555555555555555555555555555555555559e3c0f0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3d5555555555555555555555555555555555555555555555555555567803de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf55555555555555555555555555555555555555555555560f03de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc79e3c0f79e07879e1e78f03de00f1ef555555555555555555555559ef3c0f03c3cf1e07bc7aaaaaaaaaab3c0f1e0f55555bd555555555555555555555555555555555).1
private def s162 : State := .scan 2487666951 4947456000 283 2
private def z162 : Certificate := (decode 4096 0x1e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab76ff760f01e783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaecbfdd9e007879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaff3fdd83cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555ee7fbb07bcf1e1f555555555555555555555).1
private def s163 : State := .scan 2487666951 4947456000 211 2
private def z163 : Certificate := (decode 4096 0x3c7800f783c3c1e3c787bd55555555555555555556187feec0f3c3c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef07bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557a2ffbb3c7bc1e3c78f0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab807fdd83cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555f77fbb3df555555555555555555).1
private def s164 : State := .scan 2327172309 4488785600 59 3
private def z164 : Certificate := (decode 4096 0xf1e7bdeaaab7bc078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb8ff763cf7bc7bc1ef3de0781e7bcf1ef078f1e3de3cf783c07bd555555555555555555555555555555555753fbb1e7bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555623fbb3c7879e3de780f3c7bc1ef1e3cf3d555555555555555567bcf0078f7aaadeaaaaaaaaaaaaaaaaac3deab1e7bde3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb1fdd8f7bc1ef1e3cf1e3de0f79ef03c0f3de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaf07f7678f0f1e7bcf01e78f783de3c79ef555555555555555558f79e03cf1ef07bc78f5555555555555559ef0079e3de3d5555555600f3d56f555555555555555558f3de3def3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaae2fdd9e3c3c79ef3c1eaaaaac7bcf07aaaaacf79eaaaaaaaaab078f0f1e7bdeaac7bd5bd5555559e3d5555555).1
private def s165 : State := .scan 86105375433 170573852800 163 2
private def z165 : Certificate := (decode 4096 0x3c079ef3c078f07bcf1e1e3d55555555555555555555847fbb3c78f780f1ef078f1e3de3cf783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad37f7679e3de0f1e3c7bc79ef0780f3de780f1e0f79ef555555555555555555555555555555571bfbb3c79ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaed7f76001e7bcf1ef078f1e3de3cf783c079ef3c078f0f5555555555555555555555555555555556078f3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaab1e3de0f1e3c7bc79ef0780f3de780f5555555555555555555555555678783c78f1ef1e7bc1e03cf79e03d55555555555555555555556f0781e3de3cf783c079ef3cf55555555555555558f1e1e7bc1e0f5555555583de0f07aaaaaab1e3d561eacf5555555555555555555555555555555).1
private def s166 : State := .power 2767149 5153600 29 2 3
private def z166 : Certificate := (decode 4096 0x7bc7bd9ef3c78f0f3de3cf1e1e7aaaaaaaaaac1ef1e79eaaaab3c1ef717eecf3d55583d6f5555555555555bcf79e3de0f1e3c7bc79ef0781eaaaaaaaaaaaaaaaaaaabf5fdd8f3de780f3c7bc0f3c7878f1e78f7aaaaaaaaaabb4ff7607bcf1e1e3c79e3deaaaaaaaaaaaab14ff761e780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaaf63fdd87eaaaaaaaaaaaaaaf2fdd9efa9fbb33ded8fdd987bc7aab83f76f3de3cf0f3c3c1ef07bc79e3deaaaaaaaaaaaaaaab02ff7678f0f3c0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03d5555555555555555555555555555555555556b3fbb3de7807bc1ef1e3cf1e3de0f79ef03c0f3de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaf07f7678f783c3c79e3c7bc1ef3def5555555555556079e3c7bc1ef7aaaaaaaaab078f1ef7aaaaacf3d5555555555555555555555555607eec78faaaaaaab).1
private def s167 : State := .scan 63644427 123686400 79 3
private def z167 : Certificate := (decode 4096 0x1e1e3c7bd5557bbfbb303c0f3de78f783cf555555555555b2feecc3c79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaac27f766f3c79e3c7bc1ef3de0781e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab31fdd9ef1e0f78f1e78f1ef07bcf781ef555555555555555555643fbb301e78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaac1ef07bc78f3c78f783def555555555555555598f783de3c79e7aaaaac78f3deacf555555555555555555555583c3cf0f78f1e78f1ef07bcf781e079ef3c7bc3d55555555555555555555555557c3fbb3de7803c7bc1ef1e3cf1e3de0f79ef5555555555555555559e3de0f0f1e7bd555581ef55bd5555555555555555556603cf1e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaabfbf767bcf0078f783de3c79e7aaaaaaaaaaacf1ef07bdeaaaaaaaaaaaaaaab30f0780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb3de7803c7bc1ef5555559e3d5555555566f3de00f3c7bc1ef1e3deaaaaaaaaaaaab301e78f787aaaaac1ef1eaaacdeaaaaaaacf7800f3d56f5555980f555555555555).1
private def s168 : State := .scan 4646043171 9152793600 79 2
private def z168 : Certificate := (decode 4096 0x7bcf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae8bfdd9e3c3c3de0781e7bcf1ef7aaaaaaaaaaaac17f766f0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03d555555555555555555555555555555555555ecfeecf7879e3c7bc1ef3de0781eaaaaaaaaaaaaaaafc7f76603de0f78f1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaab21fdd87bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaab41fdd98f783de3c79e3c7bc1ef3def55555555555563c79e3c7bc1ef3deaaaaaaaaaac79e3c7bdeaaaab3cf55555555555555555555555).1
private def s169 : State := .scan 4264176609 8410675200 79 2
private def z169 : Certificate := (decode 4096 0x7bc3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f0078f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555ef3feecf1e1e3f7bfbb379ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaeb7f767bc03c0f3deaaaaaabc5fdd980f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab89fdd879e3c7bc1ef3de3d55555555557e3fbb31ef07bc78f3c78f783de7bc0f03cf79e3def555555555555555555555558f1e78f1ef07bcf781e079ef5555555555555555558f3c78f783de7bc0f03d5555555555555563d98f1ef078f7ab3d55555555555555555555555555555).1
private def s170 : State := .scan 3882310047 7668556800 103 2
private def z170 : Certificate := (decode 4096 0x1ef0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab4cff767bcf01e1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd5fdd87be5fdd98f783de78f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab29fdd8f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab89fdd8f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0f598f1ef078f781e079ef3c7bdeaaaaaaaaaaaacf01e079ef3deaaaaaaaab000f555bd555555555555555555555555555).1
private def s171 : State := .scan 63644427 123686400 59 3
private def z171 : Certificate := (decode 4096 0x79e1e7bcf79e007bc79ef1eaaaaabc0ff7678f783cf03c0f3de78f783c78f1ef1ef55555555555555555555a2feec3de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaade7f7601ef3de0781e7bcf1ef078f1ef555555555555555555556b3fbb3c78f783c7bc0f03cf79e3de0f7aaaaaaaaaaaaaaacf01e079ef3c7bc1ef55555555555556001e7bcf1ef7aaaaaaaac0f5555555555555555555555555555555555a9fbb379e3c3cf1fd55555f1fbb1ef2fd5e1fbb3de3cf1e1e78781e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaaab65fdd9ef3c03c78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555556a3fbb3c7bc1e1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaac0f3c78f783de7bc0f555555555555560f1e3de0f79ef1eaaaaaaaaaacf1eaaaaaaaaaaaaaaaaaaaaaaaaacde1fab1f55555).1
private def s172 : State := .scan 2767149 5153600 23 4
private def z172 : Certificate := (decode 4096 0xf79ef3c78f1e7bcf7bd5556e7eec3c7879ef3deaaaaaac4fdd9e3cf1e1e7bd555555d1fbb078f0f3deaaaaab3cf55555555555570fbb33de1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3d555555555555555555555555555555555555555555555555555555555555555555555977fbb3cf1e3deaaabddfdd9bcf783de3c79e3c7bc1ef3de0781e7bcf1ef078f55555555555555555555555555555643fbb31e47faaaaaac1f7607fbdef07bcf7837f555555558cfeec78f3de79e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555c3bfeecf79e02feaaaaaaaaecfdda7f5558fe5f9e7ecdf55555).1
private def s173 : State := .scan 52575831 103072000 137 3
private def z173 : Certificate := (decode 4096 0x7bc1ef1e3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e78f1ef07bcf781e079ef3c7bc1e3c7bd55555555555555555555555559e3c7bc1e3de0781e7bd555555556780f03cf7aaaaaaab01edeaaaaaaaaaaaaaaaaaab03def555660f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaab078f1ef07bcf781e079ef3c7bc3d5555555555555555555559e3c7bc1e3de07bd55556780f5559eaaaaaaaaaaaaade01e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaacf03de0f79ef03c0f55555555555563de079ef1eaaac7bc7aaacf3dbd555555555560f03de0f79ef03deaaaaaaaaab1ef03cf7bd558f7ab3d555555559e07bcf555bd555555555).1
private def s174 : State := .scan 52575831 103072000 127 3
private def z174 : Certificate := (decode 4096 0x1e3de0f78f1eaaaaaaaab3c78f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab65fddbc1e1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd9fddbc7bc7bc1ef3de0781e7bcf1ef078f1e3de3cf783c07bd555555555555555555555555555555555753fbb1ef1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab49fdd9e07bc1ef3de0781e7bcf1ef078f1e3de3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaab1ef03cf781e079ef3c7bc1e7aaaaaaaaaaaaaaaac7bc0f03cf79e3de0f7aaaaaaaaaaaaaaacf01e079ef3c7bc3d55555555555580079ef3c7bd555555581ef55555555555555555555555560f783de7aaaaaacc7d55).1
private def s175 : State := .scan 5415310593 10719488000 163 2
private def z175 : Certificate := (decode 4096 0x1ef783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f55555555555555555555555555555555555555555555555555b6feecf1e79ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3cf5555555555555555555555555555555555555555555555dafeec7bc0f781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7bd555555555555555555555555555555555555555570bfbb1ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd55555555555555555555555555555555555555559e03c0f3de78f783c78f1ef1e7bc1e03cf79e03c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab000f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f3c78f783c78f1ef1e7bc1e0f555555555555555555678783c78f1ef1e7bc7aaaaaaaaaaaab783c0f1ef1ef5555563cf55555555555555555555555555).1
private def s176 : State := .scan 52575831 103072000 103 3
private def z176 : Certificate := (decode 4096 0xf79e03cf1ef07bc78f3cf555555555555555559ef3c078f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555c97fbb3c79e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de3d5555555555555555555555555555555555555555555555555555555555555555555555555789feede0f79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c783d555555555555555555555555555555555555555555555555555555555555c87fbb78f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf3d555555555555555555555555555555555555555555555555555555defeec3f5555555555555559ef0079e3de0f78f1e7aaaaaaaaaaaaab301f555555).1
private def s177 : State := .scan 5310158931 10513344000 127 2
private def z177 : Certificate := (decode 4096 0xf79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5aff7678f783de3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf03fdd8f78f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3dfdd9e3c7bc1e0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1ef5555555555555555555555555555555555555555564bfbb3c0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac003cf79e3de0f1e3c7bc79ef0780f3de780f1ef5555555555555555555555555555555581e78f1ef078f1e3de3cf783c07bd5555555555555555555678f783c78f1e1ef55bd555555555555555555555555555555555555).1
private def s178 : State := .scan 4153490649 8245760000 281 2
private def z178 : Certificate := (decode 4096 0x3c1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07bd555555555555555555555555555555555555555555555555583c078f3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e03c783de78f0f1e3cf1e1e78783de0f78f5555555555555555555555555555555600f1e0f79e3c3c78f3c7879e1e0f783def55555555555555555555555555555600783de78f0f1e3cf1e1e78783deaaaaaaaaaaaaaaaaaaaaaac03de78f0f1e3cf1e1e7878f55555555555555555556079e3c3c78f3c7879e1ef5555555555555555bc1e1e3c79e3c3cf3d55555555555563c078f3c79eaaaaaac78f3d5555555555555555555555555).1
private def s179 : State := .scan 4153490649 8245760000 211 2
private def z179 : Certificate := (decode 4096 0x79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad73fdd81e78f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc4ff76787bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1ef5555555555555555555555555555555555555555555555555555555555555555555556b1feede0f00f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb0ff763c7879ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d555555555555555555555555555555555555555555555555555555560f783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd5555555555555555555555555555555555555555555555555555567d55555555555555555).1
private def s180 : State := .scan 4153490649 8245760000 173 2
private def z180 : Certificate := (decode 4096 0x7bcf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c0f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555c63feec7bc0f79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae9bfdd9e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557f5feecf3de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0aff7607d555555555).1
private def s181 : State := .scan 3838035663 7627328000 337 2
private def z181 : Certificate := (decode 4096 0xf79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f5555555555555555555555555555555555555555555555556f07878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de3d555555555555555555555555555555555555555555563c078f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac78f07879e1e0f783de3cf1e1e7bcf03c3cf3d555555555555555555555555555603cf0f07bc1ef1e78f0f3de781e1e7bd55555555555555555555555556078783de0f78f3c7879ef3c0f7aaaaaaaaaaaaaaaaaaaaac0f07bc1ef1e78f0f3de781ef55555555555555555555803de0f78f3c7879ef3c3d555555555555555583c0f78f3c7879ef555555555560f78f07bd56f555555555555555555555555555).1
private def s182 : State := .scan 3838035663 7627328000 283 2
private def z182 : Certificate := (decode 4096 0x3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf4ff760f01e3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaee3fdd8f01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f07bd5555555555555555555555555555555555555555555555555555555555555555555600783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac7d5555555555555).1
private def s183 : State := .scan 3838035663 7627328000 239 2
private def z183 : Certificate := (decode 4096 0xf3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf1bfddbc1e03c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555897fbb1e3cf1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab9cff7603c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f5555555555555555555555555555555555555555555555555555555555555555555555555555555555799feec1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f5555555555555555555555555555555555555555555555555555555555555555555555555555555619feedf55555555555).1
private def s184 : State := .scan 3838035663 7627328000 193 2
private def z184 : Certificate := (decode 4096 0x1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3d55555555555555555555555555555555555555555555555555555555557f2ffbb3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafd9ff7600f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafd1ff76079e3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c783d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555f77fbb3c7d55555555555).1
private def s185 : State := .scan 3522580677 7008896000 443 2
private def z185 : Certificate := (decode 4096 0x1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c7bd555555555555555555555555555555555555555555555555555563c0f79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de07bd5555555555555555555555555555555555555555555678f03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03d5555555555555555555555555555555555555555567801e7879e3c0f7803c783c78f78f078f1ef1e3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f0f3c781ef0078f078f1ef1e0f1e3de3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf1e07bc01e3c1e3c7bc783c78f7bd5555555555555555555555555556078f03de00f1e0f1e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaacf007bc01e3c1e3c7bc783cf55555555555555555555607801e3c1e3c7bc787aaaaaaaaaaaaaaab000f078f1ef5555555601e3c7bd5555560f3d55555555555555555555555555555).1
private def s186 : State := .scan 3522580677 7008896000 383 2
private def z186 : Certificate := (decode 4096 0xf3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555785feec079e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c01ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f3d555555555555555555555555555555555555555555555555555555555555555555555555560f03de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc79f555555555555555).1
private def s187 : State := .scan 3522580677 7008896000 337 2
private def z187 : Certificate := (decode 4096 0xf3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab46ff76079e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5aff76f0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabaaff763c01ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaccbfdd8f1e7d55555555555).1
private def s188 : State := .scan 3522580677 7008896000 311 2
private def z188 : Certificate := (decode 4096 0x3de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffbfdd8f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e7878f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555567dfeec3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabeeff7601e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de780f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555562dfeec7d555555).1
private def s189 : State := .scan 3522580677 7008896000 257 2
private def z189 : Certificate := (decode 4096 0xf0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c78f5555555555555555555555555555555555555555555555555555555b0bfeec78f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f3d555555555555555555555555555555555555555555555555555555555555555555555555555714ffbb0f3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac09ff7603c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e0f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555b63feecf3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae31ff760f01e7d5555555555555).1
private def s190 : State := .scan 3207125691 6390464000 599 2
private def z190 : Certificate := (decode 4096 0xf1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab78f07bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1ef55555555555555555555555555555555555563c0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1ef55555555555555555555555555555555555603c1ef3c78f781e78f0f078783c3c78f3c3c7bd55555555555555555555555555555555556003de78f1ef03cf1e1e0f0f07878f1e7bd555555555555555555555555555581e78f1ef03cf1e1e0f0f07878f1e7bd55555555555555555555555556f3c0f781e78f0f078783c3c78f7aaaaaaaaaaaaaaaaaaaaaac780f3c78783c3c1e1e3c7bd5555555555555555555601e3c3c1e1e0f0f1e3deaaaaaaaaaaaaaaaab078783c3c1e1e3c7bd55555555555555563c01e1e0f0f1eaaaaaaaaaac1e00f0f7aaaaac3d55555555555555555555555555555).1
private def s191 : State := .scan 3207125691 6390464000 509 2
private def z191 : Certificate := (decode 4096 0x78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaace1ff76078f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f3d5555555555555555555555555555555555555555555555555555555555555943feec003c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1ef5555555555555555555555555555555555555555555555555555555555555555601e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1ef55555555555555555555555555555555555555555555555555555555555555583c0f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1ef00f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c7d5555555555555555555555).1
private def s192 : State := .scan 3207125691 6390464000 421 2
private def z192 : Certificate := (decode 4096 0x1e3cf0f3c0783c0f783de7bc1e03cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaabce7fdd83de3c0f078783c3c78f3c3c79e1e780f0781ef07bcf783c07bd555555555555555555555555555555555555555555d53feec780f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad89ff7679e78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab027fdd9e01ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf7bd55555555555555555555555555555555555555555555555555555698ffbb0f07bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef5555555555555555555555555555555555555555555555555555555555628ffbb03c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bd55555555555555555555555555555555555555555555555555555555e23feecf1f5555555555555555555555).1
private def s193 : State := .scan 52575831 103072000 61 3
private def z193 : Certificate := (decode 4096 0xf7bc79ef0780f3de780f1e0f79e3c3c78f3c079ef3cf55555a6bfeec0780f3de780f3deaaaaaaaaaaab057fdd83de7bc1e03cf79e03cf7aaaaaaaaaaaaaaaabe97fdd81e0f03de0f79ef0780f3de780f7aaaaaaaaaaaaaaaaaaaaaaabe17fdd83d7f55555555555555555555555555555555555555d07fbb1e7bc0f03cf79e07bdeab5f7fddbc1e4feaaaaaaaaaaaaaaac17f767bc7bc1ef3de07bd555555555753fbb33cf1e3de0f79ef1eaaaaaaaaaac27f76f1e78f1ef0079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc78f555555555555555555555555555555555555555555555555555a6bfeec7f555555555d8feec79ef07bc78f0f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf7bd555555555555555555555555555555555555555555555555555555555555555555555555555555d0bfeecf2fd555555555a0feecf003cf1ef07bc78f3c7aaaaaaaaaaaaaab1bf76607bcf01e78f783de3c79ef5555555555555555e5fbb31e7bcf01e78f783de3c79ef55555555555555555bcf79e01faaaaaab7d5555555555).1
private def s194 : State := .scan 3101974029 6184320000 353 2
private def z194 : Certificate := (decode 4096 0xf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f1e07bd555662ffbb003cf0f3c0783cf55555555555cf3feec078f3c3cf01e0f3d555555555555579cffbb078f1ef03c3c1e1e3c79e1e3cf0f3c078f555555555555555555555555ed3feec1e3c7bc783c7bc0f3c78783c3c1e1e3c79e1e3cf0f55555555555555555555555555555644ffbb3cf3c78f781e78f0f078783c3c78f3c3c7bd5555555555555555555555555555604ffbb001ef3c78f781e78f0f078783c3c78f3c3c7bd555555555555555555555555555555560f79e3c780f3c78783c3c1e1e3c79ef5555555555555555555558078f0f078783c3c78f3deaaaaaaaaaaaaaaaaab3c7803c3c1e1e3c7bd55555555555583c01e1e3d5555560f0f3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555).1
private def s195 : State := .scan 998940789 1963521600 157 3
private def z195 : Certificate := (decode 4096 0x781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaae97f7678f1ef078f781e079ef3c7bc1e3c78f78f3def555555555555555555555559e03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaac003cf79e3de0f1e3c7bc7bd55555555555555556079e3c7bc1e3c7bd55555555678f7aaaaaaaaaaaaaaaaaaaaac1e3c7bc1e3de0781e7bcf1ef078f1e3de3cf7bd55555555555555555555556780f03cf79e3de0f1e3c7bc79ef55555555555555555555580079ef3c7bc1e3c7bd555555555555581e78f1ef079eaaaaaadeaaaaaaaaaaaaaaaab3c78f783c780f03cf79e3de1eaaaaaaaaaaaac003cf79ef55555581ef555555559e000f3deaaaacf555580f6f55555555555555).1
private def s196 : State := .scan 2767149 5153600 17 4
private def z196 : Certificate := (decode 4096 0xf1e7bcf79e03cf1ef03c1e3d5557dbfbb0f783c7aaaaab2dfdd879ef3c7bc1e3d55555555bafeec3c0f3de78f783cf555555555558afeecf0f781e079ef3c7bc1ef55555555555555c2feec7bc0f3de0781e7bcf1ef07aaaaaaaaaaaaaaac7bc0f03cf79e3de0f555555555555556780f03cf79e3de0f555555555555580079ef3c7bd555555581e3cf7aac7bd59e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaecfdd9bdef1e7bc79e3c3cf7bd555555555559beedef1e7bcf78f3de0f03d555555555907fbb1ef03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaac57f7678f0f3cf1ef07bc78f3c78f783de7bc0f03cf079ef3deaaaaea3fdd9e3de0f1e3c7879ef1eaaaac1ef1eaab3cf6f55555555555555555555555555555555555555603fbb3de780f3c7bc1ef07f55555555555555555555555566fbb3c7bc078f07bd7eaaaaaaaabb8ff767eaac5f767d5).1
private def s197 : State := .scan 10379575899 19954862080 47 3
private def z197 : Certificate := (decode 4096 0x1e3de3cf3deab10ff7678781e7bcf1ef078f1ef555555555555556cbfbb078f783de7bc0f03cf79e3de0f3d55555555555555555555653fbb3c7879e01e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaaaaac6fdd9ef3c01e3de0f7bd5555559e3d55555555555555555555abeec78f7879e3de0f78f1e78f1ef07bcf781ef5555555555555555555556f7eecf1e03cf1ef07bc78f3c78f7bd555555555555555556d7eec1ef3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaaac2fdd9e3c3cf1ef3c3d5555bd55555555555bc1e0f3de7bcf01e78f783deaaaaaaaaaaaaaab33f761e3c3cf79ef3c079e7aaaaaaaaaaaaac4fdd9e3c3c7b7aaaaaaaaacf03c7879ef3de787aaaaaaaaaab3cf55560f5bd55555555).1
private def s198 : State := .scan 334825029 623589440 31 4
private def z198 : Certificate := (decode 4096 0x1e7bcf7aaaab1ef3c7879ef3de1ef5eefeec001e079ef3c7bd55555555578bfbb3c3de0f79ef03c0f3deaaaaaaaaaaaac67f76f03cf1e3de0f79ef03c0f55555555555555584feec79e3c7bc1ef3de0781eaaaaaaaaaaaaaaafc7f76079e3c7bc1ef3de0781eaaaaaaaaaaaaaaaac1e3c7bc1ef3de07bd5555555555559e07bc1ef3de07aaaaaaaaab1ef03cf78f55563de3d55679edeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad8fdd9ef3eaaab1e7bcf1e3def783de3c79e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaaaaaaaabc1fdd8f01e78f783de3c79e3c7bc1ef3deaaaaaaaaaaaaaaaaaaaab1bf767bc079ef3de780f3c7bc1ef55555555555555599fbb3c7879e3def55bd555555555555558f1ef3c3cf79ef3c079e3deaaaaaaaaaaaab53f760f3c7879ef3de783d55555555555d1fbb3de0f1e1ef55555bd5555580f3c7879ef3def55555555591fbb3de0f7ab7aaaaac1ef0f6f5556f555555558f3d59bcf1e3c0f7bd56f55bd55563c7bd5555555).1
private def s199 : State := .scan 9709925841 18707683200 37 3
private def z199 : Certificate := (decode 4096 0xf3cf79ef3c079e3de0f78f03d66bfbb3c78f783c7bc0f55556780f5559eaaaaaaaaaaaaaaaaaaaaaaaaaab73f767bcf1e3de079e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaab71fdd9e1ef07bc78f3c78f783de7bc0f03cf79ef5555555555555555555555555703fbb0079e3de0f78f1e78f1ef07bcf7bd55555555555555555555737eecf1e1e78f79e03cf1ef5555555559ef3c1eaaaaaaaaaaaaaaac1e780f3c7bc1ef1e3cf1e3def555555555555555557d7eec3de7bcf01e78f783de3c79ef55555555555555555c5fbb3c7879e3de783d55556f5555555556783c3cf79ef3c079e3de3d55555555555557a7eecf1e1e78f7ab7aaaaaaaac1e3c3cf555556f55555555555).1
private def s200 : State := .scan 7700975667 14966146560 67 3
private def z200 : Certificate := (decode 4096 0x1e3cf1e1e7bcf79e00f1e3de0f79ef03deaaaaaaaaaaab89fdd9e3de0f0f1e78f1ef07bcf7bd55555555555581e78f1ef07bcf7aaaaaaaaaab078f1ef07bdeaaaaaaab3c7aaaaaaaaaaaaaaaaaaaaaaaaaf0fdd9e1e78f0f3c1ef3de0781eaaaaaaaaaf67f767bcf00f07bc78f3c78f783de7bc0f55555555555555555590feecf1ef07878f3c78f783def5555555555581e78f1ef7aaaaaab078f1ef7aaaaacf3d55555555555555555555555583c7879e3c79e3c7bc1ef3de07bd5555555555555598feecf79e00f1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaacf1ef07878f3cf555558f07bd5bd5555555555555555555559e3c3cf1ef3c01e3de3d55559eaaaaaab3def55555555555).1
private def s201 : State := .scan 334825029 623589440 19 4
private def z201 : Certificate := (decode 4096 0x79e3de3cf3c79e3d555763fbb07bc1ef1e3cf7aaaaaaaab41fdd9e3c3c79ef3c079e3de0f78f1e7aaaaaaaaaaaaaaaab1ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaab3de7803c7bc1ef1e1edeaaaaaaaaacf0f07bc0f56f555556f03cf56f3d555555555555555555555555562fbb3cf3de78f1ef3c7879ef3de7800f57abfbb3c7bc1e3c7bc1ef3de07aaaaaaaaaaca7f760f1e3de0f79ef1eaaaaaaaaab89fdd83c78f783de7bdeaaaaaaaaacf1e3de7aaaaaaaaaaaaaaaaaaaaaaaaaaf8fdd97eaaaaaaab07dd8f78f3de78f7aaaaaab7bde0f79ef1eaaaaaac67f761faadf555).1
private def s202 : State := .power 189 320 11 1 4
private def z202 : Certificate := (decode 4096 0xf3de78f78f3deaaaaac5f7678f78f7bdb1fbb3de78f1ef07bc3dbd5559e0f6f55bd555555555560f79e3c7bc1ef1ef5556f55555555bd555556bbb3f3fd6bbb327fb5dd9e3cf55d9fbb31e7bcf79e03c78f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803d55555555555555555555555555555555555555555555555555555a27fbb3c7bc1f1feaaaaaaaaaaaaaaecfdd987fad7766f3de3de3cf79eaaaaab97dd9bc7bde3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e3d55555555555555555555555555555555555ce7fbb1e7bcf79ef03c0f3de78f783c78f1ef00f1e3de3c79ef1eaaaaaaaaaaac11ff7678f1e3de3c1e3c7bc78f3deaaaaaaaaaaaaaaab287fdd83c079e781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab16ff76781bfaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb9fdd8bfaaaaaab97dd9bc79e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f55555555555555555555555555555555555555555555555555555555555555555555555555555e77fbb39fd572fbb31fccf5fab07dd9ef78f3de78f7aaaaaabaf766f781e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc8ff761faaebdd9998faaaab).1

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
  fcheck_sound z3 s3 [s2] ⟨h2,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h4 : s4.Closed :=
  fcheck_sound z4 s4 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h5 : s5.Closed :=
  fcheck_sound z5 s5 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h6 : s6.Closed :=
  fcheck_sound z6 s6 [s5] ⟨h5,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z13 s13 [s12] ⟨h12,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z16 s16 [s15] ⟨h15,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h17 : s17.Closed :=
  fcheck_sound z17 s17 [s1,s3,s4,s6,s7,s8,s9,s11,s14,s16] ⟨h1,⟨h3,⟨h4,⟨h6,⟨h7,⟨h8,⟨h9,⟨h11,⟨h14,⟨h16,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z24 s24 [s23] ⟨h23,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h25 : s25.Closed :=
  fcheck_sound z25 s25 [s21,s22,s24] ⟨h21,⟨h22,⟨h24,True.intro⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z29 s29 [s28] ⟨h28,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h30 : s30.Closed :=
  fcheck_sound z30 s30 [s29] ⟨h29,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h31 : s31.Closed :=
  fcheck_sound z31 s31 [s25,s26,s27,s30] ⟨h25,⟨h26,⟨h27,⟨h30,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h32 : s32.Closed :=
  fcheck_sound z32 s32 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h33 : s33.Closed :=
  fcheck_sound z33 s33 [s32] ⟨h32,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z36 s36 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h37 : s37.Closed :=
  fcheck_sound z37 s37 [s36] ⟨h36,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h38 : s38.Closed :=
  fcheck_sound z38 s38 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h39 : s39.Closed :=
  fcheck_sound z39 s39 [s38] ⟨h38,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h40 : s40.Closed :=
  fcheck_sound z40 s40 [s39] ⟨h39,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h41 : s41.Closed :=
  fcheck_sound z41 s41 [s40] ⟨h40,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h42 : s42.Closed :=
  fcheck_sound z42 s42 [] True.intro (by decide +kernel)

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
  fcheck_sound z45 s45 [s44] ⟨h44,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h46 : s46.Closed :=
  fcheck_sound z46 s46 [s45] ⟨h45,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h47 : s47.Closed :=
  fcheck_sound z47 s47 [s46] ⟨h46,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h48 : s48.Closed :=
  fcheck_sound z48 s48 [s47] ⟨h47,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h49 : s49.Closed :=
  fcheck_sound z49 s49 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h50 : s50.Closed :=
  fcheck_sound z50 s50 [s31,s34,s35,s37,s41,s42,s48,s49] ⟨h31,⟨h34,⟨h35,⟨h37,⟨h41,⟨h42,⟨h48,⟨h49,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z54 s54 [s51,s52,s53] ⟨h51,⟨h52,⟨h53,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h55 : s55.Closed :=
  fcheck_sound z55 s55 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h56 : s56.Closed :=
  fcheck_sound z56 s56 [s54,s55] ⟨h54,⟨h55,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z61 s61 [s59,s60] ⟨h59,⟨h60,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h62 : s62.Closed :=
  fcheck_sound z62 s62 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h63 : s63.Closed :=
  fcheck_sound z63 s63 [s56,s57,s58,s61,s62] ⟨h56,⟨h57,⟨h58,⟨h61,⟨h62,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h64 : s64.Closed :=
  fcheck_sound z64 s64 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h65 : s65.Closed :=
  fcheck_sound z65 s65 [s64] ⟨h64,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z69 s69 [s68] ⟨h68,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h70 : s70.Closed :=
  fcheck_sound z70 s70 [s69] ⟨h69,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h71 : s71.Closed :=
  fcheck_sound z71 s71 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h72 : s72.Closed :=
  fcheck_sound z72 s72 [s65,s66,s67,s70,s71] ⟨h65,⟨h66,⟨h67,⟨h70,⟨h71,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h73 : s73.Closed :=
  fcheck_sound z73 s73 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h74 : s74.Closed :=
  fcheck_sound z74 s74 [s73] ⟨h73,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z78 s78 [s77] ⟨h77,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h79 : s79.Closed :=
  fcheck_sound z79 s79 [s78] ⟨h78,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h80 : s80.Closed :=
  fcheck_sound z80 s80 [s79] ⟨h79,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z83 s83 [s82] ⟨h82,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h84 : s84.Closed :=
  fcheck_sound z84 s84 [s83] ⟨h83,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h85 : s85.Closed :=
  fcheck_sound z85 s85 [s84] ⟨h84,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h86 : s86.Closed :=
  fcheck_sound z86 s86 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h87 : s87.Closed :=
  fcheck_sound z87 s87 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h88 : s88.Closed :=
  fcheck_sound z88 s88 [s72,s74,s76,s80,s81,s85,s86,s87] ⟨h72,⟨h74,⟨h76,⟨h80,⟨h81,⟨h85,⟨h86,⟨h87,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h89 : s89.Closed :=
  fcheck_sound z89 s89 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h90 : s90.Closed :=
  fcheck_sound z90 s90 [s89] ⟨h89,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h91 : s91.Closed :=
  fcheck_sound z91 s91 [s90] ⟨h90,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h92 : s92.Closed :=
  fcheck_sound z92 s92 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h93 : s93.Closed :=
  fcheck_sound z93 s93 [s92] ⟨h92,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z96 s96 [s95] ⟨h95,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z100 s100 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h101 : s101.Closed :=
  fcheck_sound z101 s101 [s99,s100] ⟨h99,⟨h100,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h102 : s102.Closed :=
  fcheck_sound z102 s102 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h103 : s103.Closed :=
  fcheck_sound z103 s103 [s88,s91,s101,s102] ⟨h88,⟨h91,⟨h101,⟨h102,True.intro⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z106 s106 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h107 : s107.Closed :=
  fcheck_sound z107 s107 [s104,s105,s106] ⟨h104,⟨h105,⟨h106,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h108 : s108.Closed :=
  fcheck_sound z108 s108 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h109 : s109.Closed :=
  fcheck_sound z109 s109 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h110 : s110.Closed :=
  fcheck_sound z110 s110 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h111 : s111.Closed :=
  fcheck_sound z111 s111 [s110] ⟨h110,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h112 : s112.Closed :=
  fcheck_sound z112 s112 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h113 : s113.Closed :=
  fcheck_sound z113 s113 [s112] ⟨h112,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h114 : s114.Closed :=
  fcheck_sound z114 s114 [s111,s113] ⟨h111,⟨h113,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h115 : s115.Closed :=
  fcheck_sound z115 s115 [s109,s114] ⟨h109,⟨h114,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z118 s118 [s116,s117] ⟨h116,⟨h117,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z121 s121 [s120] ⟨h120,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h122 : s122.Closed :=
  fcheck_sound z122 s122 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h123 : s123.Closed :=
  fcheck_sound z123 s123 [s121,s122] ⟨h121,⟨h122,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z126 s126 [s125] ⟨h125,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h127 : s127.Closed :=
  fcheck_sound z127 s127 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h128 : s128.Closed :=
  fcheck_sound z128 s128 [s127] ⟨h127,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h129 : s129.Closed :=
  fcheck_sound z129 s129 [s123,s124,s126,s128] ⟨h123,⟨h124,⟨h126,⟨h128,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h130 : s130.Closed :=
  fcheck_sound z130 s130 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h131 : s131.Closed :=
  fcheck_sound z131 s131 [s130] ⟨h130,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h132 : s132.Closed :=
  fcheck_sound z132 s132 [s131] ⟨h131,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h133 : s133.Closed :=
  fcheck_sound z133 s133 [s132] ⟨h132,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h134 : s134.Closed :=
  fcheck_sound z134 s134 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h135 : s135.Closed :=
  fcheck_sound z135 s135 [s115,s118,s119,s129,s133,s134] ⟨h115,⟨h118,⟨h119,⟨h129,⟨h133,⟨h134,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z138 s138 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h139 : s139.Closed :=
  fcheck_sound z139 s139 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h140 : s140.Closed :=
  fcheck_sound z140 s140 [s136,s137,s138,s139] ⟨h136,⟨h137,⟨h138,⟨h139,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h141 : s141.Closed :=
  fcheck_sound z141 s141 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h142 : s142.Closed :=
  fcheck_sound z142 s142 [s140,s141] ⟨h140,⟨h141,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h143 : s143.Closed :=
  fcheck_sound z143 s143 [s142] ⟨h142,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z147 s147 [s146] ⟨h146,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z151 s151 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h152 : s152.Closed :=
  fcheck_sound z152 s152 [s149,s150,s151] ⟨h149,⟨h150,⟨h151,True.intro⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z156 s156 [s153,s154,s155] ⟨h153,⟨h154,⟨h155,True.intro⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z159 s159 [s158] ⟨h158,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h160 : s160.Closed :=
  fcheck_sound z160 s160 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h161 : s161.Closed :=
  fcheck_sound z161 s161 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h162 : s162.Closed :=
  fcheck_sound z162 s162 [s161] ⟨h161,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z165 s165 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h166 : s166.Closed :=
  fcheck_sound z166 s166 [s164,s165] ⟨h164,⟨h165,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z169 s169 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h170 : s170.Closed :=
  fcheck_sound z170 s170 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h171 : s171.Closed :=
  fcheck_sound z171 s171 [s167,s168,s169,s170] ⟨h167,⟨h168,⟨h169,⟨h170,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h172 : s172.Closed :=
  fcheck_sound z172 s172 [s144,s145,s148,s156,s159,s160,s163,s166,s171] ⟨h144,⟨h145,⟨h148,⟨h156,⟨h159,⟨h160,⟨h163,⟨h166,⟨h171,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h173 : s173.Closed :=
  fcheck_sound z173 s173 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h174 : s174.Closed :=
  fcheck_sound z174 s174 [s173] ⟨h173,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h175 : s175.Closed :=
  fcheck_sound z175 s175 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h176 : s176.Closed :=
  fcheck_sound z176 s176 [s174,s175] ⟨h174,⟨h175,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h177 : s177.Closed :=
  fcheck_sound z177 s177 [] True.intro (by decide +kernel)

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
  fcheck_sound z180 s180 [s179] ⟨h179,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z183 s183 [s182] ⟨h182,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h184 : s184.Closed :=
  fcheck_sound z184 s184 [s183] ⟨h183,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h185 : s185.Closed :=
  fcheck_sound z185 s185 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h186 : s186.Closed :=
  fcheck_sound z186 s186 [s185] ⟨h185,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h187 : s187.Closed :=
  fcheck_sound z187 s187 [s186] ⟨h186,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h188 : s188.Closed :=
  fcheck_sound z188 s188 [s187] ⟨h187,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h189 : s189.Closed :=
  fcheck_sound z189 s189 [s188] ⟨h188,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h190 : s190.Closed :=
  fcheck_sound z190 s190 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h191 : s191.Closed :=
  fcheck_sound z191 s191 [s190] ⟨h190,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h192 : s192.Closed :=
  fcheck_sound z192 s192 [s191] ⟨h191,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h193 : s193.Closed :=
  fcheck_sound z193 s193 [s176,s177,s180,s184,s189,s192] ⟨h176,⟨h177,⟨h180,⟨h184,⟨h189,⟨h192,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h194 : s194.Closed :=
  fcheck_sound z194 s194 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h195 : s195.Closed :=
  fcheck_sound z195 s195 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h196 : s196.Closed :=
  fcheck_sound z196 s196 [s172,s193,s194,s195] ⟨h172,⟨h193,⟨h194,⟨h195,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h197 : s197.Closed :=
  fcheck_sound z197 s197 [] True.intro (by decide +kernel)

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
  fcheck_sound z200 s200 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h201 : s201.Closed :=
  fcheck_sound z201 s201 [s198,s199,s200] ⟨h198,⟨h199,⟨h200,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h202 : s202.Closed :=
  fcheck_sound z202 s202 [s17,s20,s50,s63,s103,s107,s108,s135,s143,s196,s201] ⟨h17,⟨h20,⟨h50,⟨h63,⟨h103,⟨h107,⟨h108,⟨h135,⟨h143,⟨h196,⟨h201,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem close0 : (State.power 189 320 11 1 4).Closed := h202

end OddWeirdThreeEightElevenCertificateArithmetic

private theorem sameNumbers {oldN : List (ℕ×ℕ) → ℕ}
    (step : ∀ x xs, oldN (x::xs) = x.1^x.2*oldN xs) (empty : oldN [] = 1)
    (xs : List (ℕ×ℕ)) : oldN xs = OddWeirdThreeEightElevenCertificateCoordinates.number xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih => rw [step,OddWeirdThreeEightElevenCertificateCoordinates.number_cons,ih]

private theorem sameDivisorSums {oldS : List (ℕ×ℕ) → ℕ}
    (appendEq : ∀ xs ys, oldS (xs++ys) = oldS xs * oldS ys) (empty : oldS [] = 1)
    (one : ∀ x, oldS [x] = OddWeirdThreeEightElevenCertificateCoordinates.divisorSum [x])
    (xs : List (ℕ×ℕ)) : oldS xs = OddWeirdThreeEightElevenCertificateCoordinates.divisorSum xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih =>
    calc
      oldS (x::xs) = oldS [x]*oldS xs := appendEq [x] xs
      _ = OddWeirdThreeEightElevenCertificateCoordinates.divisorSum [x] *
          OddWeirdThreeEightElevenCertificateCoordinates.divisorSum xs := by rw [one,ih]
      _ = _ := (OddWeirdThreeEightElevenCertificateCoordinates.divisorSum_append [x] xs).symm

private theorem sameTerminalSums {oldS : ℕ → ℕ → ℕ}
    (step : ∀ p e, oldS p (e+1) = p*oldS p e+1) (empty : ∀ p, oldS p 0 = 1)
    (p e : ℕ) : oldS p e = OddWeirdThreeEightElevenCertificateTerminal.powerSum p e := by
  induction e with
  | zero => exact empty p
  | succ e ih => rw [step,OddWeirdThreeEightElevenCertificateTerminal.powerSum_succ_mul,ih]

private theorem transport (h : (OddWeirdThreeEightElevenCertificateArithmetic.State.power 189 320 11 1 4).Closed) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  change OddWeirdThreeEightElevenCertificateArithmetic.Power 189 320 11 1 4 at h
  intro a aLower
  have run := h a aLower
  intro xs hlen q e hexp fits candidate
  have localFits : OddWeirdThreeEightElevenCertificateCoordinates.TailFits (11 + 2) (xs ++ [(q,e)]) := by
    generalize hp : ((11 + 2):ℕ) = p at fits ⊢
    generalize ht : xs ++ [(q,e)] = factors at fits ⊢
    clear hp ht
    induction factors generalizing p with
    | nil => trivial
    | cons head rest ih =>
      rcases head with ⟨r,k⟩
      rcases fits with ⟨lower,large,prime,odd,pos,tail⟩
      exact ⟨lower,large,prime,odd,pos,ih _ tail⟩
  have numberEq := sameNumbers OddWeirdThreeEightPrimeAfterSevenSplitCoordinates.number_cons (by rfl) xs
  have coordinateSumEq (p a : ℕ) := (OddWeirdThreeEightPrimeAfterSevenSplitCoordinates.powerSum_eq_sum p a).trans
    (OddWeirdThreeEightElevenCertificateCoordinates.powerSum_eq_sum p a).symm
  have divisorEq := sameDivisorSums OddWeirdThreeEightPrimeAfterSevenSplitCoordinates.divisorSum_append (by rfl) (by
    rintro ⟨p,a⟩
    exact congrArg (fun s : ℕ => s*1) (coordinateSumEq p a)) xs
  have terminalEq := sameTerminalSums OddWeirdThreeEightPrimeAfterSevenSplitTerminal.powerSum_succ_mul (by intro p; rfl) q e
  obtain ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩ := candidate
  simp only [numberEq,divisorEq,terminalEq,coordinateSumEq]
    at noSubset lo deficient primeEq size positive small
  exact run xs hlen q e hexp localFits ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact transport OddWeirdThreeEightElevenCertificateArithmetic.close0
