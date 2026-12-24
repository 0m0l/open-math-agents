import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
The kernel checks this finite certificate by evaluating the exact integer
bounds and divisor subset residues at each leaf.

Checker, soundness proofs and transport by Maurizio Parton with Codex, taken from
the accepted proofs of the sibling steps. Uses the coordinate lemmas from #15985.
The certificate data below were generated with Claude Code.
-/

-- Credit: Maurizio Parton with Codex (checker, soundness proofs, transport)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H4.R1.H1.R1.H3.lean

namespace OddWeirdThreeEightNineCertificateCoordinates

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


end OddWeirdThreeEightNineCertificateCoordinates

namespace OddWeirdThreeEightNineCertificateCoordinates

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

end OddWeirdThreeEightNineCertificateCoordinates


/-
Tail bounds of the search calculus used by the certificate checker.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

Adapted from the verified Core module of the original search (itself extending H4,
PR #149992). This file uses it for `Search (3^3) (powerSum 3 3) 9 6`.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdThreeEightNineCertificateCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdThreeEightNineCertificateCoordinates

namespace OddWeirdThreeEightNineCertificateCoordinates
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

end OddWeirdThreeEightNineCertificateCoordinates

namespace OddWeirdThreeEightNineCertificateCoordinates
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

end OddWeirdThreeEightNineCertificateCoordinates






namespace OddWeirdThreeEightNineCertificateIntervals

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


end OddWeirdThreeEightNineCertificateIntervals

namespace OddWeirdThreeEightNineCertificateResidues

open OddWeirdThreeEightNineCertificateIntervals Finset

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

end OddWeirdThreeEightNineCertificateResidues


namespace OddWeirdThreeEightNineCertificateTerminal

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

end OddWeirdThreeEightNineCertificateTerminal

namespace OddWeirdThreeEightNineCertificateArithmetic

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

end OddWeirdThreeEightNineCertificateArithmetic

namespace OddWeirdThreeEightNineCertificateFloors

open OddWeirdThreeEightNineCertificateCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdThreeEightNineCertificateArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdThreeEightNineCertificateArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdThreeEightNineCertificateFloors

namespace OddWeirdThreeEightNineCertificateFloors

open OddWeirdThreeEightNineCertificateCoordinates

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

end OddWeirdThreeEightNineCertificateFloors

namespace OddWeirdThreeEightNineCertificateFloors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdThreeEightNineCertificateArithmetic.primeTest p = true := by
  change (if OddWeirdThreeEightNineCertificateArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdThreeEightNineCertificateArithmetic.primeTest p = true
  by_cases test : OddWeirdThreeEightNineCertificateArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdThreeEightNineCertificateArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdThreeEightNineCertificateArithmetic.primeTest_true]
  · exact OddWeirdThreeEightNineCertificateArithmetic.primeTest_true p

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

end OddWeirdThreeEightNineCertificateFloors

namespace OddWeirdThreeEightNineCertificateArithmetic

open OddWeirdThreeEightNineCertificateCoordinates OddWeirdThreeEightNineCertificateFloors Finset

private def Candidate (b s q e : ℕ) : Prop :=
  (¬ ∃ S⊆b.divisors,∑ d∈S,d = s*OddWeirdThreeEightNineCertificateTerminal.powerSum q e-2*(b*q^e)) ∧
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdThreeEightNineCertificateTerminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdThreeEightNineCertificateTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdThreeEightNineCertificateTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdThreeEightNineCertificateTerminal.powerSum q e := by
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

private theorem close_common {a b n s p r : ℕ} (check : OddWeirdThreeEightNineCertificateResidues.closed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*OddWeirdThreeEightNineCertificateTerminal.powerSum q e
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
  exact candidate.1 (OddWeirdThreeEightNineCertificateResidues.closed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

private theorem close_gcd {n s p r : ℕ} (check : OddWeirdThreeEightNineCertificateResidues.closed n s=true) : Search n s p r :=
  close_common check (dvd_refl _) (dvd_refl _)

private theorem close_power_gcd {n s p e r : ℕ} (check : OddWeirdThreeEightNineCertificateResidues.closed n s=true) : Power n s p e r := by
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
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdThreeEightNineCertificateTerminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdThreeEightNineCertificateTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdThreeEightNineCertificateTerminal.checkTerminal_sound check current.2.1 current.2.2.1.le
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
  OddWeirdThreeEightNineCertificateResidues.closed n s || OddWeirdThreeEightNineCertificateTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdThreeEightNineCertificateTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdThreeEightNineCertificateTerminal.lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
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
      OddWeirdThreeEightNineCertificateResidues.closed n s || decide (10^21 ≤ n*cachedMinimum p (r+1)) || decide (2*n ≤ s) ||
      decide (1<p ∧ s*cachedNumerator p (r+1) ≤ 2*n*cachedDenominator p (r+1))
  | .power n s p e r =>
      OddWeirdThreeEightNineCertificateResidues.closed n s || decide (0<p ∧ 10^21 ≤ (n*p^e)*cachedMinimum (p+2) (r+1)) ||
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

end OddWeirdThreeEightNineCertificateArithmetic


namespace OddWeirdThreeEightNineCertificateArithmetic

open OddWeirdThreeEightNineCertificateCoordinates OddWeirdThreeEightNineCertificateFloors ArithmeticFunction Finset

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
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdThreeEightNineCertificateTerminal.powerSum q e := by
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
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdThreeEightNineCertificateTerminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdThreeEightNineCertificateTerminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  apply branches _ slotsLo slotsHi allowedHere ys rfl q e repeatPower fits
  simpa only [num,sumB] using candidate

end OddWeirdThreeEightNineCertificateArithmetic

namespace OddWeirdThreeEightNineCertificateArithmetic
open OddWeirdThreeEightNineCertificateCoordinates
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


private def s0 : State := .power 101439 171920 19 1 3
private def z0 : Certificate := (decode 4096 0x3d61eb37ab0f58f7b7aadedeacf3d63def5bd56f6f5679eb31ef559bd59e3d5bd8f7b7aac7ab7ab).1
private def s1 : State := .power 27 40 13 2 5
private def z1 : Certificate := (decode 4096 0x1e7bcf3d6f56f59959ef3c7bdeaacdeadeb32b3de79eb7ab7acde78f3dbd55bd583cf6f5566f560f7bd558f7fbdd9ededeaac7ab7ab7accadecf79e3def5566f56f59bc1e7b7aab37ab3c7bdedeaacdeaccf1ef7aab31ef3d6f5566f567ab32b).1
private def s2 : State := .power 85833 147360 19 1 3
private def z2 : Certificate := (decode 4096 0x1e78f79e3deaae9f76f55663def59bd55678f78f78f3deaaaab97dd9bcf1e7aaae9f763d55598f7bdbd66f55599e3de3deab67dd9bdef3d5e3eecf55598f78f7aad9f766f1e7aab67dd9bdef3cf5578fbb37bcf7aaf1f763deaaab31e6f7b37b7acdeaab).1
private def s3 : State := .scan 297 480 17 5
private def z3 : Certificate := (decode 4096 0x1ef079ef78fbb7aab31ef555bd66f07bd5661ef59bd55661eb31ef1ef55b3eecdef79eaf1f767aaacc79bd55679566f9e3d599566f3d67959e5679959e565).1
private def s4 : State := .power 3861 6720 23 2 3
private def z4 : Certificate := (decode 4096 0x1e3d5983cf7ab87ddbd66f3cf560fbb1eab7bd5583cf7ab87ddbd6666f7b7aab1e79ef570fbb79ef570fbb3d5bde7bdeab87dd8f559bcf3def5560fbb1ef556f7b7b7aab).1
private def s5 : State := .scan 73359 134400 29 3
private def z5 : Certificate := (decode 4096 0x7bd5f3eec79eaab379e3de3deaaaac5f763c7bdeaaaf9f763def7af1f7667bdbdbd555bc78f79eaaabe7dd8f3def59bd5559bcccccf1e3deaaaba7dd8f3cdef59bd5558f59998f3d558f3def5599ef5558f55).1
private def s6 : State := .scan 38806911 74323200 29 2
private def z6 : Certificate := (decode 4096 0x7879e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaaaf6fdd879e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaaaf6fdd9bde780f3c7bc1ef1e3cf1ef5555555555555555595fbb79e7bcf79e03cf1ef07bcf555555555555555b9fbb3c3cf79ef3c079e3de7aaaaaaaaaaaaaad4fdd8f1e7bc79e7aaaaaaddf76678f78f3def55555abeec7bc79ef3d55555abeec7bc79ef1eaaaaab57ddbc7bc79ef3d5555572fbb79e3de3deaaaac5f76678f78f3deaaaaac5f76678f1eaab1e3deaaac7bd9bd555555).1
private def s7 : State := .power 73359 134400 23 3 2
private def z7 : Certificate := (decode 4096 0x3c7bcf0f3de7bd55555a9fbb1e3c7bc79ef7aaaaab97ddbc1ef55bd55555598f7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaacafddbcf3de7bcf01e78f783def555555555555556e7eecf0f3de7bcf01e78f7bd5555555555555a9fbb1e3cf78f3deaaaaaddf7663eafbb1ef1e7bc7aaaaaad5f76f1ef1e7bcf555555cbeede78f78f7aaaab17dd99e3deab1e7aab1ef555555558f79e1e7bcf79e03cf1ef7aaaaaaaaaaaaab53f763cf1ef1e7bc7bd555555abeecde78f3d5599eaaaaaab).1
private def s8 : State := .scan 1393821 2560320 23 3
private def z8 : Certificate := (decode 4096 0x78f7bc079e3de0f78f1e78f1ef07bdeaaaaaaaaaaaaaaaaaaaafafdd8f079ef1ef55556efbb378f1ef1e7bd555572fbb303deab37aaaaaaaacc7bde03cf1ef07bc78f3c78f79eaaaaaaaaaaaaaaaaabebf763cf1e7bc79e7aaaaaaddf766f3de3de3cf7bd55555cbeecc78f7bd5599eaaaaaaaacc7bc7bc79ef1eaaaaab57dd8f1ef59bd555999bc79ef66f555bd55).1
private def s9 : State := .power 26482599 48652800 23 2 2
private def z9 : Certificate := (decode 4096 0xf1ef01ef555637eec78f1e7bc79ef555555dbeede1e3de3cf7aaaaab17dd8f555555563de03cf1ef07bc78f3c78f783de7bd55555555555555555555637eec783cf78f3deaaaaaddf766f1e3de3cf7bd55555cbeecc78f5555555558f78f1e78f1ef07bcf781e079ef3c7bc1e3c7bd5555555555555555555555555555a8feede78f783de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaaaaaafefdd80f3c7bc1ef1e3cf1e3de0f7bd5555555555555555555637eec79e78f0f3de7bcf0f55555555555d1fbb307bd5bbeec79ef1e7bd55555bbeede3cf78f3cf55555576fbb7bde3cf78f7aaaaab37dd99ef1ef1e7bdeaaaaae5f7678f78f3def5555558beec78f7aacdeaaaaaaab).1
private def s10 : State := .scan 26482599 48652800 23 3
private def z10 : Certificate := (decode 4096 0xf8f79e7bcf79e03cf1ef07bcf555555555555555b9fbb1e79ef1e7bc79eaaaaaaf5f766f33c78f7bd555663cf59bd5555555603de3cf78f7aaaaaab57dd8f1ef5bd555bc7bc79ef1ef5555556afbb1e3deb37aaab37bc7bc79ef3d5555572fbb1e3deb379eacde666f5555bc79ef66f5558f3de7aab33dededeaab1e6f5555).1
private def s11 : State := .power 503169381 924409920 23 1 2
private def z11 : Certificate := (decode 4096 0x1e3de03cf1ef5555558dfbb1e7bcf1eaaaaaaac7bc78f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaad47f76f01e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaaaaac6fdd83cf1e1e7bcf7aaaaaaaae8fdd983cf78f3deaaaaaddf76f1e7bc79ef555555dbeecf78f3de3deaaaaacdf7663c7bc79ef7aaaaab97dd9e3de3cf7aaaaab17dd81ef559bd555555563de79ef3de780f3c7bc1ef3d555555555555556e7eec79e7bc79ef1ef555555ebeecde78f1ef555663decdeaaaaaaab).1
private def s12 : State := .power 3861 6720 19 4 3
private def z12 : Certificate := (decode 4096 0x7b1e7b7aaab07bdeaac7bcf3de7bcf01e78f783def555555555555556e7eec79ef3d5555563def1ef1e7bd555572fbb7ade3cf556f555678f780f3c7bc1ef5555555558dfbb1e7bcf1eaaaaaaacc7bc79ef555bd5559f1ef1ef1e7bc7bd555555abeedeb37bc7bc79ef7aaaaab97dd8f3de7ab37aaab78f1ecdeaab1e7bcf55667bdbd5563deaaaab).1
private def s13 : State := .scan 3861 6720 19 4
private def z13 : Certificate := (decode 4096 0x37f2feb4feb0fe5fab1ef79ef3c079e3de0f78f1e7bd5555555555555555717eecccde3cf1e1e7bcf79e7aaaaaaaaaab23f763cf1e3def5557cfbb31e3de7aaaaf9f766f78f1ef7aaaad9f7666678f7aacc7bd555555561faab3e0f6f59bdf07ddbd6666f7aab1e555).1
private def s14 : State := .scan 590273541 1140861120 31 2
private def z14 : Certificate := (decode 4096 0xf783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e0f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557a5feec79ef1e3cf1e3de0f79ef03c0f3de78f783cf55555555555555555555555555588feecc7bc1ef1e3cf1e3de0f79ef03c0f3de79eaaaaaaaaaaaaaaaaaaaaaaaaab81fdd9e7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaabcbf766f3de78f0f3de7bcf03d55555555555b1fbb31ef3de3cf1e1e7aaaaaaaab03f7663de3cf78f3d55555661e7bc7bd5555663cf78f3deaaaaab1e79bd5555555555).1
private def s15 : State := .scan 1115829 2063040 23 3
private def z15 : Certificate := (decode 4096 0xf7bc1ef7aaad2bfdd8f3de0f78f1e78f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaaaaaaaaaab41fdd9ef1ef6c7eecc3cf7ab03f7661ecde3cf78f7aaaaadeaaaaaaaaebdd9bdf75eecc7bc7879ef3de780f3c7bd5555555555555c9fbb1ef1e7bc7bd555576fbb1ef72fbb3787acdeaaaab33378f78f78f3def5555572fbb33c7bc79ef5555562fbb3cf1ef5574fbb33c78f55574fbb379e3deaab3333deccf555558f3def59bd599ef66f3d59bcdeab3d5555).1
private def s16 : State := .scan 21200751 41260800 47 2
private def z16 : Certificate := (decode 4096 0x7bc7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaea7f7663c79e3de0f78f1e78f1ef07bcf781ef5555555555555555555555677eecc79ef3de780f3c7bc1ef1e3cf5555555555555555585fbb30f3de7bcf0f5555555d9fbb1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaabb3f7661e7bcf79e03cf1ef07bcf555555555555555599fbb0f1e1ef555589fbb3333cf3c7879ef3de783d55555555555d1fbb30f7aaccc79e3c3cf79ef3deaaaaaaaaaac79e3c3cf79ef55555556678f0f3de7aaaaaaacf1ef55555555555).1
private def s17 : State := .power 1115829 2063040 19 3 2
private def z17 : Certificate := (decode 4096 0x3def3c78f7879e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaaaf6fdd8f3de3cf79ef3c079e3de0f7aaaaaaaaaaaaaabb3f763c7879ef3de780f3cf555555555555727eecf1e07bcf7aaadeaaaaaaaaaaaaaaf1f76f79e3c1ef3deaaaaae93fdd98f07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f555555555555555555555555555555555556b3fbb31e7bc1ef1e3cf1e3de0f79ef03c0f3de78f7aaaaaaaaaaaaaaaaaaaaaaaaaab41fdd9bc3cf1ef07bc78f3c78f783de7bc0f55555555555555555555557b7eec78f3de7bcf01e78f783de3c7aaaaaaaaaaaaaaaabf3f766f1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaabb3f763c7879ef3de780f3c7aaaaaaaaaaaaae4fdd9e03cf79ef3c3d5555555661e7bcf7bd5558f66f55555555555555578fbb).1
private def s18 : State := .power 322474581 596339520 19 1 2
private def z18 : Certificate := (decode 4096 0xf7bcf1e3c79e3de0f78f1eaaaaaaaaaeefdd8f3c3cf79ef3c079e3de0f7aaaaaaaaaaaaaabb3f7607879ef3de780f3c7bd5555555555555c9fbb3c781ef3deaab7aaaaaaaaaaaaaabc7dd9bcf7bd857fbb379ef783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab19fdd98f3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaaaeefdd98f7bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaab8bf766f1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaabb3f763cf79e3c3cf79ef3c1eaaaaaaaaaab63f766f1e78f0f3de7bcf55555555558f3c7879ef3def555555559e3d55555555555570fbb).1
private def s19 : State := .power 3861 6720 17 4 3
private def z19 : Certificate := (decode 4096 0x3def3de78f1e1e7bcf79e03cf1ef07bd55555555555555d9fbb1e7879e3c3cf79ef7aaaaaaaaab078f0f3de7bd55555559eaaaaaaaaaaae1f763deebdd98f78f3c7bc7bd55558beedeab7aaaacdf3def3c3cf79e07879e1e78f03de00f555555555555555555555556f5feec7bde0f78f1e78f1ef07bcf781e079ef3c7bd5555555555555555555555555783fbb1ef3c3d55595fbb37878f0f3de7bd5555557c7eecc3cf78f3deaaaac0fdd9878f3de3deaaaaacde3cf78f7aaaaac79ef55555555555d7bb31ef0f1ef1e7bd555572fbb33c7bc79eaaaab17dd9ef1e7aab67dd9bcf37aaaab1e7bdeb37ab7aaaaab).1
private def s20 : State := .scan 953667 1756800 23 3
private def z20 : Certificate := (decode 4096 0x1e7bde3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f555555555555555555555555555555693fbb1e1e78f0f7aaaaaba3f766f1e3cf78f7aaaaaedf76607bc79ef7aaaaab30f66f5555555565eeccf79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab89fdd8f3cf3c7879ef3de783d55555555555d1fbb379ef1e7bc79e7aaaaaabb7dd98f1ef1e7bcf55555598f7bd66f5555555565eecc7bcf3de3cf1e1ef555555557efbb1e1e3deaae9f766f3deaaaab33378f3def59bcf7aacde6667aaaacf555).1
private def s21 : State := .scan 50193 87840 19 4
private def z21 : Certificate := (decode 4096 0xf3d5667bde3cf79e3c7bc3dbd55555555575eecc7bc78f3c7bd5559bcf7aaaab7aaab3def0f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba8ff763c79ef3def5557e7eecde0f3c7879ef555555591fbb303cf78f3deaaaaaddf7661e3cf78f7aaaaab378f7b7aaaaaaaaaaebdd98f78f3de78f3d55566f3cdeaaaac7bd5555667d678f78f56f5566078f7aaba7dd83deadeaacccde3dedeab7aab31e6555).1
private def s22 : State := .power 652509 1142400 23 1 3
private def z22 : Certificate := (decode 4096 0x78f79e3deaae9f763dedeaade7adeaac7bc7ab7aab1ef78f7aad9f763cf7ab7aab37bcf1e7aaab27dd83deaccf7ab7aab78f563deab7aab1ef79e7aac9f761edeaacccde3dedeab7aab).1
private def s23 : State := .scan 12397671 22848000 29 3
private def z23 : Certificate := (decode 4096 0x1ef79ef1e78f0f3deaaaaaaaab03f763c3c7bd55d3eede7aaaab7bcf78f3c7879ef55555555581fbb1e1e3deaae9f766f3deaaaab378f3de3cf1eaaaaaaddf763c79e3deaaacde78f3d555663cf559999e6f55555bc79ef3c7aaacde7bd55558f3c79eaaba7dd98f7ade7ab79eade7bd567b33d66f55563deccf555).1
private def s24 : State := .scan 6558367959 12634944000 31 2
private def z24 : Certificate := (decode 4096 0x3c1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3cf555555555555555555555555555555555555555555556abfbb3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafa7f763def3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaae2fdd98f3c787bd55556c7eede78f0f3de7bcf07aaaaaaaaaaad8fdd8f3c7879ef3de783d55555555555647eedef1e78f0f3de7bdeaaaaaaaaaf0fdd99e3cf78f3deaaaaaddf76f1e7bc79e7aaaaaabb7dd8f1ef1e7bc7aaaaaab31ef6f7adef6f55555555).1
private def s25 : State := .power 12397671 22848000 23 1 2
private def z25 : Certificate := (decode 4096 0x79ef1e79e78f0f3de7bcf0f55555555555d1fbb78f1e7bc79ef555555dbeec787b7bd5555555565eecf7bde0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac67f763cf79e3c3cf79ef3c1eaaaaaaaaaab63f766f079ef1e7bd55555bbeecc7878f7aab37bdbd5555555565eecf0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef03d55555555555555555555555555555555555555555555555555555555555555d87fbb7d65eec7bcf783de3c79e3c7bc1ef3de0781e7bcf3d5555555555555555555555555a0feec787bdeae0fdd99ef1e78f0f3def555555555c1fbb31ef5fbeeccccf3de3cf78f3d555555ebeecc78f78f3d555598f7aaaaaaaaab).1
private def s26 : State := .scan 4475559231 8270976000 23 3
private def z26 : Certificate := (decode 4096 0x7bdd7bb7bc79e79ef3de780f3c7bc1ef7aaaaaaaaaaaaaab73f76f3c79e3c3cf79ef7aaaaaaaaac8fdd8f0f1e7bc7bd55555879ef1eaaaac3dbd55555555575eecf781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae57f763cf1e1e7bcf79e03cf1ef5555555555555727eecde3cf78f3c7879ef55555555581fbb307bc79ef1ef555555ebeecc3c79ef55566f1e7aab3d55555555597bb1ef1e78f0f3de7bcf0f55555555555647eec79e3c7bd557cfbb3787acdeaaaab78f3c7bc7bd55558beeccf3c7bd55d3eede78f3d55563cf5599ef555563d555).1
private def s27 : State := .power 652509 1142400 19 2 3
private def z27 : Certificate := (decode 4096 0x79e3def55563de3cf555d7bb3defcafeec79ef3c78f0f7aadeaaaaaaaab2f763de3cf1e1e7bcf79e1eaaaaaaaaaaac8fdd8f3d556f1e7bcf1ef5556f3d5556f55567d679bde78f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf13fdd8f3cf79ef3c079e7aaaaaaaaac2fdd9bc1e78f0f3de7bcf0f55555555555647eecc0f3de3cf7aaaaab77dd9878f3de3deaaaaacde3cf78f555563cf5bd55555555575eecc7bc79e78f3d5574fbb379e6f555563deaaaab).1
private def s28 : State := .power 161169723 297033600 23 2 2
private def z28 : Certificate := (decode 4096 0x1ef1e7aaab2f767bde0f79ef03deaaaaaaab99fdd8f3de78f1ef7aaaaaaaaacbdd9e1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadc3fddbcf783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe9fdd8f7bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaab8bf7667bcf1e1e7bcf79e0f55555555555b1fbb1e78f0f3de7bcf0f55555555555647eedef1e78f0f3de7bdeaaaaaaaaaf0fdd983cf78f3deaaaaaddf76f1e7bc79e7aaaaaabb7dd81ef1e7bc7aaaaaab30f1ef556f7adef6f55555555597bb).1
private def s29 : State := .scan 161169723 297033600 23 3
private def z29 : Certificate := (decode 4096 0x7cf79ef07bc78f3c78f783de7bc0f03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaab41fdd8f3cf78f3c7879ef3deaaaaaaaaab83f766f3cf78f3de3deaaaaabd7dd98f1ef1e7aaaab31ef5555555565eec7bde7bc79e3c3cf7aaaaaaaaac0fddbd66f1e7bc79e7aaaaaaddf763cf79e3cf55559bcf37aaaaade3c79e7aab379eaaab1e78f3d5574fbb31ef5bcf56f3deab79eb37aaab1e6f5555).1
private def s30 : State := .power 8482617 14851680 19 2 3
private def z30 : Certificate := (decode 4096 0x79e7bc79ef3c7aaaaaab2f761e3cf555878f3c7bd555bcf5555bd5559ef78f3de78f555555d7bb3de079ef3c7bc1ef5555555555cafeec79ef3c78f0f7aadeaaaaaaaab2f763de3cf1e1e7bcf79e1eaaaaaaaaaaac8fdd8f3d556f1e7bcf1ef5556f3d5556f55567bde3cf79e3c7879ef1eaaaac3dbd55555555575eecc7bc79e78f7aaba7dd9bcf7aaaab7aaab).1
private def s31 : State := .scan 2451476313 4559465760 19 3
private def z31 : Certificate := (decode 4096 0x1ef66f1e3def781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7bd555555555555555555555555555555555555555570bfbb1e7bcf1ef07bc78f3c78f783de7bc0f03d55555555555555555555555fdfbb1e03cf1ef07bc78f3c78f783de7bd55555555555555555555637eecf0f79ef55c5fbb30f3de7bcf01e78f783deaaaaaaaaaaaaacf79ef3d5555555555555555b3eecf3cf79e3c79e3c3cf79ef3c079e7aaaaaaaaaaaaac4fdd8f3c3cf1e1e7bd55555558f3d5555555555560fbb31ef1ef78f3c7879ef3deaaaaaaaaad0fdd9e3cf78f3deaaaaaddf766f1e3de3cf7aaaaae5f7661ecdeaaaaab1e7bc78f7aaab67dd9bcf556f55555).1
private def s32 : State := .scan 8482617 14851680 17 4
private def z32 : Certificate := (decode 4096 0x3def1ef55b3eecf1e0f7bd687eecf7aaadeaaab3bf667e7d603f4fbb0f6f5563d6f5563de7adeaac3deb37bcf1e7aaab27dd8f3d6f556f3d63d5bd558f3378f7aadeaac79555).1
private def s33 : State := .scan 1433562273 2509940640 19 4
private def z33 : Certificate := (decode 4096 0xf3c7bdeaaacf3de3c1ef5647eede3c79ef1ef55555dbeec787b7bd5555555565eecf79ef07bc78f3c78f783de7bc0f03cf79ef5555555555555555555555555a0feec79ef1ecc79eaaaaaaacbdd8f78f3de3cf7aaaaab77dd8f1e78f7aaab379ef55555bc1e3deaae9f7663deb7bd67b37aaab7aaab3c1e78f7aaac9f761edeaac7adeaac7bcf5bd55bd5).1
private def s34 : State := .power 297 480 13 5 4
private def z34 : Certificate := (decode 4096 0x3cf79e7bc79ef3c79eaaaaaaacbdd8f78f3de3cf7aaaaab77ddbd6f1e3deb7aaadeaaacf1e7b7aab7aaacf7bc78f78f3de3deaaaaaaaad9f7678f07bc79ef555687eedeab7aaaacdf567bcf1ef7aaab33cf79ef07bcf781e079ef3c7bc1e3c7bd5555555555555555555557d3fbb1e7bcf1e7aaaaaaab2f7663de3cf7bd66f555bd5559e3de7adeaacdeaab).1
private def s35 : State := .power 3267 5320 17 2 4
private def z35 : Certificate := (decode 4096 0x7bdeb379e3deab1ef559566f3c7ab1ef558f7bdbd6f6f558f7b37aacab).1
private def s36 : State := .scan 976833 1787520 29 3
private def z36 : Certificate := (decode 4096 0x1e1e3deaabe7dd9e3deaae9f760f7bd567bdeab3deaaade78f3d5574fbb07bdeab33def559e6f55566f79e3c7bd555593eec79ef7aaccf7bd567aaac7accc7bd9bd9eaac7bdbd56f5).1
private def s37 : State := .scan 22467159 41187440 29 3
private def z37 : Certificate := (decode 4096 0x7bc78f78f7aaaaaf9f761ef7af1f763dbd5559e3de3cf7aaaaae5f763c7bc7bd55557cfbb0f79e7aabc7ddbde7abc7dd8f6f7adeaaacde3c7bdeaaaf9f76f1e3de7aaaab67dd8f3def559ef3d559ef3deaab3dededeaaade0f7ab3def559ef7aadeab1e7bdeab3def559ef567aab3d5).1
private def s38 : State := .power 42471 74480 23 3 3
private def z38 : Certificate := (decode 4096 0x1e63de3c7bd557cfbb78f1ef7aaaad9f760f7bd567bcf5567bd555bc1ef56f5583deacf5bd56f5563de78f78f7aaaab17dd87bdebc7ddbd559bde3c7bdeaaab67dd83def5599ef3d559e6f5556f1e7bdeab7aac1ef567bdeab3deadeab7aab).1
private def s39 : State := .scan 12274119 22865360 37 3
private def z39 : Certificate := (decode 4096 0x1e3c7bd572fbb3c7bc79ef5555562fbb1e3deaac5f76678f7aac7bd55559ef1ef1e7bdeaaaaae5f766f3c7bd555587bd62fbb3c7bc79ef5555562fbb3c7bc79ef7aaaaaac5f763c7bc79ef555555f3eec7be7dd98f1ef7aaabe7dd99e3c7aaacf55563cf56f3deab79e3deaab33cf5bdbd563cf559999e6f558f599ef566f55).1
private def s40 : State := .power 12274119 22865360 31 1 2
private def z40 : Certificate := (decode 4096 0xf1e7879ef3de780f3c7bdeaaaaaaaaaaaaad4fdd9e3cf1e1e7bcf7bd55555555647eecde7bc79ef1e7bd5555576fbb31e3de3cf7aaaaacc7bd9bd55555558f1e1e7bcf79e03cf3d555555555555c9fbb1e1e7bcf79e03cf1eaaaaaaaaaaaab93f76f3c7879ef3de781eaaaaaaaaaaad8fdd9e7bc79e3c3cf7aaaaaaaab83f767bc79e3c3cf7bd55555555707eede7bc79e3c3cf7aaaaaaaaac0fddbc79ef1e79eaaaaab77dd99e7bc79ef1e7aaaaaabd7dd8f78f3de3cf5555555abeec78f78f3d555598f7aaaaaaab).1
private def s41 : State := .power 12274119 22865360 29 1 2
private def z41 : Certificate := (decode 4096 0x1ef1ef7babf760f0f3de7bd55555727eede3cf78f3c787bd5555555607eec7878f3def5555879ef555bd55555555bdef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab6dfdd8f79e03cf1ef07bc78f3cf555555555555555757eecf3787bc7bd55707eecc3de3cf7bd55566fbb30f66f1e7bd556f5555555566f1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f3d555555555555555555555555555555555555559cfeec7bcf79e03cf1ef07bc78f3cf55555555555555555a5fbb379ef3de780f3c7bc1ef3d55555555555555f9fbb3cf1e1e7bcf79e03cf5555555555557c7eecde79e7bc79e7aaaaabf7dd98f1ef1e7bc79eaaaaaaacc7bc79eaab3799eb7aaaaaaaab).1
private def s42 : State := .scan 282304737 548768640 41 2
private def z42 : Certificate := (decode 4096 0x1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd55555555555555555555555555555555555555555555555555555555781feecde78f78f1e78f1ef07bcf781e079ef3c7bc1ef555555555555555555555555555f0feecc7bde780f3c7bc1ef1e3cf3d555555555555555657eecc7bc3cf79ef3c079e3de1eaaaaaaaaaaaaaaf4fdd987879ef3de780f3cf555555555555727eecde3c3cf79ef3c079eaaaaaaaaaaab13f763cf78f3c7879ef3def55555555559bc79e3c3cf79eaaaaaaaac1ef56678f55679eb33d55555555555).1
private def s43 : State := .scan 6493008951 12644544080 47 2
private def z43 : Certificate := (decode 4096 0x3cf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab05fddbde0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac67f763de3de0f78f1e78f1ef07bcf781e079ef555555555555555555555555603fbb31e7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaabcbf76f3de780f3c7bc1ef1e3cf3d5555555555555555697eedef3de7bcf01e78f783de3c7bd55555555555555557e7eec79e1e7bcf79e03cf1ef5555555555555a9fbb30f1e1e7bcf79e03deaaaaaaaaaaabe3f76679e3c3cf79ef3c1eaaaaaaaaaab63f7679e3c3cf79ef3c1eaaaaaaaaaaae8fdd8f07879ef3deaaaaaac7879ef7aaaaab01ef5566f55555555555).1
private def s44 : State := .power 12274119 22865360 23 1 2
private def z44 : Certificate := (decode 4096 0x3cf79e3c3cf79e03cf3d5555555697eecf3de7bcf01e79eaaaaaaaaafcfdd8f3c79e3c3cf79ef3c1eaaaaaaaaaaae8fdd83c7879ef3deaaaaaaac1e1e7bd555567aaaaaaaaaaaad1f767bcf1e3def3de7bcf01e78f783de3c7aaaaaaaaaaaaaaaabf3f763c7b379e78f0f3de7bcf07aaaaaaaaaaaba3f763cf1e1e7bcf7aaaaaaab3cf555555555555a3eecf1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf0bfddbc0f1e0f79e3c3c78f3c7879ef555555555555555555557f1feecc7eab47dd9e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab687fdd9f560fbb).1
private def s45 : State := .scan 3547220391 6609429680 31 3
private def z45 : Certificate := (decode 4096 0x3c7bc3cf79ef3c079e3de3d55555555555557a7eecf79e3d555558f3c3cf79ef3c079e3deaaaaaaaaaaaab53f7678f0f3de7bcf01ef555555555555f1fbb3def1e78f0f3de7bd555555555a1fbb79ef1e78f0f3deaaaaaaaab03f763cf78f3c787bd55555555fbeecc3de3cf78f7aaaaaaf5f767bc79ef1e7aaaaaabd7dd81ef1ef555598f55555558f3def559e78f78f3deaaaaac5f7678f78f3d555562fbb0f1ef555f3eeccf1e7aab7aaac79eade7bd56f555).1
private def s46 : State := .scan 3547220391 6609429680 23 3
private def z46 : Certificate := (decode 4096 0x1e7bcf7b1e0f79e03cf1ef07bc78f3cf5555555555555555797eec7bcf79e03cf1ef07bc78f7aaaaaaaaaaaaaaaab0bf763cf3cf1e1e7bcf79e0f55555555555b1fbb1e0f0f3de7bd5555559eaaaaaaaaaaab47dd9ef07bcf1ef555555ae3feecf79e61e780f7aaaaaeafdd980f3de7bcf0f5555555667eecdef1e1e7bcf79e03cf3d555555555555627eec78f1e78f0f7aaaaaaacde3cf1e1e7bd55555558f3deacf7aaaaaaaaaaaab07dd8f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd55555555555555555555555555555555555555560bfbb1e7bcf79e03cf1ef07bc78f7aaaaaaaaaaaaaaaab0bf767bc7879ef3de780f7aaaaaaaaaaab13f766f0f3de3cf1e1ef555555557efbb307bc79ef1ef555555ebeecc3c7bd559bdedeaaaaaaaadf55).1
private def s47 : State := .scan 292073067 538378680 29 3
private def z47 : Certificate := (decode 4096 0x1ef3de3cf1e1e7bd55555555c1fbb1e78f78f7aaaab17ddbd559bc79ef1e79eaaaaab77dd81e3de3deaaaabe7dd98f1ef7aaabe7dd9ef3c79eaaab379e6f55555bc79e3cf555d3eec79e7aab379eaaab078f7aaba7dd9e3cf555d3eede78f3d55593eec7bd6f3d5bcf7aade7acdeaaac7bdbd55).1
private def s48 : State := .scan 552123 973560 23 4
private def z48 : Certificate := (decode 4096 0x3c7bc79ef1e7bd55555bbeec78f1ef555f3eedeaade3de78f7aaac9f767bdeb7aaac7aaab1ef1ef3c79eaaac9f763deb37aaac7bd55563eac7bde3cf78f3deaaaaabb7dd8f78f1ef5556cfbb7aab33378f7bcf1eaabc7dd9bde7bd578fbb1ecdef59bcdeaaac79bdbd55563cf6f5bcf5bd66f1ef55bd6f55).1
private def s49 : State := .scan 159563547 298882920 23 3
private def z49 : Certificate := (decode 4096 0x1ef1e3de3cf78f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555703fbb1e78f0f3de7bcf01e78f783deaaaaaaaaaaaaacf79ef3c1eaaaaaaaaaaaaaaaaaab67dd98f78f07bc78f3c78f783de7bc0f03cf79e3de1eaaaaaaaaaaaaaaaaaaaaaaaaaaba1fdd9e780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb379e78f0f3de7bcf01ef555555555555f1fbb31e7bc79e3c3cf7aaaaaaaab83f7663de3cf78f3deaaaaaacde3cf7b37aaaaaaaaaab07bdeab33def1e78f0f3de7bd555555555a1fbb379e3c7bc7bd555663d555559ef1e3de3cf7aaaaae5f7661ecdeaaacde7bd9bd555555).1
private def s50 : State := .scan 165084777 303878400 29 3
private def z50 : Certificate := (decode 4096 0x7bc79ef1e7bd55555bbeec7bc78f7aaab67ddbd559bdef1e7bc79eaaaaab37dd8f78f7aad9f76678f1eaaae9f767bcf1eaab379ef55555bc7bcf1eaac9f763deb37aaac7bcf3d564fbb79e3d5593eedef3c7bd555e3eec7b7bd6f3d5bdecdeaaac7bdbd55).1
private def s51 : State := .scan 3796949871 7001864800 29 3
private def z51 : Certificate := (decode 4096 0x7bd66f3de3cf1e1e7bcf7aaaaaaaaaae0fdd9e7bc79e3c3cf555555555fbeec79e3de3deaaaac5f763c7bdeaaaf9f7679e3deaae9f76f3c79eaaab1e7aaccf7aaaaade3de3deab67dd9ef3cf556f7aaab1e78f7aaba7dd9e3cf555d3eecf79e7aab79eacf667aaaac7bd55).1
private def s52 : State := .scan 7177599 12661600 23 4
private def z52 : Certificate := (decode 4096 0x78f1edeaaac1ec7b7aaac7aaab1ef3cf78f3c787bd55555555fbeec78f1ef555f3eedeaade3cf1ef5574fbb3def5bd5563d55587eac7d58f7bdbd66f3d63d5bd6f55).1
private def s53 : State := .power 93308787 164606120 23 1 3
private def z53 : Certificate := (decode 4096 0x3c0f7abe7ddbd5581e3deaae9f763deb7aaac7aaab1ef3cf78f3c787bd55555555fbeec78f1ef555f3eec7b79e3deaaade7aaaab079eb67dd8f7adef55561fa7dd9e3deaae9f763dbdeb7aaac7bd55561e1edeaacdef78f3de3cf5555559beec79e3cf555d3eecf79e7aab379eaaaade3de79eab27ddbd563de79eab27ddbde78f555e3eecf7bd6f7ade6f55563deaaab).1
private def s54 : State := .scan 26966239443 50534078840 29 3
private def z54 : Certificate := (decode 4096 0xf1e79ef3c7bc1e3c78f78f3def5555555555555555dafeecf79e3c7bde7bc79e3c3cf7aaaaaaaaac0fdd8f3c3deab1ef555555555555f7bb0f3deaab1ef1e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaab51fdd9ef3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaababf76f3cf1e1e7bcf79e03deaaaaaaaaaaabe3f763c7bc79ef1e7bd555555bc79eaaaaaaaaab07bdeab3def1e78f0f3de7bd555555555a1fbb79ef78f3de3deaaaaacdf763c7bdbd5555563deb79e3d556f3d5555).1
private def s55 : State := .power 3267 5320 13 5 4
private def z55 : Certificate := (decode 4096 0xf3de0f56f5559e6f3c7bdef1e7bc7bd555559beec1e3deaae9f76f556f0f79e7aabc7dd8f6f5559eaab07b7adeaaaacf79e3de3cf79e3c7bc79eaaaaaaaaab07bdeab7aaaaab379e079ef1ef5555fbeec0f1ef555f3eedeaac0f1ef5574fbb1ef5bd5563d5558f78f7bcf3d55e3eec7bd66f5558f55563de7adeb7aaaab).1
private def s56 : State := .power 3267 5320 13 2 4
private def z56 : Certificate := (decode 4096 0x5fcf379e3cf55f3eecf1e3de79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaafc7f763cf3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaabebf761ef3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaae2fdd9e3c0f79ef3c07bd555555567bdeaaaaaaaaaaaaaaba7dd93faaacde1fc1edeb37bd8f56f5bd55559ef5faab3de7bd98f78f1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaabe1fdd9ef3c78f78f3d55555555563cf7ab7aaaaab378fd59bcfaab).1
private def s57 : State := .scan 35937 58560 17 5
private def z57 : Certificate := (decode 4096 0x7bcf1e7bc7bd559beedeaacc0f7bd5a3eedeb37aaacf566f07bd5660f7b27ddbd66f555983d598f78f3c7879ef3def555555555787eecdef78f3de3cf5555559beec79ef3cf5566f3d55555663cde7bcf55a3eecf566f5559e3def59bd566559bcf59ef6f6567bd9959ef6f6565).1
private def s58 : State := .power 467181 819840 23 2 3
private def z58 : Certificate := (decode 4096 0x3c7bc78f7aaaf9f763cf7bd56f556f1e7bd5bd56f5563de3cf7bd56f55bd558f79e3de3cf7aaaaab17dd8f7bcf3d55e3eedeaacde3c7bdeaaaf9f761ef7af1f7667bcf7aaacf7bd66f5556f1e7bdeab3deaab07bd59ef7aacf79eaadeab7aab).1
private def s59 : State := .scan 8876439 16396800 29 3
private def z59 : Certificate := (decode 4096 0x3def3c7879ef3de783d55555555556c7eec783c7bc7bd55557cfbb783deab7aaaaadef3c7879ef3de783d55555555556c7eec7878f78f3deaaaaac5f766f07bd566f555559bde3cf1e1e7bcf79ef5555555555787eec783c7bd557cfbb31e3def5557cfbb31e3deaab3333c7ab33d55555bc79e78f3d5574fbb379e6f555563c78f7bd555f3eecc79e3deaaade78f7aaab79e3cf5555bcf1ef55563cf5599e3d5599ef6f555563cf7bd66f5667bd555).1
private def s60 : State := .scan 4695636231 9067430400 31 2
private def z60 : Certificate := (decode 4096 0x1e7bc79e3c3cf79e07879e1e78f03de00f1e0f1e3def555555555555555555555555555555555555d57fbb079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c7bd555555555555555555555555555555555555555555555555555555555555555555947fbb1ef1ef07bc78f3c78f783de7bc0f03d5555555555555555555555603fbb31e7bcf7bd555f9fbb79ef3de780f3c7bc1ef1e3d5555555555555555f9fbb0f3de7bcf01e78f783def555555555555555667eede7879ef3de780f3c7bd5555555555556a7eeccf1e78f0f3de7bdeaaaaaaaab23f76f78f3c7879ef3def5555555555a1fbb1e3cf78f3deaaaaaddf7661e3deaade3cf78f7aaaaab78f3de3deaaaaade3decf5bd555555555).1
private def s61 : State := .power 8876439 16396800 23 2 2
private def z61 : Certificate := (decode 4096 0x3def1e78f3de7bcf01e78f783deaaaaaaaaaaaaaaecfddbc78f3c7879ef3deaaaaaaaabc3f763c3c79ef1eaaaab787b7aaaaaaaaaaebddbdef3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1ef555555555555555555555555555555555555555555555555555555555555555555558c7fbb1e7bcf79ef3c079e3deaaaaaaaaaafcfdd9bc1e78f0f3de7bdeaaaaaaaab23f7663c3c79ef1ef5555566f1e7adeaaaaaaaaabaf76f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555578affbb7dd7bb).1
private def s62 : State := .scan 3204394479 5935641600 23 3
private def z62 : Certificate := (decode 4096 0xf1e7bdeaaadbddbc79e3cf1ef07bc78f3c78f783de7bc0f55555555555555555555559dfbb79ef0f3de7bcf01e78f78f55555555555555e9fbb1e0f3de3cf1e1ef555555557efbb783de3deaaacf3dbd55555555556deedef7bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac2bfdd8f3def3c079e3de0f78f1e7bd55555555555555595fbb378f3c7879ef3de783d55555555556c7eecc3cf78f3c787bd5555555607eecc3c79ef1ef5555566f1e7bdeab3deaaaaaaaaaabaf763de1e7bcf79e03cf1ef07bd55555555555555667eec79e3de3cf78f555555abeecde0f1ef555663deaaaaaadef63cf78f3de3deaaaaabd7dd99e3c7bc7bd55557cfbb1e3def5557cfbb3c78f7aaab67dd987ac7ab7aaaab1ef5555).1
private def s63 : State := .power 467181 819840 19 2 3
private def z63 : Certificate := (decode 4096 0x3cf1e7b7aaab3de3cf79eaaab6f76f78f3de78f1ef07bd5bd55555555575eec7bc3cf79ef3c079e3de0f7aaaaaaaaaaaaaaaccfdd8f3def5555bc79e3c7bd557cfbb79e7adeaaaadeaaacfac7bdb7bb378f3cf1ef07bdeaaaaabfbf766f03cf79ef3c079e3deaaaaaaaaaaab33f766079e3c3cf79ef7aaaaaaaaac8fdd983cf78f3c787bd55555555fbeecde3cf78f3d55563c7aacde7adeaaaaaaaaaab6f7663de3cf1e3def5557cfbb379e3d599eaaaab1e7aaaaab).1
private def s64 : State := .scan 467181 819840 19 4
private def z64 : Certificate := (decode 4096 0x7f5f9ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf3d555555555555555555555555555555555555555582feec78f66f1e1e7bcf79e03cf55555555555589fbb30f7ab23f7666679e7bc79e3c3cf555555555fbeecc79ef1e7bc79eaaaaaaf5f7663de3cf5559bd5555555597bb0fd559f1ef78f1ef5556cfbb1e7bdeab7aab33378f3d66f6f559eaab1e555).1
private def s65 : State := .scan 135015309 251690880 23 3
private def z65 : Certificate := (decode 4096 0x1f47dd99ef3c78783d55f5fbb378f07879ef3deaaaaab93f766f3c7879ef3de780f7aaaaaaaaaaaaf8fdd8f1eccf555555555555a3eecc7bc7bc3cf79ef3c079e7aaaaaaaaaaabd3f7663c3cf79ef3c079e3d555555555555727eecf78f3c7879ef3def555555555787eecde7bde3cf78f7aaaaab37dd98f1ef1e7bd5555663decdeaaaaaaac7bd99ef1ef1e7bdeaaaaae5f766f3c79bd55559ef0f59bd566f55555).1
private def s66 : State := .power 135015309 251690880 19 1 2
private def z66 : Certificate := (decode 4096 0xf78f3de3cf1e0f1e3def5555a4feecf79ef3c01e3de0f78f1e7bd55555555559e3c0f78f1ef55555560f79eaaaaaaaaaaaaaaaaaaaaaaaedf766f1ef1e78f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab65fdd9bc3de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f5555555555555555555555555555555555557b3fbb1e78f3c78f783de7bc0f03cf79e3de0f1e3c7bc7bd555555555555555555555555555555663fbb3c1e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaabfbf7661e03cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaaac6fdd8780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb379ef3c079e3de1eaaaab07bc7aaab30f66f55555555555555555555572fbb).1
private def s67 : State := .power 6073353 10716480 19 1 3
private def z67 : Certificate := (decode 4096 0x79e3c3cf79e3d55555bd5559ef3de78f5555c3eecc7bc79ef3c7aaaaab7aaab33cf3de7aaac1f76679ef079e3de0f78f1eaaaaaaaaab3bf7660f3de7bcf01e78f78f5555555555556e7eecc1e3c3cf79ef3c07bd555555555557c7eecde3cf78f3c7879ef5555555558f1e78f0f7aaaaaaacde3cf3d5558f3d5555555555560fbb31e6f1e79ef1e7bc79eaaaaaaf5f766f3c78f7bd555663cf59bd5555563cf79eacdeaaaaab).1
private def s68 : State := .scan 78953589 139372800 23 4
private def z68 : Certificate := (decode 4096 0x3c0f1ef5574fbb7aadeaac7bde7bc79e3c3cf7aaaaaaaaac0fdd8f3c7bc7bd55558beec7b37aaab078f7aad9f76f55879eb67dd9e3deaae9f763deb79e7aab79bd5558f3deadeaaab1ef1e6f3c7aab27dd9ef7acdeaab1ef555581eb7acde3d5bd6f55).1
private def s69 : State := .scan 1500118191 2787456000 23 3
private def z69 : Certificate := (decode 4096 0xf3cf79e3cf5555560fbb3cf7bc0f03cf79e3de0f1e3c7bc79ef55555555555555555555570bfbb79e3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaaab3bf763c79e3c3cf79ef3c07bd555555555557c7eede1ef1e78f0f3de7bd555555555a1fbb3c3cf7aaac79eaaaaaaaaaaab07dd8f3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaab71fdd9bcf3de780f3c7bc1ef1e3cf3d5555555555555555e5fbb303c3cf79ef3c079e7aaaaaaaaaaaab93f7661e3cf1e1e7bcf7bd555555555e1fbb378f3de3cf3d555563c7bd559bc79eaac7bdbd555555555557deec3c79ef7aaaacdef3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaadefdd8f3de7bc79e3c3cf7aaaaaaaaac0fdd9bcf1ef1e7bc7aaaaaad5f76607bd5663d5555555bc79ef3d55563cf78f3c7879ef3deaaaaaaaaab83f7667bde3cf78f7aaaaab37dd9ef1e7bc79eaaaaaaf5f76f1ef1e7bc7aaaaaad5f76678f1ef55563c7bdeaaab0f66f5555558f3def5bcf56f55555).1
private def s70 : State := .scan 19501536483 36238099200 23 3
private def z70 : Certificate := (decode 4096 0x79e7bcf1e1fe3f76f0f78f7aab43f76787ab7aaaaaaaaaac1f763cf79e3c7bc79ef1e7bd55559e1ef558f7aaaaaaaaaaaafbdd8f7bcf1ef07bc78f3c78f783de7bc0f03d555555555555555555555556f7eec78f7b03f766f1f57dd98f7aaaaaab0f3de7aaaac1ef7ab83f7663decdf767bc79ef1ef555555ebeec3dead5f7660f7aac78f7aaab1ef5555558f1ef5bcf56f55555).1
private def s71 : State := .power 35937 58560 13 4 4
private def z71 : Certificate := (decode 4096 0x3cf1e3d5587adeaab3de78f78f3def5556f5556f559ef3dd1fbb3c7bc79ef3c78f78f3cf6f5555555555583def55bd555559bcf1ef1e7bcf1eaaaaadeaaacfacf1ef3de3cf7aaaae0fdd83c7bc7bd55558beedeaac0f1ef5574fbb1e79eaadef55563d5558f78f79e7aac9f763deb37aaac7bd55563de7adeb7aaaab).1
private def s72 : State := .power 35937 58560 13 1 4
private def z72 : Certificate := (decode 4096 0x6fe7bcf3cf79e3c7bc3e47eecf7bd55555555560fbb1ef1e7bcf1e7aaaaaaac3c79ef1ef555607eede1ef1e7bdeaaaaf5f763cf5555556f555679ef3c78f7bd5555568fbb31ef1e7bcf1eaaaaacf555597f5a7f55678fe0f07e9f76f55bd5598f78f3c79eaaba7dd9ef3cf5566f3d55563deaaab31e666f555567bde3de3cf3de7bc0f03cf7aaaaaaaaab79fdd83cf1e3de0f79ef03c0f5555555555555557e3fbb3c7801e78f783de3c79e3c7bc1ef3def555555555555555555555cdfbb3de7bcf0078f783deaaaaab3c7bdeaaaaaaaaaaaaaaaaaaaaab97dd9e7bcf3d5568fbb31ef1e3c3cf79ef3c079e3deaaaaaaaaaaaaae4fdd9ef3c7aaaaab1ef6f55555677e3f566fab).1
private def s73 : State := .scan 2170630737 3955388000 23 3
private def z73 : Certificate := (decode 4096 0xf1e7bc79ef7aaaacdf76f5563de7bc79e3c3cf7aaaaaaaaac0fdd9edef1e7bc7bd555559beec3cf5b3eecc7bd6f3cf5567b33d5555563cf3de3cf1e1ef555555557efbb33d9bc7bc79ef3d5555572fbb1e7bdeb37aaaaac0f7bd5a3eedeb3def5e3eecf7bd5a3eec7aac7bdead1f766f3def55c3eedeb7bd55).1
private def s74 : State := .scan 395307 644200 17 5
private def z74 : Certificate := (decode 4096 0x3de78f78f78f3de3d555556afbb7aab079ef570fbb7adeaab7acde78f0f3de3deaaaaddf76f5560f79e7aabc7ddbd6f5559e3cf78f7aab43f76f55660f3cf5593eedeb37aaacfacf0f7adedeab1e6f5595667b3d67bdbd959ef6565).1
private def s75 : State := .power 5138991 9018800 23 2 3
private def z75 : Certificate := (decode 4096 0x7bd5f3eec1ef7aacf55581ef56f55bd558f78f1ef555f3eec79ef7aadeaac0f7ab7aac3d9ef56f55bd558787bde3eecf5559bcf1ef1e7bd555558beec78f7bd555f3eec7bdef5e3eecf79eaacf7b7b7aaab78f3deadeab1e7bd59ef7aadeab7aab).1
private def s76 : State := .scan 5138991 9018800 23 4
private def z76 : Certificate := (decode 4096 0x3e1e7ab7bc78f7aaab67dd8f3def55bd559bcf1e3d555d3eec79ef5667bcf556f556f1e7adeab1ef67adedeab7aab1e55).1
private def s77 : State := .scan 97640829 180376000 29 3
private def z77 : Certificate := (decode 4096 0xf1eab79e3c3cf79ef3c1eaaaaaaaaaaf8fdd8f3c78f78f7aaaaaf9f76f3c7bd56f555559bde78f0f3de7bcf07aaaaaaaaaaad8fddbc79e3c3cf79ef3d555555555787eec78f78f3de3deaaaaaad5f76678f1ef7aaabe7ddbc78f79eaaaad9f76f3c79eaaaccf1eac7bd567aaaaab78f78f78f3deaaaab97dd99ef1ef55b3eecf1e7aaae9f76f3c7bd55667bd55558f1e3de3cf555557cfbb33cf1ef5574fbb3c79eaaba7ddbcf1ef5556f3c7aab33dedeaaaac79ef6f7adeaccf555).1
private def s78 : State := .scan 2245739067 4329024000 31 2
private def z78 : Certificate := (decode 4096 0xf0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1ef5555555555555555555555555555555555555555555555555555573bfbb7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab85fdd8f7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaacafdd99ef1e1e7bcf79e03cf3d555555555555627eede3c3cf79ef3c07bd5555555555589fbb79e3c3cf79ef3c0f555555555556c7eede3cf1e1e7bcf79e1eaaaaaaaaaaac8fdd99e79ef1e78f0f7aaaaaaaabf7dd8f3de3cf3d555556efbb1e7bc79ef1e7aaaaaabd7dd9878f7aab78f3d556f1e7aaac3deab33d6f55555555).1
private def s79 : State := .power 97640829 180376000 23 2 2
private def z79 : Certificate := (decode 4096 0xf7bc79ef3c7aaaaaaebddbde3cf1e7bcf79e03cf1ef07bd55555555555555d9fbb79ef1e78f0f3de7bdeaaaaaaaaaf0fdd8f0f1e7bc7aaaaac3cf7bd55587b7aaaaaaaaaaebddbde79ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe8ff763de3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaab01fdd99ef3de7bcf01e78f783de3c7aaaaaaaaaaaaaaaabf3f761e7bcf79e03cf1ef07bd55555555555555667eede7879ef3de780f3c7bd5555555555556a7eeccf1e78f0f3de7bdeaaaaaaaab23f76f1e78f0f3de7bdeaaaaaaaaaf0fdd81e7bc79ef555556efbb30f1e7bc7bd55555bc79ef1ef555556f1e7bcf555587b3d6f5555555555d7bb).1
private def s80 : State := .power 1855175751 3436162800 23 1 2
private def z80 : Certificate := (decode 4096 0x3de3cf79e3cf5555556deede3cf0f3c7bc1ef1e3cf1e3de0f79ef03d5555555555555555555555edfbb79ef0f3de7bcf01e78f78f55555555555555e9fbb1e3cf3de3cf7aaaaafdf761e7bc79ef55555583de3deaaacf3dbd55555555556deedef3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf0f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556a5feec79e7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaabcbf766f3de78f0f3de7bcf07aaaaaaaaaaad8fdd9879ef1e78f0f7aaaaaaaac0fdd9878f3de3deaaaaacde3cf78f3d555558f3def559ef55555555555d7bb).1
private def s81 : State := .scan 35248339269 65296112000 23 3
private def z81 : Certificate := (decode 4096 0x7bc79ef3c78f7bd55555556deedef1e7bde7bcf01e78f783de3c79ef55555555555555555c5fbb79e79e3c3cf79ef3c1eaaaaaaaaaaae8fdd8f1ef1e7bc7bd55555879ef1ef5555583deadeaaaaaaaaabaf763de1e7bcf79e03cf1ef07bd55555555555555667eec79e3de3cf7bd55556afbb79e3deab7aaaaac3c3deb17ddbc3d6f555561ecc3df3eec78f7aaaf9f767b33cf5bd555581ef5bd599ef6f55555).1
private def s82 : State := .power 5138991 9018800 19 2 3
private def z82 : Certificate := (decode 4096 0x1e7bde3cf787ba3f763c3c79ef55561ef55bd55555555d7bb0f1e0f78f3def55555abeede0f7aadeaaaab0f078f7aaaf9f76f0f5bd55558f555563f59f0f1e7aaacde1e7bcf79e03cf1ef07bd55555555555555667eec79e3de3cf78f555555abeecde0f1ef555663deaaaaaade7ac79ef1e7bc7bd555557afbb33c78f7aaaf9f763c7bdeaaaf9f76f78f1ef5556cfbb30f58f56f555563deaaaab).1
private def s83 : State := .scan 1485168399 2768771600 31 3
private def z83 : Certificate := (decode 4096 0x3c78f3de7bcf01e78f783deaaaaaaaaaaaaaaecfdd9ef3c7aaaaab1e1e7bcf79e03cf1ef1eaaaaaaaaaaaaaccfdd8f0f3de7bcf01e79eaaaaaaaaaaaae4fdd9ef1e78f0f3de7bdeaaaaaaaaaf0fdd9ef1e78f0f3de7bdeaaaaaaaaaae0fddbde7bc79e3c3deaaaaaaab03f7667bde3cf78f7aaaaab37dd9ef1e7bc79eaaaaaaf5f7607bc79ef55555987b7b7aaaaaaab1e7bdeab3de3de3cf7bd55555cbeecf1ef1e7bdeaaaaab17ddbcf1ef1ef555562fbb33c79eaac7bd55559ef0f5bd56f0f59bd56f555).1
private def s84 : State := .scan 1485168399 2768771600 23 3
private def z84 : Certificate := (decode 4096 0x79ef3c79eaaaad1f767bcf1e079ef3c7bc1e7aaaaaaaaaaaad97f763c79e03cf1ef07bc78f3c78f7bd555555555555555556d7eede7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaabcbf763cf1e3c3cf79ef3c07bd555555555557c7eec783c3cf79ef7aaaaaaacf555555555555a3eede7bcf3cf1e3de0f79ef7aaaaaaaaaafc7f7660079e3de0f78f1e79eaaaaaaaaaaaaab1bf7660f3de7bcf01e78f783def555555555555556e7eecde7879ef3de780f3c7bd5555555555556a7eec783cf1e1e7bcf7bd55555555647eecde3cf1e1e7bcf7bd5555555558f3c7879eaaaaac7b31eaaaaaaaaaaaab87dd878f3def55559bc3cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879ef55555555555555555555555555555555555555555555557abfbb1ef3de780f3c7bc1ef1e3cf3d5555555555555555697eecf3c3cf79ef3c079e3deaaaaaaaaaaaab53f766f3de7bc79e3c3cf7aaaaaaaaac0fdd987bc79ef1ef5555566fbb30f1e7bd5559bc79eaadeaaaaaaaadf55).1
private def s85 : State := .scan 28218199581 55375432000 59 2
private def z85 : Certificate := (decode 4096 0x1ef79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555574dfeede3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783cf555555555555555555555555555555555555555555555555555555555555555555555555555555555555f67fbb1e7bc7bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab39fdd8f78f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef5555555555555555555555555555555763fbb3c3de3c79e3c7bc1ef3de0781e7bcf1ef07bd555555555555555555555555555b0feec3d9807ab9bf7603cf1ef07bc78f3c78f783de7bd55555555555555555555637eec3c3d55b5fbb33deeafdd99ef33c01e3de0f7aaaaaacf0f6f55555555555555555555).1
private def s86 : State := .scan 5138991 9018800 17 4
private def z86 : Certificate := (decode 4096 0x1ef78f78f3deaaaab97dd9ef3de78f1ef1e787ab1ef55555555555c3eec7bc79ef3c78f0f7aadeaaaaaaaac1ec7bc79ef555687eede3de3cf78f7aaaaab37dd8f0f6f55555556078f78f3deaaaab97ddbc1ef55bd556f5555566f7b78f3de3cf1e078f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaaae27f767bcf79e03cf1e07bc78f3c78f7bd555555555560f781e7bd5561edeaaaaaaaaaaaaaaaaaaaaaaaaabb7ddbcdfd5cbeecbfab39fc3f9e1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de7bd5555555555555555555555555555555555555555555555555555555555555555555555555555729feeefd65eec3f5567d5).1
private def s87 : State := .scan 66806883 117888600 23 4
private def z87 : Certificate := (decode 4096 0x3c0f1ef5574fbb7aadeaac7bde7bc79e3c3deaaaaaaab03f763c78f78f7aaaaaf9f761e7aba7dd9bcf555560f1ef55b3eedeab0f1ef55b3eecf1ef5574fbb1ef5bdeb3d99eaaab1ef55558f787c9f766f79e3d5578fbb3def59bd5563deaaab07b7acde3d5bd6f55).1
private def s88 : State := .scan 1269330777 2357772000 23 3
private def z88 : Certificate := (decode 4096 0x79e7bcf1e3def555555583eecf3c1ef3de0781e7bcf1ef078f1e3de3cf78f555555555555555555555555556b3fbb79e0f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaab5bf763c7bcf1e1e7bcf79e0f55555555555b1fbb783de3cf1e1e7bd5555555567879ef5558f3d5555555555560fbb1e7bc78f3c78f783de7bc0f03cf79e3deaaaaaaaaaaaaaaaaaaaaaad47f766f3def3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaae2fdd98f3c7879ef3de780f7aaaaaaaaaaaaf8fdd987bc79e3c3cf79ef555555555687eecde3cf78f3cf555558f1ef5566f1e7aab1eaaaaaaaaaaafbdd878f3de7aaaab37879e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaaaf6fdd8f3cf3de3cf1e1ef555555557efbb379e3de3cf78f555555abeecc0f7aacc7aaaaaaab78f3de7aaaac79ef1e78f0f3deaaaaaaaae0fdd99e7bc79ef1ef555555ebeec7bc79ef1e7aaaaaaad5f76f1ef1e7bdeaaaab57dd99e3c7bd5558f1ef7aaaac3d9bd5555563cf599ef6f55555).1
private def s89 : State := .scan 66806883 117888600 17 4
private def z89 : Certificate := (decode 4096 0xf378f3c7879ef3de7803de0f79ef03c0f3de78f7bd5555555555555555f4feecf1e1e78f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaaaab71fdd83de079e3c7bc1ef3de0781eaaaaaaaaaaaaaaaac1e3c7bc1ef3de0781eaaaaaaaaaaaaaab3c78f783c7bc0f55556787ab7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab23f7678f1ef555f3eecc7bc7bc79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb1fdd9ef3c78f78f3def555555555558f3de7bd5567bd5555559bcf3cf79e3c7bc3c7bd5787eecf0f567aaaaaaaaaab07dd8f78f3de78f3d55555561e1e7bc7bd5557efbb783de3cf78f555555abeec79eaaaaaadeaaacf79ef3c78f78f3def55555555570fbb31ef1e7bcf31eaaaaacf55558fd67d5).1
private def s90 : State := .scan 868489479 1533196000 23 4
private def z90 : Certificate := (decode 4096 0x1e3de7bc79e3c3deaaaaaaae0fdd83c7bc7bd55558beec3c7bd55d3eede7aaaab03c7bd55d3eec79e7aab7bd5558f55563def1e7bc79ef555555dbeec7bc7bd56cfbb1e79eaacde7aaaab03c7bd55d3eedeab0f3c7bd5564fbb79e3d5593eec7bd6f3d5bcdeaaac7bd55563c7acf5bd6f55).1
private def s91 : State := .scan 16501300101 30663920000 29 3
private def z91 : Certificate := (decode 4096 0x3def3c7bc1ef1e3cf1e3de0f79ef03c0f555555555555555555555555bdfbb0f663cf7bd5607eecf3de3cf1e1ef555555557efbb0f3deaaddf7660f7ab57dd8f78f3de3d555556afbb0f667aaaaaaac3c78f3de3deaaaabb7ddbc3c7bc79ef5555562fbb1eaaaaac3de3deaad0fdd98f78f3deaaacdf767bc79ef1ef555555ebeec3de3deaaad5f7660f1ef55563c7bd55587b37aaaaaac078f7aaba7ddbcf55663deb3d99eadef5555).1
private def s92 : State := .power 868489479 1533196000 19 1 3
private def z92 : Certificate := (decode 4096 0x79e79ef3c78f3c787bd555627eec0f3deaac8fdd9e1e7bd5561ecf55555555555583eec7bc79ef3c78f7bd55555555bc78f3de3cf1e1ef5555555581fbb783de3cf78f7aaaaaab57dd8f3d555555bd5559e79ef3c783debe3f7679ef56c7eec3de3deaad0fdd8f1ef5561ef558f7aaaaaaaaaaab07dd8f3cf78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaac47f76f3def3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaae2fdd8f1ef78f3c7879ef3deaaaaaaaaad0fddbcf78f3c7879ef55555555707eec79ef1e7bd55559e1ef558f7aaaaaaaaaaaafbdd8faab).1
private def s93 : State := .scan 11290363227 19932192200 19 4
private def z93 : Certificate := (decode 4096 0xf3c79ef1ef3de780f7aaaaaaae2fdd8f0f78f3c7879ef3deaaaaaaaaad0fdd8f78f3c7879ef55555555707eec1ef1e7bd55559e1ef558f7aaaaaaaaaaaafbdd8f79e3deaafefdd8f3cf3de3cf1e1ef555555557efbb783de3cf78f555555abeec79eaaaaaab78f0f78f3de3deaaaaabd7ddbc1e3deaaadeaaaac79ef5555559e3def1e7bc79ef555555dbeec7bc78f7aaab67ddbd55bc7bcf3d564fbb1ef5bd5563d5558f7bdbd6f555).1
private def s94 : State := .scan 11814540309 21825630400 23 3
private def z94 : Certificate := (decode 4096 0x1ef78f3c79ef3de783d5555555d9fbb78f1e78f0f3de7bd55555555787eec7878f3de3d555561e7bdeaaac3dbd55555555575eecf0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf3d55555555555555555555555555555555ca7fbb7bde0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1ef55555555555555555555555555555555555555555c2feec3decafdd98f1e1ef555589fbb79e3c3cf79ef3c1eaaaaaaaaaab63f76f0f3de3deaaabf7dd8f3de3cf7aaaaab77dd83de3cf78f555557afbb30f1ef556f1ef556f7aaaaaaaaacbdd8f7bcf1e1e7bcf7aaaaaaab63f76f1e78f0f3de7bdeaaaaaaaaaf0fdd81ef1e7bc7aaaaaad5f7660f1ef555f3eede3c7bd555b3eede1eb1eadeaaaab78f0f1ef5574fbb79eaaab03c7bc7bd55557cfbb30f1ef5574fbb79e3d556f3deaaaac0f6f566f5555).1
private def s95 : State := .scan 621817911 1091281520 19 4
private def z95 : Certificate := (decode 4096 0x7b3def1e7bcf1e3c3cf78f7aaaaac1ef56f5555555555d7bb1ef0f3de7bcf01e79eaaaaaaaaaab33f763cf7bd5556f1e0f1ef555f3eede1eb7aaaab7aaab3eb3c7bc78f7aaaf9f763cf7bd567aaade0f7ab7aadeaac7bcf1e7aaae9f763cf7bd56f5560f6f5587b7b7aadeaacf55).1
private def s96 : State := .power 47832147 77948680 13 2 4
private def z96 : Certificate := (decode 4096 0x1e783df7bb0f1eab0f3d559eaaab03c7bd5587bd567aaac1edeb7aaaab3de79eaaccf678f3de78f1ef07bc79ef55556787bd567aaaaaaaaaaafbdd8f7879e3de0f78f1eaaaaaaaaaaf6fdd8f3de7aaaab78f3c7bc79ef1ef5555556afbb783c7bd555bd5555bd5558f63de3def3cf5578fbb7aadeaac7bdedeb7aaaab).1
private def s97 : State := .scan 47832147 77948680 13 5
private def z97 : Certificate := (decode 4096 0x1f9ef78f78f3de3cf1e1eaaaaaaaaaab97dd9ef3de78f1e3c3cf79ef3c1eaaaaaaaab53f763cf0f3c7879ef3deaaaaaaaab078f0f7aaaaacf5555555555570fbb1ef1ef3de780f3c7bd55555555697eecf79e3c787bd56f555555556f1e3c3cf79ef3c079e7aaaaaaaaaaaab93f7679ef1e78f0f3de7bd555555555707eede1ef1e7bc7bd555557afbb1e7aaaaaab1e1e3de3cf7aaaaab17ddbc1ef55bd556f5555566fab3de78f7bc7bc79ef7aaaaab97ddbd558f7bcf7ab87ddbd6f5559ef65599ecf59e5655).1
private def s98 : State := .power 27 40 11 7 5
private def z98 : Certificate := (decode 4096 0x7bcf78079eae9f760f7ab7aab1eb7aab7aaadeb79ef3c7bdeaaadeab3de78f7bd555663cf559e7bc79ef3c79eaaaaaaacbdd8f7bc79e3c3cf79ef7aaaaaaaaabc3f76f5bc79ef3cf556f7aaab7aaab03deb3dbd558f79eb7aab7aaac7b379eb2ab).1
private def s99 : State := .power 27 40 11 2 5
private def z99 : Certificate := (decode 4096 0x9ffc7fdbcf7bd5667bcf1ef1eadeaacdeaab7ade78f1e7b7aaab07bdeaac7bd55559ef3d59a3feacf87fc0ffaab77facdfeb57fab2ff67fab4ff3de79e7bcf1eaaaac1f761e3cf79e3d5555561e7bc7b7aaaab03e2fbb787adeaab7aaaaab37a3fd59bc1fe6febf93faaaaacde1fcbf561fab1ef6555567cdeab).1
private def s100 : State := .scan 27 40 11 6
private def z100 : Certificate := (decode 4096 0x1ffeff37facfaff17f99feaac9fe3caaaacf8ff560ff3dfcde79e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0bfdd9bcbfaab87dda7f5663fab5fab3f3de1eb7b7ab2cc7ac0f6f55bdbd59e7acdeac3d6f63d5bdbd5966f966565).1
private def s101 : State := .scan 27 40 9 6
private def z101 : Certificate := (decode 4096 0x7d).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h0 : s0.Closed :=
  checkCertificate_sound z0 s0 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h1 : s1.Closed :=
  checkCertificate_sound z1 s1 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h2 : s2.Closed :=
  checkCertificate_sound z2 s2 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h3 : s3.Closed :=
  checkCertificate_sound z3 s3 [s2] ⟨h2,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h4 : s4.Closed :=
  checkCertificate_sound z4 s4 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h5 : s5.Closed :=
  checkCertificate_sound z5 s5 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h6 : s6.Closed :=
  checkCertificate_sound z6 s6 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h7 : s7.Closed :=
  checkCertificate_sound z7 s7 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h8 : s8.Closed :=
  checkCertificate_sound z8 s8 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h9 : s9.Closed :=
  checkCertificate_sound z9 s9 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h10 : s10.Closed :=
  checkCertificate_sound z10 s10 [s9] ⟨h9,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h11 : s11.Closed :=
  checkCertificate_sound z11 s11 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h12 : s12.Closed :=
  checkCertificate_sound z12 s12 [s11] ⟨h11,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h13 : s13.Closed :=
  checkCertificate_sound z13 s13 [s4,s5,s6,s7,s8,s10,s12] ⟨h4,⟨h5,⟨h6,⟨h7,⟨h8,⟨h10,⟨h12,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h14 : s14.Closed :=
  checkCertificate_sound z14 s14 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h15 : s15.Closed :=
  checkCertificate_sound z15 s15 [s14] ⟨h14,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h16 : s16.Closed :=
  checkCertificate_sound z16 s16 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h17 : s17.Closed :=
  checkCertificate_sound z17 s17 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h18 : s18.Closed :=
  checkCertificate_sound z18 s18 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h19 : s19.Closed :=
  checkCertificate_sound z19 s19 [s18] ⟨h18,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h20 : s20.Closed :=
  checkCertificate_sound z20 s20 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h21 : s21.Closed :=
  checkCertificate_sound z21 s21 [s20] ⟨h20,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h22 : s22.Closed :=
  checkCertificate_sound z22 s22 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h23 : s23.Closed :=
  checkCertificate_sound z23 s23 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h24 : s24.Closed :=
  checkCertificate_sound z24 s24 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h25 : s25.Closed :=
  checkCertificate_sound z25 s25 [s24] ⟨h24,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h26 : s26.Closed :=
  checkCertificate_sound z26 s26 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h27 : s27.Closed :=
  checkCertificate_sound z27 s27 [s26] ⟨h26,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h28 : s28.Closed :=
  checkCertificate_sound z28 s28 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h29 : s29.Closed :=
  checkCertificate_sound z29 s29 [s28] ⟨h28,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h30 : s30.Closed :=
  checkCertificate_sound z30 s30 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h31 : s31.Closed :=
  checkCertificate_sound z31 s31 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h32 : s32.Closed :=
  checkCertificate_sound z32 s32 [s29,s30,s31] ⟨h29,⟨h30,⟨h31,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h33 : s33.Closed :=
  checkCertificate_sound z33 s33 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h34 : s34.Closed :=
  checkCertificate_sound z34 s34 [s33] ⟨h33,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h35 : s35.Closed :=
  checkCertificate_sound z35 s35 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h36 : s36.Closed :=
  checkCertificate_sound z36 s36 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h37 : s37.Closed :=
  checkCertificate_sound z37 s37 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h38 : s38.Closed :=
  checkCertificate_sound z38 s38 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h39 : s39.Closed :=
  checkCertificate_sound z39 s39 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h40 : s40.Closed :=
  checkCertificate_sound z40 s40 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h41 : s41.Closed :=
  checkCertificate_sound z41 s41 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h42 : s42.Closed :=
  checkCertificate_sound z42 s42 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h43 : s43.Closed :=
  checkCertificate_sound z43 s43 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h44 : s44.Closed :=
  checkCertificate_sound z44 s44 [s42,s43] ⟨h42,⟨h43,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h45 : s45.Closed :=
  checkCertificate_sound z45 s45 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h46 : s46.Closed :=
  checkCertificate_sound z46 s46 [s45] ⟨h45,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h47 : s47.Closed :=
  checkCertificate_sound z47 s47 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h48 : s48.Closed :=
  checkCertificate_sound z48 s48 [s47] ⟨h47,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h49 : s49.Closed :=
  checkCertificate_sound z49 s49 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h50 : s50.Closed :=
  checkCertificate_sound z50 s50 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h51 : s51.Closed :=
  checkCertificate_sound z51 s51 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h52 : s52.Closed :=
  checkCertificate_sound z52 s52 [s50,s51] ⟨h50,⟨h51,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h53 : s53.Closed :=
  checkCertificate_sound z53 s53 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h54 : s54.Closed :=
  checkCertificate_sound z54 s54 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h55 : s55.Closed :=
  checkCertificate_sound z55 s55 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h56 : s56.Closed :=
  checkCertificate_sound z56 s56 [s48,s49,s52,s53,s54,s55] ⟨h48,⟨h49,⟨h52,⟨h53,⟨h54,⟨h55,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h57 : s57.Closed :=
  checkCertificate_sound z57 s57 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h58 : s58.Closed :=
  checkCertificate_sound z58 s58 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h59 : s59.Closed :=
  checkCertificate_sound z59 s59 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h60 : s60.Closed :=
  checkCertificate_sound z60 s60 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h61 : s61.Closed :=
  checkCertificate_sound z61 s61 [s60] ⟨h60,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h62 : s62.Closed :=
  checkCertificate_sound z62 s62 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h63 : s63.Closed :=
  checkCertificate_sound z63 s63 [s62] ⟨h62,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h64 : s64.Closed :=
  checkCertificate_sound z64 s64 [s58,s59,s61,s63] ⟨h58,⟨h59,⟨h61,⟨h63,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h65 : s65.Closed :=
  checkCertificate_sound z65 s65 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h66 : s66.Closed :=
  checkCertificate_sound z66 s66 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h67 : s67.Closed :=
  checkCertificate_sound z67 s67 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h68 : s68.Closed :=
  checkCertificate_sound z68 s68 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h69 : s69.Closed :=
  checkCertificate_sound z69 s69 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h70 : s70.Closed :=
  checkCertificate_sound z70 s70 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h71 : s71.Closed :=
  checkCertificate_sound z71 s71 [s70] ⟨h70,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h72 : s72.Closed :=
  checkCertificate_sound z72 s72 [s64,s65,s66,s67,s68,s69,s71] ⟨h64,⟨h65,⟨h66,⟨h67,⟨h68,⟨h69,⟨h71,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h73 : s73.Closed :=
  checkCertificate_sound z73 s73 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h74 : s74.Closed :=
  checkCertificate_sound z74 s74 [s73] ⟨h73,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h75 : s75.Closed :=
  checkCertificate_sound z75 s75 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h76 : s76.Closed :=
  checkCertificate_sound z76 s76 [s75] ⟨h75,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h77 : s77.Closed :=
  checkCertificate_sound z77 s77 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h78 : s78.Closed :=
  checkCertificate_sound z78 s78 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h79 : s79.Closed :=
  checkCertificate_sound z79 s79 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h80 : s80.Closed :=
  checkCertificate_sound z80 s80 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h81 : s81.Closed :=
  checkCertificate_sound z81 s81 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h82 : s82.Closed :=
  checkCertificate_sound z82 s82 [s80,s81] ⟨h80,⟨h81,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h83 : s83.Closed :=
  checkCertificate_sound z83 s83 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h84 : s84.Closed :=
  checkCertificate_sound z84 s84 [s83] ⟨h83,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h85 : s85.Closed :=
  checkCertificate_sound z85 s85 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h86 : s86.Closed :=
  checkCertificate_sound z86 s86 [s76,s77,s78,s79,s82,s84,s85] ⟨h76,⟨h77,⟨h78,⟨h79,⟨h82,⟨h84,⟨h85,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h87 : s87.Closed :=
  checkCertificate_sound z87 s87 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h88 : s88.Closed :=
  checkCertificate_sound z88 s88 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h89 : s89.Closed :=
  checkCertificate_sound z89 s89 [s87,s88] ⟨h87,⟨h88,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h90 : s90.Closed :=
  checkCertificate_sound z90 s90 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h91 : s91.Closed :=
  checkCertificate_sound z91 s91 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h92 : s92.Closed :=
  checkCertificate_sound z92 s92 [s91] ⟨h91,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h93 : s93.Closed :=
  checkCertificate_sound z93 s93 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h94 : s94.Closed :=
  checkCertificate_sound z94 s94 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h95 : s95.Closed :=
  checkCertificate_sound z95 s95 [s94] ⟨h94,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h96 : s96.Closed :=
  checkCertificate_sound z96 s96 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h97 : s97.Closed :=
  checkCertificate_sound z97 s97 [s95,s96] ⟨h95,⟨h96,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h98 : s98.Closed :=
  checkCertificate_sound z98 s98 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h99 : s99.Closed :=
  checkCertificate_sound z99 s99 [s35,s36,s37,s38,s39,s40,s41,s44,s46,s56,s57,s72,s74,s86,s89,s90,s92,s93,s97,s98] ⟨h35,⟨h36,⟨h37,⟨h38,⟨h39,⟨h40,⟨h41,⟨h44,⟨h46,⟨h56,⟨h57,⟨h72,⟨h74,⟨h86,⟨h89,⟨h90,⟨h92,⟨h93,⟨h97,⟨h98,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h100 : s100.Closed :=
  checkCertificate_sound z100 s100 [s0,s1,s3,s13,s15,s16,s17,s19,s21,s22,s23,s25,s27,s32,s34,s99] ⟨h0,⟨h1,⟨h3,⟨h13,⟨h15,⟨h16,⟨h17,⟨h19,⟨h21,⟨h22,⟨h23,⟨h25,⟨h27,⟨h32,⟨h34,⟨h99,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h101 : s101.Closed :=
  checkCertificate_sound z101 s101 [s100] ⟨h100,True.intro⟩ (by decide +kernel)

private theorem close0 : (State.scan 27 40 9 6).Closed := h101

end OddWeirdThreeEightNineCertificateArithmetic

private theorem sameNumbers {oldN : List (ℕ×ℕ) → ℕ}
    (step : ∀ x xs, oldN (x::xs) = x.1^x.2*oldN xs) (empty : oldN [] = 1)
    (xs : List (ℕ×ℕ)) : oldN xs = OddWeirdThreeEightNineCertificateCoordinates.number xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih => rw [step,OddWeirdThreeEightNineCertificateCoordinates.number_cons,ih]

private theorem sameDivisorSums {oldS : List (ℕ×ℕ) → ℕ}
    (appendEq : ∀ xs ys, oldS (xs++ys) = oldS xs * oldS ys) (empty : oldS [] = 1)
    (one : ∀ x, oldS [x] = OddWeirdThreeEightNineCertificateCoordinates.divisorSum [x])
    (xs : List (ℕ×ℕ)) : oldS xs = OddWeirdThreeEightNineCertificateCoordinates.divisorSum xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih =>
    calc
      oldS (x::xs) = oldS [x]*oldS xs := appendEq [x] xs
      _ = OddWeirdThreeEightNineCertificateCoordinates.divisorSum [x] *
          OddWeirdThreeEightNineCertificateCoordinates.divisorSum xs := by rw [one,ih]
      _ = _ := (OddWeirdThreeEightNineCertificateCoordinates.divisorSum_append [x] xs).symm

private theorem sameTerminalSums {oldS : ℕ → ℕ → ℕ}
    (step : ∀ p e, oldS p (e+1) = p*oldS p e+1) (empty : ∀ p, oldS p 0 = 1)
    (p e : ℕ) : oldS p e = OddWeirdThreeEightNineCertificateTerminal.powerSum p e := by
  induction e with
  | zero => exact empty p
  | succ e ih => rw [step,OddWeirdThreeEightNineCertificateTerminal.powerSum_succ_mul,ih]

private theorem transport (h : (OddWeirdThreeEightNineCertificateArithmetic.State.scan 27 40 9 6).Closed) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  change OddWeirdThreeEightNineCertificateArithmetic.Search 27 40 9 6 at h
  have run := h
  intro xs hlen q e hexp fits candidate
  have localFits : OddWeirdThreeEightNineCertificateCoordinates.TailFits (9) (xs ++ [(q,e)]) := by
    generalize hp : ((9):ℕ) = p at fits ⊢
    generalize ht : xs ++ [(q,e)] = factors at fits ⊢
    clear hp ht
    induction factors generalizing p with
    | nil => trivial
    | cons head rest ih =>
      rcases head with ⟨r,k⟩
      rcases fits with ⟨lower,large,prime,odd,pos,tail⟩
      exact ⟨lower,large,prime,odd,pos,ih _ tail⟩
  have numberEq := sameNumbers OddWeirdThreeSevenSplitCoordinates.number_cons (by rfl) xs
  have coordinateSumEq (p a : ℕ) := (OddWeirdThreeSevenSplitCoordinates.powerSum_eq_sum p a).trans
    (OddWeirdThreeEightNineCertificateCoordinates.powerSum_eq_sum p a).symm
  have divisorEq := sameDivisorSums OddWeirdThreeSevenSplitCoordinates.divisorSum_append (by rfl) (by
    rintro ⟨p,a⟩
    exact congrArg (fun s : ℕ => s*1) (coordinateSumEq p a)) xs
  have terminalEq := sameTerminalSums OddWeirdThreeSevenSplitTerminal.powerSum_succ_mul (by intro p; rfl) q e
  have threeSum : OddWeirdThreeEightNineCertificateCoordinates.powerSum 3 3 = 40 := by decide +kernel
  obtain ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩ := candidate
  simp only [numberEq,divisorEq,terminalEq,coordinateSumEq,threeSum,
    (by decide : (3:ℕ)^3=27)]
    at noSubset lo deficient primeEq size positive small
  exact run xs hlen q e hexp localFits ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  exact transport OddWeirdThreeEightNineCertificateArithmetic.close0
