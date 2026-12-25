import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1

/-!
The kernel checks this finite certificate by evaluating the exact integer
bounds and divisor subset residues at each leaf.

Checker, soundness proofs and transport by Maurizio Parton with Codex, taken from
the accepted proofs of the sibling steps. Uses the coordinate lemmas from #15985.
The certificate data below were generated with Claude Code.
-/

-- Credit: Maurizio Parton with Codex (checker, soundness proofs, transport)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H4.R1.H1.R1.H3.lean

namespace OddWeirdThreeNineElevenCertificateCoordinates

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


end OddWeirdThreeNineElevenCertificateCoordinates

namespace OddWeirdThreeNineElevenCertificateCoordinates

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

end OddWeirdThreeNineElevenCertificateCoordinates


/-
Tail bounds of the search calculus used by the certificate checker.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

Adapted from the verified Core module of the original search (itself extending H4,
PR #149992). This file uses it for `Power 189 320 11 1 5`.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdThreeNineElevenCertificateCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdThreeNineElevenCertificateCoordinates

namespace OddWeirdThreeNineElevenCertificateCoordinates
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

end OddWeirdThreeNineElevenCertificateCoordinates

namespace OddWeirdThreeNineElevenCertificateCoordinates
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

end OddWeirdThreeNineElevenCertificateCoordinates






namespace OddWeirdThreeNineElevenCertificateIntervals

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


end OddWeirdThreeNineElevenCertificateIntervals

namespace OddWeirdThreeNineElevenCertificateResidues

open OddWeirdThreeNineElevenCertificateIntervals Finset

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

end OddWeirdThreeNineElevenCertificateResidues


namespace OddWeirdThreeNineElevenCertificateTerminal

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

end OddWeirdThreeNineElevenCertificateTerminal

namespace OddWeirdThreeNineElevenCertificateArithmetic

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

end OddWeirdThreeNineElevenCertificateArithmetic

namespace OddWeirdThreeNineElevenCertificateFloors

open OddWeirdThreeNineElevenCertificateCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdThreeNineElevenCertificateArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdThreeNineElevenCertificateArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdThreeNineElevenCertificateFloors

namespace OddWeirdThreeNineElevenCertificateFloors

open OddWeirdThreeNineElevenCertificateCoordinates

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

end OddWeirdThreeNineElevenCertificateFloors

namespace OddWeirdThreeNineElevenCertificateFloors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdThreeNineElevenCertificateArithmetic.primeTest p = true := by
  change (if OddWeirdThreeNineElevenCertificateArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdThreeNineElevenCertificateArithmetic.primeTest p = true
  by_cases test : OddWeirdThreeNineElevenCertificateArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdThreeNineElevenCertificateArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdThreeNineElevenCertificateArithmetic.primeTest_true]
  · exact OddWeirdThreeNineElevenCertificateArithmetic.primeTest_true p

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

end OddWeirdThreeNineElevenCertificateFloors

namespace OddWeirdThreeNineElevenCertificateArithmetic

open OddWeirdThreeNineElevenCertificateCoordinates OddWeirdThreeNineElevenCertificateFloors Finset

private def Candidate (b s q e : ℕ) : Prop :=
  (¬ ∃ S⊆b.divisors,∑ d∈S,d = s*OddWeirdThreeNineElevenCertificateTerminal.powerSum q e-2*(b*q^e)) ∧
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdThreeNineElevenCertificateTerminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdThreeNineElevenCertificateTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdThreeNineElevenCertificateTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdThreeNineElevenCertificateTerminal.powerSum q e := by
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

private theorem close_common {a b n s p r : ℕ} (check : OddWeirdThreeNineElevenCertificateResidues.closed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*OddWeirdThreeNineElevenCertificateTerminal.powerSum q e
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
  exact candidate.1 (OddWeirdThreeNineElevenCertificateResidues.closed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

private theorem close_gcd {n s p r : ℕ} (check : OddWeirdThreeNineElevenCertificateResidues.closed n s=true) : Search n s p r :=
  close_common check (dvd_refl _) (dvd_refl _)

private theorem close_power_gcd {n s p e r : ℕ} (check : OddWeirdThreeNineElevenCertificateResidues.closed n s=true) : Power n s p e r := by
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
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdThreeNineElevenCertificateTerminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdThreeNineElevenCertificateTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdThreeNineElevenCertificateTerminal.checkTerminal_sound check current.2.1 current.2.2.1.le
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
  OddWeirdThreeNineElevenCertificateResidues.closed n s || OddWeirdThreeNineElevenCertificateTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdThreeNineElevenCertificateTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdThreeNineElevenCertificateTerminal.lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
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
      OddWeirdThreeNineElevenCertificateResidues.closed n s || decide (10^21 ≤ n*cachedMinimum p (r+1)) || decide (2*n ≤ s) ||
      decide (1<p ∧ s*cachedNumerator p (r+1) ≤ 2*n*cachedDenominator p (r+1))
  | .power n s p e r =>
      OddWeirdThreeNineElevenCertificateResidues.closed n s || decide (0<p ∧ 10^21 ≤ (n*p^e)*cachedMinimum (p+2) (r+1)) ||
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

end OddWeirdThreeNineElevenCertificateArithmetic


namespace OddWeirdThreeNineElevenCertificateArithmetic

open OddWeirdThreeNineElevenCertificateCoordinates OddWeirdThreeNineElevenCertificateFloors ArithmeticFunction Finset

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
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdThreeNineElevenCertificateTerminal.powerSum q e := by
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
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdThreeNineElevenCertificateTerminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdThreeNineElevenCertificateTerminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  apply branches _ slotsLo slotsHi allowedHere ys rfl q e repeatPower fits
  simpa only [num,sumB] using candidate

end OddWeirdThreeNineElevenCertificateArithmetic

namespace OddWeirdThreeNineElevenCertificateArithmetic
open OddWeirdThreeNineElevenCertificateCoordinates
open OddWeirdThreeNineElevenCertificateFloors OddWeirdThreeNineElevenCertificateResidues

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
  OddWeirdThreeNineElevenCertificateTerminal.checkTerminal (10^21) n s p || (fclosed n s || !(primeFast (OddWeirdThreeNineElevenCertificateTerminal.lastPrime n s)))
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
  let total := sigma*OddWeirdThreeNineElevenCertificateTerminal.powerSum q e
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


private def s0 : State := .scan 2079 3840 47 5
private def z0 : Certificate := (decode 4096 0x78f0f078f1e1e7bcf79e0f55555555557c7eec1e3c3cf79ef7aaaaaaaacf3d55556781e3c3cf7aaaaaacf556f55559bc781e78f0f7aaaaaab07bd5bd559bc79eb3deaab1e7adeaaac07b7aadeb37bd9555555663c7bc78f1ef5566f1e7aab1eaab03d5bd66f7aaab1e79bd5bd559bcc7bdbd565555).1
private def s1 : State := .scan 213182739 410211840 67 3
private def z1 : Certificate := (decode 4096 0x1e1ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaaf2fdd9bcf79ef3c079e3de0f78f1ef5555555555555555617eec7bc3cf79ef3c079e3de3d55555555555557a7eec3c3cf79ef3c079e3deaaaaaaaaaaaab53f76603cf79ef3c07bd555555555661e3cf7bd559bcf7bd567aaaaaaaaaac0f3de7bcf01e78f783deaaaaaaaaaaaaaaecfdd81e1e7bcf79e03cf3d555555555555c9fbb3c7879ef7aaaaaaaab378f3c7879ef3de780f3d55555555555560f0f3de7bcf07aaaaaaaaaacc079ef3def55555661e7bd55555558f07879ef3def5555555980f3deaaacdeaab3ccf55555).1
private def s2 : State := .scan 3494799 6616320 59 4
private def z2 : Certificate := (decode 4096 0xf78f1e78f1ef07bcf781e079ef3c7bd5555555555555555555555723fbb3cf3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaadefdd8780f3c7bc1ef1e3cf1e3def555555555555555557d7eecf1e1e78f79e03cf3d555555567bcf555555555555583cf79e03cf1ef07bc78f3cf555555555555555595fbb0f3de7bcf01e78f783de3c7aaaaaaaaaaaaaaaabf3f7678f0f3c7bcf0f55556f5555555556781e1e7bcf79e03cf1ef5555555555555a9fbb3c7879e3deadeaaaaaaab078f0f3d55555bd555559bc7d58f078f0f3de7bcf01ef555555555555f1fbb078f0f3de7bcf0f5555555555679eaaab378f3c7879ef3de7aaaaaaaab07879ef3deaaaaaacc07bd559bd55558f0787bd555663d559ef5555601e3c3cf79ef555555567aab0f6f5566f1e3d9bd5bd56f5555).1
private def s3 : State := .scan 76923 145920 67 4
private def z3 : Certificate := (decode 4096 0x3de0f3d56f555667bc7bc3cf79ef3c079e3de3d55555555555557a7eec1e1e7bcf79e03cf1ef55555555555555980f3de7bcf07aaaaaaaab30f1e7bdeaacde7bdeab7aaaaaaaab3783cf5599e3c3cf79ef7aaaaaaacc7879ef3deaaaab30f3deaaaaab3c079ef55566f5598f5555567bc783c3cf79ef5555556603cf7aaab37aaacf33d55566f1e7bd9bd5bd555).1
private def s4 : State := .scan 4692303 9047040 67 3
private def z4 : Certificate := (decode 4096 0x1ef0780f3c7bc1ef1e3cf3d555555555555556d7eecf1e1e78f79e03cf3d555555567bcf55555555555667bc7bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaaac07f766f0780f3c7bc1ef5555555555b5fbb379e03cf1ef07bc78f3c78f79eaaaaaaaaaaaaaaaaaababf767bcf79e03cf1ef07bc78f3cf55555555555555555a5fbb31e79ef3de780f3c7bc1ef7aaaaaaaaaaaaaab73f7661e7bcf79e03cf3d5555555598f7ab33de780f3c7aaaaaaaab3de783d559bd5555555555567bc7bde7bcf01e78f783de3c79ef55555555555555555c5fbb1e7bcf79e03cf1ef07bd5555555555555f9fbb301e7bcf79e03cf1ef555555555555661e3cf79e0f5555566f3de783d555567bcf7aaaaaaaaaaacde0f1e1e78f7ab7aaaaaab33c7879ef3de780f3cf555555555555598f0f3de7bcf07aaaaaaaab30f3de7bd566f33def55bd5555559e03cf79ef3c3d5555555661e3d9bdeaaaaacc7879ef55566f555555).1
private def s5 : State := .scan 267768963 516702720 67 3
private def z5 : Certificate := (decode 4096 0x1e1ef1e3cf1e3def55555555588feecde3c1e78f783de3c79e3c7bc1ef3de3d555555555555555555555adfbb1e03cf1ef07bc78f3deaaaaaaaaaaaaabebf7661e7bcf01e78f783def555555555555697eecc3c79ef3c079e3deaaaaaaaaacde7bcf01e78f78f555555555567bc01ef5555983d555555555555563c1e03cf1ef07bc78f3cf555555555555555b5fbb3c7879e3de780f3cf555555559ef3d55555555559bc781e7bcf79e03cf1ef07bd55555555555555667eecc079ef3de780f3cf55555555555661e3cf79e1eaaaab379ef3d559ef3d5555555583c3cf1ef56f555556603cf7bd55566f555555).1
private def s6 : State := .scan 76923 145920 43 4
private def z6 : Certificate := (decode 4096 0x1e3deaab3333c78f78f781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab15fdd83de7bd55673fbb378f1ef1e3cf1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaaaaaabe1fdd87bc1ef1e3cf3d55555555683fbb301e78f783de3c7bd55555555557b7eecc3c3de780f3c7bc1ef55555555555797eecde7bcf01e78f783de3c79ef555555555555555567bc01e79eaaaaacc079e3deaab7aaaaaaaaaaaaaaaaacbf55981ef0780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb3c7879e3de780f3cf555555559ef3d555555555559ef078f0f3c7bd5bd555555bd5555661fab1f555555).1
private def s7 : State := .scan 129307563 251420160 79 3
private def z7 : Certificate := (decode 4096 0x1e78f0f3def1e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e0f5555555555555555555555555555555555a4feecf78f78f1ef5555c8feecc079e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaaac1ef1eaaacc7bc1ef1e3cf1e3def55555555bd55555555555555555583c3cf1e3cf1e3def555555598feecf79e00f1ef07bc78f3deaaaaaaaaaacf1ef07878f55581eadeaaaaaaaaaaaaaaaaaab301e79e0f78f1e79eaaaaaaab21fdd9ef3c01e3de0f78f1ef555555555678f783def5555555555555555987803cf1ef07bc78f55555555555737eecf79e00f1ef07bd55555678f7bd55555555566f3de00f3c7bc1ef5555555556603cf1ef07bdeaaaaaacf1eaaaaaaaacf7800f3d56f5555980f555555555555).1
private def s8 : State := .power 129307563 251420160 61 1 2
private def z8 : Certificate := (decode 4096 0x3c7879ef3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf78f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555735feecf79e03c1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1dfdd9e3de0f78f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c7bd5555555555555555555555555555555555555673fbb1ef783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab19fdd8f3c78f783c7bc0f03cf79e3de0f3d5555555555555559e03c0f3de78f783cf5555555555555580079ef3c7bdeaaaaaaab03cf7bd555555555555555555555555555555555555c9fbb).1
private def s9 : State := .scan 129307563 251420160 59 3
private def z9 : Certificate := (decode 4096 0x1e1e7bcf79e03cf1ef07bc1ef97f763cf1e3de0f3dbd5555555555555555555555555667eeccfc78f3c7879ef3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab20ff767bcf01ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f555555555555555555555555555555555555ccfeecf1ef07bc78f3c78f783de7bc0f03cf79e3de0f3d555555555555555555555555563c79e3c7bc1ef3de0781e7bcf1ef07bd5555555555555555555555563cf1e3de0f1ef03d55559e1eacf5555555555555555555555555555555591fbb1e3cf1e1e7bcf79e01e78f1ef07bcf7aaaaaaaaac27f7678f783c3c79e7aaaaac0f3cf55563cf3d55555555555555555555555566f1f55555).1
private def s10 : State := .scan 2079 3840 37 5
private def z10 : Certificate := (decode 4096 0x1e3cf1e7aaaacde78f1ef1e7bc03cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaad6fdd9e3c3cf1ef3c079e3deaaaaaaaab3de783d555555555555567bc1e3c3cf1ef7aadeaaaaaadeaaaab07bc1e3c3cf555556f5556f5555555598f3cf5566f3c783faaaab3bf563cf3d559bcf1e3de0f01e079ef3c7bc1e7aaaaaaaaaaaaabc5fdd878f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaad27f7678f0f3cf01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaafafdd9ef3c01e3de0f7bd5555559e3d555555555555555559e0f07bc78f3c78f783de7bc0f03cf79e3def5555555555555555555555555590feecf1e1e78f79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaacf79e00f3d56f5555555555555583c7879e3de780f3c7bc7aaaaaaaaaab3de781eaaaaaaaaaaacf3d555555555663c3f5555663d66667d55).1
private def s11 : State := .scan 64449 122880 73 4
private def z11 : Certificate := (decode 4096 0x3c7879e3de780f3cf555555559ef3d555555559e7aaab3078f0f3c7bcf01ef55555567bcf555555556679ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaaf2fdd98f79ef3de780f3c7bc1ef1e3d5555555555555555f9fbb30f3de7bcf01e78f7aaaaaaaaab3799ef3c079e3d555555559ef01eaacdeaaaaaaaab3c0f3de7bcf07aaaaaaabb3f7661e3cf7aacde7bcf01ef55555567bdeaaaaaab31e1e3d9bcf79e1eaaaadeaaab30f3def59bd555555583d66780f3de7bcf0f555555559878f3deab379ef7aadeaaaaacc7879ef3deadeaaab37aaacf01e7bdeaaab37aacc7bd5555).1
private def s12 : State := .scan 4318083 8355840 79 3
private def z12 : Certificate := (decode 4096 0xf1e1e78f79e03cf3d555555567bcf07aaaaaaaaaaaccf0f3c7bc1ef1e3cf1e3de0f79ef03d5555555555555555555555edfbb31e780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb30f3de7bcf01e78f783def555555555555598f7ab33de780f3c7bc1ef3d55555555555567bc01e78f7aaaaaab301eaaaaaaaaaaab3c1ef3c07bd55555797eecc3c79ef7aab379ef3c079e3de3d55555555559ef3c1eaaaaaaaaab31e1e3cf7aacde7bcf01e79eaaaaaaab3de7aaaaaacc3cf79ef7aadeb379ef3d55bd555555).1
private def s13 : State := .scan 4318083 8355840 71 3
private def z13 : Certificate := (decode 4096 0x3def3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafe7f763cf3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafc7f763def5c8feecc0f78f555c0feecc3c780f7aaaafafdd9bde780f3c7bc1ef1e3cf1e3def555555555555555555757eecf781eab301e78f783deaaaaab3d55555555555555660f1e3deaaad47f7678f0f3c7bcf01e78f78f555555555567bcf0079eab7aaaaaaaaaaaaaacc3ea3fbb33de3c79e3c7bc1ef3de0781e7bcf1ef078f555555555555555555555555555623fbb3def07bc78f3c78f783de7bc0f03cf79e3def55555555555555555555555555783fbb31e79e3de0f78f1e78f1ef07bcf781ef5555555555555555555555ddfbb30f3def3c079e3de0f78f1e79eaaaaaaaaaaaaaaab2bf7663deaccf79e03cf1ef07bc78f3c7aaaaaaaaaaaaaaaaab3de780f3c7bc1ef7aaaaaaaaaacc079e3def55560f7aacdeaaaaaaaaaaaaaab1f55).1
private def s14 : State := .scan 64449 122880 67 4
private def z14 : Certificate := (decode 4096 0x1e03c79e7aaaabd1fdd9e3c3cf1ef3c079e3de0f7bd5555555555559ef3c01e3de3d5555bd555555555555560f1e1e78f79e03cf1ef07bd5555555555567bcf00f6f555555555555679eaaaab31facf78f3de0f78f1e78f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaaaaaaaaaab41fdd8f3c7bc1ef555555bdfbb3003cf1ef5555558dfbb30f1e7bcf07aaaaab379ef3c079e3de0f78f1eaaaaaaaaaaaaaab3de780f7b7aaaaaaaaaaaaaac78f01e78f78f55555555f5fbb30f3de780f3cf55555555a5fbb30f1e7bcf07aaaaab379ef3c079e3de3d55555555559ef3c1eaaaaaaaaaab07879e3de780f7aaaaaab3de7aaaaaaab301e78f79e0f555559ef7aaaaab30f07bd5bd66f7aaaaaaaab37d5).1
private def s15 : State := .scan 224346969 435118080 73 3
private def z15 : Certificate := (decode 4096 0xf1e79ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaed7f7678f0f1e0f7aaac87f766f3de0f78f1e78f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaaaaaaaaaab41fdd9ef079e7aaacefdd980f3c7bc1ef1e3cf3d5555555555678f783cf67aaaaaaaaaaaaaaaaaaaab1e3ded27f7660f78f1eaaab11fdd98783cf1ef55559dfbb3783cf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaaaab5bf767bc01ef5555980f3c7bc1ef1e3d55555555678f7bd55555555555555583c3cf3c079e3de0f7aaaaaaaaabebf767bcf0078f7aaacf555555555555980f3c7bcf01e78f7aaaaaaaaacf79e01edeaaaaaaaaab30f07bcf01ef55555567bcf07aaaaab379ef3c1eaaaab3de795555555555).1
private def s16 : State := .scan 224346969 435118080 67 3
private def z16 : Certificate := (decode 4096 0x79ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1aff763c3cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bd5555555555555555555555555555555555555555555555555555555555555555555d47fbb3c7879ef3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf1fdd9ef3cc079e3de0f78f1e78f1ef07bcf781ef555555555555555555555678f783c3c79e7aaaaac0f3cf55560f7ab7aaaaaaaaaaaaaaaaaaaaaaaab1e3cf1e1e787bc78f3deaaaaabe1fdd9ef3c01e3de0f7bd5555559e3de1eaaaaaaaaaaaaaaaaaab37d5).1
private def s17 : State := .scan 142367841 277340160 79 3
private def z17 : Certificate := (decode 4096 0x79e3c3cf7878f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab9dfdd9ef3c079e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e0f55555555555555555555555555555555594feecf1ef07878f3c78f783de7bc0f03cf79e3de1eaaaaaaaaaaaaaaaaaaaaaaaac783c78f783de7bc0f03cf7aaaaaaaaaaaaaaaab3c78f783c7bdeab3de55555555555555555555555555555560f0f3de7bcf00f1e7bd55763fbb3c7bc1e7b7aaaaaaaaaaaaaaaaab301e7bcf79e01e0f7bd55590feecf1ef07bdeaaaaaaaaaaaaaaab30f0f7bd723fbb3de7803c7bd55678f5555555559bcf7878f7aabfbf76603cf1ef07bc78f3c78f783def555555555555555559e3de0f0f1e7bd555581eadeaaaaaaaaaaaaab3de007b7aaaacc079e3d55bd555555555555).1
private def s18 : State := .scan 142367841 277340160 71 3
private def z18 : Certificate := (decode 4096 0x3c7879ef3de780f3c7bc1ef0f61ef693fbb7aaaaaaaaaaaaaaaaaaaab13f766f79e3c3cf79e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de3d5555555555555555555555555555555555555555555555555555555555555555555555555789feecf79e03c3c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba5fdd9e3de0f79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f5555555555555555555555555555555c4feec0f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef555555555555555555555555555555560f1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaab3c78f783c7bc0f03cf7aaaaaaaaacf01e079ef5555555603dbd555555555555555555555555555555555b1fbb1f55).1
private def s19 : State := .scan 9538645347 18859130880 103 2
private def z19 : Certificate := (decode 4096 0x3cf078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf07fdd9ef3c078f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f3d555555555555555555555555555555555555555555555555555555555557c1feecf1ef07bc3c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba5fdd83de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac17f7607bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab39fdd9e3c7bc1e3de0781e7bcf1ef078f1e3de3cf7bd55555555555555555555556780f03cf79e3de0f1e3deaaaaaaaaaaaaaaaac003cf79e3de0f3d55555555556079e3c7bc3d55556f55555555555555555555555555555555).1
private def s20 : State := .scan 108338769 211722240 83 3
private def z20 : Certificate := (decode 4096 0xf3de7bcf01e78f783def555555555555555667eecc079ef3de780f3c7bc7aaaaaaaaaaaaaacc3c79ef3c079e3de0f7bd55555555555566f3de780f7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3cf55555555555555555555555555555555555633fbb3c7bc1e1e3cf1e3de0f79ef03c0f3de78f783cf5555555555555555555555555581e78f1ef07bcf781e079ef3c7bc3d555555555555555555555563cf1e3de0f1ef03d55559e1eadeaaaaaaaaaaaaaaaaaaaaaaaacf7803cf1eaaaaab301e78f783c3c79e3c7bc1ef3deaaaaaaaaaaab03cf1e3def55555563cf3d5555555555678f783c07bd56f55bd55555555555555555).1
private def s21 : State := .scan 7908730137 15667445760 151 2
private def z21 : Certificate := (decode 4096 0xf0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab94ff763cf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaace3fdd8f3c78f783cf3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef0f55555555555555555555555555555555555555555555555555c6feecf1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb5fdd80079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1ef5555555555555555555555555555555555555555556079e3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1ef078f1e3c3cf783c07bd55555555583de0f07aaaaaab3c3d5bd555555555555555555555555555555555).1
private def s22 : State := .scan 108338769 211722240 73 3
private def z22 : Certificate := (decode 4096 0x79ef3c07bc7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf91ff7678f783cfd55555555555e5fbb1e79ef3de780f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafb3fdd9e3de0f78f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbdfdd8f1e78f1ef078f781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf01e079ef3c7bc1e3c78f78f3de0f01e7bcf0f55555555555555555555555555555556001e7bcf1ef078f1e3de3cf783c07bd55555555555555555555555581e78f1ef078f1e3de3cf7bd5555555555555678f783c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab73f767d55).1
private def s23 : State := .scan 7258697523 14397112320 199 2
private def z23 : Certificate := (decode 4096 0x3cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaada3fdd807bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e0f555555555555555555555555555555555555555555555555555555555555a87fbb03cf0f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaef7f7678f783c78f1e1e7bc1e03cf79e03c783de78f0f1e3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc1e03cf79e03c783de78f0f1e3cf1ef55555555555555555555555555556781e03cf79e03c783de78f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaac1e03cf1e03c783de7bd55555555559e00787aaab0f6f55555555555555555555555555555555555).1
private def s24 : State := .scan 64449 122880 41 4
private def z24 : Certificate := (decode 4096 0x1e78f5559bcf1e3cf1e3de7aaaaae27f766f1e1e78f783de3c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f0787bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555688ffbb1e781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555567dfeec79e3c7bc1e780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f3d55555555555555555555555555555555555555555555555555555555555555555555dc7fbb3d7f55555555555555555557b7eec780f3c7bc1ef1e3cf7aaaaaaaaaaaaaafafdd9cfeaaaaaaab31eb3333c78f79e03cf1ef07bc78f3deaaaaaaaaaaaaaababf766f1e7879e3faaaad4fddafd55555663c7bc3f559bc7d555555).1
private def s25 : State := .scan 2384613 4669440 131 3
private def z25 : Certificate := (decode 4096 0x7bc1e1e3cf1e3de0f79ef03c0f3de78f783cf5555555555555555555555555581e78f1ef07bcf781e079ef3c7bc3d555555555555555555555560f1e3de0f79ef03c0f3de78f7aaaaaaaaaaaaaaaaaaab3c78f783c7bc0f55556787ab7aaaaaaaaaaaaaaaaab31ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaac79e3c7bc1ef3de1eaaaaaaaaaab078f783de7bdeaaaaaaaacc0f783de7bd5555559bd5555563c79e3c7bc1ef3def55555555560f1ef07bcf7aaaaaaaacc0f7bd559bd55558f078f7bd5556607bdeaacdeaab0f59bd555555555).1
private def s26 : State := .scan 2384613 4669440 113 3
private def z26 : Certificate := (decode 4096 0x7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bd55555555555555555555555555555555555555555555555586feecf1ef078f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe9fdd81e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e0f555555555555555555555555555555555793fbb078f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d55555555555555555555555555555559e3c7bc1e3de0781e7bcf1ef07bd555555555555556780f03cf79e3def5555555555580079ef3deaaaaab3d5555555555555555555555555980f0f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe9fdd98f783de3c79e3c7bc1ef3de0781e7bcf1ef078f5555555555555555555555555563c79e3c7bc1ef3de0781e7bcf1ef078f55555555555555555555555558f3c78f783de7bc0f03cf79e3de7aaaaaaaaaaaaaaaaaaaab078f783de7bc0f03cf79e3def5555555555555555555981ef07bcf781e079ef3deaaaaaaaaaaaaaaacc7bc1ef3de079eaaaaac781eaaacde07bd5558f555555555555555555567d5555).1
private def s27 : State := .scan 245615139 485621760 157 2
private def z27 : Certificate := (decode 4096 0x1e7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab05fdd8f1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f3d555555555555555555555555555555555555559cfeec07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab59fdd983de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafa7f7663de0f79ef03c0f3de78f783c78f1ef1e7bcf5555555555555555555555563c0f03cf79e3de0f1e3c7bc79ef55555555555555555555566f03c0f3de78f783c78f1ef1e7aaaaaaaaaaaaaaaaaaaab03c0f3de78f783c7aaaaaaaaaaab03c79e3de0f7aaaaaab379e3de0f555556787bd66f555555555555555555555).1
private def s28 : State := .scan 24325437213 48109240320 103 2
private def z28 : Certificate := (decode 4096 0x3de3de079e3c3c3d55555555555d13feecf79e03c1e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1ef555555555555555555555555555555555555555555555555555555555555555555651feecf1ef07879ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab35fdd81e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f555555555555555555555555555555555555555556cbfbb0f781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7bd555555555555555555555555555555555555555570bfbb3c78f783c7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaab3c0781e7bcf1ef078f1e3de3cf78f55555555555555555555556001e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaab03cf1e3de0f3d5555559ef555555555555555555555555555555555).1
private def s29 : State := .scan 18888519573 37406883840 157 2
private def z29 : Certificate := (decode 4096 0xf01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f5555555555555555555555555555555555555555555555555555555555555556e1feec3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae83fdd9e3c7bc1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f3d55555555555555555555555555555555555555555555aafeecf0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab65fdd80079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf1e3de0f1e3c7bc79ef0780f3de780f5555555555555555555555555678f783c78f1e1e7bc7aaaab07bdeab3cf6f55555555555555555555555555555555).1
private def s30 : State := .scan 2384613 4669440 89 3
private def z30 : Certificate := (decode 4096 0x1ef3de780f79e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1eff7678f783c7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c3d55555555555555555555555555555555555555555555555555555555555555555555731feec1fd5555555555555a5fbb30f3efd9bccf79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79ef555555555555555555555555555555555555555555555555555555555555555555fe7fbb301e79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac43fdd8f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad03fdd98f783de1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba5fdd87eaaaaaaaaaaaaacf79f555555).1
private def s31 : State := .scan 16427598957 32560005120 163 2
private def z31 : Certificate := (decode 4096 0x7bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf53fdd9e3c7bc1e1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781ef5555555555555555555555555555555555555555555555555555555601feecf1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabddfdd80f1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabcdfdd81e78f1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3cf555555555555555555555555555555555555555559e3de0f1e3c7879ef0780f3de780f1ef5555555555555555583de0f01e7bcf01eaaaaaaaaaaaaacf03c079ef3c07aaaaaaaaaaaac1e03cf5555555555555555555555555555555555555).1
private def s32 : State := .scan 188384427 373555200 229 2
private def z32 : Certificate := (decode 4096 0x1ef783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f55555555555555555555555555555555555555555555555555b6feecf0f078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab378078f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc0f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc78f78f3de0f01e7bcf01e3c1ef3c7878f555555555555555555555555563cf783c079ef3c078f07bcf1e1ef555555555555555555555558f0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaab3783c079ef3c078f07bcf1ef55555555555555555556001e7bcf01e3c1ef3deaaaaaaaaaaaaaaacc078f3c078f7aaaaaaacde780f1ef5555556783d555555555555555555555555).1
private def s33 : State := .scan 188384427 373555200 173 2
private def z33 : Certificate := (decode 4096 0x3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabccff7663de0f780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab48ff760f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafc3fdd9bdef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd0ff76079e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781ef5555555555555555555555555555555555555555555555555555555c07fbb03c783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7bd555555555555555555555555555555555555555555555555f6feecdf55555555555555).1
private def s34 : State := .scan 188384427 373555200 127 2
private def z34 : Certificate := (decode 4096 0x3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bc003cf783c0f783c3c78f1e00f1e7bc0f0781e1e01e03c79ef3de0f03c78f007bc03de003c7878f3de7878f07bc1e03c1e3c0f79ef0781ef00f78f3de0f0f00780079e3c3c03de787807bcf0f1e3cf03de003c7bc79e3c078f3de3cf1e078f1e03cf1e07878f3c001e00f07879e3de3c00781ef00f0f3c0f01e0f79e1e3c79ef3c7879ef1e3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555a69ffbb3c7bc1ef781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbeff763c7bc1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd2ff76079e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef007bd5555555555555555555555555555555555555685feecc7d55555555555).1
private def s35 : State := .scan 12020834133 23874846720 271 2
private def z35 : Certificate := (decode 4096 0x3cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc7bd55555555555555555555555555555555555555555555555555555555555555555555f47fbb00f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f07bd5555555555555555555555555555555555555555555555555555555555555555651feecf783c079e3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd5555555555555555555555555555555555555555555567801e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf0f555555555555555555555555555555555555807bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef3c780f1e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaaab1e0f1e1e78783de0f7aaaaaaaaaaaaab3c781e1e3d55559e0f6f55555555555555555555555555555555555).1
private def s36 : State := .scan 2384613 4669440 71 3
private def z36 : Certificate := (decode 4096 0x3c7bc78f3c78f783cf1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaea1ff76781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f0787bd5555555555555555555555555555555555555555555555555ff7fbb00f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadebfdd81e787879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabfcff7678f783c78f1e3faaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe1fdd9bc03cf1eaaaad6fdd982fd55cdfbb3cf01e78f783c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f3d555555555555555555555555555555555555555555555555555555555555555555555555765feec0f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f5555555555555555555555555555555555555555555555555555555555555555555555555555555ae7fbb0fd5555555555556d7eecc7d5555).1
private def s37 : State := .scan 159769071 317521920 313 2
private def z37 : Certificate := (decode 4096 0x1e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f7bd55555555555555555555555555555555555555555555555555555555555555555555556f1feecf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3def55555555555555555555555555555555555555555555555555555555555563c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bcf1e03c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e0f1e1e78783de0f78f3c7879ef3c0f0f3cf555555555555555555555555555559e3c0f0f07bc1ef1e78f0f3de781e1e7bd5555555555555555555555567803de0f78f3c7879ef3c0f7aaaaaaaaaaaaaaaaaac1e07bc79e3c3cf79e7aaaaaaaaaaaab07bc79e3cf55555555555555555555555555555555555).1
private def s38 : State := .scan 159769071 317521920 229 2
private def z38 : Certificate := (decode 4096 0xf3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555559f7fbb3c7bc07bd755feecc03deaaccbfdd98f1ef79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf3fdd8f78f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab6cff760f1e3cf1e7aaaaaaab2cff766f3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8cff7603de78f0f1e3deaaaaaaaabd4ff76603c078f07bcf1e1ef55555555555609feecdf555555555555555555555).1
private def s39 : State := .scan 159769071 317521920 193 2
private def z39 : Certificate := (decode 4096 0xf3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb57fdd9ef3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5e7fdd81e1e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f0f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555f63feec0f3df555555555).1
private def s40 : State := .scan 3264535197 6397132800 55 3
private def z40 : Certificate := (decode 4096 0x7bc7bde0f79ef03c0f555555555558cfeecf783c7bc1ef1e3cf1e3de0f79ef03d55555555555555555555fdfbb3c7879e3de780f3c7bc1ef0f7b0dfdd80f3deaabd5fdd9e3c7bc1e3de07bd55556780f55581ef55555555555555555555555555567bcf0078f783cf1e3de0f79ef03deaaaaaaaaaaad27f760f3c78f783de7bc0f7aaaaaaaaaaaaafc7f760f1e3de0f79ef03d55555555555678f1ef078f7bd567bcaaaaaaaaaaaaaaaaaacf1ef0780f3c78f783de7bdeaaaaaaaaaab078f1ef07bcf7bd5555555559e3c7bcf55555555601e3c7bc1ef3deaaaaaaaab3c7aaaac1e3d55bd555555555555555555555555555).1
private def s41 : State := .power 2079 3840 31 1 4
private def z41 : Certificate := (decode 4096 0x78f0f1e3deaaaba7dd9bc1e3def555598f1ef1e783c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c07bd555555555555555555555555555555555753fbb3c7879e01e78f783de3c79e3c7bc1ef3deaaaaaaaaaaaaaaaaaaaab1bf767bcf0078f783def555555678f7bd555555555555555560f1e1e78f79e03cf1ef07bc78f3cf555555555555555559ef3c01e3deaab7aaaaaaaaaaaab3c7879e3def55bd5555555559e078f0f3c7bcf01e78f783deaaaaaaaaaaab3de781eaaaaaaaaaaacf3d55583d6f555555555555663c78feaf9f766f1e3c78f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf003d55d63feec1e1ef1e3cf78f5555555628ffbb07bc79e3c03c783c78f78f078f1ef7aaaaaaaaaaaaaaaaad41ff767803c783c78f78f078f1ef7aaaaaaaaaaaaaaaaaaad81ff76781e0f3c781ef0078f078f1ef1e0f3d555555555555555555555563dfeecf03c781ef0078f078f1ef1e0f7aaaaaaaaaaaaaaaaaaaaaab3c781e0078f078f1ef1ef55555555555555800783c78f7bd5555555601e3c7bd5555560f3d555555555555555555555555555555555555555555555555555555555555555555555555555555aefeecde3c79e3c7bc1f7eaaaaaaaadc7f763f555555b3eecfaab).1
private def s42 : State := .scan 127636047 247503360 79 3
private def z42 : Certificate := (decode 4096 0x7879e3c7bc1ef3de07aaaaaaaaaaaabf1fdd980f78f1e78f1ef07bcf7bd55555555555555b0feecc3c079e3de0f78f1e79eaaaaaaaaaaaab5bf766f01e78f783de3c79e3c7bc1ef3def555555555555555555555637eecf7803cf1ef07bc78f7aaaaaaaaaaaaacc079e3de0f7bd55555583de3d55598f7bd55555555555555583c3cf1e03cf1ef07bc78f3c78f7bd555555555555555556d7eecf79e00f1ef07bd5555567aaaaaaaaaaaacc079e3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaab3de7803c7bd556f555555555598783de780f3c7bc7aaaaaaaaaab3de783d555559bcf7803deaaab37aaacf79e555555555).1
private def s43 : State := .scan 1748439 3344640 71 4
private def z43 : Certificate := (decode 4096 0x3cf1e1e783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaad87f767bcf0078f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaacf1ef07878f3deaaaac0f56f55555555555555555555560f1e1e78f3c7bc1ef1e3cf1e3de0f79ef03d555555555555555555555ddfbb3de7803c7bc1ef1e3cf7aaaaaaaaaab3c7bc3d5555555555555555678f0f3c7bcf03d55555bd555555559bc7d58f07879e3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaacf79e00f3d56f555555555556603cf1ef3c079e3de0f7aaaaaaaaaaaacf79e07aaaaaaaaacc3c1ef3c07bd5555559ef7aab379ef3deaab7aaaaaab07879e7b7aaaaab31ef55555).1
private def s44 : State := .scan 106654779 207367680 79 3
private def z44 : Certificate := (decode 4096 0x1e78f0f07bc1ef7aaaaada7f766f78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555a4feecf787bc78f3cf55555588feecc079e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaaac1ef07bdeaaaaacc7bc1ef1e3cf1e3def555555558f079eab7aaaaaaaaaaaaaaaaaaaaab07879e3c79e3c7bc1ef3def55555555555663fbb3de7803c7bc1ef1e3cf1e3def555555555555559e3de0f0f1e79eaaaab03cf7aaac1ef56f555555555555555555556603cf3de0f78f1e78f1ef07bdeaaaaaaaaaaaaaaf07f767bcf0078f783de3c79e7aaaaaaaaaaacf1ef07878f5559eaaaaaaaaaaaaaaaacc3c01e78f783de3c79e7aaaaaaaaaaaaab9bf767bcf0078f783def555555678f7bd55555555566f3de00f3c7bc1ef1e3d555555555555980f3c7bc1ef7aaaaaab07bd5663d555555559ef001e3deaab7aaaacc07bd555555555555).1
private def s45 : State := .scan 106654779 207367680 71 3
private def z45 : Certificate := (decode 4096 0x78f3c7879e7bd86feecf79e00f3c78f783de7bc0f5555555555557e3fbb3c7bc1e1e3cf1e3de0f79ef55555555555581e78f1ef07bdeaaaaaaaaac1e3c7bdeaaaab3c7aaaaaaaaaaaaaaaaaaaaaaaaab378f3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae3bfdd9e3c3cf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c787bd5555555555555555555555555555555555555555578bfbb3de7980f3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaab11fdd81ef1e3d55556c3fbb31ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaab1e3cf1e3de0f79ef03d555555555555583c78f783de7bdeaaaaaaaaacf1eaaaaaaaaaaaaaaaaaaaaaaaab1f55).1
private def s46 : State := .scan 6086316159 11843370240 61 3
private def z46 : Certificate := (decode 4096 0x1e1e7bcf79e03cf1ef07879ef5566bfbb0781eaaaf97f761e07bd555a2feecf1e3de0f1ef03d55559e1eacf555555555555555555555555555599fbb1e7879e3c3cf3defb7f767bcf00f1e3de0f79ef03c0f55555555555555a4feecf1ef07878f3c78f783de7bc0f55555555555555581e78f1ef07bcf781eaaaaaaaaaaaaac1e3c7bc1ef3de3d55555555559e3c7bc1e7b7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f0f3cf3de0781e7bcf1ef555555555555fcfeecf79e003de3c79e3c7bc1ef3de07bd55555555555555555b0feecf1ef07878f3c78f783de7bc7aaaaaaaaaaaaab1e0f1e3de0f79ef5555555559e3d555555555555555555555559e3c3cf1ef3c01e3de0f78f1e7bd55555555559e3de1eaaaaaaaaaab3de783d555555555555555).1
private def s47 : State := .scan 3862301751 7548852480 73 3
private def z47 : Certificate := (decode 4096 0x7bcf01e78f783de3c79e3c7bc1ef3cf7b0dfdd800f55aafeecf55555555555555555555555555595fbb0f3de7bcf01e78f783de3c1e3deaad37f7678f1ef078f781e07aaaaaaab3c07bd55580f6f55555555555555555555555555555f9fbb3c7879e3de780783de7bc0f03cf79e3deaaaaaaaaaaaaaab99fdd9e3de0f0f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaac0f3c78f783de7bc0f7aaaaaaaaaaaaaac1e3c7bc1ef3de07bd5555555555559e3c7bc1e3def559e7b7aaaaaaaaaaaaaaaaaaaaaaaab3de7803c7bc1e1e3cf1e3de0f79ef7aaaaaaaaaaaab03cf1e3de0f7bd55555555583c78f7bd5555679eaaaaaaaaaab3c7bc1e03cf7aaac7bd5558f555555555555555555555).1
private def s48 : State := .scan 64692243 127096320 151 3
private def z48 : Certificate := (decode 4096 0xf03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae97f760f781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab05fdd9e3c7bc1e3de0781e7bcf1ef078f1e3de3cf78f5555555555555555555555559e03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaac003cf79e3de0f1e3deaaaaaaaaaaaaac0f3c78f783cf5555556f55555555555555555555803de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1ef555555555555555555555555555555555555559cfeecf1e3de0f1ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaab3c0781e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaaaaab000f3de78f783cf5555555555581e78f1ef0f55555bd55555555555555555583c78f783c7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaab3c0781e7bcf1ef079eaaaaaaaaaaaaab000f3de78f783deaaaaaaaaaac0f3c78f7aaadeaaaaaaaaaaaaaaaab3c78f783c780f03cf7aaaaaaab01edeaaaab3c03dbd555bd555555555555).1
private def s49 : State := .scan 8215914861 16268328960 151 2
private def z49 : Certificate := (decode 4096 0x780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab48ff763cf3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f3d55555555555555555555555555555555555555555555555555555555555887fbb0f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781ef55555555555555555555555555555555555555555555555555555555fefeecf1e3de0f0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab65fdd9e03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab000f3de78f783c78f1ef1e7bc1e03cf79e03c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf1e3de0f1e3c7bc79ef0780f3de79eaaaaaaaaaaaaaaaaaaaaaab3c7bc1e3c78f0f3def55560f7ab3d55555555555555555555555555555555).1
private def s50 : State := .scan 6663301029 13218017280 199 2
private def z50 : Certificate := (decode 4096 0xf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb8ff7601e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01ef555555555555555555555555555555555555555555555555555555555555555847fbb03cf3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab40ff7678f783c78f1e1e7bc1e03cf79e03c783de78f0f1e3cf1e1e787bd555555555555555555555555555555555560f783c079ef3c078f07bcf1e1e3c79e3c3cf3d55555555555555555555555555555556781e03cf79e03c783de78f0f1e3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3c3deaaaaaaaaaaaaab3c00f07bcf7aaaaaac03def5556f55555555555555555555555555555555555).1
private def s51 : State := .scan 6663301029 13218017280 151 2
private def z51 : Certificate := (decode 4096 0x3c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e0f55555555555555555555555555555555555555555555555555555555555555555555555555555555557b8ffbb1ef078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab087fdd8f3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae3bfdd9e3c7bc1e1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03d55555555555555555555555555555555555555555555555555555555555555555555555555d27fbb3df555555555555).1
private def s52 : State := .scan 5110687197 10167705600 397 2
private def z52 : Certificate := (decode 4096 0x1e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f555555555555555555555555555555555555555555555555555555555555555555555555567803de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc79e3c0f79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf79e0781e1e78f03de00f1e0f1e3de3c1ef55555555555555555555555556781e3c0f7803c783c78f78f7aaaaaaaaaaaaaaaaaaaacf1e07801e3c1e3deaaaaaaaaaac003deab0f6f55555555555555555555555555555555555555).1
private def s53 : State := .scan 5110687197 10167705600 331 2
private def z53 : Certificate := (decode 4096 0x3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555775feec0f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555558d7fbb07bcf1e03cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555e17fbb1e0f1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c787d5555555555555555).1
private def s54 : State := .scan 64692243 127096320 79 3
private def z54 : Certificate := (decode 4096 0xf7bcf781e079ef3c7bc1e3c78f03de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabdc7fdd81e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab347fdd9e783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf87fdd83c079e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac3bfdd9e00feaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab79fdd8f66078f3deaaabd1fdd9878f3c7bc1ef1e3cf5555555555bdfbb378f3c7bc1f7eaaaaaab3bf767bc01e78f783deaaaaaaaaacc079e3de0f3f55555583d598f783df555555555555555555).1
private def s55 : State := .scan 1748439 3344640 37 4
private def z55 : Certificate := (decode 4096 0x3def66fbb33de0f79e3c7bcf55555555ee3feec79ef27f555557afbb3cf1ef1e7bcf3c78f783de7bc0f03d555555555555555f8feec3c1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaac87f7678f0f3c7bcf01e78f783de3c79e3c7bc1e03c0f5555578bfbb3c0781eaaaaab01edeaaaaaaaaaaaaaaaaaaaaaaaaaaacf79e00f1ef0787bcf781e07aaaaaaaaace7f760f783de7bc0f03d55555555555f4feec79e3c7bc1e3de3d556787ab3d555555555555555555678f783c079e3c7bc1ef3de07aaaaaaaaaaaaab1e78f1ef079edeaaaaaaaaaab03cf1e3de7aaaaaaac79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaac5f766f3c78f78f3c7f555555663c7dfb378f1faab1e7d55555555).1
private def s56 : State := .scan 54201609 107028480 211 3
private def z56 : Certificate := (decode 4096 0x3cf0f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f3d555555555555555555555555555555555555555555555555555555555557c1feecf1ef078f1e3c3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc3d55555555555555555555555555555555555555583de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f01e7bcf01e3c1ef3c7878f1e78f0f3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3c3c7aaaaaaaaaaaaaaacf003c1ef3c787bd555555555807bcf1ef55555583d5555555555555555555555555555555556079e3c7bc1e3c78f0f3de0f01e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef0780f3de780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaacf03c079ef3c078f07bcf1e1e3d555555555555555555555583c079e3c078f07bdeaaaaaaaaacf003deab7aaaaaaaaaaaaaaaaaaaaaaaaaacf1ef078f1e3c0f783c079ef3c07aaaaaaaaaaaaab3c0f01e7bcf0f555555555560f03d5555555583c0f01e7bcf3d55555555583c0f55555559e0f55bd555555555555555555).1
private def s57 : State := .scan 10786120191 21405696000 211 2
private def z57 : Certificate := (decode 4096 0x78f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab24ff76079e01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1ef555555555555555555555555555555555555555555555555555555555555555691feecf1ef078f1e3c3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3d55555555555555555555555555555555555555559e0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3d5555555555555555555555555555555555555560f01e78f01e3c1ef3c7878f1e78f0f3cf555555555555555555555559e00783de78f0f1e3cf1ef555555555555555807bcf1e1e3c7bd555555555560f79e3cf55555555555555555555555555555555555555).1
private def s58 : State := .scan 10460910537 20763525120 223 2
private def z58 : Certificate := (decode 4096 0xf3c7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1ef5555555555555555555555555555555555555555555555555555555555555555555555cc7fbb3c7bc1e3c78f0f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3cf5555555555555555555555555555555555555555555555556781e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c787bd555555555555555555555555555555555555555555560f01e78f01e3c1ef3c7878f1e78f0f3c3c1ef5555555555555555555555555559e00783de78f0f1e3cf1e1e79eaaaaaaaaaaaaaaaaaac03de78f0f1e3cf1e1e7bd555555555555555583de78f01eacf5555555555555555555555555555555555555).1
private def s59 : State := .scan 8834862267 17552670720 283 2
private def z59 : Certificate := (decode 4096 0x3c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f7bd5555555555555555555555555555555555555555555555555555555555555555555555fc7fbb0780f3c780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef007bd5555555555555555555555555555555555555555555555555555555559e00783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d55555555555555555555555555555555555555583de78f01e3cf1e1e78783de0f78f3c7879ef3c3d5555555555555555555555555563c1e3c3cf0f07bc1ef1e78f0f3deaaaaaaaaaaaaaaaaaaaab3c781e1e0f783de3cf1ef555555555555567803de0f78f555555560f03def5556f55555555555555555555555555555555555).1
private def s60 : State := .scan 8834862267 17552670720 199 2
private def z60 : Certificate := (decode 4096 0xf3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8c7fdd80f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c3d5555555555555555555555555555555555555555555555555555555555555555780ffbb03cf1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79ef55555555555555555555555555555555555555555555555555555555555555555555555555555cd7fbb3c7bc1e3c78f3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783def55555555555555555555555555555555555555555555555555555555555555555555555555555f27fbb078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf78f55555555555555555555555555555555555555555555555555555555555555555555555555e27fbb3df555555555555555555555).1
private def s61 : State := .scan 8509652613 16910499840 283 2
private def z61 : Certificate := (decode 4096 0x3de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1ef555555555555555555555555555555555555555555555555555555555555555555555555555559a7fbb0780f3de7801e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef007bd55555555555555555555555555555555555555555555555555583de78f01e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf555555555555555555555555555555558f078f0f3c3c1ef07bc79e3c3cf79e07879ef5555555555555555555555555555678f03c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaacf007bc1ef1e78f0f3de79eaaaaaaaaaaaaaaac1e07bc79e3c3cf7aaaaaaaaaab07bc7bd555555555555555555555555555555555555555).1
private def s62 : State := .scan 54201609 107028480 157 3
private def z62 : Certificate := (decode 4096 0xf3c78f783cf6787878f1e7878f3c3cf01e0f3d555555555555555555555933feec078f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf91ff76079e79e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad3bfdd9e3de0f1e3c79e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadb3fdd83c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8cff767cfeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c7bc1e78f0f078783c3c78f3c3c79e1e780f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8a7fdd9e3faaaaaaaaacf1e3de0f1e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555817fbb01e78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3def555555555555555555555555555555555555555555555555555555555555555555555555555555769feec17eaaaaaaacf00fd55607d5555555555555).1
private def s63 : State := .scan 8184442959 16268328960 317 2
private def z63 : Certificate := (decode 4096 0xf003c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f3d55555555555555555555555555555555555555555555555555555555555555583de78f01e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01ef555555555555555555555555555555555555555555558f078f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e078783de0f78f3c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaacf007bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaac1e07bc79e3c3cf79e07879ef55555555555555555583de3cf1e07bcf3d555bd55555555555555555555555555555555555).1
private def s64 : State := .scan 8184442959 16268328960 229 2
private def z64 : Certificate := (decode 4096 0xf1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf0f55555555555555555555555555555555555555555555555555555555650ffbb3c7bc1e3c78f0783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac4bfdd80f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f0787bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555a17fbb3c78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaef3fdd83c079e783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf93fdd9f5555555555555555555555).1
private def s65 : State := .scan 6883604343 13699645440 409 2
private def z65 : Certificate := (decode 4096 0xf783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0781ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef1e78f03de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79ef5555555555555555555555555555555555555555555555559ef3c0f03c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f5555555555555555555555555555555555559e078f03de00f1e0f1e3de3c1e3c7bc78f3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e07801e3c1e3c7bc783c78f78f1e7bd555555555555555555555556001e0f1e3de3c1e3c7bc78f5555555555555555558078f1ef1e0f1e3de3c7aaaaaaaaaaaaaaaab078f1ef00f3d555bd555555555555555555555555555555555555555555).1
private def s66 : State := .scan 6883604343 13699645440 313 2
private def z66 : Certificate := (decode 4096 0x1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1ef5555555555555555555555555555555555555555608ffbb3c0003c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1ef555555555555555555555555555555555555555555555555555d03feec01ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783cf55555555555555555555555555555555555555555555555555555bf7fbb07bcf1e079ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c3d55555555555555555555555555555555555555555555555555555555555568dfeec7879e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5aff7678f03de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafcbfdd9e1f555555555555555555555555).1
private def s67 : State := .scan 2079 3840 23 5
private def z67 : Certificate := (decode 4096 0x1ef78f3de78f1e1e7bc79ef55555583de3cf3d555567879eaac1eb7aaaaaaaaaaaaaebdd9998f7bec7eec79ef1e7bcf55555ebeecf79e3c780f591fbb3c3d58f555560f1eb7aacf7aaaaaaaaaaacdef3c7879ef078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab04ff767bcf01e0f03cf79e3de0f1e3c7bc3c3d57bcffbb3cf0f1e3cf0f1ef5555555555b33feec1e03cf5fd55555555555555555555555555592feecf1ef07bde78f1ef07bcf7803c3c1e1e3c79e1e3cf0f3c0783deaaaaaaaaaaaaaaaaaaaaaaaaaf69ff76079f3faaaaaaaaaaaaaaaab09fdd83faaaaaaaaaaaaaaaaaaab63f765faaccfc7d555).1
private def s68 : State := .scan 39501 76800 127 4
private def z68 : Certificate := (decode 4096 0x3c1ef07bc0f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef555555555555555555555555555555560f1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaab3c78f783c7bc0f03cf7aaaaaaaaacf01e07aaaaaac07b7aaaaaaaaaaaaaaaaaaaab31ef07bc78f3c78f783de7bc0f3d55555555555560f1ef07bcf781ef555555555556607bc1ef3de07aaaaaaaaab31ef07bcf5bd5555555558f078f783de7bc0f55555555555981ef07bcf7bd555555663de3d5555560f5663cdeaaaaaaaaaaab07bc1ef00f1e3de0f79ef03deaaaaaaaaaaaacf1e3de7aaaaaaac1e3d55bd5555555598f783de3c78f663d55bd56f55555555).1
private def s69 : State := .scan 4068603 7987200 157 3
private def z69 : Certificate := (decode 4096 0x78f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc0f783de7bc0f03cf79e3de0f1e3c7bc7bd5555555555555555555555555598f783de7bc0f03cf79e3de0f3d5555555555555559ef03c0f3de78f79eaaaaaaaaaaac0f03cf79e7aaaaaab03cf5555555555555555563c1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaab303de0f79ef03c0f3de78f783cf55555555555555555555663de0f79ef03c0f3de78f7bd5555555555559ef03c0f3de79eaaaaaaaaac0f03deaaac7aaaaaaaaaaaaab078f783c7bc0f03cf79ef55555555556780f03cf7aaaaaaab000f555bd55555555555981ef078f781e079ef5555555559e03c0f55555580f6f555555555598f783de7bc3d567aab3de55555555555).1
private def s70 : State := .scan 516712581 1022361600 163 2
private def z70 : Certificate := (decode 4096 0x3c1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3cf555555555555555555555555555555555555555555556abfbb1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f555555555555555555555555555555555555555562bfbb300781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1ef555555555555555555555555555555555555555555e2feecc7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c3d5555555555555555555555555555555567bc0f03cf79e3de0f1e3c7bc79ef0780f3de7bd5555555555555555555555555555560781e7bcf1ef078f1e3de3cf78f55555555555555555556078f3c7bc1e3c78f78f3def5555555555555566f3c7bc1e3c78f78f3deaaaaaaaaaaaaacf1ef01eb31ef555555555555555555555555).1
private def s71 : State := .scan 4068603 7987200 127 3
private def z71 : Certificate := (decode 4096 0x1e03c783de78f0f1e3cf1e1e78783de0f78f55555555555555555555555555555827fbb31ef07bc7bde78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac37f761faaaaaaaaac1ef07bc0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e7bd55555555555555555555555555555555555555555555566bfbb03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad97f7678f1ef078f781e079ef3c7bc1e3c78f78f3de0f01ef555555555555555555555555555559e03c0f3de78f783c78f1ef1e7bc1e0f5555555555555555555555555580079ef3c7bc1e3c78f78f3def5555555555555555556079e3c7bc1e3c7bd55555555678f7aaaaaaaaaaaaaaaaaaaaaaaaaaab31ef07bc7d5555555).1
private def s72 : State := .scan 39501 76800 103 4
private def z72 : Certificate := (decode 4096 0x79ef0079e3de0f7803cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef55555555555555555555555555555555555555555791feec1ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1ef555555555555555555555555555555555555555555555a87fbb3c78f783c79ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3cf5555555555555555555555555555555555555555555555dafeecf01e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae57f76001e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1ef5555555555555555555555555555555555555556079e3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaacf1ef078f1e3c3cf78f555560f78f5559e7b7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc03f5555559ef001e3de0f7879ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd5555555555555555555555555555555555555555fcfeec07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf67f7678f1ef078f781e079ef3c7bc1e3c78f78f3deaaaaaaaaaaaaaaaaaaaaaacf01e079ef3c7bc1e3c7bd555555555555555580079ef3c7bc1e7aaaaaaaaaaac0f3c78f787aaaaadeaaaaaaaaaaaaaaaaaaaaaaaaab3c7bc1ef00f1e3de0f79ef03c0f3de78f783cf555555555555555555555559e3c7bc1e3de0781eaaaaaaacf01ef555607bd555555555555560f1e3de0f1ef03deaaaab3c07aaacf55555555559e3c7bc7aaaaaaaaaaaaaaaaaab301f555555).1
private def s73 : State := .scan 402949701 791270400 127 3
private def z73 : Certificate := (decode 4096 0x78f783de01e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1dfdd879e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae37f7678f1ef078f781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c3d55555555555555555555555555555555555556780f03cf79e3de0f1e3c7bc79ef0780f3de780f55555555555555555555555555555555580079ef3c7bc1e3c78f78f3de0f01e7bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaac0f3c78f783c78f1ef1e7bc7aaaaaaaaaaaaaaacf1ef078f55555555555555555555555555555555678f783de01e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaca7f7678f1ef078f781e079ef3c7bc1e7aaaaaaaaaaaaaaab3c0781e7bcf1ef079eaaaaaaaaaaaaab000f3de78f7bd55555556079ef7aaaaaaaaaaaaaaaaaab078f1ef078f781e079ef3c7bc1ef5555555555555559e03c0f3de78f7bd55555555556001e7bcf7aaaaaac0f7aaaaaaaaaaaaaaab3c78f783c780f7aaab0f555678f59555555555555555555).1
private def s74 : State := .scan 41503819203 82292121600 163 2
private def z74 : Certificate := (decode 4096 0x79e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaab22ff7678f1ef0783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab70ff7678f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab10ff7601e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1ef5555555555555555555555555555555555555555555555555befeec0f3cf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabcdfdd9e3de0f1e3c7879ef0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaaaaac1ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaab3c0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaab0780f3c780f5555678f5555555555555555555555555555555555555555).1
private def s75 : State := .scan 312887421 615244800 157 3
private def z75 : Certificate := (decode 4096 0xf3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e787bd55555555555555555555555555555555555555555555556ebfbb3c78f783c7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f55555555555555555555555555555555556780f03cf79e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab000f3de78f783c78f1ef1e7bc1e0f5555555555555555555555581e78f1ef078f1e3de3cf7bd5555555555555678f783c7aaaaaaaaaaaaaaaaaaaaaaaaac1e3c7bc1e3de0781e7bcf1ef078f1e3de3cf783c079ef3cf555555555555555555555555555555559e03c0f3de78f783c78f1ef1e7bc1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaac003cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaac0f3c78f783c78f7aaaaaaaaacf1ef07aaaaaaaaaaaaaaaaaaaaaacf1e3de0f1e03c0f3de78f783cf5555555555555580079ef3c7bc1ef55555555556079e3deadeaaaaaaaaacf00079ef3c7bdeaaaaaaab03cf7bd55555556001ef5556f55555555555555).1
private def s76 : State := .scan 39736702467 78751334400 157 2
private def z76 : Certificate := (decode 4096 0xf1e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf555555555555555555555555555555555799feec0f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae93fdd9e3c7bc1e1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf3d555555555555555555555555555555555555555555555555555555defeecf03c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7bd55555555555555555555555555555555555555555555555555563bfbb01ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef55555555555555555555555555555555555555555555555561bfbb03cf1e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1ef078f1e3c3cf783c079ef3c07aaaaaaaaaaaaaaac1ef0780f3de787aaaaaaaaaaaacf03c079ef3c3d555555555583c0f5555555555555555555555555555555555555).1
private def s77 : State := .scan 32227404363 63985459200 211 2
private def z77 : Certificate := (decode 4096 0xf0f3c3c1ef07bc79e3c3cf79e07879ef55555555555555555555555555c17fbb03cf03de78f0f1e3cf1e1e78783de0f78f3c7879ef3c3d555555555555555555555555555555555629feecf1ef078f1e3cf3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae43fdd83de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e03cf1e03c783de78f0f1e3cf1e1e78783de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf003c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaac03de78f0f1e3cf1e1e7878f555555555555555555560f79e3c078f3c7879e7aaaaaaaaab1e3cf5555555555555555555555555555555555555555555).1
private def s78 : State := .scan 3120579 6144000 193 3
private def z78 : Certificate := (decode 4096 0xf3de0781e7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f03cf79e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaab03c79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaab379e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaab3c7bc07acc7bd55555555555555559ef03c0f3de78f783c78f1ef1e7bc1e0f5555555555555555555555581e3cf1ef078f1e3de3cf7aaaaaaaaaaaaaacde78f783c78f1ef1e7bdeaaaaaaaaaaaaab3c7bc07acc7bd5555555555555560781e3cf1ef078f1ef55555555566f3c7bc1e3c7bd55555555678f781ecc7aaaaaaaaaaab03c1e3de0f3d555555bd66f3c7bcf5555bd555555555).1
private def s79 : State := .scan 3120579 6144000 167 3
private def z79 : Certificate := (decode 4096 0x78f783c79ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaed7f76781e7bcf1ef078f1e3de3cf783c079ef3c078f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab55fdd80079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c3d55555555555555555555555555555555581e78f1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaab3c7bc1e3c78f0f3de3d555583de3d556787ab7aaaaaaaaaaaaaaaaaaaaaaaaaaaaab303de0f01e7bcf1ef078f1e3de3cf783c079ef3c078f0f555555555555555555555555555555555cafeecf0781e7bcf1ef078f1e3de3cf783c079ef3c078f0f55555555555555555555555555555555555d2feec003cf79e3de0f1e3c7bc79ef0780f3de780f55555555555555555555555555555581e78f1ef078f1e3de3cf783c079ef3c3d55555555555555555555555678f783c78f1e1e7bdeaaac1ef7aacf7bd555555555555555555555555555663de0f7d555555).1
private def s80 : State := .scan 508654377 1007616000 173 2
private def z80 : Certificate := (decode 4096 0x7bc79ef0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaabc0ff7663de0f7bde78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac37f767bc79ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3cf555555555555555555555555555555555555555555555566bfbb03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f1e78f783c78f1ef1e7bc1e0f55555555555555555559bcf1ef078f1e3de3cf783c079ef3c078f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1ef00f1e3de3cf7aaaaaaaacc0f1ef1ef55555663c7bc79ef0783d555555563cf783c1eaaaaaacf0f56f5555555555555555555555555555).1
private def s81 : State := .scan 396313533 786432000 229 2
private def z81 : Certificate := (decode 4096 0x3c3c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803d555555555555555555555555555555555555555555555555555555555555555b87fbb3c7bc03c7bc79ef0783d5555555555601feecc0f1ef1e7bc1e0f55555555555663c3c79ef1eaaaab378f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783def55555555555555555555555555555555555555563deb3783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef555555555555555555555555555555555555560f01e78f01e3c1ef3c7878f1e78f3d555555555555555555567801e0f79e3c3c78f7aaaaaaaaaaaab00f79e3c3c7aaaaaaaaac1ef3cf55555555555555555555555555555555).1
private def s82 : State := .scan 396313533 786432000 163 2
private def z82 : Certificate := (decode 4096 0x783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555608ffbb3c78f783def1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae73fdd9ef78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafd3fdd81e078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf8ff76078780f3de780f5555555555847fbb37d5555555555555555).1
private def s83 : State := .scan 3120579 6144000 127 3
private def z83 : Certificate := (decode 4096 0x1e78f783de3cbf55555555583de0f78f1e78f1ef078f1e1e3c79e3c3cf0f07bd55555555555555555ba7fbb3c3c1ef3c7878f1e78f0f3c3c1ef5555555555555555555555d27fbb0079ef3c078f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaaaaaaaaaaada3fdd81e7879ef0780f3de780f1e0f79e3c3c78f3c7879ef555555555555555555555555555555557c1feecf1ef078f1e3c3cf783c079ef3c078f07bcf1e1e3d555555555555555555555555583de0f01e7bcf01e3c1ef3c7878f5555555555555555555555559e0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaac1e03cf1e03c783de7bd55555555559e00783def5555580f55bd555555555555555555555555555555555555555555555555555663de0f78f1e3de0f01e7bcf01e3c1ef3c7878f55555555555555555555555e87fbb30fd559f5555555555).1
private def s84 : State := .scan 321419637 638976000 331 2
private def z84 : Certificate := (decode 4096 0x1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03d55555555555555555555555555555555555555555555555555555555555555555555555555601ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef3c780f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3def55555555555555555555555555555555555555555555555555563c79e3c0f0f07bc1ef1e78f0f3de781e1e7879e3c0f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf007bc1ef1e78f0f3de781e1e7879e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaac1e07bc79e3c3cf79e07879e1e78f3d555555555555555555555560f78f3c781ef3c0f7aaaaaacf1e07bd55559e3d55555555555555555555555555555555555).1
private def s85 : State := .scan 321419637 638976000 271 2
private def z85 : Certificate := (decode 4096 0x1e3de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555957fbb1e1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaecbfdd9ef78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557c5feec1e03cf3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03d55555555555555555555555555555555555555555555555555555555555555555555555555555557e9feecf01f555555555555555).1
private def s86 : State := .scan 321419637 638976000 199 2
private def z86 : Certificate := (decode 4096 0x7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f03de0f0f1e3c7803c79ef03c1e078780780f1e7bcf783c0f1e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf5dff7607bcf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabfe7fdd81e7bdef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef07bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555aa3feecf1ef078f1e3df555555555555555555).1
private def s87 : State := .scan 3120579 6144000 103 3
private def z87 : Certificate := (decode 4096 0x3de3c7bc1ef78783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bc003cf783c0f783c3c78f1e00f1e7bc0f0781e1e01e03c79ef3de0f03c78f007bc03de003c7878f3de7878f07bc1e03c1e3c0f79ef0781ef00f78f3de0f0f00780079e3c3c03de787807bcf0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac88ffdd9e7eaaaaaaab49fdd9ef0f78f1e78f1ef07bcf781e079e783de0f78f55555557a5feecf1ef078f1e3c078f07bcf1e1e3c79e3c3cf0f1eaaaaaaaaaaaaaaaaaaaaaaafe3fdd879e03c783de78f0f1e3cf1e1e7878f55555555555555555555555557b1feecf1e7bcf01e3c1ef3c7878f1e78f0f3c3deaaaaaaaaaaaaaaaaaaaaaaaaaafa3fdd83c079e3c078f07bcf1e1e3c79e3cf555555555555555555559e00783de78f0f1e3cf1ef555555555555555807bcf1e1e3c79e3deaaaaaaaaaaaaac1ef3c780f56f5555555555555555555555555555555555555555555555555555555623fbb301f555555).1
private def s88 : State := .scan 2883573 5683200 193 3
private def z88 : Certificate := (decode 4096 0x1e7bde7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab75fdd81e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd55555555555555555555555555555559e3de01e3deaaacc78f1ef1e7bc1e03deaaaaaaaaac79ef0783d5555559e0783d55556f555555555555555555555559ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f3de78f783c78f1ef1e7bc1e03cf79e03c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1ef00f1ef555663c78f78f3de0f07aaaaaaaac79ef1eaab3c3d5bd55555555555555555555581e079ef3c7bc1e3c78f78f3de0f01e7bcf0f5555555555555555555555559e3de03d663c78f78f3def55560f7bd567bcaaaaaaaaaaaaaaaaaac0f3de78f781ecc78f3d5555555559e3d55555555555).1
private def s89 : State := .scan 2883573 5683200 167 3
private def z89 : Certificate := (decode 4096 0x1e3de0f0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaadc3fdd9e3cf783c079ef3c078f07bcf1ef555555555555555555555621feec03c78f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaab7dfdd81e79e3de0f1e3c7bc79ef0780f3de780f1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaabcdfdd9e3de0f1e3c7879ef0780f3de787aaaaaaaaaaaaab07bc1e03cf79e7aaaaaaaaaaacf03c079ef3cf55555555560f03d5555555555555555555555555555555555981ef079e3cf783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaaaad83fdd9e3c7bc79ef0780f3de780f1e0f79ef55555555555555555555555701feec0078f1e3de3cf783c079ef3c078f0f555555555555555555555555563bfbb03cf1e3de0f1e3c7bc79ef0780f3de780f5555555555555555555555555678f783c78f1e1e7bc1e03cf79ef55555555555583de0f01ef555555559e0780f7aaaaaab0f55555555555555555555555555555663de0f7d555555).1
private def s90 : State := .scan 470022399 932044800 199 2
private def z90 : Certificate := (decode 4096 0xf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab30ff7607bc7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab40ff76079ef7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadb7f7678f78078f1ef1e7bdeaaaaaaaacc0f1ef1e7bdeaaaaaab31e3de3cf783c079ef3c078f07bcf1e1e3d55555555555555555555555558f3de0f01e7bcf01e3c1ef3c7878f5555555555555555555555559e0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaac1e03cf1e03c7bd5555559e0f55555555555555555555555555555555).1
private def s91 : State := .scan 452720961 897945600 199 2
private def z91 : Certificate := (decode 4096 0x1e3cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaada3fdd81e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e0f555555555555555555555555555555555555555555555555555555555555a87fbb03cf78f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbdfdd9e3de01e3c7bc79ef1eaaaaaaaaacc0f1ef1e7bdeaaaaaab31e1e3cf7aaab378f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e7bc1e03cf79e03c783de78f0f1e3cf1ef55555555555555555555555555556781e03cf79e03c783de78f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaac1e03cf79e00787aaab0f6f55555555555555555555555555555555555).1
private def s92 : State := .scan 2883573 5683200 131 3
private def z92 : Certificate := (decode 4096 0xf78f1e78f1ef07bcf781e079e79e3c3cf0f7aaaaaaaacf3fdd9e3de0f1e3c783cf79e03c783de78f0f1e3cf1ef5555555555555555555555751feec00f3de780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaaaaaab48ff7678780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaafc3fdd83c079e3c078f07bcf1e1ef555555555555559e00783de7bd55555601ef3deaaaac1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab61fdd98f783de3c79e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c07bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555568dfeecf1e3de0f780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3def55555555555555555555555555555555555555555555555555555555555555555555555bc7fbb3efd55555555558f3cc1e3d5759feecc7bc1ef03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1ef55555555555555555555555555555555555555555555555555555555555555555791feecf3f5555555559f555555555).1
private def s93 : State := .scan 366213771 727449600 277 2
private def z93 : Certificate := (decode 4096 0x1ef79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad63fdd9ef3cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe8ff760f01e78f01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f3d555555555555555555555555555555555555555555555555567801e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bcf1e03c79e3c3cf0f07bc1ef1e78f7aaaaaaaaaaaaaaaaaaaaac78f3c781e1e0f783def55555555567803deaab0f55555555555555555555555555555555555).1
private def s94 : State := .scan 366213771 727449600 199 2
private def z94 : Certificate := (decode 4096 0x3c78f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc78f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555790ffbb03de1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab76ff76079ef3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf0f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556a5feecf1ef078f1e3de03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f7bd55555555555555555555555555555555555555555555555555555555555555555555556f1feec7d5555555555555555555).1
private def s95 : State := .scan 366213771 727449600 163 2
private def z95 : Certificate := (decode 4096 0x1ef3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f01e3cf79ef0781e3c7803de01ef001e3c3c79ef3c3c783de0f01e0f1e07bcf783c0f7807bc79ef0787803c003cf1e1e01ef3c3c03de7878f1e781ef001e3de3cf1e03c79ef1e78f03c78f01e78f03c3c79e000f007bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556c67feecf1e3de0f79e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef0787bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555768ffbb3df555555555).1
private def s96 : State := .scan 297008019 591052800 421 2
private def z96 : Certificate := (decode 4096 0x7bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f0787bd555555555555555555555555555555555555555555555555555555555555555555555555555560f78f3c781ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf03c0f0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f1e07bc01e3c1e3c7bc783c78f78f1e7bc0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e0078f078f1ef1e0f1e3de3c7bd55555555555555555555556001e0f1e3de3c1e7aaaaaaaaaaaab00f1e3de3c1e7aaaaaaaaaaac1e3c7bc3dbd555555555555555555555555555555555555555).1
private def s97 : State := .scan 297008019 591052800 337 2
private def z97 : Certificate := (decode 4096 0xf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab2eff760f79e3c1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad6bfdd8f1e78f00f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555625feecf007bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555583df555555555555555555555).1
private def s98 : State := .scan 297008019 591052800 283 2
private def z98 : Certificate := (decode 4096 0x1e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555694ffbb0780f3c3c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555790ffbb3c00f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c07bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557bdfeec7d5555555555555).1
private def s99 : State := .scan 297008019 591052800 229 2
private def z99 : Certificate := (decode 4096 0xf1e1e7879e03cf1ef3c7bc783c00f1e7bc003cf783c0f783c3c78f1e00f1e7bc0f0781e1e01e03c79ef3de0f03c78f007bc03de003c7878f3de7878f07bc1e03c1e3c0f79ef0781ef00f78f3de0f0f00780079e3c3c03de787807bcf0f1e3cf03de003c7bc79e3c078f3de3cf1e07bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555885ffbb3c7bc1e3c78f79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555af3feec79e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555d33feecf7d5555555555555).1
private def s100 : State := .scan 227802267 454656000 1213 2
private def z100 : Certificate := (decode 4096 0x78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79ef5555555555555555555555555555555555555555555555555555555555555555555555678f1ef00783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bd5555555555555555555555555555555555555555555555555555555555555800f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef555555555555555555555555555555555555555555555555555555555560f0078f1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03d55555555555555555555555555555555555555555555555678f78f3c781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc78f55555555555555555555555555555555555555556781e1e0000f1e3c3c01e0f01e7bcf1e1e7bc7bd5555555555555555555555555555555555600001e3c787803c1e03cf79e3c3cf78f55555555555555555555555555555555580003c78f000783c079ef7aaaaaaaaaaaab00783cf55555555555555555555555555555555555555555555555555).1
private def s101 : State := .scan 227802267 454656000 1123 2
private def z101 : Certificate := (decode 4096 0x1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f0f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555558001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab001e078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e07bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555560f0078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c7801e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3cf555555555555555555555555555555555555555555555555555555555555555555555555555607d5555555555555555555555).1
private def s102 : State := .scan 227802267 454656000 1069 2
private def z102 : Certificate := (decode 4096 0x79ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c787bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556003de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e7bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555678f1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e3c078f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac7d5555555555555).1
private def s103 : State := .scan 227802267 454656000 1009 2
private def z103 : Certificate := (decode 4096 0x1e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1ef07bc03de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555560f03de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef1f555555555555555).1
private def s104 : State := .scan 227802267 454656000 919 2
private def z104 : Certificate := (decode 4096 0x3cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacbdff760f0f3c78f01e78f1e03c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555607d5555555555555555555555).1
private def s105 : State := .scan 227802267 454656000 877 2
private def z105 : Certificate := (decode 4096 0xf78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac20ffdd9e783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab303ff767800f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacfdff76787d5555555555).1
private def s106 : State := .scan 227802267 454656000 823 2
private def z106 : Certificate := (decode 4096 0x1ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bc003cf783cf555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556f87feecf00f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1c3ff760f01e79e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bc003d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555bc1ffbb3c07d5555555555555).1
private def s107 : State := .scan 227802267 454656000 739 2
private def z107 : Certificate := (decode 4096 0x3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab553ff76783c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaada4ffdd803de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555d89ffbb3c3cf00f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f03de1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae98ffdd83c0f783df555555555555555555555).1
private def s108 : State := .scan 2883573 5683200 79 3
private def z108 : Certificate := (decode 4096 0xf0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3cf1e3c01e3cf781e0f03c3c03deaaaaaaaaaaaaaaaaaaaaaaaaac5affdd80f000f3de0f03de0f0f1e3c7803c79ef03c1e0787bd55555555555555555555555555555555555555557057feecf1e0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de07bd55555555555555555555555555555555555555555555555555555555556e17feec1e0f3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3c01e3cf78f555555555555555555555555555555555555555555555555555555555555555555555555555555939ffbb0787801e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bc003cf783c0f783c3c78f1e03d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555969ffbb07f55555555555555555555555555555555555555555555555555555555555555557edfeecf1e079ef3c078f07bcf1e1e3c79e3c3cf0f07bd555555555555555555555555555555791feecc3cf03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7bd55555555555555555555555555555555555555555555cafeecde0781e7dfaaaaaaaf17f767bc78f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3c7879e1ef555555817fbb3c00f1e3cf1e1e7bd555555555659feec1e1e3c79e3cf555555555c67fbb07bcf1e03c7bd5558f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba9fdd980f3de3cf78f3de0f0f00780079e3c3c03de787807bcf0f1e3cf03de003c7bc79e3c078f3de3cf1e078f1e03cf1e07878f3c001e00f07879e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab641ffdd87eaaab11fdd9f5555555555555).1
private def s109 : State := .scan 39501 76800 73 4
private def z109 : Certificate := (decode 4096 0xf3c7879ef3deaaaaaaaab303fd583c7879ef7aaaaaab33c7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8dfdd9879e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf0f3c3c1ef07bd555555555785feecf00f1e3cf1e1e78783deaaaaaaaaaaaaadb3fdd80f1e3cf1e1e7878f5555555555555799feec1ef3c780f1e78f0f3cf55555555563c79e3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaada7f767bfaaaaaacf1e1e7bdef07bc78f3c78f783cf03c3cf3d55555562dfeecf1e78f0f3de781e1e79eaaaaaaaaaaaaaae6bfdd817f555555555555555555783fbb3de7803c7bc1ef27f5555555678f783de0feaaaaaaaaaaaaaaaab30f3de079e3de0f7878f3c7879ef3c0f0f3cf5555555555555557d5feecbf55555555555737eecf79e01faaaaaab37d5555555).1
private def s110 : State := .scan 199124541 392678400 193 3
private def z110 : Certificate := (decode 4096 0x1e78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c3d555555555555555555555555555555555555555555555555555555fefeec07bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadb7f76079e3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3cf555555555555555555555555555555555555555555559e3de0f1e3c7879ef0780f3de780f1e0f7bd555555555555555555560f783c079ef3c078f0f555555555555555559ef0780f3c7bd5bd5555555555555555555555555555559e00f1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc3d5555555555555555555555555555555555555555555555555a6feec0f3c78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1ef5555555555555555555555555555555555555555678f783c78f1e1e7bc1e03cf79e03c7bd555555555555555560f783c079ef3c07aaaaaaaaaaaaab3de0f03d5555555555555555555555555580079e3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c787bd5555555555555555555555555555555555678f783c78f1e1e7bc1e03cf79e7aaaaaaaaaaaab07bc1e03cf79ef555555555567bc3d55555555555555555556079e3c7bc1e3c78f0f3de3d555583de3d556f555555555555678f783c7bd5555555555555555).1
private def s111 : State := .scan 32457300183 64399257600 193 2
private def z111 : Certificate := (decode 4096 0x3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d5555555555555555555555555555555555c67fbb3c0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d55555555555555555555555555555555555555629feec03de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae63fdd81e79e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c3d5555555555555555555555555555555555555555555555555c87fbb3c7bc1e3c78f0f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc1e03cf79e03c783de78f0f1e3cf1e1e78783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3de0f01e78f01e3c1ef3c7878f1ef555555555555555559e00783de78f0f7aaaaaaaaab00f79e3c3deaaaaaaab07bcf5555555555555555555555555555555555555555).1
private def s112 : State := .scan 31262552937 62043187200 193 2
private def z112 : Certificate := (decode 4096 0xf0f3c3c1ef07bc79e3c3cf79e07879e1e78f3d555555555555555555555555555555705feecf3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d55555555555555555555555555555556d9feec01e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae93fdd81e780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc8ff7678f783c78f1e1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c787bd555555555555555555555555555555555555555555555560f783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3de0f01e7bcf003c1ef3c7878f1e78f7aaaaaaaaaaaaaaac03de78f0f1e3deaaaaaaaaaab07bcf1e0f6f55555555555555555555555555555555555555555555).1
private def s113 : State := .scan 199124541 392678400 103 3
private def z113 : Certificate := (decode 4096 0xf7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef3d555555555555555555555555555555555555555555555555555586feecf79e00f3c78f783de7bc0f03cf79e3de0f1e3c783cf0f07bc1ef1e78f0f3de781e1e7bd5555555555555555555555555a17fbb0f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaab3cff767bc1e03cf0f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf3d55555555555555555555555555555555555689feecf003c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00f79e3c3c78f3c7879e1e0f783de3cf1ef555555555555555555555555555560f79e3c078f3c7879e1e0f783de3d5555555555555555563c79e3c0f0f07bc1ef5555555559e00f7aaac1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf1fdd9e3de0f781e78f1ef07dfaaaaaaaaac1e3c7bc1e7eaaaaaaacf1e3de0f7d5555555555555555555555).1
private def s114 : State := .scan 2646567 5222400 211 3
private def z114 : Certificate := (decode 4096 0x3c0f1e3de0f1e3c7bc79ef1eaaaaaaaaaaaaabcdfdd9bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bd55555555555555555555555555555555555555555555555678f78078f7aaab31e3c7bc79ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaaaac79ef0780f3de780f1e0f79ef55555555555555555556781e03cf79e03c783def5555555555555555583c079e3c3d55679eaaaaaaaaaaaaaaaaaaaaaaaaaaac0f078f783c78f1ef1e7bdeaaaaaaaaaaaaab3c7bc1e3d55555559bcf1ef01eb31e3c7bc79ef0780f3de780f1ef5555555555555555583de0f01e7bcf01eaaaaaaaaaaaaacf03c079ef3c3d555555555583c0f55555555555555555559e3de0f31e3c781ef1eaab3cf6f55560f3dbd56f55555555555555555).1
private def s115 : State := .scan 510787431 1013145600 211 2
private def z115 : Certificate := (decode 4096 0xf7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf43fdd81e0f1ef1e7bc1e0f55555555555807fbb379e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf0f5555555555555555555555555555555555555555555555555555555befeecf1ef00f1e3de3cf7aaaaaaaacc0f7aacc78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e7bc1e03cf79e03c783de78f0f1e3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaacf03c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3deaaaaaaaaaaab3c00f0f555603d56f55555555555555555555555555555555).1
private def s116 : State := .scan 2646567 5222400 193 3
private def z116 : Certificate := (decode 4096 0x1e7bde7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab18ff7603f555567bc0f7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d55555555555555555555555555555555555555555555555555555555d07fbb03c3c78f1ef1e7bc7aaaaaaaaaaf77f766f0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1ef5555555555555555555555555555555555555555555555555555573bfbb3c7bc03c78f78f7aaaaaaacc0f7aacc78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaac79ef0780f3de780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaacf03c079ef3c078f07bcf1e1e3d555555555555555555555583c079e3c078f07bdeaaaaaaaaacf01ef555555555555555555555555555555555607d5555).1
private def s117 : State := .scan 431390421 856473600 241 2
private def z117 : Certificate := (decode 4096 0x3c1e1ecc7879ef7aae43fdd9bcf3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f3d55555555555555555555555555555555555555555555555555555555555887fbb1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf55555555555555555555555555555555555555555555555555555567bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e03cf1e03c783de78f0f1e3cf1e1e78783de0f78f555555555555555555555555555555567801e0f79e3c3c78f3c7879e1e0f783deaaaaaaaaaaaaaaaaaaaaaaaaac03de78f0f1e3cf1e1e78783deaaaaaaaaaaaaaaaaaaaab07bcf1e03c79e3c3cf7aaaaaaaaac78f3d55555555555555555555555555555555555).1
private def s118 : State := .scan 431390421 856473600 193 2
private def z118 : Certificate := (decode 4096 0xf7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555574dfeecf7bde3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab6aff7607bc7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab7cff76079ef783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf93fdd9e3df555555555555).1
private def s119 : State := .scan 415511019 825139200 237 2
private def z119 : Certificate := (decode 4096 0xf783c78f1ef780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae23fdd8f0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f5555555555555555555555555555555555555555555555555555555555555556e1feec7b3783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3de7801e0f79e3c3c78f3c7879e1e0f783de3cf1e1ef55555555555555555555555555555555807bcf1e1e3c79e3c3cf0f07bc1ef1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaab07bcf1e03c79e3c3cf0f07bd55555555555558f1e78f03cf55bd5555555555555555555555555555555555555555).1
private def s120 : State := .scan 415511019 825139200 193 2
private def z120 : Certificate := (decode 4096 0x1e3de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae01ff767bde1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab76ff7607bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783cf55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555c57fbb03cf79e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabacff7679f55555555555).1
private def s121 : State := .scan 2646567 5222400 157 3
private def z121 : Certificate := (decode 4096 0xf1ef1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f03de0f0f1e3c7803c79ef03c1e078780780f1e7bcf783c0f1e3c01ef00f7800f1e1ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555cfbfeecf1e3de0fbf5555555558f3c78f783cfd555555583c7bc1ef3de03fd9feec0f3c1e3c1ef3deaaaaaaae13fdd9e3de0f1e3c7879ef0780f3de780f55555555555555583de0f01e7bcf01eaaaaaaaaaaaaacf03c079ef3c3d555555555583c079e3deadeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab303de0f79ef003de7bd555ca7fbb03cf0f3de780f1e1eaaaaaaaaaada3fdd9e3de0f1e3c7879ef0780f3de787aaaaaaaaaaaaab07bc1e03cf79e1eaaaaaaaaaaab3c0f01e7bcf3d55555555583c0f55555555555555555555555555555555598f783df555555555).1
private def s122 : State := .scan 336114009 668467200 337 2
private def z122 : Certificate := (decode 4096 0x1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3cff760f79e3c078f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c7bd5555555555555555555555555555555555555555555555555555555555555555555555563c79e3c0f0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf007bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1ef55555555555555555555555555555555555555555583de3cf1e07bcf03c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaaaaaacf1e07879e1e78f03de00f7aaaaaaaaaaaaaaaaaaaacf03c0f0f3c781ef1eaaaaaaaaaacf03c783d55556f55555555555555555555555555555555555555555).1
private def s123 : State := .scan 336114009 668467200 277 2
private def z123 : Certificate := (decode 4096 0x1ef3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e0f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555558f7fbb3de1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557edfeec1e03cf07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb2ff767803c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555817fbb1f555555555555555).1
private def s124 : State := .scan 336114009 668467200 211 2
private def z124 : Certificate := (decode 4096 0x3c01ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bc003cf783c0f783c3c78f1e00f1e7bc0f0781e1e01e03c79ef3de0f03c78f007bc03de003c7878f3de7878f07bc1e03c1e3c0f79ef0781ef00f78f3de0f0f00780079e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab6c3ff76079ef03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab717fdd9e3de0f1e3c7bcf7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555a03feec7d5555555555555555).1
private def s125 : State := .scan 2646567 5222400 113 3
private def z125 : Certificate := (decode 4096 0x1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d555555555555555555555555555555555555559afeecc07bde0f787bcf0f1e3cf03de003c7bc79e3c078f3de3cf1e078f1e03cf3d55555555555555555555555555555555555555555555572c3ffbb3de003cf783c0f783c3c78f1e00f1e7bc0f0781e1e01e03c79ef3de0f03c78f007bc03de003c7878f3de7878f07bc1e03c1e3c0f79ef0781ef00f78f3de0f0f00780079e3c3c03de787807bcf0f1e3cf03de003c7bc79e3c078f3de3cf1e078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc2bff7603f555555558cfeec78f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de7800f7aaf33fdd81e1ef555619feec1ef3cf5555555555555555555555555555555555555555555555d4feecc7bc1ef1f55555555555).1
private def s126 : State := .scan 272596401 543129600 619 2
private def z126 : Certificate := (decode 4096 0x783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab001ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef55555555555555555555555555555555555555555555555555555555583de78f1e03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac03c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e00f0f07878f1e7878f3c3cf01e0f03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07803c3c78f3c3c79e1e780f079eaaaaaaaaaaaaaaaaaaaaaab078781e7878f3c3cf01e3d5555555555555560f0f1e7879e0f555555555559e03cf0f3c3d555555583c3d556f55555555555555555555555555555555555).1
private def s127 : State := .scan 272596401 543129600 541 2
private def z127 : Certificate := (decode 4096 0x3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac03c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555560f1e3de01e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c7bc783de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf7d5555555555555555555).1
private def s128 : State := .scan 272596401 543129600 487 2
private def z128 : Certificate := (decode 4096 0x783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade1ff76780f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaada1ff7678f03c0f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555720ffbb007d5555555555555).1
private def s129 : State := .scan 272596401 543129600 421 2
private def z129 : Certificate := (decode 4096 0xf07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafe9ff760f78f3c7803c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadb1ff7679e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8c7fdd9e0787d5555555555555555).1
private def s130 : State := .scan 272596401 543129600 367 2
private def z130 : Certificate := (decode 4096 0x79e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab4b7fdd8f1e78f03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555f0bfeecf03c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae39ff760f7d5555555555555).1
private def s131 : State := .scan 272596401 543129600 331 2
private def z131 : Certificate := (decode 4096 0x78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bc003cf783c0f783c3c78f1e00f1e7bc0f0781e1e01e03c79ef3de0f03c78f007bc03de003c7878f3de7878f07bc1e03c1e3c0f79ef0781ef00f78f3de0f0f0078f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556427feec079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3c01e3cf781e0f03c3c03c078f3de7bc1e078f1e00f7807bc0078f0f1e7bcf0f1e0f783c0783c781ef3de0f03de01ef1e7bc1e1e00f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555ad1ffbb07bcf1e1f555555555).1
private def s132 : State := .scan 2409561 4761600 229 3
private def z132 : Certificate := (decode 4096 0x79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf3d555555555555555555555555555555555555555555555555563cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3c3c78f3c7879e1e3d55555555555555555555555559e00783de78f0f1e3cf1e1e7bd55555555555555555601ef3c7878f1e78f3d555555555555560f79e3c07ab7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1ef00f5663c78f03de0f01e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f01e7bcf01e3c1ef3c7878f1ef55555555555555555555555560f01e78f01e3c1ef3deaaaaaaaaaacf003c3d55587b7aaaaaaaaaaaaaaaaac1e0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f7bd5555555559e007bd56f555555555555559e0780f3c780f1e1eaaaaaaab3c07bd55555555555583c079ef555555555555555555555).1
private def s133 : State := .scan 508417371 1009459200 229 2
private def z133 : Certificate := (decode 4096 0x1e3de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab54ff7678f783c78f1ef3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad43fdd8f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f3d55555555555555555555555555555555555555555555555555555555556781e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf5555555555555555555555555555555555555555555555555555583c079e3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c00f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaac03de78f0f1e3cf1e1e78783de0f7aaaaaaaaaaaaaaaaaaaaaaaac1ef3c780f1e78f0f3cf55555555563c79e3cf55555555555555555555555555555555555555555).1
private def s134 : State := .scan 479502639 952320000 271 2
private def z134 : Certificate := (decode 4096 0xf1e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3def55555555555555555555555555555555555555555555555555555555555555555556d1feec780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f07bd55555555555555555555555555555555555555555555555555555555555555555691feecf0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf0ff760f01e78f01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef5555555555555555555555555555555555555555555559e00783de78f0f1e3cf1e1e78783de0f78f3c7879ef3cf55555555555555555555555555555555555807bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef3c780f1e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaaab1e3cf1e1e78f5555555555555555555555555555555555).1
private def s135 : State := .scan 465045273 923750400 277 2
private def z135 : Certificate := (decode 4096 0xf3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae63fdd9e1e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3def55555555555555555555555555555555555555555555555555555555555555555556d1feec1e03cf1e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf003c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef5555555555555555555555555555555555555555601ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07bd5555555555555555555555555555555555560f79e3c078f3c7879e1e0f783de3cf1ef5555555555555555555558f1e78f03c3c1ef07bd5555555567803deaab0f55555555555555555555555555555555555).1
private def s136 : State := .scan 465045273 923750400 199 2
private def z136 : Certificate := (decode 4096 0x7bc1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555843feec0f1e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555566dfeec0f3de1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac4bfdd9e3de0f1e3c7bde03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf55555555555555555555555555555555555555555555555555555555555555555555771feec7d5555555555555555555).1
private def s137 : State := .scan 2409561 4761600 167 3
private def z137 : Certificate := (decode 4096 0x78f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de78f555555555555555555555555555555555555555981ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab31ef07bcf1fd59ef03cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf6bfdd81e7bde78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3cff7678f783c78f1f7eaaaaaaaaaaaaaaaaab03c0f3cfd555581e3cf1ef078f1e3c3deab7aaaaaaaaaaab37d555555555555555).1
private def s138 : State := .scan 392758443 780902400 331 2
private def z138 : Certificate := (decode 4096 0x79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f7bd555555555555555555555555555555555555555555555555555555555555555555555555555555da7fbb01ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de7bd5555555555555555555555555555555555555555555555555555555555555555555555555555729feec1ef3c780f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac78f3c781e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f07bd55555555555555555555555555555555555555559e00f783de3cf1e1e7bcf03c3cf0f3c781ef007bd55555555555555555555555555555555583c0f78f3c7879ef3c0f0f3c3cf1e07bc0f555555555555555555555555555560f78f3c781ef3c0f0f3cf555555555678f03c3cf3d55555556783d555555555555555555555555555555555555).1
private def s139 : State := .scan 392758443 780902400 271 2
private def z139 : Certificate := (decode 4096 0xf1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555570dfeec79e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab9aff767bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad2bfdd83c079e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783cf55555555555555555555555555555555555555555555555555555555555555555555555555555555555639feecf01f555555555555555).1
private def s140 : State := .scan 392758443 780902400 199 2
private def z140 : Certificate := (decode 4096 0x7807bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f03de0f0f1e3c7803c79ef03c1e078780780f1e7bcf783c0f1e3c01ef00f7800f1e1e3cf79e1e3c1ef0780f078f03de7bc1e07bc03de3cf783c3c01e001e78f0f00f7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557d87feec0f79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bc0f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555566affbb03cf7bc7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f0780f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555d13feecf1ef078f1e3df555555555555555555).1
private def s141 : State := .scan 378301077 752332800 337 2
private def z141 : Certificate := (decode 4096 0x78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f0787bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555639feec1ef3c780f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de7bd55555555555555555555555555555555555555555555555555555555555555555555558f1e78f03c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf007bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f07bd5555555555555555555555555555555555555555555560f03de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef1e78f03de781e1e7879e3c0f7803deaaaaaaaaaaaaaaaaaaaaacf1e07879e1e78f03de00f55555555555555555556781e1e781e3cf5556f55555555555555555555555555555555555555555).1
private def s142 : State := .scan 378301077 752332800 271 2
private def z142 : Certificate := (decode 4096 0x1e781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3eff763de7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad3bfdd9ef03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae5bfdd83c079ef3c03cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555679feec7d5555555555555555).1
private def s143 : State := .scan 378301077 752332800 211 2
private def z143 : Certificate := (decode 4096 0xf01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bc003cf783c0f783c3c78f1e00f1e7bc0f0781e1e01e03c79ef3de0f03c78f007bc03de003c7878f3de7878f07bc1e03c1e3c0f79ef0781ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac60ffdd81e7bde780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555ff3feecf1ef078f1e3df555555555555555).1
private def s144 : State := .scan 2409561 4761600 157 3
private def z144 : Certificate := (decode 4096 0x1e7bc1ef3c0783c781ef3de0f03de01ef1e7bc1e1e00f000f3c787807bcf0f00f79e1e3c79e07bc0078f78f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab9fbff767bcf3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f03de0f0f1e3c7803c79ef03c1e078780780f1e7bcf783c0f1e3c01ef00f7800f1e1e3cf79e1e3c1ef0780f078f03de7bc1e07bc03de3cf783c3c01e001e78f0f00f79e1e01ef3c3c78f3c0f7803d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555905ffbb05faaaaaaaabe9fdd8f3c7bc1ef00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f03de0f0f1e3c7803c79ef03c1e078780780f1e7bcf783c0f1e3c01ef00f7800f1e1e3cf79e1e3c1ef0780f078f03de7bc1e07bc03de3cf783c3c01e001e78f0f00f79e1e01ef3c3c78f3c0f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab4d3ff7679faaaaaaaca7f767d55).1
private def s145 : State := .scan 306014247 609484800 541 2
private def z145 : Certificate := (decode 4096 0x1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f7bd55555555555555555555555555555555555555555555555555555555555555555555583c78f78078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c078f55555555555555555555555555555555555555555555555555555583c78f78f07bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf01e0f79e3c7bc0f3c78783c3c1e1e3c79ef55555555555555555555555555555556003de78f1ef03cf1e1e0f0f07878f1ef55555555555555555555555555560f79e3c780f3c78783c3c1e7aaaaaaaaaaaaaaab00f1e1e0f0f7aaaaaaaaab3c7803cf5556f55555555555555555555555555555555555555).1
private def s146 : State := .scan 306014247 609484800 457 2
private def z146 : Certificate := (decode 4096 0xf03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3cf55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555ef7fbb3cf3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e0f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555558f7fbb3c0f0f3c0f1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555678f03c00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac01f555555555555555555555).1
private def s147 : State := .scan 306014247 609484800 397 2
private def z147 : Certificate := (decode 4096 0x78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556e8ffbb3c03c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab847fdd83c3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab687fdd83de3cf1e1f555555555555555).1
private def s148 : State := .scan 306014247 609484800 331 2
private def z148 : Certificate := (decode 4096 0xf3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555a6bfeec0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555fcbfeec1ef3c7803c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e00f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555cd3feec78f3c787d5555555555555555).1
private def s149 : State := .scan 306014247 609484800 283 2
private def z149 : Certificate := (decode 4096 0xf3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f01e3cf79ef0781e3c7803de01ef001e3c3c79ef3c3c783de0f01e0f1e07bcf783c0f7807bc79ef0787803c003cf1ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557e17feec1e03cf0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f01e3cf79ef0781e3c7803de01ef001e3c3c79ef3c3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556007feecf01f555555555555).1
private def s150 : State := .scan 248184783 495206400 1093 2
private def z150 : Certificate := (decode 4096 0xf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e000f555555555555555555555555555555555555555555555555555555555555555559e3c780f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac00781e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e00f1e3c3c0f3c78f78f03c1e00f79e3def55555555555555555555555555555560f1e3c00f3c78f78f03c1e00f79e3deaaaaaaaaaaaaaaaaaaaaaac03c78f78f03c1e00f7aaaaaaaaaaaaaaaab3c78f7803c1e0f55555555800f3d555bd555555555555555555555555555555555555555).1
private def s151 : State := .scan 248184783 495206400 1009 2
private def z151 : Certificate := (decode 4096 0x1e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3def555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555678f783de01ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555583c0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f007bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555583de001e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3d555555555555555555555555555555555555555555555555555555555555555555555555555556003de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f0007aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3df555555555555555555555).1
private def s152 : State := .scan 248184783 495206400 919 2
private def z152 : Certificate := (decode 4096 0xf0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07879e3c780f3c78f01e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac01e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555607d5555555555555555555555).1
private def s153 : State := .scan 248184783 495206400 877 2
private def z153 : Certificate := (decode 4096 0xf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555559e3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf000f0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556787d5555555555).1
private def s154 : State := .scan 248184783 495206400 829 2
private def z154 : Certificate := (decode 4096 0xf3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555575affbb0780f3c780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf01f555555555555).1
private def s155 : State := .scan 248184783 495206400 757 2
private def z155 : Certificate := (decode 4096 0x3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555b3bfeecf0f3c03c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555f9bfeec1e07bc1ef3df555555555555555555).1
private def s156 : State := .scan 248184783 495206400 733 2
private def z156 : Certificate := (decode 4096 0x1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f03def5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555567effbb079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadbdff7678078f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557aeffbb1f555555).1
private def s157 : State := .scan 248184783 495206400 673 2
private def z157 : Certificate := (decode 4096 0x1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f03de0f0f1e3c780f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555e11ffbb3c78078f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad50ffdd83c1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba83ff760f0f1f555555555555555).1
private def s158 : State := .scan 248184783 495206400 619 2
private def z158 : Certificate := (decode 4096 0x1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bc003cf783c0f783c3c78f1e00f1e7bc0f0781e1ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556aa7feec007bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f03de0f0f1e3c7803c79ef03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab713ff760f79e3c78f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bc003cf783c0f783c3c78f1e00f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab6a3ff7607d5555555555555).1
private def s159 : State := .scan 2409561 4761600 103 3
private def z159 : Certificate := (decode 4096 0x78f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f01e3cf79ef5555555555555555555555555555555555555555555555555555555555555559a5ffbb078f1ef1e0f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f03d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555ce9ffbb3efd55555555555555555555555555555555555555555555555655feecf78078f07bcf1e1e3c79eaaaaaaaaaaaaaaafe3fdd980f783c78f1ef1ef3de0f03de01ef1e7bc1e1e00f000f3c787807bcf0f0f5555555555555555555555555555555555555555555557603ffbb1ef3de0783c0f0f00f01e3cf79ef0781e3c7803de01ef001e3c3c79ef3c3c783de0f01e0f1e07bcf783c0f7807bc79ef0787803c003cf1e1e01ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5ebff7679faaaaaaaaaabedfdd878f783c78f1ef1e7bc1e03cf79e03c783de7bd55555555555555555555555555555569bfbb31ef07bc7d5555555555555).1
private def s160 : State := .scan 137502981 271948800 271 3
private def z160 : Certificate := (decode 4096 0x3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef5555555555555555555555555555555555559e0780f3de780f1e0f79e3c3c78f3c7879e1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3c3c78f3c7879e7aaaaaaaaaaaaaaaaaaaaaaacf003c1ef3c7878f1e78f0f3deaaaaaaaaaaaaaaaaab00f79e3c3c78f3c79eaaaaaaaaaaaaab07bcf1e03c7bd555bd55555555555555555555555583c0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e03cf1e03c783de78f0f1e3cf1e1e79eaaaaaaaaaaaaaaaaaaaaaab3c00f07bcf1e1e3c79e3cf555555555555555601ef3c7878f1e78f7aaaaaaaaaaaaab07bcf1e03d5bd55555555555555555555556781e03cf1e03c783de78f0f1e3cf1e1e7bd55555555555555555555559e00783de78f0f1e3cf1ef555555555555555807bcf1e1e3c79e3deaaaaaaaaaaaaac1ef3c780f56f55555555555555555555560f01e78f003c1ef3c787bd555555555807bcf1ef55555583d555555559e0003def5556f55bd555555555555555).1
private def s161 : State := .scan 137502981 271948800 211 3
private def z161 : Certificate := (decode 4096 0x79e7879ef5556edfeecf1ef078f1e3c1e3c79e3c3cf0f07bc1ef1e78f0f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaf33fdd83c7878f1e78f0f3c3c1ef07bc79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaadd3fdd9e1ef3c7878f1e78f0f3c3c1ef07bc79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaab54ff760f01e78f01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c00f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaac03de78f0f1e3cf1e1e78783de0f7bd55555555555555555555555583de78f01e3cf1e1e78783deaaaaaaaaaaaaac78f3c781e1ef555678f555555555555555555555555555555555555555555555555581e78f1ef078f1e3c03c783de78f0f1e3cf1e1e78783de0f78f3c7bd555555555555555555555555555555556f1feec3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1ef55555555555555555555555555555555555ac7fbb3c79ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafa3fdd83c079e3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c00f07bcf1e1e3c79e3c3cf0f07bd5555555555555555555555807bcf1e1e3c79e3c3cf0f07bd5555555555555555555560f79e3c078f3c7879e1ef555555555558f1e78f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1ef078f1e3df555555555555555).1
private def s162 : State := .scan 137502981 271948800 193 3
private def z162 : Certificate := (decode 4096 0x7bc0f03cf79e3de0f1e3c79ef1e78f0f3de781ef5555555555556d5feec0f783de3cf1e1e7bcf0f555555555555555b97fbb3c1e0f783de3cf1e1e7bcf0f555555555555555555897fbb0780f3c3c3c78f3c7879e1e0f783de3cf1e1ef55555555555555555555555555867fbb3c01e0f79e3c3c78f3c7879e1e0f783de3cf1ef55555555555555555555555555555b27fbb00f79e3c3c78f3c7879e1e0f783de3d555555555555555555555555583de78f01e3cf1e1e78783de0f7bd555555555555555563c79e3c0f0f07bd555556780f561eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0781e7bcf1ef078f1e3c1e0f783de3cf1e1e7bcf0f555555555555555555897fbb01e78783de0f78f3c7879ef3c3d55555555555555555555685feecf3cf1e1e78783de0f78f3c7879ef3cf555555555555555555555559e7fbb0780f3cf07bcf1e1e3c79e3c3cf0f07bc1ef1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaabe4ff767801e0f79e3c3c78f3c7879e1e0f783de3d55555555555555555555555555601ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaab07bcf1e03c79e3c3cf0f07bc1ef555555555555555563c79e3c3cf01eacf55555555555555555555555555555555555555555555555555555607d5555).1
private def s163 : State := .scan 39501 76800 59 4
private def z163 : Certificate := (decode 4096 0xf7879ef3de780f0f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1ef5555555555555555555555555555555555555751feecf1ef07bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c783c79e3deaaaafabfdd9e0f783de3d5555615feec1e07bc7aaaab07bcf5555555555555555555555555555555555555555555555555555555556cbfbb0f03c0f3de78f783c78f1ef1e7bc1e03cf79e03c3d83de78f01ef1e78f0f7aaaaaaaacabfdd8f1e78f03c3c1ef07bc7aaaaaaaaaab3c01ef07bc7aaaaaaab0781ef7aaab7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad17f7678f1ef07afeaaaaaaaaaaaaaaaaaaaaaaaaabd3f7661e1e7bcf79e0f555555555727eecde3c3cf9fd5555627eec1e78f0f3de7bdeaaaaaaaae8fdd98f07bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3d555555555555555555555555555555555555555555555555555555555555555555555555ae1ffbb3c7879e0f01e7bcf01e3c1ef3c7878f1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaec3fdd9bc7bc79ef0780f3def3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f01e3cf79ef0781e3c7803de01ef001e3c3c79ef3c3c783de0f01e0f1e07bcf783c0f7807bc79ef0787803c003cf1e1e01ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555be5ffbb3c01fd5555555555555555e07fbb3debf555555555647eecf78f3c7879e7eaaaaaaab37d555).1
private def s164 : State := .scan 14259861 27801600 103 4
private def z164 : Certificate := (decode 4096 0x7bcf0078f783de3c79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaacf1ef07bc0f3c78f783c78f787aaaab4dfdd9e79ef3c7bdeaaaab75fdd80079ef3c7bd555555581e7bdeaaaaaaaaaaaaaaaaaac1e3c7bc1e1e7bcf1ef7aaaaaacd7f76780f3de78f7bd5555555cafeec003cf79e3deaaaaaaac0f3def555555555555555559e3c7bc1e3c0781eaaaaab000f5559eaaaaacf00f6f555603dbd5555555555555555555555555559ef3c01e3de0f780f3de0781e7bcf1ef7aaaaaaaaaaaabf9fdd9e3c7bc1e3de0781e7bd555555556780f03d555556001eaab3d5555555555555583c78f783c7bc0f03d55555559e03c0f55555580f6f555555555555678f1ef078f01eaab0f555678f595555555555555555559e3de0f78078f1ef078f781eaaaacf0f567aaaaaaaaaacf1e3de3d555555583c78f78f555555bd555555555555555).1
private def s165 : State := .scan 14259861 27801600 67 4
private def z165 : Certificate := (decode 4096 0x79e7bcf79e03cf1ef07bc1e3de0f55555a6feec0f3de78f783d555555566bfbb3c78f783c7bc0f03cf79ef55555555556780f03cf79ef55555555580079ef5555607bd55555555555555555555555555555555b9fbb3de3c3cf79ef3c00f7ab5dfdd9e3de0f78783de7bc0f03cf79e3de7aaaaaaaaaaaaaaaae67f761e3de0f79ef03c0f3de78f7aaaaaaaaaaaaaaaaaea7f7678f1ef078f781e079ef5555555559e03c0f5555558007aaacf55555555555555555555555555555555727eec79e3c3cf79ef3c03de0781e7bcf1ef07bd555555555555570bfbb3c7bc1ef1e0f1e3de0f79ef03c0f3de7bd55555555555555555678f1ef078f781e07aaaaaaab3c07bd55580f6f555555555555555555555555555555555678f0f3df555555555).1
private def s166 : State := .power 2079 3840 19 1 4
private def z166 : Certificate := (decode 4096 0x3cf79e3c7bc1e7ab73f76787879eaaab93f760f1e1e7aaaaab3cf555555555555a3eecf79e3c7bde780f3c7bc1ef1e3cf1e3de0f3f3bfbb3c7bd75bfbb01e7bcf7aaadd7f76079ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaababf761faaaaaaad1f76679e7bc1e03cf79e03c783de78f0f1e3cf1ef5555555555555555555555555555a87fbb379ef78f1e78f1ef07bcf781e079e1ef07bcf555556e5feecf1ef078f1e3c1e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaab84ff761e03c783de78f0f1e3cf1e1e787bd55555555555555555555555dc7fbb3c7bcf01e3c1ef3c7878f1e78f0f3c3deaaaaaaaaaaaaaaaaaaaaaaaaae63fdd83c079e3c078f07bcf1e1e3c79e3c3cf7aaaaaaaaaaaaaaaaaaaaaab3c00f07bcf1e1e3c79e3c7aaaaaaaaaaaaaaaac03de78f0f1e3cf1ef555555555555560f79e3c078f3d55563deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae47f7663c7d5555560fbb).1
private def s167 : State := .scan 600831 1178880 193 4
private def z167 : Certificate := (decode 4096 0x1e00f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f5555555555555555555555555555555555555555555555555575bfbb03cf1e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879ef5555555555555555555555555555555555555555555678f783c78f1ef07bc1e03cf79e03c7bd5555555555555559e0780f3de780f55555555555583c079eaaaaaaaaaaaaaaaaaaaaaaaaaaab000f3c78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c7bc1e3c78f783de0f01e7bcf3d55555555556781e03cf79ef55555555587aaaaaaaaaaaaaaaaaaaac0f3c78f783c78f1ef07bc7aaacf0f56f555555555555559e3de0f3d5555555555555559e000f3c78f783c78f1ef1e7bc1e03cf79e03c783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1ef078f1e3de0f783c07bd55555556781e0f55555bd55555555555555555581e78f1ef078f1e3de0f78f5559e7b7aaaaaaaaaaaaaacf1ef0f5555555555556001e78f1ef078f1e3de1edeaaaaaaaaaaaacf1ef7aaaaaaaac0f3c7bd5bd555555555).1
private def s168 : State := .scan 97935453 193336320 199 3
private def z168 : Certificate := (decode 4096 0xf3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafa3fdd81e78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f3d55555555555555555555555555555555555555555555555555555555555887fbb3c7bc1e3c78f783de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef5555555555555555555555555555555555559e0780f3de780f1e0f79e3c3c78f3c7879e1e3d5555555555555555555555555555555560f01e78f01e3c1ef3c7878f1ef555555555555555559e00783de78f0f7aaaaaaaaab00f79e3deaaaaab07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac003cf1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf0f5555555555555555555555555555555555555555555555555555555befeecf1ef078f1e3de0f783c079ef3c078f07bcf1e1e3c79e3cf555555555555555555555555555559e0780f3de780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79ef555555555567801e1eaaac3dbd55555555555555555555555555555556079e3c7bc1e3c78f783de0f01e7bcf01e3c1ef3c7bd555555555555555555556781e03cf79e03c783de7bd5555555555555555560f01e78f01eaaaacf1eaaaaaaaaaaaaaaaaaaaaaaacf1ef078f1e3de0f03c1eaaaab7aacf7bd555555555555555555555).1
private def s169 : State := .scan 18901542429 37507246080 199 2
private def z169 : Certificate := (decode 4096 0x78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf4ff76001e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf8ff76079e0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f5555555555555555555555555555555555555555555555555555555555555556e1feecf1ef078f1e3de0f783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bd555555555555555555555555555555555555583c079e3c078f07bcf1e1e3c79e3cf555555555555555555559e00783de78f0f1eaaaaaaaaaac03de78f0f1eaaaaaaaab07bcf3d555555555555555555555555555555555555555).1
private def s170 : State := .scan 94330467 186263040 199 3
private def z170 : Certificate := (decode 4096 0xf1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f3d55555555555555555555555555555555555555555555555555555555555555555e27fbb03cf3c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c7bd555555555555555555555555555555555555555555555555555555555555555711feecf1ef078f1e3de0f783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf03c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e03cf79e00783de78f0f1e3cf1ef555555555555555807bcf1e1e3c7bd555555555560f79e3cf5555555555555555555555555555555555555555580079e78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad83fdd9e3de0f1e3c7bc1ef0780f3de780f1e0f79e3c3c78f3c7879e1e3d55555555555555555555555555555555559e0780f3de780f1e0f79e3c3c78f3c7879e1ef5555555555555555555555555555555583c079ef3c00f07bcf1ef5555555601ef3deaaaadeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf1e3de0f1e3c7bc1ef0780f3de780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaacf03c079ef3c078f07bcf1e1e3d555555555555555555555583c079ef3c07bd5555555555555555555555555678f783c78f1ef0781e03cf79e7aaaaaaaaab7aacf3dbd555555555555555555555).1
private def s171 : State := .scan 18205780131 36135029760 199 2
private def z171 : Certificate := (decode 4096 0x3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef55555555555555555555555555555555555555555555555555555555555be7fbb00f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3def55555555555555555555555555555555555555555555555555555555555555557a9feec0f3cf3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1ef555555555555555555555555555555555555555555555555555555555555555555558c7fbb3c7bc1e3c78f783de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3de7801e0f79e3c3c78f3c7879ef555555555555555555807bcf1e1e3c79e3cf5555555555555583de78f01eacf5555555555555555555555555555555555555555555).1
private def s172 : State := .scan 15375866121 30547138560 277 2
private def z172 : Certificate := (decode 4096 0x1e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c3d5555555555555555555555555555555555555555555555555555555555555555a27fbb3c03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc7bd55555555555555555555555555555555555555555555555555555555555555556f1feec1e03cf79e00783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d55555555555555555555555555555555555555583de78f01e3cf1e1e78783de0f78f3c7879ef3c3d5555555555555555555555555563c1e3c3cf0f07bc1ef1e78f0f3deaaaaaaaaaaaaaaaaaaaab3c781e1e0f783de3d55555555559e00f783de3d555555583c0f7bd555bd555555555555555555555555555555555555).1
private def s173 : State := .scan 90725481 179189760 211 3
private def z173 : Certificate := (decode 4096 0x1e78780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef007bd555555555555555555555555555555555555555555555555555555555555555f87fbb3c7bc1e3c78f783de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3c3c78f3c7879ef555555555555555555555567801e0f79e3c3c78f7aaaaaaaaaaaab00f79e3c3c7aaaaaaaaac1ef3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf1e3de0f1e3c7bc1ef0780f3de780f1e0f79e3c3c78f3c7879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf03c079ef3c078f07bcf1e1e3c79e3cf55555555555555555555555555560f01e78f01e3c1ef3c787bd555555555555567801e0f79ef555555807bdeaaadeaaaaaaaaaaaaaaaaaaaaaaaaaaacf1ef078f1e3de0f03c079ef3c078f7aaaaaaaaaaaaaac1e03cf1ef56f5555555556781e03cf5555555bd555555555555555555).1
private def s174 : State := .scan 18054370719 35837952000 211 2
private def z174 : Certificate := (decode 4096 0xf0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f7bd5555555555555555555555555555555555555555555555555555555555555c67fbb03cf1e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaace3fdd9e3de0f1e3c7bc1ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf0f55555555555555555555555555555555555555555555555556781e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef55555555555555555555555555555555555555555555583c079e3c078f07bcf1e1e3c79e3c3cf0f07bc3d555555555555555555555555555567801e0f79e3c3c78f3c7879e1ef55555555555555555555807bcf1e1e3c79e3c3cf3d555555555555555560f79e3c078f7aaab1ef55555555555555555555555555555555555555555).1
private def s175 : State := .scan 17510017833 34762813440 211 2
private def z175 : Certificate := (decode 4096 0xf3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c7bd5555555555555555555555555555555555555555555555555555555555679feec0f3c3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba4ff7678f783c78f1ef07bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07bd555555555555555555555555555555555555555555555555583c079e3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf003c1ef3c7878f1e78f0f3c3c1ef0f555555555555555555555555601ef3c7878f1e78f0f3c3c1ef55555555555555555555583de78f01e3cf1e7aaaaaab1e0f1ef555bd555555555555555555555555555555555555555555).1
private def s176 : State := .scan 14788253403 29387120640 283 2
private def z176 : Certificate := (decode 4096 0xf79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf53fdd83c079e3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c7bd5555555555555555555555555555555555555555555555555555555555555567801e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef007bd55555555555555555555555555555555555555555555555555583de78f01e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf555555555555555555555555555555558f078f0f3c3c1ef07bc79e3c3cf79e07879ef5555555555555555555555555555678f03c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaacf007bc1ef1e78f0f3de79eaaaaaaaaaaaaaaac1e07bc79e3c3deaaaaaaaaac1ef3d55555555555555555555555555555555555555).1
private def s177 : State := .scan 14243900517 28311982080 283 2
private def z177 : Certificate := (decode 4096 0x79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5cff760f01e7bcf003c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac03de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1ef555555555555555555555555555555555555555555555555555555560f79e3c078f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef007bd555555555555555555555555555555555555555555563c1e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f78f5555555555555555555555555555555555555678f03c3c1ef07bc79e3c3cf79e07879e1e78f3d555555555555555555555555555567803de0f78f3c7879ef3c0f0f3cf55555555555555555555560f03de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaac1ef1e78f03deacf7bd555555555555555555555555555555555555555555555).1
private def s178 : State := .scan 600831 1178880 151 4
private def z178 : Certificate := (decode 4096 0xf3c78f783de7bc0f03cf1e0f1e3de3c1e3c7bc78f3de07bd5555555555555555555557e0ffbb3c7bc1e3c78f783c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab02ff767e7faaaaaaaaaaaaaaaaaaaaaaaaaaaaaac27f760f1e3de0f79ef00f1ef1e3cf781e0f79ef555555555555556c8ffbb03cf1e7879e3c0f7803c783c78f78f078f1ef1e3cf781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae3bfdd9e3de0f1e3c7bc0f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac33fdd9e9feaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c78f783c783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabcaff7608ff555567801feaab06feaaaaaaaaaaaaaab00f1e3de0f79e78f1e7bc0f07bcf1ef55555555555557a8ffbb003de00f1e0f1e3de3c1e3c7bc78f3de07bd55555555555555555555555555555803feec0f3cf78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab6aff7678f783c78f1ef17f5555555555555555555555555555678f1ef078f9fd59e3faaaaaaaaaab078f1ef078fbf5679faaaaaaaaacf1e3de0f7d5555555555).1
private def s179 : State := .scan 17473967973 34706227200 277 2
private def z179 : Certificate := (decode 4096 0x1e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba8ff7679e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab88ff760f01e78f01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c00f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac03de78f0f1e3cf1e1e78783de0f78f3c7879ef3cf55555555555555555555555555555555560f79e3c078f3c7879e1e0f783de3d5555555555555555563c1e3c3cf0f07bc1ef7aaaaaaaaaaaaaacf1e07878f55556783dbd555555555555555555555555555555555).1
private def s180 : State := .scan 16100468307 31990087680 283 2
private def z180 : Certificate := (decode 4096 0x3c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bd555555555555555555555555555555555555555555555555555555555555e27fbb0780f3c780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef007bd5555555555555555555555555555555555555555555555555555555559e00783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c783d55555555555555555555555555555555555555555555583de78f01e3cf1e1e78783de0f78f3c7879ef3c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaab1e0f1e1e78783de0f78f3c7879ef3c3d55555555555555555555555678f03c3c1ef07bc79e3c3deaaaaaaaaaaaaaaacf007bc1ef1e78f7aaaaaaaaaab07bd5555555555555555555555555555555555).1
private def s181 : State := .scan 76305537 150896640 211 3
private def z181 : Certificate := (decode 4096 0x3cf0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae1bfdd9e3de0f1e3c7bc3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3def55555555555555555555555555555555555555555555555555555555555f27fbb3cfd555555555555555556079e3c7bc1e3c78f78faaaaaaaaaaaacf1ef078f1e3de0f03c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3c3c78f3c7879e1ef55555555555555555555555567801e0f79e3c3c78f3c79eaaaaaaaaaaaaaaac03de78f0f1e3cf1ef555555555555560f79e3c1edeaaaaaaaaaaaaaaaaaaaaaab3c0f01e78f01e3c1ef3c7878f1e78f0f3cf555555555555555555555559e00783de78f0f1e3cf1ef555555555555555807bcf1e1e3c7bd555555555560f79e3cf5555555555555555555583c079e3c00f07bcf1ef5555555601ef3deaaaadeaaaaaacf0003d56f55bd555555555555555555555555555555).1
private def s182 : State := .scan 15184801863 30179328000 283 2
private def z182 : Certificate := (decode 4096 0x78f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab2cff760f01e781e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac13fdd9e00783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac03de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01ef55555555555555555555555555555555555555555555555555560f79e3c078f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac783c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e1e7803de0f78f3c7879ef3c0f7aaaaaaaaaaaaaaaaaac1e07bc79e3c3cf79e1eaaaaaaaaaaaaac1ef1e78f3d555555555555555555555555555555555555555555).1
private def s183 : State := .scan 14726968641 29273948160 313 2
private def z183 : Certificate := (decode 4096 0x7bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab94ff767801e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef3c780f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac783c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e078783de0f78f3c7879ef3c0f0f3c3cf1e0f55555555555555555555555555555567803de0f78f3c7879ef3c0f0f3cf55555555555555555555560f03de3cf1e1e7bcf03c3cf3d55555555555555555583de3cf1e07bcf0f5555678f3d56f55555555555555555555555555555555555555).1
private def s184 : State := .scan 12437802531 24747048960 331 2
private def z184 : Certificate := (decode 4096 0x1e781e1e7879e3c0f7803c783c78f78f07bd5555555555555555555555555555555b37fbb01e7bcf03c3cf0f3c781ef0078f078f1ef1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab06ff760f79e3c0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad4bfdd8f03cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf0bfdd9e3c0f0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c7bd555555555555555555555555555555555555567803de0f78f3c7879ef3c0f0f3c3cf1e07bc01ef55555555555555555555555555555555560f03de3cf1e1e7bcf03c3cf0f3c781ef007bd55555555555555555555555555555583de3cf1e07bcf03c3cf0f3c783d5555555555555559e3c0f0f3c3cf1e0f555555555555559e0781e1e78f3d5555559e3d55555555555555555555555555555555555555555).1
private def s185 : State := .scan 76305537 150896640 163 3
private def z185 : Certificate := (decode 4096 0x3cf781e079ef3c7bc1e3c78f78f3c78f3de3d5555768ffbb0780f3cf1e07bc01e3c1e3c7bc783cf5555555555555555555555af7fbb3c01fd5555555555555555555555555555555555fcfeecf1e3de0f1ef03c0f3c3de3c1e3c7bc78f3de07aaaaaaaaaaaaaaaab987fdd9e3de0f1e3c7bc3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f07bd55555555555555555555555555555555555555555555555745feecf0f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1ef555555555555555555555555555555555555555555555555555fe7fbb0780f3efd5555555555555555555555555555567807bd813feec0f3c7bc01e3c1e3c7bc783c78f78f1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaab407fdd9e3de0f1e3c7bc3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f07bd55555555555555555555555555555555555555555555555555555739feecf3f55555555555555555555581f555555555555).1
private def s186 : State := .scan 11979969309 23841669120 295 2
private def z186 : Certificate := (decode 4096 0x3cf79e00f7803c783c78f78f079eaaaaaaaaaaaaaaaaab407fdd81e07bc01e3c1e3c7bc783cf5555555555555555555557bdfeec1ef3c783c3cf79e07879e1e78f03de00f1e0f1e3def5555555555555555555555555555555fd7fbb1e1e3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef55555555555555555555555555555555557d5feecf1e00f783de3cf1e1e7bcf03c3cf0f3c781ef0078f07bd555555555555555555555555555555555555665feecf007bc1ef1e78f0f3de781e1e7879e3c0f7803c7bd555555555555555555555555555555555560f03de3cf1e1e7bcf03c3cf0f3c781ef007bd55555555555555555555555555555583de3cf1e07bcf03c3cf0f3c781ef03d55555555555555555559e3c0f0f3c3cf1e07bc7aaaaaaaaaaaaaaaab3c0f03c3cf1e0f555555559e078f3d555bd555555555555555555555555555555555555555555555555555).1
private def s187 : State := .scan 76305537 150896640 137 3
private def z187 : Certificate := (decode 4096 0x7bc1e03cf79e3de0f1e3c7bc79ef0780f3de7801ef7aac51ff761e0f3d555fc3feec1ef3c781e07bc01e3c1e3c7bc783deaaaaaaaaaaaaaaaaaaaacfbfdd8f079e1e78f03de00f1e0f1e3de3deaaaaaaaaaaaaaaaaaaaaaaae3bfdd9e3c0f79e07879e1e78f03de00f1e0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaab26ff76783c7879ef3c0f0f3c3cf1e07bc01e3c1ef555555555555555555555555555559d7fbb079ef1e78f0f3de781e1e7879e3c0f7803c7bd55555555555555555555555555555b57fbb07bc79e3c0f79e07879e1e78f03de00f5555555555555555555559e3c0f0f3c3cf1e07bc01eaaaaaaaaaaaaaaaaaaacf03c0f0f3c781ef1eaaaaaaaaaacf03c783d5555678f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae57f7601e079ef3c7bc1e3c78f78f3de0f3f5555555555555555555555592feec7d555555).1
private def s188 : State := .scan 61885593 122603520 331 3
private def z188 : Certificate := (decode 4096 0x3de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bcf1e03c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaac783c7879e1e0f783de3cf1e1e7bcf3d5555555555555555555555678f03c3c1ef07bc79e3c3cf7aaaaaaaaaaaaaaaab3c01ef07bc79e3c3deaaaaaaaaaaaac1e07bc79e3deaaaaaaac1ef3d55555555555555555555555555807bcf1e03c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaac783c7879e1e0f783de3cf1e1e7bcf3d5555555555555555555555678f03c3c1ef07bc79e3c3deaaaaaaaaaaaaaaacf007bc1ef1e78f7aaaaaaaaaab0781ef1e78f7aaaaaaab07bdeaaaaaaaaaaaaaaaaaaaaaaaac1ef3c780f078f0f3c3c1ef07bc79e3deaaaaaaaaaaaaaaaaab3c781e1e0f783def55555555567803de0f7aaaaaac1ef7aaaaaaaaaaaaaac783c781e1e0f783deaaaaaaaab3c01ef55587aaaaaaaaab3c781e0f6f5556f55555555555555555).1
private def s189 : State := .scan 61885593 122603520 283 3
private def z189 : Certificate := (decode 4096 0x3c079e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab2cff767800f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c783d55555555555555555555555555555555555555555555ca7fbb00f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bcf1e03c79e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e0f1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e078783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaab3c01ef07bc79e3c3cf79e07bd5555555555555555560f03de3cf1e1e7bcf0f555555555555560f78f3c781ef567bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e03cf1e00783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf55555555555555555555555555555555555555555807bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef3c780f1e78f0f3c3c1ef07bc79e3c3cf79e07bd55555555555555555555555555558f078f0f3c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaaaaaab3c781e1e0f783de3cf1e1e7bcf3d5555555555555555559e00f783de3cf1e1e7bd555555555555583c0f78f3c7879ef555555555560f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf01f555555555555).1
private def s190 : State := .scan 17142309261 34083778560 283 2
private def z190 : Certificate := (decode 4096 0x3de3cf1e1e7bcf03c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab2aff760f01e79e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab9cff767803c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadd3fdd81ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad53fdd83de78f01e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf555555555555555555555555555555558f078f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e078783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaab3c01ef07bc79e3c3cf79e07879ef55555555555555555555583c0f78f3c7879ef3c0f7aaaaaaaaaaaaaaac1ef1e78f03de79eaaacf7bd555555555555555555555555555555555555555555555).1
private def s191 : State := .scan 61885593 122603520 211 3
private def z191 : Certificate := (decode 4096 0x79ef3c7bc1e3c78f78f3de0f01e7bcf00f7bf87fdd81e3def5556d0ffbb07bcf1e01e78f03de00f1e0f7aaaaaaaaaaaaaaaabaeff763c07879e1e78f03de00f1ef5555555555555555555eb7fbb3c781e1e7bcf03c3cf0f3c781ef007bd555555555555555555555556f5feecf078f3c7879ef3c0f0f3c3cf1e07bc01eaaaaaaaaaaaaaaaaaaaaaaaaaabeaff760f783de3cf1e07bcf03c3cf0f3c79eaaaaaaaaaaaaab3c781e1e7879e3cf5555555555556781e079eab3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf1e3de0f1e3c7bc79ef0780f3c7bc01e3c1e3c7bdeaaaaaaaaaaaaad01ff767801e1e7879e3c0f7803c783c7bd55555555555555555555559b7fbb0f3c0f0f3c3cf1e07bc01e3c1ef555555555555555555555555b37fbb07bcf1e07bc1ef1e78f0f3de781e1e7879e3c0f7803deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafcbfdd8f01e0f783de3cf1e1e7bcf03c3cf0f3c781ef007aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab12ff7678f03c3c1ef07bc79e3c3cf79e07879e1e78f03de3d5555555555555555555555555555555567803de0f78f3c7879ef3c0f0f3c3cf1e0f55555555555555555555555555560f03de3cf1e1e7bcf03c3cf0f3c79eaaaaaaaaaaaaaaaaaaaaaab07bc79e3c3cf1e07879ef55555556781e07bd5bd5555555555555555555555555555555555555555555555555555555555555555678f783c78f1ef079fab3df555555555555555555).1
private def s192 : State := .scan 61885593 122603520 193 3
private def z192 : Certificate := (decode 4096 0x3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f07bdd43feecf00f1ef5556a0ffbb0787bc01e3deaaaaaaab807fdd83de3cf1e00f0f3c3cf1e07bc0f5555555555555555ab7fbb3c781e1e7879e3c0f78f55555555555555556781e07879e3c1eaaaaaaab3c0f1e7aaab7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf37f7678f79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c1ec78783c7bd5555843feecf1e1e780f3c781ef007bd555555555556ddfeec1e7879e1e78f03de00f7aaaaaaaaaaaaaaaaddbfdd83de3cf1e07bcf03c3cf0f3c781ef1eaaaaaaaaaaaaaaaaab3c781e1e7879e3c1eaaaaaaaaaaaaab3c0f03c3cf1e7aaaaaab3c0f1e7aaab7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafd7f7607d5555).1
private def s193 : State := .scan 47465649 94310400 257 3
private def z193 : Certificate := (decode 4096 0x1e3c7bc03de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab14ff7679e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07bd5555555555555555555555555555555555555927fbb0780f3c780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c00f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00f79e3c3c78f3c7879e1e0f783de3cf1e1e7bd555555555555555555555555555555583de78f01e3cf1e1e78783de0f78f3c7bd5555555555555555555563c1e3c3cf0f07bc1ef1eaaaaaaaaaaaaaab3c781e1e0f783de3d55555555559e00f783de7aaaaaaac1e07bcf5555bd55555555555555555555555555555555555555555).1
private def s194 : State := .scan 600831 1178880 73 4
private def z194 : Certificate := (decode 4096 0x3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf0f78f3c7879ef3c0f7aaaaaaaaaaaaab2aff7678079e1e0f783de3cf1e1e7bcf1eaaaaaaaaaaaaaaaaaaba2ff761e1e78783de0f78f3c7879ef3c7aaaaaaaaaaaaaaaaaaaaae0bfdd83de78f01e3cf1e1e78783de0f78f3c7879ef5555555555555555555555558f078f0f3c3c1ef07bc79e3c3cf55555555555555555555678f03c3c1ef07bc79e3deaaaaaaaaaaaaacf007bc1ef1eaaaaaaac1e07bc7aaaab07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab99fdd8f1e3cf1e3de0f79ef03c0f3c79ef3c0f0f3c3cf1e3d5555555555555568dfeecf1ef0783faaaaaaaaaaaaaaaaaaaaaaaaaaf47f7607bd56c3fbb3078f78f5555fdfbb30f1e780f3c7aaaaaaaeafdd9bcf79e03cf1ef079ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacd3fdd803c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafe3fdd803cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf23fdd9e3c7bc1f7eaaaaaaaaaaaaaaaaaaaaaacf7803cf55556603cf0fd559e3de0f7d5555555555555555555).1
private def s195 : State := .scan 251559 468480 41 5
private def z195 : Certificate := (decode 4096 0xf79e3c7bc1e1e78f0f3c079e7aaaab9bf767bcf03d55555555555560f1e1e78f79e03deaaaaaacf79e0f555555555559e3c3cf1ef7aadeaaaaaaaaacf03c7879e3de783d555567bcf55555555679eaaac1e7aadeaaaaaaaaab3783c7bc1e0f01e79eaaaaafafdd9e3c3cf1ef3c3d55559ef7aaaaaaaaab078f0f3c7bdeab7aaaaaab3d5556781e3c3cf1ef56f5555556f55bd555555663c3c1e078f0f3de7bd55555559e7aaab07adeaaacf07b7aadeaaab378f00f7ab7aadeb378f3d6f55956f5555555).1
private def s196 : State := .power 251559 468480 37 1 4
private def z196 : Certificate := (decode 4096 0x79e78f78f3de3cf1e1e78f79e1eaaaacf79eaaaaaaaaaaaaaaac5f766f3c787879e3c3cf79ef55555556c7eecf783c7879ef5555559e7aaaaaaacde3c78f3c7879ef7aaaaaaaab378f3c7879ef78f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555580feecf79e00f1ef07bc78f3cf555555555559e3de0f3dbd5555555555555555559e63c3cf79ef3c03dbd555555bd5555555558f078f7aaacf5559bc787acc7879e7b7aaaaaab3deaaaaaaaaaaab).1
private def s197 : State := .scan 7798329 14991360 73 4
private def z197 : Certificate := (decode 4096 0xf1e78f0f3def78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba0ff767bcf00f07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f555555555555555555555555555555555555ccfeecf1ef07878f3c78f783de7bc0f03cf79e3de0f3d555555555555555555555555563c1e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaacf1e3de0f1ef03d55559e1eacf55555555555555555555555555555558f663c3cf79ef3c01e3de0f78f1e78f1ef07bcf78f5555555555555555555678f783c3c79e7aaaaac0f3deaab0f6f55555555555555567bcf0078f7bd555bd555555555555563cf1e1e7bcf79e00f1ef07bc78f3cf555555555559e3de0f3dbd5555555555559ef3c0f55555555555678f0f3cf6f55555555).1
private def s198 : State := .scan 522488043 1019412480 79 3
private def z198 : Certificate := (decode 4096 0x3de3c3cf7bcf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f0f55555555555555555555555555555555555555555555555d17fbb3de7803c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef0f555555555555555555555555555555555555555555555555569bfbb3c7bc1e7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c3d5555555555555555555555555555555555558cfeec783c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e3de0f1ef03c0f3de78f783deaaaaaaaaaaaaaab3c0781e7bcf1ef0f5555555555556001e7bcf7aaaaaac0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab13f763d98f0f3de7bcf00f07bc78f3c78f783de7bc0f03cf79e3def5555555555555555555555555590feecf1ef07878f3c78f783de7bdeaaaaaaaaaaaac0f3c78f783de7bd555555555583c78f7bd5555679eaaaaaaaaaaaaaaaab3de7803c7bc1e1e3d5567aaaaaaacf1ef555555555555555).1
private def s199 : State := .scan 38141627139 75436523520 97 2
private def z199 : Certificate := (decode 4096 0x1e7bcf79e003cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1ef5555555555555555555555555555555555555555555555555555555555555555751feecf1ef07879ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3cf555555555555555555555555555555555555555555555566bfbb0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c7bd5555555555555555555555555555555555555555557cbfbb0f03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab45fdd9e3c7bc1e3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaacf01e079ef3c7bc1e3c78f78f3de3d555555555555555555555580079ef3c7bc1e3c78f78f7aaaaaaaaaaaaaaaaac0f3c78f783cf55555567bd5555555555555555555555555555555555).1
private def s200 : State := .scan 288538173 569671680 211 3
private def z200 : Certificate := (decode 4096 0x3cf1e3de3cf783c079ef3c078f07bcf1e1e3d555555555555555555555555555701feecf1ef078f1e3c3cf783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaaaac1ef0780f3de780f1e0f79ef55555555555555555556781e03cf79e03c783de7bd5555555555555555560f01e78f01e3deaaaaaacf01ef5555555555555555555555555555556079e3c7bc1e3c78f0f3de0f01e7bcf01e3c1ef7aaaaaaaaaaaaaaaaaaaac1ef0780f3de780f1e1eaaaaaaaaaaaaaaaab3c0f01e7bcf01e3deaaaaaaaaaaaaab0780f3c787aaacf07aaaaaaaaaaaaaaaaaaaaaaaab3c7bc1e3c78f03de0f01e7bcf3d55555555556781e03cf79e7aaaaaaaaab0f5555583c0f01ef55555561eaaacf7bd555555555555555555).1
private def s201 : State := .scan 288538173 569671680 193 3
private def z201 : Certificate := (decode 4096 0x79e3c79e3c3cf0f1eaaaaaaaaaaab6cff7603c783de78f0f1e3cf1e1e79eaaaaaaaaaaaaaaaaaac93fdd81e78079ef3c078f07bcf1e1e3c79e3cf555555555555555555555555691feecf1ef078f1e3c3cf783c079ef3c078f07bcf1e1ef55555555555555555555555560f783c079ef3c078f07bcf1e1ef555555555555555555555559e0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaac1e03cf1e03c783def55555555567801e1eaaac3dbd5555555555555555555555555555555555559e00f01e3c1ef3c7878f1e78f0f3deaaaaaaaaaaaaaaaaaaaaab38ff76079e783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaab30ff7678f783c78f1e1e7bc1e03cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaaaaaaab07bc1e03cf79e03c783de78f7aaaaaaaaaaaaaaaaaaaaacf03c079ef3c078f07bcf1ef555555555555555555560f01e78f01e3c1ef7aaaaaaaaab3c00f7aac3dbd5555555555555555555555555555555555607d5555).1
private def s202 : State := .scan 288538173 569671680 151 3
private def z202 : Certificate := (decode 4096 0x3cf1e3de0f79ef03c0f3de78f783c78f1e3c7879e7aaaaaaef3fdd81e3cf1e1e7bd55555555f67fbb3cf0f1e3cf1e1e7bd5555555555699feec1e03cf01e3c1ef3c7878f1ef555555555555555fc7fbb3c00f07bcf1e1e3d5555555555807bcf1e1e3d5555555560f79e3cf555555555555555555555555555555555555555555555555555b8feec0f3c78f783de7bc0f03cf79e3de0f1e3c79ef3c7878f1e78f0f3deaaaaaaaaaaaaab34ff7601ef3c7878f1e78f3d55555555555558a7fbb3c78f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaf13fdd83c079ef3c00f07bcf1e1ef555555555601ef3c787bd555555560f79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c7bc1ef3de0781e787accbfdd9e3de0f1e3c780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaabf8ff761e780f1e0f79e3c3c78f3c7bd5555555555555555555ec7fbb3cf3de780f1e0f79e3c3c78f3c7bd55555555555555555555631feec1e03cf1e03c783de78f0f1eaaaaaaaaaaaaaab3c00f07bcf1e1ef555555555601ef3c7bd5555560f79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e3de0f7d5555555555).1
private def s203 : State := .scan 251559 468480 29 5
private def z203 : Certificate := (decode 4096 0x1ef1e7bcf03d5555797eecf79e3c7bc79e07bcf79e03cf1eaaaaaaaaac2fdd9e3c3cf1ef3c3d55559ef3d55555555560f1e1e78f79e1eaaaacf7bd5555555678f0f3cf6f555555555555555555599ecc79e78f0f3def3de780f1e0f79e3c3c78f3c7bd55555555555555555555631feecf79e01ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1ef5555555555555555555555555555555555555555555570bfbb3c7bc1ebfaaaaaaaaaaaaaaaaaaba3f767bcf78f3c7879ef3def5555555555581fbb379e3de3cf78f3c7879e3dadfbb3def55555555555555abeecc7878f3cf61ef3deab8bf7678f0f3def5555555555566f1e1e7bd56e7eecde27f5667eec1fd55607879ef5555727eec1e3c3cf55555679eaaab3bf555555555561f9f555).1
private def s204 : State := .scan 4779621 9369600 157 4
private def z204 : Certificate := (decode 4096 0x3c78f783de7bc0f03cf79e3de0f1e3c787bd56f555555555555555555555555555678f1ef078f3f61feec01ef1e7bdeaaaabc0ff76079e783c78f1ef1ef5555555557dbfbb3c7bc1e3d55555555555555567801e3c7bc79ef7aaaaaaaaef7f76079e78f783c78f7aaaaaaaaf37f7678f783c7aaaaaaaaaaaaaab000f3c78f783cf555555678f783cf5555555555581e78f1ef555bd55555555555555555583c78f783c78f78f3def5555641feec03c78f1ef1e7bdeaaaaaaaabddfdd81e78f1ef078f1ef5555555559e3de0f1eaaaaaaaaaaaaaaab3c03de0f1e3c7bc79ef55555555555b6feec0f3c78f783c78f7aaaaaaaaacf1ef079eaaaaaaaaaaaaab000f3c78f783cf555555678f783d5555555556079e3c7bd556f555555555555555559e3c7bc1e3c001e7bcf1ef079eaaaaaaaaaab03cf1e3de0f7aaaaaacf7aaaaaaaaac003cf1e3de1eaaaab7aaaaac0f7aaaaaaaacf00079e3c7bdeaaadeaaaab03deaaaaaac03d6f55555555555555).1
private def s205 : State := .scan 4779621 9369600 103 4
private def z205 : Certificate := (decode 4096 0x7bcf01e78f783de0f1e3c7bc79ef1eaaaaaaaaabddfdd81ef078f1e3de3cf78f555555555555565bfbb3c78f783c7bc0f03cf79e3de0f1e3c7bc79ef55555555555555555555556780f03cf79e3de0f1e3c7bc79ef55555555555555555555580079ef3c7bc1e3c78f78f7aaaaaaaaaaaaaaaaac0f3c78f783c78f7aaaaaaaaacf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3de7803c7bc1ef078f783de7bc0f03cf79e3de0f1e3c7bc79ef555555555555555555555555555594feec1e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e3de0f1ef03c0f3de78f783c78f1ef1e7aaaaaaaaaaaaaaaaaaaaaacf01e079ef3c7bc1e3c78f787b7aaaaaaaaaaaaaaaaaaaac003cf79e3de0f1e3cf5555555555555581e78f1ef078f55555559e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1ef07bc7d5555555555555).1
private def s206 : State := .scan 130056003 247372800 61 4
private def z206 : Certificate := (decode 4096 0x1e783de7bc0f03cf79e3de0f3d555555555555555555ccfeec0f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555e8feecf1e1e79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaab2bf767bcf0078f78f555567aaaaaaaaaaaaaaaacf03c7bc1ef1e3cf1e3de0f79ef03c0f555555555555555555555557f7eecf1e1e78f79e03cf1ef07bdeaaaaaaaaaaaacf79e01edeaaaaaaaaaaaaab078f0f3c7bcf01e78f7aaaaaaaaacf79eaaaaaaaacf3d55555583c1e780f3c7bc1ef1e3cf1e3def555555555555555555757eecf1e1e78f79e03cf3d555555567bcf555555555583c7879e3de787aaaab7aaaaaab3d5556781e3c3cf1ef56f5555556f55bd555).1
private def s207 : State := .scan 6245455293 12141881600 79 3
private def z207 : Certificate := (decode 4096 0x1e3c3c1e3de0f79ef03c0f3de78f7aaaaaaaaaaaaaaaaaaf27f763c78f783de7bc0f03cf79ef55555555555555555713fbb3de0f78f1e78f1ef07bcf781e079ef555555555555555555555f0feec01e3de0f78f1e78f1ef07bcf781ef555555555555555555555678783de3c79e3c7bc1ef3de3d55555555555555556f03c78f3c78f7bd55555555878f3c78f7bd555555563c1e7aacf3d5555555555555555555555678f0f0f01e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaaaaabebf767bcf0078f783def555555678f5555555558f7803cf1ef07bc78f3deaaaaaaaaaaaaab0078f783deaaaaab3c3dbd5555555567bc0078f7aaadeaaab03d55555555555).1
private def s208 : State := .scan 102384513 195836800 61 4
private def z208 : Certificate := (decode 4096 0x1e3c79e3c3cf79ef00f3de78f7bd5555555cafeec01ef07bcf781e079ef5555555555555f4feecf079e3c7bc1ef3de0781eaaaaaaaaaaaaaaafc7f76f03c78f3c78f783de7bc0f7aaaaaaaaaaaaaaaac3c79e3c7bc1ef3de07bd55555555555555581e78f1ef07bcf781ef5555555555555583c78f783de7bc0f5555555555559e07bc1ef3de3d555555563de079ef7aab1ef567bcaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac8fdd9ef1f555560f783c7878f783de3c79e3c7bc1ef3de0781e7bd5555555555555555555555783fbb0f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555703fbb3de03cf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaaaab5bf7600f1ef07bc78f3cf555555555559e1e0f78f1e7bd55555556f03deb3dbd5555555555555555559e3c3c1ef3c079e3de0f78f1ef55555555555555567bcf0079eab7aaaaaaac7bc01e78f78f55555555807b7aaaaaab3de03d55bd5555555555567bc1e3c3c1ef3c07bd5555559ef7aab1ef3d55bd5555559ef555555).1
private def s209 : State := .scan 6040686267 11750208000 61 3
private def z209 : Certificate := (decode 4096 0x3cf0f3de7bcf01e78f783c0f03cf7aaaaaab25fdd879ef03c0f55555557f3fbb01ef3de0781eaaaaaaaaaf67f7678f1ef078f781eaaaacf0f567aaaaaaaaaaaaaaaaaaaaaaaaaaaaad4fdd8f3cf1e1e7bcf79e00f781e079ef3deaaaaaaaaab05fdd9e3de0f3c79e3c7bc1ef3de07bd5555555555555763fbb03cf1e3de0f79ef03deaaaaaaaaaaaaab078f1ef07bcf781eaaaaaaaaaaab3c78f783c7bdeab3def5555555555555555555555555555555d1fbb3de0f1e1e79e0f79ef03c0f3de78f7aaaaaaaaaaaaaaae67f767bcf00f783de3c79e3c7bc1ef3de07bd555555555555555555783fbb3c7bc1e1e3cf1e3de0f79ef7aaaaaaaaaaaab1e0f1e3def555559e7aaaaaaaaaaaaaaaaaaaaaaacf1e1e78f79e00f1ef07bc78f5555555559e3def55555555567bcf5555555555555).1
private def s210 : State := .scan 102384513 195836800 41 4
private def z210 : Certificate := (decode 4096 0x7b17dd99eccf1e3def783de3c79e3c7bc1ef3de3d5555555555555555783fbb1e03cf1ef07bc78f3c78f783de7bc3d5555555555555555555555637eecf780f3de7bcf01e78f783de3c0f7ab65fdd9e3c7bc1e3de3d55679ecf555555555555555555555555555599fbb3c7879e3de7803c78f783de7bc0f7aaaaaaaaaaaae27f7678f783c3c79e3c7bc1ef3de3d555555555555581e78f1ef07bcf7bd555555555560f1e3de0f79ef5555555559e3d555555555555555559ef3c01e3de0f0f1e78f1ef7aaaaaaaac0f3cf55560f3d56f555555555678f783c7acf5555555555555555555555555558f1e7edf55555).1
private def s211 : State := .scan 6262058187 12203724800 79 3
private def z211 : Certificate := (decode 4096 0x78f0f3de7bc3cf7aaed7f76001ef3de07bd5555555acfeecf078f1ef07bcf781eaaaaaaaaaaae27f76f03c78f3c78f783de7bc7aaaaaaaaaaaaaac3c79e3c7bc1ef3de3d55555555555558f078f1ef07bcf7aaaaaaaaacf03de0f7bd555558f79eaaaaaaaaaaaaaaaaaaaaaaaaaacf1e1e1e3cf1e3de0f79ef03deaaaaaaaaaaaaabb1fdd9ef3c01e3de0f78f1e78f1ef07bcf7bd5555555555555555559e3de0f0f1e79eaaaab03cf3d55583deadeaaaaaaaaaaaaaaab1ef0f783de3c79e3c7bc1ef3de3d55555555555555555a0feec01e3de0f78f1e78f1ef07bcf7aaaaaaaaaaaaaaaaaacf0f07bc78f3c78f7bd55555555555bc0f1e3cf3d55555878f3cf5555581e7bd5561edeaaaaaaaaaaaaaaacf7800f1ef07bc78f3cf555555555559e3de0f3d9eaaaaaaaaaac01e1e0f7aaab787aaaaacf1ef555555555555555).1
private def s212 : State := .scan 5747368473 11214233600 101 3
private def z212 : Certificate := (decode 4096 0x79ef03c0f55555557f3fbb3de7800f78f1e78f1ef07bcf78f5555555555555556c3fbb3c7bc1e1e3cf1e3def5555555581e78f1ef7aaaaaab078f1ef7aaaaacf1eaaaaaaaaaaaaaaaaab1ef0f3c78f783de7bc0f5555555555557e3fbb00f07bc78f3c78f783de7bdeaaaaaaaaaaaaaaac87f7678783de3c79e3c7bc1ef3deaaaaaaaaaaaaaaade078f1e78f1ef7aaaaaaaab0f1e78f1ef7aaaaaaaac0f3c78f7bd55555583cf559e3d555555555555555559ef001e3de0f78f1e78f1ef07bcf7aaaaaaaaaaaaaaaaaacf1ef07878f3cf5555581e79eaaac1e7aadeaaaaaaaaaaaab0078783de3c79e7aaaaaaaab781e3c7bd55561e3deaaacf55555559e1e0f7bd5556f3d5555555555).1
private def s213 : State := .scan 85781619 164915200 67 4
private def z213 : Certificate := (decode 4096 0xf079ef3de780f3c7bc1ef0f8afeec01eaaf17f76781ef3de3d55559cfeec7bc0f3def5563deacf7955555555555555555555555555599fbb0f1e1e7bcf79e03cf03dead97f76f007bcf781eaaaaaaf67f76783de7bc0f5555555733fbb1e1e3c7bc1ef3de3d555555555a4feecf03de0f79ef7aaaaaaac7bc0f7adeaaaaaaaaaaaaaaaaaaaaaaaaaaac4fdd9e3c3c7eaaaaaaaacf0fab078f0f07bc1ef1e3cf1e3de0f79ef03d555555555555555555683fbb3de7803c7bc1ef1e3cf3d5555555555678f783cf6f55555555555558f780f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaab5bf7600f1ef07bc78f3cf555555555559e1e0f78f1e7bd55555556f03deb3dbd5555555555559ef001e3de0f78f1eaaaaaaaab3c7bdeaaaaaab0078f556f555555555555678f0f07bcf00f6f5555556f58f780f556f555bd555555555).1
private def s214 : State := .scan 85781619 164915200 47 4
private def z214 : Certificate := (decode 4096 0x1e3de3cf3d83c7bc1ef3de7aaaaaaaaca7f7678f0f3c03cf1ef07bc78f3c7aaaaaaaaaaaaaab1bf767bcf0078f783de3c79e3d555555555559e3de0f0f1e79eaaaab01e7ad27f7679eaaac1e7aadeaaaaaaaaaaaaaaaaaaaaaaaaaaad5f763c7bc7bcf1ef07bc78f3c78f783de7bd555555555555555556f7eecf1e03cf1ef07bc78f3c78f783def555555555555555555555b5fbb07bcf79e03cf1ef07bc78f3c78f783cfe2feecf3dbd555555555555555555555555585fbb3c7879e3de78079ef03d5555fcfeecf1ef078f1e78f1ef07bcf7bd5555555555598feec0f3c78f783de7bd555555555583c78f783def555555559e3d555555555555555559ef3c01e3de0f0f1e79eaaaab03cf3d55583cf559e7aaaaaaaaaaacf1ef0780f3deaab07bd5bd55580f6f55bd5555555555555555555555556f1f55555).1
private def s215 : State := .scan 2767149 5153600 31 5
private def z215 : Certificate := (decode 4096 0x1e3cf79e3deaaaaab1ef3c7879ef3de780f3c7bc0f3c7aab09fdd8f3deabf1fdd81e7bd5560f7ab3cf55555555555555555555555b1fbb3debf55558f1fac79e3cf555598f3d5661eb1e3df55563c01e79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaab4bf76079ef3de780f3c7bc1ef55555555555555767eecf1e1e78f7bd56f5555555556783c7879ef3de780f3cf555555555555589fbb3c7879ef7aaaaaaaac1e7aadeaaaab0781e3c3cf79ef7aaaaaaaacf3d55583d6f555678f5bd55560781e3c3cf79ef5555555679eaaac1eb7aaab3c3d5bd5558f555555555).1
private def s216 : State := .scan 80247321 154608000 71 4
private def z216 : Certificate := (decode 4096 0x1e0f0f3de7bcf01e78f783de3c3def5c2feecf1e3de7aaaaaaaaaaaaaaaaaaaaaaaaf4fdd9e3c3cf1ef3c01e78f1ef07bcf7bd5555555557e3fbb3c7bc1e1e3cf1e3def5555555581e78f1ef7aaaaaab079eab3cf555555555555555559ef3c01e3de0f0f1e79eaaaab03cf7aaac1ef56f555555555678f783cf6f5555555555555555555583c7879e3de7807bc1ef1e3cf1e3de0f79ef555555555555555783fbb3c7bc1e1e3cf3d555563c1e7aacf3d555555555555555567bcf0078f783c3c7aaadeaaaaaacf55555555555559e3c3cf1ef3d55bd55555555).1
private def s217 : State := .scan 80247321 154608000 61 4
private def z217 : Certificate := (decode 4096 0xf1e3cf1e3de0f79ef3d55555555556e3fbb3c3de0f78f1e78f1ef07bdeaaaaaaaaaaaaaaae07f7600f3c7bc1ef1e3cf1e3de7aaaaaaaaaaaaaaaaae6fdd9e3c3cf1ef3c079e3de0f787bdeb85fdd83de7bd55dcfeecf1eaaaaaaaaaaaaaaaaacf79e00f1ef07878f3c78f7bd55555556079e7aaab079eab3cf555555555559e3de0f01e7bd5560f7ab7aaab00f7ab7aadeaaaaaaaaaaaaaaaaaaaaaaaac1e780f3c7bc1ef1e3cf1e3de7aaaaaaaaaaaaaaaaaafafdd87bcf79e03cf1ef07bc78f3c78f783de7aaaaaaaaaaaaaaaaaaaaaaaae2fdd9e3c3cf1ef3c03c0f555a2feecf1ef07879e3c7bc1ef3deaaaaaaaaab71fdd81e78f1ef07bdeaaaaaaaaac1e3c7bdeaaaab3c7aaaaaaaaaaaaaaaaab3de7803c7bc1e1e3cf3d55556079e7aaab079eab7aaaaaaaaab3c7bc1e03cf7aaac3dbd55581ef55bd555555555555555555555567d55).1
private def s218 : State := .scan 2767149 5153600 23 5
private def z218 : Certificate := (decode 4096 0x1e79ef3c78f79e3c3cf79ef3c079e3de0f783dc4feec1eb7aaaaaaaaaaaaaaaaaaaaaf8fdd8f78f3c7879ef3de7803deb89fdd9e3de0f0f1e7aaaac0f563deaaaaaaaaaaaaaaaaaaaaaabc3f767879e3c3cf79ef3c03c1ef1e3cf555555590feecf1ef079ecf5555555555555555555560f1e1e78f1e7bd55598feecf79e00f1ef07bc78f3d555555555678f783cf6f555555555555555555678f0f3c7bcf0078f783deaaaaab3c7bc1e7b3d55555555555567bcf0078f79eaaab7aaaaaaaaaaaaaaaaaaaaaaab07dd8f78f3de78f7aaaaaab78f1e7bcf79e03cf1ef07bc78f55555555555555555767eecf79e3c79faaaaaaaadf55).1
private def s219 : State := .power 189 320 11 3 5
private def z219 : Certificate := (decode 4096 0x1ef67bcf0f63d63deaaaaab5dd99ef3c7bc79ef07bc1ef5555a0feecf1e1e3cf79e03cf1ef55555555563de780f3c7bd5555555567bcf007acf0f6f55555555555555555555558beed7eab5dd9e3cf79ef7aaaabb3f766f3c7bc7bde7bc0f03cf79e3de0f1e3c7bc7bd5555555555555555555556f3fbb3de78f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaacc7f763cf783de3c79e3c7bc1ef3de0781e7bcf1ef078f1e3c3deab0f67aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab41fdd9e3c3cf3f55555555555558beecf1f5556bbb).1
private def s220 : State := .power 189 320 11 1 5
private def z220 : Certificate := (decode 4096 0x7f379ef1ef1e7bc79e3c3cf7aaaaaaaaaaaab97dd9bc7bdef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaacd3fdd8f3efd555572fbb33f3eaab).1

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
  fcheck_sound z5 s5 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h6 : s6.Closed :=
  fcheck_sound z6 s6 [s3,s4,s5] ⟨h3,⟨h4,⟨h5,True.intro⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z9 s9 [s7,s8] ⟨h7,⟨h8,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h10 : s10.Closed :=
  fcheck_sound z10 s10 [s0,s2,s6,s9] ⟨h0,⟨h2,⟨h6,⟨h9,True.intro⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z13 s13 [s12] ⟨h12,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h14 : s14.Closed :=
  fcheck_sound z14 s14 [s11,s13] ⟨h11,⟨h13,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z18 s18 [s17] ⟨h17,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z21 s21 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h22 : s22.Closed :=
  fcheck_sound z22 s22 [s20,s21] ⟨h20,⟨h21,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h23 : s23.Closed :=
  fcheck_sound z23 s23 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h24 : s24.Closed :=
  fcheck_sound z24 s24 [s14,s16,s18,s19,s22,s23] ⟨h14,⟨h16,⟨h18,⟨h19,⟨h22,⟨h23,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h25 : s25.Closed :=
  fcheck_sound z25 s25 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h26 : s26.Closed :=
  fcheck_sound z26 s26 [s25] ⟨h25,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z30 s30 [s26,s27,s28,s29] ⟨h26,⟨h27,⟨h28,⟨h29,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h31 : s31.Closed :=
  fcheck_sound z31 s31 [] True.intro (by decide +kernel)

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
  fcheck_sound z36 s36 [s30,s31,s34,s35] ⟨h30,⟨h31,⟨h34,⟨h35,True.intro⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z39 s39 [s38] ⟨h38,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h40 : s40.Closed :=
  fcheck_sound z40 s40 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h41 : s41.Closed :=
  fcheck_sound z41 s41 [s24,s36,s39,s40] ⟨h24,⟨h36,⟨h39,⟨h40,True.intro⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z44 s44 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h45 : s45.Closed :=
  fcheck_sound z45 s45 [s44] ⟨h44,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z50 s50 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h51 : s51.Closed :=
  fcheck_sound z51 s51 [s50] ⟨h50,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h52 : s52.Closed :=
  fcheck_sound z52 s52 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h53 : s53.Closed :=
  fcheck_sound z53 s53 [s52] ⟨h52,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h54 : s54.Closed :=
  fcheck_sound z54 s54 [s48,s49,s51,s53] ⟨h48,⟨h49,⟨h51,⟨h53,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h55 : s55.Closed :=
  fcheck_sound z55 s55 [s43,s45,s46,s47,s54] ⟨h43,⟨h45,⟨h46,⟨h47,⟨h54,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z60 s60 [s59] ⟨h59,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h61 : s61.Closed :=
  fcheck_sound z61 s61 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h62 : s62.Closed :=
  fcheck_sound z62 s62 [s56,s57,s58,s60,s61] ⟨h56,⟨h57,⟨h58,⟨h60,⟨h61,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z66 s66 [s65] ⟨h65,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h67 : s67.Closed :=
  fcheck_sound z67 s67 [s10,s41,s55,s62,s64,s66] ⟨h10,⟨h41,⟨h55,⟨h62,⟨h64,⟨h66,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z70 s70 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h71 : s71.Closed :=
  fcheck_sound z71 s71 [s69,s70] ⟨h69,⟨h70,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h72 : s72.Closed :=
  fcheck_sound z72 s72 [s68,s71] ⟨h68,⟨h71,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z77 s77 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h78 : s78.Closed :=
  fcheck_sound z78 s78 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h79 : s79.Closed :=
  fcheck_sound z79 s79 [s78] ⟨h78,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z82 s82 [s81] ⟨h81,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h83 : s83.Closed :=
  fcheck_sound z83 s83 [s79,s80,s82] ⟨h79,⟨h80,⟨h82,True.intro⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z87 s87 [s83,s86] ⟨h83,⟨h86,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z91 s91 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h92 : s92.Closed :=
  fcheck_sound z92 s92 [s89,s90,s91] ⟨h89,⟨h90,⟨h91,True.intro⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z100 s100 [] True.intro (by decide +kernel)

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
  fcheck_sound z103 s103 [s102] ⟨h102,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h104 : s104.Closed :=
  fcheck_sound z104 s104 [s103] ⟨h103,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h105 : s105.Closed :=
  fcheck_sound z105 s105 [s104] ⟨h104,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h106 : s106.Closed :=
  fcheck_sound z106 s106 [s105] ⟨h105,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h107 : s107.Closed :=
  fcheck_sound z107 s107 [s106] ⟨h106,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h108 : s108.Closed :=
  fcheck_sound z108 s108 [s92,s95,s99,s107] ⟨h92,⟨h95,⟨h99,⟨h107,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h109 : s109.Closed :=
  fcheck_sound z109 s109 [s72,s73,s74,s75,s76,s77,s87,s108] ⟨h72,⟨h73,⟨h74,⟨h75,⟨h76,⟨h77,⟨h87,⟨h108,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z115 s115 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h116 : s116.Closed :=
  fcheck_sound z116 s116 [s114,s115] ⟨h114,⟨h115,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z120 s120 [s119] ⟨h119,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h121 : s121.Closed :=
  fcheck_sound z121 s121 [s116,s118,s120] ⟨h116,⟨h118,⟨h120,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h122 : s122.Closed :=
  fcheck_sound z122 s122 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h123 : s123.Closed :=
  fcheck_sound z123 s123 [s122] ⟨h122,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h124 : s124.Closed :=
  fcheck_sound z124 s124 [s123] ⟨h123,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h125 : s125.Closed :=
  fcheck_sound z125 s125 [s121,s124] ⟨h121,⟨h124,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h126 : s126.Closed :=
  fcheck_sound z126 s126 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h127 : s127.Closed :=
  fcheck_sound z127 s127 [s126] ⟨h126,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h128 : s128.Closed :=
  fcheck_sound z128 s128 [s127] ⟨h127,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h129 : s129.Closed :=
  fcheck_sound z129 s129 [s128] ⟨h128,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h130 : s130.Closed :=
  fcheck_sound z130 s130 [s129] ⟨h129,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h131 : s131.Closed :=
  fcheck_sound z131 s131 [s130] ⟨h130,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h132 : s132.Closed :=
  fcheck_sound z132 s132 [] True.intro (by decide +kernel)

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
  fcheck_sound z136 s136 [s135] ⟨h135,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h137 : s137.Closed :=
  fcheck_sound z137 s137 [s132,s133,s134,s136] ⟨h132,⟨h133,⟨h134,⟨h136,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h138 : s138.Closed :=
  fcheck_sound z138 s138 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h139 : s139.Closed :=
  fcheck_sound z139 s139 [s138] ⟨h138,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z143 s143 [s142] ⟨h142,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h144 : s144.Closed :=
  fcheck_sound z144 s144 [s137,s140,s143] ⟨h137,⟨h140,⟨h143,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h145 : s145.Closed :=
  fcheck_sound z145 s145 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h146 : s146.Closed :=
  fcheck_sound z146 s146 [s145] ⟨h145,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z149 s149 [s148] ⟨h148,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z152 s152 [s151] ⟨h151,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z157 s157 [s156] ⟨h156,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h158 : s158.Closed :=
  fcheck_sound z158 s158 [s157] ⟨h157,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h159 : s159.Closed :=
  fcheck_sound z159 s159 [s144,s149,s158] ⟨h144,⟨h149,⟨h158,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h160 : s160.Closed :=
  fcheck_sound z160 s160 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h161 : s161.Closed :=
  fcheck_sound z161 s161 [s160] ⟨h160,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h162 : s162.Closed :=
  fcheck_sound z162 s162 [s161] ⟨h161,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h163 : s163.Closed :=
  fcheck_sound z163 s163 [s109,s113,s125,s131,s159,s162] ⟨h109,⟨h113,⟨h125,⟨h131,⟨h159,⟨h162,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z166 s166 [s163,s165] ⟨h163,⟨h165,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z171 s171 [] True.intro (by decide +kernel)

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
  fcheck_sound z177 s177 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h178 : s178.Closed :=
  fcheck_sound z178 s178 [s167,s168,s169,s170,s171,s172,s173,s174,s175,s176,s177] ⟨h167,⟨h168,⟨h169,⟨h170,⟨h171,⟨h172,⟨h173,⟨h174,⟨h175,⟨h176,⟨h177,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z181 s181 [s179,s180] ⟨h179,⟨h180,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z187 s187 [s185,s186] ⟨h185,⟨h186,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z190 s190 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h191 : s191.Closed :=
  fcheck_sound z191 s191 [s189,s190] ⟨h189,⟨h190,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h192 : s192.Closed :=
  fcheck_sound z192 s192 [s191] ⟨h191,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h193 : s193.Closed :=
  fcheck_sound z193 s193 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h194 : s194.Closed :=
  fcheck_sound z194 s194 [s178,s187,s192,s193] ⟨h178,⟨h187,⟨h192,⟨h193,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h195 : s195.Closed :=
  fcheck_sound z195 s195 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h196 : s196.Closed :=
  fcheck_sound z196 s196 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h197 : s197.Closed :=
  fcheck_sound z197 s197 [] True.intro (by decide +kernel)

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
  fcheck_sound z200 s200 [] True.intro (by decide +kernel)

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
  fcheck_sound z203 s203 [s195,s196,s197,s198,s199,s202] ⟨h195,⟨h196,⟨h197,⟨h198,⟨h199,⟨h202,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h204 : s204.Closed :=
  fcheck_sound z204 s204 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h205 : s205.Closed :=
  fcheck_sound z205 s205 [s204] ⟨h204,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h206 : s206.Closed :=
  fcheck_sound z206 s206 [] True.intro (by decide +kernel)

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
  fcheck_sound z210 s210 [s208,s209] ⟨h208,⟨h209,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z214 s214 [s213] ⟨h213,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h215 : s215.Closed :=
  fcheck_sound z215 s215 [s206,s210,s214] ⟨h206,⟨h210,⟨h214,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h216 : s216.Closed :=
  fcheck_sound z216 s216 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h217 : s217.Closed :=
  fcheck_sound z217 s217 [s216] ⟨h216,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h218 : s218.Closed :=
  fcheck_sound z218 s218 [s215,s217] ⟨h215,⟨h217,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h219 : s219.Closed :=
  fcheck_sound z219 s219 [s203,s205,s218] ⟨h203,⟨h205,⟨h218,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h220 : s220.Closed :=
  fcheck_sound z220 s220 [s67,s166,s194,s219] ⟨h67,⟨h166,⟨h194,⟨h219,True.intro⟩⟩⟩⟩ (by decide +kernel)

private theorem close0 : (State.power 189 320 11 1 5).Closed := h220

end OddWeirdThreeNineElevenCertificateArithmetic

private theorem sameNumbers {oldN : List (ℕ×ℕ) → ℕ}
    (step : ∀ x xs, oldN (x::xs) = x.1^x.2*oldN xs) (empty : oldN [] = 1)
    (xs : List (ℕ×ℕ)) : oldN xs = OddWeirdThreeNineElevenCertificateCoordinates.number xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih => rw [step,OddWeirdThreeNineElevenCertificateCoordinates.number_cons,ih]

private theorem sameDivisorSums {oldS : List (ℕ×ℕ) → ℕ}
    (appendEq : ∀ xs ys, oldS (xs++ys) = oldS xs * oldS ys) (empty : oldS [] = 1)
    (one : ∀ x, oldS [x] = OddWeirdThreeNineElevenCertificateCoordinates.divisorSum [x])
    (xs : List (ℕ×ℕ)) : oldS xs = OddWeirdThreeNineElevenCertificateCoordinates.divisorSum xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih =>
    calc
      oldS (x::xs) = oldS [x]*oldS xs := appendEq [x] xs
      _ = OddWeirdThreeNineElevenCertificateCoordinates.divisorSum [x] *
          OddWeirdThreeNineElevenCertificateCoordinates.divisorSum xs := by rw [one,ih]
      _ = _ := (OddWeirdThreeNineElevenCertificateCoordinates.divisorSum_append [x] xs).symm

private theorem sameTerminalSums {oldS : ℕ → ℕ → ℕ}
    (step : ∀ p e, oldS p (e+1) = p*oldS p e+1) (empty : ∀ p, oldS p 0 = 1)
    (p e : ℕ) : oldS p e = OddWeirdThreeNineElevenCertificateTerminal.powerSum p e := by
  induction e with
  | zero => exact empty p
  | succ e ih => rw [step,OddWeirdThreeNineElevenCertificateTerminal.powerSum_succ_mul,ih]

private theorem transport (h : (OddWeirdThreeNineElevenCertificateArithmetic.State.power 189 320 11 1 5).Closed) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  change OddWeirdThreeNineElevenCertificateArithmetic.Power 189 320 11 1 5 at h
  intro a aLower
  have run := h a aLower
  intro xs hlen q e hexp fits candidate
  have localFits : OddWeirdThreeNineElevenCertificateCoordinates.TailFits (11 + 2) (xs ++ [(q,e)]) := by
    generalize hp : ((11 + 2):ℕ) = p at fits ⊢
    generalize ht : xs ++ [(q,e)] = factors at fits ⊢
    clear hp ht
    induction factors generalizing p with
    | nil => trivial
    | cons head rest ih =>
      rcases head with ⟨r,k⟩
      rcases fits with ⟨lower,large,prime,odd,pos,tail⟩
      exact ⟨lower,large,prime,odd,pos,ih _ tail⟩
  have numberEq := sameNumbers OddWeirdThreeNinePrimeAfterSevenSplitCoordinates.number_cons (by rfl) xs
  have coordinateSumEq (p a : ℕ) := (OddWeirdThreeNinePrimeAfterSevenSplitCoordinates.powerSum_eq_sum p a).trans
    (OddWeirdThreeNineElevenCertificateCoordinates.powerSum_eq_sum p a).symm
  have divisorEq := sameDivisorSums OddWeirdThreeNinePrimeAfterSevenSplitCoordinates.divisorSum_append (by rfl) (by
    rintro ⟨p,a⟩
    exact congrArg (fun s : ℕ => s*1) (coordinateSumEq p a)) xs
  have terminalEq := sameTerminalSums OddWeirdThreeNinePrimeAfterSevenSplitTerminal.powerSum_succ_mul (by intro p; rfl) q e
  obtain ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩ := candidate
  simp only [numberEq,divisorEq,terminalEq,coordinateSumEq]
    at noSubset lo deficient primeEq size positive small
  exact run xs hlen q e hexp localFits ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  exact transport OddWeirdThreeNineElevenCertificateArithmetic.close0
