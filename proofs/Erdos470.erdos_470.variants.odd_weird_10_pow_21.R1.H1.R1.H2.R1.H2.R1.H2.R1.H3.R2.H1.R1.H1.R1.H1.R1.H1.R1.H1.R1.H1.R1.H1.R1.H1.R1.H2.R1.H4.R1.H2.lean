import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1

/-!
This finite certificate rules out unrepresented positive excess below 147.
The rule uses exact proper-prefix residues and the divisor sum, with each
remaining arithmetic branch checked by the kernel.

Research by Maurizio Parton with Codex. Uses the coordinate lemmas from
#15985 and the arithmetic criterion of the direct ancestors.
-/

namespace OddWeirdThreeNoFiveCertificateCoordinates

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


end OddWeirdThreeNoFiveCertificateCoordinates

namespace OddWeirdThreeNoFiveCertificateCoordinates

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

end OddWeirdThreeNoFiveCertificateCoordinates


/-
Exception classification for the valuation-15 odd primitive-abundant slice.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The sound search calculus is adapted from the verified OddWeirdThreeNoFiveCertificateCoordinates.Core
module (itself extending H4, PR #149992). Here the rejected predicate excludes
the listed cofactor values, and a new terminal rule recognizes those values.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdThreeNoFiveCertificateCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdThreeNoFiveCertificateCoordinates

namespace OddWeirdThreeNoFiveCertificateCoordinates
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

end OddWeirdThreeNoFiveCertificateCoordinates

namespace OddWeirdThreeNoFiveCertificateCoordinates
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

end OddWeirdThreeNoFiveCertificateCoordinates






namespace OddWeirdThreeNoFiveCertificateIntervals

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


end OddWeirdThreeNoFiveCertificateIntervals

namespace OddWeirdThreeNoFiveCertificateResidues

open OddWeirdThreeNoFiveCertificateIntervals Finset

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

end OddWeirdThreeNoFiveCertificateResidues


namespace OddWeirdThreeNoFiveCertificateTerminal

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

end OddWeirdThreeNoFiveCertificateTerminal

namespace OddWeirdThreeNoFiveCertificateArithmetic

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

end OddWeirdThreeNoFiveCertificateArithmetic

namespace OddWeirdThreeNoFiveCertificateFloors

open OddWeirdThreeNoFiveCertificateCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdThreeNoFiveCertificateArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdThreeNoFiveCertificateArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdThreeNoFiveCertificateFloors

namespace OddWeirdThreeNoFiveCertificateFloors

open OddWeirdThreeNoFiveCertificateCoordinates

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

end OddWeirdThreeNoFiveCertificateFloors

namespace OddWeirdThreeNoFiveCertificateFloors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdThreeNoFiveCertificateArithmetic.primeTest p = true := by
  change (if OddWeirdThreeNoFiveCertificateArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdThreeNoFiveCertificateArithmetic.primeTest p = true
  by_cases test : OddWeirdThreeNoFiveCertificateArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdThreeNoFiveCertificateArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdThreeNoFiveCertificateArithmetic.primeTest_true]
  · exact OddWeirdThreeNoFiveCertificateArithmetic.primeTest_true p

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

end OddWeirdThreeNoFiveCertificateFloors

namespace OddWeirdThreeNoFiveCertificateArithmetic

open OddWeirdThreeNoFiveCertificateCoordinates OddWeirdThreeNoFiveCertificateFloors Finset

private def Candidate (b s q e : ℕ) : Prop :=
  (¬ ∃ S⊆b.divisors,∑ d∈S,d = s*OddWeirdThreeNoFiveCertificateTerminal.powerSum q e-2*(b*q^e)) ∧
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdThreeNoFiveCertificateTerminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdThreeNoFiveCertificateTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdThreeNoFiveCertificateTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdThreeNoFiveCertificateTerminal.powerSum q e := by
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

private theorem close_common {a b n s p r : ℕ} (check : OddWeirdThreeNoFiveCertificateResidues.closed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*OddWeirdThreeNoFiveCertificateTerminal.powerSum q e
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
  exact candidate.1 (OddWeirdThreeNoFiveCertificateResidues.closed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

private theorem close_gcd {n s p r : ℕ} (check : OddWeirdThreeNoFiveCertificateResidues.closed n s=true) : Search n s p r :=
  close_common check (dvd_refl _) (dvd_refl _)

private theorem close_power_gcd {n s p e r : ℕ} (check : OddWeirdThreeNoFiveCertificateResidues.closed n s=true) : Power n s p e r := by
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
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdThreeNoFiveCertificateTerminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdThreeNoFiveCertificateTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdThreeNoFiveCertificateTerminal.checkTerminal_sound check current.2.1 current.2.2.1.le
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
  OddWeirdThreeNoFiveCertificateResidues.closed n s || OddWeirdThreeNoFiveCertificateTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdThreeNoFiveCertificateTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdThreeNoFiveCertificateTerminal.lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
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
      OddWeirdThreeNoFiveCertificateResidues.closed n s || decide (10^21 ≤ n*cachedMinimum p (r+1)) || decide (2*n ≤ s) ||
      decide (1<p ∧ s*cachedNumerator p (r+1) ≤ 2*n*cachedDenominator p (r+1))
  | .power n s p e r =>
      OddWeirdThreeNoFiveCertificateResidues.closed n s || decide (0<p ∧ 10^21 ≤ (n*p^e)*cachedMinimum (p+2) (r+1)) ||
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

end OddWeirdThreeNoFiveCertificateArithmetic


namespace OddWeirdThreeNoFiveCertificateArithmetic

open OddWeirdThreeNoFiveCertificateCoordinates OddWeirdThreeNoFiveCertificateFloors ArithmeticFunction Finset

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
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdThreeNoFiveCertificateTerminal.powerSum q e := by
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
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdThreeNoFiveCertificateTerminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdThreeNoFiveCertificateTerminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  apply branches _ slotsLo slotsHi allowedHere ys rfl q e repeatPower fits
  simpa only [num,sumB] using candidate

end OddWeirdThreeNoFiveCertificateArithmetic

namespace OddWeirdThreeNoFiveCertificateArithmetic
open OddWeirdThreeNoFiveCertificateCoordinates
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
  #[(0x5555,2), (0xaaaa,2), (0x55555555,4), (0xaaaaaaaa,4), (0x5555555555555555,8), (0xaaaaaaaaaaaaaaaa,8), (0xc18,2), (0x1830,2), (0x55555555555555555555555555555555,16), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16), (0x3060,2), (0xc60,2), (0x630,2), (0x555555,3), (0x1860,2), (0xaaaaaa,3)],
  #[(0x618,2), (0x6183,2), (0x3180,2), (0xc183,2), (0x3186,2), (0x618c,2), (0xc306,2), (0x1863,2), (0x18c,2), (0xc18c,2), (0xc618,2), (0xc603,2), (0xc0c,2), (0xc063,2), (0x8630,2), (0xc060,2)],
  #[(0x5555555555,5), (0x60c,2), (0x1bd5,2), (0x183,2), (0xaaaaaaaaaa,5), (0x30c,2), (0xc030,2), (0x3183,2), (0x603,2), (0x5555555555555555555555555555555555555555555555555555555555555555,32), (0x180c,2), (0x60c18,3), (0xc181,2), (0xc3,2), (0x180,2), (0x55555555555555,7)],
  #[(0x555555555555,6), (0xc186,2), (0x3063,2), (0xc180,2), (0x61830,3), (0xdea,2), (0x63018,3), (0x6180,2), (0xaaaaaaaaaaaaaa,7), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,32), (0xaaaaaaaaaaaa,6), (0xc300,2), (0x3030,2), (0xc0c3,2), (0x18630c,3), (0xc60c,2)],
  #[(0xfdd8,2), (0xfbb0,2), (0xf555,2), (0x618c30,3), (0x186,2), (0x30c18,3), (0xc3186,3), (0xf55555,3), (0x18630,3), (0xfeec,2), (0x180c60,3), (0x7aaa,2), (0x30c618,3), (0x7aaaaa,3), (0x60c60,3), (0x30c0,2)],
  #[(0x6181,2), (0x181,2), (0x618303,3), (0xc31860,4), (0xaaaaaaaaaaaaaaaaab,9), (0x63060,3), (0xd555,2), (0xc318,2), (0x6f55,2), (0xeaaa,2), (0xf5555555,4), (0x1860c0,3), (0xbd55,2), (0x618c3,3), (0x183063,3), (0x618c300,4)],
  #[(0x7eec,2), (0xf555555555,5), (0x180c18,3), (0x79ef,2), (0xdeaa,2), (0xc1831830,4), (0x60,2), (0x555555555555555555555555555555555555555555555555,24), (0xc3060c60,4), (0x30c6180,4), (0xc6031830,4), (0xfbb3,2), (0xf760,2), (0xf3de,2), (0x7aaaaaaa,4), (0x3c78,2)],
  #[(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,24), (0xd55555,3), (0xc18630,3), (0x7f76,2), (0xcf1e,2), (0x7aaaaaaaaa,5), (0xeaaaaa,3), (0x60c3060,4), (0x555555555555555556,9), (0x318630,3), (0xc03,2), (0xc183180,4), (0x183060,3), (0xbd5555,3), (0xc1860c0c,4), (0xe7bc,2)],
  #[(0xf55555555555,6), (0xc60c18,3), (0xc6031863,4), (0xf79e,2), (0xc0c18,3), (0xc79e,2), (0x18630c18,4), (0x18c063,3), (0xc18186,3), (0x318060,3), (0xfdd9,2), (0x6f5555,3), (0x600,2), (0xdeaaaa,3), (0x3180c0,3), (0xbd555555,4)],
  #[(0x79e3,2), (0x618c03,3), (0x5860,2), (0x630c6,3), (0xc18c063,4), (0x30603,3), (0xc6030,3), (0x306060,3), (0x63018c,3), (0x7aaaaaaaaaaa,6), (0x37aa,2), (0xc180,3), (0x3de0,2), (0x3f76,2), (0xdd86,2), (0xaaaaaaaaaaaaaaaaac,9)],
  #[(0x6300,2), (0x6f55555555,5), (0x7bcf,2), (0x30c6183,4), (0x18630c0,4), (0xbd55555555,5), (0xd5555555,4), (0xe78f,2), (0xeaaaaaaaaa,5), (0x3d55,2), (0xf555555555555555,8), (0xd555555555,5), (0xc18183,3), (0xf1ef,2), (0x78f0,2), (0xf3c7,2)],
  #[(0xc60300,3), (0x3fbb,2), (0xc1818630,4), (0x3018,2), (0xdeaaaaaa,4), (0x3c7b,2), (0xf766,2), (0xf1e3,2), (0xc030,3), (0x6f555555,4), (0x618c06,3), (0xc060c18c,4), (0xc183180c,4), (0x80c0,2), (0x6183063018,5), (0x60c0c3,3)],
  #[(0xc61830,3), (0x3d5555,3), (0xc3063,3), (0x30c18c,3), (0x306,2), (0xeaaaaaaa,4), (0xc31806,3), (0xc3060618,4), (0xc0600c3186,5), (0x18030c618,5), (0x60c18c,3), (0x5618,2), (0xdeaaaaaaaa,5), (0xff76,2), (0xde3c,2), (0x7aaaaaaaaaaaaaaa,8)],
  #[(0xf783,2), (0x1bd555,3), (0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555,64), (0xf5555555555555,7), (0x37aaaa,3), (0x618c3063,4), (0x618300,3), (0xaaaaaaaaaaaaaaaab0,9), (0x6030,2), (0xaaab,2), (0xc3180c,3), (0x18c306,3), (0xc181860,4), (0x18186,3), (0xc6183180,4), (0x618186,3)],
  #[(0xc181830,4), (0xc603183,4), (0x6183180,4), (0x8f1e,2), (0xc1830630,4), (0xbf76,2), (0xc0c06,3), (0x18030c6180,5), (0xc3060,3), (0xc6018,3), (0x3060c18c,4), (0x1860c0c3,4), (0x619e,2), (0x3018c,3), (0x3de3,2), (0x7aaaaaaaaaaaaa,7)],
  #[(0x618c30630,5), (0xc60300618c30,6), (0x55555555555555555555555555,13), (0x18630c18c,5), (0xc030c6183,5), (0x3180c018630c,6), (0xc31860c60,5), (0xf1e1,2), (0xf767,2), (0x18c0,2), (0x1bd55555,4), (0xc31860c603,6), (0xc180c,3), (0x300,2), (0xbd56,2), (0x183063060,5)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .scan 2560383 4915200 47 5
private def z0 : Certificate := (decode 4096 (inflate 101 0x74f7b987aec4035de55433de70ac2f9d8780c06b850fd915bde220d70af6b2b7ce80c060d70af6ecb5cec1c60deccab0c10a6033cf06fb72fb3bc4031ed876e584b11e0d77954c0de7a960df209b98180cf3c6e4ad0718b9d56067a9874a6085185d837ae20cf6d530e3f24c063af4df2f)).1
private def s1 : State := .scan 3551499 6758400 61 5
private def z1 : Certificate := (decode 4096 (inflate 148 0xe765c7a561bbba26d52b35ddd1607954ad995830e2c061e0dd0c1e80ac0de0c0f4056113ab27a06ab9180c3c1b6183e00581ba181f002c19d6f038b4a0f4b75606d9e5537c80b00c001eeac8da0cb11e0d70a1e02ac0db0c0f01560cdb7ab404b11e0d77954c0de7a960ceb781c5a507b6afb2c8c14f3795775583021463619edaa581bff832ecad15a0e300db79560c7b3d4ac0c7b3d4b7a63065c6ffe3d2c5d74d55832450d)).1
private def s2 : State := .scan 3881871 7372800 61 5
private def z2 : Certificate := (decode 4096 (inflate 100 0xaf03cf56ed07100d70a1e02b060a1d54acc0445860177c00ba5f5df71bc18a5aac18f6b098215113db57d9b455f719f585ec83b00c1ba19e0c1bb2ace6f788c9436de55831ed613042a227b6ac447a56ad64981163d9e95ba89de201ae141d5b96f5c795a0e3063ab78ab00c3d4ad47)).1
private def s3 : State := .scan 4872987 9216000 61 5
private def z3 : Certificate := (decode 4096 (inflate 102 0x21c615e0dd0c0f811eac1060c1bc1ae141eacc56085444f063ab4440fd9cccef10f06f062eaabee37831c130a3cb7ab40620187b6dfe154b067e850c3d86f620c1837835c287922c3100c079551b6b6a960ceb781aae47451850bfc1976f1560c780aaef406880cdb6d533c3d5831acac1ed47)).1
private def s4 : State := .scan 82593 153600 61 6
private def z4 : Certificate := (decode 4096 (inflate 99 0x1820e336f06d86036ac810d1c03aad36f78883caa59752ae43a933aa960cfd095b89280c186b2ac18185d4ab3d2ac0c7b3d2b066dbd35481e6f2de9b9606f3669863dae20cf6d533c3d590a31b6f4c809623f737dec4183135619edaa581bffa8fcbea2c0319a56d6586036b3d4b756)).1
private def s5 : State := .scan 82593 153600 43 6
private def z5 : Certificate := (decode 4096 (inflate 116 0x1dd079071837836c307c81e341fba0c060d70af750f0a0185c28301835c2bc19eacadc40306d8678306010d1c1819d6eaa618f57b2f2b0f00e86fba0c060d70a7986079c2ac02bc3c6fc1e5a6faee0da9c974cb06170a0e4a1b6181e02ac18185d4ab1ec08adc4880dd0c1e80b0c7a9e81f1c6ffec018df5d9b78ee846060becfb00)).1
private def s6 : State := .power 3591 6400 23 1 6
private def z6 : Certificate := (decode 4096 (inflate 105 0x7879b6060c756dd98ebc0cba9567879b18783747c18306f06bbe60bb775d0183c19b6036c33db54b85f5df71bcadd42ae881b619eeacf9a0cf1bc1bc6abc9f9e8e0df4b92838c1bd2286a1a3830379e9595a2b7100c19765690c3d9799d637f7ba3c1ae38b018f6c31eaf6605e5f3b0fdd90f1eeb2ab)).1
private def s7 : State := .scan 3228309 6144000 67 5
private def z7 : Certificate := (decode 4096 (inflate 99 0x7f47aea55a6def520f06d860f801606e8607c0324c1acb3e40809623c1ae143c05581b6181e02ac19b678aaccb8dd0da9e5bd6b8830f2cdaa5bd5a1a46030f06ec8c15eba960c143aa9583781ab32e374f2a9863dae20c7bfead1620d2a3d96def58431ecf4ab031ecf4adbb2b061b9)).1
private def s8 : State := .scan 3228309 6144000 43 5
private def z8 : Certificate := (decode 4096 (inflate 156 0x7dbdee8678306b2ab25bdf40c0679e0de0c0f40d5c4fcf0f214675e0dd0c0f9015c8eee8fb019e7837832eaac8518d86783051cc0de3d2ac187a67de0f1b70787a0e306f06d860f9838682c38b01836c33c1be40608518578374301e48abee3050eaa563d796f55ecbcac3c0601bee8392878f4ab6dbdcc28601b3e007db00c3deac183c3100d70a0eac5683d2d60c17549158068e0c0de0c0f40560c143aa9595a2b41c60c15eba966d59018c3f0d)).1
private def s9 : State := .scan 264200643 506880000 61 4
private def z9 : Certificate := (decode 4096 (inflate 127 0xc1ae15e0c03c181bc915acfcf0180c1b619e0c03c18baa48ab49db214615e0dd0c036f4eb8e374300066d5dcf59ed474f4e9601878621e0de0c03c19cf745020c1837835c2807bce9618883182c8ae77e7802edbb2b2154b56ea1577a0301836c33c18002bd2e03ddcde9d45a6860060cee392a6ac259595bc0d5723a28c00d474303e019260d6768ab8345dad80)).1
private def s10 : State := .scan 273156597 523776000 67 4
private def z10 : Certificate := (decode 4096 (inflate 123 0x30e2c063db0cf0601e6dcf5058fb019e78378300e8f30bb5d53a55c1a55222fb7d760c03066b2f6a01803db4581801833ab171bebbbd36ee39260508b06f9821a46031eb853d3b0c669583d31b5661926047c1833b89b6c10a060cee392a6ab20e06a3a180f0155c1b5259d42c20fb39dee7ad8bc951cc113ab2181f002c18dad6e55c1a54f67a96dad61)).1
private def s11 : State := .scan 4477977 8448000 67 5
private def z11 : Certificate := (decode 4096 (inflate 96 0x3041f66c7552b80f6c8cd2d5eefcf497a25e6faec180033aa99f30c93023a0c00e3d0c0c0f2a95830a6ac0c0c1acb0c0f01560c5d63d8115b89288751d0c0c0f2a95942418181e552b1e9560c7b56b253d6db5ac28691fb4614d8b07954b7552c0ceb7556d22d422b03cb756)).1
private def s12 : State := .scan 4894533 9216000 61 5
private def z12 : Certificate := (decode 4096 (inflate 126 0x187160306d86783071284bd9815b89109aad83f9e030c5d4ab40d00c0031e95b0056838c22600c5e4a9ab089d597b209befe8ac780aac76f79bc3b1aab0dbde6e0c7a96dab20c93022c0c0f2a95830a6b0c3cb781aae47451852d6eaa618f71e56a3ef615118703061a1c9300306787ac1818088d146142ff5b957239286dbcaba6aae96b060428c37d2b3d4b756)).1
private def s13 : State := .scan 104139 192000 59 6
private def z13 : Certificate := (decode 4096 (inflate 88 0xa50c6b85741d07100c9b8c183a5eb446dcb0600f57b302b7122114968f61a56838183376560c3331603065dba89de2019371bc3d6113ab63f97422c1ee9b1f838c1828d752c1bd5a2db54ceaa5859159fdd64d5606f2b51cad222b03cb756435091e55)).1
private def s14 : State := .scan 104139 192000 43 6
private def z14 : Certificate := (decode 4096 (inflate 114 0xe9e1e060f060636a5414901c5a8eada0e201ae1403cee2568387a9ab060baa70c09bbc1838f7ad046e8678300f063d315c2eeee38dd0c0f8064983596181e713b1837836c300b851f202b19dddc71ba181f00c930daa56baab00d1c181bc1807c7a1af4dbab15adcabee31d5aea5bce160623f980fe562fc3e3ecfab20c3f00)).1
private def s15 : State := .scan 224979741 432537600 73 4
private def z15 : Certificate := (decode 4096 (inflate 85 0x123018f5c2bc18078f0f15ecbf24c063a19e0c0031e95b7655818f60c0019d54cf86e49803d4f40558301ecc0c1971bab40ef730a18319a56bbf3c0176dd95606887519d403007b691603c0587758b4a00c0f2a958f4ab061eac8c14796daba1)).1
private def s16 : State := .scan 282421377 540672000 67 4
private def z16 : Certificate := (decode 4096 (inflate 145 0x30784b13cf06f06000c6d4a8292067a960f7cf55c8c061e67aa2934fac1641eee9d86334ac033d4b1d32b41c61140045ab4592faee0d25a3f2c3d0155c86894d558301f002b41f5256914826e606044c3135ec80681110c4d602b7f2862203147c34d760180053cab0796dab304347218c00c19e07160063560c0a39621535ec8303d015844eada52c41a55371bc3d6113ab27954b030306b2cf2afb368ab83061ed61)).1
private def s17 : State := .scan 320715801 612761600 73 4
private def z17 : Certificate := (decode 4096 (inflate 99 0x3038401c79596eee604df877575502992591409070e060c3439260060cf0f583007abd9821a5b0c60060cf038b0031ab060f15580386303f59260d66c8ac86306b2ab8352ec91307954b6d5d0ef61d1a01d355706d496ee2803046a96ab063da846018ff8376460af5d4b787ac18f7d)).1
private def s18 : State := .scan 4786803 9011200 67 5
private def z18 : Certificate := (decode 4096 (inflate 94 0x1e188a2030c7712d37d770692c8a1a86000cdaa6f97a03100c9b8c183a5eb446dcb0600f57b304347214c1acb79563d811bd5600854461c0c19e9badec87b0c06d59021a3830379e95bc55841c618d559e95600604398cf52c1be9ab00648bfc3d75d3558f52b03cb756)).1
private def s19 : State := .scan 5232087 9830400 59 5
private def z19 : Certificate := (decode 4096 (inflate 118 0x2543c855411806a115c07419ec33f4563bbba7618cd2b5d53a5841e9f0e8ddb9569b7bf5a2218b0a1800336a9be6111a28c00d474303e005831b5b008691d167711bac580116ad4dcf79955f718287552b5d4b781c7d81167baab698d56763c11a92d68ac0c9b8c19f0243030037d33c0d612c403795aebb72c030f52b50a6e636a96dab8b)).1
private def s20 : State := .scan 111321 204800 43 6
private def z20 : Certificate := (decode 4096 (inflate 129 0x1af40a1d0c0c31d58b6df5dc181f0663c0d6de5019e0de0c03a1a6b03587960e3060af0601e0c568ad07a5ac182ea9c2c77a675e0dd0c03ba49158cf6ea0506031eb8578300f1e1e2bd97a26832c47835c2807bc3d581b9dbd87c837dac78aac85018f4c0b98796f0f61805d53a55830ff0d3030196f52c30e8e58061f4aa606047c32ea5baa9bcab3d2ac300f3796dab8f)).1
private def s21 : State := .scan 3591 6400 43 7
private def z21 : Certificate := (decode 4096 (inflate 102 0x181103183289e10348a5e5a2faee5b3ea242c62bd979dac10a88c88c2bdd42ac18068e4529e1833ce9584fcf4706f8f2b00c7a56a3ef6151518e3cac19acb05d74b58305daea5bc064d068bcd61ec3d49607b58e58f7fd4231d58ac0c00185de55ff3d4b6d60f1552a552b7f645fe7ad70b6d5)).1
private def s22 : State := .scan 3907953 7372800 43 5
private def z22 : Certificate := (decode 4096 (inflate 143 0x19fc7b3913c2921e0c0c51f002eb7d77dc6f0601e0cb72ae0c0f065b98601754e9560c0f0601f0663c0d5cafcf470606f0601d3d0f584cde0c787ab0600756baa74b0838c182bc18078315a2b41c3c18ad2181f20c93022d7a6dd58acf52c19d6f9f7818361880c44b1ab00fe7a8ac0dc95d6eee9d86334ace9a1a390a60060cf0f583028f52ab684adc49a1826bd9d4a18f76e56d667788063d9ea5bb896daba1)).1
private def s23 : State := .scan 200566233 385228800 61 4
private def z23 : Certificate := (decode 4096 (inflate 110 0x1ae1403c23206c0256831b01835c2bc18078303147cbcd56085444f0600f946806063587ac3091158874163c3d583003ab5d53855c600d1c1ba19e0c03c182367b6ac1324c08b030de5611d05812131d58b063d364980069aaaf8392e9960c723a28c2203147c0b24031e95a8e56838053caba6b3e0511a2bd7fd80)).1
private def s24 : State := .scan 126063 230400 37 6
private def z24 : Certificate := (decode 4096 (inflate 97 0xcf0cb8d82be80b3e4203b143a3545601be6086065121637922c180063d2b5d5245642a223dff58775a9be98062875bf66dcac78a7a0d289f513c206914bcae177771e280f8064986d52b584c10a88c88c2bde2adfb37a0301a9ab755591580600a79567a56ba96f0f5844cf30d)).1
private def s25 : State := .scan 214398387 410910720 67 4
private def z25 : Certificate := (decode 4096 (inflate 135 0x44a589e783057a71d881a6abb0fb750187a5abc0f6c8931a8e606301d6eaa82c580d2d9b6d156db7bcde1d1bbab1a8060e25090c3d8118267c303584ac00e181ac260e250900de55db960c0a2b1e06c0034d5560f2ddc4c00067956b856003d57b2f2c18e47ed18440628f9075a236e583007b8f304cc60c1c79600116a395802edbb2b0612de0963525807957439260300de7a56bacf7ab)).1
private def s26 : State := .scan 4986009 9338880 43 5
private def z26 : Certificate := (decode 4096 (inflate 174 0xe86dab039d4b5c87dbb1e0c03e0cc037c816b41c4035c280784647b2088805c2830c5d560c090d60ad42bc0f0194478378300f8331e74ab19bdf751c1ba19e0c03c182363dae4110d1c850c6b8b0a48c246189ac0560c146ea22c009907a02c30f43d60c1754e1628f87b0c3d0b89623c20691434b40f7730fc53fbaaefca18004640d47c931b5511a28c2203147c0b241eda4580f016f491611b034d0c2ea559e9595ad2a0fda068e4c819449ac3d570601d359f02a94d61eab06185db768d862858f)).1
private def s27 : State := .scan 5794551 10813440 47 5
private def z27 : Certificate := (decode 4096 (inflate 97 0xf17046e5d8133c0d917383f0c61e29ff3e2d2d9b37a48b060018f4ad754e96107e18c2203147c83ad11b72c1818088c95ed619befe18c0fd6498359da2ac194b560796f0358183b11c8a53e1cde9d2d73b07183057a5bd3182146780aae96b0600cdab58ae15b663dff3d4b771)).1
private def s28 : State := .scan 4347 7680 31 7
private def z28 : Certificate := (decode 4096 (inflate 78 0xeab030f532fa58bbcb2bc7d47d8dc1c59819e78304cf3030f1604cf055e7960fc3185362c1e552de48ac89621ef0f5bc05590c0cba96fd9a6ac0c003b14fb429eec832b0563d2c5d74d8fd91594233a00c0de802f4b756)).1
private def s29 : State := .scan 270328401 513638400 47 4
private def z29 : Certificate := (decode 4096 (inflate 128 0x18b8e3618786200d9a6d5ce0f13fd3e29230005abd9035701def110c473a2817531f4b048f41c6131f081832ea923ba8060875abd93a5af9430008cd55877555c19806f3d553b933183071f92a6ac227565ecbcac3c06432ab6818af6606cd8f7235458ec846fd799f0c0c37922b06123a5b7a70ac8962019371bc3d6113ab63f975acc4860d58419e96f0f586359f0d)).1
private def s30 : State := .scan 189 320 29 8
private def z30 : Certificate := (decode 4096 (inflate 70 0x26ade559e98eac0c3d8de3e5844e94336ad60ad473030182eb3d2ae9aac7ba02320600af4b6d5ac5f4b13c91572fb5c2c0cd810a0c31eb85b6ae2d060fc5d62b8bc0cb8030181ed62b0567ad63fcf5)).1
private def s31 : State := .scan 189 320 19 8
private def z31 : Certificate := (decode 4096 (inflate 146 0xe861e181867bab20c187ac6ab288f7ecc41eb5c2b441eb5c2dd5946fc00a7955317bc067b4bc287dd4ab0f0f5d63d7e954b07a58b9d5eea55878f8fe80aae5c675baa9bcab3d2ac00f60cbb6b2c033add54c33dd58c6063c300f063b8a36d6c747ca8c71603065e41fcf032445f6faec180175f3d611b03440de0c03a187b0d2c97d770607d3586017549161888352d9e5530a3cb6d582165c6fa5532dea597d2b0fa55)).1
private def s32 : State := .scan 189 320 13 8
private def z32 : Certificate := (decode 4096 (inflate 79 0xf1eebd71b0e96ba7b9851fae6f51cc0de019e960cfc5a00de7a560cdb35958065daea5bc3d663dd39edc941f633e1a5971b187aea5806dbcab063da8e63630f5d4b00db795735553006ffe0cbb6b31d6f2b5d4b780aac6ed5)).1
private def s33 : State := .power 27 40 7 2 8
private def z33 : Certificate := (decode 4096 (inflate 69 0x1ed1154ce8d77979dcded10f4c6d52c079ea87559e9560fdca7adaac619edac6f061e24219acb3cabecb22b00d356f2ae96acb33053caa56ba960cfac15b88f5ac57100636f2b5d4b75531e1eab)).1
private def s34 : State := .scan 1687257 3225600 61 5
private def z34 : Certificate := (decode 4096 (inflate 130 0xde1e83bc234c300b85063f61bed6f5421bdcc287430307914a7819e2ea5681def113db565e56e207830c38771284869ace957068646806d69143796c391480b00c1e0c0c2e1464500030ac649bd058fb006e8f2a9a3620ca18051e5533ce9590a0c30e1c0f2de9a2a315ec826e606001d0c0d71e991b418d4ededef8b462280787ab0638f2b7123114003d71fcbda30c7b0d)).1
private def s35 : State := .scan 129772071 249984000 67 4
private def z35 : Certificate := (decode 4096 (inflate 121 0x10607830371d0f0f3a65b2faee311401c59e01860a3e0885a0cccc60c9bbc182bc863f09eee63af609158a00215222b07a02b060a7ac905618050f1e8d03c181b8ef3d5e4fcf5ea7c074341861645631ed8314f4e1873eb330334adacc5b5456e246228009381bf488a4c2830c147c3500c6e9960c60c9b830376456baa48ac85061870e0796f4da1)).1
private def s36 : State := .scan 2127411 4032000 67 5
private def z36 : Certificate := (decode 4096 (inflate 94 0x2f4060f061870e1e0c0df180c3de035483432352ec0ee4ac43a0cccc606e09580722984562800181be96b79c47d8114a7d3a4e1e81ac267582c665560ca1c8cf7565ecc10d7a8bd2d6f039dcccc60c9be529aab8301a84bd9045628036ac83acc67a96ee258063d4b756)).1
private def s37 : State := .scan 106884063 206438400 67 4
private def z37 : Certificate := (decode 4096 (inflate 115 0x31d1f3555332e6015e430c6c3bab82e7079f01d0c0d700c7c7385a79430c387711e01867c3724c018d70b2eaaa030007830378061818b9e74ac37e7af53e03a181ae018af661cb61c3b881e5b87dba806351cad0706560ac7aebc1c19430f0606e809f9edab2fe5b0e1dc400a36b2c3ab72c66db6acbd0d7a9f599bd42d0c798d80)).1
private def s38 : State := .scan 134173611 258048000 67 4
private def z38 : Certificate := (decode 4096 (inflate 127 0x30d873e03a181ae018f8c335982bb280060f061870e1e0c0df1891410b89f5dc1a191a96ea5f1498518e423787be2e6030c0795aea9c30e7d666066959c1888f6b9044348c1e0ca187830336c42d806f2b51e09d68d4ef0f211bc0d681fcf5ea0fb9300c53d3861cfaccc36ad7324de82c7d8114a7d3a4e06b0f598d42300c57b30e5b0e1dc47bf6732ab8364e85a1)).1
private def s39 : State := .scan 11122764939 21641625600 79 3
private def z39 : Certificate := (decode 4096 (inflate 95 0x5c0c367cf8010b98db9741fcf4a20e61c795a3107da2b38935552c53caaeb860f063064dc3112c0e84ac03a0cccc6069ac05580619b560860607840c19e2aac834061c38073660a3e0592300c6b85600a36b2c07b0de717260538638f435ea96c36ac811914003d57b30)).1
private def s40 : State := .scan 2274129 4300800 67 5
private def z40 : Certificate := (decode 4096 (inflate 151 0x183e56b303066d52b38e831a9d862258137c83ad3fa6ab00c37aa633851883b7a74d6a030e1c039b6d1860300d70b006a12f6406061c38070cfd444f7ab31830c3a5ec03287230c4d602b060af750ab0662cac0ca4306ecde56f1560c0c65abd9035701def158a00265180c5850d7ae8af65e83004525b3689f3de54061c3b89424f40ee4c0031e95b7655fe8b17a9f00db7a6c5a0c006146ba95aeada302f53e0f43ec8ab0f2a99f00)).1
private def s41 : State := .scan 2274129 4300800 37 5
private def z41 : Certificate := (decode 4096 (inflate 108 0x37958c0cf3d2b74e1e7806d8e860601862e0b22ad2340318326e0c0db037286060f4b14bcf8c1e12c70a0cf00c31b074a573bbb9873eb337b8286060f4b6d59795b892e7830578061bc916de50c30e1dc478d65583037f3d6133318326e0c0cbb383111eaf641158a01e039f7b19fc6f27ec00c73d7a9618fa6)).1
private def s42 : State := .power 73359 134400 41 1 5
private def z42 : Certificate := (decode 4096 (inflate 100 0x19b79579099983d18201b56405671d0667e2c0981828d754e15c6f6ec7a34008c81a8f926f3d6088099b0e1dc28c41d9f042d17d760ca18053cabccaae0d93a16850d230046a77110c4d674c39f07a48b067954ac0f2dd58ac03cd98c19371bc0d87fa2cba9581e5bf64181e6f2aedcab)).1
private def s43 : State := .scan 73359 134400 29 6
private def z43 : Certificate := (decode 4096 (inflate 140 0xbbedfd03c3d4c9b10603c181b63c3d6be586300f060da2ac56f7eb469860170a3e411e8d001835cc5c10ba3e761e060de558dd3d6f0fb552fa867985f4b173b7b5c60954df8755618f65e562bbba2d188a0022d61e5b0e4502404ccc60c88dc4b7562b52d58308364e858b2db54c7562c5e80c0fc596daa67552de02abc60c20d3ed0a1a96b03d59158303d9e95b598eb59ea5b6a9600c0fac256b1a5)).1
private def s44 : State := .scan 101857041 196116480 67 4
private def z44 : Certificate := (decode 4096 (inflate 109 0x6303c7a340f0606d806f030f0635982b728060604529e3d43708f4ab54d0238336a959c741060ceac80679557b048ac50010a0c44e6b0f8f982c8ac0795ab592600cdb35958065db7682d5e0d0c8d462aac31ec09c14985062260cad163098b30300de567ac123d1acd98e96b00ded22c7be7ac26663064deb5a1)).1
private def s45 : State := .power 3861 6720 23 1 6
private def z45 : Certificate := (decode 4096 (inflate 89 0xf030cd870e67c00ac0f5dc60606780ab2280cad205c63ca5ab22ed52b0c2446067c34c01833aa962806f2ac0d4d60a795b595587860675e6ddbc3e87ab036d637dbf1d0a0c30fa37d33aa960f6a11850eabccc4e6ab3c84ccc6014f2ae96b7556d2c8ab)).1
private def s46 : State := .scan 3861 6720 29 7
private def z46 : Certificate := (decode 4096 (inflate 75 0x46030fd1f3b1bc78dbc6243fd88d2a63066f550d6f78ac500030ac160c6d598649811419d5b431e0cba96f245660c792286a0c0c7a59d8caa5b6a96d8e831eba96e9eb7c743caa5bc3d5ae1f1aa96eaa56ba966d5)).1
private def s47 : State := .power 297 480 13 1 7
private def z47 : Certificate := (decode 4096 (inflate 76 0xf688b2ef2a965c76f63c79829e87d9159b76b51d3cf14f0c1837d61bbae83030af4c541b22c030de55d356790630f0635c2dd593dee63ac53d3587ac5de1e83bc234c307c80ac47776175e8f0fead2eea561f87dd9)).1
private def s48 : State := .scan 976833 1787520 29 6
private def z48 : Certificate := (decode 4096 (inflate 87 0x30c70618df4c94133a3214de0f30eeac3873050ffe1ec08b78519b050ef0a0474f4ade2ac2230c3d6d1628060a36b2b0301806eab3d2ae450d3043982bca6aaec47831d2d6122be960600f50bed6eaa67959ef0f584440d474601a6aaa60a1d2d02)).1
private def s49 : State := .scan 42471 74480 29 7
private def z49 : Certificate := (decode 4096 (inflate 133 0x678dfc63fe03bba361878635ab6c6031d0dd48dc88c28dd44c60cc0379e95837d2a329c3755d35606033aaedcb0f430063fe9115a9aac30428f4de55f0506075bab6ecb0888183cadbb46c0cf2552b6b2abb34c80ebace8619f0d2b799ea61ae1619f0d4601a5122ac18c02bd2ddc6b8608fc6cf4b780aac0c1ec6ac500c36dd5afa8030428f4de55d2d58183dd36360fac15a855c)).1
private def s50 : State := .power 27 40 11 1 8
private def z50 : Certificate := (decode 4096 (inflate 95 0x5de3d73af51e55303d6b059779e9576303aae96cf1ba3ccafa583f4abcb6f2ccf2e03d3796eaa67c017c18ba0c2b15c2cb8daa5637dbd8f1e60a3e1a581831a96ab01c4334ab0cd656eaa5818c0d222b3d530c7559e956036b3d518f55ed60b00f3796daa6366ba96fd9)).1
private def s51 : State := .power 101439 171920 19 1 6
private def z51 : Certificate := (decode 4096 (inflate 81 0x1d3861e6c383b7a84595f3b2153f19b6f56561e42b11424f4055b768c9e0c1656f0f751160619e06b08881a383175d2d6f0156d656030af440f6d531e9b9631acab0070c88b6daa6787aac0d2119b6ead8bac158183d5e9be9aab)).1
private def s52 : State := .scan 153387 268800 29 6
private def z52 : Certificate := (decode 4096 (inflate 78 0x1e28fe23d4b8be764298d4d5646cf4ac63a63a03cf46e4c03755d2d60c176ba96f038eb54ad8b31c7d8f016f2cc32e755591563d40379ea5940060635c2b03296ac7a98c029e55330f35c33ff9e12231b35d4b36ad60acf5)).1
private def s53 : State := .scan 3527901 6193600 29 6
private def z53 : Certificate := (decode 4096 (inflate 99 0x5792a31b0cf1473d50778f63d2ac18f6ad15a46187837819614180c3c1b60df4b11fac20e96b063ab78ab00c44986d5ff51cc0c0601bcf4ad752b78b33898018da930af6b2cf80159ea803033f169e55d2d580c004661958e5c8b72589e3d9ea56a1158f6d53006284bd2dd591e55)).1
private def s54 : State := .power 27 40 13 1 8
private def z54 : Certificate := (decode 4096 (inflate 89 0x173a05de554f2acf4ac799e1ec3c3d5918f5cac21cfc3d47803c915ad159ea5b6a99d54ac001bcf4ad752dd583d2c954ac6f1e1e5daea56ba99e0f6aa3d560678b81eeab3d318f2bd2db5a84bdac160003d5e9bcacf52db59ea58939ecf4ad758a994ab)).1
private def s55 : State := .scan 27 40 7 9
private def z55 : Certificate := (decode 4096 (inflate 84 0x3f8f5eadd4c33cf37f78b81bc0f3258062eb0f491607d6cb8e7e638c9e0c61ebab67f0bc78182360fd4a0dad4288b6daa6f9016066de3c4283185ec830c2edacaae303dae1678aac7ba1a0c0607d63fd222b0f660573f2b0fcf9779bcca55)).1
private def s56 : State := .scan 27 40 7 9
private def z56 : Certificate := (decode 4096 (inflate 1 0x1f)).1
private def s57 : State := .scan 27 40 7 10
private def z57 : Certificate := (decode 4096 (inflate 57 0xf363688aa5b67e419f5831d9160783d2dd54b07932a02b36f688f61e3dd2d601976ba9587bab165c6d67a959e6c00f2dd587ab2301eabdac1603cde5587bb3a9)).1
private def s58 : State := .scan 27 40 7 10
private def z58 : Certificate := (decode 4096 (inflate 1 0x1f)).1
private def s59 : State := .scan 27 40 7 11
private def z59 : Certificate := (decode 4096 (inflate 2 0xebd)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s56.Closed ∧ s58.Closed ∧ s59.Closed := by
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
    checkCertificate_sound z5 s5 [s4,s3,s2,s1] ⟨h4,⟨h3,⟨h2,⟨h1,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h6 :=
    checkCertificate_sound z6 s6 [s5,s0] ⟨h5,⟨h0,True.intro⟩⟩ (by decide +kernel)
  have h7 :=
    checkCertificate_sound z7 s7 [] True.intro (by decide +kernel)
  have h8 :=
    checkCertificate_sound z8 s8 [s7] ⟨h7,True.intro⟩ (by decide +kernel)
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
    checkCertificate_sound z14 s14 [s13,s12,s11,s10,s9] ⟨h13,⟨h12,⟨h11,⟨h10,⟨h9,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h15 :=
    checkCertificate_sound z15 s15 [] True.intro (by decide +kernel)
  have h16 :=
    checkCertificate_sound z16 s16 [] True.intro (by decide +kernel)
  have h17 :=
    checkCertificate_sound z17 s17 [] True.intro (by decide +kernel)
  have h18 :=
    checkCertificate_sound z18 s18 [s17] ⟨h17,True.intro⟩ (by decide +kernel)
  have h19 :=
    checkCertificate_sound z19 s19 [] True.intro (by decide +kernel)
  have h20 :=
    checkCertificate_sound z20 s20 [s19,s18,s16,s15] ⟨h19,⟨h18,⟨h16,⟨h15,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h21 :=
    checkCertificate_sound z21 s21 [] True.intro (by decide +kernel)
  have h22 :=
    checkCertificate_sound z22 s22 [] True.intro (by decide +kernel)
  have h23 :=
    checkCertificate_sound z23 s23 [] True.intro (by decide +kernel)
  have h24 :=
    checkCertificate_sound z24 s24 [s23] ⟨h23,True.intro⟩ (by decide +kernel)
  have h25 :=
    checkCertificate_sound z25 s25 [] True.intro (by decide +kernel)
  have h26 :=
    checkCertificate_sound z26 s26 [s25] ⟨h25,True.intro⟩ (by decide +kernel)
  have h27 :=
    checkCertificate_sound z27 s27 [] True.intro (by decide +kernel)
  have h28 :=
    checkCertificate_sound z28 s28 [s27,s26] ⟨h27,⟨h26,True.intro⟩⟩ (by decide +kernel)
  have h29 :=
    checkCertificate_sound z29 s29 [] True.intro (by decide +kernel)
  have h30 :=
    checkCertificate_sound z30 s30 [s29] ⟨h29,True.intro⟩ (by decide +kernel)
  have h31 :=
    checkCertificate_sound z31 s31 [s30,s28,s24,s22,s21,s20,s14,s8,s6] ⟨h30,⟨h28,⟨h24,⟨h22,⟨h21,⟨h20,⟨h14,⟨h8,⟨h6,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h32 :=
    checkCertificate_sound z32 s32 [s31] ⟨h31,True.intro⟩ (by decide +kernel)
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
    checkCertificate_sound z40 s40 [s39] ⟨h39,True.intro⟩ (by decide +kernel)
  have h41 :=
    checkCertificate_sound z41 s41 [s40,s38,s37] ⟨h40,⟨h38,⟨h37,True.intro⟩⟩⟩ (by decide +kernel)
  have h42 :=
    checkCertificate_sound z42 s42 [] True.intro (by decide +kernel)
  have h43 :=
    checkCertificate_sound z43 s43 [s42,s41,s36,s35] ⟨h42,⟨h41,⟨h36,⟨h35,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h44 :=
    checkCertificate_sound z44 s44 [] True.intro (by decide +kernel)
  have h45 :=
    checkCertificate_sound z45 s45 [s44] ⟨h44,True.intro⟩ (by decide +kernel)
  have h46 :=
    checkCertificate_sound z46 s46 [] True.intro (by decide +kernel)
  have h47 :=
    checkCertificate_sound z47 s47 [s46,s45,s43,s34] ⟨h46,⟨h45,⟨h43,⟨h34,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h48 :=
    checkCertificate_sound z48 s48 [] True.intro (by decide +kernel)
  have h49 :=
    checkCertificate_sound z49 s49 [] True.intro (by decide +kernel)
  have h50 :=
    checkCertificate_sound z50 s50 [s47,s49,s48] ⟨h47,⟨h49,⟨h48,True.intro⟩⟩⟩ (by decide +kernel)
  have h51 :=
    checkCertificate_sound z51 s51 [] True.intro (by decide +kernel)
  have h52 :=
    checkCertificate_sound z52 s52 [] True.intro (by decide +kernel)
  have h53 :=
    checkCertificate_sound z53 s53 [] True.intro (by decide +kernel)
  have h54 :=
    checkCertificate_sound z54 s54 [s52,s53,s51] ⟨h52,⟨h53,⟨h51,True.intro⟩⟩⟩ (by decide +kernel)
  have h55 :=
    checkCertificate_sound z55 s55 [s54,s50,s32,s33] ⟨h54,⟨h50,⟨h32,⟨h33,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h56 :=
    checkCertificate_sound z56 s56 [s55] ⟨h55,True.intro⟩ (by decide +kernel)
  have h57 :=
    checkCertificate_sound z57 s57 [] True.intro (by decide +kernel)
  have h58 :=
    checkCertificate_sound z58 s58 [s57] ⟨h57,True.intro⟩ (by decide +kernel)
  have h59 :=
    checkCertificate_sound z59 s59 [] True.intro (by decide +kernel)
  exact ⟨h56, h58, h59⟩

private theorem close0 : (State.scan 27 40 7 9).Closed := allRoots.1
private theorem close1 : (State.scan 27 40 7 10).Closed := allRoots.2.1
private theorem close2 : (State.scan 27 40 7 11).Closed := allRoots.2.2


private theorem allBranches (r : ℕ) (lo : 4≤r) (hi : r≤11) (count : (fun n => 11≤n) (r+2)) :
    Search (3^3) (powerSum 3 3) 7 r := by
  interval_cases r <;> first | exact close0 | exact close1 | exact close2 | omega

end OddWeirdThreeNoFiveCertificateArithmetic

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro b q j value noFive base prime coprime largest
  dsimp only
  intro bound odd many count deficiency primeEq positive small noSubset
  exact OddWeirdThreeNoFiveCertificateArithmetic.prefixTinyImpossible (allowed:=fun n => 11≤n)
    OddWeirdThreeNoFiveCertificateArithmetic.allBranches value (by decide) noFive base prime coprime largest (by omega) odd many count
    deficiency primeEq bound positive noSubset small
