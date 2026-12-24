import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1

/-!
The kernel checks this finite certificate by evaluating the exact integer
bounds and divisor subset residues at each leaf.

Research by Maurizio Parton with Codex. Uses the coordinate lemmas from #15985
and the search criterion of the direct ancestors.
-/

namespace OddWeirdThreeTenPrimeAfterSevenCertificateCoordinates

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


end OddWeirdThreeTenPrimeAfterSevenCertificateCoordinates

namespace OddWeirdThreeTenPrimeAfterSevenCertificateCoordinates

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

end OddWeirdThreeTenPrimeAfterSevenCertificateCoordinates


/-
Exception classification for the valuation-15 odd primitive-abundant slice.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The sound search calculus is adapted from the verified OddWeirdThreeTenPrimeAfterSevenCertificateCoordinates.Core
module (itself extending H4, PR #149992). Here the rejected predicate excludes
the listed cofactor values, and a new terminal rule recognizes those values.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdThreeTenPrimeAfterSevenCertificateCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdThreeTenPrimeAfterSevenCertificateCoordinates

namespace OddWeirdThreeTenPrimeAfterSevenCertificateCoordinates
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

end OddWeirdThreeTenPrimeAfterSevenCertificateCoordinates

namespace OddWeirdThreeTenPrimeAfterSevenCertificateCoordinates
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

end OddWeirdThreeTenPrimeAfterSevenCertificateCoordinates






namespace OddWeirdThreeTenPrimeAfterSevenCertificateIntervals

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


end OddWeirdThreeTenPrimeAfterSevenCertificateIntervals

namespace OddWeirdThreeTenPrimeAfterSevenCertificateResidues

open OddWeirdThreeTenPrimeAfterSevenCertificateIntervals Finset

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

end OddWeirdThreeTenPrimeAfterSevenCertificateResidues


namespace OddWeirdThreeTenPrimeAfterSevenCertificateTerminal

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

end OddWeirdThreeTenPrimeAfterSevenCertificateTerminal

namespace OddWeirdThreeTenPrimeAfterSevenCertificateArithmetic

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

end OddWeirdThreeTenPrimeAfterSevenCertificateArithmetic

namespace OddWeirdThreeTenPrimeAfterSevenCertificateFloors

open OddWeirdThreeTenPrimeAfterSevenCertificateCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdThreeTenPrimeAfterSevenCertificateArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdThreeTenPrimeAfterSevenCertificateArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdThreeTenPrimeAfterSevenCertificateFloors

namespace OddWeirdThreeTenPrimeAfterSevenCertificateFloors

open OddWeirdThreeTenPrimeAfterSevenCertificateCoordinates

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

end OddWeirdThreeTenPrimeAfterSevenCertificateFloors

namespace OddWeirdThreeTenPrimeAfterSevenCertificateFloors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdThreeTenPrimeAfterSevenCertificateArithmetic.primeTest p = true := by
  change (if OddWeirdThreeTenPrimeAfterSevenCertificateArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdThreeTenPrimeAfterSevenCertificateArithmetic.primeTest p = true
  by_cases test : OddWeirdThreeTenPrimeAfterSevenCertificateArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdThreeTenPrimeAfterSevenCertificateArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdThreeTenPrimeAfterSevenCertificateArithmetic.primeTest_true]
  · exact OddWeirdThreeTenPrimeAfterSevenCertificateArithmetic.primeTest_true p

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

end OddWeirdThreeTenPrimeAfterSevenCertificateFloors

namespace OddWeirdThreeTenPrimeAfterSevenCertificateArithmetic

open OddWeirdThreeTenPrimeAfterSevenCertificateCoordinates OddWeirdThreeTenPrimeAfterSevenCertificateFloors Finset

private def Candidate (b s q e : ℕ) : Prop :=
  (¬ ∃ S⊆b.divisors,∑ d∈S,d = s*OddWeirdThreeTenPrimeAfterSevenCertificateTerminal.powerSum q e-2*(b*q^e)) ∧
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdThreeTenPrimeAfterSevenCertificateTerminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdThreeTenPrimeAfterSevenCertificateTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdThreeTenPrimeAfterSevenCertificateTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdThreeTenPrimeAfterSevenCertificateTerminal.powerSum q e := by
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

private theorem close_common {a b n s p r : ℕ} (check : OddWeirdThreeTenPrimeAfterSevenCertificateResidues.closed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*OddWeirdThreeTenPrimeAfterSevenCertificateTerminal.powerSum q e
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
  exact candidate.1 (OddWeirdThreeTenPrimeAfterSevenCertificateResidues.closed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

private theorem close_gcd {n s p r : ℕ} (check : OddWeirdThreeTenPrimeAfterSevenCertificateResidues.closed n s=true) : Search n s p r :=
  close_common check (dvd_refl _) (dvd_refl _)

private theorem close_power_gcd {n s p e r : ℕ} (check : OddWeirdThreeTenPrimeAfterSevenCertificateResidues.closed n s=true) : Power n s p e r := by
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
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdThreeTenPrimeAfterSevenCertificateTerminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdThreeTenPrimeAfterSevenCertificateTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdThreeTenPrimeAfterSevenCertificateTerminal.checkTerminal_sound check current.2.1 current.2.2.1.le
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
  OddWeirdThreeTenPrimeAfterSevenCertificateResidues.closed n s || OddWeirdThreeTenPrimeAfterSevenCertificateTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdThreeTenPrimeAfterSevenCertificateTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdThreeTenPrimeAfterSevenCertificateTerminal.lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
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
      OddWeirdThreeTenPrimeAfterSevenCertificateResidues.closed n s || decide (10^21 ≤ n*cachedMinimum p (r+1)) || decide (2*n ≤ s) ||
      decide (1<p ∧ s*cachedNumerator p (r+1) ≤ 2*n*cachedDenominator p (r+1))
  | .power n s p e r =>
      OddWeirdThreeTenPrimeAfterSevenCertificateResidues.closed n s || decide (0<p ∧ 10^21 ≤ (n*p^e)*cachedMinimum (p+2) (r+1)) ||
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

end OddWeirdThreeTenPrimeAfterSevenCertificateArithmetic


namespace OddWeirdThreeTenPrimeAfterSevenCertificateArithmetic

open OddWeirdThreeTenPrimeAfterSevenCertificateCoordinates OddWeirdThreeTenPrimeAfterSevenCertificateFloors ArithmeticFunction Finset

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
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdThreeTenPrimeAfterSevenCertificateTerminal.powerSum q e := by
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
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdThreeTenPrimeAfterSevenCertificateTerminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdThreeTenPrimeAfterSevenCertificateTerminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  apply branches _ slotsLo slotsHi allowedHere ys rfl q e repeatPower fits
  simpa only [num,sumB] using candidate

end OddWeirdThreeTenPrimeAfterSevenCertificateArithmetic

namespace OddWeirdThreeTenPrimeAfterSevenCertificateArithmetic
open OddWeirdThreeTenPrimeAfterSevenCertificateCoordinates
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
  #[(0x5555,2), (0xaaaa,2), (0x55555555,4), (0xaaaaaaaa,4), (0x5555555555555555,8), (0xaaaaaaaaaaaaaaaa,8), (0xc18,2), (0x1830,2), (0x630,2), (0xc60,2), (0x555555,3), (0xaaaaaa,3), (0x3060,2), (0x3180,2), (0x6183,2), (0x55555555555555555555555555555555,16)],
  #[(0xc183,2), (0x1860,2), (0xc306,2), (0xc603,2), (0xc18c,2), (0x3186,2), (0x618,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16), (0xc063,2), (0x18c,2), (0xc618,2), (0x1bd5,2), (0x618c,2), (0x1863,2), (0x5555555555,5), (0x63018,3)],
  #[(0x183,2), (0xaaaaaaaaaa,5), (0x60c,2), (0x186,2), (0x3063,2), (0xc030,2), (0x55555555555555,7), (0x30c,2), (0xc060,2), (0x555555555555,6), (0xc186,2), (0xaaaaaaaaaaaaaa,7), (0x180c,2), (0xaaaaaaaaaaaa,6), (0xdea,2), (0xc3,2)],
  #[(0x3183,2), (0xc18c063,4), (0xfbb0,2), (0x183063,3), (0x603,2), (0x8186,2), (0xf555,2), (0xfdd8,2), (0x6180,2), (0xc3186,3), (0xc300,2), (0xc180,2), (0xc183180,4), (0xc318,2), (0x180,2), (0xfeec,2)],
  #[(0xc18c0630,4), (0x7aaaaa,3), (0x60c18,3), (0x7aaa,2), (0x180c60,3), (0x60c60,3), (0xf55555,3), (0xaaaaaaaaaaaaaaaaab,9), (0x5bd5,2), (0x7f76,2), (0x30c0,2), (0x3060c603,4), (0x6f55,2), (0x3180c6,3), (0x5860,2), (0xc18186,3)],
  #[(0xc0c3,2), (0x30c618,3), (0x300c,2), (0x8dea,2), (0xf5555555,4), (0xc3060c60,4), (0xdd86,2), (0xaaab,2), (0x61830,3), (0x1860c603,4), (0x30c18,3), (0x55555555555555555555,10), (0x3018,2), (0x18630c,3), (0x31bd,2), (0x18306183,4)],
  #[(0x19ea,2), (0xc183180c618,6), (0x63018c318,5), (0x7aaaaaaa,4), (0xf555555555,5), (0xc183180c,4), (0x33d5,2), (0x3d55,2), (0xc30,2), (0x60,2), (0x3fbb,2), (0xf55555555555,6), (0x61bd,2), (0x618c3,3), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,24), (0x6f55555555,5)],
  #[(0x63060,3), (0x3060c6,3), (0x3060c6031863,6), (0x63018c183,5), (0xc60180,3), (0x7aaaaaaaaa,5), (0x555555555555555556,9), (0xc18c06,3), (0x318306,3), (0x618c03,3), (0xdeaa,2), (0xfdd860,3), (0xd555,2), (0xc3060,3), (0xc1831830,4), (0x8180,2)],
  #[(0xdeaaaa,3), (0x180c18,3), (0xc3060618,4), (0xc030c618,4), (0x1bd,2), (0x1860c0,3), (0x5555555555555555555555555555555555555555555555555555555555555555,32), (0xf760,2), (0x18c1830,4), (0xc18c0630c60,6), (0x618c30,3), (0xc3060c603186,6), (0xadea,2), (0x18630,3), (0xab0c,2), (0xaaaaaaaaaaaaaaaaac,9)],
  #[(0x7aaaaaaaaaaaaaaa,8), (0xc3063,3), (0x6f555555,4), (0xf555555555555555,8), (0x63018c31806,6), (0x30c6183,4), (0x860c,2), (0x7eec,2), (0xaaaaaaaaaaaaaaaab0,9), (0xdeaaaaaa,4), (0x7aaaaaaaaaaa,6), (0xc1860,3), (0x183063018c,5), (0xc030c618,5), (0x318060,3), (0x7860,2)],
  #[(0x618c3063,4), (0x5618,2), (0x8183,2), (0xc1bd,2), (0x31ea,2), (0xc18c060,4), (0x618303,3), (0x6300,2), (0xc180,3), (0x1806,2), (0xf5555555555555,7), (0x180c60c186,5), (0x5555555555555555555555,11), (0x30c18c063,5), (0x37aa,2), (0xaaaaac,3)],
  #[(0x5603,2), (0x1860c60,4), (0xc060c18c,4), (0x618030,3), (0x6f5555,3), (0xc18c063060,5), (0x60c6,2), (0xdbd5,2), (0xc181860,4), (0x183063060,5), (0x30603,3), (0x37aaaaaa,4), (0x618c0300c3,5), (0xc030c6183180,7), (0xab0c18,3), (0x619e,2)],
  #[(0x180618c3,4), (0xc3063018c183,7), (0x37aaaaaaaa,5), (0xc06f,2), (0xc03,2), (0xc0300c3186,5), (0x5556,2), (0x30c6180,4), (0xf1e1,2), (0x7aaaaaaaaaaaaa,7), (0xc60180618c3063,7), (0xcf1e,2), (0x555555555555555555555555555555555555555555555555,24), (0xaaac,2), (0x618dea,3), (0x3dbd,2)],
  #[(0x6183180c6,5), (0x183060c60,5), (0x1bd555555555,6), (0x81ea,2), (0xc1860c18c0630,7), (0xfdd9,2), (0x306060,3), (0xc1860c,3), (0xc30060,3), (0x1eaaaa,3), (0x78f0,2), (0xaaaaaaaaaaac,6), (0x1bd55555555555,7), (0xdeab,2), (0x306,2), (0x318f,2)],
  #[(0x8f78,2), (0xc7bc,2), (0xf1ef,2), (0x7f7618,3), (0xdeaaaaaaaaaaaa,7), (0x60c3060c6031863,8), (0x618300,3), (0xc6031830,4), (0xc60300,3), (0xc1830630,4), (0xc0c18,3), (0x3d5555,3), (0x63d5,2), (0xde1,2), (0xaaaaaaaaaab0,6), (0x1bd555,3)],
  #[(0x18c1830c183180c,8), (0x3786,2), (0x561830,3), (0x300c030c6183,6), (0x63018c31806018630,9), (0x18c0,2), (0x6301830,4), (0xdeaaaaaaaaaaaaaa,8), (0x3c7b,2), (0x60c60c,3), (0xc61830,3), (0xc0600c3186,5), (0x3d5555555555,6), (0xdeaaaaaaaa,5), (0x1bd55555,4), (0xc183180c618c0,7)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .scan 32171769 62873600 103 4
private def z0 : Certificate := (decode 4096 (inflate 122 0x3da80783d8a7327831d54b04fb750e86b396d1eee600c5c6c3a0b180e869b201bcac1be627678f61609eee63a3c19435731f0e630f0f06f015711f0ec61e1e3685611cc819dac02c502e15e954c03755cba5b8e00427be1ee95fd8c3c3c5bd00630f0f376ab0031d1feb4603ece875bc0d5719840f1ea561ebaa16ac064207b4880200c7d96059919aa)).1
private def s1 : State := .scan 3257651061 6397388800 127 3
private def z1 : Certificate := (decode 4096 (inflate 88 0xb8dbc0f0c7211e063f25f0f1d3d2ac0dae619e4ab044044c31c841c7c6eab1ec12fec61e0fc9732b2bdb54568c8f857321e9e17ebb8354ad9004f76c06038e9e956799bc66bd00564fee3756300281997552753ae5819d6f0b586a75cb7e68c5df29)).1
private def s2 : State := .scan 3525403203 6916096000 109 3
private def z2 : Certificate := (decode 4096 (inflate 105 0x300b9fc03c3031d0c3c0db00f6259b9e9e3490cbb5d501a383002e36f01d8b498645748aa5da7eac039673a02be4fb750600637bcb0067aa79bd980c4600d348ed05cd49998f65258a23024919af428ae9399442c1ee84b02cbce85ab44ef787018f7fc2c4880d31b1ab3490158a0c028f2a9851f04)).1
private def s3 : State := .scan 4328659629 8472217600 103 3
private def z3 : Certificate := (decode 4096 (inflate 104 0xaf0601e839bcbe2f77460072c8e03e048c9fd162ba485ab14ef78701a323780acef904a73000eab6adee290dc93727f08185963975558266f61feab218c0af154b2eaa3832d312065cb34ab28cde1311bbf095720030df5fa490c4a335aaf42900cf2aa187b024031800675530ece58063d69126)).1
private def s4 : State := .scan 4596411771 8990924800 127 3
private def z4 : Certificate := (decode 4096 (inflate 77 0x1f0e748556919bfc39d2d55a866f70c5e4d0060954c734b1404380dbb584ce82c30f76e3f25887f8b00c7a960cf21604625f672c031ea5833c0d61090c19eae014f63aa8580348e86b0b02de02c6001bcad605530f6f02)).1
private def s5 : State := .scan 44625357 86451200 109 4
private def z5 : Certificate := (decode 4096 (inflate 103 0xc0109bc6706f2b55b066fab98f2556006366eee3795b021912065bcc72fb396018f52c7b23c8089ea6c0aa6019d54c31ec08ad34d4d8154c033aab32b084860cf5700a7b1d542c01a47364037b18aa58a01ecf5a447a9c0031c64072e5587aa8569a0603d8c80b00629eab801bcb785c62cf92)).1
private def s6 : State := .scan 44625357 86451200 73 4
private def z6 : Certificate := (decode 4096 (inflate 156 0x33c0f6c33c07ac8f49fc333ede018639083033c030c33cba95505775ec79e203a33b4c7419e07ae15ed6d9b329dbcfc21e18b8d861e06b81ee8679b575886023fa5aac9100c02e1419e212c7cb06e300d73c2e0aad57d5bda8079f843d24618781ae07ba19e6d5855d830fe85ab2181d7d2c220008a8c25d016f524011a606ed56599b8621b1a60590eb6a01d883d2179526416163cb5d949a95cb3528a07f560c0a6d18c0cfa6412707e80aac1b64)).1
private def s7 : State := .scan 44625357 86451200 59 4
private def z7 : Certificate := (decode 4096 (inflate 142 0x1ee9ee420e4e06783780f0b5ea7ead45f8bc5d50b55b26f7340c72107080db0f20c8f1d340e86b3ec03caa618f6057603bb9bc797787a0f086f01e16cef19e06e836f06d8f035789dee614787830f03781d783747ca4cd6a06005c6de07863908f033c0f6c33d63e3ec747cf1bd932c4b0c6c74341b87c9558018c3ccfb05796b3006390830359a1456180f348aa58061eba1033d4b03796c155edf3b0f1ef7c)).1
private def s8 : State := .scan 48776553 94310400 79 4
private def z8 : Certificate := (decode 4096 (inflate 100 0x915a0de0c03a1a13300018e13fe2bace6510c0b7b1cf6aa5da0e1e0c53419ffb5a927f4b033d4c2bc85e618145984823ec3e921a0ccf9343a88c033aab018f864380c00b862c603d821741eee61c7e4b65b7ec245b42c19e578eb4c4f531b2b07bfaac920f605f2904b0cf0bc655c7b02)).1
private def s9 : State := .scan 48776553 94310400 61 4
private def z9 : Certificate := (decode 4096 (inflate 152 0x30f1ee801e4d8f0bf5dc18306743427be1e99805783747956ecf77730c06c38fb1d1f3c6f06d9f5b2d37d760cb4c4c31c841c2036c33cbaa8f310018cf4e1a4ccc7b0a305c682b790c158e9e01c7d828f9e37836c7556603f56065a0de0c03a1a13df0f4ce4018ecb0c1e56bac16240361c7d86f25faec01ae5917eada56359f7f99cc3028a31d15883d215a27dba80b2c72ebbe18a7a56c38fb020d5e801851f004031d54b785e3cfb00)).1
private def s10 : State := .scan 3735038601 7309056000 79 3
private def z10 : Certificate := (decode 4096 (inflate 91 0xf0601e0c534199fbbbc1bc075ec0a08572bbbb05f1b4f759b7b89860310d8d3006f21755240d89ee2927f4b036931cf6aa5da0f3e8e6ed7c5fab4261b0eca6a8b1ffb5d3a2922a6219ef0bc78c2414488d018dfcd85162bc2df0c53d2b61c7d800c7ad20df5b)).1
private def s11 : State := .scan 61230141 117888000 73 4
private def z11 : Certificate := (decode 4096 (inflate 146 0xc0615e7c402fd6fd5a13300044e3a00605acb64f775564803be53ace61754b60aae27d58180cb96746f057d78c0063f28018136821f2d5310062f49eece57a0458f64132c0031fc2f34382ad03f5684c361c06ddac26741f263ad313d4bd6910a37c99014fbee2ea403972aa0ad4f18036b8b184ba030561c7e76cf2aaf64d4e60516f19caf156088684cc01e6f932180124a1ade5ab0a7c1801a32aed0b2ea560cf6f02)).1
private def s12 : State := .scan 4621318947 9014502400 103 3
private def z12 : Certificate := (decode 4096 (inflate 114 0x25589e01ea8ef1bd80f5789f7c11413fb9ffc6f01cc57221ffd763c075fb107a8e0088587c8b1404380dbb584ce82c30f63e1803b9ffc6f01a3c66e18b1859eed34afc7d871b9318031109e31a37292b4800d33b1aaf536055300ceaa618f64d4e0018f10cf8f5fd8d06b7a00c722ddaac00de58af6148089ff90287552cf6f02)).1
private def s13 : State := .scan 4621318947 9014502400 79 3
private def z13 : Certificate := (decode 4096 (inflate 120 0xef07836c3cfe35835380accbeddbfe82c6ab72cde12188b44ad6605faec19bc0c1be3c5b67bb981098ad48072e96b6a930cb900181934346610c6c2408adc48e80dab0a404701f002c0c7a7cd183d4cf2bc7c323b9daf478b82f7730e1315f9e41629fab0003110b0c96cf042f83ddd12f85e4f5478c80ec2c796ca280c6b24380c7ba0e61bf0a)).1
private def s14 : State := .scan 5001153381 9745408000 103 3
private def z14 : Certificate := (decode 4096 (inflate 80 0x8b4265589d4c6eb65907bba7418a6f518cf5bb00f5731974ad5603c4443b88031c8ae36b40182554158a0c1e6f937ca41ab837915719b830c7b022b4d20fbf81b02f16085ac20c3780b1b34b06000227febfde95803a1de95954)).1
private def s15 : State := .scan 1037799 1964800 61 5
private def z15 : Certificate := (decode 4096 (inflate 158 0xe8f0607d572000443e9a32ac10e36abee2ea403972aa0ad4f18036b8b184ba0305897c39d2b8c4d07a563d661bf0acb00e45b1bc582573a0c437018e0dff5590cef6939ba480e381f0aa74ec18f52cbaa02c3a1b0c3cb796ac2706092eb6454b0c1beb6586faee0dad9159a4c86004900353d78c0c2ea6f7ba2000876af268600493b2c0a621d6f0356433bd3643e3202b0605afcd10006d0b2ea560cdb77c430f6de809d9818287556316eaac02cdab00)).1
private def s16 : State := .scan 1037799 1964800 31 5
private def z16 : Certificate := (decode 4096 (inflate 128 0x3a1a5cae4f9d9e6c7478783136375a8f0f36f06d860173f80786363a1b265e2faec0e8678378300ffc305c6061e59aece77744802bcf880e24f0fabc2f4b08da18f547069fe4c591f3b0f0f360a7aaf0cbd2ce54f06f0601f310f0f2e23dd61753ebb0f13dd4aa58581587878bf4aa583d8c5c61e3c67e2618e420e101b619e3b3471dbdccafaab87832fa552ddab0a)).1
private def s17 : State := .scan 38944773 75448320 103 4
private def z17 : Certificate := (decode 4096 (inflate 103 0x4ee3a0092ff57e9fab426198b180f6525631cc8197201b565280b2c701f2943419806759b56b738d2983163796ac01972cd4a281fd5831e42abd2832e346d80f4ad3630018f58c5bcae240092007453c63770c111bbf095720030df5fa490b0e3f279b1806eaba1ac03dddcd63ad313e7c297b0a)).1
private def s18 : State := .scan 38944773 75448320 73 4
private def z18 : Certificate := (decode 4096 (inflate 170 0x618f6af01e3d8117c9eeec103e0dc30f0f2967837f668e9b7bc3802e1418601ae363a1a0dc306bbf594e01c2036c747cf2280f804e26c9e55662ef1918f4e02eea4cd23a036ac29993fa5819ea6790aaed3138e87a16ab54deeee7bbaac267eb2c19e0798838c182bc18078310d6f0333f77783780ebd8f4129cc0cfc4cf03170a0e3e03a1bc7c60f2a9603d6482538071f0c07aae659bd727a06a31759eeeaac90f4ac19ede094e8980e411f61f490d0667c08c1186ad22b796060ddab0a)).1
private def s19 : State := .scan 2835430731 5554882560 109 3
private def z19 : Certificate := (decode 4096 (inflate 91 0x601fa50c45a243790b269316e2cba42bf4fb750115f9f255e677bc3a3f9eb1ac181ef403dac904a700fed65de1ea0afca4c8f12180f416514063007a72d55cf2280f804e26c9e55662ee00c58c07b292c7fed74ebb9ef34c0b0b1fdd10b0405560147954df26)).1
private def s20 : State := .scan 46482471 89594880 79 4
private def z20 : Certificate := (decode 4096 (inflate 86 0x370c38ce7a3b066053208cc9f8c3e1bc88b1aa9042c23ddcc38fc1ecb79c82c0c172baac18f4783466e18ba949ed902823827f2400e8ac3e49dc4237c6b04ae741886b0255362b030f6d581658cf0589560c0038fb051f02a731aa94ea32187b6f)).1
private def s21 : State := .scan 3295230309 6431969280 79 3
private def z21 : Certificate := (decode 4096 (inflate 126 0xc0615e7c40171974056edfab42649bd67c98b02f774ee271ddedea0abe4fd5b4b74c51be5286004958d1b851580006f7d224d043965e190e0642394014f2aa0ae6f18018dd4e56123d04444fe4801d17fc6f2b5580316301eca4b161feab3490589000c7f0de447fb4760dee27dece57a52808747ffaaca160160cf936840177910de02b0972c5df02d0cc1ab04)).1
private def s22 : State := .scan 54020169 103741440 73 4
private def z22 : Certificate := (decode 4096 (inflate 98 0x29fc0fb7e75d0562f8e2bf3c0eba0aae73bde71e5deb3e05042ba8e6577f280180f582160619c18f4fdcc785d1f7150b9ffe8d042cb7d760cb4f9f7feebb9ef35be006d58775df30dab024301e5aac915f58159af81b5d9860516bd0acb5bfe5200c4ba02b36ac013d03c10cf6f6f)).1
private def s23 : State := .scan 1256283 2357760 37 5
private def z23 : Certificate := (decode 4096 (inflate 218 0x3c786f0f218615e0c5c1435f17eac00a59e0de036ac79893f920050e8f9e37836c796aac0755f8bdfb742e1835df022b4cc3d2d82bc3aae363a30f2ef03a1a12374187a66015e0dd02e0b1d1d76f78749c36c300b85072c8ac2776b06fb75011d836656a5f6ea006139065bcae4b9944303251ec2a9c0c07c2900f6b5c10c28f7548562e7462fe3c6176492f8594606db8be7631d1e1879b1819f1783033fe867954b0ef77542116080ab86f879cc26cd02754fe970806657b94e06657a456005b682ac019ea2eec9b9fa02c7433ea16b363a3c30f0604321d11b45be9cc00c19e16b060baa07be0c19d6f038c35691c6060cf6f02)).1
private def s24 : State := .scan 2111483997 4149657600 103 3
private def z24 : Certificate := (decode 4096 (inflate 112 0x3a1a12374787a66015e0dd02e0b1c155aefab01d0d091ba3c3d3300af06e8170060df9a82ab4df560049002bced59460c68d959d73292de95a57c3805d4ab1ed6f430d60577fc9a9f81b1b997cd266720d4d190c00bd2b01f905801a7d6c851685eeeaac9001805830286c07bcaf6545a1e380fcdfe43a3e375e95aa904)).1
private def s25 : State := .scan 49104279 94310400 73 4
private def z25 : Certificate := (decode 4096 (inflate 107 0x41c618386fa79d056af8f7959a14ab770557b9def38ea72a4006b5c10cd6ad29831752079560883905883d21df0c53d2182c4ab030dae2c612e80e3ddf560049310cf8f53a27cf94e5ad3e7b647b2c617540e747af22ae415a1874336c1a9e3c6120a231e06ac925d5613b83303249ed7d53e43060a3e916f)).1
private def s26 : State := .scan 2520158319 4927718400 103 3
private def z26 : Certificate := (decode 4096 (inflate 126 0x3633da3159033f1800f538d8a50a6143a3a16f71301d878b09b36b0dd6a0062fe72caa5d807458afcc312e80e3e97080603e15a101d0d603d754860b120018e339e8ee97475b2c33ddcc38fc1ecbbcacdd7300cb9674628785e3c0d890c45a25368243a3e31e9f3460f5c94129c038fc1ecb79c82c019720f48557208fb0fa486fe53bd1bfe6819eb4cd86dcdf26)).1
private def s27 : State := .scan 58608333 111993600 43 4
private def z27 : Certificate := (decode 4096 (inflate 135 0x72c7863aafc5e03c01fb506781eeb0dd6a0f1ed80de0db0c02e1418601ae0605fb32ffa4ccc037fd00053d2155996f60ccacb35458004760dc38f1822314f5c3b9e5587970bebb83060df2b563c5c6c61e3dd014ff86f2b39a82ab90ef730a1a1378ce678316f82182d40cb4c4ebf1f6f662ee06972a99e55825398112066c6bd1e9c031eb488053981cf801be52639eee1bcf5a44029102)).1
private def s28 : State := .scan 1584009 2947200 41 5
private def z28 : Certificate := (decode 4096 (inflate 81 0x1073781ac712f5a6250c69b1651e1e18b9d0063f2ef59f1e821611eeec1457820c7ac132db1bc6aa9dde9b2f653b00345a2b2f8ff92240089692178e07c7be430d1ba96fdbcfc1c60c1a9ac19f6f4f2a987b78127878780c5329100)).1
private def s29 : State := .power 54621 98240 29 1 5
private def z29 : Certificate := (decode 4096 (inflate 182 0xebc0db65c28306b9e02edc3cc25caa5697cec0c0646cb12a3de6a547818bbe2cc781b670e303781a82ac0c1e060c69b1623b435bc2d612537c59ea8f8120e46f36a9603ebb0350ea143c02c20f66a4154c0c0b02b5d76356b8dbc3c861857830037bce4bf5d83001100c7b5780ffe1592732bb878794b3c1bc06d5949580e868370c1ae36ac78c14b3c1bc3d21aa8c0de56c8415e13797375ee6619b7878f74181d00615e0c0df755625def0e939fe3c5757aec0cf717aec62e36f0f1f7642b0300d2e55b9dba997d2cdd4ab)).1
private def s30 : State := .scan 212823024939 420498636800 137 2
private def z30 : Certificate := (decode 4096 (inflate 83 0x1823ba5bf31a6d042e8bddcc0e07dbf35ead9e17ebb000337959a14ab85472cdee2bf3c0c900dd2823327e18b0f16130cfee3c61098afce5936bb7123bbd6795608608eef59f0441ea71b77c9a1b3a3143cb560001831bfc60033d72504)).1
private def s31 : State := .scan 2693962341 5256232960 109 3
private def z31 : Certificate := (decode 4096 (inflate 106 0xc7e5deb3e3d042c23ddcc0a2de3399eb1e3ee7ff1bc07315c887fdeb76f847320ab004420d5e8168a0d5e8515a47435858160cf931580131f2803018f92007440ca32037fcd033d4df292c00031189159a0460305e2c10b5600e0fbf85aac0110a1ab0194367c28b10919ede017f6f4d8b0067bd5c7b02)).1
private def s32 : State := .scan 2693962341 5256232960 97 3
private def z32 : Certificate := (decode 4096 (inflate 137 0xc0665703248b31e03055b17ead08e57467b648219ed40c00442c3c584c33c9056a5260f09956243116895920860180c21d9403aaa0b25b2de792ac034c419ec81539829ec063fad138eef7d3ce90d1d9337065cb7be9e74ae0adca4da6f19ccf4760dfda38866e188c79401256346e157641ccab910b0c947b5b2c5c316309763c07e50f4b557dece77e525691cc65d035650b00b063d1c1b36)).1
private def s33 : State := .scan 2944563489 5734072320 79 3
private def z33 : Certificate := (decode 4096 (inflate 90 0x20e308a493a2c396612b67e5faec193ed0745872c0f40e0aaf0bbde700cb96f7d3ce96d1de37b89f7b399e8ecb955479a5162a309776ee375a3ee18731f280181548216dbebb065a6275f030de56c38f8626c9e96ac277319159a05a186b7ad686003d57b29)).1
private def s34 : State := .scan 62650287 119459840 43 4
private def z34 : Certificate := (decode 4096 (inflate 123 0x4800da480acd8e8fcfc4cf1c841c2036c33c07a46f060af00d9082ab5dedd5e1e5dfde0f06d8678019e956287f9d80124e8cf754564dcca3ba5bf3187b042cabddccbd518b2f0c7eca4b063f09e5de1f8120dac636f0f1e280a78021dab98cb955470dbdfcd0ed5c1af5059d0629b46d0d7a4d4e604481923a0aaece861e9be525b63a1861071eed29102)).1
private def s35 : State := .scan 3422060271 6639452160 65 3
private def z35 : Certificate := (decode 4096 (inflate 88 0x1e3c5028ca14c21230b6805d501a39b6f6c09d31ba9cac247a085721cc98773b0c9419c2cc07eac0092622211b94c3a580cf7f4f018f915a061b5c58c25d01c7bbeadc1b0e020ab95f9d83000dab0eebbe61b564df218440010eb1ac1814630a3e911e)).1
private def s36 : State := .scan 1693251 3143680 41 5
private def z36 : Certificate := (decode 4096 (inflate 85 0x360a3e0f995648b6883ecb35c1662c7887d0161b67c0f360743a8c61ed6cb4df5dee2355a63fba763067c2a1cd58f163711a01d077d67a4428c28f8515b9080303006eabf596298597542d58063d2ac3c3d7030c06d67ad220056fc33cad46)).1
private def s37 : State := .scan 2020977 3733120 43 5
private def z37 : Certificate := (decode 4096 (inflate 91 0x1d583171b1878f7d101b399e8ee974729822a27f0c87447238867c129cc0acc1ed9269c4198f015be3cf2e390569860f806ff338ebaaac1e661e18d9e78b6c47238493366654f065310cf796ac5c28c0f2de02abed3181f48e35190c3c3c31d3caa6f55c3d36)).1
private def s38 : State := .scan 54621 98240 23 6
private def z38 : Certificate := (decode 4096 (inflate 136 0x3a3c30f36f4cc0c1b6f7b8cebc86542879989418306fece0160c147c08b03367e7d82bcb042d56076ea6fc23755be7aae30c03e0dc30f0f2e27a82abd5edd4f7e18e9e5fc85647fe303ddfd161d8d6eaa89032878c553051e3c0c3c57b002cb7d561f552c0c0f0301bcc197b03f5efb42c03036deab81bd69b75300181b6f55c0c0f37d20aa58067bd7a56378f0f0f147831ed36da2f69100)).1
private def s39 : State := .power 189 320 17 2 6
private def z39 : Certificate := (decode 4096 (inflate 118 0xcf3679550eac1e3d4c2ea6f55c6e9e59b1d1818984ba02be3eb61e710031f91edd41830f599df0cf6f022b67ea078378300e8684d7a085763bb98e861eba9585f3b7e18e9e18a300c3171b0ec6af03e1c3c18a6830f06f949af2f0c8767c79248c9e3279603a1a13df0f4b5583090510f2ea560796f0355cc43d2182af8fad97d2a99eab)).1
private def s40 : State := .scan 74251107 147456000 211 3
private def z40 : Certificate := (decode 4096 (inflate 140 0x618e241e8dc28ac559fe56330c31f5c78307806e301e81c15ca3f6ea0220060018578300f0f210c140a3eb0f061f0c03538baac90ff3b4f860de0c03c3c03c2b1d07063c185c037405ea2eab783fceda997e7c7878066983d6830b850e806f00e831758062b40f0f00f0ac741c18f06171b56050443000f00cd307ad06170a1d3d0182b0019a60f5a0c2e143a7955980c4480d23060f376ab8b59a530f)).1
private def s41 : State := .scan 10608327513 21086208000 331 2
private def z41 : Certificate := (decode 4096 (inflate 95 0x4fbf50cc15126106ae80e4f7dfac8a853b67e18b119eb75ed15c8c562a2068b6161b06834c30926e61822a0c0656a2260a6df63952b40c277a7bac5d591192d723158a881a2d1167ca6094e01d13053aa80f6b658e241e9e30928c1bd478cc8a721e81ac27663064d8df0f)).1
private def s42 : State := .scan 10608327513 21086208000 241 2
private def z42 : Certificate := (decode 4096 (inflate 115 0x44a3369d9606611692862ab11a85f398d73faee41229a513053aa856a1120dcdc60da78c41abd863117ddcc0889829b7d8e54ad0309de9e0f339a516555284443df863417ddcc3be986ffe7a78c24b4a89466d3b2c0cc22d250c44a8d864f1fd773e1830e33d6ebda2b918ac5440d16c2c360d06986e67a06b2618be2799300fbac)).1
private def s43 : State := .scan 11226288339 22302720000 283 2
private def z43 : Certificate := (decode 4096 (inflate 99 0xed3188357e4e0c8ff5e72019ad6213baa2b00cf018bc5d768fc38c2b122843074558a54623311a84443111f33180164e6218012cd348a1861bff9e9e30928c19f028796233d6ebda2b918ac5440c06b042e2f1883062b14a8c4662350a0d1eb00c0647d8fee6047f33288d95a6d0f)).1
private def s44 : State := .scan 11226288339 22302720000 199 2
private def z44 : Certificate := (decode 4096 (inflate 112 0xb84f669118a56a580c03019eb0f3123e64068cda765819845a4a18aae165063be731be7f5dcbf0a61bff9e9e3092d2a2519b4ecb03308b49431550c19e07178bad05f8786306fffa8660a8930835740727befd645429ddfa380f8f618e89f773020c0cd348a1861bff9e9e3092d2a2519b4ecb0378b2619047f5d8368d04)).1
private def s45 : State := .scan 13080170817 25952256000 211 2
private def z45 : Certificate := (decode 4096 (inflate 106 0x38f0c8afa8614f9a513053aa856a1120904236986461fd772f88dfbd18a9142183a2ac52a311988d42231badc3cae019fd086030f462a450860e8ab14a8c006a70b8baae320697c460c0cd348a1861bfdea2f8e018031522843074558a531e2eac0300225a8fd431bd986000e330cb79580063067f8df0f)).1
private def s46 : State := .scan 16169974947 32034816000 163 2
private def z46 : Certificate := (decode 4096 (inflate 98 0x273a8fd43305449841aba0393df7eb22033d70c790fbbaaa308a50a61091845bb1188357e4e0c8446f98795faee0cc3fb7e61ac0aec8233d6ebda3492b8bbf69200b6fdbf30d605764119eb4aa5d218baae5f85864523b3ea8f7aa97601d0a3b3ee12ae320607c2a7060a32f64d04)).1
private def s47 : State := .scan 102993471 202752000 163 3
private def z47 : Certificate := (decode 4096 (inflate 122 0x267200643b03248b7ef51fa864480d6096c5d765fab4beb342955738f0c8afa860c14f4b62eb92fb75018d8a50a61091845bb1188346e150f404721907fcc35815d1ed6cc10ca7e939a06d2639edaabb4ce41698ee96fde88e59a53042c0023ba5bf44c0f0bc7e540110a0ab00d905830001a0e8cf66d04304760d22ff1835480c6cee9948851823726)).1
private def s48 : State := .scan 102993471 202752000 109 3
private def z48 : Certificate := (decode 4096 (inflate 127 0x618c3ccfdde117d300c2b90737d6cacc47faec187f949cad43c00a787ae086cf669118a56a580c03508df0fd0bfd7769d9606611692862ab8594180610cbd5b95a417f9da660140e8ab14a8c46623508886223e66300219710650a21099643a103d93618b0679930e33d6ebda2b918ac5440d16c2c360d06986e67a06b2618be279917e038f78b8e32077531dab29)).1
private def s49 : State := .scan 9789170139 19427328000 211 2
private def z49 : Certificate := (decode 4096 (inflate 110 0x259a691430c37ff3d3c6125a544a3369d96066116605930c5724cff2b1fe3c322bea1853e6944c14eaa15afe730aca19fd086030f462a450860e8ab14a8c4670bf78bac031fbd47ea1982a24c019dc87a1a7d51dd61621b8305347b0a8798061589142183a2ac0c19faca74fbf50c8964d00188948ba5b088b3e150f)).1
private def s50 : State := .scan 10665812241 21141504000 167 2
private def z50 : Certificate := (decode 4096 (inflate 100 0xa580e0fe8c548a10c1d156295188cc46a1110c062dfcc2f01e65e98e01a5f11830334d2286186ffe7a78c186d5adc3cacfb9900f03248b7ef51fa8660a89df2af30eabf5dcbf0b0c8a4767d51dd61621438bca22003848c22dd861b560858848c22dd8fbab2a523a566958060033e010f)).1
private def s51 : State := .scan 11542454343 22855680000 127 2
private def z51 : Certificate := (decode 4096 (inflate 122 0x27c6030cd78818d45fa6722cf4560d2560dfd8128304aa4430a54b0072c8e0181f2682618b8b77dacfc21e8606261091845bb1188357e4e0c8ff5e7384d643cb00799443036dfb7e61ac0aec8233d6d1c7a1e7c5faec193ed0745872c91d2a0e188901ac90f2b002dbf6fcc35815d90006a71755cbf0b0c8a4767c37c7d086030634d8c037558f6150f)).1
private def s52 : State := .scan 146107017 285696000 103 3
private def z52 : Certificate := (decode 4096 (inflate 132 0x33a3261091845bb1188357e4e0c8ff5e72019add6dcc81fb753c00e5745872c91d2a0e18895521e5645bed67e184032e5bd8866a0b28a0728029e85e622181928f6154e0603e148177c7aec7867800c72cde566852aae49cc28780c5d629f6ea78786086c3be977aa410b161e2830df5b436958c0780ac186d55eeb0ce8019d0019720f48557208fb0fa486fe53a2618c2520df26)).1
private def s53 : State := .scan 146107017 285696000 67 3
private def z53 : Certificate := (decode 4096 (inflate 209 0x1971b781e78f552a551601cf8c719af4a608d31fbba30008c4f34c01bfb02200ccdce2b91fc05b9a61f7bc3a111130dffcf4f1849695128cda765819845a4a18aae16506018433336e8baad04ff3b447af68ae462b1510345b0b0d8341a61b99ecd22314ad062876e8bb6c7edd401feb67fcb81d0d09af4095afb5986d807971b781fa98b5126106ae80e4f7dfac8a853bbf5e633719183018069a00c3d0bb745d7ecfc39818110dc1829b7d8e54ad0309de9e0f339a516555284440301e95c5e2eab7a3fcecbf9495daeeed1b9d78f007b56005c2faec792378378300f0666958c363a19e0c1754059b64)).1
private def s54 : State := .scan 11714908527 23187456000 127 2
private def z54 : Certificate := (decode 4096 (inflate 112 0x30186ffe7a78c24b4a89466d3b2c0cc22d250c5570b28300c218c3b1dba2eab213fcec787ba0d8dd161cb2474a8386225423054007198469a836e6bd263342984246116ec4620d5f938323edeb72ac5b7b8a51781f6fcc35815d90006a70b8bf623ba5bf7a314069745d5600cae064916fde6b3139e250a5437ed8187b0f)).1
private def s55 : State := .scan 12677777721 25067520000 109 2
private def z55 : Certificate := (decode 4096 (inflate 99 0x5a29e3092d2a2519b4ecb03308b4943155c2ca0c0308630c0716888300d198431acf0fc3171aefb59b023b3ea8eeb0b10dc1829b7d8e54ad030883563dcc3507dddcb78062771ae2c2619148ecfaa3de0f42e2ebb4fd5b4bcae8b0e375bd080e5f59a14aa8d0440636ef9ac18cf6f0f)).1
private def s56 : State := .scan 160478199 313344000 89 3
private def z56 : Certificate := (decode 4096 (inflate 99 0x33e2f06067d8daa4c769bc18a0b30ce8cde566852aae71e195e8543cbecf7733c010eb0f16130c6f4871ec77b99d1f4488d018d8494ec28b15187f0ad331ed6d3c33600603110b0f16123790d1cc3d57044f539caf478c14b0c5bcb1ec93185d630031e29b239b201bd8c81c4acd29)).1
private def s57 : State := .scan 174849381 340992000 79 3
private def z57 : Certificate := (decode 4096 (inflate 174 0x32e361b3c31188357e4e0c8ff5e72019ad6213baa2eca0ec6c240b0c5764cfde37fa8eeb0b10dc1829b7d8e54ad0309de9f216e5b83dee67400c3070df4c700d2f88c1819a6034ba071755b97aae36f00e0f9ccf4774ba3814129d14a2f02eb8e9f5b21458079be1e563c00fdabc18078316b2ca1d1fed40518ac631e18c0d9ccf4774b7efbc155cc77b99d0037f04265589d4c6f585807bb99f1f92c43fc58063d691264f0cd801971c4ebf62ecc15674006598aa806f6325ab00f2a999b1af4297b29)).1
private def s58 : State := .scan 2395197 4608000 79 4
private def z58 : Certificate := (decode 4096 (inflate 101 0x1970033e2f06073e045630b8d879fa0ab18c78679e2132ac4f02eb0568524f0031e1e23122a586299044f424629e96acd8c3e3bbb998014f0f0c178b040d563c0c46334cf1803cdf2933a00613b0c19f5e6fab01e03be0f55e82b307c801e552cba95833db96518f14f005daeaab9e95954)).1
private def s59 : State := .scan 2395197 4608000 59 4
private def z59 : Certificate := (decode 4096 (inflate 185 0x33c01862e361d055e877b9850e8684f7c3d9a674df3e3c9246430f36aca4ba5f5dee1bc1807cc43c3d9343802e141cb0cf21c75a627fea441130c57e96062e15e0c03c1886b7a42ab25bdccc374f3cd8c068cc23d18a0346eb656513fd763c04bf6145f4faec0cf079c6a777ebcc66e323060300d3401c88603030cd401280c46212308b4e8df26c32b07eee6787ef85753bb99e2f6ac0100306f06d860170a0c31aa3365e0c1837fb500f0bbbd608899953fda80c2155a13f925d5613b0c43700b00fd587b0a30f4e5acc30be96346)).1
private def s60 : State := .scan 2395197 4608000 31 4
private def z60 : Certificate := (decode 4096 (inflate 155 0xe301e1e52cf06f003fa0aae43bdcc6c30db1f2c0cf8bc18003972b58ef787512c18c80c15683f3b1bc3c7861b0e22183c185c2830037800f170433c947033fcec0cf880d8e80fd0c5c1120f060f00d7077e0c7831f101e0c1e43036c00f0f2d7cc2b8c67fc873a35c2838406d8678b498061c25aa9e6f6d039f9558f13bdcce9f90aacef567ba3c1ae38901ab218e42f6045807bb9860f98878796b4ecc98145ef87a06b0bbeee8e376ea61e354)).1
private def s61 : State := .scan 4237103493 8294707200 103 3
private def z61 : Certificate := (decode 4096 (inflate 113 0x1ed403ce2803005e95a177be9cc709a0aadb3370c46213635619def0e840335ccf33c2e8f060787a2803964701f02464fcc01886c698f035789f0f72baac22160a38300189baaad9337cf4aa620c37ca4b125b2dbf6122da163d91e4044f5333a0aae40061bebf4903560624a0cb315500cf2aa1a82b14058160cfe303e9126)).1
private def s62 : State := .scan 5070632049 9900134400 103 3
private def z62 : Certificate := (decode 4096 (inflate 103 0x47612180f42d5679bdc83ffaa2ba8e6578ce0c7a72b5887dba830c508c140636a918039e31ba4589e31aa858f64132c0084cab127a82ae83edd41eae620cf6498ae839969e213c63770b125b2dbf6122da163d9269c466e155af498ad0983eff5e600c530b12efeab23f25bd2c5df02db610df29)).1
private def s63 : State := .scan 5487396327 10702848000 101 3
private def z63 : Certificate := (decode 4096 (inflate 104 0x86c6a4bfc31daa0d248cc34df29624fc6119b862c6167821a2d5319a48b685833d1c0c06ce434df292b38e64c001eaf134382ae03edd4044ebf627adda135f8fb7bb6606019d54cf8265ad313afc7d871b821621378ce57a0858cf4aa82b141e1291299c466e0c31ec08ad090db5b76b00c30ef96f)).1
private def s64 : State := .scan 69460713 133785600 73 4
private def z64 : Certificate := (decode 4096 (inflate 114 0x2814f3c1bc18078f3ea180f2a95e977b98c0d1986e48cf6a9e73958186f639ed6bbb29ddd129a4b9765fab0624a0ce1387c720ff8de56ecf1d364731061be3c589e31a370ad0bd608597d42d610719baa03129a01b8306af1560886004923218b22187b02cb5a62741c655ece609dc1981924031acf48804e28d4e604da9102)).1
private def s65 : State := .scan 69460713 133785600 59 4
private def z65 : Certificate := (decode 4096 (inflate 165 0x3c3798d9e0c030c5c755f8bc5d52b5621f0e3c9246430f088063dabd752aa0abd5f9da0e3060af0601e0c5340ead4be1cc603be30a7f4b033d4c2bc81c16240361c7d8115187acac739943634c785ac53f5683300ceb780d1c196989ea73837f74cc035385ac18f2155cc40166dff34f6d581410b6c74f0f030c1718787971079e0de7a82abddeddbfbce281e92555ee86a3410fb978618d879f1e492320c18f4d54af73e1c191c07c28f76a9e68cb2ea85c1567642b0f06f7c)).1
private def s66 : State := .power 82593 153600 29 1 4
private def z66 : Certificate := (decode 4096 (inflate 120 0x3af0f06f0658202ab3dbe6d41e3db3fb4c140a3cce8f2b22e64c303af06ebd801ced40c00b8c3c3cb8dd5621f6ea03be1e99ff0e96a84033b4c785b180e86b3ec0f4b067c0a085703bb99e7879b78790c30a0519da88063dabd9497c1eee61c7d8e8f9e37b26a09f8c2412c31b1d0dfca744c301e0c4d8b00c3d2aeeb055737cec3c1fc28acfb)).1
private def s67 : State := .scan 8037042237 16003891200 457 2
private def z67 : Certificate := (decode 4096 (inflate 88 0x8d01a2d8586c1a0d30dce662eac8606223e663002197106509828f8043f420030cd78818d45fa679082c94613bd3c1e67341ec0aed23e2063517eb042e8fa8d3c1e67341eeb27109dd517875b4018241b91be6000309981ac860a1666511b3037b5504)).1
private def s68 : State := .scan 8037042237 16003891200 373 2
private def z68 : Certificate := (decode 4096 (inflate 114 0x22907ba4686f055d11e6f5c9ddfaf3191bc060aae30bfcedb9b8c1b4f189742e0abc43cdf7545d941ee8c6b5c11d03f773020d06986e67b34ee410b0839fc66d3b2c0cc22cc01bcb60aae00bfced27867d645429ddfa380f87961ef320c4a0c335e2063517e99c8b5d1755ad9fe7600542b508906e6e306da43cb4b7991868d04)).1
private def s69 : State := .scan 8697621051 17301504000 421 2
private def z69 : Certificate := (decode 4096 (inflate 98 0xc758a881a2d8586c1a0d30dcb7add189071cc0619af1031a8bf4ceeb1794472a568184ef4f0799cd3d70f303022a019ad6213baa2f0e1f4e92d2a2519b4ec831c9a3830014a89466d328d1eb0c018c2c360c0cf7c1101e6630021837c7f7a3369f24ebea06aa15a7dd961b563d04)).1
private def s70 : State := .scan 8697621051 17301504000 373 2
private def z70 : Certificate := (decode 4096 (inflate 115 0x5f4c37ff3d3c6125a544a3369d96066116600de2f17564b2d15c8c562a2068b6161b06834c3733d036ab98569780e33088771cc0619af1031a8bf4ce4431e9c86dcac0180e33088771cc0619af1031a8bf4ce4431e9c0edcac01c66110ee3980c335e2063517e99c8bbf02e62021330835740727befd645429ddfad95b87a01bf29)).1
private def s71 : State := .scan 8697621051 17301504000 317 2
private def z71 : Certificate := (decode 4096 (inflate 117 0xc9c8066b5884eea8bb283dd18d3301b57590f2b9d67e00f3d3c6125a544a3369d9606611692862240c37ca798582bcc80744c14eaa15a8448373718369e3106af49b98662fbba4ac08c46623508886223e66300219710650a21099643b216e55a89fe7686186ffe7a78c24b4a89466d3b2c0cc22d250c30cf5178bb817edd4180c3f26)).1
private def s72 : State := .scan 8697621051 17301504000 263 2
private def z72 : Certificate := (decode 4096 (inflate 115 0x4b21d08be9806030b042e8e6c3fb7507b99ecd22314ad4b0187a8bae08f3799cd28b2aa94222018ac573fd0f2e90e7f0799cd28b2aa94222018ac573a50f2ea0e7fbaa2eca0f74634cc01129a7f21e7207cc830038b4eaa15a8448373718369e313cdfc2edcab633fced169d542b508906e6e306d3c6279bf81db9706f7b99dab29)).1
private def s73 : State := .scan 11119743369 22059417600 203 2
private def z73 : Certificate := (decode 4096 (inflate 94 0x38f0c8afa8614f9a513053aa856a1120c85b9688fc3c77377ef462a450860e8ab14a8c4670b3d33c2edcac7be1e194fae71e1915f50c29e06b3c3f612c91d2a0e1889508c150019ea2eb092c5bb1188357c072e96e60315add6158f2b560c001189740560030c6d2990f)).1
private def s74 : State := .power 110096469 216268800 101 1 2
private def z74 : Certificate := (decode 4096 (inflate 114 0x2e747954badf5d878f0f741b1a8bb283dd18d330044a680300e8a2d07607606f21b72b0c2ff3b56a1120dcdc60da78c4f34c01bfb02200ccdc39ab0ac33dcfebb9e3022bea1853e6944c14eaa15a8448373718369e319a8bc5d56147f9d831bac2c437060a6df63952b40c277a783cce694563c0e2f1757b8fab3682165bebb)).1
private def s75 : State := .scan 11339936307 22491955200 241 2
private def z75 : Certificate := (decode 4096 (inflate 90 0xc17ef462a450860e8ab14a8c464f56e5841e12c39648e95070c44a8460a800e8317a7d738f0c8afa860c14f4ae0b189f547758588033b9042c5738f0c8afab858f018031522843074406aa5d80769ec4625d035581b50c6e916350c6e92000c1ee6f3e0504)).1
private def s76 : State := .scan 11339936307 22491955200 191 2
private def z76 : Certificate := (decode 4096 (inflate 116 0xdd61621b830536fb1ca95a0613bd3c1e6734a2e8e05863027dddd88c41abf270647faf3900cd6b109dd515806780c5e2ebb47bdcc335a541c3112a1182a0038cc221dc7301866bc40c6a221efc32d0febb00435815d90467add7b45723158a881a2d1160baa436e5a83f0f5d0650a61091845bb1188357e4e0c8fcaa5caab72acfb29)).1
private def s77 : State := .power 110096469 216268800 103 1 2
private def z77 : Certificate := (decode 4096 (inflate 122 0xf063be27664f3f0c22e8c699802253401807451683b03b16694c3cae187faee58030c6a2fd339167a2b0692b06fec0941825522185283154c319dbeee60472a568184ef4f0799cd28b2aa94222018ac5725906a54aa2c7ab745d686f7bce295188cc46a1110c447ccc600432e20ca1442132c87422fa60185720f6c814130ca13faee107d82179bebb)).1
private def s78 : State := .scan 12000515121 23789568000 199 2
private def z78 : Certificate := (decode 4096 (inflate 118 0x7088e01a5f11830334d2286186ffe7a7d2b776e5700e6e00864523b3ea8eeb0b10dc1829b6837d6e1e8e9fc9cc37ff4c700d2f88c1819a6910c0cf0b8bac20d248b7ef51fa8644a8d0f30430312aae71e19159742f1e188ecfaa3ba0c1beb658848c22dd88c1ea8f340062a443d9315a7d51ef07a56ac03002547a55818f4ac1e9be4d04)).1
private def s79 : State := .scan 12000515121 23789568000 157 2
private def z79 : Certificate := (decode 4096 (inflate 122 0xc060a6df63952b40c277a783cce69459554a11100c562b92c8352b470282618be179943305449841aba0393df7eb22a14eefd798cdc6460c0659e098636a7dddd88c41abf270647faf3900cd6b109dd5176418e145e2eb827e1d8d23ae71e1915f50c29f34a260a755093d82076e55a41fe768b7ef51fa8660a8930835740727aa730f81f7730cfb1e)).1
private def s80 : State := .scan 13982251563 27682406400 173 2
private def z80 : Certificate := (decode 4096 (inflate 92 0x61fdbf30d605764119eb75ed0308dc9a1e715faee11bdf4c700d2f88c1819a60f4862ec9a4ef7d31c034be23060669aeb175785defb39cc2619148ecfaa3ba0c64a1e58004774b7ef46280d2e95e627334a14aab83d9315ba33db59620d08e740582815e95ac904)).1
private def s81 : State := .scan 110096469 216268800 157 3
private def z81 : Certificate := (decode 4096 (inflate 137 0x11884f03edf986b02ba0780c5d5699bd8623109e07dbf30d60baa578f0c49795d161d8e0b1401cbeb342d1d6e9c0ccae046f98005461acf8f162db67bb00c01138eef7d31ce4c16280384f03ed4c8218394014f4ad583003636efc956002720c30baa0725633d608868cd1781088dca7420397c458d6b4063700abbaab3eb09d4c6e15a10180dab003073e0058180180f0b601ee82c300bbf8d6b)).1
private def s82 : State := .scan 110096469 216268800 131 3
private def z82 : Certificate := (decode 4096 (inflate 145 0x787ba022742955738f0c8afa8614f9a51224068dd6e1eee9f80f03248b7ef51fa8660a895ee6158b732886078b09864523b3ea8eea370a87a1b7be98e01a5f110646e1e56005b7edf986b02bb6b821823b06a14c0186f8f160199082ac5c600600332b819245bf7a8fd69207175625f0fbcacd0a555ce3c322b548795de732886078b09864523a1e85d1c193ed0745871bada031b149146e52808e431eb48d6230fb0a)).1
private def s83 : State := .scan 110096469 216268800 109 3
private def z83 : Certificate := (decode 4096 (inflate 145 0x11903a7a3ec3a0aac127f6ef801938301866bc40c6a2fd339167a2b0692b06fec09418255221852830f582618accd9f995f5217d4dc1e553300d9f68ae462b1510345b0b0d8341a61b99ecd22314ad4b01806a164a09862b1167e7b600638f0c8afa8614f9a513053aa856a118493730c21f7731a331d9f5477585886e0c14dbec72a40ce15b95e039bc1a4916fdea3f50cc151261060c1beb70f2baee64c3b599dab00)).1
private def s84 : State := .scan 8062646067 16043212800 421 2
private def z84 : Certificate := (decode 4096 (inflate 95 0x63af3900cd6b109dd51765076301e036e5806251508886223e66300219710650a212e90c5f7d0892d2a2519b4ecb0378aa43fcd50ad42241b9b8832831758494197dfac8a853b67c7a0886900018c00865c41806b1c16253e9150a76de82b0001b2e9202674155c83d70f)).1
private def s85 : State := .scan 8062646067 16043212800 331 2
private def z85 : Certificate := (decode 4096 (inflate 101 0x19ad6213baa2eca0f74634ce5f67e62ecfebb01802a15a8448373718369e313cdfc06dcac2dcdc19a60018e3311a84443111f3318010cb8832851084cb21d9ab72ad64ff3b5f431449841aba0393df7eb22a14eefd7900d4e5b6e583023fd79c8066b5884eea8bb283b1b09ac87ec0fbac)).1
private def s86 : State := .scan 8784674073 17458790400 313 2
private def z86 : Certificate := (decode 4096 (inflate 108 0x90467add7b45723158a881a2d8586c1a0d309001b77178bafd1ef79c4d30b10dc1829b7d8e54ad0309de9e0f33cd5b956008afa8614f9a513053aa856a1120905d6dd1883062b14a8c466235088862230eb3c3cc11200dffcf4f184946199a383000638cc46a1118dc10c03084c4ada0f94ec30218c965a6d0f)).1
private def s87 : State := .scan 8784674073 17458790400 241 2
private def z87 : Certificate := (decode 4096 (inflate 112 0x8a8066b5884eea8bb283dd18d330044a680300e880d46c31746f328398221270647faf3900cd6b109dd5176507ba31a6600894d0061e555ba2eae79cde450c30dffcf4f1849695128cda765819845a4a18aae15806780dba2efb1fd58315f938323fd79c8066b5884eea8bb283dd18d33978f60986531fd773e1837cab04)).1
private def s88 : State := .scan 9506702079 18874368000 251 2
private def z88 : Certificate := (decode 4096 (inflate 91 0x442450d605764119eb75ed15c8c562a2068b4459f1ee6158433f8ff1e1915f50c29f34a260a75501eeb21e869f5477585886e0c14dbec72a40c1bc06dcb00c56b7585886e0c14d1ec9a094e9f7ea1982a270a8e008afa8614f9a5060b18830622d66e3031eb0f)).1
private def s89 : State := .scan 9506702079 18874368000 193 2
private def z89 : Certificate := (decode 4096 (inflate 115 0xe221888f998c00865c4194288426590e845f4c030ae41cc3a2065a327862e8de64c383d3c6125a544a3369d9606611692862ab8594180610c6180e2d43b745d566a7f9d8014f9a513053aa856a1120dcdc60da78c4f34c01bfb018f0bb745d567c7f9db1b2a0c6eb0b10dc1829b7d8e54ad0309de9e0f339a7af0c5e63cc8fb26)).1
private def s90 : State := .scan 12394814103 24536678400 127 2
private def z90 : Certificate := (decode 4096 (inflate 116 0x90513053aa856a1120dcdc60da78c4f34c01bfb02200ccdece372682618dc5f7772de1f5bf7a31522843074558a546233859e985d501b72bdef87a14c212308b7623106afc9c191f954b9556e58b7ead06606f2b342955738f0c8acba171755a16f60ccae064916fdea18d4687960011dd2dfbd18ab5ddb1b3b305f98dfcd848a6d0f)).1
private def s91 : State := .scan 13116842109 25952256000 127 2
private def z91 : Certificate := (decode 4096 (inflate 101 0x6843074558a54623311a84443111f3318010cb8832851084cb2d929c31c93eeee5bc03118d2dfbd18a9142183a2ac5298f2b8baadeb37c6c528530848c22dd88c41abe3d94c3d553fa5c201995c0c922dfb0f45d60c0e07dbf30d607720880c6c5285300618ef904404721907c92019f0f)).1
private def s92 : State := .scan 120338001 235929600 89 3
private def z92 : Certificate := (decode 4096 (inflate 102 0x1e114b1b9baa8747fb500f36ac2930cf3cb803f0b67865c03e80b00f4ab18018f0f14031a3308e5745872cc6dea2eab34cde8b15f9e064916943d61e79b54f2280397d647b26a70332a18974b5812f88e67190182b3e3ec0b0f15eb04a745245ec2b065daea81aae411faf15836ca81b0c7b5b)).1
private def s93 : State := .power 2560383 4915200 47 1 3
private def z93 : Certificate := (decode 4096 (inflate 196 0x79f84f0636c93ddcc078a0c3c18aa3c27fd6378300e8684f7c3d1b931e72e1b61805ce830c0f0c6c74f4af7c0f1e06182e30f0f2cd2643001e06303a33b4cf8f16213df0f42d5708e21e9587bbe18c3d2182b15ee67f00c5780f97c45bc03a14b019637f27f0f7d300c2b91b932647eee61c66e323060300d341ed6cac787faee7c309d41e6734a2caaa50888062b030b5c3cb2039f8c00ef5879c17ebb1e18eabf1888300d543fb3e653488c52b52c0601a84603030e4feb87969c73fcaafeb66eb5019ee836f03210c69b2317eeeaa8cf545e07bb99e1f811585ebb)).1
private def s94 : State := .scan 10121193999 20054016000 163 2
private def z94 : Certificate := (decode 4096 (inflate 107 0x32710c8afa8614f9a513053aa856a1120dceee2f17730fead06604728530848c22dd88c41abf270647d8eaab736e9333e8b0e5923a541c3112a1182a0038c8f7985a37bb98195c0c922dfbd47ea19120346e530f2f2bddd25fd41a4916fdea18d6b82182194fae49f7f2d8c4f860c6e95383003a0aac1f0f)).1
private def s95 : State := .scan 11027569581 21823488000 127 2
private def z95 : Certificate := (decode 4096 (inflate 106 0x28460a800e33088771cc0619af1031a8bf4ce459e8ac1a4ac1bfb3eb7867b1fd77f860b8c07819245bf7a8fd4330544ef95798b69fc222942984246116ec4620d5f9383321175f97eada5e5745872c91d28303780c5d60c0e07dbf30d605747b2682160011dd2dfbd16f821823b06a14c25d03560187b0f)).1
private def s96 : State := .scan 11933945163 23592960000 103 2
private def z96 : Certificate := (decode 4096 (inflate 132 0x34360d06986e67b3488c52b52c0601a84603030e4f3e6043635fb97860cf2db745d7807eab8e8930835740727befd645429ddfaf319b8c8c180c034d00722180c0c3350f4b6dd175e8bdee67400c18c0c86b02bb208cf5baf68ae462b1510301ac10bb72ac40ff3b1e1ee8363030011ae2c2619148ecfaa20f8043cb4cf7755649bdf4db35886dec4320ab00656596b40472cd0f)).1
private def s97 : State := .scan 151062597 294912000 89 3
private def z97 : Certificate := (decode 4096 (inflate 102 0xc1b61e7c7924e4b307878378303daf631e2299e8ee96fde8c501a5d018bacd3edd4f0018dd4e54800d6bbb28df6b363a32100cb900dab29405963975c71ea0ab3631e007abc48622d121bc860ac8a49e1e2806348e632e81ab285805833e4c5603aa998014f4261b6c2a985daea81c4acd29)).1
private def s98 : State := .power 2560383 4915200 59 1 3
private def z98 : Certificate := (decode 4096 (inflate 223 0x1ee503c7818c0e8c3c3cdab2936e5c60cf3c1bc18074f425e28f0f5820aaf67b7502814f3c1bc18078f030c1718187936821eb2f0c31b0f3e068da127f248cea8c0de0c4825cab58cde18c3a1aaca337cf31eaf6090ef80063916edf1490031a0d922e83ddd14019e98d6b430023f80567d5ed462c0329860bd51cf0315e3c26906960300d423018187279f3021b1afdcbe836e55b48fedd4f0f5c0f7401822bea1853e6944c14eaa15a8448373718369dbd218bc5d744fc3bfa5aab15e1dbc1b61805c283961be525c2faec629e3db3feb28304aa4430a54b0072c8e01a5f119c803dfcc3b93df6b3602fe04b99919d0e9e3f55ca6f733a3e16ab)).1
private def s99 : State := .scan 12522833253 24733286400 127 2
private def z99 : Certificate := (decode 4096 (inflate 83 0xf32b819245bf7a8fd432256b8795c56fb59ca23ba5bf7a315228430502bd8143cb22f77786412cde566852aae0f61e65b54b2e5bdf4f3a5b4778cdec3c584c3229dcbb063e977a1d1e100ccf577b858cf577b938a96ed560007956915b)).1
private def s100 : State := .scan 13552107219 26738688000 103 2
private def z100 : Certificate := (decode 4096 (inflate 99 0x3c2fde8c548a10c1d156295188ce167a6175406dcab3ef55c60c876064916fdea3f50cc1063270f3f2fd763c03a0e59bcacd0a555c93db0ab0f2b34df6b36362781f6fcc3582ea8bad13eddf0508c140e50053d2182b181806c4f00f58f184262b5207ca76d23d22aa294361f3e0504)).1
private def s101 : State := .scan 171545661 334233600 101 3
private def z101 : Certificate := (decode 4096 (inflate 132 0x7831ec1803acdab0a461825589e07d8df29821aad43c3181d1907b2ef222c60f4871e877b99d0033f0dc317a4554159f1f92de960f6c996066e4b57136f002cb8cf6c171f973a3790c15e1491ea601ff88c794f547fc462454b8dc9b6d200346f8c30972c5df262b1e386563bbb998074f0f0c17899f2558f171e219f1e41862454358a7bb607552cc02e741cb3685606530ad54)).1
private def s102 : State := .scan 171545661 334233600 73 3
private def z102 : Certificate := (decode 4096 (inflate 147 0x53de0de0c03e6367823c5f6b363a1d3d07a7cd289829d542b508906e6e306d3c6279a600a057b5bc318d3eee6f457d430a7cd289829d542b508906e6e306d3c6019dcc3158d33f78a32474a8386225423054007198443b8e6030cd788180068e4dcc2b8467ef017b563cf19919d1e0f1e18e2dfbd47ea1982a24c20d5d01c9ea9cc2b9067efd80158f0031eb85783003ad83edd4187958877bfb23c6600af3e200b35bd3354)).1
private def s103 : State := .scan 186907959 363724800 101 3
private def z103 : Certificate := (decode 4096 (inflate 120 0xef3d4aef77730e47435eafcec18ecaac31cb781e22161928f615767bbb99e181e78be11ca0c156abf3b01d569b7b99801cbae440196b4f030c2ea90cef7f572dbdcc3d380b3c301e3c3dd00c6ea31a8d0466cc83caa6601d3c3c305e3a45971f9ed9022c0c502ed7548567136a96500f363a3211ec85158f0f14031a8db6aa165cc001e9bcad54)).1
private def s104 : State := .scan 186907959 363724800 79 3
private def z104 : Certificate := (decode 4096 (inflate 128 0x6721ce80c1c37d31c034be2306066983d218bb2692f0e5745872c91d2a0e1861d8e2eac0bbdcce8c86c6b8b09864523b3e1831ac0aa8baf93edd4f00d8e8c83d977959fe410be0f7733c303c304ab12188b4486f2182b22923d7057f29932c4eecbce81ce98cf52b552085970031ee86033d4f96a065a6f4b08d9be3c59405b1c13f1844a6cbd993039f0a2b19dab00)).1
private def s105 : State := .scan 202270257 393216000 97 3
private def z105 : Certificate := (decode 4096 (inflate 107 0x1a472eab96dee61434bfd65f2faec180f851650006b055c36f7f36d29d415618c02e7f04265531a1d1dd6f733a31e01e3c3dd00c68319e56ab00ba958c00cb8e27fea4400ad0601d058607d7bc53c03e5bc031100664cc1674c03c7878606493c3c300df5f63558f0c07a56300f2e0bd2c237924f00dab0a)).1
private def s106 : State := .scan 2560383 4915200 75 4
private def z106 : Certificate := (decode 4096 (inflate 90 0x66c083c6cac439918f09c641cc9870663c056ebf3b06000cf2aa1f1903558c1f5571e4fa3527aa53981efd0f655722c2400c3d380c481fc6a0ab1810c61b54ac7ac73da6c66ef07954b75530f9e55463c53c03c02cdaa59718f6986067d313c336b3d6910a)).1
private def s107 : State := .scan 2560383 4915200 71 4
private def z107 : Certificate := (decode 4096 (inflate 127 0x3c182814f3c1bc18078f3ea187a9651eee6350e0aba1f9dbbc063db0f3e06972ec3edd4181ace6ab54207b53c7f58c7190c518ae839959724fd993028bbb6187a06b03030e3f995dafcec18005de8c580618ef883e965ad2c6f5a03ba1e85ac18007c67dd99de0306d879f8418ef8c89fc901f04a730225b1e135af7ded22ab19af8677a6cbd80439ab1e2c1f95af5)).1
private def s108 : State := .scan 2560383 4915200 43 4
private def z108 : Certificate := (decode 4096 (inflate 236 0x3a79e2e75e67d8155ef87ba47fcb8c33f130c7217b1e2badddd3a0c53478797540d6177b36b0bcbe763dd0678078781e19703018e831e1e0f061700dd00c61e3c0c2e15e0c0783c783c18e8037803b418781bf216e5738faaef8eb7bbc3c0db1d3cf00c00c7ae7403c5c00f2b191febb83ed80f0b5a09e6e30190fef90f38afd76060f3c1bc074047062ef9000dfa55821799eeee5980614c404fdb6fa7f1f1fd2d5e9f5b07f0f17d006f0601d0d09ef87b20bc5f9d8301837fb500f0bb8c5c6d582366640c067c5e0c0cfc4c31a455415c97b60449e0c001c1ed9002bb0e65771bcb5613b84de2a868b54c7353a0c578ab4893158c12833af3e20367c20f0cf8215c4eee663f4b354)).1
private def s109 : State := .scan 5317915491 10371686400 73 3
private def z109 : Certificate := (decode 4096 (inflate 104 0x180fdabc18078314d8b3006f0157b9f0e0cbcd8ded4999c803136431ef354729e1e18615e7c40003972a9725fab4266120b107a42ab9e68cb06f154b7314fb443b280782aec3f56b4c4ebf620f2aa8e01bdc4f5333a0aac029e55e41613b98f943caac7c9233279b1806eabe4ab0612096648df26)).1
private def s110 : State := .scan 79371873 152524800 73 4
private def z110 : Certificate := (decode 4096 (inflate 97 0x122060cdc6bf5d8332b4155956f720965e406d594b927f248c862c2c7f7442c103c7c334dabc4fbe0870b5032d313afc7dbd98a00f69129f30629b0633f6e4801a9c0f1c03dbca4c10cf343b5731061beb65c6faec1969f3db23d96b7fca414463c0f19570607bdd4f8359e916f)).1
private def s111 : State := .power 82593 153600 31 1 4
private def z111 : Certificate := (decode 4096 (inflate 128 0x1b1d0c7b6caf9d81b6e2f9d818aa23c78633c3cdbc3c861850d5c63a3e78de8dc99c13fa586390838406dbd057f5ec071f63a3c199a5850079a4552c030f52b592ec6f5d87998787ba01ded5431fa42c7430c5cebccfd4255eb4c4fc62e061f655a477b98502e30f033490b5d07eac007818c0e8c3c0c1bd218c464f030feab3ea317033e01a7eed8e8eb76ea6dd4ab)).1
private def s112 : State := .scan 5970069819 11644723200 101 3
private def z112 : Certificate := (decode 4096 (inflate 103 0x5727a06aa1719eee89627b871b50300113afc7d871b931e2d5310044819923030c7b042c0c21d620f4b5f9e30018fe1ce95aad033784de33837c7fd61912065bcc72fb396060c7a3c1801b5c5bd6085884de26601a9cad61a7880328c6397d9cb16694d380063c433e3c83d4bd6a7af8fe0159d2)).1
private def s113 : State := .scan 6525425151 12703334400 67 3
private def z113 : Certificate := (decode 4096 (inflate 106 0x314f78378300758502491918f4e06eaa4832963d4f4b60ac49b985c28301fb53e2dbdcd23a00ccaad337b89ea739df94a0e0c314f4868f2093d486f015897eac0cde5d55ce77bce3ca00fbaf43f5684cc22d548243ab559afd8a6d763bbba7418a6c18cfdb92006a7db8600ee72e81ab24963560c07b26)).1
private def s114 : State := .scan 8191491147 15879168000 67 3
private def z114 : Certificate := (decode 4096 (inflate 95 0x1b908393de3399e3d51d23378e5c3175207d6cae83993028b78ce578ab04434261b6c2ae4a094ef9f48ac8b9953eb35fca51a086fcbd4a49f0e72aa0aad37d580124c433e3d4e6307955059430225c18357aecd77744b820cc9ce20cc0c92f65396beb0237c63d639ed6b)).1
private def s115 : State := .scan 8469168813 16408473600 73 3
private def z115 : Certificate := (decode 4096 (inflate 87 0x18e339eaec6e4c8c9ff5ab35fb107a17057b4df5be5a0c15cd7b60566be06d766181459807a06b00c46282b0319ea0b286045061d08319e0aca9bc57820c7ac132db1bc46e53a10045286abc215b55a68c8c00d46f950d6eaa5818182ea557747b02)).1
private def s116 : State := .scan 138838833 264652800 67 4
private def z116 : Certificate := (decode 4096 (inflate 90 0x180063752e96cad96c1eee8948a2bc1063d608608d6b64437cc4ec61771bf6c6120a1b0dad9340307440cd9dded656066ceef6ba73022399560c3f94e60460f4ac1baf4aa833db56dfa191418c60c91d8d5708607fa9cc1752ab33be0c3df190b8c3569055)).1
private def s117 : State := .scan 138838833 264652800 47 4
private def z117 : Certificate := (decode 4096 (inflate 132 0x78b8d8c0cf8bc1819f89861e10e8fd78ac1976baa074759e1dfd0158b8d8cf06f0f2190e8e8024ac6ee3727f7200497eecaf18003110ffeba0ae8f1d364731061be3c581833e3d0440bed64fd2b005799107c00b86f774480c00637518c01e9aaa0aae43bde3970c5d481f5b2ba0e6510d5e27df042bbdddd3a0c53736c1a9cb560188c48acd02db4800d362c33f58863f2a96346)).1
private def s118 : State := .scan 10182147633 20112998400 103 2
private def z118 : Certificate := (decode 4096 (inflate 111 0x433af68ae462b1510345b0b0d8341a61b99ecd22314ad1eadd17562cfaae39cea3f50cc15126106ae80e4f7dfac8a857a8bc5d7c8f7b99d0030d0745872c91d2a0e1889508c1501ec9a1e9a9ff880ebc0362781f6fcf7e4d042e13ddd28a072ba2c38dca6094e8a5143116890de5ab0600622d12b21580006f7d223d04)).1
private def s119 : State := .scan 166920453 324403200 79 3
private def z119 : Certificate := (decode 4096 (inflate 128 0xcb8d86c761524c63c88d0395d1fbc15661f6ea7862ef0f032e5bd6f4860abe0fb7507842a992d430031e1ee836f7518c0780e3fc5190c4bb018f7801ab218d242d601fab6b6c6af37d580124c2403436b2ca1d00c088b187b025acca7630d1c2a9c031e95aa89867865c03cf101d1907fbac2474159800cfe09b15a8c563c3000d362ca0066c75e957685807954cd64)).1
private def s120 : State := .scan 166920453 324403200 71 3
private def z120 : Certificate := (decode 4096 (inflate 114 0x2e38901836c3cfd08cf015691def0ea246cc799c7b1a1260a6df63952b40c277a783cce69459554a11100c562b92c8352b470282618be177dacd8e874f0c22bf3c0c922dfb0068e150f764fde283fa4528530848c0f5175e27dba9e003781e781843be8c1a9c0e0ab20fb751ea09ff86100ca5860df1e305c68c86b1d1c3e55)).1
private def s121 : State := .scan 166920453 324403200 59 3
private def z121 : Certificate := (decode 4096 (inflate 122 0x222615e7c406c38fb1d0ed6f1d1a086acbb7bb4f367b5600f1991be693e31c661ac0aec8e95270601ab060beb01828781db96417eab8d86cf0c44e852aae71e1915f50c29f34967b3986d5faec786397d66852aae71e1915f50c34729879897ebb1e464310d8d716130c8a4743d2b82b4a92787ba0d8d23c4f028798ce67b2155181bcad9082bc3ab36)).1
private def s122 : State := .scan 7845261291 15253708800 79 3
private def z122 : Certificate := (decode 4096 (inflate 92 0x917fc6f2175527390d37c78ac93993025589e4aada37b01dcec37a82c63e16c826da400699d8d5707b02c19faca730181ad9152c306fad961bebb836b6456693218012400d4f5fa485aae45b1bc582573a0c5368db00c4baae1e81c480124ecb0298bd806841f29)).1
private def s123 : State := .scan 7845261291 15253708800 59 3
private def z123 : Certificate := (decode 4096 (inflate 125 0xf19abc1bc1807cc406187a9705eee8c032985d67bba240c33c0e0af47eb6d80f060a053cf06f06233086301e06c6a4e26eaba4fb750618a118280c6d5230073c63748b13c635529c18bd7f60ab21f9d8319f6030181363e2fd7769a0af0bf568cc37245659cc98170c5e925aac23e1c3110b0b1e56ab30cdf3d2a98e6962808701b76b099d05861e81c156346)).1
private def s124 : State := .scan 12781844901 25141248000 67 2
private def z124 : Certificate := (decode 4096 (inflate 138 0xc734a2eca0f74634cc01129a00c03a28b41d81d8184262b5ce3d440061bfb02240c91c1a0f68b7f330cd81fbb99f0730457d430a7cd289829d542b508906e6e306b7e18b42799180c17ef462a450860e8ab14a8c4670b80b72b8eef733a3c1f706f55d23d5460f5c6c7436278108ee411613f78f807ae395627817582ae03eddd10625d017f7550033f0879e060aad7a0861758c5df190795aa904)).1
private def s125 : State := .scan 209538441 405504000 73 3
private def z125 : Certificate := (decode 4096 (inflate 132 0x606dbc3ccfd0394014f4860ae4a49e323886f48576bf3b185c11aad70e3c592faec629e79b00f2e36f03cf030dfc1566c63c03ff0c17781a5d2d5848e5daf60065c77a5bcad829e018021d44d1ca4b65f5d8c1e18a8b437c8cc33af1e01e3c3dd06deb5958f0cf00b9fc16440032cd004c00cf79a558f2460cd9b3e0596c2400cf0b660f210c3be160ceb7552cc32e33dd9d3d64)).1
private def s126 : State := .scan 209538441 405504000 67 3
private def z126 : Certificate := (decode 4096 (inflate 121 0x31e18c190ec0c922dfbd47ea19828dca61e5675cc8c719cf4774b7ef462a6d0f2e33ddccfc433e14889fb0d810e96648ac7777330c0f3f0879e2e0c5e9203056b755c63c03a787ae07ba0c0d333d51c0111630f6145630033c4074606384abfc5ea0b183d2c0bedd9acc65d0b55826f6c08970419935acca7630dab0f213a0c43700abe4aac6ed5)).1
private def s127 : State := .scan 12362768019 23931494400 67 3
private def z127 : Certificate := (decode 4096 (inflate 125 0x6f01c74018056b9defa6d6c8a9618a6410ef97c8fc299044ecc98191c444237262b0dddd3a0c5360c6f8f1829a0c8dc28b03140bb5d4aaa3f100d9c18f4e5ab30fd58199bc8e22211b82174bebb066cf6ac31ec98ac577744b832e96e3ad2c6f5a03bb9094302554aacc1cdf0441c4723190c64f2db11bfb9803d4f4b560c1bfc6a878e7b3d4ac0c7b3d69102)).1
private def s128 : State := .scan 14514976413 28493414400 71 2
private def z128 : Certificate := (decode 4096 (inflate 106 0x3cf1401823ba5bf7a315228468e050f514fc32e0a072ba33dc9c11893f785360d6f704fd81918c862c8575bbb99800874b2de561bbb9807971b781fda8747ef5470dbdf6777b21f72ef00f1e1ee836f0f222c1a9c156cbf3b1e19e0173f807ae0956416123976bd803d4f0f5c0f785f2de07bbe1587b04)).1
private def s129 : State := .power 216641439 419020800 73 1 2
private def z129 : Certificate := (decode 4096 (inflate 101 0x63915c6c85721cca9e0cd9ed58790df6b7353ab02de56c146b81ee8f0f6733d1d8337a430578524f1c197485569b7b99a3230e85acbc5f5d8c3151686f91bc7b67805cfe01eb8254f58220e2391c2478ac7b67805cfe01eb8347262cb8c78074f0f5c0f75ec78c127a319806cf1e95b92ab)).1
private def s130 : State := .scan 216641439 419020800 79 3
private def z130 : Certificate := (decode 4096 (inflate 97 0x674046b5a061ec99cafb59802353a870625d2d66576460cf6408acf36f1e01ff860bbe52608d49e370a2b1ed9e0173f82c8563c33c02e747d8d6123a0acc06d58f278012aa57f8ac0c9c6ed60c143aab19016677b5cc33ddf1300ca6219eeaa58a79eeaa6786f6e59763d57b0a)).1
private def s131 : State := .power 3551499 6758400 61 1 3
private def z131 : Certificate := (decode 4096 (inflate 129 0x606f2f8beddd14b2380f8115ca732a78021dab8337a0ab15f9da0fd08319e578eb4c4ffc58f64110c0031f9792ab30deea108605660f6c8265b635e8f4e0191b2b6a8b1b88d56b8729cb48e5d0b6180dab1ecb5a0de7ac640d56065f9621315ddbea9370aad7a3c5c47bba2522d9ed5863d93158aeee8a0c3a10633e3e19918c8606f2b9d0635cac033d691264cbe1f557)).1
private def s132 : State := .scan 237950433 459571200 73 3
private def z132 : Certificate := (decode 4096 (inflate 144 0xc8e219f292b8dddd828a8022564cb48e838e0f4b676f3f0879e2e0c5d1a088d7dacd811a9d43a88c795aad16f7334662b2f8446e5298a8d698f2156b9d78f00f1e1ef0355c218111feacdbc7807fe1ab0a2b1e19e0177c00b0006f55c6fee33a02a33a870625d2b6600ebb23baace2d3ac916d9e79700f5d50155c2182eaab8f5ce83be158f0cf07954b2ef81165c106319e956067adb1d5016600cf6d5331ef6f0a)).1
private def s133 : State := .scan 3551499 6758400 71 4
private def z133 : Certificate := (decode 4096 (inflate 83 0x46b5b22b3498cb97eb30e220cb3428b11500666240fe3590c1d69e985d5578430ef85833ade06c3ecb33bd16af1583799559e95819704e695d2334662bd9558c39cad73af26c838d99d78f52b1e1bd99558f0028fa615b6860e5cd97a55)).1
private def s134 : State := .scan 152714457 290764800 61 4
private def z134 : Certificate := (decode 4096 (inflate 134 0x2400c87062c6eda4cd23b9d1bcad5c677bc3a4fadf2f660aad37d5819b1bc4ccf547065a7cf6fd0d78ab044300ebf9491cda085c47bbb0515e0831eb04cb6c6f1aaa777a6cbd94ec00d168acbe3fe48900225a485e3807b78f53981127baa9bdee0c6b7ca036ad6ccf978643a2391c247be516dde381f292c6e23527aa53982ea556671d4158302190e0c185d5cd19ede1467552c1ed46)).1
private def s135 : State := .power 82593 153600 43 1 4
private def z135 : Certificate := (decode 4096 (inflate 117 0xf36a99d1e1f0fbab9af1701ff9a795ff34f00f06b8e253403672bd1e2ba8e64c6ea31b54c89f8c23122a5860df262c83ddd3a0c5360c67eddcc19642c67a554158a02d85530bb5d50382ac4fe554627daa837d2b9f818c4443a45d07bba4bb589030df262cb7d770683c6ab5c394982355ae1ca72d239742d86036aca532fa59baa02ab)).1
private def s136 : State := .scan 13512792951 26107084800 61 3
private def z136 : Certificate := (decode 4096 (inflate 103 0x78300f2a9c97ebb0044e3a00feab54ef78749f637899806a6aa82b9af6c0acd7c0daecc3028b5e8521acf04300c31630fe1582732ae443fef5821641eeec1457832e95ab2199100d4e078e0019d55f7560c36378ce57ab6ad9953c19b38a5d77d27a36847b294053c1938ddac2217c5ec2b4354)).1
private def s137 : State := .scan 236794131 457113600 71 3
private def z137 : Certificate := (decode 4096 (inflate 104 0x3044ebe061bcb55807c3eb64571c995c6eeec14540112b265a474155ff130c15e3c03c787ba0dbc3c88b06a705572bdba9e93e2ba1aa2b39ddccc1e5764763558c53cf3601e5cf0367865c1363059d36d58116066c0aeecf47294c1e2a3eb2ca31ee9e07c00b2e31e99d7b0233a0061a3a4154cd46)).1
private def s138 : State := .scan 3881871 7372800 67 4
private def z138 : Certificate := (decode 4096 (inflate 109 0x15cd6c8acd292b35ddd18066cf6ac33d6617e76838c22830a0b0f9f022b18c0c79778f5ce8079f843cf795adc7e763c49f1406b0485983caefaccc336f1e9563c3799e42c14f4beba1e81b307818a6261bd99e5d18b00393e2a2ddf933a6654f97665572001fae905946065c139a3260f2ef8527a86b033af69055)).1
private def s139 : State := .scan 182447937 346675200 59 4
private def z139 : Certificate := (decode 4096 (inflate 102 0x2e391e27531b932927ff0bc80ef904365ab711ad6c886f989d8c2ee37ed8c24143fbab061adf280dab5b2f37d77b88d5698fee9d8c3470aa7726515084303fd4e60ba95599c758d6280604569559839be0861cbf598711a31823543c73dac860eb30cf4ac8daf614869b686440ca35b0abb4)).1
private def s140 : State := .scan 4872987 9216000 61 4
private def z140 : Certificate := (decode 4096 (inflate 126 0x3bd6d88e44035396ab59edd4c3183c7b679e5c03cf107a5aab69e1dbc3c1e3dd3cf3601edab1e44bed66c0aeed0ac6171b657b0230062bbb367ca4e597914e460c17540f1d362ca3032e361b3cf2ef1ec093d2fa1ace86ab031e1ea56a320c01829e985d5ee838c18d1b8527954b30c0cd8e874f3de16b363c05829e7ad30ad69606016eaa6f2cc30336b3d69055)).1
private def s141 : State := .scan 82593 153600 59 5
private def z141 : Certificate := (decode 4096 (inflate 102 0x25915a556720cc9bc1ea33adfcb5623f3b41c62ed77c0b43229c8c186d581160cf5703e32af3e3054282ac7a9583d7a560deae7d401820e3780e316eaa61d0e770e93f3a0728a850559364c48a5d573d2b032e361b3e00563c4d8b0336f63154c097774f4cd71f7686b03073cacf54db557a55)).1
private def s142 : State := .scan 82593 153600 41 5
private def z142 : Certificate := (decode 4096 (inflate 219 0x18dac78e4385072c31caa0dc3972aa0af67eb6d8079703181e18781851f083ddea8e1bc3b3cf06f0601d3d0978a3e2cf0d3b79a3e36f2e0bf563ddd730bf3b41c66de0db0c02e741ea5ec2b7dac5028c07954ae0b994e2271da0abd4f876348dea59765ae086acbc8818f7433c1800755b566e067a9745eee8a00ec41e81ab94ef731c8861098ad18ac0c33c8730c1d13f64cb77a9997e9e1e27daa561e03dd8c6830c2cbce81aad63d5460f5c6c74f6278108ee411613f0cb9fc03d71b1d0d898dd6cef977852ab307b6498eb9761caa9559cd2ac629e79b00f2e36f03f34ac78a7807cbaa1824f463301e56b57d2ac1f7c2b0f0fb00)).1
private def s143 : State := .scan 3945550203 7701299200 103 3
private def z143 : Certificate := (decode 4096 (inflate 88 0x65727a06c6dddeb042e33ddd3a0c442c3c5a3410b08f7744be17901df2ec03d4e7063d396ca280c6b24380c7ba1e3e1973b0c9419bb82abc0ef7f331ba8c6c215608806348e6375584ce82c30f4af1d69605e2c10b587d75cc75ec0a9cc0af1569102)).1
private def s144 : State := .scan 4298883057 8380825600 97 3
private def z144 : Certificate := (decode 4096 (inflate 98 0x313c08446e085769cc98761e2830c2ea80c1585e30044ebf9491d520868b541ae18b184bb1f08065c68db0916d0b06755662550cc5fcec7057278c01b5c58c25d0182c4be16c931821bbfe6818f58c95c480124f873b1f0c0c44019542c424314c2c3de573a838329856ecac3471e)).1
private def s145 : State := .scan 58888809 113254400 67 4
private def z145 : Certificate := (decode 4096 (inflate 131 0x65c2e15e7c4071278062a108a331a7f8d60d4e02af2bbde1d169e81b1ade90add3edd40450072fbaf6282ac03acdab29821753ebbac4e61366801583732e2c246f2d5917eac00185977911bd51de37b6031ba974b656cf96a8c80ec3251ec110165bce6b7d52e755c7b5b2b065f50361d68fb002b5f60e60c8e23eeb06001a5d8eb1ef800cf2aaf6014cf91803d805baa99f1e)).1
private def s146 : State := .scan 4982753097 9654937600 67 3
private def z146 : Certificate := (decode 4096 (inflate 111 0x65c67e31cdc613b1843be91491772087ab5032b910b0f14186f8f411213f186d7175207eb0b00f774e8314dcdb06a72d584ecc722b3428c0314f4068e3cbe8629bd463007a70b82bfaf759afd8a8d0435e5e9559af8186f4775bde7131034ba0712c2154df042c0c276608d49e370af901a8c9eabc1861435baa99f1e)).1
private def s147 : State := .scan 1899639 3539200 41 5
private def z147 : Certificate := (decode 4096 (inflate 75 0x58160c147c00cc308d99878c7461f4b00cbed2ab35f036ba0aba5f9d83115e0cba56ac866463218d54e0191b2b72557588330c1f00dfde95830379eb190361d680d2eeecba1799558f3b40c06598aabd2b3d69100)).1
private def s148 : State := .scan 43691697 81408000 29 5
private def z148 : Certificate := (decode 4096 (inflate 93 0xf3c3cd9e3d3c65e18c3ee83ccf215ba3c783c1ba7954ad6f9d806187837a82b53eb60603177954c784752c18f8c81aac3da906b8d861e744dea85818035ceaa704dc1ae7552c1bd362c019eeaa61f3caa581ee48c10c8da7954cf801818078a61625d7a61b557b02)).1
private def s149 : State := .scan 5426787429 10586112000 103 3
private def z149 : Certificate := (decode 4096 (inflate 97 0x127b9003c8c2f1802275fb107955055a07dba8089d7ec4f5bb4d2bf1f61c6e4da7884f18ddc2c49621fe2c0c19f04a73028b78ce77cab7601eae620c37dda695f8fb0f20b1401825506feb1a47435bcb560c00079f7f035580f119955862454358a7a16b00c46282b0183d4ad64)).1
private def s150 : State := .scan 5426787429 10586112000 67 3
private def z150 : Certificate := (decode 4096 (inflate 139 0x18f6c3cf8f1e2e303a30f0308806002ea5917dba807a95d173261b553d03a382dee6143018f6c3cf8f1e2e3000f4acab7dac5012e55b166e30880622d7a60d4d60cf37ca608e99941c66de0dce8314c6d4ff53ef2c2bddcc063007a7015705defa731c661b6f2f93ddcc6cdc50072e581bcadc9cc306ff15a903e045759cc9814063007a72d7978e7cc6ea3180eaa82b23c74d91cc6eab0dfc155b64)).1
private def s151 : State := .scan 6524412489 12976128000 373 2
private def z151 : Certificate := (decode 4096 (inflate 104 0xc15126106ae80e4f7dfac8a853bbf5e63230c9618c11200dffcf4f1849695128cda76581bc46f590f430029b7d8e54ad0309de9e0f339a488dfcc300c213829d542b508906e46f218bc6241c7301866bc40c6a2211b87e5807110c447ccc6000c325042c18f88006044a320f94a1a4007d7c92f90f)).1
private def s152 : State := .scan 6524412489 12976128000 313 2
private def z152 : Certificate := (decode 4096 (inflate 116 0x8cc221dc7301866bc40c6a2fd339167a2b0692b06fec09418254f582618be97993001968ae462b1510345b0b0d8341a61b99ecd22314ad4b018069146f59863817ddd28a800e33088771cc0619af1031a8bf4ce459e8ac1a4ac1bfb02519282618bae7990622400ebda2b918ac5440d16c2c360d06986e67b3488b06a7038bc5d6393)).1
private def s153 : State := .scan 8190219933 16220160000 157 2
private def z153 : Certificate := (decode 4096 (inflate 121 0x301845bb1188357e4e0c8ff5e72019ad621203c85b95ac39b862555ce3c322bea1853e6944c14eaa03d81731a07f5dcf3070df4c700d2f88c1819a6910c0cf2d8bad4bf56036362942984246116ec4620d0737c7a1e5665cc8015186fa6380697c460c0cb61561e5691e96fde8c507a078f8641ff30d605766d042c41a191ca1aac03535833cdf0f)).1
private def s154 : State := .scan 9300758229 18382848000 131 2
private def z154 : Certificate := (decode 4096 (inflate 108 0x1e437d31c034be23060669a450c30dfe26187af30ae5b991850c308a50a61091845bb1188357e4faa879755eee6f00e13c0fb7e61ac0aec8233c28bb0692f001c777be98e01a5f11f5c3cd76a0044e3bbdf4c700d2f0c6d21eb49fdc647f3c0ebb3063dec40f58f1801b1b77e4ab00139848dfdd683795ac904)).1
private def s155 : State := .scan 9300758229 18382848000 101 2
private def z155 : Certificate := (decode 4096 (inflate 137 0x1e0c42241b9b8c1b4f189e698037f60440199b9c5723ec39648e955d0052a510e030022541b745e2eab1f3fcecf1430066b5884eea8bb283dd18d330044a680300e8a2d076076061098ad724fb36358207178bc5d56667f9d8f11283d2a311988d42221888f998c00865c4194288426590e845f4c0301bc06dd17561cfaae01e182fde8c548a10c1d156295188ce167a6785db958f77b99dab0a)).1
private def s156 : State := .scan 10133661951 20004864000 109 2
private def z156 : Certificate := (decode 4096 (inflate 97 0x399c5bf7a8fd43305449841aba3dd643dfd3f7807861cae8b0e5923a541c31998babdcef733a05199e8ee96fde8c57662ef6a4e2781f6fcc35811b87ad1fced700c21df48a50a600c37c9aece37dadd010efa5dec747907d2ef6382d563a0060550b19eb1ac181ef40bbe3d04)).1
private def s157 : State := .scan 10966565673 21626880000 101 2
private def z157 : Certificate := (decode 4096 (inflate 115 0x7a1be98e01a5f11830334d2286186ff130c3d7985b37bb9bd1584c32291d9f5477585886e0c037b72c1bedd4f572dbf6fcc35815d9046619ec8143cb22f7733c02e14362781f6fcd7a4d043f5a878f0877d22942986420acca4831ee8f036733d1d83300cf21c791dee6f00af20f65de447330558a0e4194b595a66006f2cf6fac)).1
private def s158 : State := .scan 138817287 270336000 103 3
private def z158 : Certificate := (decode 4096 (inflate 105 0x133c2400bedf5d832d37a5bc2d66c619f843cf03062ea40f814117b321868caa5d6faec600f33f8078609541bc8abfc305c722b3408c0de07c1f7f036f4803dcd33cb558f14044700ae37b75300ffc305c722b3408ac787ba018d06b79581ae0bc551780f37c78c00759df0b28079f8686b07b4d97b0a)).1
private def s159 : State := .scan 138817287 270336000 89 3
private def z159 : Certificate := (decode 4096 (inflate 115 0x53cf0953d4be8f774ea13300f42d5c07c3d368c603057b8c30e7c98b2808707954b50fd58035355a86f603847f8c28f8f260071b2d83ddcc3018625caa5701def388331e02b08d985daea81b181fda877d229fc821d2d43c31879e07b885864a0ce16603edd41c198f015bafcec60067880e8c83c42372933f82127a5bcad6f7c)).1
private def s160 : State := .scan 138817287 270336000 59 3
private def z160 : Certificate := (decode 4096 (inflate 192 0x1b0f3e3c78b8c0e8ced7dd56cb7b9bc7ae7404c000c600432e20ca1442132c87422fa60185720e61d1032d1340044e3b3ea8f1e2d2cb41be4d0fc31597b3ff101d789f6aca54afb58a19e0de0c03e621e1e0de8e0b7b99818783c1fe00c999430cebcf880f96301ea300c7a5c27dba806f631554771bdccd9fa81e0de0c03a1a130db6154c03755d060ab61f9d8f2e361b3c19208cf5baf68ae462b1510345b0b0d8341a60014f4062f1759a3dee6f97c460c0cd348a1861bff9e9e3092d2a2519b4f0f0c5748cfdf7542e87d7606ed3c5f50159b1dab0a)).1
private def s161 : State := .scan 5969143341 11630592000 73 3
private def z161 : Certificate := (decode 4096 (inflate 99 0x430c2bcf88000def554fe4919065c806d58f186d520b107a42ab9e33ccf2d82abd1edd4053de13da621a7e308cc218c01e9c85f5e3a68300d31065bcad33fe4132d688e5c31630b3c11c13f18483573106532090ea206298587bcaf7c00dac48186f9321a12314f76c600147954df26)).1
private def s162 : State := .power 3228309 6144000 43 1 3
private def z162 : Certificate := (decode 4096 (inflate 162 0x2eb1e1e1ee830c060dfed403c280033d2ac4b378e80300bf4fd5b4ac67a960ceb796c15e9373bbaa16cf06b8daa5817bb98c300db0cf01e91c67bf002b949febb8301a6803910c060619a80250188c4ba2eb953cde0d0c906e6e306d3c6279a600dfd81100666f6736c31d01f32e2063517e99c8b3d1583495837f604a0c12a910c060c1754062f177bafead11f3318010cb8832851084cb21d08be980615c83987440cb45930c696fbba500c19bd61e63b50787d57)).1
private def s163 : State := .scan 151730523 294912000 79 3
private def z163 : Certificate := (decode 4096 (inflate 134 0x3961e033d5893f630f2e5bdf4f3a57056e524f0cf3c72107f4bbe6a0ac4a4802f4e8a498019e203af0f030b2c701f5b2c1e9987b60b8e687a5bc068e3c918629b06b7ec26550b9dd5563b7bce20cc0c9658df292ca1efe30bbd90fb9786647091e43000614ca4400ac631e19d00f3f0879e060618f64c580044a8c5630033c5848015a8c563c3000d6080b30029e1eba957416059ccd64)).1
private def s164 : State := .scan 151730523 294912000 71 3
private def z164 : Certificate := (decode 4096 (inflate 123 0x7210603f6a1861dd3cdee400c9b15d4732a00335cac033d725763181a9b7d8e54ad0309de9e0f339a5165552844403158ae4b20d4a9545806014f4aedd17560afaae361b3e3b09e07dbf30d60576400f8543cbacf7733eb31ddefa63806005ea2ecaa49e006075e1e06165de4458c1e90c15741f6ea0cf6c1eaf80786088d018d6b40596de86b1d1c3e55)).1
private def s165 : State := .scan 151730523 294912000 59 3
private def z165 : Certificate := (decode 4096 (inflate 117 0x1160c1bfda807850036d605cc8194c4e4ff490182b53aabc0dd3e955d0052a510e0300225eae864e1eb25fbbb961e3c303d31c034be23060669a450c30dffcfa32af30b8ef7733c311dd2dfbd18a9142183a2ac0c3ef177ad24f003a2c57e7819245a50f5879e6d5f860bbc018bf9d060b28a05d2d904436958cf52c1bc552b82bc3ab36)).1
private def s166 : State := .scan 7131334581 13867008000 79 3
private def z166 : Certificate := (decode 4096 (inflate 116 0x9000e330863007a7215b27dba83ca01e5aac53bdcc396b9003c8ab58dee8b78ce0c7a6aacc07dba8089d7ec4f5bb4d2bf1f61c6e4da7884f18d6b31cd07a56a34134c00acd7e3ec3f7c10ae377744b8306af1560886004923218b22187b02304ec61b5618f64d4e01c7f3318c2400c1ec31dd5613b8331e02b00c31eae0fc96841f29)).1
private def s167 : State := .scan 7131334581 13867008000 67 3
private def z167 : Certificate := (decode 4096 (inflate 118 0x1e0c140a79e0de0c000313d03550d76a8cc218d848116c9eee945018d848f15c26fb58a00c12ac4e4162808758ad658b0ff55971cd415643f3b0633ec060062985655ccaa43780aaccb7b8ad481f022bace64c0830c2cb1c07c98b48f77463ca036ac98be0f7730231e501b56085860433163796ab0c111a037a4328bbf09861e81c156336)).1
private def s168 : State := .scan 190470231 368640000 73 3
private def z168 : Certificate := (decode 4096 (inflate 134 0x2287879d977959034ba43055691dee679ac26f16081aacf6f73307ad1d0b5b55f6b30cbbc78074f0f5c0f74781ac12b558f0ce8079f843cf17030f20c08b77e049801fe18f0159fdd6067bf8c36ac3e4abd5edd4c1e2a35ae1ca4cc336f1e01ff860bbf34ab1e19d00f3f087ac856000c3470a4c00cf79a558f2460cd9b3e0596c2400cf0b660f210c3be160ceb7552cc32e33dd9d3d64)).1
private def s169 : State := .scan 190470231 368640000 67 3
private def z169 : Certificate := (decode 4096 (inflate 129 0xc78a321d819245bf7a8fd4330418974ae2eac1be1d811ae2c2619148ecfaa20f8043cf76a1e42655415c87dba983c5660e6f8f375f6b30c1e5c6de079e39083b107a17057b755c61807fe182ef0f03297ef8217cbebb00566eab30019fc03d7068e04583d330f77a82b018136514fc0d31065bcb84f7744ab1d08319e56ad57d5819b1bc582573a0c43700abe4aac6ed5)).1
private def s170 : State := .scan 11237743629 21755904000 67 3
private def z170 : Certificate := (decode 4096 (inflate 126 0x371800302a8829ff598773b0dea0ade9b8c36b8bd74155cefab70678c6f7c10b8df5d832d3e7b647901e7b6408b12cda2301e6fadd38610eca6a8ba8f774480c06e0c1abd766bbb9860cd8de2c12b755ed815983db24d388330324806359cb07bc82ae40038b4ea1dab7ac110711c8c643193cb6c46fee60018f4acd5658190860baaae0c7b3d4ac0c7b3d69102)).1
private def s171 : State := .scan 216296703 417792000 73 3
private def z171 : Certificate := (decode 4096 (inflate 147 0xc36b12061be08ad9953c19b38a5d77d27a36847b294180f96f03db1d1f61c041572bf3b1e030c388e4710de82ae17e76300618711c8e125259418336714cd378f6cf00b9fc16b41c46d16f2cbbc78074f0f5d50b558f0ce8079b3e146001d0d58c0d520c7923a8d6b87262b18030c388832cd024c54407636f1ed9e0177c28b115006659e797050566c63c59cb01e55f0958f091578aa838ddb1d5016600cf6d5331ef6f0a)).1
private def s172 : State := .scan 3228309 6144000 71 4
private def z172 : Certificate := (decode 4096 (inflate 83 0x48f820cc99d72fd661c441966851622a00ccc481fc6b2183acc388d18c11aa1e39ed542c18ef859401818112d730cf6d585531063c91d464f6b334662bd9558c39cad73af26c838d99d78f52b1e1bd99558f0028fa615b6860e5cd97a55)).1
private def s173 : State := .scan 3228309 6144000 61 4
private def z173 : Certificate := (decode 4096 (inflate 114 0x1807a55a566f94b21b6d5b8c8fc2d95b66cca7630dac48194c824e26341c71eb30c00c443ff932bb0e654f066cf6ac3c86fb5a061eca69dde9b2f653b00345a2b2f84773cd0e0c5910c0790aaf70de7ad220456303003110b0fddb149d6c8a971b8237664c1d103367771bcb558189d438312ef74ec61a38553b92b31f958fa55)).1
private def s174 : State := .scan 4303335897 8388864000 73 3
private def z174 : Certificate := (decode 4096 (inflate 114 0x3bc060db0f3f08b02a96cdfab4261b138ee746f057d526412cde060df043cdaa791401d06754c2b01d7b0f44cca0e306f065eedfab0037959c83fbc74d0601b13a98dc9a9d14a2fbf420f2a9603cf587c3ab578ce67abb1bd62227e30906af131bada1a130ddff340cf537c9be520d5cc4194c8243a891b31f931d69634d8df26)).1
private def s175 : State := .scan 100077579 190656000 43 4
private def z175 : Certificate := (decode 4096 (inflate 96 0xe58f5c12a78378300f98c66480f853ea7e00d058d725fab696e96c816cfd7b0dbca60876cbbddab0a4077462e36f00e41abc4ea637ac2c03ddd828acbe3fe4894be11d2a707bc8ab9056a750ebac4a5e3d8527a07120346e15a19164419d9583050eaac642d60c780b0f6f02)).1
private def s176 : State := .scan 7527479337 14555904000 67 3
private def z176 : Certificate := (decode 4096 (inflate 114 0xc11ae2c26cd262eb3ddd25b2ef2b23d855d9c73260a06fe30dac48194c822d6653a876ae0d7a82baaf6c0acc1f7f2b560c2401897405601863d5c1f4c822180113affd3fb055701defa68b4ea1d44d1c98ac0cd9d03d929f945a1ade90ce9edc955c8007169d438316b41c46d16fa7300306785ac182ea81ef8312e6f2cf6f02)).1
private def s177 : State := .scan 7527479337 14555904000 59 3
private def z177 : Certificate := (decode 4096 (inflate 105 0x75e1e0df20c0f0968dfab032d118f2e76bd02bb10e6510d5e24301e85c155eefab00249888846e530e9619e07056f0f2e32e552b8073701cbeb23d94b4a7fd6a6f52e96cd615c07323044ebf9403c2e8efb7bce18773ffd1a08575bbba7418a6c18cfdbb9cba06c08c01a5d0155ea5eb5380d1c3e55)).1
private def s178 : State := .scan 8227709973 15879168000 61 3
private def z178 : Certificate := (decode 4096 (inflate 101 0x120b6fdb6d2e96aac6b37874b379591ed6da93fb862fe72cb5c11113f8643a2391c433e094e605660e6f932180030a65224c5693dc317f3e9410c96a0043b5789a0d1db6f78756a750e0c593e516dde381f269c46b5b22b3498cb978643a232ed7c326d6fd801a2d5e2b065daea85acdab00)).1
private def s179 : State := .scan 175057659 330816000 59 4
private def z179 : Certificate := (decode 4096 (inflate 92 0x786031ad9152fdf042f97d7739a55660f6c821c72f23a8d6b87262ca7d77b86f2b06ebd94a029f5193f70aca7774a2a15dc24a72c0caa6864539e130ece581eed0ad23064e6941833cb5584f6ea029f51bae3a8c869049ed90a2cba9581e5bebc0d84a45317a55)).1
private def s180 : State := .scan 210464919 405504000 67 3
private def z180 : Certificate := (decode 4096 (inflate 128 0x9f43b5789a0d1db6f7330dd00f3f0879e2e3e5830df042bb5ddcc146b9d78f00f1e1ee836f0f0f2ef82170bebb1e48ea35a63cad983cae87b5ec63db3c06d58027866d63db563c608af0419932ba5ddcc08e4565f1ffbb72f6c0896b9867b6ac08cc3030b9d78f74f00f96f1754b599d5704e695d233078195e2aa619e7b6a99e06b033a02a3805630d8eb3a0ab3c50a)).1
private def s181 : State := .scan 210464919 405504000 59 3
private def z181 : Certificate := (decode 4096 (inflate 132 0x633d8011ae2cba5abd4fd5abf9491cda086ab500ee761928f75860b56e235adcd6fab5c38f4e0f67a82acc3033e58f0c115f9e064916fbc157e1f6ea018dd463612087cb50c53cf03db1d1e3c3c3c5011ae2d9208a09f86079e203af0f0f363a0e59ce554155a6f6ea7a2d3a876acf505697550e83066ceef6b2b18c7ae7403cd8ebd8119d18f00f1e5d5af006d1301e95aac3e55)).1
private def s182 : State := .scan 9891851193 19067136000 59 3
private def z182 : Certificate := (decode 4096 (inflate 102 0x6de0618e13c08458256b74fd5ba9cac240a08989f80f5789e05d60ab80fd581991066c6601e95ac27630bbd9342075bd1cf00cd6f97b305569bdba808d6b6456693178bebb8341e3403b1c506006a37ca86b7ed8c2db11c8806a72d55acdefa68b5e983535837ac860eb30cf4ad77c2ad90a)).1
private def s183 : State := .scan 264200643 506880000 61 3
private def z183 : Certificate := (decode 4096 (inflate 108 0x913cdbc7b67805cfe01ebbe4c6ecbc9f151686fdd663f3b18c3c1e3db3cf2e01e78b92ae27b75063c3c1e5de3d73f4e42cf004706faf61b3eeaab91432391507c78b61f5d8c53dda79b78f6cf03c8556a3c3f2c3c7b679edab0a33a035cb3a0ab2b55db7ec00c06ff19f9ac606721cf01558f286ac0cbbcad46)).1
private def s184 : State := .scan 4477977 8448000 61 4
private def z184 : Certificate := (decode 4096 (inflate 92 0x1d6abb6fd801adb6359df2706f2b3d6905541d6aba6143c855c8f6ea6223508edd562e74783c7ae75e590b03363a1d3cf785acd8f0155802256dbaca1818059b54ac608daf4ac0c79b54cebd2a9819f48e37125cab07d30cc0fa620c7b4c47954b00fa62f4cd36)).1
private def s185 : State := .power 104139 192000 43 1 4
private def z185 : Certificate := (decode 4096 (inflate 96 0x79bcadda3041e9f51cd3a26f068ecba16cf8021a4003a0f7686b00c73cacf5a4400b2e360bf4aa6365cd91e000c30e23918c8606f985f9da0f519d43b92d49bc1abb381bcb560c140a7a06ab91c1ea2c303c855a8f6ea029e3063550b067d78c20d1be31e957d959bd9f557)).1
private def s186 : State := .power 104139 192000 47 1 4
private def z186 : Certificate := (decode 4096 (inflate 102 0x1e2e0300c0614faa1806eaba1ac182ed752de03130f2dd5580561e24127c501ac1215584dee619a832723061b563c608647376abf5960197db6428b12ebd2b0607b3d63154b3839822406aa2618e9ea1ac0ce9e558f5d5cd01cb9560fa61986067c62deae06c2158f4b30cbacf4ac3d8ca02ab)).1
private def s187 : State := .scan 104139 192000 31 5
private def z187 : Certificate := (decode 4096 (inflate 169 0xf0f061e0636351900c1a9aa961ec801587878f6158eafe552c5c2bc78b8d8e8684f7c0d3300af06e9e5551c76f73782dfb0a4f1fd3c3c3c540f06f0601d0d0986d9dc53f060c7a6aa57b9def0e8f8dd560d72c7a085e4faecf09f7555c3c477d2a98e8140bf956795faa9af5431c49ea675e430c2bcf8800613906185d5035f17ead0986c3b29237ac10b030886058136d083caa58c84155a8f6ea3c4f362c3d878787f734f27e80b31f8f878611d4b75537962830f335d5dd3d379ed02)).1
private def s188 : State := .scan 4025701323 7848755200 103 3
private def z188 : Certificate := (decode 4096 (inflate 105 0x1238662fe618bac15c9e3006d71630974060b18f84701f5bbfb1ba8c6c9962e18b1bcad56008841abd024649e6c60b319e0b1200493e1cec7dce78c68dc98ad34af8186f21558018d9b60d4e06ab00440194631cbe86c3dbca67119b830eeab0ae3051f0a30062f4ac07e490060af71861362c06dad64)).1
private def s189 : State := .scan 4025701323 7848755200 97 3
private def z189 : Certificate := (decode 4096 (inflate 95 0xc2271ddeb3cab042c33ddd12c4f02111bad9c6d40c0018fe1bc88b7a4305685260f099562637042c4262377e12ae40061bebf494701d162bf30c4ba030569526bff4bbd52ec63993028b78ce67ac78fb9ffc6f01cc572216163e3cc15f037096280dff340c7ac64ad6ed5)).1
private def s190 : State := .scan 4025701323 7848755200 79 3
private def z190 : Certificate := (decode 4096 (inflate 127 0x51e0f1eb853ec07f9d8311901cbeb23d9330a7e0cde56720ae73e1e1b1ae2c275d0557a9f0e638ce7a3b0660532ecd39901b399e8ec1b01057e5261972004958d1b8269a339ecd3022b5207c78c11d0060159f51bebf53362c00e86b01ebaa2f3a9c680029e81aacab3730a1be72cc99fed40cb4e2fe618b1c15661fab4261b0eca6a8b1ffb5d3a295482160fb00)).1
private def s191 : State := .scan 4025701323 7848755200 71 3
private def z191 : Certificate := (decode 4096 (inflate 136 0xf060306ff6a01e1148ff141861754b583498ce7a3b06f22ac737b8a517531b8568406036ac00c001752ac7b26bb29ddcc361b3cf06f06002cc6b5faee3206a0b2e932fac8f6045e57bb9811d83300cf215c97dba80de56720fea48c2b93d03635835395b9a93458afce37046a4ffad15a900e5ddb01c7401256f485572fd4c8ec9b600f4e173b305055769a0ab00eb36ac9a085c4faec3e55)).1
private def s192 : State := .scan 4400185167 8562278400 79 3
private def z192 : Certificate := (decode 4096 (inflate 135 0x4800600184e6130cfbaad8b37de5640d2e82afd3f56fa5de870556a9def3801d7fe977b5c10d96a9a57fe8c1a9c0e0ab20fb76fec6ea5d2d9acd3c43ff9331cd28b15b22187baca7302a173ff8de03473dbde710ed5cc419ecadab664c0a2de2c103df30dab1e418021dab98830df5b2e37d760cb4f9ed91e4079ede603057b8c30e7c7be52096648c14da3180c037abc6e153807d217b29)).1
private def s193 : State := .scan 4400185167 8562278400 59 3
private def z193 : Certificate := (decode 4096 (inflate 125 0x3c1837836c300b850744fa99f5eb7c3e83090a2dabddd55926746f2dec4765d0b55800072ee680f214739bdcde1e3c67d81b20c648ae7b994a22018e12addb7b9cc2619e45c97ead69a0728029e80d1c933788d039584d61fad4009562781088deb0aea37dac50060956243116896ee8fa9ce67a3b2e554165140ba5b20886834958cf52b032989e95c156346)).1
private def s194 : State := .scan 5523636699 10702848000 73 3
private def z194 : Certificate := (decode 4096 (inflate 101 0x11ae2c2619140c5be085a67bba253498f9406d5ad99f2fadf2f660aad37d5831ad915c5eb043ee5c6120a268e045884d7a00580c4b954c60f2aa0b28604ab8306af15608d59946b5b22b3498cb978664711f7583024463be1625cb1754b559d68acbc7b0af950d6eaa5818182ea557747b02)).1
private def s195 : State := .scan 93620961 178380800 61 4
private def z195 : Certificate := (decode 4096 (inflate 74 0x3c0c000c36b8b180f758ed9953c19b38a5d77d278dc290c0f94982190e88cbb5f0c9b5bd0deb40182734aace41600cc501ac1039552bfc560643af9f29b2f615a193c6d7bc6c23a967995601800cf2ad20ad46)).1
private def s196 : State := .scan 6103482651 11773132800 59 3
private def z196 : Certificate := (decode 4096 (inflate 128 0x3a30f4fe1fb751e3c924673d1dd2dfa26078bae93edd4031ba9ca00a7a43055887eac0cc88336378b04af7dad034ba5ab06001a5cab3d4156e8f1e032e5bdf4f3a57056e526e761e2cba07055e07eadea3183363788dc98ac0cd9ed7eeac86647091e43002cc67a387a598ae8418df042e17d770683c6bd6588a83e005833ade06ab9000e2d7a60d4d60deaa163d90a)).1
private def s197 : State := .scan 3020031 5574400 43 5
private def z197 : Certificate := (decode 4096 (inflate 116 0xd733caa80ee8787caa58b8dbc3c184722b2f8ffddb937064e69511f22d47e76838c2d8569737bdd38303027b922b1e95607c64058125a78c18d643043239bb55d9cc107186031d36303d57b0030300f67a56bacf30a2b1e1e2e30f41cc11c8a801bd2155b8f0f0c8e57a1456b06be231b5e95a6c5888c6d7a569b6d11e036b3d57b00)).1
private def s198 : State := .power 3591 6400 29 2 5
private def z198 : Certificate := (decode 4096 (inflate 120 0xf7211e061e18d9f0a2c4198e9e80aac0c067aaf6145818494df4356060f2ea6f51901a32a963490b6f0f062e063af6008060d4d54b0f6400ac3c3cb8daa5631b053dcd7837ac0ab7acdde2e01e3c5c6074676a20181eb85780f979edab1ebb0dddcde1e8fe16ac033d4b0f03f954b07b18bbc3c1d7d2a9675431b05c0cf2aec2ce83b3958df57)).1
private def s199 : State := .scan 8046615843 15526297600 67 3
private def z199 : Certificate := (decode 4096 (inflate 137 0x3affd2ef6b821b2d573b0f16c904504ff836163c068e5b7b985028c8af065d2b55a2f0e1861c47238494962a35a63f6c313a87062c9f2035835e30e4ab36378ce0c7a70182abcdedd9af0419933ae5e190e88cbb5f0c9b1be3c8061c47238867c10b45f5d8324751ad70e4c568cc565e3d81162a203b1c5061418907954b781aae7d519d6ffb603ae87a172ad72c0c67a560dd7b0ad080ecf92)).1
private def s200 : State := .scan 8046615843 15526297600 47 3
private def z200 : Certificate := (decode 4096 (inflate 133 0x367f69837f184e613668f158973231ef59f262c0bddcc3fa5de6d047a4fc6000637539563a3b866f5c885878b2e81c1591499a57f2923aa4111803f2803eeabd4e73bf2941f12374881410b81f5d8787ae09ec1a4806ee35a7f52de5640d2e554155a67c38c21df4bbdd60acca4c1c61b3dac48194c821d72f15e083326592faee0dad910de56ac184803136d81e959cf2add9e346)).1
private def s201 : State := .scan 8795138247 16937779200 59 3
private def z201 : Certificate := (decode 4096 (inflate 91 0x5df08b2ef2b2069740e0ac2f1d37a974c51be3d04345a80030dae2f490182b5af7508430222c6fe65a4741c707a56ab3c4e7820cc9964bebb93e2ba00cc82ade6f7d35b41f002c457b2c3e7c7a70608e4540112d52a664c1d14b9606f2b550b106b04059f0a)).1
private def s202 : State := .power 224979741 432537600 59 1 2
private def z202 : Certificate := (decode 4096 (inflate 118 0x1e78b9d864a0ce1415c1e3d8de26601a9aaa0ab15f9da2d3a876af26564bbba25228a83e00560643af9f29b2f6526f030cfc21e78b8f963c30456a40f814117b32e87518d36bb2dddccc33a01e7e10f3c5c7cb0653208b59919d78f74f00f96f03db1d1e3d7541585d5704e69511630f6525630b818711a319866de3c07b5ef14f2cfc8ab)).1
private def s203 : State := .scan 224979741 432537600 67 3
private def z203 : Certificate := (decode 4096 (inflate 109 0x18aeeceee3795adc7e76304722b2f8446e525d4faec1e3d73af1e01e3c3dd07f7598fcec0c31b0d9e79778f00e9e1eca4b09f5d8f24751b1ab181159b261ecf756bbede5600cd6a3278dca5933283d458607edc30cf0b558c20d5d30a1fdccfe303390e75e3dd3c0f8f165c00c1bd5c607bddac0ce8f2a99d7b00)).1
private def s204 : State := .scan 10574047827 20338278400 59 3
private def z204 : Certificate := (decode 4096 (inflate 117 0xf3c426f19ccf4765d0ba3906f791f873955474de1e2bc10664cae977744a45150066560630676560c143aab1921559e0075dd8de326560bbba5551d6f255673c38c2a33a87725a97b9c8c186d58518030c3a1ca9ea5bfeab00d6d88da0df292d27d772093e280d6bf959a148030542ba1ef73023b2eab81d6f0b58060067a55d0d9f0a)).1
private def s205 : State := .scan 4786803 9011200 59 4
private def z205 : Certificate := (decode 4096 (inflate 105 0x30075c19c2604480d46d81e9677c3006298583d9e956075baa99f003041ea33a37ca5e3326044adbd24053e8c5975405995f01cba16b3ad7f8b0f363a1d3d0b5819d3cab1ebab9a03972ac1f4c3303e98831ed317bc600cd66c806f63154c303add557a564ee989e5618fba3d2cbb1eabd2b73d2a55)).1
private def s206 : State := .power 111321 204800 43 1 4
private def z206 : Certificate := (decode 4096 (inflate 125 0x75baac78787ba025551d6f255673c38c2a33a87725a97b60449eb6fd0c8a723060baa078e9b182cd6f31b0251a69742f86569b43b6fb4460187b4c5ec293c3c0fb54ac3c5f8021dabc4c6eb6596faee73c10664cb25f5dc9f15d00664156f37bc3ab4c307c037fe4660fe005818b8e4106ae9850f215723dba80a78c332acb315743229755ece8f851987d57)).1
private def s207 : State := .scan 111321 204800 41 5
private def z207 : Certificate := (decode 4096 (inflate 110 0x30f75597d587b0f07f9a78965f6395e811620c18c927aafc43d2dd54deab8625f4361edcb1cf2b3d4b03d37d2214667cb8d8128a621d6f57061e9bd570c079eabda44011e0300a057a560f5e958336ddf0df42a6158c61e3d2ac0cf69b1823667558c53cb780c975cc75e954b14c2ca0c78dec640586d9479edad46)).1
private def s208 : State := .scan 3450951 6355200 37 5
private def z208 : Certificate := (decode 4096 (inflate 78 0xf03c8dec0f4acf7a6d8eb171b7807088d6b64437a382f0f39a556720ccbdb0224f5b63aa078eef5b6232eedc30cf0b56018f58c85ab0f0f740302256dbaca181805bd5f887a5baa9bd57960f5d4b755667963c31df0ad36)).1
private def s209 : State := .scan 3591 6400 41 6
private def z209 : Certificate := (decode 4096 (inflate 68 0x3079bcac78b8d8d7d8e57a0464cbc234d2e85e3819ae5673e00588469ac6ac180c2f4b07b51900c36aaf4ad4631b039e567aaf6009efc5f17a56378f5d4cf0033e98661ebb5d4aa63a54acf5)).1
private def s210 : State := .scan 3591 6400 23 6
private def z210 : Certificate := (decode 4096 (inflate 138 0x3c677d2c0de1e0dc481aef81199e2e7461e5df5803035c115780f2d679b5033b5103c7b5780f932627f5c63a3e0c374037836c795aacc37bef3c030c747c186e806f06ef50589467b5103c7b579932c4273ec15e019e0deb5a022078f6af206ac8631f192d82adcfad87b18fc24fb223c8efaab80dfe7f0f17ef8591fa3dd80ca950d828fa1aac028fa1ade02b27e961e2fa55818f0cfa4198fb00)).1
private def s211 : State := .scan 3259367559 6367150080 73 3
private def z211 : Certificate := (decode 4096 (inflate 109 0x6f8bc181590c721070888c760d9955856f6309c832de5725cc80151ddaac01f782ae17e76979e0de0cd8cc37ade90ab52ef78747f3d5dee6ce73644048e6c56d55d8ceee89563070d67c78b0af774ea1d4488d02e96cbb00e8b15a903e4d4ebbcb99f0abb41fa123c4c6e5260b900dab1e8701acd760c6b47b5b)).1
private def s212 : State := .scan 48647277 93634560 73 4
private def z212 : Certificate := (decode 4096 (inflate 98 0xc1503c1bc19b198483e8c1a9aab3110c0c9419c2560c00d23aa18002ea55e428e137bc3ab41886c6b8b09b356dc93f1874247319740d5942c02c19f04a7302b3a9b02a98067557931c1e96ca1811201d7fe977b5c10d96a066c66184a449b2db118a7bb630b27c8611007956916f)).1
private def s213 : State := .scan 4116187341 7982346240 67 3
private def z213 : Certificate := (decode 4096 (inflate 100 0x31eff61e81b087f56065a25589e07dbf23795d1d637b31f977acf8f410aec399302b3a9b02ab8656aa5d8f12facd0a555c01d8e0ab52fd581968a6f52e96cd615c0732a85cfffbb82acd7e760c6b6878f915a3a1d46351a08cd994ec61b58903299049c0de5ab0a7c1a4f462b3d69102)).1
private def s214 : State := .scan 1569267 2926080 43 5
private def z214 : Certificate := (decode 4096 (inflate 105 0x60b31651e1e18bd4c0cf005977959a14ab492da3a26f6c0897060d5ebb35ddd12e0833270e6ac78b1b88d6b64437cc4ec61771bf6c6164f90c1829eeedd560c08643a23910f486240089552df96060cf6f0a3069319036019d54b30f0f00600a7d47f9bfe6818f58c5530c06d67ad20aa8067d317b0a)).1
private def s215 : State := .scan 2637528453 5149900800 73 3
private def z215 : Certificate := (decode 4096 (inflate 132 0x31fb57830e874587d2574ff4b7e636a9cd3fa5c2019959664f673984d9a526000680029ef70329741560c0ceb780c5d7e3f3b00c07ed5e0c3a00c8472a40069b411b93fa5c2019959664f6739848de5aab00654312e81ab2b55e2ad39bd5487aa6654fb472ba2c38dd6caef399302b3a9ce434df2640596380f94a1a0ccfadf9a1d4488d018d6b40596d90230a3e08860044acd04)).1
private def s216 : State := .scan 61337871 117043200 43 4
private def z216 : Certificate := (decode 4096 (inflate 128 0xcb8fc21b9d43a586363a1b4b10a1abceef730a186107c91b57ebb004561366853ea7e039e33e15e6bd2de2eab55bdccebe85ab245b44c7880c78b0f16130c8a4743d2b82b4a9307184ea1dab8337a0aaf57d5819b1bc58256c303cb561071845061d0831be09e6874b0df1e2c185d503564321dcf2b5927060a84218111637f32d239742f33be0c19d6f038c3569102)).1
private def s217 : State := .power 68229 121920 29 1 5
private def z217 : Certificate := (decode 4096 (inflate 131 0xdbc3c18b818e8cff1620d2af1408c0c0953de02c6b1aae2d22060dd3d57035055818019e9581837d0d580c19b6ef8bd80182196c2aed106036b3d57b0a2b3c5c060d1954ae4f5d8ddaa561e48832ef3065f9f0acb06f00ac89d9d30f171818f139a556720cc9bc1ea33adfcb5623f3b41ecd0aa741ea2c307c7b7fcd0f2df5e069000e5d0159b56916c85165c6c743aaec6ab)).1
private def s218 : State := .scan 90949257 171663360 47 4
private def z218 : Certificate := (decode 4096 (inflate 89 0x1662c7880c786043b5731067b2b6ad99457820cc9964bebbdc4680741df59e91022b1e2db11c8806a72d56b3eac0cc89e958375ec08b1060c1be82abb1aac3c3d7033efb1c8a83e3c5b0faee4127e742d60cf8053a0e30c02aecebde33c031cf2b3d69100)).1
private def s219 : State := .scan 68229 121920 23 6
private def z219 : Certificate := (decode 4096 (inflate 151 0x5c0de1e3dd0d068ddbcccf173a619e3d71e0a1ade0db01e1fc2f93ddcc30f4cc02bc1ba05cf2d55bc6f7918c83e78dee916278de0db1fdd650cbb5d4b78bafcfad81baccfad947879e06767ba99e1f6ac08b0f00c6b9590c67ed0ac777555c1ec0894198f0bbd2b0f03c0c061eeaa58af600609250d5818b06016722f7965ea8063af4aa58f10051f48da15bf1b78523c003033acef858181ecf5806019d54b755335ce8fb3af69100)).1
private def s220 : State := .scan 29816073 55603200 43 5
private def z220 : Certificate := (decode 4096 (inflate 86 0x303747830f6e3c3bd57b024181d1f6770cc836c7e68c1ea63c02b006789b2183cac3ddf3600f2b03e90554303e98bd856c00c015e50d860fb3a0dad464030d9e5530bb5d4aa61f3e14606001bc5c60dde9580607d317a567a95a41b7a62f4ad46)).1
private def s221 : State := .scan 37594179 69504000 43 5
private def z221 : Certificate := (decode 4096 (inflate 90 0x18287437213d0be187ac157060f1ea5607d2214581807836c74f6bc0cf173c05860759b54b07ba0ac3daf91f9da86ac181ecf4aca1aae41b7a621aa86086062d85b0faec1f4cd0f3cad36300c0f67ac62de02ab0300061ae63af4aa5833adeae1e5583cad46)).1
private def s222 : State := .power 1296351 2316800 31 1 5
private def z222 : Certificate := (decode 4096 (inflate 74 0x390803018d87da67c28b1c30f50d583079b54b03db798181286f2f87e76019e9677c876dcc77c2b0c308560f5e982ed752cdaa5807d317b92d800c03359b21d6f570607bbb435618062eb3d63202c143ade16ab)).1
private def s223 : State := .scan 1296351 2316800 23 6
private def z223 : Certificate := (decode 4096 (inflate 121 0x1e1eb8d9e1973aad46f7870183c1b63af600601ba3e86b061f7734b7478f5de0d71b54ac0777450f06fecaccfad8180c5c2bc3db56008c03788aba13db54c7e463a1cfd0158bbc3dda31b18783747dd56018ef8306eb11f9d81f488516060300db1d3d57060f1ea561ebaa0313079581f482aa180f8c5bf6cf067752a9bf160303cdf482aaf69100)).1
private def s224 : State := .scan 6217553223 12327321600 193 2
private def z224 : Certificate := (decode 4096 (inflate 108 0xae71e1915f50c29f34a260a7550ad01b492db73307f5683fa31522843074558a54623311a8444301833c0edcd81fb75010c8a4767d51dd61621b830536fb1cb356e1e563dcca73c4a14aab9c786457d430a7dd62f288800e12308b762300c8dd6cb1091845bb118972aa0b3a605764119d7416517df5a187b0f)).1
private def s225 : State := .scan 144594261 280166400 79 3
private def z225 : Certificate := (decode 4096 (inflate 123 0x1be1ce96ab50ef73300ee706af4a4bedf5d8c1e1b3dab0f20eaeaa35de3c03a787ae07ba3c3c79754ad64bf3b1e19e0173f807ae363a1b2680c8806a70359800cfe09b6c0f4acf22b00d168af065d2b5643323190c6aa700c8d95ad66697c218159ee5398111630f60461e9c2d56307806275bf85eface59752ac629e19b026c580f2af5cac78a79eb6f)).1
private def s226 : State := .scan 144594261 280166400 67 3
private def z226 : Certificate := (decode 4096 (inflate 141 0x1977c20c7d161cb2474a838622542305400719036badcbc6fb751e8a9fb02271da0ac53edd4c1e2132aa0aadc3d546181ee8f0f768c719cf4760dfda3887aae3fc305de1e1e3c0c1138e8018154821ff2f91c437a42bb5f9d8c00cf101d79da8846e526086e01661e781e18e83a1acdab5b30300180f801645eeec143b57310618ef9045ecca4bb5c58de03055aafcec18006d587fc870601aefad999e336)).1
private def s227 : State := .scan 144594261 280166400 43 3
private def z227 : Certificate := (decode 4096 (inflate 163 0xf00e9e1eb81e28393df7eb22a14eefd798cdc6460c0601a6803910c060619a80250188c42461169d62a5e0f9343f0c595bcc8c063ac5440d16c2c360d06986e67b3488c52b52c0601a84603030e4f3e600de2f178baf15f8761c9c191febce40335ac4277545d941ee8c6998022534018074406aa4130c5602cfde060898fcab761bbbb960cefee381635625def3831c2753dc564fc6003afe53265c47bb9871f83d979ddb01d85bdeece70959a481c15703f3b1bc3f0a)).1
private def s228 : State := .scan 6569268993 12703334400 43 3
private def z228 : Certificate := (decode 4096 (inflate 123 0x4a9e0de0c03f4bae73d240708ff29a7f118a517531b85684072fb1ac001365eca6085733bbb963d7030c19bcacd0a5554822f27e03b0f16130c6f4860adca4c1c60c3066c6f1333d51d56f7f343b5790583028bbb67c110c0089d7fe9fd82ab80ef78756a750ea231e56ac86647091e43005daea96ac20e308a0c22dc25643019668053ad796060cf6f26)).1
private def s229 : State := .scan 168041979 324403200 71 3
private def z229 : Certificate := (decode 4096 (inflate 127 0x44ebf949b410b80f77303a1d46351a08cd9953c19b3d1c0bcdbf85b0c0f2d563181867403cfc21e78b8f960ca6410eb97066cf6ac31ec11cafb59c9f15d0d517d3ebb183c31406b042d58c63db3c02e747c08ce8c7859f60d52caf63c8393e2ba1aa2b39ddccc91d464fdc2ca1d060c873560098679e5c1464f0cdac7b6ac2b615aee835df0a2ca0061a3a4154cd46)).1
private def s230 : State := .scan 168041979 324403200 59 3
private def z230 : Certificate := (decode 4096 (inflate 136 0x1f6b070dfeab4af870c46212188b4486f0556a9def0e93ec6f19caf56ce7978664711108dc129c038fb051f02a731a6d7637d08c14063007a72b5731dee6618bbc3c3c78b8dbc038eef59f1e8215d873233a787ae07ba3c3c7878b8e330dc9411bb32e87518d36bb2dddcccb47420c6795aad56f73307a732f8ff916619778f00e9e1eb81ef2d67865c03cf1428ac001868e149807c98b336)).1
private def s231 : State := .scan 3907953 7372800 47 4
private def z231 : Certificate := (decode 4096 (inflate 96 0xc78a7d0ed5cc419ecadab66515e083326592faef711a01d077d67a440b436d88e44035396ab59f5606644f4ac1baf6045883060df4155d8d5631701806112b6c46d6b19941ea39955d9f43229755ecebde31bc0d239b201bd8c5631818f54f4d91f435807bba7a661bccb0a)).1
private def s232 : State := .scan 7840740411 15085209600 43 3
private def z232 : Certificate := (decode 4096 (inflate 96 0x61e5de1e838c221f48a48a37ac2b84e6512065cb7acf8f411513f1848357898dd6d0d09180c21c06e14959fc6aa410b6be763c5c6c684c4ebf9491d52ec039931a111ad6c886f05570beac0cc8833b2b060a1d558cedc2061519d43831aa2f27d77b86f63206c3963d69102)).1
private def s233 : State := .scan 200566233 385228800 61 3
private def z233 : Certificate := (decode 4096 (inflate 105 0x1200db3c02e7f00f5c6c74f64158af6ea0ebbb1bc46e4c570bbb99ae06783c7ae75e3c03c787baf6525a4faec0335a8c9f549893e2ac6ab183c2d856318f5de555ec78c0c0a8576472e90aaca6f7333c0ce8f078f5cebc7866a511caf428cd2f0c6d0b2bd8015819229cf0987672b1bc0c3d4c3d4ad46)).1
private def s234 : State := .scan 126063 230400 37 5
private def z234 : Certificate := (decode 4096 (inflate 143 0x4403d57b3a60ceec6f768c7f0de56735055721f0fadf2d060ae69b98e5f5dd8d7a4c76cbc321d1bb63aa42ab1bdf0b2e3604234d63560c50eb7d781acd482ca3031a4599e96eaaccb0c32e61e1e22939a54458c3d9495d4eee89032723060baa06af47b75014f1831aa85833c2d6018c2cf6de588346f8d43560c25dddb1ab1e2e063e3202cd70a3c3d5c8d98ef4ac19ede005631b000dae67954ceab1baf6014c)).1
private def s235 : State := .scan 4193233569 8134164480 59 3
private def z235 : Certificate := (decode 4096 (inflate 139 0x1d199fa8745872c0f4adcf4996456130c8a4743d476adec07f48a50a600c37ca60865b5694c18bf9862c7470062fe74182ca28174b64110da5633d4b06f154ae0af07eb6d8e9e1841c6159afe528d763bbb9810ed5e2683476dbdcc286e0cf18d368215daeee6074336c1a9c158145bc748b1099807a16ab843d60996064218159cd2b21968c9687b2ab9148e5d0b6001ac10160baaafc46ad213d26)).1
private def s236 : State := .scan 4873217391 9418506240 59 3
private def z236 : Certificate := (decode 4096 (inflate 113 0x177878f0c684b0e598d61b564ca03faef7be98e01a5e1833cb60ab62fd58180ca5d7f280785d1df6f79c30ee7ffa3410aeb7774e8314d8319fb724c23aa17056f0f1e191f85e68305573beadea31833635e94982355ae1ca72d239742d8006b040581aa40307440cd9e8e04588acbc7b0af901a8c807a95ac996061edad6b)).1
private def s237 : State := .scan 113330637 214056960 43 4
private def z237 : Certificate := (decode 4096 (inflate 114 0x3bd364f67d813a604765d0b5730ef7e98e0181f292baee64c08472ba2c38deb0ef6ad298317f3c08de5b98065cb7acf81410c172dee660b559200300b06050d86d593410ba1f5d8787d57c215bf0c74300ebbb1bc46e4c570bbbb051507c00b0675bc0d5720ad7741aef812f6048f0f7210060604f724563d2ac1fb42b3cdab00)).1
private def s238 : State := .scan 5816420757 11184476160 47 3
private def z238 : Certificate := (decode 4096 (inflate 104 0x30f5c6cf3c4262bf3c0c922dfba1c5d5ea77bc3a4fb1bc672bd5b39e5e1991c44423704a700e3ec147c0a9cc6a3410d4fb58b8d8d11a072ba2c38dca6085771bed62e75e03315d0831be085c2faef711af5c381e55a4478acf173a32734aacc6e527ecbf5a7a617555c0dae61f3e528f84bd57b02)).1
private def s239 : State := .scan 3655827 6689280 37 5
private def z239 : Certificate := (decode 4096 (inflate 79 0xc3c3f37aec0d435644286cf560c5c6c61e3c5014fa880f35beb040d62e1a9c05561e1e18e7b2ec02df19015800cf4ac0c4d8b00ca1b053d571ba018fcd3c3c51e0cbee48c03755d06543dc9161e2e30f06ef4ad75d0d5767)).1
private def s240 : State := .power 4347 7680 29 2 5
private def z240 : Certificate := (decode 4096 (inflate 113 0x3c307c60dc32b58f7d2407e4a1c06aa18218c14f70cad46f96490d061bc056f016f00f3ec1a9ebe18c1a9d5e86b033af030c1778787971079e0de03600ce34f74f4868e819b98578300f0621ade1e67e29426019e16d3f1e80029e85aaceb37004760dc38f182ba1976baa2eaf17b751e2f6ac011e3c0c3df5ecf6a9587cab)).1
private def s241 : State := .scan 8381481129 16090890240 43 3
private def z241 : Certificate := (decode 4096 (inflate 145 0xf36f0f1e28031c2781f6fcf7e057639cc982819ac26f19c86e4a08dd99566bf620f42e0af6bdf4337771bc060ac69bf060d5e8216001b561dd55719847b215b60f42e0af57befc7ae0e5745872c0f40e8e45eab8c07abc48622d121bc860abc0fd581991066c6f193f343a586f8f538063d2b4da08627dac5c6de066cf6ac31ec98ba5f5dc2461519d43b92d4bdb0224f537c78acf00c4a2a11db1ab2cc55d0b0f6f02)).1
private def s242 : State := .scan 214398387 410910720 59 3
private def z242 : Certificate := (decode 4096 (inflate 111 0xdbd23a8eb720ec9b98e4127c5669863d851bc0c1e3db3cf2e01e7880ebd754ad99370c57767a3949ab2ede06721cebc7ba781f1e2c03273bb563023b2eabf0a511c8a80225a496af47e760c4a2a11db1ab2cd002ca0e450c8e57a04563043a4f6c8119819c873c05561e6650560601baacf4ab184bbba3033af69100)).1
private def s243 : State := .scan 4986009 9338880 43 4
private def z243 : Certificate := (decode 4096 (inflate 158 0x29efc462400397405677c33c2d58f17030eb2069740d7e5f6ea6f46e363a7bf0c177c278108b040e0aae23e1e275ffa7f60af0a49bc0c7807fe182ef0f0f1e2e36f3d6085b2faee10c0acc1f7f2b558adee6601d776378c99582eee660f2bb239740d98675e3c03c78aa158f0cf00b9e02ab00ba958de82ac5c6ea552cd8e830c446a15d0f4856c3f3b0625150a0ab28c595e57c076366b819e5977c00c0c3db9657aea80aac3c063d2dd063d755e9bd46)).1
private def s244 : State := .scan 134757 245760 41 5
private def z244 : Certificate := (decode 4096 (inflate 126 0xceb363f8061d0ea6020ab15f9dabbb3dab0cf505714de4f8a8b437eeb31f9da0e3060d4d60dec9963c40688d42ba1e90ab91f56ac0c18d1b856c00c06a32f6005b945b0aa6176ba954c3079eb190b58bb0f0f14030daa9e5560158787bebdbc78f146431b430a057a561ebaa03133db5768561e032116c802180cf52c3de02ab1ba0c3ccd7560158789b165df4c)).1
private def s245 : State := .scan 4347 7680 31 6
private def z245 : Certificate := (decode 4096 (inflate 128 0x9380c3caa5819eaf4358180de66993051f00330cd8fe01844c0d6db1acef9ce85acdaa58834d8b6d6318f5d57a5601b08560650d58f7e6b0d7e663f2b1f4ab9f5317b48330606f8e3c3c72d39a5770f9970c75e73c255b0def1c033d6de6363a30f063037f8c130a1acdaa568cd0fbb416187878f69b161e77c333cd8e80d7379674358ba958f52b06f96f5a42f4cd36)).1
private def s246 : State := .scan 99981 176960 29 6
private def z246 : Certificate := (decode 4096 (inflate 82 0xc6063dc4a5d01587a6d8ea85adeaf2091030629eabd059e558701a6cbde318c0c07433d4acef5d832c0aa59865c2ecf0865de06b055e82ab1e4d8c171a0add59130f2a9660f334d97a552c0c20e675bebdea6619b0db2bd2ad317a55)).1
private def s247 : State := .scan 2299563 4070400 29 6
private def z247 : Certificate := (decode 4096 (inflate 116 0x3a3032ef9e31acf1c3db5605f23044cf13643078f4ab07dbcad3300a3e916fd8508f0630f505601863af4aa5831d8d590c600c53caaeed077d246b5197bc69f450f0630f58d585f3b03018783187a82ac300c50eb7ab8f61460924679e55a4401060300d4d6eaa5bc2e7577033d4b2ea566ed6063c05e958069073f8c0c9b5317a55)).1
private def s248 : State := .scan 6286707 11673600 41 4
private def z248 : Certificate := (decode 4096 (inflate 122 0x19f1c8472ba2c396635877c879ced41e1e62ba10633c155a2f6eaf20f519d43b92b91f9d83128604f72456b040f1c787ba0e0f4f1831ac878cbc35bd8c85ab0f0f74031a5caa6795691c6318f0f1362cb9878188749f156b68bed667819b7879c873c0d606061d0d667819b58f6d58123c0784a416d829e7baa99f43581ecf4acc02cd8e815e99a6d4c)).1
private def s249 : State := .scan 5481 9600 31 6
private def z249 : Certificate := (decode 4096 (inflate 74 0x1e560650b00b36aa6397672b3d4b07b3d335d4ab9f6da6c58d22a966d52ca7cb06f03aac3c3d704f46f57060f691002b7e1bcb780acdbddd1ba787aea59b59eb4c2b0f062eb061e1eebde33d4de595e3d52b4c)).1
private def s250 : State := .power 158949 278720 31 1 5
private def z250 : Certificate := (decode 4096 (inflate 72 0x9f7e6bd0a30301bcb780add54c3a1c41828ff7ec03c3780b051f00330053caa6f2b062e363032734aee225f6b7478f0c03755d8d561e1ebbe90552c18d8eaac62ac00307b4d8c17a5846e989b679e96f57)).1
private def s251 : State := .scan 189 320 23 7
private def z251 : Certificate := (decode 4096 (inflate 173 0x1758cdfa584fba990ffad49283129742d9806783053d01598301ae39541b860d701e5d5055b07dba983faac1e7f334b9983747c1ab3eb6b4fc618386b3e3c5857bba7572ced78ab0434dab4a60c5d48072e554164b65bc80dab262c7fc6f2d58596369e95c15783f3b18d8afde327ef8607f2ad7e554071211303d2ac86f78e550c0c0e1959ea569b158f6d52b46cac3d2b1f8192f6ddf1074363add54cd70af57a592b3d4acfb3c0c01e567a9bcb2bda418d861e7a9851f675e96dac6f2b3d4b255)).1
private def s252 : State := .scan 189 320 15 7
private def z252 : Certificate := (decode 4096 (inflate 15 0x11fc603d2c5de552c1fcb4fd31bd53e55)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s252.Closed := by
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
    checkCertificate_sound z6 s6 [s5,s4,s3,s2,s1] ⟨h5,⟨h4,⟨h3,⟨h2,⟨h1,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h7 :=
    checkCertificate_sound z7 s7 [s6] ⟨h6,True.intro⟩ (by decide +kernel)
  have h8 :=
    checkCertificate_sound z8 s8 [] True.intro (by decide +kernel)
  have h9 :=
    checkCertificate_sound z9 s9 [s8] ⟨h8,True.intro⟩ (by decide +kernel)
  have h10 :=
    checkCertificate_sound z10 s10 [] True.intro (by decide +kernel)
  have h11 :=
    checkCertificate_sound z11 s11 [] True.intro (by decide +kernel)
  have h12 :=
    checkCertificate_sound z12 s12 [] True.intro (by decide +kernel)
  have h13 :=
    checkCertificate_sound z13 s13 [s12] ⟨h12,True.intro⟩ (by decide +kernel)
  have h14 :=
    checkCertificate_sound z14 s14 [] True.intro (by decide +kernel)
  have h15 :=
    checkCertificate_sound z15 s15 [s14,s13] ⟨h14,⟨h13,True.intro⟩⟩ (by decide +kernel)
  have h16 :=
    checkCertificate_sound z16 s16 [s15,s11,s10,s9,s7,s0] ⟨h15,⟨h11,⟨h10,⟨h9,⟨h7,⟨h0,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h17 :=
    checkCertificate_sound z17 s17 [] True.intro (by decide +kernel)
  have h18 :=
    checkCertificate_sound z18 s18 [s17] ⟨h17,True.intro⟩ (by decide +kernel)
  have h19 :=
    checkCertificate_sound z19 s19 [] True.intro (by decide +kernel)
  have h20 :=
    checkCertificate_sound z20 s20 [] True.intro (by decide +kernel)
  have h21 :=
    checkCertificate_sound z21 s21 [] True.intro (by decide +kernel)
  have h22 :=
    checkCertificate_sound z22 s22 [] True.intro (by decide +kernel)
  have h23 :=
    checkCertificate_sound z23 s23 [s22,s21,s20,s19] ⟨h22,⟨h21,⟨h20,⟨h19,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h24 :=
    checkCertificate_sound z24 s24 [] True.intro (by decide +kernel)
  have h25 :=
    checkCertificate_sound z25 s25 [] True.intro (by decide +kernel)
  have h26 :=
    checkCertificate_sound z26 s26 [] True.intro (by decide +kernel)
  have h27 :=
    checkCertificate_sound z27 s27 [s26] ⟨h26,True.intro⟩ (by decide +kernel)
  have h28 :=
    checkCertificate_sound z28 s28 [] True.intro (by decide +kernel)
  have h29 :=
    checkCertificate_sound z29 s29 [s28,s27,s25,s24] ⟨h28,⟨h27,⟨h25,⟨h24,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h30 :=
    checkCertificate_sound z30 s30 [] True.intro (by decide +kernel)
  have h31 :=
    checkCertificate_sound z31 s31 [] True.intro (by decide +kernel)
  have h32 :=
    checkCertificate_sound z32 s32 [s31] ⟨h31,True.intro⟩ (by decide +kernel)
  have h33 :=
    checkCertificate_sound z33 s33 [] True.intro (by decide +kernel)
  have h34 :=
    checkCertificate_sound z34 s34 [s33,s32,s30] ⟨h33,⟨h32,⟨h30,True.intro⟩⟩⟩ (by decide +kernel)
  have h35 :=
    checkCertificate_sound z35 s35 [] True.intro (by decide +kernel)
  have h36 :=
    checkCertificate_sound z36 s36 [s35] ⟨h35,True.intro⟩ (by decide +kernel)
  have h37 :=
    checkCertificate_sound z37 s37 [] True.intro (by decide +kernel)
  have h38 :=
    checkCertificate_sound z38 s38 [s37,s36,s34,s29,s23,s18] ⟨h37,⟨h36,⟨h34,⟨h29,⟨h23,⟨h18,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h39 :=
    checkCertificate_sound z39 s39 [s38,s16] ⟨h38,⟨h16,True.intro⟩⟩ (by decide +kernel)
  have h40 :=
    checkCertificate_sound z40 s40 [] True.intro (by decide +kernel)
  have h41 :=
    checkCertificate_sound z41 s41 [] True.intro (by decide +kernel)
  have h42 :=
    checkCertificate_sound z42 s42 [s41] ⟨h41,True.intro⟩ (by decide +kernel)
  have h43 :=
    checkCertificate_sound z43 s43 [] True.intro (by decide +kernel)
  have h44 :=
    checkCertificate_sound z44 s44 [s43] ⟨h43,True.intro⟩ (by decide +kernel)
  have h45 :=
    checkCertificate_sound z45 s45 [] True.intro (by decide +kernel)
  have h46 :=
    checkCertificate_sound z46 s46 [] True.intro (by decide +kernel)
  have h47 :=
    checkCertificate_sound z47 s47 [] True.intro (by decide +kernel)
  have h48 :=
    checkCertificate_sound z48 s48 [s47,s46,s45,s44] ⟨h47,⟨h46,⟨h45,⟨h44,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h49 :=
    checkCertificate_sound z49 s49 [] True.intro (by decide +kernel)
  have h50 :=
    checkCertificate_sound z50 s50 [] True.intro (by decide +kernel)
  have h51 :=
    checkCertificate_sound z51 s51 [] True.intro (by decide +kernel)
  have h52 :=
    checkCertificate_sound z52 s52 [] True.intro (by decide +kernel)
  have h53 :=
    checkCertificate_sound z53 s53 [s52,s51,s50,s49] ⟨h52,⟨h51,⟨h50,⟨h49,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h54 :=
    checkCertificate_sound z54 s54 [] True.intro (by decide +kernel)
  have h55 :=
    checkCertificate_sound z55 s55 [] True.intro (by decide +kernel)
  have h56 :=
    checkCertificate_sound z56 s56 [] True.intro (by decide +kernel)
  have h57 :=
    checkCertificate_sound z57 s57 [] True.intro (by decide +kernel)
  have h58 :=
    checkCertificate_sound z58 s58 [] True.intro (by decide +kernel)
  have h59 :=
    checkCertificate_sound z59 s59 [s58,s57,s56,s55,s54,s53] ⟨h58,⟨h57,⟨h56,⟨h55,⟨h54,⟨h53,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h60 :=
    checkCertificate_sound z60 s60 [s59,s48,s42,s40] ⟨h59,⟨h48,⟨h42,⟨h40,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h61 :=
    checkCertificate_sound z61 s61 [] True.intro (by decide +kernel)
  have h62 :=
    checkCertificate_sound z62 s62 [] True.intro (by decide +kernel)
  have h63 :=
    checkCertificate_sound z63 s63 [] True.intro (by decide +kernel)
  have h64 :=
    checkCertificate_sound z64 s64 [s63,s62] ⟨h63,⟨h62,True.intro⟩⟩ (by decide +kernel)
  have h65 :=
    checkCertificate_sound z65 s65 [s64,s61] ⟨h64,⟨h61,True.intro⟩⟩ (by decide +kernel)
  have h66 :=
    checkCertificate_sound z66 s66 [s60,s65] ⟨h60,⟨h65,True.intro⟩⟩ (by decide +kernel)
  have h67 :=
    checkCertificate_sound z67 s67 [] True.intro (by decide +kernel)
  have h68 :=
    checkCertificate_sound z68 s68 [s67] ⟨h67,True.intro⟩ (by decide +kernel)
  have h69 :=
    checkCertificate_sound z69 s69 [] True.intro (by decide +kernel)
  have h70 :=
    checkCertificate_sound z70 s70 [s69] ⟨h69,True.intro⟩ (by decide +kernel)
  have h71 :=
    checkCertificate_sound z71 s71 [s70] ⟨h70,True.intro⟩ (by decide +kernel)
  have h72 :=
    checkCertificate_sound z72 s72 [s71] ⟨h71,True.intro⟩ (by decide +kernel)
  have h73 :=
    checkCertificate_sound z73 s73 [] True.intro (by decide +kernel)
  have h74 :=
    checkCertificate_sound z74 s74 [s73] ⟨h73,True.intro⟩ (by decide +kernel)
  have h75 :=
    checkCertificate_sound z75 s75 [] True.intro (by decide +kernel)
  have h76 :=
    checkCertificate_sound z76 s76 [s75] ⟨h75,True.intro⟩ (by decide +kernel)
  have h77 :=
    checkCertificate_sound z77 s77 [s76] ⟨h76,True.intro⟩ (by decide +kernel)
  have h78 :=
    checkCertificate_sound z78 s78 [] True.intro (by decide +kernel)
  have h79 :=
    checkCertificate_sound z79 s79 [s78] ⟨h78,True.intro⟩ (by decide +kernel)
  have h80 :=
    checkCertificate_sound z80 s80 [] True.intro (by decide +kernel)
  have h81 :=
    checkCertificate_sound z81 s81 [] True.intro (by decide +kernel)
  have h82 :=
    checkCertificate_sound z82 s82 [s81] ⟨h81,True.intro⟩ (by decide +kernel)
  have h83 :=
    checkCertificate_sound z83 s83 [s82,s80,s79] ⟨h82,⟨h80,⟨h79,True.intro⟩⟩⟩ (by decide +kernel)
  have h84 :=
    checkCertificate_sound z84 s84 [] True.intro (by decide +kernel)
  have h85 :=
    checkCertificate_sound z85 s85 [s84] ⟨h84,True.intro⟩ (by decide +kernel)
  have h86 :=
    checkCertificate_sound z86 s86 [] True.intro (by decide +kernel)
  have h87 :=
    checkCertificate_sound z87 s87 [s86] ⟨h86,True.intro⟩ (by decide +kernel)
  have h88 :=
    checkCertificate_sound z88 s88 [] True.intro (by decide +kernel)
  have h89 :=
    checkCertificate_sound z89 s89 [s88] ⟨h88,True.intro⟩ (by decide +kernel)
  have h90 :=
    checkCertificate_sound z90 s90 [] True.intro (by decide +kernel)
  have h91 :=
    checkCertificate_sound z91 s91 [] True.intro (by decide +kernel)
  have h92 :=
    checkCertificate_sound z92 s92 [s91,s90] ⟨h91,⟨h90,True.intro⟩⟩ (by decide +kernel)
  have h93 :=
    checkCertificate_sound z93 s93 [s92,s89,s87,s85] ⟨h92,⟨h89,⟨h87,⟨h85,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h94 :=
    checkCertificate_sound z94 s94 [] True.intro (by decide +kernel)
  have h95 :=
    checkCertificate_sound z95 s95 [] True.intro (by decide +kernel)
  have h96 :=
    checkCertificate_sound z96 s96 [] True.intro (by decide +kernel)
  have h97 :=
    checkCertificate_sound z97 s97 [] True.intro (by decide +kernel)
  have h98 :=
    checkCertificate_sound z98 s98 [s97,s96,s95,s94] ⟨h97,⟨h96,⟨h95,⟨h94,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h99 :=
    checkCertificate_sound z99 s99 [] True.intro (by decide +kernel)
  have h100 :=
    checkCertificate_sound z100 s100 [] True.intro (by decide +kernel)
  have h101 :=
    checkCertificate_sound z101 s101 [] True.intro (by decide +kernel)
  have h102 :=
    checkCertificate_sound z102 s102 [s101,s100,s99] ⟨h101,⟨h100,⟨h99,True.intro⟩⟩⟩ (by decide +kernel)
  have h103 :=
    checkCertificate_sound z103 s103 [] True.intro (by decide +kernel)
  have h104 :=
    checkCertificate_sound z104 s104 [s103] ⟨h103,True.intro⟩ (by decide +kernel)
  have h105 :=
    checkCertificate_sound z105 s105 [] True.intro (by decide +kernel)
  have h106 :=
    checkCertificate_sound z106 s106 [s105] ⟨h105,True.intro⟩ (by decide +kernel)
  have h107 :=
    checkCertificate_sound z107 s107 [s106,s104] ⟨h106,⟨h104,True.intro⟩⟩ (by decide +kernel)
  have h108 :=
    checkCertificate_sound z108 s108 [s107,s102,s98,s93,s83,s77,s74,s72,s68] ⟨h107,⟨h102,⟨h98,⟨h93,⟨h83,⟨h77,⟨h74,⟨h72,⟨h68,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h109 :=
    checkCertificate_sound z109 s109 [] True.intro (by decide +kernel)
  have h110 :=
    checkCertificate_sound z110 s110 [] True.intro (by decide +kernel)
  have h111 :=
    checkCertificate_sound z111 s111 [s108,s110,s109] ⟨h108,⟨h110,⟨h109,True.intro⟩⟩⟩ (by decide +kernel)
  have h112 :=
    checkCertificate_sound z112 s112 [] True.intro (by decide +kernel)
  have h113 :=
    checkCertificate_sound z113 s113 [] True.intro (by decide +kernel)
  have h114 :=
    checkCertificate_sound z114 s114 [] True.intro (by decide +kernel)
  have h115 :=
    checkCertificate_sound z115 s115 [] True.intro (by decide +kernel)
  have h116 :=
    checkCertificate_sound z116 s116 [] True.intro (by decide +kernel)
  have h117 :=
    checkCertificate_sound z117 s117 [s116,s115,s114,s113] ⟨h116,⟨h115,⟨h114,⟨h113,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h118 :=
    checkCertificate_sound z118 s118 [] True.intro (by decide +kernel)
  have h119 :=
    checkCertificate_sound z119 s119 [] True.intro (by decide +kernel)
  have h120 :=
    checkCertificate_sound z120 s120 [s119] ⟨h119,True.intro⟩ (by decide +kernel)
  have h121 :=
    checkCertificate_sound z121 s121 [s120,s118] ⟨h120,⟨h118,True.intro⟩⟩ (by decide +kernel)
  have h122 :=
    checkCertificate_sound z122 s122 [] True.intro (by decide +kernel)
  have h123 :=
    checkCertificate_sound z123 s123 [s122] ⟨h122,True.intro⟩ (by decide +kernel)
  have h124 :=
    checkCertificate_sound z124 s124 [] True.intro (by decide +kernel)
  have h125 :=
    checkCertificate_sound z125 s125 [] True.intro (by decide +kernel)
  have h126 :=
    checkCertificate_sound z126 s126 [s125] ⟨h125,True.intro⟩ (by decide +kernel)
  have h127 :=
    checkCertificate_sound z127 s127 [] True.intro (by decide +kernel)
  have h128 :=
    checkCertificate_sound z128 s128 [] True.intro (by decide +kernel)
  have h129 :=
    checkCertificate_sound z129 s129 [] True.intro (by decide +kernel)
  have h130 :=
    checkCertificate_sound z130 s130 [] True.intro (by decide +kernel)
  have h131 :=
    checkCertificate_sound z131 s131 [s130,s129,s128] ⟨h130,⟨h129,⟨h128,True.intro⟩⟩⟩ (by decide +kernel)
  have h132 :=
    checkCertificate_sound z132 s132 [] True.intro (by decide +kernel)
  have h133 :=
    checkCertificate_sound z133 s133 [] True.intro (by decide +kernel)
  have h134 :=
    checkCertificate_sound z134 s134 [] True.intro (by decide +kernel)
  have h135 :=
    checkCertificate_sound z135 s135 [s133,s132,s131,s126,s124,s127,s121,s123,s134] ⟨h133,⟨h132,⟨h131,⟨h126,⟨h124,⟨h127,⟨h121,⟨h123,⟨h134,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h136 :=
    checkCertificate_sound z136 s136 [] True.intro (by decide +kernel)
  have h137 :=
    checkCertificate_sound z137 s137 [] True.intro (by decide +kernel)
  have h138 :=
    checkCertificate_sound z138 s138 [] True.intro (by decide +kernel)
  have h139 :=
    checkCertificate_sound z139 s139 [] True.intro (by decide +kernel)
  have h140 :=
    checkCertificate_sound z140 s140 [] True.intro (by decide +kernel)
  have h141 :=
    checkCertificate_sound z141 s141 [s140] ⟨h140,True.intro⟩ (by decide +kernel)
  have h142 :=
    checkCertificate_sound z142 s142 [s141,s138,s137,s136,s139,s135,s117,s112] ⟨h141,⟨h138,⟨h137,⟨h136,⟨h139,⟨h135,⟨h117,⟨h112,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h143 :=
    checkCertificate_sound z143 s143 [] True.intro (by decide +kernel)
  have h144 :=
    checkCertificate_sound z144 s144 [] True.intro (by decide +kernel)
  have h145 :=
    checkCertificate_sound z145 s145 [s144,s143] ⟨h144,⟨h143,True.intro⟩⟩ (by decide +kernel)
  have h146 :=
    checkCertificate_sound z146 s146 [] True.intro (by decide +kernel)
  have h147 :=
    checkCertificate_sound z147 s147 [s146] ⟨h146,True.intro⟩ (by decide +kernel)
  have h148 :=
    checkCertificate_sound z148 s148 [] True.intro (by decide +kernel)
  have h149 :=
    checkCertificate_sound z149 s149 [] True.intro (by decide +kernel)
  have h150 :=
    checkCertificate_sound z150 s150 [s149] ⟨h149,True.intro⟩ (by decide +kernel)
  have h151 :=
    checkCertificate_sound z151 s151 [] True.intro (by decide +kernel)
  have h152 :=
    checkCertificate_sound z152 s152 [s151] ⟨h151,True.intro⟩ (by decide +kernel)
  have h153 :=
    checkCertificate_sound z153 s153 [] True.intro (by decide +kernel)
  have h154 :=
    checkCertificate_sound z154 s154 [] True.intro (by decide +kernel)
  have h155 :=
    checkCertificate_sound z155 s155 [s154] ⟨h154,True.intro⟩ (by decide +kernel)
  have h156 :=
    checkCertificate_sound z156 s156 [] True.intro (by decide +kernel)
  have h157 :=
    checkCertificate_sound z157 s157 [] True.intro (by decide +kernel)
  have h158 :=
    checkCertificate_sound z158 s158 [] True.intro (by decide +kernel)
  have h159 :=
    checkCertificate_sound z159 s159 [s158] ⟨h158,True.intro⟩ (by decide +kernel)
  have h160 :=
    checkCertificate_sound z160 s160 [s159,s157,s156,s155,s153] ⟨h159,⟨h157,⟨h156,⟨h155,⟨h153,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h161 :=
    checkCertificate_sound z161 s161 [] True.intro (by decide +kernel)
  have h162 :=
    checkCertificate_sound z162 s162 [s160,s152,s161] ⟨h160,⟨h152,⟨h161,True.intro⟩⟩⟩ (by decide +kernel)
  have h163 :=
    checkCertificate_sound z163 s163 [] True.intro (by decide +kernel)
  have h164 :=
    checkCertificate_sound z164 s164 [s163] ⟨h163,True.intro⟩ (by decide +kernel)
  have h165 :=
    checkCertificate_sound z165 s165 [s164] ⟨h164,True.intro⟩ (by decide +kernel)
  have h166 :=
    checkCertificate_sound z166 s166 [] True.intro (by decide +kernel)
  have h167 :=
    checkCertificate_sound z167 s167 [s166] ⟨h166,True.intro⟩ (by decide +kernel)
  have h168 :=
    checkCertificate_sound z168 s168 [] True.intro (by decide +kernel)
  have h169 :=
    checkCertificate_sound z169 s169 [s168] ⟨h168,True.intro⟩ (by decide +kernel)
  have h170 :=
    checkCertificate_sound z170 s170 [] True.intro (by decide +kernel)
  have h171 :=
    checkCertificate_sound z171 s171 [] True.intro (by decide +kernel)
  have h172 :=
    checkCertificate_sound z172 s172 [] True.intro (by decide +kernel)
  have h173 :=
    checkCertificate_sound z173 s173 [s172,s171] ⟨h172,⟨h171,True.intro⟩⟩ (by decide +kernel)
  have h174 :=
    checkCertificate_sound z174 s174 [] True.intro (by decide +kernel)
  have h175 :=
    checkCertificate_sound z175 s175 [s174] ⟨h174,True.intro⟩ (by decide +kernel)
  have h176 :=
    checkCertificate_sound z176 s176 [] True.intro (by decide +kernel)
  have h177 :=
    checkCertificate_sound z177 s177 [s176] ⟨h176,True.intro⟩ (by decide +kernel)
  have h178 :=
    checkCertificate_sound z178 s178 [] True.intro (by decide +kernel)
  have h179 :=
    checkCertificate_sound z179 s179 [] True.intro (by decide +kernel)
  have h180 :=
    checkCertificate_sound z180 s180 [] True.intro (by decide +kernel)
  have h181 :=
    checkCertificate_sound z181 s181 [s180] ⟨h180,True.intro⟩ (by decide +kernel)
  have h182 :=
    checkCertificate_sound z182 s182 [] True.intro (by decide +kernel)
  have h183 :=
    checkCertificate_sound z183 s183 [] True.intro (by decide +kernel)
  have h184 :=
    checkCertificate_sound z184 s184 [] True.intro (by decide +kernel)
  have h185 :=
    checkCertificate_sound z185 s185 [s184,s183,s181,s182] ⟨h184,⟨h183,⟨h181,⟨h182,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h186 :=
    checkCertificate_sound z186 s186 [] True.intro (by decide +kernel)
  have h187 :=
    checkCertificate_sound z187 s187 [s186,s185,s179,s178,s177,s173,s169,s170,s165,s167,s162,s150,s175] ⟨h186,⟨h185,⟨h179,⟨h178,⟨h177,⟨h173,⟨h169,⟨h170,⟨h165,⟨h167,⟨h162,⟨h150,⟨h175,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h188 :=
    checkCertificate_sound z188 s188 [] True.intro (by decide +kernel)
  have h189 :=
    checkCertificate_sound z189 s189 [s188] ⟨h188,True.intro⟩ (by decide +kernel)
  have h190 :=
    checkCertificate_sound z190 s190 [s189] ⟨h189,True.intro⟩ (by decide +kernel)
  have h191 :=
    checkCertificate_sound z191 s191 [s190] ⟨h190,True.intro⟩ (by decide +kernel)
  have h192 :=
    checkCertificate_sound z192 s192 [] True.intro (by decide +kernel)
  have h193 :=
    checkCertificate_sound z193 s193 [s192] ⟨h192,True.intro⟩ (by decide +kernel)
  have h194 :=
    checkCertificate_sound z194 s194 [] True.intro (by decide +kernel)
  have h195 :=
    checkCertificate_sound z195 s195 [] True.intro (by decide +kernel)
  have h196 :=
    checkCertificate_sound z196 s196 [] True.intro (by decide +kernel)
  have h197 :=
    checkCertificate_sound z197 s197 [s196] ⟨h196,True.intro⟩ (by decide +kernel)
  have h198 :=
    checkCertificate_sound z198 s198 [s197,s195,s194,s193,s191] ⟨h197,⟨h195,⟨h194,⟨h193,⟨h191,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h199 :=
    checkCertificate_sound z199 s199 [] True.intro (by decide +kernel)
  have h200 :=
    checkCertificate_sound z200 s200 [s199] ⟨h199,True.intro⟩ (by decide +kernel)
  have h201 :=
    checkCertificate_sound z201 s201 [] True.intro (by decide +kernel)
  have h202 :=
    checkCertificate_sound z202 s202 [] True.intro (by decide +kernel)
  have h203 :=
    checkCertificate_sound z203 s203 [] True.intro (by decide +kernel)
  have h204 :=
    checkCertificate_sound z204 s204 [] True.intro (by decide +kernel)
  have h205 :=
    checkCertificate_sound z205 s205 [] True.intro (by decide +kernel)
  have h206 :=
    checkCertificate_sound z206 s206 [s205,s203,s202,s204] ⟨h205,⟨h203,⟨h202,⟨h204,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h207 :=
    checkCertificate_sound z207 s207 [s206,s201,s200] ⟨h206,⟨h201,⟨h200,True.intro⟩⟩⟩ (by decide +kernel)
  have h208 :=
    checkCertificate_sound z208 s208 [] True.intro (by decide +kernel)
  have h209 :=
    checkCertificate_sound z209 s209 [] True.intro (by decide +kernel)
  have h210 :=
    checkCertificate_sound z210 s210 [s209,s207,s208,s187,s198,s142,s111,s66,s147,s145,s148] ⟨h209,⟨h207,⟨h208,⟨h187,⟨h198,⟨h142,⟨h111,⟨h66,⟨h147,⟨h145,⟨h148,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h211 :=
    checkCertificate_sound z211 s211 [] True.intro (by decide +kernel)
  have h212 :=
    checkCertificate_sound z212 s212 [] True.intro (by decide +kernel)
  have h213 :=
    checkCertificate_sound z213 s213 [] True.intro (by decide +kernel)
  have h214 :=
    checkCertificate_sound z214 s214 [s213] ⟨h213,True.intro⟩ (by decide +kernel)
  have h215 :=
    checkCertificate_sound z215 s215 [] True.intro (by decide +kernel)
  have h216 :=
    checkCertificate_sound z216 s216 [s215] ⟨h215,True.intro⟩ (by decide +kernel)
  have h217 :=
    checkCertificate_sound z217 s217 [s216] ⟨h216,True.intro⟩ (by decide +kernel)
  have h218 :=
    checkCertificate_sound z218 s218 [] True.intro (by decide +kernel)
  have h219 :=
    checkCertificate_sound z219 s219 [s218,s217,s214,s212,s211] ⟨h218,⟨h217,⟨h214,⟨h212,⟨h211,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h220 :=
    checkCertificate_sound z220 s220 [] True.intro (by decide +kernel)
  have h221 :=
    checkCertificate_sound z221 s221 [] True.intro (by decide +kernel)
  have h222 :=
    checkCertificate_sound z222 s222 [] True.intro (by decide +kernel)
  have h223 :=
    checkCertificate_sound z223 s223 [s222,s221,s220] ⟨h222,⟨h221,⟨h220,True.intro⟩⟩⟩ (by decide +kernel)
  have h224 :=
    checkCertificate_sound z224 s224 [] True.intro (by decide +kernel)
  have h225 :=
    checkCertificate_sound z225 s225 [] True.intro (by decide +kernel)
  have h226 :=
    checkCertificate_sound z226 s226 [s225] ⟨h225,True.intro⟩ (by decide +kernel)
  have h227 :=
    checkCertificate_sound z227 s227 [s226,s224] ⟨h226,⟨h224,True.intro⟩⟩ (by decide +kernel)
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
    checkCertificate_sound z234 s234 [s233,s232] ⟨h233,⟨h232,True.intro⟩⟩ (by decide +kernel)
  have h235 :=
    checkCertificate_sound z235 s235 [] True.intro (by decide +kernel)
  have h236 :=
    checkCertificate_sound z236 s236 [] True.intro (by decide +kernel)
  have h237 :=
    checkCertificate_sound z237 s237 [s236] ⟨h236,True.intro⟩ (by decide +kernel)
  have h238 :=
    checkCertificate_sound z238 s238 [] True.intro (by decide +kernel)
  have h239 :=
    checkCertificate_sound z239 s239 [s238] ⟨h238,True.intro⟩ (by decide +kernel)
  have h240 :=
    checkCertificate_sound z240 s240 [s239,s237,s235] ⟨h239,⟨h237,⟨h235,True.intro⟩⟩⟩ (by decide +kernel)
  have h241 :=
    checkCertificate_sound z241 s241 [] True.intro (by decide +kernel)
  have h242 :=
    checkCertificate_sound z242 s242 [] True.intro (by decide +kernel)
  have h243 :=
    checkCertificate_sound z243 s243 [s242] ⟨h242,True.intro⟩ (by decide +kernel)
  have h244 :=
    checkCertificate_sound z244 s244 [] True.intro (by decide +kernel)
  have h245 :=
    checkCertificate_sound z245 s245 [s244,s243,s241] ⟨h244,⟨h243,⟨h241,True.intro⟩⟩⟩ (by decide +kernel)
  have h246 :=
    checkCertificate_sound z246 s246 [] True.intro (by decide +kernel)
  have h247 :=
    checkCertificate_sound z247 s247 [] True.intro (by decide +kernel)
  have h248 :=
    checkCertificate_sound z248 s248 [] True.intro (by decide +kernel)
  have h249 :=
    checkCertificate_sound z249 s249 [s248] ⟨h248,True.intro⟩ (by decide +kernel)
  have h250 :=
    checkCertificate_sound z250 s250 [] True.intro (by decide +kernel)
  have h251 :=
    checkCertificate_sound z251 s251 [s249,s250,s245,s234,s231,s230,s228,s227,s240,s246,s247] ⟨h249,⟨h250,⟨h245,⟨h234,⟨h231,⟨h230,⟨h228,⟨h227,⟨h240,⟨h246,⟨h247,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h252 :=
    checkCertificate_sound z252 s252 [s251,s210,s219,s223,s39] ⟨h251,⟨h210,⟨h219,⟨h223,⟨h39,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  exact h252

private theorem close0 : (State.scan 189 320 15 7).Closed := allRoots


end OddWeirdThreeTenPrimeAfterSevenCertificateArithmetic

private theorem sameNumbers {oldN : List (ℕ×ℕ) → ℕ}
    (step : ∀ x xs, oldN (x::xs) = x.1^x.2*oldN xs) (empty : oldN [] = 1)
    (xs : List (ℕ×ℕ)) : oldN xs = OddWeirdThreeTenPrimeAfterSevenCertificateCoordinates.number xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih => rw [step,OddWeirdThreeTenPrimeAfterSevenCertificateCoordinates.number_cons,ih]

private theorem sameDivisorSums {oldS : List (ℕ×ℕ) → ℕ}
    (appendEq : ∀ xs ys, oldS (xs++ys) = oldS xs * oldS ys) (empty : oldS [] = 1)
    (one : ∀ x, oldS [x] = OddWeirdThreeTenPrimeAfterSevenCertificateCoordinates.divisorSum [x])
    (xs : List (ℕ×ℕ)) : oldS xs = OddWeirdThreeTenPrimeAfterSevenCertificateCoordinates.divisorSum xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih =>
    calc
      oldS (x::xs) = oldS [x]*oldS xs := appendEq [x] xs
      _ = OddWeirdThreeTenPrimeAfterSevenCertificateCoordinates.divisorSum [x] *
          OddWeirdThreeTenPrimeAfterSevenCertificateCoordinates.divisorSum xs := by rw [one,ih]
      _ = _ := (OddWeirdThreeTenPrimeAfterSevenCertificateCoordinates.divisorSum_append [x] xs).symm

private theorem sameTerminalSums {oldS : ℕ → ℕ → ℕ}
    (step : ∀ p e, oldS p (e+1) = p*oldS p e+1) (empty : ∀ p, oldS p 0 = 1)
    (p e : ℕ) : oldS p e = OddWeirdThreeTenPrimeAfterSevenCertificateTerminal.powerSum p e := by
  induction e with
  | zero => exact empty p
  | succ e ih => rw [step,OddWeirdThreeTenPrimeAfterSevenCertificateTerminal.powerSum_succ_mul,ih]

private theorem transport (h : (OddWeirdThreeTenPrimeAfterSevenCertificateArithmetic.State.scan 189 320 15 7).Closed) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
  change OddWeirdThreeTenPrimeAfterSevenCertificateArithmetic.Search 189 320 15 7 at h
  have run := h
  intro xs hlen q e hexp fits candidate
  have localFits : OddWeirdThreeTenPrimeAfterSevenCertificateCoordinates.TailFits 15 (xs ++ [(q,e)]) := by
    generalize hp : (15:ℕ) = p at fits ⊢
    generalize ht : xs ++ [(q,e)] = factors at fits ⊢
    clear hp ht
    induction factors generalizing p with
    | nil => trivial
    | cons head rest ih =>
      rcases head with ⟨r,k⟩
      rcases fits with ⟨lower,large,prime,odd,pos,tail⟩
      exact ⟨lower,large,prime,odd,pos,ih _ tail⟩
  have numberEq := sameNumbers OddWeirdThreeTenPrimeAfterSevenSplitCoordinates.number_cons (by rfl) xs
  have coordinateSumEq (p a : ℕ) := (OddWeirdThreeTenPrimeAfterSevenSplitCoordinates.powerSum_eq_sum p a).trans
    (OddWeirdThreeTenPrimeAfterSevenCertificateCoordinates.powerSum_eq_sum p a).symm
  have divisorEq := sameDivisorSums OddWeirdThreeTenPrimeAfterSevenSplitCoordinates.divisorSum_append (by rfl) (by
    rintro ⟨p,a⟩
    exact congrArg (fun s : ℕ => s*1) (coordinateSumEq p a)) xs
  have terminalEq := sameTerminalSums OddWeirdThreeTenPrimeAfterSevenSplitTerminal.powerSum_succ_mul (by intro p; rfl) q e
  have threeSum : OddWeirdThreeTenPrimeAfterSevenCertificateCoordinates.powerSum 3 3 = 40 := by decide +kernel
  have sevenSum : OddWeirdThreeTenPrimeAfterSevenCertificateCoordinates.powerSum 7 1 = 8 := by decide +kernel
  obtain ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩ := candidate
  simp only [numberEq,divisorEq,terminalEq,coordinateSumEq,threeSum,sevenSum,
    (by decide : (3:ℕ)^3=27),(by decide : (27:ℕ)*7=189),(by decide : (40:ℕ)*8=320)]
    at noSubset lo deficient primeEq size positive small
  exact run xs hlen q e hexp localFits ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
  exact transport OddWeirdThreeTenPrimeAfterSevenCertificateArithmetic.close0
