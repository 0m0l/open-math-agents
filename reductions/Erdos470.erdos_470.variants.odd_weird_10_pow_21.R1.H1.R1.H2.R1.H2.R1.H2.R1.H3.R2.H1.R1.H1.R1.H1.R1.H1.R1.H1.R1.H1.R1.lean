import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
For three-adic valuations five and six with a factor five, deficiency
bounds the next prime of each short prefix. This makes the divisor layers
overlap, so the existing interval criterion forces excess below 315.
Exact subset sums reduce the residual excess to four values. The two
finite excess hypotheses use separate valuations.

Research by Maurizio Parton with Codex. Uses the coordinate lemmas from
#15985 and the arithmetic and central interval criteria of the direct
ancestors.
-/

namespace OddWeirdFiveSixCoordinates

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


end OddWeirdFiveSixCoordinates

namespace OddWeirdFiveSixCoordinates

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

end OddWeirdFiveSixCoordinates


/-
Exception classification for the valuation-15 odd primitive-abundant slice.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The sound search calculus is adapted from the verified OddWeirdFiveSixCoordinates.Core
module (itself extending H4, PR #149992). Here the rejected predicate excludes
the listed cofactor values, and a new terminal rule recognizes those values.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdFiveSixCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdFiveSixCoordinates

namespace OddWeirdFiveSixCoordinates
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

end OddWeirdFiveSixCoordinates

namespace OddWeirdFiveSixCoordinates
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

end OddWeirdFiveSixCoordinates



namespace OddWeirdFiveSixSieve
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


end OddWeirdFiveSixSieve
namespace OddWeirdFiveSixPrimeFloors

open OddWeirdFiveSixCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdFiveSixSieve.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdFiveSixSieve.primeTest_true p).mpr prime)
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

theorem afterFiveBelowOneHundredFive (r : ℕ) (rLo : 4 ≤ r) (rHi : r ≤ 13) :
    ¬ possible (3^5*5) 105 r (15/8) := by
  interval_cases r <;> decide +kernel


end OddWeirdFiveSixPrimeFloors
namespace OddWeirdFiveSixDeficiency

private theorem bernoulliRatio {r k : ℕ} (rOne : 1 < r) (more : k < r) :
    ((r:ℚ)/((r:ℚ)-1))^k ≤ (r:ℚ)/((r:ℚ)-k) := by
  have rp : (0:ℚ) < r := by exact_mod_cast (show 0<r by omega)
  have r1 : (1:ℚ) < r := by exact_mod_cast rOne
  have rr : (k:ℚ) < r := by exact_mod_cast more
  have reciprocal : (1:ℚ)/r ≤ 1 := (div_le_one rp).mpr (by linarith)
  have bernoulli := one_add_mul_le_pow (a := -(1/(r:ℚ))) (by linarith : (-2:ℚ) ≤ -(1/(r:ℚ))) k
  have lower : ((r:ℚ)-k)/r ≤ (((r:ℚ)-1)/r)^k := by
    have a : ((r:ℚ)-k)/r = 1+(k:ℚ)*(-(1/(r:ℚ))) := by
      field_simp <;> ring
    have b : ((r:ℚ)-1)/r = 1+(-(1/(r:ℚ))) := by
      field_simp <;> ring
    simpa only [a,b] using bernoulli
  have positive : (0:ℚ) < ((r:ℚ)-k)/r := div_pos (sub_pos.mpr rr) rp
  have flip := one_div_le_one_div_of_le positive lower
  rw [← inv_eq_one_div, ← inv_eq_one_div, ← inv_pow, inv_div, inv_div] at flip
  exact flip

theorem fitFromDeficiency {m s r k : ℕ} (mPos : 0 < m) (rOne : 1 < r) (more : k < r)
    (deficient : s ≤ 2*m) (enough : 18*k ≤ 2*m-s)
    (abundance : (2:ℚ) < ((s:ℚ)/m)*((r:ℚ)/((r:ℚ)-1))^k) : 9*r ≤ m := by
  have ratio := mul_le_mul_of_nonneg_left (bernoulliRatio rOne more) (show (0:ℚ) ≤ (s:ℚ)/m by positivity)
  have strict := abundance.trans_le ratio
  have denom : (0:ℚ) < (m:ℚ)*((r:ℚ)-k) := by
    exact mul_pos (by exact_mod_cast mPos) (sub_pos.mpr (by exact_mod_cast more))
  rw [div_mul_div_comm,lt_div_iff₀ denom] at strict
  have natural : (2*m-s)*r < 2*m*k := by
    have cast : (((2*m-s:ℕ):ℚ)) = 2*(m:ℚ)-s := by push_cast [Nat.cast_sub deficient]; rfl
    exact_mod_cast (show (((2*m-s:ℕ):ℚ))*r < 2*(m:ℚ)*k by rw [cast]; nlinarith)
  by_contra! beyond
  have kPos : 0<k := by by_contra! zero; simp [show k=0 by omega] at natural
  have wider := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left beyond (by decide : 0<2)) kPos
  have need := Nat.mul_le_mul_right r enough
  have rotate : 2*(9*r)*k = (18*k)*r := by ring
  rw [rotate] at wider
  exact natural.not_ge (wider.le.trans need)

open OddWeirdFiveSixCoordinates

private theorem productIndexBound {xs : Coordinates} {r : ℕ} (rOne : 1 < r)
    (lower : ∀ x ∈ xs, r ≤ x.1) :
    (xs.map fun x => index x.1 x.2).prod ≤ ((r:ℚ)/((r:ℚ)-1))^xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨p,e⟩
    have h := lower (p,e) (by simp)
    have first := (index_le_limitingIndex (e:=e) (show 1<p by omega)).trans (limitingIndex_antitone rOne h)
    have rest := ih fun y hy => lower y (by simp [hy])
    have noneg := coordinate_prod_nonneg xs
    have capNonneg := limitingIndex_nonneg rOne
    simpa [pow_succ',limitingIndex] using mul_le_mul first rest noneg capNonneg

theorem fitFromPrefix {m s r : ℕ} {xs : Coordinates} (mPos : 0 < m) (rOne : 1 < r) (more : xs.length < r)
    (lower : ∀ x ∈ xs, r ≤ x.1) (deficient : s ≤ 2*m) (enough : 18*xs.length ≤ 2*m-s)
    (abundance : 2*(m*number xs) < s*divisorSum xs) : 9*r ≤ m := by
  have np : 0 < number xs := by
    unfold number
    apply List.prod_pos
    intro a mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    exact pow_pos (by have := lower x hx; omega) _
  have strong : (2:ℚ) < ((s*divisorSum xs:ℕ):ℚ)/((m*number xs:ℕ):ℚ) := by
    rw [lt_div_iff₀ (by exact_mod_cast Nat.mul_pos mPos np)]
    exact_mod_cast abundance
  have split : ((s*divisorSum xs:ℕ):ℚ)/((m*number xs:ℕ):ℚ) =
      (s:ℚ)/m*(xs.map fun x => index x.1 x.2).prod := by
    rw [coordinate_index_eq]
    push_cast
    rw [div_mul_div_comm]
  rw [split] at strong
  have ceiling := mul_le_mul_of_nonneg_left (productIndexBound rOne lower) (by positivity : 0 ≤ (s:ℚ)/m)
  exact fitFromDeficiency mPos rOne more deficient enough (strong.trans_le ceiling)

private theorem lowerDeficit {m s n d : ℕ} (mPos : 0 < m) (dPos : 0 < d) (gap : 2*d=n+1)
    (ratio : (s:ℚ)/m ≤ (n:ℚ)/d) (size : 216*d ≤ m) : 216 ≤ 2*m-s := by
  have mQ : (0:ℚ) < m := by exact_mod_cast mPos
  have dQ : (0:ℚ) < d := by exact_mod_cast dPos
  have le := (div_le_div_iff₀ mQ dQ).mp ratio
  have rounded : s*d≤n*m := by exact_mod_cast le
  have diagonal : 2*m*d = n*m+m := by
    calc
      2*m*d = (2*d)*m := by ac_rfl
      _ = n*m+m := by rw [gap,Nat.add_mul,one_mul]
  apply Nat.le_of_mul_le_mul_right (c:=d) _ dPos
  rw [Nat.sub_mul]
  omega

theorem initialPrefixDeficit {v a p b : ℕ} (vLo : 5 ≤ v) (aPos : 0 < a) (bPos : 0 < b)
    (pLo : 11 ≤ p) (least : 2 ≤ a → 17 ≤ p) :
    let m := number [(3,v),(5,a),(p,b)]
    let s := divisorSum [(3,v),(5,a),(p,b)]
    216 ≤ 2*m-s := by
  let initial : Coordinates := [(3,v),(5,a),(p,b)]
  let m := number initial
  let s := divisorSum initial
  have pos : 0 < m := by
    dsimp [m,initial]
    simp [number,pow_pos (by omega : 0<p),pow_pos (by decide : 0<(3:ℕ)),pow_pos (by decide : 0<(5:ℕ))]
  have three : index 3 v ≤ 3/2 := by
    have h := index_le_limitingIndex (p:=3) (e:=v) (by decide)
    norm_num [limitingIndex] at h
    exact h
  have indexEq : (s:ℚ)/m = index 3 v * (index 5 a * index p b) := by
    simpa [s,m,initial] using (coordinate_index_eq initial).symm
  have floorThree := Nat.pow_le_pow_right (by decide : 0 < 3) vLo
  have floorP := Nat.le_self_pow bPos.ne' p
  have primeLim : index p b ≤ limitingIndex p := index_le_limitingIndex (by omega)
  by_cases aOne : a=1
  · have size : 216*50 ≤ m := by
      have lower := Nat.mul_le_mul floorThree (Nat.mul_le_mul
        (show 5 ≤ 5^a by simp [aOne]) (pLo.trans floorP))
      exact (by decide : 216*50 ≤ 3^5*(5*11)).trans (by simpa [m,initial,number] using lower)
    have five : index 5 a ≤ 6/5 := by rw [aOne]; norm_num [index,powerSum]
    have pLim : index p b ≤ 11/10 := by
      have h := primeLim.trans (limitingIndex_antitone (p:=11) (by decide) pLo)
      norm_num [limitingIndex] at h
      exact h
    have ratio : (s:ℚ)/m ≤ (99:ℚ)/50 := by
      rw [indexEq]
      exact (mul_le_mul three (mul_le_mul five pLim (index_nonneg _ _) (by norm_num))
        (mul_nonneg (index_nonneg _ _) (index_nonneg _ _)) (by norm_num)).trans (by norm_num)
    exact lowerDeficit pos (by decide) (by decide) ratio size
  · have large := least (by omega)
    have size : 216*128 ≤ m := by
      have lower := Nat.mul_le_mul floorThree (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide : 0 < 5) (show 2≤a by omega)) (large.trans floorP))
      exact (by decide : 216*128 ≤ 3^5*(5^2*17)).trans (by simpa [m,initial,number] using lower)
    have five : index 5 a ≤ 5/4 := by
      have h := index_le_limitingIndex (p:=5) (e:=a) (by decide)
      norm_num [limitingIndex] at h
      exact h
    have pLim : index p b ≤ 17/16 := by
      have h := primeLim.trans (limitingIndex_antitone (p:=17) (by decide) large)
      norm_num [limitingIndex] at h
      exact h
    have ratio : (s:ℚ)/m ≤ (255:ℚ)/128 := by
      rw [indexEq]
      exact (mul_le_mul three (mul_le_mul five pLim (index_nonneg _ _) (by norm_num))
        (mul_nonneg (index_nonneg _ _) (index_nonneg _ _)) (by norm_num)).trans (by norm_num)
    exact lowerDeficit pos (by decide) (by decide) ratio size

private def checkSmallPrefixes (v : ℕ) : Bool :=
  (List.range 28).all fun p => (List.range 72).all fun r =>
    let m := number [(3,v),(5,1),(p,1),(r,1)]
    let s := divisorSum [(3,v),(5,1),(p,1),(r,1)]
    !(OddWeirdFiveSixSieve.primeTest p && OddWeirdFiveSixSieve.primeTest r &&
      decide (11≤p ∧ p<r ∧ m<950000 ∧ s<2*m)) || decide (216 ≤ 2*m-s)

theorem smallNextPrefixDeficit {v a p b r c : ℕ} (vLo : 5 ≤ v) (vHi : v ≤ 6)
    (aPos : 0 < a) (bPos : 0 < b) (cPos : 0 < c) (pLo : 11 ≤ p) (rLo : 13 ≤ r)
    (pPrime : p.Prime) (rPrime : r.Prime) (after : p<r) (least : 2 ≤ a → 17 ≤ p)
    (small : number [(3,v),(5,a),(p,b),(r,c)] < 950000)
    (deficient : divisorSum [(3,v),(5,a),(p,b),(r,c)] < 2*number [(3,v),(5,a),(p,b),(r,c)]) :
    216 ≤ 2*number [(3,v),(5,a),(p,b),(r,c)]-divisorSum [(3,v),(5,a),(p,b),(r,c)] := by
  have three := Nat.pow_le_pow_right (by decide : 0<3) vLo
  have fiveOne := Nat.le_self_pow aPos.ne' 5
  have pOne := Nat.le_self_pow bPos.ne' p
  have rOne := Nat.le_self_pow cPos.ne' r
  have floor {A B C : ℕ} (fa : A ≤ 5^a) (fb : B ≤ p^b) (fc : C ≤ r^c) :
      3^5*(A*(B*C)) ≤ number [(3,v),(5,a),(p,b),(r,c)] := by
    simpa [number] using Nat.mul_le_mul three (Nat.mul_le_mul fa (Nat.mul_le_mul fb fc))
  have aOne : a=1 := by
    by_contra unequal
    have high : 2 ≤ a := by omega
    have pLarge := least high
    have impossible := floor (Nat.pow_le_pow_right (by decide : 0<5) high)
      (pLarge.trans pOne) ((show 18 ≤ r by omega).trans rOne)
    exact small.not_ge ((by decide : 950000 ≤ 3^5*(5^2*(17*18))).trans impossible)
  have bOne : b=1 := by
    by_contra unequal
    have big := (Nat.pow_le_pow_left pLo 2).trans (Nat.pow_le_pow_right pPrime.pos (show 2≤b by omega))
    exact small.not_ge ((by decide : 950000 ≤ 3^5*(5*(11^2*13))).trans
      (floor fiveOne big (rLo.trans rOne)))
  have cOne : c=1 := by
    by_contra unequal
    have big := (Nat.pow_le_pow_left rLo 2).trans (Nat.pow_le_pow_right rPrime.pos (show 2≤c by omega))
    exact small.not_ge ((by decide : 950000 ≤ 3^5*(5*(11*13^2))).trans
      (floor fiveOne (pLo.trans pOne) big))
  have pSmall : p < 28 := by
    by_contra! h
    have bound := floor fiveOne (h.trans pOne) ((show 28 ≤ r by omega).trans rOne)
    exact small.not_ge ((by decide : 950000 ≤ 3^5*(5*(28*28))).trans bound)
  have rSmall : r < 72 := by
    by_contra! h
    have bound := floor fiveOne (pLo.trans pOne) (h.trans rOne)
    exact small.not_ge ((by decide : 950000 ≤ 3^5*(5*(11*72))).trans bound)
  subst a b c
  have checked : checkSmallPrefixes v = true := by interval_cases v <;> decide +kernel
  unfold checkSmallPrefixes at checked
  have row := List.all_eq_true.mp checked p (List.mem_range.mpr pSmall)
  have case := List.all_eq_true.mp row r (List.mem_range.mpr rSmall)
  exact decide_eq_true_eq.mp (by simpa only [(OddWeirdFiveSixSieve.primeTest_true p).mpr pPrime,
    (OddWeirdFiveSixSieve.primeTest_true r).mpr rPrime,pLo,after,small,deficient,and_self,
    decide_true,Bool.true_and,Bool.not_true,Bool.false_or] using case)

private theorem productNotDeficient {xs : Coordinates} (valid : PrimeCoordinates xs)
    (enough : 2*number xs ≤ divisorSum xs) : ¬ (number xs).Deficient :=
  fun h => enough.not_gt ((deficient_iff_divisorSum_lt valid).mp h)

private theorem sevenFiveNotDeficient : ¬ (945:ℕ).Deficient := by
  have proof := productNotDeficient (xs:=[(3,3),(5,1),(7,1)]) (by unfold PrimeCoordinates; decide +kernel) (by decide +kernel)
  exact proof

private theorem twoFiveSmallPrime {p : ℕ} (cases : p = 11 ∨ p = 13) :
    ¬ (3^5*25*p).Deficient := by
  rcases cases with rfl | rfl
  · exact productNotDeficient (xs:=[(3,5),(5,2),(11,1)]) (by unfold PrimeCoordinates; decide +kernel) (by decide +kernel)
  · exact productNotDeficient (xs:=[(3,5),(5,2),(13,1)]) (by unfold PrimeCoordinates; decide +kernel) (by decide +kernel)

private theorem fourSmallPrimes {p r : ℕ} (cases : p=11 ∧ (r=13 ∨ r=17 ∨ r=19) ∨ p=13 ∧ r=17) :
    ¬ (3^5*5*p*r).Deficient := by
  rcases cases with ⟨rfl,rfl | rfl | rfl⟩ | ⟨rfl,rfl⟩
  · exact productNotDeficient (xs:=[(3,5),(5,1),(11,1),(13,1)]) (by unfold PrimeCoordinates; decide +kernel) (by decide +kernel)
  · exact productNotDeficient (xs:=[(3,5),(5,1),(11,1),(17,1)]) (by unfold PrimeCoordinates; decide +kernel) (by decide +kernel)
  · exact productNotDeficient (xs:=[(3,5),(5,1),(11,1),(19,1)]) (by unfold PrimeCoordinates; decide +kernel) (by decide +kernel)
  · exact productNotDeficient (xs:=[(3,5),(5,1),(13,1),(17,1)]) (by unfold PrimeCoordinates; decide +kernel) (by decide +kernel)

theorem initialPrimeLower {n p v a : ℕ} (primitive : ∀ d ∈ n.properDivisors,d.Deficient)
    (pPrime : p.Prime) (pLo : 7 ≤ p) (vLo : 5 ≤ v) (aLo : 1 ≤ a)
    (divides : 3^v*5^a*p ∣ n) (small : 3^v*5^a*p < n) :
    11 ≤ p ∧ (2 ≤ a → 17 ≤ p) := by
  have factor (d k : ℕ) (dLo : d≤v) (kLo : k≤a) : 3^d*5^k*p ∈ n.properDivisors := by
    have prod := mul_dvd_mul_right (mul_dvd_mul (pow_dvd_pow 3 dLo) (pow_dvd_pow 5 kLo)) p
    exact Nat.mem_properDivisors.mpr ⟨prod.trans divides,
      (Nat.le_of_dvd (by positivity) prod).trans_lt small⟩
  have after : 11≤p := by
    by_contra! h
    have eq : p=7 := by interval_cases p <;> first | decide | exact ((by decide : ¬ Nat.Prime _) pPrime).elim
    subst p
    exact sevenFiveNotDeficient (primitive _ (factor 3 1 (by omega) aLo))
  refine ⟨after,?_⟩
  intro high
  by_contra! h
  have cases : p=11 ∨ p=13 := by interval_cases p <;> first | decide | exact ((by decide : ¬ Nat.Prime _) pPrime).elim
  exact twoFiveSmallPrime cases (primitive _ (factor 5 2 vLo high))

theorem enoughProperSum {b q j p r t : ℕ} (bPos : 0<b) (b3 : 3 ∣ b) (pPrime : p.Prime) (rPrime : r.Prime)
    (pLo : 11 ≤ p) (order : p<r) (last : r+2 ≤ t)
    (primitive : ∀ d ∈ (b*q^(j+2)).properDivisors,d.Deficient) (qPrime : q.Prime)
    (divides : 3^5*5*p*r*t ∣ b) : 2004078 ≤ ∑ d ∈ b.properDivisors,d := by
  have initial : 3^5*5*p*r ∣ b := (dvd_mul_right _ _).trans divides
  have bSmall : b < b*q^(j+2) := by
    have grows := Nat.pow_le_pow_right qPrime.pos (show 1 ≤ j+2 by omega)
    simp only [pow_one] at grows
    simpa using Nat.mul_lt_mul_of_pos_left (qPrime.one_lt.trans_le grows) bPos
  have notCases : ¬ (p=11 ∧ (r=13 ∨ r=17 ∨ r=19) ∨ p=13 ∧ r=17) := by
    intro alternative
    exact fourSmallPrimes alternative (primitive _ (Nat.mem_properDivisors.mpr
      ⟨initial.trans (dvd_mul_right _ _),(Nat.le_of_dvd bPos initial).trans_lt bSmall⟩))
  have large : 2004078*3 ≤ 3^5*5*p*r*t := by
    have cap (P R T : ℕ) (hp : P≤p) (hr : R≤r) (ht : T≤t)
        (numerical : 2004078*3 ≤ 3^5*5*P*R*T) : 2004078*3 ≤ 3^5*5*p*r*t :=
      numerical.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) hr) ht)
    by_cases largeP : 17≤p
    · exact cap 17 18 20 largeP (by omega) (by omega) (by decide)
    · have pSplit : p=11 ∨ p=13 := by
        interval_cases p <;> first | decide | exact ((by decide : ¬ Nat.Prime _) pPrime).elim
      rcases pSplit with rfl | rfl
      · have rLarge : 23≤r := by
          by_contra! h
          interval_cases r <;> first
          | exact (notCases (by decide)).elim
          | exact ((by decide : ¬ Nat.Prime _) rPrime).elim
        exact cap 11 23 25 (by decide) rLarge (by omega) (by decide)
      · have rLarge : 19≤r := by
          by_contra! h
          interval_cases r <;> first
          | exact (notCases (by decide)).elim
          | exact ((by decide : ¬ Nat.Prime _) rPrime).elim
        exact cap 13 19 21 (by decide) rLarge (by omega) (by decide)
  have member : b/3 ∈ b.properDivisors := Nat.mem_properDivisors.mpr
    ⟨Nat.div_dvd_of_dvd b3,Nat.div_lt_self bPos (by decide)⟩
  have lower := (Nat.le_div_iff_mul_le (by decide : 0<3)).mpr (large.trans (Nat.le_of_dvd bPos divides))
  exact lower.trans (Finset.single_le_sum (fun d _ => Nat.zero_le d) member)

end OddWeirdFiveSixDeficiency


namespace OddWeirdFiveSixInterval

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

private def centralBits (D : List ℕ) (L : ℕ) : Bool :=
  let total := ∑ d ∈ D.toFinset, d
  let bits := subsetBits D
  (List.range (total+1)).all fun u => !(decide (L ≤ u ∧ u+L ≤ total)) || bits.testBit u

theorem central_of_bits {D : List ℕ} {L : ℕ} (distinct : D.Nodup)
    (verified : centralBits D L = true) : central D.toFinset L := by
  intro u low high
  have listed : u ∈ List.range ((∑ d ∈ D.toFinset, d)+1) := List.mem_range.mpr (by omega)
  change ((List.range ((∑ d ∈ D.toFinset, d)+1)).all fun u =>
    !(decide (L ≤ u ∧ u+L ≤ ∑ d ∈ D.toFinset, d)) || (subsetBits D).testBit u) = true at verified
  have tested := List.all_eq_true.mp verified u listed
  exact represented_of_testBit distinct (by simpa only [low,high,and_self,decide_true,Bool.not_true,
    Bool.false_or] using tested)

private def dense (b lower upper : ℕ) : Prop :=
  ∀ x, lower ≤ x → x < upper → ∃ d, d ∣ b ∧ d ≤ x ∧ x < 2*d

theorem dense_mul {b lower upper p : ℕ} (covered : dense b lower upper)
    (positive : 0 < p) (overlap : lower*p ≤ upper) : dense (b*p) lower (upper*p) := by
  intro x low high
  by_cases first : x < upper
  · obtain ⟨d,dvd,le,lt⟩ := covered x low first
    exact ⟨d,dvd.trans (dvd_mul_right b p),le,lt⟩
  · have dividedLow : lower ≤ x/p :=
      (Nat.le_div_iff_mul_le positive).mpr (overlap.trans (Nat.le_of_not_gt first))
    have dividedHigh : x/p < upper := (Nat.div_lt_iff_lt_mul positive).mpr high
    obtain ⟨d,dvd,le,lt⟩ := covered (x/p) dividedLow dividedHigh
    refine ⟨d*p,mul_dvd_mul_right dvd p,?_,?_⟩
    · exact (Nat.mul_le_mul_right p le).trans (Nat.div_mul_le_self x p)
    · simpa only [Nat.mul_assoc] using (Nat.div_lt_iff_lt_mul positive).mp lt

theorem dense_pow {b lower upper p : ℕ} (covered : dense b lower upper)
    (positive : 0 < p) (overlap : lower*p ≤ upper) (e : ℕ) :
    dense (b*p^e) lower (upper*p^e) := by
  induction e with
  | zero => simpa using covered
  | succ e ih =>
    have wider : upper ≤ upper*p^e := Nat.le_mul_of_pos_right _ (pow_pos positive _)
    simpa only [pow_succ, Nat.mul_assoc] using dense_mul ih positive (overlap.trans wider)

theorem dense_three_five {v : ℕ} (hv : 2 ≤ v) : dense (3^v*5) 3 (3^(v-1)*5) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hv
  have base : dense 45 3 15 := by
    intro x low high
    by_cases small : x < 5
    · exact ⟨3,by decide,low,by omega⟩
    · by_cases middle : x < 9
      · exact ⟨5,by decide,by omega,by omega⟩
      · exact ⟨9,by decide,by omega,by omega⟩
  have full := dense_pow base (p := 3) (by decide) (by decide) e
  have next : 2+e-1 = 1+e := by omega
  rw [next,pow_add,pow_add]
  norm_num [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at full ⊢
  convert full using 1
  ring

theorem dense_thirds_pow {b p : ℕ} (multiple : 3 ∣ b) (covered : dense b 3 (b/3))
    (positive : 0 < p) (fits : 9*p ≤ b) (e : ℕ) : dense (b*p^e) 3 (b*p^e/3) := by
  have overlap : 3*p ≤ b/3 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
    omega
  have factor : (b/3)*p^e = b*p^e/3 := by
    obtain ⟨k,rfl⟩ := multiple
    simp only [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  simpa only [factor] using dense_pow covered positive overlap e

theorem fit_of_cap {b p k N : ℕ} (positive : 0 < b) (power : k ≠ 0)
    (cap : b*p^k < N) (scale : 9^k*N ≤ b^(k+1)) : 9*p ≤ b := by
  by_contra! tooLarge
  have less : b^(k+1) < 9^k*(b*p^k) := by
    calc
      b^(k+1) = b*b^k := pow_succ' b k
      _ < b*(9*p)^k := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left tooLarge power) positive
      _ = 9^k*(b*p^k) := by rw [mul_pow]; ac_rfl
  have final := Nat.mul_lt_mul_of_pos_left cap (pow_pos (by decide : 0 < (9:ℕ)) k)
  exact (not_lt_of_ge scale) (less.trans final)

theorem dense_next {b lower upper previous next : ℕ} (covered : dense b lower upper)
    (low : lower ≤ previous) (order : previous < next) (high : next ≤ upper)
    (adjacent : ∀ d, d ∣ b → d < next → d ≤ previous) : next ≤ 2*previous := by
  obtain ⟨d,dvd,before,after⟩ := covered (next-1) (by omega) (by omega)
  have below := adjacent d dvd (by omega)
  omega

/-- The two translates of the central interval overlap or are adjacent. -/
theorem insert_central {D : Finset ℕ} {d L : ℕ} (fresh : d ∉ D)
    (overlap : d + 2*L ≤ (∑ e ∈ D, e) + 1) (cover : central D L) :
    central (insert d D) L := by
  intro u low high
  rw [sum_insert fresh] at high
  by_cases inside : u + L ≤ ∑ e ∈ D, e
  · obtain ⟨S, sub, total⟩ := cover u low inside
    exact ⟨S, sub.trans (subset_insert d D),total⟩
  · have lower : L ≤ u - d := by omega
    have upper : u - d + L ≤ ∑ e ∈ D, e := by omega
    obtain ⟨S, sub, total⟩ := cover (u-d) lower upper
    have freshS : d ∉ S := fun h => fresh (sub h)
    refine ⟨insert d S, insert_subset_insert d sub, ?_⟩
    rw [sum_insert freshS, total]
    omega

private def appendFits (L : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | S, d :: rest => d + 2*L ≤ S+1 ∧ appendFits L (S+d) rest

theorem append_central {D : Finset ℕ} {L : ℕ} {tail : List ℕ}
    (cover : central D L) (different : tail.Nodup) (new : ∀ d ∈ tail, d ∉ D)
    (fits : appendFits L (∑ e ∈ D,e) tail) : central (D ∪ tail.toFinset) L := by
  induction tail generalizing D with
  | nil => simpa using cover
  | cons d rest ih =>
    have fresh := new d (by simp)
    obtain ⟨notRest, nodupRest⟩ := List.nodup_cons.mp different
    have newRest : ∀ e ∈ rest, e ∉ insert d D := by
      intro e he inside
      rcases mem_insert.mp inside with eq | inside
      · exact notRest (eq ▸ he)
      · exact new e (by simp [he]) inside
    have expanded := insert_central fresh fits.1 cover
    have fitsRest : appendFits L (∑ e ∈ insert d D,e) rest := by
      simpa only [sum_insert fresh,add_comm] using fits.2
    have joined := ih expanded nodupRest newRest fitsRest
    simpa only [List.toFinset_cons, union_insert, insert_union] using joined

/-- Extend a seed by adding the least missing proper divisor at each step. -/
theorem central_of_dense {b lower upper L : ℕ} (covered : dense b lower upper)
    (properUpper : ∀ d ∈ b.properDivisors, d ≤ upper) (upperProper : upper ≤ b)
    {D : Finset ℕ} {top : ℕ} (sub : D ⊆ b.properDivisors) (low : lower ≤ top)
    (coversTop : ∀ d ∈ D, d ≤ top) (width : 2*top+2*L ≤ (∑ e ∈ D, e)+1)
    (cover : central D L) : central b.properDivisors L := by
  generalize sizeEq : (b.properDivisors \ D).card = size
  induction size using Nat.strong_induction_on generalizing D top with
  | h size ih =>
    let missing := b.properDivisors \ D
    by_cases nonempty : missing.Nonempty
    · let d := missing.min' nonempty
      have hd : d ∈ missing := min'_mem missing nonempty
      obtain ⟨proper,fresh⟩ := mem_sdiff.mp hd
      have nextFits : d ≤ 2*top := by
        by_cases small : d ≤ top
        · omega
        · obtain ⟨e,dvd,before,after⟩ := covered (d-1) (by omega)
            (by have := properUpper d proper; omega)
          have eProper : e ∈ b.properDivisors := Nat.mem_properDivisors.mpr
            ⟨dvd,by have := properUpper d proper; omega⟩
          have eIn : e ∈ D := by
            by_contra absent
            have eMissing : e ∈ missing := mem_sdiff.mpr ⟨eProper,absent⟩
            have le := min'_le missing e eMissing
            change d ≤ e at le
            omega
          have le := coversTop e eIn
          omega
      have extended := insert_central fresh (by omega) cover
      have remains : b.properDivisors \ insert d D = missing.erase d := by
        ext e
        simp only [missing,mem_sdiff,mem_insert,not_or,mem_erase]
        tauto
      have decreases : (b.properDivisors \ insert d D).card < size := by
        rw [remains, ← sizeEq]
        exact card_erase_lt_of_mem hd
      apply ih _ decreases (D:=insert d D) (top:=max d top)
      · exact insert_subset proper sub
      · exact low.trans (le_max_right _ _)
      · intro e he
        rcases mem_insert.mp he with rfl | existing
        · exact le_max_left _ _
        · exact (coversTop _ existing).trans (le_max_right _ _)
      · rw [sum_insert fresh]
        rcases le_total d top with smaller | larger
        · rw [max_eq_right smaller]
          omega
        · rw [max_eq_left larger]
          omega
      · exact extended
      · rfl
    · have eq : D = b.properDivisors := by
        refine Subset.antisymm sub ?_
        intro e he
        by_contra absent
        exact nonempty ⟨e,mem_sdiff.mpr ⟨he,absent⟩⟩
      simpa only [eq] using cover

/-- A central interval and zero give the required predecessor at every position below the total. -/
theorem central_gap {D : Finset ℕ} {L k : ℕ} (cover : central D L)
    (wide : 2*L ≤ ∑ d ∈ D, d) (hk : k < ∑ d ∈ D, d) :
    ∃ i, represented D i ∧ i ≤ k ∧ k < i + (L+1) := by
  by_cases low : k < L
  · exact ⟨0,⟨∅,empty_subset _,sum_empty⟩,by omega,by omega⟩
  · let P := ∑ d ∈ D, d
    change 2*L ≤ P at wide
    change k < P at hk
    let i := min k (P-L)
    have lower : L ≤ i := le_min (by omega) (by omega)
    have ile : i ≤ k := min_le_left _ _
    have cap : i ≤ P-L := min_le_right _ _
    refine ⟨i,cover i lower (by change i+L ≤ P; omega),ile,?_⟩
    by_cases inRange : k ≤ P-L
    · rw [show i = k from min_eq_left inRange]
      omega
    · rw [show i = P-L from min_eq_right (by omega)]
      omega

private def representedInt (D : Finset ℕ) (u : ℤ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, (d : ℤ) = u

private theorem cast_represented {D : Finset ℕ} {u : ℕ} (h : represented D u) :
    representedInt D u := by
  obtain ⟨S,sub,sumEq⟩ := h
  exact ⟨S,sub,by rw [← Nat.cast_sum,sumEq]⟩

theorem central_int {D : Finset ℕ} {L : ℕ} (cover : central D L) {y : ℤ}
    (low : (L : ℤ) ≤ y) (high : y ≤ (∑ e ∈ D, (e : ℤ)) - L) : representedInt D y := by
  have yNat : (y.toNat : ℤ) = y := Int.toNat_of_nonneg (by omega)
  have lowNat : L ≤ y.toNat := by exact_mod_cast (show (L : ℤ) ≤ y.toNat by rwa [yNat])
  have highNat : y.toNat + L ≤ ∑ e ∈ D, e := by
    rw [← Nat.cast_sum] at high
    exact_mod_cast (show (y.toNat : ℤ) + L ≤ ((∑ e ∈ D, e : ℕ) : ℤ) by
      rw [yNat]
      omega)
  simpa only [yNat] using cast_represented (cover y.toNat lowNat highNat)

theorem gap_int {D : Finset ℕ} {L : ℕ} (cover : central D L) (width : 2*L ≤ ∑ d ∈ D, d)
    {k : ℤ} (zero : 0 ≤ k) (high : k < ∑ d ∈ D, (d : ℤ)) :
    ∃ i : ℤ, representedInt D i ∧ k-(L+1 : ℤ) < i ∧ i ≤ k := by
  have kNat : (k.toNat : ℤ) = k := Int.toNat_of_nonneg zero
  have smaller : k.toNat < ∑ d ∈ D, d := by
    rw [← Nat.cast_sum] at high
    exact_mod_cast (show (k.toNat : ℤ) < ((∑ d ∈ D, d : ℕ) : ℤ) by rwa [kNat])
  obtain ⟨i,represented,below,above⟩ := central_gap cover width smaller
  refine ⟨i,cast_represented represented,?_,?_⟩
  · have translated : (k.toNat : ℤ) < (i : ℤ) + (L+1 : ℤ) := by exact_mod_cast above
    rw [kNat] at translated
    omega
  · rw [← kNat]
    exact_mod_cast below

theorem excess_small_of_center {D : Finset ℕ} {L : ℕ} {E G : ℤ}
    (size : 2004078 ≤ ∑ d ∈ D, d) (marginLow : 1 ≤ L) (marginHigh : L ≤ 315) (cover : central D L)
    (remaining : ∀ l g : ℤ, 1 ≤ l → 1 ≤ g →
      (2*g+1)*(2*l+8*g+8) ≤ ∑ d ∈ D, (d : ℤ) →
      (∀ y : ℤ, l ≤ y → y ≤ (∑ d ∈ D, (d : ℤ))-l → representedInt D y) →
      (∀ k : ℤ, 0 ≤ k → k < ∑ d ∈ D, (d : ℤ) → ∃ i, representedInt D i ∧ k-g < i ∧ i ≤ k) →
      E < l ∧ G < l) : E < 315 ∧ G < 315 := by
  have left : 2*(L+1)+1 ≤ 633 := by omega
  have right : 2*L+8*(L+1)+8 ≤ 3166 := by omega
  have sizeNat : (2*(L+1)+1)*(2*L+8*(L+1)+8) ≤ ∑ d ∈ D, d :=
    (Nat.mul_le_mul left right).trans size
  have sizeInt : (2*((L:ℤ)+1)+1)*(2*(L:ℤ)+8*((L:ℤ)+1)+8) ≤ ∑ d ∈ D, (d : ℤ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast sizeNat
  have width : 2*L ≤ ∑ d ∈ D, d := by omega
  have bound := remaining L ((L:ℤ)+1) (by exact_mod_cast marginLow) (by omega) sizeInt
    (fun _ lo hi => central_int cover lo hi) (fun _ lo hi => gap_int cover width lo hi)
  have upper : (L:ℤ) ≤ 315 := by exact_mod_cast marginHigh
  exact ⟨bound.1.trans_le upper,bound.2.trans_le upper⟩

private structure CentralSeed where
  prime : ℕ
  margin : ℕ
  top : ℕ
  divisors : List ℕ

private def validSeed (s : CentralSeed) : Bool :=
  decide s.divisors.Nodup &&
  decide (1 ≤ s.margin ∧ s.margin ≤ 315 ∧ 3 ≤ s.top ∧ s.top ≤ 729 ∧ s.top ∈ s.divisors) &&
  decide (∀ d ∈ s.divisors, d ∣ 3^5*5*s.prime ∧ d ≤ s.top) &&
  decide (2*s.top + 2*s.margin ≤ (∑ d ∈ s.divisors.toFinset, d)+1) &&
  centralBits s.divisors s.margin

private def seedData : List CentralSeed := [
  ⟨7, 3, 9, [1, 3, 5, 7, 9]⟩,
  ⟨11, 23, 45, [1, 3, 5, 9, 11, 15, 27, 33, 45]⟩,
  ⟨13, 12, 39, [1, 3, 5, 9, 13, 15, 27, 39]⟩,
  ⟨17, 12, 27, [1, 3, 5, 9, 15, 17, 27]⟩,
  ⟨19, 27, 57, [1, 3, 5, 9, 15, 19, 27, 45, 57]⟩,
  ⟨23, 35, 81, [1, 3, 5, 9, 15, 23, 27, 45, 69, 81]⟩,
  ⟨29, 68, 135, [1, 3, 5, 9, 15, 27, 29, 45, 81, 87, 135]⟩,
  ⟨31, 39, 93, [1, 3, 5, 9, 15, 27, 31, 45, 81, 93]⟩,
  ⟨37, 72, 135, [1, 3, 5, 9, 15, 27, 37, 45, 81, 111, 135]⟩,
  ⟨41, 80, 135, [1, 3, 5, 9, 15, 27, 41, 45, 81, 123, 135]⟩,
  ⟨43, 39, 129, [1, 3, 5, 9, 15, 27, 43, 45, 81, 129]⟩,
  ⟨47, 39, 135, [1, 3, 5, 9, 15, 27, 45, 47, 81, 135]⟩,
  ⟨53, 80, 159, [1, 3, 5, 9, 15, 27, 45, 53, 81, 135, 159]⟩,
  ⟨59, 39, 81, [1, 3, 5, 9, 15, 27, 45, 59, 81]⟩,
  ⟨61, 84, 183, [1, 3, 5, 9, 15, 27, 45, 61, 81, 135, 183]⟩,
  ⟨67, 39, 81, [1, 3, 5, 9, 15, 27, 45, 67, 81]⟩,
  ⟨71, 68, 213, [1, 3, 5, 9, 15, 27, 45, 71, 81, 135, 213]⟩,
  ⟨73, 108, 243, [1, 3, 5, 9, 15, 27, 45, 73, 81, 135, 219, 243]⟩,
  ⟨79, 72, 237, [1, 3, 5, 9, 15, 27, 45, 79, 81, 135, 237]⟩,
  ⟨83, 203, 405, [1, 3, 5, 9, 15, 27, 45, 81, 83, 135, 243, 249, 405]⟩,
  ⟨89, 116, 267, [1, 3, 5, 9, 15, 27, 45, 81, 89, 135, 243, 267]⟩,
  ⟨97, 120, 291, [1, 3, 5, 9, 15, 27, 45, 81, 97, 135, 243, 291]⟩,
  ⟨101, 104, 303, [1, 3, 5, 9, 15, 27, 45, 81, 101, 135, 243, 303]⟩,
  ⟨103, 219, 405, [1, 3, 5, 9, 15, 27, 45, 81, 103, 135, 243, 309, 405]⟩
]


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem all_seed_rows : seedData.all validSeed = true := by decide +kernel

private def coveredPrime (p : ℕ) : Bool :=
  !(decide (7 ≤ p ∧ p.Prime)) || decide (p ∈ seedData.map CentralSeed.prime)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem all_primes_covered : (List.range 105).all coveredPrime = true := by decide +kernel

set_option maxHeartbeats 0 in
/-- Every small second prime has a seed large enough to start the dense-divisor extension. -/
theorem small_seed {p : ℕ} (prime : p.Prime) (lower : 7 ≤ p) (upper : p ≤ 104) :
    ∃ (L top : ℕ) (D : Finset ℕ), 1 ≤ L ∧ L ≤ 315 ∧ 3 ≤ top ∧ top ≤ 729 ∧ top ∈ D ∧
      (∀ d ∈ D, d ∣ 3^5*5*p ∧ d ≤ top) ∧
      2*top + 2*L ≤ (∑ d ∈ D, d)+1 ∧ central D L := by
  have listed : p ∈ List.range 105 := List.mem_range.mpr (by omega)
  have checked := List.all_eq_true.mp all_primes_covered p listed
  have membership : p ∈ seedData.map CentralSeed.prime := by
    simpa [coveredPrime, lower, prime] using checked
  obtain ⟨seed, inside, eq⟩ := List.mem_map.mp membership
  have verified := List.all_eq_true.mp all_seed_rows seed inside
  simp only [validSeed, Bool.and_eq_true, decide_eq_true_eq] at verified
  obtain ⟨⟨⟨⟨distinct,bounds⟩,divides⟩,width⟩,cover⟩ := verified
  obtain ⟨lo,hi,topLo,topHi,topMem⟩ := bounds
  refine ⟨seed.margin, seed.top, seed.divisors.toFinset,lo,hi,topLo,topHi,
    List.mem_toFinset.mpr topMem,?_,width,central_of_bits distinct cover⟩
  intro d hd
  simpa only [eq] using divides d (List.mem_toFinset.mp hd)

private theorem odd_proper_le_third {b d : ℕ} (odd : Odd b) (hd : d ∈ b.properDivisors) :
    d ≤ b/3 := by
  obtain ⟨⟨k,product⟩,smaller⟩ := Nat.mem_properDivisors.mp hd
  have oddK : Odd k := (Nat.odd_mul.mp (by simpa only [product] using odd)).2
  have largeK : 3 ≤ k := by
    obtain ⟨m,hm⟩ := oddK
    by_contra! h
    have one : k = 1 := by omega
    simp [product,one] at smaller
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
  rw [product]
  exact Nat.mul_le_mul_left d largeK

theorem central_seeded {b p : ℕ} (odd : Odd b) (large : 729 < b) (covered : dense b 3 (b/3))
    (prime : p.Prime) (lower : 7 ≤ p) (upper : p ≤ 104) (divides : 3^5*5*p ∣ b) :
    ∃ L, 1 ≤ L ∧ L ≤ 315 ∧ central b.properDivisors L := by
  obtain ⟨L,top,D,lo,hi,topLo,topHi,_,seedDiv,width,center⟩ := small_seed prime lower upper
  have small : D ⊆ b.properDivisors := by
    intro d hd
    obtain ⟨dvd,le⟩ := seedDiv d hd
    exact Nat.mem_properDivisors.mpr ⟨dvd.trans divides,lt_of_le_of_lt (le.trans topHi) large⟩
  refine ⟨L,lo,hi,?_⟩
  exact central_of_dense covered (fun d hd => odd_proper_le_third odd hd) (Nat.div_le_self _ _)
    small topLo (fun d hd => (seedDiv d hd).2) width center

private def powerProduct (xs : List (ℕ × ℕ)) : ℕ := (xs.map fun x => x.1 ^ x.2).prod

private theorem product_cons (x : ℕ × ℕ) (xs : List (ℕ × ℕ)) :
    powerProduct (x :: xs) = x.1^x.2 * powerProduct xs := rfl

private theorem product_positive {xs : List (ℕ × ℕ)} (positive : ∀ x ∈ xs, 0 < x.1) :
    0 < powerProduct xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [product_cons]
    exact Nat.mul_pos (pow_pos (positive x (by simp)) _) (ih fun y hy => positive y (by simp [hy]))

private def validFactors (q : ℕ) (xs : List (ℕ × ℕ)) : Prop :=
  ∀ x ∈ xs, 7 ≤ x.1 ∧ x.1 ≤ q ∧ 1 ≤ x.2

private theorem dense_later {xs : List (ℕ × ℕ)} {m q j : ℕ}
    (valid : validFactors q xs) (lower : 3^8*5*7^2 ≤ m)
    (multiple : 3 ∣ m) (covered : dense m 3 (m/3))
    (bound : m*powerProduct xs*q^(j+2) < 10^21) :
    dense (m*powerProduct xs) 3 (m*powerProduct xs/3) := by
  induction xs generalizing m with
  | nil => simpa [powerProduct] using covered
  | cons x xs ih =>
    rcases x with ⟨p,a⟩
    have h := valid (p,a) (by simp)
    have remaining : validFactors q xs := fun x hx => valid x (by simp [hx])
    have restPositive : 0 < powerProduct xs := product_positive fun x hx => by
      have h := (remaining x hx).1
      omega
    have hp : 0 < p := lt_of_lt_of_le (by decide : 0 < 7) h.1
    have mp : 0 < m := lt_of_lt_of_le (by decide) lower
    have first : p ≤ p^a := Nat.le_pow (by exact h.2.2)
    have next : p^2 ≤ q^(j+2) :=
      (Nat.pow_le_pow_left h.2.1 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have product : p^3 ≤ powerProduct ((p,a)::xs)*q^(j+2) := by
      rw [product_cons,show p^3 = p*p^2 by ring]
      exact Nat.mul_le_mul (first.trans (Nat.le_mul_of_pos_right _ restPositive)) next
    have capped : m*p^3 < 10^21 := (Nat.mul_le_mul_left m product).trans_lt (by
      simpa only [Nat.mul_assoc] using bound)
    have scale : 9^3*10^21 ≤ m^(3+1) :=
      (by decide : 9^3*10^21 ≤ (3^8*5*7^2 : ℕ)^(3+1)).trans (Nat.pow_le_pow_left lower _)
    have fits := fit_of_cap mp (by decide : 3 ≠ 0) capped scale
    have more := dense_thirds_pow multiple covered hp fits a
    have copied : 3 ∣ m*p^a := Nat.dvd_mul_right_of_dvd multiple _
    have larger : 3^8*5*7^2 ≤ m*p^a := lower.trans (Nat.le_mul_of_pos_right m (pow_pos hp a))
    have nextBound : m*p^a*powerProduct xs*q^(j+2) < 10^21 := by
      simpa only [product_cons,Nat.mul_assoc] using bound
    simpa only [product_cons,Nat.mul_assoc] using ih remaining larger copied more nextBound


end OddWeirdFiveSixInterval
namespace OddWeirdFiveSixInterval

open OddWeirdFiveSixCoordinates Finset

private theorem product_eq_number (xs : Coordinates) : powerProduct xs = number xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [product_cons,number_cons,ih]

private theorem last_repeated_at_end (xs : Coordinates) (q j : ℕ) :
    LastRepeated (xs ++ [(q,j+2)]) := by
  induction xs with
  | nil => simp [LastRepeated]
  | cons x xs ih =>
    cases xs with
    | nil => simp [LastRepeated]
    | cons y ys => simpa [LastRepeated] using ih


end OddWeirdFiveSixInterval

namespace OddWeirdFiveSixSieve

open OddWeirdFiveSixCoordinates ArithmeticFunction Finset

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


end OddWeirdFiveSixSieve

namespace OddWeirdFiveSixInterval

open OddWeirdFiveSixCoordinates OddWeirdFiveSixDeficiency OddWeirdFiveSixPrimeFloors Finset

private theorem exponentsPositive {p : ℕ} {xs : Coordinates} (fits : TailFits p xs) :
    ∀ x∈xs,0 < x.2 := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    intro y mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact fits.2.2.2.2.1
    · exact ih fits.2.2.2.2.2 y rest

private theorem suffixGreaterOne {xs : Coordinates} {q j : ℕ} (qPrime : q.Prime)
    (valid : ∀ x∈xs,x.1.Prime) : 1 < number (xs++[(q,j+2)]) := by
  have power := Nat.pow_le_pow_right qPrime.pos (show 1 ≤ j+2 by omega)
  rw [pow_one] at power
  rw [number_append]
  have pos := number_pos valid
  exact (qPrime.one_lt.trans_le power).trans_le (by
    simpa [number] using Nat.le_mul_of_pos_left (q^(j+2)) pos)

private theorem prefixDeficient {ys xs : Coordinates} (valid : PrimeCoordinates (ys++xs))
    (hasTail : 1 < number xs) (primitive : ∀ d ∈ (number (ys++xs)).properDivisors, d.Deficient) :
    divisorSum ys < 2*number ys := by
  have good : PrimeCoordinates ys := ⟨fun x hx => valid.1 x (by simp [hx]),(List.pairwise_append.mp valid.2).1⟩
  apply (deficient_iff_divisorSum_lt good).mp
  apply primitive
  rw [Nat.mem_properDivisors,number_append]
  exact ⟨dvd_mul_right _ _,lt_mul_of_one_lt_right (number_pos good.1) hasTail⟩

private theorem numberFullAbundant {ys : Coordinates} (valid : PrimeCoordinates ys)
    (abundant : (number ys).Abundant) : 2*number ys < divisorSum ys := by
  rw [divisorSum_eq valid]
  exact Nat.abundant_iff_sum_divisors.mp abundant

private theorem stepUsingDeficit {A : Coordinates} {x : ℕ × ℕ} {xs : Coordinates}
    (valid : PrimeCoordinates (A++x::xs)) (positive : 0 < number A) (length : (x::xs).length < x.1)
    (minimum : 1 < x.1) (deficient : divisorSum A < 2*number A)
    (enough : 18*(x::xs).length ≤ 2*number A-divisorSum A)
    (abundance : 2*number (A++x::xs) < divisorSum (A++x::xs)) : 9*x.1 ≤ number A := by
  rw [number_append,divisorSum_append] at abundance
  have sorted := (List.pairwise_append.mp valid.2).2.1
  have after := (List.pairwise_cons.mp sorted).1
  apply fitFromPrefix positive minimum length _ deficient.le enough abundance
  intro y mem
  rcases List.mem_cons.mp mem with rfl | later
  · exact le_rfl
  · exact (after y later).le

private theorem secondPrimeSmaller {v k p a : ℕ} {xs : Coordinates}
    (value : 5 ≤ v) (five : 1 ≤ k)
    (lo : 4 ≤ ((p,a)::xs).length) (hi : ((p,a)::xs).length ≤ 13)
    (fits : TailFits 7 ((p,a)::xs)) (repeated : LastRepeated ((p,a)::xs))
    (cap : number ((3,v)::(5,k)::(p,a)::xs) < 10^21)
    (abundance : 2*number ((3,v)::(5,k)::(p,a)::xs) < divisorSum ((3,v)::(5,k)::(p,a)::xs)) : p ≤ 104 := by
  by_contra! beyond
  let pre : Coordinates := [(3,v),(5,k)]
  let rest : Coordinates := (p,a)::xs
  have fit : TailFits 105 rest := ⟨by omega,fits.2⟩
  have base : 3^5*5 ≤ number pre := by
    simpa [pre,number] using Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3) value)
      (Nat.le_self_pow (by omega : k≠0) 5)
  have three : index 3 v ≤ 3/2 := by
    have h := index_le_limitingIndex (p:=3) (e:=v) (by decide)
    norm_num [limitingIndex] at h
    exact h
  have fiveLim : index 5 k ≤ 5/4 := by
    have h := index_le_limitingIndex (p:=5) (e:=k) (by decide)
    norm_num [limitingIndex] at h
    exact h
  have ratio : ((divisorSum pre):ℚ)/number pre ≤ 15/8 := by
    rw [← coordinate_index_eq]
    simpa [pre] using (mul_le_mul three fiveLim (index_nonneg _ _) (by norm_num)).trans (by norm_num)
  change number (pre++rest) < 10^21 at cap
  change 2*number (pre++rest) < divisorSum (pre++rest) at abundance
  rw [number_append] at cap abundance
  rw [divisorSum_append] at abundance
  have pos : 0 < number pre := by simp [pre,number]
  have bounds := feasible pos (by decide) ratio fit repeated cap abundance
  exact afterFiveBelowOneHundredFive _ lo hi ⟨(Nat.mul_le_mul_right _ base).trans_lt bounds.1,bounds.2⟩

private theorem tailAfterFour {m p a r c q j : ℕ} {xs : Coordinates}
    (initial : 3^5*5*11 ≤ m) (three : 3 ∣ m) (cover : dense m 3 (m/3))
    (pLo : 13 ≤ p) (rLo : 15 ≤ r) (pa : 0 < a) (rc : 0 < c)
    (pFits : 9*p ≤ m) (rFits : 9*r ≤ m*p^a) (valid : validFactors q xs)
    (cap : m*p^a*r^c*powerProduct xs*q^(j+2) < 10^21) :
    dense (m*p^a*r^c*powerProduct xs) 3 (m*p^a*r^c*powerProduct xs/3) := by
  have positiveP : 0<p := by omega
  have positiveR : 0<r := by omega
  have threeP : 3 ∣ m*p^a := three.trans (dvd_mul_right _ _)
  have threeR : 3 ∣ m*p^a*r^c := threeP.trans (dvd_mul_right _ _)
  have dP := dense_thirds_pow three cover positiveP pFits a
  have dR := dense_thirds_pow threeP dP positiveR rFits c
  have bigger : 3^8*5*7^2 ≤ m*p^a*r^c := by
    have size := Nat.mul_le_mul (Nat.mul_le_mul initial (pLo.trans (Nat.le_self_pow pa.ne' p)))
      (rLo.trans (Nat.le_self_pow rc.ne' r))
    exact (by decide : 3^8*5*7^2 ≤ 3^5*5*11*13*15).trans size
  exact dense_later valid bigger threeR dR cap

private theorem denseFirstTwoSmall {v k p a : ℕ} (value : 5 ≤ v) (five : 1 ≤ k)
    (pLo : 11 ≤ p) (pHi : p ≤ 104) (ap : 0 < a) :
    let m := 3^v*5^k*p^a
    dense m 3 (m/3) ∧ 3^5*5*11 ≤ m ∧ 3 ∣ m := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le five
  have three := dense_three_five (v:=v) (by omega)
  have power : 3^5≤3^v := Nat.pow_le_pow_right (by decide) value
  have divides : 3 ∣ 3^v*5 := (dvd_pow_self 3 (by omega)).trans (dvd_mul_right _ _)
  have same : 3^v*5/3 = 3^(v-1)*5 := by
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ v)
    simp only [hw,Nat.add_sub_cancel,pow_succ',Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<3)]
  have start : dense (3^v*5) 3 (3^v*5/3) := by simpa only [same] using three
  have extendFive := dense_thirds_pow divides start (by decide : 0<5)
    ((by decide : 9*5≤3^5*5).trans (Nat.mul_le_mul_right _ power)) t
  have minimum : 3^5*5 ≤ 3^v*5^(1+t) := Nat.mul_le_mul power (Nat.le_pow (by omega))
  have pFits := (Nat.mul_le_mul_left 9 pHi).trans ((by decide : 9*104≤3^5*5).trans minimum)
  have threeDvd : 3 ∣ 3^v*5^(1+t) := (dvd_pow_self 3 (by omega)).trans (dvd_mul_right _ _)
  have beforeP : dense (3^v*5^(1+t)) 3 (3^v*5^(1+t)/3) := by
    simpa only [pow_add,pow_one,Nat.mul_assoc] using extendFive
  exact ⟨dense_thirds_pow threeDvd beforeP (by omega) pFits a,
    Nat.mul_le_mul minimum (pLo.trans (Nat.le_self_pow ap.ne' p)),threeDvd.trans (dvd_mul_right _ _)⟩

theorem factorizedFiveSixCenter {v k p a r b t c q j : ℕ} {zs : Coordinates}
    (value : 5 ≤ v) (upper : v≤6) (five : 1≤k)
    (fits : TailFits 5 ((5,k)::(p,a)::(r,b)::(t,c)::(zs++[(q,j+2)])))
    (valid : PrimeCoordinates ((3,v)::(5,k)::(p,a)::(r,b)::(t,c)::(zs++[(q,j+2)])))
    (cap : let n := 3^v*5^k*p^a*r^b*t^c*number zs*q^(j+2); n<10^21)
    (oddB : Odd (3^v*5^k*p^a*r^b*t^c*number zs))
    (abundant : (3^v*5^k*p^a*r^b*t^c*number zs*q^(j+2)).Abundant)
    (primitive : ∀ d∈(3^v*5^k*p^a*r^b*t^c*number zs*q^(j+2)).properDivisors,d.Deficient) :
    ∃ L, 1≤L ∧ L≤315 ∧ 2004078 ≤ (∑ d ∈ (3^v*5^k*p^a*r^b*t^c*number zs).properDivisors,d) ∧
      central (3^v*5^k*p^a*r^b*t^c*number zs).properDivisors L := by
  let suffix : Coordinates := zs++[(q,j+2)]
  let tail : Coordinates := (5,k)::(p,a)::(r,b)::(t,c)::suffix
  let whole : Coordinates := (3,v)::tail
  let base := 3^v*5^k*p^a*r^b*t^c*number zs
  have equality : number whole=base*q^(j+2) := by
    simp [whole,tail,suffix,base,number,Nat.mul_assoc]
  have positiveZ : 0 < number zs := number_pos fun x hx => valid.1 x (by simp [hx])
  have qPrime := valid.1 (q,j+2) (by simp)
  have pPrime := valid.1 (p,a) (by simp)
  have rPrime := valid.1 (r,b) (by simp)
  have tPrime := valid.1 (t,c) (by simp)
  have pf : TailFits 7 ((p,a)::(r,b)::(t,c)::suffix) := fits.2.2.2.2.2
  have rf : TailFits (p+2) ((r,b)::(t,c)::suffix) := pf.2.2.2.2.2
  have tf : TailFits (r+2) ((t,c)::suffix) := rf.2.2.2.2.2
  have ap : 0<a := pf.2.2.2.2.1
  have bp : 0<b := rf.2.2.2.2.1
  have cp : 0<c := tf.2.2.2.2.1
  have repeated : LastRepeated tail := by
    simpa [tail,suffix] using (last_repeated_at_end ([(5,k),(p,a),(r,b),(t,c)]++zs) q j)
  have bound : number whole < 10^21 := by simpa [equality,base] using cap
  have abundance : 2*number whole < divisorSum whole :=
    numberFullAbundant valid (by simpa [equality,base] using abundant)
  have wholePrimitive : ∀ d∈(number whole).properDivisors,d.Deficient := by
    simpa [equality,base] using primitive
  have length : tail.length ≤ 14 := by
    by_contra! h
    have tooBig : 10^21 ≤ 3^5*tailMinimum 5 15 := by decide +kernel
    have longer := (tailMinimum_mono_length (p:=5) (by decide) h).trans (tailMinimum_le_number fits repeated)
    exact bound.not_ge (tooBig.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) value) longer))
  have pHi : p≤104 := secondPrimeSmaller value five (by simp [suffix]) (by simp [tail] at length ⊢; omega)
    pf repeated bound abundance
  let first : Coordinates := [(3,v),(5,k),(p,a)]
  let next : Coordinates := [(3,v),(5,k),(p,a),(r,b)]
  let afterFirst : Coordinates := (r,b)::(t,c)::suffix
  let afterNext : Coordinates := (t,c)::suffix
  have lastPower := suffixGreaterOne (xs:=zs) (j:=j) qPrime (fun x hx => valid.1 x (by simp [hx]))
  have afterFirstBig : 1 < number afterFirst := by
    have positive : 0 < r^b*t^c := Nat.mul_pos (pow_pos rPrime.pos _) (pow_pos tPrime.pos _)
    simpa [afterFirst,number_cons,Nat.mul_assoc] using lastPower.trans_le (Nat.le_mul_of_pos_left _ positive)
  have afterNextBig : 1 < number afterNext := by
    simpa [afterNext,number_cons] using lastPower.trans_le (Nat.le_mul_of_pos_left _ (pow_pos tPrime.pos c))
  have firstDvd : 3^v*5^k*p ∣ number first := by
    change 3^v*5^k*p ∣ 3^v*(5^k*(p^a*1))
    rw [mul_one,← Nat.mul_assoc]
    exact mul_dvd_mul_left (3^v*5^k) (dvd_pow_self p ap.ne')
  have firstPos : 0 < number first := by simp [first,number,pow_pos pPrime.pos a]
  have intoTotal : number first ∣ number whole := by
    change number first ∣ number (first++afterFirst)
    rw [number_append]
    exact dvd_mul_right _ _
  have prefixSmall : 3^v*5^k*p < number whole := by
    have firstLe := Nat.le_of_dvd firstPos firstDvd
    change 3^v*5^k*p < number (first++afterFirst)
    rw [number_append]
    exact firstLe.trans_lt (lt_mul_of_one_lt_right firstPos afterFirstBig)
  obtain ⟨pLo,largeK⟩ := initialPrimeLower wholePrimitive pPrime pf.1 value five (firstDvd.trans intoTotal) prefixSmall
  have rLo : 13 ≤ r := by have := rf.1; omega
  have tLo : 15 ≤ t := by have := tf.1; omega
  have aDef := prefixDeficient (ys:=first) (xs:=afterFirst) valid afterFirstBig wholePrimitive
  have bDef := prefixDeficient (ys:=next) (xs:=afterNext) valid afterNextBig wholePrimitive
  have aGap := initialPrefixDeficit value (show 0<k by omega) ap pLo largeK
  change 216 ≤ 2*number first-divisorSum first at aGap
  have aCount : afterFirst.length ≤ 12 := by simp [afterFirst,tail] at length ⊢; omega
  have aFit : 9*r≤number first := stepUsingDeficit (A:=first) (x:=(r,b)) (xs:=(t,c)::suffix) valid firstPos
    (by change afterFirst.length < r; omega) (by omega) aDef (by change 18*afterFirst.length ≤ _; omega) abundance
  have nextPos : 0 < number next := by simp [next,number,pow_pos pPrime.pos a,pow_pos rPrime.pos b]
  have bFit : 9*t≤number next := by
    by_cases large : 950000≤number next
    · have factor : t^3 ≤ number afterNext := by
        have tq := (List.pairwise_append.mp (show PrimeCoordinates (next++afterNext) from valid).2).2.1
        have tq' : t ≤ q := ((List.pairwise_cons.mp tq).1 (q,j+2) (by simp [suffix])).le
        have last : t^2 ≤ q^(j+2) :=
          (Nat.pow_le_pow_left tq' 2).trans (Nat.pow_le_pow_right qPrime.pos (by omega))
        change t^3 ≤ number ((t,c)::(zs++[(q,j+2)]))
        rw [number_cons,number_append,show t^3=t*(t^2) by ring]
        simpa [number,Nat.mul_assoc] using Nat.mul_le_mul (Nat.le_self_pow cp.ne' t)
          (last.trans (Nat.le_mul_of_pos_left _ positiveZ))
      have small : number next*t^3 < 10^21 := (Nat.mul_le_mul_left _ factor).trans_lt (by
        change number (next++afterNext) < 10^21 at bound
        rwa [number_append] at bound)
      have scale := (by decide : 9^3*10^21 ≤ (950000:ℕ)^(3+1)).trans (Nat.pow_le_pow_left large _)
      exact fit_of_cap nextPos (by decide : 3 ≠ 0) small scale
    · have aGap' := smallNextPrefixDeficit value upper (show 0<k by omega) ap bp pLo rLo pPrime rPrime
        (by have := rf.1; omega) largeK (by omega : number next<950000) bDef
      change 216 ≤ 2*number next-divisorSum next at aGap'
      have count : afterNext.length ≤ 11 := by simp [afterNext,tail] at length ⊢; omega
      exact stepUsingDeficit (A:=next) (x:=(t,c)) (xs:=suffix) valid nextPos
        (by change afterNext.length<t; omega) (by omega) bDef
        (by change 18*afterNext.length≤_; omega) abundance
  let m := 3^v*5^k*p^a
  have meq : number first=m := by simp [m,first,number,Nat.mul_assoc]
  have nextEq : number next=m*r^b := by simp [m,next,number,Nat.mul_assoc]
  obtain ⟨starting,lower,three⟩ := denseFirstTwoSmall value five pLo pHi ap
  have localValid : validFactors q zs := by
    intro x hx
    have all := (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp valid.2).2).2).2).2
    have lowerT := (List.pairwise_cons.mp all).1 x (by simp [hx])
    have upperQ := ((List.pairwise_append.mp (List.pairwise_cons.mp all).2).2.2) x hx (q,j+2) (by simp)
    have found : TailFits (t+2) suffix := tf.2.2.2.2.2
    have positive := exponentsPositive found x (by simp [suffix,hx])
    exact ⟨by omega,upperQ.le,positive⟩
  have final := tailAfterFour (q:=q) (j:=j) lower three starting rLo tLo bp cp
    (by simpa [meq] using aFit) (by simpa [nextEq] using bFit) localValid
    (by simpa only [product_eq_number,m,base] using cap)
  rw [product_eq_number] at final
  have start : 3^5*5*p ∣ m :=
    mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 value) (dvd_pow_self 5 (by omega))) (dvd_pow_self p ap.ne')
  have seed : 3^5*5*p ∣ base := start.trans ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
  have basePos : 0<base := by simp [base,pow_pos pPrime.pos a,pow_pos rPrime.pos b,pow_pos tPrime.pos c,positiveZ]
  have large := (by decide : 729<3^5*5*11).trans_le ((Nat.mul_le_mul_left (3^5*5) pLo).trans (Nat.le_of_dvd basePos seed))
  obtain ⟨L,lo,hi,centre⟩ := central_seeded oddB large final pPrime (by omega) pHi seed
  have part : 3^5*5*p*r*t ∣ base := by
    exact (mul_dvd_mul (mul_dvd_mul start (dvd_pow_self r bp.ne')) (dvd_pow_self t cp.ne')).trans (dvd_mul_right _ _)
  have firstThree : 3 ∣ 3^5*5*p := ((dvd_pow_self 3 (by decide : (5:ℕ)≠0)).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  have b3 : 3 ∣ base := firstThree.trans seed
  exact ⟨L,lo,hi,enoughProperSum (j:=j) basePos b3 pPrime rPrime pLo (by have := rf.1; omega)
    tf.1 primitive qPrime part,centre⟩

theorem canonicalFiveSixCenter {b q j : ℕ} (value : 5 ≤ b.factorization 3) (upper : b.factorization 3 ≤ 6)
    (fiveDvd : 5 ∣ b) (base : 1 < b) (qPrime : q.Prime) (largest : ∀ p∈b.primeFactors,p<q)
    (size : b*q^(j+2)<10^21) (odd : Odd (b*q^(j+2))) (abundant : (b*q^(j+2)).Abundant)
    (primitive : ∀ d∈(b*q^(j+2)).properDivisors,d.Deficient)
    (many : 5 < (b*q^(j+2)).primeFactors.card) :
    ∃ L, 1≤L ∧ L≤315 ∧ 2004078≤(∑ d∈b.properDivisors,d) ∧ central b.properDivisors L := by
  have nz : b≠0 := by omega
  have totalFactors : (b*q^(j+2)).primeFactors = insert q b.primeFactors := by
    rw [Nat.primeFactors_mul nz (pow_ne_zero _ qPrime.ne_zero),Nat.primeFactors_pow _ (by omega),qPrime.primeFactors]
    simp
  have absent : q∉b.primeFactors := fun h => (Nat.lt_irrefl _ ) (largest _ h)
  rw [totalFactors,Finset.card_insert_of_notMem absent] at many
  have oddB : Odd b := odd.of_dvd_nat (dvd_mul_right _ _)
  have oddQ : Odd q := odd.of_dvd_nat ((dvd_pow_self _ (by omega)).trans (dvd_mul_left _ _))
  have three : 3 ∣ b := (Nat.prime_three.dvd_iff_one_le_factorization nz).mpr (by omega)
  obtain ⟨xs,coords⟩ := OddWeirdFiveSixSieve.baseCoordinates oddB three fiveDvd
  have count := primeCoordinates_length b
  rw [coords] at count
  simp only [List.length_cons] at count
  have xsLen : 3≤xs.length := by omega
  have nonzeroFive := (Nat.prime_five.dvd_iff_one_le_factorization nz).mp fiveDvd
  have fiveAfter : PrimeCoordinates (primeCoordinates b++[(q,j+2)]) := by
    constructor
    · intro x mem
      rcases List.mem_append.mp mem with left | right
      · exact (primeCoordinates_prime_pos left).1
      · simpa only [List.mem_singleton.mp right] using qPrime
    · apply List.pairwise_append.mpr
      refine ⟨primeCoordinates_pairwise b,by simp,?_⟩
      intro x hx y hy
      rw [List.mem_singleton.mp hy]
      exact largest x.1 (mem_primeCoordinates.mp hx).1
  have valid := fiveAfter
  rw [coords,List.cons_append,List.cons_append] at valid
  let k := b.factorization 5
  let v := b.factorization 3
  let tail : Coordinates := (5,k)::(xs++[(q,j+2)])
  have tailOrder := (List.pairwise_cons.mp valid.2).2
  have lower (x : ℕ×ℕ) (mem : x∈tail) : 5≤x.1 := by
    rcases List.mem_cons.mp mem with rfl | rest
    · exact le_rfl
    · exact ((List.pairwise_cons.mp tailOrder).1 _ rest).le
  have localFact (x : ℕ×ℕ) (mem : x∈tail) : x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 := by
    have all : x∈primeCoordinates b++[(q,j+2)] := by
      rw [coords,List.cons_append,List.cons_append]
      exact List.mem_cons_of_mem _ mem
    rcases List.mem_append.mp all with before | last
    · exact ⟨(primeCoordinates_prime_pos before).1,primeCoordinates_odd oddB before,(primeCoordinates_prime_pos before).2⟩
    · rw [List.mem_singleton.mp last]
      exact ⟨qPrime,oddQ,by omega⟩
  have fits := tailFits_of_sorted (by decide : 2<5) lower localFact tailOrder
  have bNum : b = 3^v*5^k*number xs := by
    have facts : number (primeCoordinates b) = b := primeCoordinates_prod nz
    rw [coords,number_cons,number_cons] at facts
    simpa [k,v,Nat.mul_assoc] using facts.symm
  cases xs with
  | nil => simp at xsLen
  | cons u us =>
    cases us with
    | nil => simp at xsLen
    | cons w ws =>
      cases ws with
      | nil => simp at xsLen
      | cons x zs =>
        rcases u with ⟨p,a⟩
        rcases w with ⟨r,d⟩
        rcases x with ⟨t,c⟩
        have eq : b = 3^v*5^k*p^a*r^d*t^c*number zs := by simpa [number_cons,Nat.mul_assoc] using bNum
        have center := factorizedFiveSixCenter (zs:=zs) (q:=q) (j:=j) value upper nonzeroFive fits valid
          (by rwa [← eq]) (by rwa [← eq]) (by rwa [← eq]) (by rwa [← eq])
        rw [eq]
        exact center

end OddWeirdFiveSixInterval


namespace OddWeirdFiveSixInterval

open Finset ArithmeticFunction OddWeirdFiveSixCoordinates

private def smallDivisors : List ℕ := [1,3,5,9,15,27,45,81,135,243]
private def smallDivisorsSquared : List ℕ := 25::75::225::smallDivisors
private def exceptionalExcess : Finset ℕ := {2,7,11,22}

private theorem liftsSmallSubset {D : List ℕ} {m n u : ℕ} (distinct : D.Nodup)
    (divides : ∀ d ∈ D, d ∣ m) (lift : m ∣ n) (positive : 0 < n)
    (hit : (subsetBits D).testBit u = true) :
    ∃ t ⊆ n.divisors, ∑ d ∈ t, (d : ℤ) = u := by
  obtain ⟨t,subset,total⟩ := represented_of_testBit distinct hit
  refine ⟨t,?_,by rw [← Nat.cast_sum,total]⟩
  intro d mem
  exact Nat.mem_divisors.mpr ⟨(divides d (List.mem_toFinset.mp (subset mem))).trans lift,positive.ne'⟩

private theorem coversMultiplesOfThree {u : ℕ} (small : u < 315) (multiple : 3 ∣ u) :
    (subsetBits smallDivisors).testBit u = true := by
  have all : ((List.range 315).all fun u => !(decide (3 ∣ u)) || (subsetBits smallDivisors).testBit u) = true := by
    decide +kernel
  have hit := List.all_eq_true.mp all u (List.mem_range.mpr small)
  simpa only [multiple,decide_true,Bool.not_true,Bool.false_or] using hit

private theorem coversOutsideFour {u : ℕ} (small : u < 315) (outside : u ∉ exceptionalExcess) :
    (subsetBits smallDivisorsSquared).testBit u = true := by
  have all : ((List.range 315).all fun u => decide (u ∈ exceptionalExcess) ||
      (subsetBits smallDivisorsSquared).testBit u) = true := by decide +kernel
  have hit := List.all_eq_true.mp all u (List.mem_range.mpr small)
  simpa only [outside,decide_false,Bool.false_or] using hit

private theorem powerSumFiveOdd (k : ℕ) : 3 ∣ powerSum 5 (2*k+1) := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have exponent : 2*(k+1)+1 = (2*k+1+1)+1 := by omega
    rw [exponent,powerSum,powerSum,Nat.add_assoc]
    have pair : 5^(2*k+1+1)+5^(2*k+1+1+1) = 6*5^(2*k+1+1) := by
      rw [pow_succ 5 (2*k+1+1)]
      ring
    rw [pair]
    exact dvd_add ih (dvd_mul_of_dvd_left (by decide) _)

private theorem sigmaFiveOdd {b : ℕ} (positive : 0 < b) (odd : Odd (b.factorization 5)) :
    3 ∣ sigma 1 b := by
  obtain ⟨k,exp⟩ := odd
  have fives : 5 ∈ b.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    exact ⟨Nat.prime_five,(Nat.prime_five.dvd_iff_one_le_factorization positive.ne').mpr (by omega),positive.ne'⟩
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1) positive.ne']
  apply dvd_trans _ (Finset.dvd_prod_of_mem _ fives)
  simpa only [mul_one,exp,← powerSum_eq_sum, two_mul] using powerSumFiveOdd k

theorem smallExcessCases {b q e : ℕ} (vLo : 5 ≤ b.factorization 3) (five : 5 ∣ b)
    (positive : 0 < b) (coprime : b.Coprime q)
    (excessPositive : 0 < (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ))
    (small : (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ)<315)
    (noSubset : ¬ ∃ t ⊆ b.divisors,
      (∑ d ∈ t, (d : ℤ)) = (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ)) :
    let E : ℤ := (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ)
    2 ≤ b.factorization 5 ∧ Even (b.factorization 5) ∧ (E=2 ∨ E=7 ∨ E=11 ∨ E=22) := by
  dsimp only
  let E : ℤ := (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ)
  have positiveE : 0 ≤ E := excessPositive.le
  have toNat : (E.toNat : ℤ) = E := Int.toNat_of_nonneg positiveE
  have smallNat : E.toNat < 315 := by omega
  have threePower := (Nat.prime_three.pow_dvd_iff_le_factorization positive.ne').mpr vLo
  have intoTotal : b ∣ b*q^e := dvd_mul_right _ _
  have first : 1 ≤ b.factorization 5 := (Nat.prime_five.dvd_iff_one_le_factorization positive.ne').mp five
  have even : Even (b.factorization 5) := by
    by_contra absent
    have odd := Nat.not_even_iff_odd.mp absent
    have sigmaDivides : 3 ∣ sigma 1 (b*q^e) := by
      rw [isMultiplicative_sigma.map_mul_of_coprime (coprime.pow_right _)]
      exact dvd_mul_of_dvd_left (sigmaFiveOdd positive odd) _
    have numDivides : 3 ∣ b*q^e :=
      (dvd_pow_self 3 (by decide : (5:ℕ) ≠ 0)).trans (threePower.trans intoTotal)
    have EDivides : (3:ℤ) ∣ E := by
      have hsum : (3:ℤ) ∣ (sigma 1 (b*q^e) : ℤ) := by exact_mod_cast sigmaDivides
      have hnum : (3:ℤ) ∣ ((b*q^e : ℕ) : ℤ) := by exact_mod_cast numDivides
      exact dvd_sub hsum (dvd_mul_of_dvd_right hnum 2)
    have uDivides : 3 ∣ E.toNat := by exact_mod_cast (show (3:ℤ) ∣ (E.toNat : ℤ) by rwa [toNat])
    have lifts := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : (3^5).Coprime 5) threePower five
    have divs : ∀ d ∈ smallDivisors, d ∣ 3^5*5 := by decide +kernel
    have witness := liftsSmallSubset (by decide : smallDivisors.Nodup) divs lifts positive
      (coversMultiplesOfThree smallNat uDivides)
    rw [toNat] at witness
    exact noSubset witness
  have second : 2 ≤ b.factorization 5 := by obtain ⟨k,hk⟩ := even; omega
  have fiveSquare := (Nat.prime_five.pow_dvd_iff_le_factorization positive.ne').mpr second
  have lifts := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : (3^5).Coprime (5^2)) threePower fiveSquare
  have selected : E.toNat ∈ exceptionalExcess := by
    by_contra outside
    have divs : ∀ d ∈ smallDivisorsSquared, d ∣ 3^5*5^2 := by decide +kernel
    have witness := liftsSmallSubset (by decide : smallDivisorsSquared.Nodup) divs lifts positive
      (coversOutsideFour smallNat outside)
    rw [toNat] at witness
    exact noSubset witness
  refine ⟨second,even,?_⟩
  simp only [exceptionalExcess,Finset.mem_insert,Finset.mem_singleton] at selected
  rcases selected with x | x | x | x <;> omega

end OddWeirdFiveSixInterval

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset ArithmeticFunction

def H1 : Prop :=
∀ b q j : ℕ, 3 ≤ b.factorization 3 → b.factorization 3 < 5 →
    1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b*q^(j+2)
    n < 10^21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    5 < n.primeFactors.card →
    let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let D := (b : ℤ)-P
    let r := (2*P)%D
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    let G : ℤ := Nat.gcd (sigma 1 b) (2*b)
    0 < D → 0 < r → (q : ℤ) = (2*P)/D+2 →
    r*(q:ℤ)^(j+1) < 2*P+D → 2*P+D < r*(q:ℤ)^(j+2) →
    (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →
    G ∣ E → 0 < E →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ P →
      (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
      (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
      E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

def H2 : Prop :=
∀ b q j : ℕ, 5 ≤ b.factorization 3 → b.factorization 3 < 7 → ¬ 5 ∣ b →
    1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b*q^(j+2)
    n < 10^21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    5 < n.primeFactors.card →
    let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let D := (b : ℤ)-P
    let r := (2*P)%D
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    let G : ℤ := Nat.gcd (sigma 1 b) (2*b)
    0 < D → 0 < r → (q : ℤ) = (2*P)/D+2 →
    r*(q:ℤ)^(j+1) < 2*P+D → 2*P+D < r*(q:ℤ)^(j+2) →
    (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →
    G ∣ E → 0 < E →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ P →
      (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
      (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
      E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

private def TinyExcess (v : ℕ) : Prop :=
  ∀ b q j : ℕ, b.factorization 3 = v → 2 ≤ b.factorization 5 → Even (b.factorization 5) →
    1 < b → q.Prime → b.Coprime q → (∀ p ∈ b.primeFactors, p < q) →
    let n := b*q^(j+2)
    n < 10^21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → 5 < n.primeFactors.card →
    let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let D := (b : ℤ)-P
    let r := (2*P)%D
    let G : ℤ := Nat.gcd (sigma 1 b) (2*b)
    0 < D → 0 < r → (q : ℤ) = (2*P)/D+2 →
    r*(q:ℤ)^(j+1) < 2*P+D → 2*P+D < r*(q:ℤ)^(j+2) →
    G ∣ E → 0 < E → (E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) → False

def H3 : Prop := TinyExcess 5

def H4 : Prop := TinyExcess 6

set_option maxHeartbeats 0 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro below absent tinyFive tinySix b q j start upper base prime smallPrime coprime largest
  by_cases low : b.factorization 3 < 5
  · exact below b q j start low base prime smallPrime coprime largest
  have value : 5 ≤ b.factorization 3 := by omega
  by_cases five : 5 ∣ b
  · dsimp only
    intro bound odd abundant primitive three count deficiency rem primeEq stepLo stepHi
    intro noSubset gcdDivides excessPositive interval
    obtain ⟨L,lo,hi,size,cover⟩ := OddWeirdFiveSixInterval.canonicalFiveSixCenter (j:=j) value
      (by omega) five base prime largest bound odd abundant primitive count
    have small := (OddWeirdFiveSixInterval.excess_small_of_center size lo hi cover interval).1
    obtain ⟨twoFive,evenFive,remaining⟩ := OddWeirdFiveSixInterval.smallExcessCases
      value five (by omega : 0 < b) coprime excessPositive small noSubset
    by_cases exactFive : b.factorization 3 = 5
    · exact (tinyFive b q j exactFive twoFive evenFive base prime coprime largest bound odd abundant primitive count
        deficiency rem primeEq stepLo stepHi gcdDivides excessPositive remaining).elim
    · have exactSix : b.factorization 3 = 6 := by omega
      exact (tinySix b q j exactSix twoFive evenFive base prime coprime largest bound odd abundant primitive count
        deficiency rem primeEq stepLo stepHi gcdDivides excessPositive remaining).elim
  · exact absent b q j value upper five base prime smallPrime coprime largest

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
