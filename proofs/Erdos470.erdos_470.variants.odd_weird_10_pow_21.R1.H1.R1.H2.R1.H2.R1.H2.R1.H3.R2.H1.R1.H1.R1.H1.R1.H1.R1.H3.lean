import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1

/-!
For each deficient base in the remaining five-divisible case, arithmetic
determines the only possible final prime. The certificates close all
admissible ascending prime coordinates. A prefix is discarded when its
divisor sum is divisible by three or five, since the base is divisible by
both and none of the four possible excess values is divisible by either.
The final prime powers are checked by the integer excess recurrence.

Research by Maurizio Parton with Codex. Uses the coordinate lemmas from
#15985 and the arithmetic and central interval criteria of the direct
ancestors. The kernel checks the compressed certificates independently.
-/



namespace OddWeirdTinyExcess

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

end OddWeirdTinyExcess

namespace OddWeirdTinyCoordinates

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


end OddWeirdTinyCoordinates

namespace OddWeirdTinyCoordinates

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

end OddWeirdTinyCoordinates


/-
Exception classification for the valuation-15 odd primitive-abundant slice.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The sound search calculus is adapted from the verified OddWeirdTinyCoordinates.Core
module (itself extending H4, PR #149992). Here the rejected predicate excludes
the listed cofactor values, and a new terminal rule recognizes those values.
The generator remains untrusted; each finite certificate is checked in Lean.
-/


namespace OddWeirdTinyCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdTinyCoordinates

namespace OddWeirdTinyCoordinates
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

end OddWeirdTinyCoordinates

namespace OddWeirdTinyCoordinates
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

end OddWeirdTinyCoordinates



namespace OddWeirdTinySearch

open OddWeirdTinyCoordinates

private def Candidate (b s q e : ℕ) : Prop :=
  (¬ 3 ∣ s ∧ ¬ 5 ∣ s) ∧ b ≤ s ∧ s < 2*b ∧
    (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧ OddWeirdTinyExcess.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdTinyExcess.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdTinyExcess.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdTinyExcess.powerSum q e := by
  rw [divisorSum_append,samePowerSum]
  simp [divisorSum]

theorem close_size {n s p r : ℕ} (bound : 10^21 ≤ n*tailMinimum p (r+1)) :
    Search n s p r := by
  intro xs count q e repeated fits candidate
  have size := tailMinimum_le_number fits (last_repeated xs repeated)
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

private theorem close_sigma {n s p r : ℕ} (excluded : 3 ∣ s ∨ 5 ∣ s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  rcases excluded with three | five
  · exact candidate.1.1 (dvd_mul_of_dvd_left three _)
  · exact candidate.1.2 (dvd_mul_of_dvd_left five _)

private theorem close_power_sigma {n s p e r : ℕ} (excluded : 3 ∣ s ∨ 5 ∣ s) : Power n s p e r := by
  intro a _
  exact close_sigma (excluded.imp (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_left h _))

private theorem prefix_index (n s : ℕ) (xs : Coordinates) :
    ((s*divisorSum xs:ℕ):ℚ)/((n*number xs:ℕ):ℚ) =
      (s:ℚ)/n * (xs.map fun x => index x.1 x.2).prod := by
  rw [coordinate_index_eq]
  push_cast
  rw [div_mul_div_comm]

theorem close_low {n s p r : ℕ} (positive : 1 < p)
    (bound : s*tailNum p (r+1) ≤ 2*n*tailDen p (r+1)) : Search n s p r := by
  intro xs count q e repeated fits candidate
  let tail := xs ++ [(q,e)]
  have length : tail.length = r+1 := by simp [tail,count]
  have hn : 0<n := by
    by_contra! h
    have zero : n=0 := by omega
    have absurd := candidate.2.2.1
    simp [zero] at absurd
  have denom : 0<n*tailDen p (r+1) := Nat.mul_pos hn (tailDen_pos positive _)
  have ceiling : (s:ℚ)/n * tailUpper p (r+1) ≤ 2 := by
    rw [tailUpper_eq positive, div_mul_div_comm]
    have pos : (0:ℚ) < n*tailDen p (r+1) := by exact_mod_cast denom
    rw [div_le_iff₀ pos]
    exact_mod_cast (show s*tailNum p (r+1) ≤ 2*(n*tailDen p (r+1)) by
      simpa only [Nat.mul_assoc] using bound)
  have ratio := tail_prod_upper positive fits
  change (tail.map fun x => index x.1 x.2).prod ≤ tailUpper p tail.length at ratio
  rw [length] at ratio
  have limit := (mul_le_mul_of_nonneg_left ratio (show 0≤(s:ℚ)/n by positivity)).trans ceiling
  have actual := candidate.2.2.2.2.2.1
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdTinyExcess.powerSum q e at actual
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
    (bound : 10^21 ≤ (n*p^e)*tailMinimum (p+2) (r+1)) : Power n s p e r := by
  intro a order
  have advanced := Nat.mul_le_mul_left n (Nat.pow_le_pow_right positive order)
  exact close_size (bound.trans (Nat.mul_le_mul_right _ advanced))

theorem close_power_low {n s p e r : ℕ} (positive : 1 < p)
    (bound : s*p*tailNum (p+2) (r+1) ≤ 2*n*(p-1)*tailDen (p+2) (r+1)) :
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
  have le : (s*powerSum p a*tailNum (p+2) (r+1))*(p-1) ≤
      (2*(n*p^a)*tailDen (p+2) (r+1))*(p-1) := by
    calc
      _ = (s*tailNum (p+2) (r+1))*(powerSum p a*(p-1)) := by ac_rfl
      _ ≤ (s*tailNum (p+2) (r+1))*(p*p^a) := Nat.mul_le_mul_left _ geom
      _ = (s*p*tailNum (p+2) (r+1))*p^a := by ac_rfl
      _ ≤ (2*n*(p-1)*tailDen (p+2) (r+1))*p^a := Nat.mul_le_mul_right _ bound
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_right le (by omega : 0 < p-1)

theorem close_terminal {n s p : ℕ} (check : OddWeirdTinyExcess.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdTinyExcess.checkTerminal_sound check current.2.1 current.2.2.1.le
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

private def terminal (n s p : ℕ) : Bool :=
  decide (3 ∣ s ∨ 5 ∣ s) || OddWeirdTinyExcess.checkTerminal (10^21) n s p ||
    !(primeTest (OddWeirdTinyExcess.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (divides | arithmetic) | composite
  · exact close_sigma divides
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdTinyExcess.lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
    have prime : q.Prime := fits.2.2.1
    have result := (primeTest_true q).mpr prime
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
      decide (3 ∣ s ∨ 5 ∣ s) || decide (10^21 ≤ n*tailMinimum p (r+1)) || decide (2*n ≤ s) ||
      decide (1<p ∧ s*tailNum p (r+1) ≤ 2*n*tailDen p (r+1))
  | .power n s p e r =>
      decide (3 ∣ s ∨ 5 ∣ s) || decide (0<p ∧ 10^21 ≤ (n*p^e)*tailMinimum (p+2) (r+1)) ||
      decide (2*(n*p^e) ≤ s*powerSum p e) ||
      decide (1<p ∧ s*p*tailNum (p+2) (r+1) ≤ 2*n*(p-1)*tailDen (p+2) (r+1))

theorem simpleBounds_sound {st : State} (verified : simpleBounds st = true) : st.Closed := by
  cases st with
  | scan n s p r =>
    simp only [simpleBounds,Bool.or_eq_true,decide_eq_true_eq] at verified
    rcases verified with (((divides | size) | high) | ⟨positive,low⟩)
    · exact close_sigma divides
    · exact close_size size
    · exact close_high high
    · exact close_low positive low
  | power n s p e r =>
    simp only [simpleBounds,Bool.or_eq_true,decide_eq_true_eq] at verified
    rcases verified with (((divides | ⟨positive,size⟩) | high) | ⟨positive,low⟩)
    · exact close_power_sigma divides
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
          (if primeTest p then automatic fuel (.power n s p 1 r) else true)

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
            exact ih (by simpa only [if_pos ((primeTest_true p).mpr prime)] using branch.2)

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
      (if primeTest p then checkCertificate available (.power n s p 1 r) take else true)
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
        exact ihSecond _ (by simpa only [if_pos ((primeTest_true p).mpr prime)] using verified.2)
  | jump B rest ih =>
    cases st with
    | power n s p e r => simp [checkCertificate] at verified
    | scan n s p r =>
      cases r with
      | zero => simp [checkCertificate] at verified
      | succ r =>
        simp only [checkCertificate,Bool.and_eq_true,prefixHigh,decide_eq_true_eq] at verified
        exact split_jump verified.1.1 verified.1.2 (ih _ verified.2)

end OddWeirdTinySearch

namespace OddWeirdTinySearch

open OddWeirdTinyCoordinates ArithmeticFunction Finset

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

theorem tinyImpossible
    (branches : ∀ v r : ℕ, 8 ≤ v → v < 14 → 3 ≤ r → r ≤ 11 →
      Power (3^v) (powerSum 3 v) 5 2 r)
    {b q e : ℕ} (vLo : 8 ≤ b.factorization 3) (vHi : b.factorization 3 < 14)
    (twoFive : 2 ≤ b.factorization 5) (base : 1 < b) (prime : q.Prime) (coprime : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q) (repeatPower : 2 ≤ e)
    (odd : Odd (b*q^e)) (many : 5 < (b*q^e).primeFactors.card)
    (smallDeficiency : 0 < (b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ))
    (primeEq : (q : ℤ) = 2*(∑ d ∈ b.properDivisors, (d : ℤ))/
      ((b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ))+2)
    (bound : b*q^e < 10^21)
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
  have slotsHi : ys.length ≤ 11 := by
    by_contra! above
    have right := tailMinimum_le_number fits (last_repeated ys repeatPower)
    simp only [List.length_append,List.length_singleton,totalNumber] at right
    have minTail := (tailMinimum_mono_length (p:=7) (by decide)) (show 13 ≤ ys.length+1 by omega)
    have minThree := Nat.pow_le_pow_right (by decide : 0 < 3) vLo
    have minFive : 5 ≤ 5^b.factorization 5 := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 5) fivePos
    have huge : 10^21 ≤ (3^8*5)*tailMinimum 7 13 := by decide +kernel
    have minimum := Nat.mul_le_mul (Nat.mul_le_mul minThree minFive) (minTail.trans right)
    have final : (3^8*5)*tailMinimum 7 13 ≤ b*q^e := by
      simpa only [← Nat.mul_assoc,numLeft] using minimum
    exact bound.not_ge (huge.trans final)
  have isCoordinates : PrimeCoordinates (primeCoordinates b) :=
    ⟨fun _ mem => (primeCoordinates_prime_pos mem).1, primeCoordinates_pairwise b⟩
  have sumB : divisorSum (primeCoordinates b) = sigma 1 b := by
    rw [divisorSum_eq isCoordinates,numCoordinates,sigma_one_apply]
  rw [coords,divisorSum, List.map_cons,List.map_cons,List.prod_cons,List.prod_cons] at sumB
  change powerSum 3 (b.factorization 3)*(powerSum 5 (b.factorization 5)*divisorSum ys) = _ at sumB
  have sumMul : sigma 1 (b*q^e) = sigma 1 b * OddWeirdTinyExcess.powerSum q e := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (coprime.pow_right _),sigma_one_apply_prime_pow prime,
      samePowerSum,powerSum_eq_sum]
  have noSigma {d : ℕ} (numDivides : d ∣ b) (noExcess : ¬ (d : ℤ) ∣ E) : ¬ d ∣ sigma 1 b := by
    intro sumDivides
    have wholeSum : d ∣ sigma 1 (b*q^e) := by
      rw [sumMul]
      exact dvd_mul_of_dvd_left sumDivides _
    have wholeNum : d ∣ b*q^e := numDivides.trans (dvd_mul_right _ _)
    have a : (d : ℤ) ∣ (sigma 1 (b*q^e) : ℤ) := by exact_mod_cast wholeSum
    have c : (d : ℤ) ∣ ((b*q^e:ℕ):ℤ) := by exact_mod_cast wholeNum
    exact noExcess (dvd_sub a (dvd_mul_of_dvd_right c _))
  have sigmaThree := noSigma three (by
    rcases excessValues with eq | eq | eq | eq <;> rw [eq] <;> decide)
  have sigmaFive := noSigma five (by
    rcases excessValues with eq | eq | eq | eq <;> rw [eq] <;> decide)
  have partNat : sigma 1 b = (∑ d ∈ b.properDivisors, d) + b := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have part := congrArg (fun x : ℕ => (x : ℤ)) partNat
  push_cast at part
  have candidate : Candidate b (sigma 1 b) q e := by
    refine ⟨⟨sigmaThree,sigmaFive⟩,?_,?_,?_,bound,?_,?_⟩
    · omega
    · exact_mod_cast (show (sigma 1 b : ℤ) < 2*(b : ℤ) by linarith)
    · convert primeEq using 2 <;> congr 1 <;> linarith
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b * OddWeirdTinyExcess.powerSum q e : ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b * OddWeirdTinyExcess.powerSum q e : ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+315
        by rw [← sumMul]; linarith)
  apply branches _ _ vLo vHi slotsLo slotsHi _ twoFive ys rfl q e repeatPower fits
  simpa only [Nat.mul_assoc,num,sumB] using candidate

end OddWeirdTinySearch


namespace OddWeirdTinySearch
open OddWeirdTinyCoordinates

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


namespace V8
private def dictionary : Array (Array (ℕ × ℕ)) := #[
  #[(0x5555,2), (0xaaaa,2), (0x55555555,4), (0xaaaaaaaa,4), (0x5555555555555555,8), (0xaaaaaaaaaaaaaaaa,8), (0xc18,2), (0x1830,2), (0x55555555555555555555555555555555,16), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16), (0x3060,2), (0xc60,2), (0x1860,2), (0x630,2), (0x555555,3), (0x6183,2)],
  #[(0x618,2), (0xaaaaaa,3), (0x3186,2), (0xc183,2), (0x3180,2), (0xc306,2), (0x618c,2), (0x18c,2), (0xc0c,2), (0xc18c,2), (0x1863,2), (0x306,2), (0xc618,2), (0xc060,2), (0xc063,2), (0x8630,2)],
  #[(0x3030,2), (0x555555555555,6), (0xc603,2), (0x183,2), (0x61830,3), (0xc186,2), (0xaaaaaaaaaaaaaaaaaaaaaaaa,12), (0xc180,2), (0xc181,2), (0xc300,2), (0x3183,2), (0x60c,2), (0x3063,2), (0x1860c0,3), (0x55555555555555,7), (0x5555555555,5)],
  #[(0xc03,2), (0xc31860,3), (0xc030,2), (0x180,2), (0x60c18,3), (0x5555555555555555555555555555555555555555555555555555555555555555,32), (0xc3060,3), (0x1bd5,2), (0xc6183,3), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,32), (0x603,2), (0xaaaaaaaaaa,5), (0x618c30,3), (0x63018,3), (0xc61,2), (0xc318,2)],
  #[(0x3180c6,3), (0xdea,2), (0xc303,2), (0x6181,2), (0xaaaaaaaaaaaa,6), (0xaaaaaaaaaaaaaa,7), (0x181,2), (0xfbb0,2), (0xc3186,3), (0x180c60,3), (0xfdd8,2), (0xf555,2), (0x8630c0,3), (0x618c300,4), (0x30c618,3), (0x183063,3)],
  #[(0x7aaa,2), (0x30c0c,3), (0xfeec,2), (0xc31860,4), (0xc6180,3), (0x7f76,2), (0x3060c6,3), (0xc1860c0c,4), (0xc1831830,4), (0x18306,3), (0x7aaaaaaa,4), (0x180c18,3), (0x18c306,3), (0x60,2), (0xeaaa,2), (0x555555555555555555555555555555555555555555555555,24)],
  #[(0x7bcf,2), (0x33d5,2), (0x180c,2), (0xf55555,3), (0x555555555555555556,9), (0x186,2), (0xfbb3,2), (0x7aaaaa,3), (0xc060c18c,4), (0xc1830c18,4), (0x7eec,2), (0xc60180,3), (0x30c0,2), (0xff76,2), (0x303018,3), (0x18306183,4)],
  #[(0xc18c063,4), (0x6300,2), (0xf5555555,4), (0x79ef,2), (0x318060,3), (0x3de7,2), (0x3060c60,4), (0x18186,3), (0xfdd9,2), (0xc6018,3), (0x6f55,2), (0x3030c0,3), (0xbd55,2), (0xc0630c18,4), (0x79e3,2), (0x18630c,3)],
  #[(0xeaaaaa,3), (0xf79e,2), (0x318630,3), (0xc60300,3), (0xc1830,3), (0xc0c303,3), (0xf3de,2), (0xc6030,3), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab,17), (0x18c0,2), (0x186060,3), (0xc18183,3), (0xf5555555555555,7), (0x183060,3), (0xf555555555,5), (0x618c03,3)],
  #[(0x3060c306,4), (0xf760,2), (0x30603060c6,5), (0x318600,3), (0x31860c0,4), (0x18630c18,4), (0x3180c0,3), (0xf766,2), (0x60c0630,4), (0x31860c,3), (0x78f7,2), (0xf1ef,2), (0xc1860,3), (0x80c0,2), (0x603180c60,5), (0x618300,3)],
  #[(0xc18c06,3), (0xc31860c60,5), (0xc78f,2), (0x600c31860,5), (0xc1860c0c3186,6), (0xc306018c,4), (0xd555,2), (0xc18186,3), (0x6030,2), (0x30c6180,4), (0xeecc,2), (0xc180,3), (0xc603183,4), (0x5860,2), (0x5618,2), (0xc30630,3)],
  #[(0x18630,3), (0xf1e3,2), (0x3fbb,2), (0x78f0,2), (0xc181863,4), (0xc60300618c30,6), (0xc063018c,4), (0x3180c60c3060,6), (0x18030c618,5), (0xc61830306,5), (0xc1860c0c3186018186,9), (0x30c0c063018,6), (0xf55555555555,6), (0xdeaaaaaa,4), (0x60c0630c18183,7), (0xf555555555555555,8)],
  #[(0xc18c1863,4), (0xc6031830,4), (0x603180c60c306,7), (0xc030c618,4), (0x7fbb,2), (0xd5555555,4), (0x181860,3), (0xc31860c603060,7), (0x630c,2), (0x3de0,2), (0xd5555555555555,7), (0x60c183183,5), (0x8f1e,2), (0x618300c60,5), (0xbd55555555,5), (0xc18630,3)],
  #[(0x618186,3), (0x6f5555,3), (0xc61830,3), (0xeaaaaaaa,4), (0x1860603180c60c3060,9), (0x618180,3), (0xc618303060c3060,8), (0x3d5555,3), (0xc60c,2), (0x3186300c03,5), (0xc7bc,2), (0x618c0600c31860,7), (0xc0630c1818306183,8), (0xc60300618c300,7), (0xc1860c0c31860181860618300c60,14), (0x3030c0c306018c,7)],
  #[(0xc1818630c0,5), (0x18630c18c060,6), (0xaaaaaaaaaaaaaaaaab,9), (0xc306,3), (0xc79e,2), (0xc18c0630,4), (0xc1830c18186,6), (0xc063018c1860c0,7), (0x18030c6180306,7), (0x3180c183,4), (0x306018c0,4), (0x18c318060,5), (0x30181,3), (0x60c1860,4), (0xc600,2), (0x60618,3)],
  #[(0x603180c60c3060618c300,11), (0x186300,3), (0xd55555,3), (0x31860c0c1830c18,8), (0x618180c6031830,7), (0x6183030c0,5), (0x618c3063,4), (0x6018630,4), (0xaaaaaaaaaaaaaaaaaaaaaaaaab,13), (0xc6183180c18,6), (0x55555555555555555555555555555555555555555555555555555555555555555555555555555555,40), (0xbd555555,4), (0x555555555555555555555555555555,15), (0x18c3060,4), (0x7aaaaaaaaaaaaa,7), (0x19ea,2)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .scan 47403225 93656797 163 2
private def z0 : Certificate := (decode 4096 (inflate 95 0x3c799a41b78f6c0780f303c9d8f6ae6074f425580685f67f32c8830f9564300623d79886bf1bd81baabf16e9ffde33341bc460aac6303ee6036061b3483d175e0858884cb42317551558c63db01e03cc0f25e2eaa2ac0c018886bf189b990f30367558019e7b6a99d7b04)).1
private def s1 : State := .scan 47403225 93656797 127 2
private def z1 : Certificate := (decode 4096 (inflate 115 0xf33607e60f5c6cf3c0f00e9e79b0367600f078797e61b3c1e075e07a0b8826d28c31f8cf2fba60ee00c1941a2c25db553030387e986f6e0db9a0cee12ba2fb75371decfe659108ed2000cf8742159526f0dd06de3db01e03cc0f2763dab981d01863c75e1063d907b34836f1ed80f01e60793b1ed5cc0e8079b56105629bed638e)).1
private def s2 : State := .scan 47403225 93656797 101 2
private def z2 : Certificate := (decode 4096 (inflate 116 0xf077ebb68adcaa2132ae42e5b1dd442a8510860300d1786e0cc3fb844d4bad7b31e5ce8741b781e7879b1d0e9e79b01e0f361b3c3c075e005c6c171f68f03ccd730f6c0785803dc996c77510a61c6f79fa48f101830c8442932ada4c2a3ea95cd24f58c7c5ead653d41672e31fb7536c3a6983b9bbef46e360cbd4d4acd1a9300fb0e)).1
private def s3 : State := .scan 13699532025 27072305611 103 2
private def z3 : Certificate := (decode 4096 (inflate 122 0x70b8ad370b0686c8eb392835c6fb1487fb33b1306670c280180627ade5542672ba57bdccebc784371bd8cb5fe47fd3055edd1e880de030584af9bedd4f72460189ffde33cbee9837b097b5540762c7d4d8d1b8373c30039f21e030957a9f232cf5f86b183bd420cbb2c20331f536346e0cc1e7411011901d4d8d1b3d4167e00caef556008952d7bfc)).1
private def s4 : State := .scan 21375902025 41965871831 61 2
private def z4 : Certificate := (decode 4096 (inflate 129 0xc18783bf5db456e551099572172d8eea215428843018068bc36456784ce5ccbf6ea0e173f060069907ae7b70b1786c3f5260a1a79552684ac81ef733a33ef19e5f74c17d0c63a105625bed62e17631f2f3aa8322aa6030b9d1e7885c96e10bb3f89b79103066bcae37b7530de01b3c3cf00c5a6814b8215daeee92801bd015637806d52ca0066c74601ac3002b1e29704)).1
private def s5 : State := .scan 86769225 168704263 43 2
private def z5 : Certificate := (decode 4096 (inflate 124 0x1ebbf92780f5803cf03c6c5bc3c7ba0d81731e01d1e075e5ca105679d99bdb16787b9381780f01f75479e0799a80c995c47cb8f0ce8079f683db16787aeaaa82ab95edd4c3c30d6000b9d1e78ff2b19edd4c4a23f1c018326f2164d9830f0c358002e747ff9584f6ef336786b00f65e91b337878f170b9d79819db35c6cf0f07ac10231b0c3c7a558c5df21)).1
private def s6 : State := .power 164025 305071 23 2 2
private def z6 : Certificate := (decode 4096 (inflate 186 0xde0d70a3e00c377335c10ff6676260cce18500300c1eb10323fb753cf18fcc3f32c8847691ab634de1d082fb3ddcc3b78186f036a5575110a00326f215ad980116c9ebe6f212b19f546361b3ee63c03a7a83447252862e74783eeabc786f0c96a83ca23ec6c7165197e61b3cf7c531b00ceaa5987b1870b30f0c1811e1ed80f363a1d06c360b85c7e495dec3130b176e9000c548226008781a5603b867981108a833080031d19011301f8e830182ce672b563de1de78060069907ae7b70b1786c3f5260e84c0318caf9790f663e9581ebb)).1
private def s7 : State := .scan 137945025 265716841 31 2
private def z7 : Certificate := (decode 4096 (inflate 119 0x1e0c1e1ac6d77c06ffcee12af4be5f36075e3dd02e0b98f0f6c171e88f18607805ceaa84ae93edd41832783d87216cc3173af3020367879e1609715cceee67df986cfb98f01f2f2b31f552a834de005643ea99e7879b1d0e9e79b5604c1a3c680d4b2b3bd763173af2fccf87159debb18030ceaa5676ae61eb9261ee8f1e954cc37598f4df02)).1
private def s8 : State := .power 164025 305071 31 1 2
private def z8 : Certificate := (decode 4096 (inflate 118 0x1e2e74f0f0798179b03785d0faec1ae75e5f986cf3d40d81785e1bc3c7bf25699af730a3cf186eb9595ebb9637aa0cc3df1530f173a3c1e0c8b58604590faec667bf20f07981c34ed683f3b1e30c3c78b9e22ab3bb7530de78b9d79738719acc336f0f1ee8f1e5c8f5476f0f5c6cfb3b972f9b0f5821ccbd5061eeaa66580aa59478de22ab)).1
private def s9 : State := .scan 164025 305071 29 3
private def z9 : Certificate := (decode 4096 (inflate 122 0xf6c685f67f32c884741831be420ba4f7768aeabc7844281bf6cd1fa54ea13565eb1b35cc3db3c31edab02385aa2125065c8dd6600760628f871980d4156319ed722b19dd8df0346ec2553e59832e363af6bcab00af4ad7a2ca65c61ebac056c7d6ca31e2e7552ac663ccd40560cf2ca3cf4ac63c059e063d2b1999b2a965de667a96518f54ca79ebd1)).1
private def s10 : State := .scan 1185080625 2359547047 523 2
private def z10 : Certificate := (decode 4096 (inflate 104 0xc90326913bcce21b36305ba0e61fdd7cb000adcaab30a9fcea191901c183118030f643082b576335b95442655c85cb63a60de421011301d66153f9d432320383062b52656002b18f8bd5acb18c6410c10a6073c190d898600d5082ccad6c6a780dab2e2c5e6710dc6162e30d60a7a231d679557bfc)).1
private def s11 : State := .scan 1185080625 2359547047 433 2
private def z11 : Certificate := (decode 4096 (inflate 119 0x18e6151f54ae6927ac63e2f56b2c600d3a8d83241d000474311eee9851aea81c2672ac4dd28612731cc2a3ea95cd24f58c7c5ead658c01a751b06483a0008e8623d3ec049a72ab837be5b148341a5559854fe750c8c80e0c188c01bda60a103266c0a04de5ffa434ccc19ff7648193489de6710d9b182dd07a1a0e3030036f26bd0981f61d04)).1
private def s12 : State := .scan 1185080625 2359547047 373 2
private def z12 : Certificate := (decode 4096 (inflate 111 0x182335b95442655c85cb63ba88550a210c0601a2f0ddad34196e8649c61138dd9759178698dab359a9788752968c2171bbb5a20f6b6353fc73af620e2107604a7510bc1063534e0050f3b150659419378757e6a9fe24627551f54ae6927ac63e2f56b2c600d3a8d83241d000474311eeecf000c3ff42672af2dd281bbf)).1
private def s13 : State := .scan 1185080625 2359547047 331 2
private def z13 : Certificate := (decode 4096 (inflate 146 0x7eccec4c199c30a0060189ecfc1801a65fc016c8ec3c0de30641a2140064f64f4883634012201d640d658349f5117965358c3d844d66a564a3fd771701c183118037b4c142064cd81148e4769153b2ce8078492180c132d042a800c0045a14c0898027b5b904d98d3099d0555269cce5f09fc8c4a6107a7caee912834ca519d8e9824b2bbd8626162edd20018a9044c010f034ac0770cf30220c3ebcd66a5a61d48fb2f)).1
private def s14 : State := .scan 1185080625 2359547047 283 2
private def z14 : Certificate := (decode 4096 (inflate 126 0x27b27a441b1a009100eb206b2c1a4fa88bcb29bd8005765080060f65ffa2f805febb998623ddd9e00285778300f090a86704311e0300060c6c69824e030c46268189218c0d3360437813083802463d90cd66ae45fbba2a008e8623ddd9e00285778300f090a86704311e0300060c6c69824e030c46268189218c0d33604378130838001e55fd4d4b00ba90c03f21)).1
private def s15 : State := .scan 2169230625 4250259013 67 2
private def z15 : Certificate := (decode 4096 (inflate 116 0xcd20dbc7b603c07981e4ec7b573998c18d372ac20dbb285c5617d9fccb221bdfc2c6f0bc3de88799a41b78f6c0780f303c978d7a4cbe0fb751e0c8850339e56307a03e22de5e2003b84aead5082baaf0814f618f00f1e1ed82ef0f0f1eb04304c4192c8bff958c6b0005ce8f3c5d688ac86032580f97a6d811018feccc006796dab2e)).1
private def s16 : State := .scan 3448625625 6694350091 37 2
private def z16 : Certificate := (decode 4096 (inflate 119 0x7ad907ae7b70b1786c3f5260e84c031abac0606f119caf51ef733a32e9e1ac6d730de81c25fd55378f5c7e41e1ed82efe49e03d600f3c3350193312abc6915be7b3fb3c157abf3b1818f1f8e00ee07aa2bb2f083bf301877f07cbcacc7d50f4c96af20f07981c340d56237b98d9e7879b1d0e9e7bc0d560d71b3c0c06b926fc83daf2b2e721)).1
private def s17 : State := .scan 127119375 245946272 37 2
private def z17 : Certificate := (decode 4096 (inflate 107 0x1d3c3cd8b781f7301b030d9a41e883cf173c47f031bc381e7da0f6c59e1ee4e05e16382169bebb1ba65df75403cfb41ed8b3e08582faec3ccc7861ac00173a3cf7ca54d981e661ba3c7878b9dd676b41f9d8c7e478b9d1e3d8716d7cec630f1ee830656999730f1e2e48f1eb8d9f00433cdaa9b6796dab02)).1
private def s18 : State := .scan 4100625 7685821 37 3
private def z18 : Certificate := (decode 4096 (inflate 124 0x184665b3f37cbd8347898f7f6994f0f1e2e173af3038e2c87d772c885860070b5335cebcbf30d9e7a81b0294308b4dcaa5737aec6e8f1eb8d9e3d8736f54033d2b3b573eb958c6de7aa6d98f5fda79eebcb9878f380558ddba8618bbc3c7b6f4055c5f3b1818ebd752b18ebd80198187a558ce46181bc05563171b7879632ca1d663d3354166cc3db54cd4b)).1
private def s19 : State := .scan 4100625 7685821 23 3
private def z19 : Certificate := (decode 4096 (inflate 203 0x1e3371786b187b0e3eeca0d69a04de5e5611d1f3f1c94c3e92c15ec121f0c064b0028d754ed591200bb6bd055f1f5b28f886a61599f370a20c303d1612b047e5f3607e60f5c6cf3c0f0034c83d73db858b8186eaa82c25975507d795e9f3b1819e3c8b41dbd015611dee674181a494e618f65e91a3862ae3781ab240c15ec039c5607aec64fd3ebb99ae38f5e621afc6f632d7f00a7a03882cd28c2bd346c86e9e0030e7b6918a3cab042d97d7603064f2b4dcbc2022b1061cde1c5d0faee40c69b1879c60b531878f7478f0f1722b031ee8f1ed7958181baa966187a9be5e5943ba98fa6)).1
private def s20 : State := .power 102515625 192204571 31 1 2
private def z20 : Certificate := (decode 4096 (inflate 130 0xc3c78a32cbac03631eb6689c424a0ca0c455edf3b00e0ecf806b6f4bd9799aebcc78580f01e03a79e7da0f0f3348f1eb87a7265827dba9e064b22f0789d8b1f67f10ef2ef15e60406cf0f3c0f7a21e1ea0aae17b750cf0c31e2530f0c630bc9f5d8c0de1ed9bce38cf97b86cc061e3dd1e3c3c5c8b6be763027e3780ab3c8f173a3e1c58c30f29658379e99ae756baa06ab)).1
private def s21 : State := .scan 102515625 192204571 37 3
private def z21 : Certificate := (decode 4096 (inflate 88 0xbf33c3c1eb01e0c2ea9db22f0bc33af2fcc3679edab0240d1d8c3c7ba3c787be2b6f54187ba3c7aef80158c0de3d2ccf2bdfda1862bcb9878f380558ddba80ec0c51f0e55ea807ff558c5df002caf067da3cd7956176ea6066d633aa9560c3db54cd4b)).1
private def s22 : State := .scan 102515625 192204571 23 3
private def z22 : Certificate := (decode 4096 (inflate 173 0x3cd1637b196bfc8ffa60abdba3d24a756a0b095db7dba8301fc787e986f6c193780420bccf7733c31698a47265c760af6436451bed62e74780ec07970032591783b3e08570bbb99e19778f2cb0b18a3e42563dca5ed4b8217c7cecf2667cdf0c2c1a1b23ace4a0d718f5067739668fdba9e781822b0becfe65967932bc8f9187cdcaa77b53022d936f40db978404a23ec60cf4d56e3cb8c5ce8f07dd578f0de192d4197787b6786c71824a0ca0c055631478f0f35e558787a9b6acbcb03e7633d8fa6)).1
private def s23 : State := .scan 2562890625 4805173321 31 3
private def z23 : Certificate := (decode 4096 (inflate 146 0x6c74642a45f1e1fa61b160f425855583e8214de9db3af0bd73af1e01e0c5020c6782ab45edd4180c193c880c51f2e74d9a3707a733e5ee1b3001870760a3e04bbd518d9e7879b1e22ac0cbbc3d505606dac631e9be5e587830f693e43ced5c8f6ea6d8c7bf20f078f781ab01edd41c424b4188bb72f178d59d66031e9651aedc02b0628c3030e0ecf871657cec1819e02cc301818d41552b0be76303d536d52b1e57b00)).1
private def s24 : State := .power 6561 9841 5 8 3
private def z24 : Certificate := (decode 4096 (inflate 145 0x1eb00183c7a5587a02ad3b99ac00f41ea8c0c6a7c5c62879dab04ef733a327910a0418cf05568bdba9e1e0623510b92018d415530c7abd979819e1861c1f4f8e40d9a267bf9165c63d756f55a77335803c0d700f4bccf7730f09139bc38d5b292062620c9645c303782b8a94608e00ee01ea22b326f5be410aecf5d8c0ce9ec84fba6ab68de1c1a78c60986d597a468e18ab8c79dad8787a02acc71581ebb1be98d6bb)).1
private def s25 : State := .power 6561 9841 5 2 3
private def z25 : Certificate := (decode 4096 (inflate 243 0x8df8cf0dc7627b36f00c02e15e0c03c3c86b050e8f880c7018836de1781f752d5ba9977dd51e7883428601800472555431818000085301813a0019e8b0966a3e94009ed6e4136634c2673883c700d0a0046e315d1856a72ac583fdba875fd155ad7cbbc5c2bc8900f5e1bd14186e9e88c15763f3b198cafd2b2ed663c3033caa62b5318780c1853e57748941a6528cec74c12595dec3130b176e833b9cadd0f7879bea02c4bc2f31313004f6b7209b31a61339c41e380685003195f6507ecc0f079e006c741e8b6678cd87878f740b83023c3db01e728cec74c12595dec3130b176e9000c54822600878180c3d8157e6a801fbb986fa552ac2797781bc3c1b67c00acaf5d8c5eeea6ae5ccc3f18d2cd6bb)).1
private def s26 : State := .power 6561 9841 5 2 3
private def z26 : Certificate := (decode 4096 (inflate 1 0x1f)).1
private def s27 : State := .scan 6020209575 11988070016 457 2
private def z27 : Certificate := (decode 4096 (inflate 104 0x86b03bf5db456e551099572f26788c1612ae4dd28c0c0efd76d15b95442655cbc99e230584ac26518f54ae6927ac63e2f561ec8611d0980020d0695566153f9d060df2eb20000d76b441ed6c6c7410b159c941ae2c3f959237189a44e1737972029f2b18a1e88b0c6981875055801875061b6f8b08)).1
private def s28 : State := .scan 7157886975 14235833144 373 2
private def z28 : Certificate := (decode 4096 (inflate 85 0x10fddf7a3776b441ed71c1bc4672b0cfb03cf31e367fdd92064d2274188c1613429998e494ef7cb62906834a8029e9dc263b0fd4983a1300c6ae2619af4264b308671b3fee18187a7055642b8d9ff70c3a3640c01aef300c07a76ab8c4b34d08)).1
private def s29 : State := .scan 7157886975 14235833144 313 2
private def z29 : Certificate := (decode 4096 (inflate 105 0x1b79e4624127b8c1e9e06bb73c190d8986248300c062307aa2ce56e2f7b9850118b747a494ef7cb62906834aab30a9fcea191901c1831181e957f481e200e0dd49e4624127b8c1e9e06bb73c190d8986248300c06297fa2cb9e8f5c0055edd1e9253bdf2d8a41a0d2aacc2a7f3a863051aea81ce563bf)).1
private def s30 : State := .scan 7157886975 14235833144 241 2
private def z30 : Certificate := (decode 4096 (inflate 104 0x9d7b1071083b025260b0cbe08572a3fd7723958c24759c941ae37d8a43fd99d898320c61c049a12c80fe47d52b9a49eb18f8bd5acb18034ea360c901857b352e3de8f85834364759c941ae37d8a43fd99d89c626e559a9583b520300031de8dddad107b5b1a9fe39d7b1063d90cd4b257a3b7cab04)).1
private def s31 : State := .scan 7442306325 14797773926 347 2
private def z31 : Certificate := (decode 4096 (inflate 77 0x10d938c21fbbef46eed68a849a12ac01c1ba93c8c4824f7183d3c0d1b1ec0abe838301be185834364759de422879d956d26151f501b19640180f6930a8fab1d04306946118903051f2ecfe14187a9dac2640c7a96f4d08)).1
private def s32 : State := .scan 7442306325 14797773926 307 2
private def z32 : Certificate := (decode 4096 (inflate 92 0xbdf9e63c6cffbb240c9a44ef33886cd8c16e9bc03f47f4fbba2b07b679e63c6cffbb240c9a44ef33886cd8c120b3c1672bd67bdcc28083e422149956d26151f54ae6927ac63e2f5600af7f4fae27cfa93c8c4824f7183d3c0d76e78321b139bc866a5634d483f2f)).1
private def s33 : State := .scan 7442306325 14797773926 223 2
private def z33 : Certificate := (decode 4096 (inflate 104 0x83d0d0718184e800c6b1c10d4cfa3b1b1b1983dad8d4ff1cebd8838841d812931e9abe7847d1f1b31e367fdd92064d227799c4366c60b741e86833d40e72ab535b68d4cefd76d15b95442655c85cb63ba88550bfd39772fdba860c77a3776b441ed6c6a7f8e75ec4181bff449caacd56d01806c704)).1
private def s34 : State := .scan 7726725675 15359714708 337 2
private def z34 : Certificate := (decode 4096 (inflate 72 0xccf9be185834364759c95055539585700157b747a494ef7cb62906064debe8087eefbd1b0f51212ac96dba3d24a77be5a3147c235ba885c569b850658e08609078240c782c96610c9bc021e07552ac7b08)).1
private def s35 : State := .scan 7726725675 15359714708 283 2
private def z35 : Certificate := (decode 4096 (inflate 75 0x6efbd1bbb5a20f6b6353fc73af620c0d72fd1a0beee8ecafcdf0c2c1a1b23ace4a0d71bec50dffa3f27dddafc5fd7cf31e367fdd92064d227799c07a8b397a8fdba8600063adf4f077ebb68adcaa20de81ce58fca)).1
private def s36 : State := .scan 7726725675 15359714708 211 2
private def z36 : Certificate := (decode 4096 (inflate 114 0x286838c0c27400630f4ab042bbb1febb0000e2f56b2c600d3a8d83241d000300cf4484ab9636dae00c31abac53e57748941a6528cec74c12595c8182ea9caac007f6ea022606d66d26151f54ae6927ac63e2f56b2c600d3a8d83062ea82ce556f2b6803cf31e367fdd92064d227799c4366c60b741cc2bd807e8b097a3b7cab04)).1
private def s37 : State := .scan 8579983725 17045537054 307 2
private def z37 : Certificate := (decode 4096 (inflate 79 0x625260ee6efbd1bb3c9a1315d5f4b2110a4cab6930a8fa83d2684ac18003fe982af6e8f4929def8633e43082b000c706b7eef74069bc0a1060ccc8e0dd49e6f2088087eeeae314f4460aac96dba3c06ffced596e0352d1ffc)).1
private def s38 : State := .scan 8579983725 17045537054 241 2
private def z38 : Certificate := (decode 4096 (inflate 89 0x110a4cab6930a8faa573493d631f17ab59630069d46c18301baaa4d39782fdba808981a752db4f5279189049ee307a781aedcfa0c0e72ab525b757d2c8442932ada4c2a3ea95cd24f5830f3a6a5c13d1e5260ee6efbd1bbb475828de9ce5dc3f6ee74fb04)).1
private def s39 : State := .scan 9148822425 18169418618 283 2
private def z39 : Certificate := (decode 4096 (inflate 68 0xf47cfa93c8c4824f71ad49b1133aa42b33e6f8301861ea2c25590a8375be9288fcc86f4484ca4190dc5fd7cec3ffc2561f3ea1bff860ccc8e0d8aa03d6088087d461b8c2c0c24e60bd15b1904)).1
private def s40 : State := .scan 9148822425 18169418618 223 2
private def z40 : Certificate := (decode 4096 (inflate 87 0x75279189049ee307a781aedcf064362618920c03162c230dab02fd1a0beee98b0e5b69ea4f2312093dc60f4f035db9e0c86c4e6f219a958d3529a0c291abe96422149956d26151f54ac0d419cab1474a0c6a61599f37c30b0686c8c7b35627101bbf)).1
private def s41 : State := .scan 10002080475 19855240964 271 2
private def z41 : Certificate := (decode 4096 (inflate 75 0xc36bbefaf9e62188d716be58ee983b9bbd20051f00afa1bd1f3ea4f37f082c03001c891ff4c157b74780c7a84ab21506eb756453790c135b33e96422018b3c1561f38618f4d044074a563037c390061be1be5f04)).1
private def s42 : State := .scan 10570919175 20979122528 241 2
private def z42 : Certificate := (decode 4096 (inflate 79 0x45f4706eb7d3c1dfb3c9b1050b6c6f69e8f9f50c2bd97420ac03b10069907ae7b70b1786c3c7b2f846bb4706eb7d1bd0384c74070c8375a868f97c135ac083d73db85ad788180018573dacf971580063835bffcb0ae03cdf08)).1
private def s43 : State := .scan 47403225 93656797 241 3
private def z43 : Certificate := (decode 4096 (inflate 137 0x608980fba60ee5440d6180420b1dd30772a23d2ac20c2803052357d2c84426ffcd445c61be034dcab044303247fd303057b0430a02750c63c0d60038637a02ab03aaa4cb0c6b032d7f91ff4c0de934a5817f91ff7a36401800312930478f53b8a801828781ca5edbfd4030034c83d72a10556018019360a1e06ab8346ec7ae0f51161328b8c00d4188ac24e3780ab0607a9dc74063d5e959eb04)).1
private def s44 : State := .scan 47403225 93656797 181 3
private def z44 : Certificate := (decode 4096 (inflate 156 0xc4521feccec4c199c30a006018030de230957a26db89007bb240c9a44ef33886cd8c16e83d0d07181801ac73537b7ddcc0d4983a1300c6aeb14f95dd22506994a33b1d304965630b0cba6a581bd1e38397ecb8c12c004b663c6cffbb240c9a44ef33886cd8c16e83d0d060ca0aaa0b3958abf221fe2c7c000c86e2febe798f1b3feec9032691385ffe073955992db5cd4c2b33e6f86160d0d91d6697353a87ddd1d89afe5c588b8c0cf5e564481bbf)).1
private def s45 : State := .scan 47403225 93656797 127 3
private def z45 : Certificate := (decode 4096 (inflate 156 0x1830579341ba3c1ae0180783729837452e3f77474c1250350606ae4cdb72830b5b1a9fe39d7b1075a9330c3f910c44ef33886cd8c16e0c3d61056143fd7724035dad107b5b1a9fe39d00c3d3b84adc0f4a30182410b8dddad107b5b1a9fe30303ebe5e7bd1e0e3093dc60f4f035db9e0c86c4c3124b0956bee7e2440623f9342568df6ea7b92f146b806f1f1e03e701f6acb919528637806783180d827ea22c93edd41c186e806f624fd3b55c186fca)).1
private def s46 : State := .scan 3731076675 7422987572 397 2
private def z46 : Certificate := (decode 4096 (inflate 106 0x2313def46eed6883dad8d4ff18183d3b9cab2dd0d87ea4c1d0980635758a7caee9128337a032684c761fa9307426018d5d629f2bba0c57b00af9834a308c4824f7183d3c0d7692dca105683c624127b8c1e9e06bb3057b00846b80d77980635758ffc9960c08acce5606a0c0d5800060f4aa581e9be1d08)).1
private def s47 : State := .scan 3731076675 7422987572 331 2
private def z47 : Certificate := (decode 4096 (inflate 114 0x7a9307426018d5d629f2bba44a0d32946763a6092caef6189858a2c060030eb5099caed5f9196cc78d9ff7648193489de6710d9b182dd07a1a0e30309d002451a03c061339561ae9538007d3c1dfaeda2b72a884cab90b96c77510aa10f65ffa70f12eff0c2c1a1b23ace4a0d71bec521feccec4e83269cb017edd41c18fb04)).1
private def s48 : State := .scan 3731076675 7422987572 277 2
private def z48 : Certificate := (decode 4096 (inflate 127 0xc31f17ab59630069d46c1920e80023a188f7767800a15dc1819e9c1672ac68db61956835c6fb1487fb33b1306670c280180627b3f06006997f005b23b0fb3c9a72fe0fe446165980635758a7caee912834ca519d8e9824b2bbd8626162edd20010c31b5605089a95dbb52efd76d15b95442655c85cb63ba88550a210c0601a2f0ddad341830c64226a87e20300fca)).1
private def s49 : State := .scan 5292922725 10459664306 103 2
private def z49 : Certificate := (decode 4096 (inflate 122 0x23524a77be5b148341a5559854fe750c8c80e0c188c01bda60a103266c0a04dcab089a9d4beee679e5c10b85703d1f3c55001830e8d7cfabf5d8f0f6c171c36d7f6acc2e7e0c00d30303788c259d55063dd011c9971f81b8b3c25f5550666fd7e1ac60ef50832ec87878180331f536346e0cc1e7411011901d4d8d1b3d4167e00caef556008952d7bfc)).1
private def s50 : State := .scan 5813538075 11471889884 97 2
private def z50 : Certificate := (decode 4096 (inflate 119 0x59757d2c8442932ada4c2a3ea95cd24ec14f44672ce1fb753d2c8847691abe96422149956d26003060f65f5f70712ea8018af21b6bfb566173f066c1835ec4066952c3d2ad5378403053caa5c27dba9b60429bcaa558c79878cdfafc2cf97d90197e63a321b6bfb007f764066c645f1e18c6f964d9980313f0301e76b00c453a258318f65f04)).1
private def s51 : State := .scan 6334153425 12484115462 97 2
private def z51 : Certificate := (decode 4096 (inflate 107 0x43633cbee983b951035865d082b86e8e7a72d56e3c3f4c37b7069c00cf50384abc2f918e30f4c6fd90dd01228d59d5669bc20066de1e5fbb50db5fdab38c8218b6400636719f02366cadd13065c8ac6f00306f898d10f0f1148e30062eaa2ab030f363a0ec51607c84ac0c78b82451a0f4ed9f2b1e96fe504)).1
private def s52 : State := .scan 86769225 168704263 97 3
private def z52 : Certificate := (decode 4096 (inflate 144 0x90683210b18af6085d6faec62874f725efcc3c66e2e3140e020aaf37b75010c915bc0d619715c6eee66b800770958c0cf05660053dc97bf331c60a050602abb737954ab1ba0dab2f2b00061a0c84f9d5055cafcec1894862814188ac1828d7540d670760432456f030dd5505563780030d0429861ea2acc0067479e2eb11564f5bd015630186d52caf31c58b601a163788b0eceab1ba023631af2b6bcb3001bcdf02)).1
private def s53 : State := .scan 86769225 168704263 71 3
private def z53 : Certificate := (decode 4096 (inflate 139 0xf218c361ce031675837dbb4c9218fd61837c10be8f7730e7b0789d8b1e3d9715acb7085cde42608548a34036acbe1e068b8c57b00300cdb7cab218c3db33f405561e01803cb6b30af65c94a964217820603e085947bba62039eda6291c63aabc5068e9822a3d8718235a630587a30433000c72b8548be2cf821cb640ca0673cac603aaa0abc0fb769806d6490c60f976bb2cc7552b0f6d582260fb0e)).1
private def s54 : State := .scan 86769225 168704263 53 3
private def z54 : Certificate := (decode 4096 (inflate 129 0x11201ebc37a2830dd00cf8b6c19e552b3ae8e039b99e03f855e5c183c1bd30f0609100e7018ad2ccbedd4070c63ce7954a6153636f1455285303b20c37c84c12c003006f039f805d4b3e5590ceee66b8c3d0da7caee912834ca519d8e9824b2bbd8626162edd20018a9044c010f034ac0770cf30221158c56a733955be0fedd4f9fa02b11f9d8797e60bea02b21f9d8fb00)).1
private def s55 : State := .scan 4276295775 8502938912 367 2
private def z55 : Certificate := (decode 4096 (inflate 81 0x608ac42932ada4c2a3ea95cd24f5837cbabe8087eefbd1bbb5a31d5f2c0c24e60306de79189049ee307a79ea7709565ba1b0fd4983a1300c00182bd975900603da4c2a3ea3d499592d895de487aa2ac24e60e8033fd299952d7bfc)).1
private def s56 : State := .scan 4276295775 8502938912 307 2
private def z56 : Certificate := (decode 4096 (inflate 86 0xc1f4f077ebb68adcaa2132ae42e5b1dd4429863d817e8b817a3c4f77de8dddad107b5b1a9fe39d7b3f7fa3ba7ddd290c5bf77de8dddad107b5b1a9e00618f7f4714fbba3ac0b4f5279189049ee307a781aedcf064362618dfcd575c48b8c0c3bf)).1
private def s57 : State := .scan 4276295775 8502938912 271 2
private def z57 : Certificate := (decode 4096 (inflate 93 0x6bbf363776b441ed6c6a7f8e75ec41c420ec094ea217820c6a69c07a242672ac2dd2b5260e84c031abac53e57748941a6528cec74c12595dec3130b14580c0061c6b8b089a9606f47ef46eed6883dad8d4ff1cebd8838841d8129d442f055084ce5569ab680c038e)).1
private def s58 : State := .scan 5103965925 10097239958 151 2
private def z58 : Certificate := (decode 4096 (inflate 94 0x2555b964423b48d5f4b2110a48c6f95f7354831f6acc2e7e0c00d320f5cf6b01861ea2c25db55060c38fc0f4652260cde420aecbb368bd7e1ac6d40d4180c255e67c8cb001c3f4c362c06004fcdf2eb2626a6c68dc1b9f50f1002250b854666f218b42a0e6f8723e0504)).1
private def s59 : State := .scan 5931636075 11691541004 97 2
private def z59 : Certificate := (decode 4096 (inflate 113 0xc96566173f060069907ae7b70b17033d6be564dd1c7a5e57eab51c7e07a328c15ecbe10645faee20c01bc055ee7cbbc2291c63c455ea7cb801bdb16787b93d9fc8de03265711f232a9218cf5035f07dba98a4c96830366b820fd14c688799a4047264f58220c3c78d8c5e286f9720c78788a4718f3b59b1d06075533e1d04)).1
private def s60 : State := .scan 137945025 265716841 67 3
private def z60 : Certificate := (decode 4096 (inflate 127 0x18010fa4c96e00ce8c10b8df5d8c518f00f66906de1e5fbb55082ae97e761e522d90c910637e6eb5302355418467fcac6033ee63c03a7a06c1a658cb28cc081e02ab885416679736f0b17fb2eb220f5821a6d52dc130700ac96505575a558c51f468fc70060c9bc84cc0061dfc03ce2b180cebcc0d2cac0c18df130cf3cba958f781ab0f1303d2de02cc07958df0e)).1
private def s61 : State := .scan 137945025 265716841 59 3
private def z61 : Certificate := (decode 4096 (inflate 156 0x1c6ab30b9f8f642572dd1e2d0db5fdab30b61cde05042bb4eccc063673cb6bfb48ea1f870d28612731d5061a08537a0ab08c8c22140de6ba52f67ac10ccf173a3c799a41b78f732e3c666f21b218e8e06c842fb3380c5424ce8aa98f34836f0f2fdda0f61a6661e741101523c5b21922b7818635e82baaf0814664d873d89831eb0438da980cfb98f00e9ee4bdd7b212b523c6317540d56314f3cd817e6f638c12987d6958de000de02ccff2ac3e55)).1
private def s62 : State := .scan 137945025 265716841 47 3
private def z62 : Certificate := (decode 4096 (inflate 109 0x3173af2191d917c787e986c587b21821749eee61e73cb6bfb56616c3ad499761f6ed300dac9218e2f14e8d90319692832b53260af60080679579d042daf9d8c1479e0628c8d51ba6ab505b4f11df0d62455a82b26ab368850339e563007f7043ddaad90c915be7ade80c15f54ae45764419c02ae0cde80f88634b)).1
private def s63 : State := .scan 137945025 265716841 37 3
private def z63 : Certificate := (decode 4096 (inflate 167 0x5c6cf8d45f2d7f00d32a206921826cc093c3e93b60c54f16060042e418d30d7a133956896db60aec9fa5908852655b498547d52b9a49eb1163d40e72ab225b7348377f28ba9f5d835c28307c19bcae31d2b90009971f800f87410b42f7730e7b0cf2dafed23959be4304376cbc70becfe4635e932c29febf0b079d04d6c9cc779884577e808c80c00c33d40e7e0f37c20acc777335ce8c85ed83153c5818010b90634c10c8c8627400ae3d66a577f3fd761ed99fa22b81f9d8fa55)).1
private def s64 : State := .scan 13733977275 27451508864 1899 1
private def z64 : Certificate := (decode 4096 (inflate 113 0x15900453132301c41871b01d8a672731e1e170d8b0180c00180006128400628400897b7132383c9c611696c29812d901850000604e807069380c00c6ae98500600643581139c00e171ebb8023a18e780c010f01c4000c08eca10132925c4012201832ca0691f8c014903000070b83b0215d501fc5800018a3e11359acd66b35)).1
private def s65 : State := .scan 188136675 370966336 127 2
private def z65 : Certificate := (decode 4096 (inflate 117 0x7465fbb41ec301d02e75e66c0fcc1eb8d9e79e9c995cc7c88c21f3d9ffde333418a7a23267a554c018b4c523932a461cdf21821f36437401824b70bcc4187d7b218c3c3cd8b781f7301b030d4b8216062e7e63c2c0780f01d7b043033c3dc9c0bc0798c407958c015ecbcb28031c5c628781acc071718af600594607b0d67581e57b04)).1
private def s66 : State := .scan 188136675 370966336 89 2
private def z66 : Certificate := (decode 4096 (inflate 134 0x7d6fa783bf5db456e551099573fd395794ef087e60f5c6cf3c0f00e9e79b0367600f078797e61b3c1e075e079e2e74783eea8788c1710bda51818d1b8373c31a985667cd3ab118dab5f2b16ecc7973af33607e60f5c6cf3c0f00e9e79b0367600f078797e61b3c1e3d97420ae6ba3ca662c68dc1b9e18d4c2b3306b0cbe10f2a937a3579886bf1bd8cb5fe460f87420bacfd501dab02)).1
private def s67 : State := .scan 8547506775 16820394656 73 2
private def z67 : Certificate := (decode 4096 (inflate 116 0xe87c30b0686c8eb392835c6fb1487fb33b13ad41672ab015b478f0033d4ba2fd503334808e4cb8fc0a33aa12bc4fb750286b856956f1bc230f0f3d11e0198fa9b1a370667ff0f5b201dbc0d6181222a4ded6442c3023c6c86006cd20dbc3cbf7958c1e5578a2e0618e0158c08f54158de07861e2e1418f61c830f066bcc03795ae504)).1
private def s68 : State := .scan 218645325 429539968 83 2
private def z68 : Certificate := (decode 4096 (inflate 121 0x685f67f32c884741831be420dbb285496e179886bf1ac6c6410bc8fd50f0c6de079e1e2e7e63c2c0780f01d3cf7932b00ef730af3371783c4ec58f01f16086fb5378799b03af0f0f3d11e2eabc078f61d0433da8617e6f00edf3d9fd8e086bb5378300f1e0623d2bab03cab64300f336075e1e1e6cf979635806b9158c06018a3e00595e079eb04)).1
private def s69 : State := .scan 218645325 429539968 61 2
private def z69 : Certificate := (decode 4096 (inflate 131 0x3c3132ae42e5b1dd442a8510860300d1786ed69a0cb74324e3089c6ecbac8b81a14039c01a6800cb476517cfd4d5cc3f776883c0fbf30f443c3c1e5c2e07ba0dbc3c78b85cebc780f078f079b1d017183d3c0d76928de073955912da18e7863530accf9be185065424d095b03f2f9b03f307ae3679e078074f3cd81b3b00783c3cbf30d9e0f03af03d9b2ad7cac5b7dac5cff2)).1
private def s70 : State := .scan 11232267975 22033447904 67 2
private def z70 : Certificate := (decode 4096 (inflate 119 0x4ae250b85703d1f38d72a105635d1f1e00619ea06feaa98c30f74047265c7e04cc60c6a5c20ebb20f0300d9085c4862eaa2ab10f9701dc2575607c10ef6a6033c02e7479e07ae3f20f030c7554155aaf6ea0e180c9645e0ec782ac97e7631dd500f3ed07b62cf033d60858b6433826f97199e165d61ea76b30019d1e7bd3201bcab18bbcab04)).1
private def s71 : State := .power 5084775 9762272 53 2 2
private def z71 : Certificate := (decode 4096 (inflate 109 0xf031d4f7aac2be5dee808e4cb8fc0dc75e10cca9060f7a21e1e2291c99686c32f821b36406d6490c71718a06bd055807dba98f2725efccd998e2f1437c3a0867b51e29c03b84ac617a82296cdb08e00ee006df96d3ebb180cdbd6000b9d1e7b6ac08ad48f1e38cc336f1e01e3cb9162d9378026d807a558de8aab)).1
private def s72 : State := .scan 5084775 9762272 61 3
private def z72 : Certificate := (decode 4096 (inflate 177 0x1894c3e9325061ebc4cb7bd0e3f1c01dc07b2e2ea7d77249f236bcc31eaf65e66baaf1e01ecd20dbc3cbf35608a5a3b7ac079700f336075e1e37e5773bb99ae173af3020367879e16082265f6b170a3c1f755e3c03dbc33030798179b0f8a660f580f7a6433dd58de7b6f11e0c3c5ceea8079b1d7b212e27d76374f0f0798179b00f2ea9dabd1edd47830f173bac45563030b9d7b5e5983e1dae678f0f173baa05d53b5d0fcec3cf7b7a02ac604dcb29e80ab1bc3c18b85cebdc033032eb1bc0562e147958df0e)).1
private def s73 : State := .scan 5084775 9762272 47 3
private def z73 : Certificate := (decode 4096 (inflate 126 0x1ee8f3c6fbebe798f1b3feec903268c147c0a6a5f63bed64fd2a9717cec61bcc0c317781d787879b1d0762c78027e6f81410ae03a39bc02e7479e07ae3f2419835e82bea941894c3e9325063d6085e2faec629ec31e01e3c3db05de1e1ebaa8aac17b751e030183279101bd115a4f6ea60060c9e01b1c5940a7b0c79af2ae20cf2a96519815531d667a9daac6fa6)).1
private def s74 : State := .scan 4886468775 9391305664 43 3
private def z74 : Certificate := (decode 4096 (inflate 123 0x186e8f1e4f3312847c1199c40f1e0612b8548be3c3f48186f11933d2ab0c95490c7ebcab0dab2f82242a5939645e0f130c0f65daecb306f8583d9ea4ccdc88dd3caa6ae5c02bd2b18fb165d6490c7171bc060aac37b753c314664d873d89831eb0438daa5b8261fca1fff56baa06ab031e18d1098832581ea22ada7918a8057a59e9ab1e2838358cdf02)).1
private def s75 : State := .power 164025 305071 31 1 3
private def z75 : Certificate := (decode 4096 (inflate 198 0x787973a0c00c69b9794f478ed2000c143d156e0f7bcf3d7e1ac60e2d61fe15ce747d04ae1522f8f0fd2061bc464cb09b48be3c38a3053df891cf67ff7d056a0b15987c664de9daae46180307a233fad7e146f731b0cf4b01f9d8d6fa55330f29b6f002211d0c474c1130041ed6c09000ebac38d00508fe93425682bb68f3bf5db456e551099572172d8eea215428843018068bc376b106f40613395f9bf2e0faf2b41edd4f0f215428843018068bc376b4d065ba19271844e3765d645c0d0a01ce00d3400659bd4584ce556963fb753e7e553772ef319b3daeaf5d8f954ab)).1
private def s76 : State := .scan 10201862925 19974218654 61 2
private def z76 : Certificate := (decode 4096 (inflate 113 0x789971f81e8ca37a770968d5418f173f31e07b9ffde33cbad49999550031b39e5b5c5ac30e821d364315e1ed82ef0f0f362de01fc664de93302aa3c86032591783c4c314b821d6d4c08e4a61f49929ea0ab85f9d8c0675e60406cf0f3c0f6dea22ae9b0f0c6f130cf3cb80799b3d40d6061400c183fb2b1bc01372a9987b2e)).1
private def s77 : State := .scan 260963775 510078712 61 2
private def z77 : Certificate := (decode 4096 (inflate 123 0x4922762c7801bd055631f2e37e61e336075e3dd02e0b98f0f6c171f9203265711dee63f2725efcc3c66c0ebc7ba05cf1182ab1dedd4300d9e1e781ef4506a04dcab641bbb99ae33cb80799b03af0f0f3d11e6bd0565529e1e4c31e01e3c3db05de7aa2bb2f08307dd578f00f66a88b307dd578f01ec38c2bcc083e005637dd507a62b06d9e7a56378f7ca)).1
private def s78 : State := .scan 6068925 11592698 59 3
private def z78 : Certificate := (decode 4096 (inflate 96 0x18a31e2e173af3020367c84b61f5d8186e8f1e1e2e7759dad07e76ce301873787165197e61b3e1c58783d531723345e5ac39bc090d1018e019f004c61878f170b9d798e2c1bc3db379f1537e41e58d1e0c7aa6fe463619e1e6cf8026fc83d2a9587b5e9fbcdaa5975335dfd1)).1
private def s79 : State := .scan 6068925 11592698 47 3
private def z79 : Certificate := (decode 4096 (inflate 167 0x1d3030ecfe6c255821799faa0c48adf3d9ffdd83ce8215d07663c3cfb41ed8b3c3dc9c15060305563bdba83baa01e7da0f6c59e1e7ac10f36a8d55061a08537a0abf1f9d8c61eb01e5c03ccd81d7aeaa22ad66f731c762d9367c853003064f2b4ab180cdbd608020e82b30db65d544558c5c11c94c3e93251ec10b45f5d8c53d603cb80799b03af0f5455b8fcec0c31b0d9f731e01d3c3d909613ebb9253a84d597ac6cc1879b1d0e9ec31e07b2147ddec698019e9563781aac634b)).1
private def s80 : State := .scan 275726025 525637333 47 3
private def z80 : Certificate := (decode 4096 (inflate 101 0x18d88327910a00326f2e2c17d77108d55060c146baa88d4a51850d18895b3786cb54318f4466061e28c8545b26dea23629418d20de76d0a51821e03b3aafae5630472ae31e71c2d50d878f61c86034dcad4b2ca3032ef0f1e6bcab958dd54ab18a3c7a554f2a9560606bac62bd5e958f3fb)).1
private def s81 : State := .scan 7053075 13423124 47 3
private def z81 : Certificate := (decode 4096 (inflate 144 0x1c9400c39eda4628755788d7978c44ad90c911ea8accbc2f0f173baa01e6c75ebaa88b91f9d8197e61b3ee63c0f4ed5623c8e906f3b6618d9e1e0f580f6d58123c029e55330f6d581158c7698d4f93d3b645e11aef0f6cf0d60979a2d41977878f0f1c02ae5630e8965187973aa9561ead2cc0c3173af2fdbd56065de1ea82b030f52ca31eb7c2b18030c7552b06f7c2ca3c7ae367c010cf36aa6dbcaa561edb7f2)).1
private def s82 : State := .scan 164025 305071 41 4
private def z82 : Certificate := (decode 4096 (inflate 159 0xdbd071e954aee1a944e7b3ffbc679750932f13edd4c44b592431faeb50556bbdba9b605f9bc0f3c3c5cfcc781e18737804111b4733af3020367879e07bd11ea8aab05e469d2987d88cf4555acf2e3743a7b0c78078f0f6c3e51793ebb0f00c060c9e0f65e98018322c3788acc063d779551e66dfa3daa981baac663e59b051e0385c547b02407606f015830daabd8016500306350554ab00a35d4b36a958c6063d379561e80acc3c006f2acf4cd752cc3d63)).1
private def s83 : State := .scan 164025 305071 29 4
private def z83 : Certificate := (decode 4096 (inflate 221 0x33c0dd66c15e063a2c1a3c4c1e0d7033e0056019e06eaa55830f4de9dab1bd9b00af2280c03490c136603050f1182ac46f4a0180e210c0601a2f0ddad34196e8649c6113a849b104e3fb763f284641ed6c6a7f8e75ec41c420ec094ea217820c6a69c00a1e762a0cc77e8ac287faeeb20f3fc0a0875d905dea5967b8214c15ec010c0c0cbb700ac663c51e06f481ae45b37ea8fe552b33d763033aa998cf0c0623006f6982840c99b02291c8ed22a7659d00f09243018265a08550018008b4298113004f71d5f9a9949f660f53e211da46afa5908852655b49856a0b883ede11e3c3dc7af310d7e37b1969bc20b24f77339fb0047b54b34b)).1
private def s84 : State := .scan 164025 305071 19 4
private def z84 : Certificate := (decode 4096 (inflate 142 0x781b63a19e10f07831fe5f5d8f6426ab30ceeabc7818180c361d415693c8c3186c3ad32294608783c7b0e304571870b37246e860606d80f060a1f3ac780c155a71b69edbcf06301d02e14642aa206921826cc060a1e03267797f230a9398e0d1487fb33b1306670c280180627b3f06006997f005b23b0f0303cabfa3da3df6b27ec02085b67bb9861bd14186e806f625e03c8958e0872d90c1fb0041ea8fa55)).1
private def s85 : State := .scan 2169230625 4250259013 127 3
private def z85 : Certificate := (decode 4096 (inflate 96 0x91d6e59eb8d5c3e5042b84e8f36917c7871467c0a08608548be3c318a1e03e2c20331f536f5156018ba46a8303564503cabebd90319686796d7161baabc5239ecfc0c015ecbb5b27e418fe5a83795b7880a7c5e2863e521a0d0d6358d00de81ac31a186f2a95967560c0df21)).1
private def s86 : State := .scan 2169230625 4250259013 97 3
private def z86 : Certificate := (decode 4096 (inflate 112 0x6f061860170a0c311818df0f81f775a26f0037afd760391caccf035f37dba86c271dbd4455b969506995230e6f8245801a11bced60038631aceb08e52e110f860f259464672cf53b65d5407f9967f9db55fbc66698c2b0ae8f1301fc7871460af6c873a3862e9956019e8aab85803ec3d81202b94bd730c7b082c7200fc5)).1
private def s87 : State := .scan 3448625625 6694350091 67 3
private def z87 : Certificate := (decode 4096 (inflate 138 0x32ef0f41e61f9964423b480f4064cbe2fb750d0db5fdab30b9f832ca3784b3aaa18948c031698a47265489f57a4cc8aa8632d25b8030c7ca4043e7ac39bc08ad7618fecad0737c860867461e0c16886dafed5985cfc181ec412694603045617d9fc8c0df218215d47478e003419085e0a9704d6c8807101bc4664cf2a9583dbd82ac33f1918442810633c155993185e8b7c587c301e5bf916dab02)).1
private def s88 : State := .scan 4703416875 9345958336 313 2
private def z88 : Certificate := (decode 4096 (inflate 75 0x1820dd6fa783bf5db43d66a61404ea5b69ea4f2312093dc66e55af9580063835bf77de3d41612b0ae002af6e8f4929def3d42665a7f8301863dfe20e0c06e1441863d2ac110d3a00760606781c74c29e552b37f04)).1
private def s89 : State := .scan 4703416875 9345958336 271 2
private def z89 : Certificate := (decode 4096 (inflate 78 0xc060abdba3d24a77be5b148341a5559854fe750c8c80c18f5fd31b89f3ea4f2312093dc60f4f035db9e0c86c4e6f219a958d3521877377de8dddad107b5b1b193579712675485667cdf0c2c1a1b2391c34c3809cb0cfb2f)).1
private def s90 : State := .scan 4703416875 9345958336 211 2
private def z90 : Certificate := (decode 4096 (inflate 99 0xe0f4f95dd22506994a33b1d30496577b0c4c2c5dba4003152089800cf0184ce55a61b68033feec90326913bcce21b36305ba0f4341c60613a0048a35b8d4c4031181819e0b099caaddd6dae00e0fe0efd76d15b95442655c85cb63ba88550a210c0601a2e3d2ac226ae5e25641bbf)).1
private def s91 : State := .scan 5466133125 10821635968 157 2
private def z91 : Certificate := (decode 4096 (inflate 95 0x6381e8f9f5279181bc9b1040b6c1aac0ccb5fe47fd3055edd1e920c1bd0182e20bb7871c9fed5985cfc1801a641eb9ed61f2a10aaa901801c3f4c37b7069c00cf50384abc2ef78b0038fc0dc00c7bfc3043633cbc3c41863d814123f27305624407a2aae472ba0acf9504)).1
private def s92 : State := .scan 7754281875 15248668864 73 2
private def z92 : Certificate := (decode 4096 (inflate 122 0x61318375be9e0efd76d14b9a9f43eee63a0501161bc457c5f6ea60311ebc87a76b14fb753018d10f334808e4cb8ec780fe0a34a85c96e00c37cb9e152633c0f7a21e669011c99520186755499641f6ea02456f86ff95681bc2f0192c8bc1e273790975bebb1801b34836f0f2fd191ecb8b1ac035c8ac60300c51f002caf03c3171b7954ac0db6fe504)).1
private def s93 : State := .scan 8516998125 16724346496 73 2
private def z93 : Certificate := (decode 4096 (inflate 110 0x217e1ac6d77d10b0c86108aa91e219e5b59be08f8a930031698a4718037f1186f0814f66906de1e5fbb50d630053d1182bba9403b84ae15229bd916faa300f336075e1e1e7a23c4f91b8082b1a94308850339197ac10be5f5d8dd000c9645e0ec14f51556300366906de1ef4d60188f75cac60300dd54ab1ba3cab04)).1
private def s94 : State := .scan 127119375 245946272 73 3
private def z94 : Certificate := (decode 4096 (inflate 148 0xa3c074992dc2f34bb220ecc0087d264b709f6020af6bc20578f00f66906de1e5f98ebd754155caf6ea0518308850338cf2ac11cb660cbbc78074f725efcc3cbaa8aab8800ee006a0d1158de000c340317540d56300366af858a0acc3dbf2b0f00d17c9b0e7adea22ae0d29878631daea1356045940032791018af65f0f86032c30e8b58cb28141ce3e498679e5c16341831ea56378f6bcac86b3caa567aa6182bd333d4df02)).1
private def s95 : State := .scan 127119375 245946272 59 3
private def z95 : Certificate := (decode 4096 (inflate 141 0x18c34da59ebcab00cf0182ae93edd4341e2762c7d4d8c1e88c15761f6ed300dac9218e2f14e8d90319692832b53260af60080679579d042daf9d8de1e0324127b8c1e9e06bb73c190d8986248300c58a0d6c92c40073331c5f2d7f00d32a23d974226a5f5bd99ded52b0f2c54b3eafd76337a980313ffbc67185639d1f3f10a0673cade80c1562bf3b5fecbac9218ea1056552b915d9159d5837a2aac6fa6)).1
private def s96 : State := .scan 127119375 245946272 47 3
private def z96 : Certificate := (decode 4096 (inflate 126 0x306170af2255d6f2ac816d0c4527ff7d07f95685a50331f53911ea8aae73e44c1d99c060f505735571a189ffdd9f2e40464060061cde051f000dd54ab03e20a797061be492b33c05803f6ea1bf2317540d56f5a5720003089d8b1f536307a23056e554319692dc2f31061d9e0b3289d8b1e006f415614f8bc50c2eaa22c226008e37a02b09bc86085a0faec634b)).1
private def s97 : State := .scan 127119375 245946272 37 3
private def z97 : Certificate := (decode 4096 (inflate 115 0x5ce8f1e1e1e28c37965f75295dec3130b176e9000c548226008781a5767934255879b6861827ea22ac634a303c341b18a835c0378f8f01f3e47ff15b66b9dd50031464b663c6cffbb240c9a44ef33886cd8c16e83d0d0718184e801220c5ea11352b356a59b03a30c7e8f9f5279189049cc61e80c9b10d0b687e8ab05f9d8fa55)).1
private def s98 : State := .scan 6524094375 12850692712 73 2
private def z98 : Certificate := (decode 4096 (inflate 152 0xe78321b130c4906018b141ad9258800e66638be5afe01a65440d24304d9812787d276c18a9e2c0c0085c83ff459cce57e47a53cd8e8140183c358dae6251ce8415d1747c1032c65739d9830de079e2e3c3f4c37b76384232a5700618f8a5927bb99ae092dc283035731f2e00679e07ae3f20f0f71ebcc422b8eb220e8e188f4ac606f97965028063418cf03599e00d4156318797ef2b1b7856065fb403781aac0db33187a02ab1e4de0504)).1
private def s99 : State := .scan 151723125 292061198 67 3
private def z99 : Certificate := (decode 4096 (inflate 115 0x4ac6110a0672334b82356cc1b679e5c03ccd81d787879b1fc44b7b98e511f8e00e0cc7a2bd2f080a74a4c29e9dab180cfb98f01f0e2c0c18c19af2cc32ef1e955067a66b9e76ab018327910a05068afca50c24fc833c062af537c08cc3170482392937cbcac60a40c187c53301ac07bd320cf4cc379be048f00a1d54ab183d8df0e)).1
private def s100 : State := .scan 151723125 292061198 59 3
private def z100 : Certificate := (decode 4096 (inflate 149 0x189e1fa61a61be410ba2f775a6291c9971d828daf4995ac77bd0d1806c842fb33ee7410b80f77496617fb2c2c62bd90ebb271518baa06ac8903e089b63a0dbc3cbf7683d8699fd81f2f821741eee60683210becd6a0aaf77b7530c173a3cf03d71f90787b60bbe7d8082ad57e761e062620c9645e0ecf8215c2faa884c4192c8befd736601dd578f00f6697b2f304c4196187165198101b3e1c58b64de009b601e95637a22ac3e55)).1
private def s101 : State := .scan 151723125 292061198 41 3
private def z101 : Certificate := (decode 4096 (inflate 176 0xa3e0c031e959a3521856244036acbcfebf5dd527b3ffbc679741fc1a694609146e9febcab00ceaa934ca2762c7d4d8d6782ab2691ebcc41863d2ac110d0686b18028f811620cc3d327a2326645e17ae74faac06f730af2e724ce796d7f6acc2f7b265987dba868bc1e2762c7d4e4550932b90ef79e48e9325b81ea0ac39e8606eaa5580dabce8236f54187ba0e18c68dc1b9f3797170deee67c2fb3f996441bcaa9331aab3618442819cd00de03055f2fcec18c9b0e7b69a5c12992b31e98b35e82b30fb00)).1
private def s102 : State := .scan 6893150625 13242669583 43 3
private def z102 : Certificate := (decode 4096 (inflate 111 0x6dbc3c78a18311da403e425843d1f3f2a9218fd7956019e03266c55430188f4ae1522f8cc98d37814118152c9cb22f0789cde430fb10f4b3d382accfad819b5c5ebb18b8d8d5418683200c31e9a08d5b331a9d2987d258f055f8fced360c4ffa30f9b9be5e5819b0180c3bfd9683447252861273795ae5ad87f5cdf02)).1
private def s103 : State := .scan 176326875 338176124 61 3
private def z103 : Certificate := (decode 4096 (inflate 96 0xf032e775403cfb41e79b565cd9a3c82392987863185653ea8c61e0f580f2e01e3c5d54462529e0188d4f93d03666c1bd015980c7a6f8115a310a8b4481f2f2b91f5463678783d603cb9e76ac3c4606f0156301ea66b1962494e6f40d581833c0598636019d54b30f52cadd7)).1
private def s104 : State := .scan 176326875 338176124 47 3
private def z104 : Certificate := (decode 4096 (inflate 148 0x31b1d1860857026630633d608576dd1cc762c7d4d8d1b8373c301e88c9958677b99d192a9218fd7e167c860862d9490193c885001937976bb26c39eb3e425831cc1b7a682165061e95490c7ebf0c4ecf265691f22c3b84ae1522f8b1e2305573bdba8686032591783c4fffe255e474b93deaae0cc307c00df212ca0c3110a0673cac6b1c119b4731dfecbac037fe0ae2a550e3f1c01c1987ca2f27d7724065e90cf79daac6fa6)).1
private def s105 : State := .scan 4100625 7685821 31 4
private def z105 : Certificate := (decode 4096 (inflate 100 0xc61a0e6170af29658a0b0cf503558c0fe561e9f960cf6caf1f4c30f0f0c115884c419bc2bb1ddd42da4f93d3b581851f0e2c4621461fd9606eaa55831ed724c0c5c71796b0cf503a1030335e55d4160180c5e8b6d5e8a62800cb09575d37bd158067b6ade8cd2c6caf4b2ea561edab02)).1
private def s106 : State := .scan 4100625 7685821 23 4
private def z106 : Certificate := (decode 4096 (inflate 156 0xd8b181ae01819e22b26fb7506067806e7e1e03c7d82bc0375e08b4a93c5067878b8506067806e7e1e03c7d82bc0f2aa4cf8aa8f1e0627ecbcaecf5d8c5c6cf0c1bc3c3c8537806783180d80f08e0dd00c7557e0237871b1d1879703029a6f811943eee8ac1b9e1801ce1ab0437afd77549ecffef19e5e1eb52656a9def0fb1673cb6bfb0053df8f1c2fb3380ce020ab0a7fae354182ac226008e302c30e2c4198eaa56632c8477730ee4576f3b1be55)).1
private def s107 : State := .scan 3177984375 6150546272 61 3
private def z107 : Certificate := (decode 4096 (inflate 146 0xc3c78a1b29133d4ed6c4f7b98d9e06f1c2fb3f9964437b2656b1def434641e2762c7d4e441e557e1c34ae4576456f9eb0cf505564b28c830658d017a4f49960674618e0d1dac6d73128be420b06f77792613db4c523932a0c460abf5f9d83110a0673cac60f407c45b7bcf2474960f3b5ac60f2abc43c31c566630d0642174b8216cbebb834a61f4992831eb640c4a4303147c00cf4558b8506008c8c2cecf2a9857b2f)).1
private def s108 : State := .scan 3793078125 7303773698 43 3
private def z108 : Certificate := (decode 4096 (inflate 166 0x7730f1e061536346e0dcf0c6a61599a0c071095a51823932e3f03d00f87420ae73a3c700018b4c523932d08de032674554319692dc2167aa2cca26189f235d50355c8e7bbd55c1866db6acbec8077768a82ab5bb75300679b54ac6176762552431fafc2cf90c10c5b21e1850dac9218e2f1431fca08573bbb98e86985feca0c31b565f0f86032c30e8b0de88ab031e2620c9645e0ec1479560879b51e0c0c0895b2e4869f27954ad7540d9e187849f917a2b065dbd3581857b2f)).1
private def s109 : State := .scan 102515625 192204571 41 4
private def z109 : Certificate := (decode 4096 (inflate 92 0x33c5c2bca5958debb830c5d61eb926180c15e1e6bcab0bb7530067a9651f0761dfecbac3d5155acf6ea7a1516c9c571872b51e0c0c01baacf5035819d18f09447e383d979743ebb880de22cf0c584b7c5d4185ceaa58bbe005630061eb7c4c3cc30336b3d4b7f2)).1
private def s110 : State := .scan 102515625 192204571 29 4
private def z110 : Certificate := (decode 4096 (inflate 133 0x31e3dd0d060c5e8c96a033c2f5ae9b9be5e8377335c6de839bc02bc18a05c078e406e3b13a849985553c319e11c07c198061a64de005863d1c06009e1ea06ab585b40707dae30ac41a942a275b964423a0ca5c10b46f774778fc091fca085c57bba7e00f0d618c0f80410c10d8cf2c18636acb8b0638372cf5035853dab02841c6d4f07b181ecef5d8eee463601bcac47d53f4b34b)).1
private def s111 : State := .power 6561 9841 5 8 4
private def z111 : Certificate := (decode 4096 (inflate 94 0x1f755535cec675e6c43c786f454183c1ba0c19632b00cf0306f406840ca82b0f53b56065c67837c406f1160528c0c143a19e10fad2c03725b3d087a55e7165c113003796e3f3b06030f52b89ddd25b3aae460c9b955a34733c06847a56f4d611301b59ea5b6acbcd6bb)).1
private def s112 : State := .power 6561 9841 5 2 4
private def z112 : Certificate := (decode 4096 (inflate 101 0x11fa65de3c0c0dd1e0d7030c7b022f8f9d8c17e954b5aa7babdaa6b5d8cfb03c1bc7f7aab09e5de2e0301bc01b3839bc3d1b06b8d8f1f1e019e0de84ab0036d3c33e30067806e4a0c1e0dd0c0143a1a480d7003c3d1b06b8e3ac15e6cd8c0743c064d095622ef0ef1e00f7889b31f4d6bb)).1
private def s113 : State := .scan 137945025 265716841 67 4
private def z113 : Certificate := (decode 4096 (inflate 97 0x3061805c2830c035c7e4a2baa9430939bea8f0d066e5dae8900d873d1bab18ef731b7a88abaa41987a6d70dd5505a14180cf08e01d95550c45186d547cbb5b1c00306f898a94b0029e67c84b1c8aeb1aa0ac1bd15592d96032bac60f40560c146baa07311ec3b5b1ca596dab02)).1
private def s114 : State := .scan 23893357725 47483691008 283 2
private def z114 : Certificate := (decode 4096 (inflate 78 0x257e6f8301861e55621e96d0180237f3ea4f01972841604f4793c2b33e6f837a078806000615cf6e162f0d8780e7c9e5542561f3ea45b7f64ca41f4fc2b3c156136fa306f9042c0c24e6030502830355c600c01be182c708)).1
private def s115 : State := .scan 28408637925 56386883072 255 2
private def z115 : Certificate := (decode 4096 (inflate 70 0x20d20daefbebe79f985d505c445f4706eb7d2511f67d7cc2803052357d2c8442932a834de5f08d445c61befac781ffc87d77b951036f2088600063ac614f2aa0ac0eb1be5c56ca0606eaa5583cdffc)).1
private def s116 : State := .scan 29537457975 58612681088 241 2
private def z116 : Certificate := (decode 4096 (inflate 82 0xc7108ed2357d2c8442932ada4c01f0eaf9d03eee8ec4c07dd3077377253d4ee12ac9eea61599f34eac463e2c235a18d4c2b33e69d062830184c74070c83758c29e9345757d2c807a03055830007fd303057b2140572578e2c4e07bfc)).1
private def s117 : State := .scan 30666278025 60838479104 223 2
private def z117 : Certificate := (decode 4096 (inflate 79 0x76e0dd6fa78240cf8757ce41f7730e5b58daefbebe79f987a70584bbeab1bda7a3e78a18af601082b00ec401a641eb9edc2879550994b02ff23fe982ae31c07e26754856660d61b241f7c3d976babb99b91622e3037c391ffc)).1
private def s118 : State := .scan 34052738175 67515873152 193 2
private def z118 : Certificate := (decode 4096 (inflate 97 0x3004f37df5f3cc78c6f8757db1c485dda7e0c00d320f5cf6e162f0d8780e7c8788c1710bda545f97dd3077376c14f2aa0b09572ddef1685637b196bfc8ffa60ab8c5d50384c762603ee982fb3787410b1dd3047819372ad9031a3834f97b6401800312933c45590aeba187b08)).1
private def s119 : State := .scan 188136675 370966336 193 3
private def z119 : Certificate := (decode 4096 (inflate 141 0x11791d6e59108ed2357d2c84429231be57dcd5200473d30dedc1bac6147cba111f93982b1b5df0f610568ded3d01e554163de8df9850060a400dab2fd40051aea5837a03f88580031afc6f632d7f91ff7a3088b42b1bd8cb5fe460f97c110113f7c7418379dac0311da0c456132eb962a10556003a506964423b4807c02c91bda0051f0e2c42c6f0158305d4b7a2aae7000898180d372b079bd03564adeb04)).1
private def s120 : State := .scan 188136675 370966336 157 3
private def z120 : Certificate := (decode 4096 (inflate 99 0x7b1a639253bdf2d8a0f643044af12cb36fa783bf5a84b9c7edd8f8021599f37c30a0cffd1612bf47e44013cdf7d7cf31e35eabe5e23d1e38317ec0208608550a313def5431082b680fe7d49e4624128754ee12ad29d2ae34d3077377ba034dcab5f4a7100afaa2c56603f2a9601b8e)).1
private def s121 : State := .scan 188136675 370966336 127 3
private def z121 : Certificate := (decode 4096 (inflate 125 0x15e1e0c0c15e019e0c603a00037c3103e8fd28d4c2a30a0c379550560afdba8089c934ff0c2d0623f84e5b647f5f3cc78d7a841953eee61afff85731d1f401e1e42a8518f501a83056eafdbb9ddbcf231209398c07cab2196a5141862febe798f1a1e079dc25764fc8d77b9bbdd4437f087e7127003004f37df5f3cc4301833aaa0b88785b4061f554998fc5)).1
private def s122 : State := .scan 21208596525 42094916864 241 2
private def z122 : Certificate := (decode 4096 (inflate 83 0x68e0dd6fa783be0037cd571c4acc632d7f91ff4c157b747a494ea8416131ef47cfa86146baa89889800279befaf9dbd3bc44cea90accf9a7419c049a2babe96422018a0fe0180018573dac0618f4ab0440573dac3e515b29ff561edab08)).1
private def s123 : State := .scan 22520468475 44672156672 223 2
private def z123 : Certificate := (decode 4096 (inflate 80 0x8bc6bd1f3ea4f23030b0c0abe5620d4b33cbee983b9bb92832830182c25cf558ded3d1f3865ea1058ee983b803a0c464d29605fe47fd304941950932b00c00c9c9fa43175515590a834e03d445830007171bc45800cbd15b1904)).1
private def s124 : State := .scan 27767956275 54981115904 157 2
private def z124 : Certificate := (decode 4096 (inflate 86 0x20fb5df7d7cf31e343c7b21afac3892386f6e0dd6fa7806f2684addbedd4341a9de986f6e0dd6a1af65d082eabddd1d1871f81e8ca44cf53b84ab92ef78b0038fc0f407a12ac00473d30dede3a085831c1b9787033d6088089fbdbcaa560f57bfc)).1
private def s125 : State := .scan 218645325 429539968 157 3
private def z125 : Certificate := (decode 4096 (inflate 103 0x627ff78cf2fba60dec25ed55c68627ff78cf2f0f67fc48c31f78cf2c186f87410b17101fe46f4455802250b1bc4557383dfca0880898023932e3f003caa932c03174f0c4ea105587ba21afffc0d5600ccf44b0631ec135b27305afec0f9747c00306358d02ef979620cc0079553d01560c51f21)).1
private def s126 : State := .scan 218645325 429539968 127 3
private def z126 : Certificate := (decode 4096 (inflate 83 0xe1b07a6983b9bbef46f7f5f2b046a43f876bb2df78cf2fba60be8631d082b12e8e189971f81e801860df028420aa50a60767f32c8847418315ec20b1069971f8001e7410b17101fe6587aa2ac0070c6346e8303566643cabad4158fc5)).1
private def s127 : State := .scan 218645325 429539968 101 3
private def z127 : Certificate := (decode 4096 (inflate 103 0x1d18797048a17372a9e51f4795cd24f588b59fc4503fb750060e84c031abac53c0d41c40dadb8d304562149956d26151f54ae692763c9a12fb1fb750113fe982af6e8f4929def96c520d06950f65d5f3c27ddd3faed2357d2c8442932ada4c2a3ea036febe5b43d1c3f26563bdba9e79b00fb0e)).1
private def s128 : State := .scan 218645325 429539968 73 3
private def z128 : Certificate := (decode 4096 (inflate 116 0x3035c10a60af0f06f99bc1bc1807878070c61b1d07063c180c0374037a6c336b3b6a4309b9e9beee6181e032684ac9bedd478f0f018d06c62a0cf7cb62906834aab23175425eabf6ea024fc1f077ebb68b17fb1052b6e27adf4f077ebb68c757cf49f77300311bf9f5279189049ee3070c0de232684bb87edd8fb053eaafc006f172)).1
private def s129 : State := .scan 20781475425 41157738752 163 2
private def z129 : Certificate := (decode 4096 (inflate 94 0x27e0c00d320f5cf6e162f0d87ea4c1d0066f2be5f03d1ed31dac6d77df58f0051aea82c255e37c88c3c358daefa48306f51612f5aae26a6c68dc1b9e18d4c2b3363841622f2cacc2e7e0c00d320f8cb2572b30b9f83360c3d359237b400af6005601862a0b061b557bfc)).1
private def s130 : State := .scan 22642503075 44789303936 141 2
private def z130 : Certificate := (decode 4096 (inflate 91 0x6c233cbee983b951030de0b09560df2310d7e37b196bfc8ffa60928307b21841695eee6006221afc6f632d7f91ff4c0cf97c20ba2f7745661f1e1fa61bdba0c0612b00c5d3c358c199e03f885803ed5985cfe970430436333418a7a88b0e90326e552db560504)).1
private def s131 : State := .scan 310171275 605260864 97 3
private def z131 : Certificate := (decode 4096 (inflate 108 0xa7861c7e07a3e78c841c97ebbbaa0339e5b5fda472b33c464cccaa8632d25b85e40d372ac11010f9ecfc0c1ea2ab2691e85cde5fad9398ea0b0b94113c63baa022f0789d8b1f536307955265d07dba8685c821f3d9f87a8ab09b48a347a9dda00c3781c5418f6a5c10b2ef1e576451ba5980f4b781c56c32f)).1
private def s132 : State := .scan 310171275 605260864 67 3
private def z132 : Certificate := (decode 4096 (inflate 111 0xdd3cf3605263776b441ed6c6a7f8c3d4484bfd7edd4f61e5260ee6efbd1bbb4777b397b0fdbb9dbfc8ffa60abdba3d24a77be5b14064de5d5f2c11df6b27ecb8d36a3c1be7c81c02ade7971861ac00031d77b9bbef46eed1d60a37a739770fdba9e0619dd53b5633dba8f00a1d0cf063569660170af062bd801650fc5)).1
private def s133 : State := .scan 24869634525 49123752704 103 2
private def z133 : Certificate := (decode 4096 (inflate 92 0x31c6e6df4f077ebb68adcaa2132ae42e18de82ce55a33bc3bc79468fc6797dd30770060cdfc21d5529648e7b3ffbc6797870354212caaaddbb3f996441806784ab84f918548be3c3f4c34c28dc0499590a607667162a84163b6bfb1ea76ab85800c2bd8020f9504)).1
private def s134 : State := .scan 340679925 663834496 73 3
private def z134 : Certificate := (decode 4096 (inflate 114 0xdb3184c78d9ff7648193489de6710d9b6a063d3936208d6d3de01f14a78060f06f061be1c59403c1bd4b2ca053d12b85e621afc6f6228de84ac13edd4f3cd8006d6490c7178a18701e283474c1150619e06b09b31ac6568dd2d3d05563cc32ef1e576456f9ecfe970487d8a0c63f9200c37c30bb5d545679e5c11bb0954df2e)).1
private def s135 : State := .scan 5084775 9762272 73 4
private def z135 : Certificate := (decode 4096 (inflate 89 0x30f00c1e0d70fed300f06b851b8066031e28c304aa4863f5e55bcaa933c2ab6000062819c8c9ea8ac39e862968f3d51566c6b000031408318dab2f4342c66db6acbcb2ef1e01d7b212b0f00c014f3795750563000cf75537954cc063c53cf06058ef5fb)).1
private def s136 : State := .scan 5084775 9762272 47 4
private def z136 : Certificate := (decode 4096 (inflate 136 0xaf0f6c7433c33ec03c1818d7236daa580c03a1a831155d507b7a821717cec60a3cf01e5b07dba860f060628f80158eeee92cc0f1c803a7a07af601e700ab9c356089801cdce1b201805c283b3aadd6f7879e39007430f604582faee480d70a30601e88ab2580ceba1ac3214c32dea6060185c2bc8901e76e4bc27d5765060f06f1f61b56045723bba4b303c722c6860619d54b781accfb0e)).1
private def s137 : State := .scan 15918790275 31624880144 307 2
private def z137 : Certificate := (decode 4096 (inflate 73 0x117186fbebe798f1b3fee181be435f87d77b9bbef0f61d5fd757733e6f861419ffa242581d6fa782f6cf81420ad9483e9f8510618f60564b2c62dd1e920c18d728220e0c06cf30c7b21434e800de552cf9504)).1
private def s138 : State := .scan 15918790275 31624880144 223 2
private def z138 : Certificate := (decode 4096 (inflate 82 0xd4dc2c1a1b23ace4a0c630f4ef10fab6d7377de8dddad16782c255a0ba56121ffd3055edd1e9253bdf2d8a41a0d2a1ecbabe92e20021599f37c30b0686c8e470d37cd505c48346fe7d49e4624127b8c1e9f5a93620716d01806c704)).1
private def s139 : State := .scan 17484572925 34685352416 223 2
private def z139 : Certificate := (decode 4096 (inflate 81 0x1db8375be9e0bdc56a12684abd074a31e72b1b5df7d7cec30ce020b0959b7dba8089fbe3b48d5f4b21100c5431117d1c1bad435ec235a18d4c2b33e6c6410b00c0072247fd3033ec907cc4a11f2ed6cce383788aac0112a595b1904)).1
private def s140 : State := .scan 17484572925 34685352416 157 2
private def z140 : Certificate := (decode 4096 (inflate 89 0x159c941ae37d8a1853d11932e90f4a01c1a1b23ace4a0d71be8c502ea9de215d6d839850d18b747a494ef7cb62906834aab30a9fce8317a9a958f352df7d7cf31e367fdd92064d2270bffc0e72ab325b71218d4c2b33e6f86160d0d9187a72b847e44fb04)).1
private def s141 : State := .scan 19050355575 37745824688 181 2
private def z141 : Certificate := (decode 4096 (inflate 80 0x91c1f6bbefaf9e62189bc3abe5700d4a211dac6d77df5db062f55f2b36e8feef0d636bbe920c1bd4584bd6aa0031c1a3b58daef80d728445a158dec65aff2300a36bd268ec4c07878830c7b214060e2c379dac26406ad47b9504)).1
private def s142 : State := .scan 25313486175 49987713776 103 2
private def z142 : Certificate := (decode 4096 (inflate 82 0x26d99f37c30b0686c8eb3928318c3d039caad896db057787e986f6e0db9a0cee12d9aa863d33d9ffde33cb85d87f85709d1e6d22f8f0fd30d30a37a7265853fd7e189d424d15987c7863143c155806bcc41867a81aae16075533e4304)).1
private def s143 : State := .scan 260963775 510078712 103 3
private def z143 : Certificate := (decode 4096 (inflate 90 0x19810047af310d7e37b196bf8053d01c416694609146e9febf0b053d01932c26d22f8f0e28c7932b2691ebcc435f638243c0deb9bc08ac0386832c716c74113cf36001a172087cf67f8c30433cade9dda03d11583051f21d6e0cc29e552b07b7c2c0f4df2e)).1
private def s144 : State := .scan 260963775 510078712 73 3
private def z144 : Certificate := (decode 4096 (inflate 98 0x186f1e45c07060c463fcb913de1c7228dcdbe9e0efd76d15b95442655c85ffa72b267e4431d6fa783bf5db456e5510600de77395724e955485667cdf0c2c1a1b2391c34c35e9caad316d839ddd505562bdba8f03a19e11c0f44556b3cb80d867831d0602ac6033c7e561ebac6fc5)).1
private def s145 : State := .scan 370204425 718747276 73 3
private def z145 : Certificate := (decode 4096 (inflate 115 0xc5ce8f01862291c9971f8133b0c20ba4f7733c3125b85e621afc6b1a8301932b98ef733af1e110a0673cac600af60104d6c88071018e0156006187954ab00a79575a82b1d00c3619e0c74188acc00f60c3d86eee61cde00980c06dae97d519d78f00f062810631b56089e79b02577a2b5c8b07b3d330cebc780053cabb3aac7b02)).1
private def s146 : State := .scan 406617975 788303464 71 3
private def z146 : Certificate := (decode 4096 (inflate 100 0xf030606170a7a623d90958c61ed98c51806c842fb3389bc0a085e07bb99e1867cf6d3148e4c87b0eb23dddccf3cb80073d898326f2f87d89ed4b82161e01801b54c76aa754164bf3b0619f0e2b1800618bd1e6d52c1e956f8563018db28cc08035fbc4f3cd8172479e998675e3cf4dce)).1
private def s147 : State := .scan 6068925 11592698 61 4
private def z147 : Certificate := (decode 4096 (inflate 172 0x918f0c67b089fdba8f1e1e031e1ac6d77d241837a8b097ad54f11c9971f81e801cde1d087e54b02006031b39e5b5fd8029e557e0c34a3048a374f8bc50df2e2b596e00c31b565e6085488306f816b5829e6f4064cb1704543c1b98879bd45663f4aa6067ab0070606584df6a1803296ada3c707b2141c1a56614f2a95831be160ceb781acc30f0b145ac25538daa594155f5cac6001c6aa0b060a35d4b780b3018f14f3cd813780165de3d2a958f28d76f4d62e018035de55be158c03d752b19f02)).1
private def s148 : State := .scan 6068925 11592698 53 4
private def z148 : Certificate := (decode 4096 (inflate 124 0x66cdbc1861805c2830c6f0ace7773018287433c2380f8330dab2e315aa40c143a19e11c07c1986d5821606127300dd54d8aa86253ff59f175b1c0033cabfb8fb7a8aac6043c1e0d70a30601e0c0c57b2e2d87d76033c0c18287433c2380f061ea8aab21bdfa00c1e0de98067aa82a437a2ab25b6c0c19e02ab75bde781e88ab2580c07c00ac7a9dab1be55)).1
private def s149 : State := .scan 6068925 11592698 41 4
private def z149 : Certificate := (decode 4096 (inflate 155 0x318787b60b8d9e552ca3ddcc383300de1e88b02ab360dcc4792c0f4ed570661805c2830c63b5d290c0c6f858e8d919ebb1ba787878636c62a0d700c0de5909d4a281886c8eb392835c59f084ff1000fe55415c955065f9bc03834521e0f9796827525fc08cf6a00b851f002b0df54fd87160c6c7461e0c1223cf4d66bf3b00e183c960057b2f2f17d760c1e0de9878303187b213b5aa5a37a61e0c0c6de21aa83d7854a587a81ac2380fa8788634b)).1
private def s150 : State := .scan 275726025 525637333 61 4
private def z150 : Certificate := (decode 4096 (inflate 116 0xaf2191d92832c65651d1d871783b1e06b20fb769806d6569592c00af70105a14180dac037fe06af77b750d65d601a6f2f2d37d7754b859d570661b5608581849cc11c018326f0ed730faf0fffab5d50355ddc191001dc00d41a22e97e760c64d873d60a3e5c58e4575bcaa5bd164b3086b0f4c5b6a9be0486920326ebd2b58cadd7)).1
private def s151 : State := .scan 430237575 832233688 67 3
private def z151 : Certificate := (decode 4096 (inflate 160 0x63c501c3f4c37b7069c00c3d3b84b26aa3c78b80c2e741d264b7085d9fc4dbc8bd59b660db00f2e0915be7ade80c15f54ab0a6d9e000c502b4c30f41558781849d801833c0556eb7bc3e180cb0c3a783d90965187819b580766000dd54b55f9d8c0675e3c03c78a06718eaa82af17e76060c53caa59865de3c03a7b58069bcb8b03756378f00060df0df2e47cccc73e43c475ecf2aebb7ab3000618619af2c1828d752de02cc061ec629e79b3caa567a965cd8e)).1
private def s152 : State := .scan 7053075 13423124 67 4
private def z152 : Certificate := (decode 4096 (inflate 132 0x180dacc3a3e7e392933c0d61191801ac7ae6187a76ab18a3c0600e89b6d4c08e30c0f0155a2f2e06b01e5c03c960051aeaa22c0c28d752b18d6000b85073781279e6c1754ed58789846a82aa564b0f4adc03300063a0aac18f6a5965029e7baab7aab0069727bd55c19860780ab0629e81aae483d37c38b28c3c4c23550583057a5bf926000de560def85630bbe1c6360ba99963)).1
private def s153 : State := .scan 7053075 13423124 53 4
private def z153 : Certificate := (decode 4096 (inflate 155 0x48c1ae08a87837310f8c694606307955055a0fcec033c0c18287431eea906601be1c86065ea09d006434c7a66454861220c58dc152c9cb03d016187a8aab9241a530f3d40e621edeaae0d42f92f6426601b0cf03060a1d0c197594695c8aeb1a96615ed9006781849cc60146d795a077bc3e0cc037c38ef6ac98c2f4597551560c08a800192c07c091b4761832ca0c31f14ae57774c41e5be51822b238650602ac18df0b0675bced563143ba98fa6)).1
private def s154 : State := .scan 164025 305071 53 5
private def z154 : Certificate := (decode 4096 (inflate 109 0x188800ee0061ec85eb47cfc72526781ac23230eb965d503583034b12b3c546eaadeaae2172cec5402bd2ce01561e552c1bd0159800311aaa0c3418c2b99ddd259846aa0b06f63ba00c0f6f5bcaa567be965b6ade8cd0a96b0e343d8115819612a99862e018ba956317352cac3daf3006eaa6f2cea0c147999ebd1)).1
private def s155 : State := .scan 164025 305071 43 5
private def z155 : Certificate := (decode 4096 (inflate 158 0x6c30f0f0183c1bd30f0606307a8aae27b75010f07835c28c1807831146799e030564528c10f07835c28c1846dea5a47bbb5f5082c966003b856966bf3b062521818df0b06f816b6380060df0cf1156448f5055983daa5831c9cc1250658ccdb2925fecbacff2b45edd4355061a0b0cbf5d29ffade8aab8c4283131064b0028d7551161191844063ce2c720f53b5867dbcf52db56059dd2e4f7aab8330c0f0156f4d610f0f44560c06187954abad330fa55)).1
private def s156 : State := .scan 164025 305071 31 5
private def z156 : Certificate := (decode 4096 (inflate 219 0x18d8678e89987aef0f6ce14c15e1e0df3378378300f0f00e18c363a0e0c78301806e806f030606faf95cf766631e3901b8ec4f66de01805c2bc18078790d60a1d1f2478301806146bad4d6d8d81a96bde2442c302af9d97ebbbaa017f4568528c6c33c0c18287430f5d152c9cb2a0b060df2086eb35cc0c3c3c4e01e1e060c0c2e140a01bc033c0c18287433c1838084b447edd4f8fe02f57b985fa552b0f4fcb0631e3620170a0c300d71b7a76b15f9d80678e401d0d0b1ba7a88ab05bdcc2860f06e623c9600579bf2ba9ddd25981e390003187954c4aa86254d597ebb2740a595907478c8f65f3c00af4b7f28227878197d4059b4b)).1
private def s157 : State := .scan 164025 305071 23 5
private def z157 : Certificate := (decode 4096 (inflate 168 0x3a7ac01e1e18c0c1e0dcc4792c00af5d50562528610f07835c28c18078311463ab6bd0564528c10f07835c28c1800578f52c23dddafa84164b3003a1a16374f40ded4ae45758d4b879ea06ab834a43037552b06f1155d52e50441ea8f7a206b8518300f0606287a22ad66f733a31ee83831e0df540db1d54e4aa86228deb1c118366d106066c74354158c77b9850d0b1bf326f024054a5a37a61e0c122cd515570661805c2830c035cf445664e58014f6f62b612ac10b07e81ab1be55)).1
private def s158 : State := .scan 127119375 245946272 43 4
private def z158 : Certificate := (decode 4096 (inflate 107 0x595e11c07c198f3b5582dee67e60c5c2bc86305c6d55454ad86f1e954ac43a3c700119a82ae0cde5578802bc96bc340f3e2b768ec01e4b002bcc7161bebbaa419bcaa560c2f50443492183c960057b2f6ad1e32300f06062879dab32630bd6b5bd0592cc21ac03c1818c7a81ab326f5fdebb26f5fda1ac304)).1
private def s159 : State := .scan 151723125 292061198 67 4
private def z159 : Certificate := (decode 4096 (inflate 93 0x1970a30601e0c451bc3d7551168bf3b4d837311e4b00287558f65c86aa3c3407b1ec8679230cd7960de82d0a0c067847000636a9791eeed7865daeaa22c23230004aaa0ab50d28c0c607cbf5d290c3d4ad8c2c0c24e608e001828daf30eb4b08e58e1e18bd16dab02)).1
private def s160 : State := .scan 176326875 338176124 67 4
private def z160 : Certificate := (decode 4096 (inflate 95 0x71986c33c18e60fdd941a3a606f2a958033d2b2c7042c0c24e614031a0c6781b22aa1894862803d876b58c0f90eb63800d058601ae18a1e76acc9bd57b2ed6e7e65a08537a76ad37b769806858c7f6869f3aa76ac96032bb22b3ab063d356448f53b9283237612db54df02)).1
private def s161 : State := .scan 4100625 7685821 43 5
private def z161 : Certificate := (decode 4096 (inflate 121 0x63c6c406c33c7200e86858df98f5821753ebb060c0c2e15e44807af0db1d0ef2aad2ec82777496600f2d93ddd318b81a15bd55a069460910f53d45d7b000dacad2b258015ebaa76acc9cb2a0b782ab0fb002b6ccc1c68f55061a08530c7b042e17d770694c3ec463e55307abd9095a6c1818a7954de55d695920939bcf4adc02b6bd1d87f5ef5fb)).1
private def s162 : State := .power 6561 9841 5 4 5
private def z162 : Certificate := (decode 4096 (inflate 122 0x3c7b6b2ed677547861e0de0c586005818378314bd6b06f86781b5cec675e3c0de5767aee58c33c18f4c576f3b1bc3c7dd2d063c37835c1150f06e62030c035cf015681def0f0c5420aac07b753c3c3c3001ae363a1ae4d0a90c0792c00af0f0f36acbcd76a968de98783048bfcb08c8c03c188a37bfd3101c36c686a0aaa0ac3b918dbcb33ec38d6bb)).1
private def s163 : State := .power 6561 9841 5 2 5
private def z163 : Certificate := (decode 4096 (inflate 19 0x1dcc7860a1d0cf08e03c7b2f2b09ddccd73b54d6bb)).1
private def s164 : State := .scan 164025 305071 37 6
private def z164 : Certificate := (decode 4096 (inflate 102 0x29e19b1d07b3679822a0756baa88b363a0c00de060c0c2e781ac18115eb96060c143f38b1181819e02ac8631e22ac903053d0158baa06ac78a787818033c21e0fad2b241136c1be1c56064b38a588c428f4c3ad2c21f67564818f01deaac79078c0c6bcb033c05860f2b52cc0336db54df02)).1
private def s165 : State := .power 6561 9841 5 2 6
private def z165 : Certificate := (decode 4096 (inflate 75 0x3dd677547861ea63f92b9d8cf3c19d3cac0f9d8c0de1e958de061ba0e0c79e9b42f0e31eb8d8678183053d035e9f5b2e389ba6d4303c5e8b29f5dc4063d3564d0f35e55b8f2315b3aae3030e898187fe58d8cd6bb)).1
private def s166 : State := .power 6561 9841 5 2 7
private def z166 : Certificate := (decode 4096 (inflate 6 0x2e63c3de98d6bb)).1
private def s167 : State := .power 6561 9841 5 2 8
private def z167 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s168 : State := .power 6561 9841 5 2 9
private def z168 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s169 : State := .power 6561 9841 5 2 10
private def z169 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s170 : State := .power 6561 9841 5 2 11
private def z170 : Certificate := (decode 4096 (inflate 0 0x0)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s26.Closed ∧ s112.Closed ∧ s163.Closed ∧ s165.Closed ∧ s166.Closed ∧ s167.Closed ∧ s168.Closed ∧ s169.Closed ∧ s170.Closed := by
  have h0 : s0.Closed :=
    checkCertificate_sound z0 s0 [] True.intro (by decide +kernel)
  have h1 : s1.Closed :=
    checkCertificate_sound z1 s1 [s0] ⟨h0,True.intro⟩ (by decide +kernel)
  have h2 : s2.Closed :=
    checkCertificate_sound z2 s2 [s1] ⟨h1,True.intro⟩ (by decide +kernel)
  have h3 : s3.Closed :=
    checkCertificate_sound z3 s3 [] True.intro (by decide +kernel)
  have h4 : s4.Closed :=
    checkCertificate_sound z4 s4 [] True.intro (by decide +kernel)
  have h5 : s5.Closed :=
    checkCertificate_sound z5 s5 [] True.intro (by decide +kernel)
  have h6 : s6.Closed :=
    checkCertificate_sound z6 s6 [s5] ⟨h5,True.intro⟩ (by decide +kernel)
  have h7 : s7.Closed :=
    checkCertificate_sound z7 s7 [] True.intro (by decide +kernel)
  have h8 : s8.Closed :=
    checkCertificate_sound z8 s8 [] True.intro (by decide +kernel)
  have h9 : s9.Closed :=
    checkCertificate_sound z9 s9 [s8,s7] ⟨h8,⟨h7,True.intro⟩⟩ (by decide +kernel)
  have h10 : s10.Closed :=
    checkCertificate_sound z10 s10 [] True.intro (by decide +kernel)
  have h11 : s11.Closed :=
    checkCertificate_sound z11 s11 [s10] ⟨h10,True.intro⟩ (by decide +kernel)
  have h12 : s12.Closed :=
    checkCertificate_sound z12 s12 [s11] ⟨h11,True.intro⟩ (by decide +kernel)
  have h13 : s13.Closed :=
    checkCertificate_sound z13 s13 [s12] ⟨h12,True.intro⟩ (by decide +kernel)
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
    checkCertificate_sound z19 s19 [s18,s17,s16,s15] ⟨h18,⟨h17,⟨h16,⟨h15,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h20 : s20.Closed :=
    checkCertificate_sound z20 s20 [] True.intro (by decide +kernel)
  have h21 : s21.Closed :=
    checkCertificate_sound z21 s21 [] True.intro (by decide +kernel)
  have h22 : s22.Closed :=
    checkCertificate_sound z22 s22 [s21,s20] ⟨h21,⟨h20,True.intro⟩⟩ (by decide +kernel)
  have h23 : s23.Closed :=
    checkCertificate_sound z23 s23 [] True.intro (by decide +kernel)
  have h24 : s24.Closed :=
    checkCertificate_sound z24 s24 [s23] ⟨h23,True.intro⟩ (by decide +kernel)
  have h25 : s25.Closed :=
    checkCertificate_sound z25 s25 [s9,s6,s4,s2,s3,s19,s14,s22,s24] ⟨h9,⟨h6,⟨h4,⟨h2,⟨h3,⟨h19,⟨h14,⟨h22,⟨h24,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h26 : s26.Closed :=
    checkCertificate_sound z26 s26 [s25] ⟨h25,True.intro⟩ (by decide +kernel)
  have h27 : s27.Closed :=
    checkCertificate_sound z27 s27 [] True.intro (by decide +kernel)
  have h28 : s28.Closed :=
    checkCertificate_sound z28 s28 [] True.intro (by decide +kernel)
  have h29 : s29.Closed :=
    checkCertificate_sound z29 s29 [s28] ⟨h28,True.intro⟩ (by decide +kernel)
  have h30 : s30.Closed :=
    checkCertificate_sound z30 s30 [s29] ⟨h29,True.intro⟩ (by decide +kernel)
  have h31 : s31.Closed :=
    checkCertificate_sound z31 s31 [] True.intro (by decide +kernel)
  have h32 : s32.Closed :=
    checkCertificate_sound z32 s32 [s31] ⟨h31,True.intro⟩ (by decide +kernel)
  have h33 : s33.Closed :=
    checkCertificate_sound z33 s33 [s32] ⟨h32,True.intro⟩ (by decide +kernel)
  have h34 : s34.Closed :=
    checkCertificate_sound z34 s34 [] True.intro (by decide +kernel)
  have h35 : s35.Closed :=
    checkCertificate_sound z35 s35 [s34] ⟨h34,True.intro⟩ (by decide +kernel)
  have h36 : s36.Closed :=
    checkCertificate_sound z36 s36 [s35] ⟨h35,True.intro⟩ (by decide +kernel)
  have h37 : s37.Closed :=
    checkCertificate_sound z37 s37 [] True.intro (by decide +kernel)
  have h38 : s38.Closed :=
    checkCertificate_sound z38 s38 [s37] ⟨h37,True.intro⟩ (by decide +kernel)
  have h39 : s39.Closed :=
    checkCertificate_sound z39 s39 [] True.intro (by decide +kernel)
  have h40 : s40.Closed :=
    checkCertificate_sound z40 s40 [s39] ⟨h39,True.intro⟩ (by decide +kernel)
  have h41 : s41.Closed :=
    checkCertificate_sound z41 s41 [] True.intro (by decide +kernel)
  have h42 : s42.Closed :=
    checkCertificate_sound z42 s42 [] True.intro (by decide +kernel)
  have h43 : s43.Closed :=
    checkCertificate_sound z43 s43 [] True.intro (by decide +kernel)
  have h44 : s44.Closed :=
    checkCertificate_sound z44 s44 [s43,s42,s41,s40,s38] ⟨h43,⟨h42,⟨h41,⟨h40,⟨h38,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h45 : s45.Closed :=
    checkCertificate_sound z45 s45 [s44,s36,s33,s30,s27] ⟨h44,⟨h36,⟨h33,⟨h30,⟨h27,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h46 : s46.Closed :=
    checkCertificate_sound z46 s46 [] True.intro (by decide +kernel)
  have h47 : s47.Closed :=
    checkCertificate_sound z47 s47 [s46] ⟨h46,True.intro⟩ (by decide +kernel)
  have h48 : s48.Closed :=
    checkCertificate_sound z48 s48 [s47] ⟨h47,True.intro⟩ (by decide +kernel)
  have h49 : s49.Closed :=
    checkCertificate_sound z49 s49 [] True.intro (by decide +kernel)
  have h50 : s50.Closed :=
    checkCertificate_sound z50 s50 [] True.intro (by decide +kernel)
  have h51 : s51.Closed :=
    checkCertificate_sound z51 s51 [] True.intro (by decide +kernel)
  have h52 : s52.Closed :=
    checkCertificate_sound z52 s52 [] True.intro (by decide +kernel)
  have h53 : s53.Closed :=
    checkCertificate_sound z53 s53 [s52,s51] ⟨h52,⟨h51,True.intro⟩⟩ (by decide +kernel)
  have h54 : s54.Closed :=
    checkCertificate_sound z54 s54 [s53,s50,s49] ⟨h53,⟨h50,⟨h49,True.intro⟩⟩⟩ (by decide +kernel)
  have h55 : s55.Closed :=
    checkCertificate_sound z55 s55 [] True.intro (by decide +kernel)
  have h56 : s56.Closed :=
    checkCertificate_sound z56 s56 [s55] ⟨h55,True.intro⟩ (by decide +kernel)
  have h57 : s57.Closed :=
    checkCertificate_sound z57 s57 [s56] ⟨h56,True.intro⟩ (by decide +kernel)
  have h58 : s58.Closed :=
    checkCertificate_sound z58 s58 [] True.intro (by decide +kernel)
  have h59 : s59.Closed :=
    checkCertificate_sound z59 s59 [] True.intro (by decide +kernel)
  have h60 : s60.Closed :=
    checkCertificate_sound z60 s60 [] True.intro (by decide +kernel)
  have h61 : s61.Closed :=
    checkCertificate_sound z61 s61 [s60] ⟨h60,True.intro⟩ (by decide +kernel)
  have h62 : s62.Closed :=
    checkCertificate_sound z62 s62 [s61] ⟨h61,True.intro⟩ (by decide +kernel)
  have h63 : s63.Closed :=
    checkCertificate_sound z63 s63 [s62,s59,s58] ⟨h62,⟨h59,⟨h58,True.intro⟩⟩⟩ (by decide +kernel)
  have h64 : s64.Closed :=
    checkCertificate_sound z64 s64 [] True.intro (by decide +kernel)
  have h65 : s65.Closed :=
    checkCertificate_sound z65 s65 [] True.intro (by decide +kernel)
  have h66 : s66.Closed :=
    checkCertificate_sound z66 s66 [s65] ⟨h65,True.intro⟩ (by decide +kernel)
  have h67 : s67.Closed :=
    checkCertificate_sound z67 s67 [] True.intro (by decide +kernel)
  have h68 : s68.Closed :=
    checkCertificate_sound z68 s68 [] True.intro (by decide +kernel)
  have h69 : s69.Closed :=
    checkCertificate_sound z69 s69 [s68] ⟨h68,True.intro⟩ (by decide +kernel)
  have h70 : s70.Closed :=
    checkCertificate_sound z70 s70 [] True.intro (by decide +kernel)
  have h71 : s71.Closed :=
    checkCertificate_sound z71 s71 [] True.intro (by decide +kernel)
  have h72 : s72.Closed :=
    checkCertificate_sound z72 s72 [] True.intro (by decide +kernel)
  have h73 : s73.Closed :=
    checkCertificate_sound z73 s73 [s72,s71,s70] ⟨h72,⟨h71,⟨h70,True.intro⟩⟩⟩ (by decide +kernel)
  have h74 : s74.Closed :=
    checkCertificate_sound z74 s74 [] True.intro (by decide +kernel)
  have h75 : s75.Closed :=
    checkCertificate_sound z75 s75 [s73,s69,s67,s66,s64,s74] ⟨h73,⟨h69,⟨h67,⟨h66,⟨h64,⟨h74,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h76 : s76.Closed :=
    checkCertificate_sound z76 s76 [] True.intro (by decide +kernel)
  have h77 : s77.Closed :=
    checkCertificate_sound z77 s77 [] True.intro (by decide +kernel)
  have h78 : s78.Closed :=
    checkCertificate_sound z78 s78 [] True.intro (by decide +kernel)
  have h79 : s79.Closed :=
    checkCertificate_sound z79 s79 [s78] ⟨h78,True.intro⟩ (by decide +kernel)
  have h80 : s80.Closed :=
    checkCertificate_sound z80 s80 [] True.intro (by decide +kernel)
  have h81 : s81.Closed :=
    checkCertificate_sound z81 s81 [] True.intro (by decide +kernel)
  have h82 : s82.Closed :=
    checkCertificate_sound z82 s82 [s81,s80] ⟨h81,⟨h80,True.intro⟩⟩ (by decide +kernel)
  have h83 : s83.Closed :=
    checkCertificate_sound z83 s83 [s82,s79,s77,s76,s75,s63,s57] ⟨h82,⟨h79,⟨h77,⟨h76,⟨h75,⟨h63,⟨h57,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h84 : s84.Closed :=
    checkCertificate_sound z84 s84 [s83,s54,s48] ⟨h83,⟨h54,⟨h48,True.intro⟩⟩⟩ (by decide +kernel)
  have h85 : s85.Closed :=
    checkCertificate_sound z85 s85 [] True.intro (by decide +kernel)
  have h86 : s86.Closed :=
    checkCertificate_sound z86 s86 [s85] ⟨h85,True.intro⟩ (by decide +kernel)
  have h87 : s87.Closed :=
    checkCertificate_sound z87 s87 [] True.intro (by decide +kernel)
  have h88 : s88.Closed :=
    checkCertificate_sound z88 s88 [] True.intro (by decide +kernel)
  have h89 : s89.Closed :=
    checkCertificate_sound z89 s89 [s88] ⟨h88,True.intro⟩ (by decide +kernel)
  have h90 : s90.Closed :=
    checkCertificate_sound z90 s90 [s89] ⟨h89,True.intro⟩ (by decide +kernel)
  have h91 : s91.Closed :=
    checkCertificate_sound z91 s91 [] True.intro (by decide +kernel)
  have h92 : s92.Closed :=
    checkCertificate_sound z92 s92 [] True.intro (by decide +kernel)
  have h93 : s93.Closed :=
    checkCertificate_sound z93 s93 [] True.intro (by decide +kernel)
  have h94 : s94.Closed :=
    checkCertificate_sound z94 s94 [] True.intro (by decide +kernel)
  have h95 : s95.Closed :=
    checkCertificate_sound z95 s95 [s94,s93,s92] ⟨h94,⟨h93,⟨h92,True.intro⟩⟩⟩ (by decide +kernel)
  have h96 : s96.Closed :=
    checkCertificate_sound z96 s96 [s95] ⟨h95,True.intro⟩ (by decide +kernel)
  have h97 : s97.Closed :=
    checkCertificate_sound z97 s97 [s96,s91,s90] ⟨h96,⟨h91,⟨h90,True.intro⟩⟩⟩ (by decide +kernel)
  have h98 : s98.Closed :=
    checkCertificate_sound z98 s98 [] True.intro (by decide +kernel)
  have h99 : s99.Closed :=
    checkCertificate_sound z99 s99 [] True.intro (by decide +kernel)
  have h100 : s100.Closed :=
    checkCertificate_sound z100 s100 [s99] ⟨h99,True.intro⟩ (by decide +kernel)
  have h101 : s101.Closed :=
    checkCertificate_sound z101 s101 [s100,s98] ⟨h100,⟨h98,True.intro⟩⟩ (by decide +kernel)
  have h102 : s102.Closed :=
    checkCertificate_sound z102 s102 [] True.intro (by decide +kernel)
  have h103 : s103.Closed :=
    checkCertificate_sound z103 s103 [] True.intro (by decide +kernel)
  have h104 : s104.Closed :=
    checkCertificate_sound z104 s104 [s103] ⟨h103,True.intro⟩ (by decide +kernel)
  have h105 : s105.Closed :=
    checkCertificate_sound z105 s105 [s104,s102,s101,s97] ⟨h104,⟨h102,⟨h101,⟨h97,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h106 : s106.Closed :=
    checkCertificate_sound z106 s106 [s105,s87,s86] ⟨h105,⟨h87,⟨h86,True.intro⟩⟩⟩ (by decide +kernel)
  have h107 : s107.Closed :=
    checkCertificate_sound z107 s107 [] True.intro (by decide +kernel)
  have h108 : s108.Closed :=
    checkCertificate_sound z108 s108 [] True.intro (by decide +kernel)
  have h109 : s109.Closed :=
    checkCertificate_sound z109 s109 [] True.intro (by decide +kernel)
  have h110 : s110.Closed :=
    checkCertificate_sound z110 s110 [s109,s108,s107] ⟨h109,⟨h108,⟨h107,True.intro⟩⟩⟩ (by decide +kernel)
  have h111 : s111.Closed :=
    checkCertificate_sound z111 s111 [] True.intro (by decide +kernel)
  have h112 : s112.Closed :=
    checkCertificate_sound z112 s112 [s84,s45,s106,s110,s111] ⟨h84,⟨h45,⟨h106,⟨h110,⟨h111,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h113 : s113.Closed :=
    checkCertificate_sound z113 s113 [] True.intro (by decide +kernel)
  have h114 : s114.Closed :=
    checkCertificate_sound z114 s114 [] True.intro (by decide +kernel)
  have h115 : s115.Closed :=
    checkCertificate_sound z115 s115 [] True.intro (by decide +kernel)
  have h116 : s116.Closed :=
    checkCertificate_sound z116 s116 [] True.intro (by decide +kernel)
  have h117 : s117.Closed :=
    checkCertificate_sound z117 s117 [] True.intro (by decide +kernel)
  have h118 : s118.Closed :=
    checkCertificate_sound z118 s118 [] True.intro (by decide +kernel)
  have h119 : s119.Closed :=
    checkCertificate_sound z119 s119 [] True.intro (by decide +kernel)
  have h120 : s120.Closed :=
    checkCertificate_sound z120 s120 [s119,s118,s117,s116] ⟨h119,⟨h118,⟨h117,⟨h116,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h121 : s121.Closed :=
    checkCertificate_sound z121 s121 [s120,s115,s114] ⟨h120,⟨h115,⟨h114,True.intro⟩⟩⟩ (by decide +kernel)
  have h122 : s122.Closed :=
    checkCertificate_sound z122 s122 [] True.intro (by decide +kernel)
  have h123 : s123.Closed :=
    checkCertificate_sound z123 s123 [] True.intro (by decide +kernel)
  have h124 : s124.Closed :=
    checkCertificate_sound z124 s124 [] True.intro (by decide +kernel)
  have h125 : s125.Closed :=
    checkCertificate_sound z125 s125 [] True.intro (by decide +kernel)
  have h126 : s126.Closed :=
    checkCertificate_sound z126 s126 [s125,s124] ⟨h125,⟨h124,True.intro⟩⟩ (by decide +kernel)
  have h127 : s127.Closed :=
    checkCertificate_sound z127 s127 [s126,s123] ⟨h126,⟨h123,True.intro⟩⟩ (by decide +kernel)
  have h128 : s128.Closed :=
    checkCertificate_sound z128 s128 [s127,s122] ⟨h127,⟨h122,True.intro⟩⟩ (by decide +kernel)
  have h129 : s129.Closed :=
    checkCertificate_sound z129 s129 [] True.intro (by decide +kernel)
  have h130 : s130.Closed :=
    checkCertificate_sound z130 s130 [] True.intro (by decide +kernel)
  have h131 : s131.Closed :=
    checkCertificate_sound z131 s131 [] True.intro (by decide +kernel)
  have h132 : s132.Closed :=
    checkCertificate_sound z132 s132 [s131,s130,s129] ⟨h131,⟨h130,⟨h129,True.intro⟩⟩⟩ (by decide +kernel)
  have h133 : s133.Closed :=
    checkCertificate_sound z133 s133 [] True.intro (by decide +kernel)
  have h134 : s134.Closed :=
    checkCertificate_sound z134 s134 [s133] ⟨h133,True.intro⟩ (by decide +kernel)
  have h135 : s135.Closed :=
    checkCertificate_sound z135 s135 [] True.intro (by decide +kernel)
  have h136 : s136.Closed :=
    checkCertificate_sound z136 s136 [s135,s134,s132] ⟨h135,⟨h134,⟨h132,True.intro⟩⟩⟩ (by decide +kernel)
  have h137 : s137.Closed :=
    checkCertificate_sound z137 s137 [] True.intro (by decide +kernel)
  have h138 : s138.Closed :=
    checkCertificate_sound z138 s138 [s137] ⟨h137,True.intro⟩ (by decide +kernel)
  have h139 : s139.Closed :=
    checkCertificate_sound z139 s139 [] True.intro (by decide +kernel)
  have h140 : s140.Closed :=
    checkCertificate_sound z140 s140 [s139] ⟨h139,True.intro⟩ (by decide +kernel)
  have h141 : s141.Closed :=
    checkCertificate_sound z141 s141 [] True.intro (by decide +kernel)
  have h142 : s142.Closed :=
    checkCertificate_sound z142 s142 [] True.intro (by decide +kernel)
  have h143 : s143.Closed :=
    checkCertificate_sound z143 s143 [] True.intro (by decide +kernel)
  have h144 : s144.Closed :=
    checkCertificate_sound z144 s144 [s143,s142,s141] ⟨h143,⟨h142,⟨h141,True.intro⟩⟩⟩ (by decide +kernel)
  have h145 : s145.Closed :=
    checkCertificate_sound z145 s145 [] True.intro (by decide +kernel)
  have h146 : s146.Closed :=
    checkCertificate_sound z146 s146 [] True.intro (by decide +kernel)
  have h147 : s147.Closed :=
    checkCertificate_sound z147 s147 [s146,s145] ⟨h146,⟨h145,True.intro⟩⟩ (by decide +kernel)
  have h148 : s148.Closed :=
    checkCertificate_sound z148 s148 [s147] ⟨h147,True.intro⟩ (by decide +kernel)
  have h149 : s149.Closed :=
    checkCertificate_sound z149 s149 [s148,s144,s140,s138] ⟨h148,⟨h144,⟨h140,⟨h138,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h150 : s150.Closed :=
    checkCertificate_sound z150 s150 [] True.intro (by decide +kernel)
  have h151 : s151.Closed :=
    checkCertificate_sound z151 s151 [] True.intro (by decide +kernel)
  have h152 : s152.Closed :=
    checkCertificate_sound z152 s152 [] True.intro (by decide +kernel)
  have h153 : s153.Closed :=
    checkCertificate_sound z153 s153 [s152,s151] ⟨h152,⟨h151,True.intro⟩⟩ (by decide +kernel)
  have h154 : s154.Closed :=
    checkCertificate_sound z154 s154 [] True.intro (by decide +kernel)
  have h155 : s155.Closed :=
    checkCertificate_sound z155 s155 [s154,s153] ⟨h154,⟨h153,True.intro⟩⟩ (by decide +kernel)
  have h156 : s156.Closed :=
    checkCertificate_sound z156 s156 [s155,s150,s149,s136,s128,s121] ⟨h155,⟨h150,⟨h149,⟨h136,⟨h128,⟨h121,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h157 : s157.Closed :=
    checkCertificate_sound z157 s157 [s156,s113] ⟨h156,⟨h113,True.intro⟩⟩ (by decide +kernel)
  have h158 : s158.Closed :=
    checkCertificate_sound z158 s158 [] True.intro (by decide +kernel)
  have h159 : s159.Closed :=
    checkCertificate_sound z159 s159 [] True.intro (by decide +kernel)
  have h160 : s160.Closed :=
    checkCertificate_sound z160 s160 [] True.intro (by decide +kernel)
  have h161 : s161.Closed :=
    checkCertificate_sound z161 s161 [s160] ⟨h160,True.intro⟩ (by decide +kernel)
  have h162 : s162.Closed :=
    checkCertificate_sound z162 s162 [s161,s159,s158] ⟨h161,⟨h159,⟨h158,True.intro⟩⟩⟩ (by decide +kernel)
  have h163 : s163.Closed :=
    checkCertificate_sound z163 s163 [s157,s162] ⟨h157,⟨h162,True.intro⟩⟩ (by decide +kernel)
  have h164 : s164.Closed :=
    checkCertificate_sound z164 s164 [] True.intro (by decide +kernel)
  have h165 : s165.Closed :=
    checkCertificate_sound z165 s165 [s164] ⟨h164,True.intro⟩ (by decide +kernel)
  have h166 : s166.Closed :=
    checkCertificate_sound z166 s166 [] True.intro (by decide +kernel)
  have h167 : s167.Closed :=
    checkCertificate_sound z167 s167 [] True.intro (by decide +kernel)
  have h168 : s168.Closed :=
    checkCertificate_sound z168 s168 [] True.intro (by decide +kernel)
  have h169 : s169.Closed :=
    checkCertificate_sound z169 s169 [] True.intro (by decide +kernel)
  have h170 : s170.Closed :=
    checkCertificate_sound z170 s170 [] True.intro (by decide +kernel)
  exact ⟨h26, h112, h163, h165, h166, h167, h168, h169, h170⟩

private theorem close0 : (State.power 6561 9841 5 2 3).Closed := allRoots.1
private theorem close1 : (State.power 6561 9841 5 2 4).Closed := allRoots.2.1
private theorem close2 : (State.power 6561 9841 5 2 5).Closed := allRoots.2.2.1
private theorem close3 : (State.power 6561 9841 5 2 6).Closed := allRoots.2.2.2.1
private theorem close4 : (State.power 6561 9841 5 2 7).Closed := allRoots.2.2.2.2.1
private theorem close5 : (State.power 6561 9841 5 2 8).Closed := allRoots.2.2.2.2.2.1
private theorem close6 : (State.power 6561 9841 5 2 9).Closed := allRoots.2.2.2.2.2.2.1
private theorem close7 : (State.power 6561 9841 5 2 10).Closed := allRoots.2.2.2.2.2.2.2.1
private theorem close8 : (State.power 6561 9841 5 2 11).Closed := allRoots.2.2.2.2.2.2.2.2

end V8


namespace V9
private def dictionary : Array (Array (ℕ × ℕ)) := #[
  #[(0x5555,2), (0xaaaa,2), (0x55555555,4), (0xaaaaaaaa,4), (0x5555555555555555,8), (0xaaaaaaaaaaaaaaaa,8), (0xc18,2), (0x1830,2), (0x630,2), (0x1860,2), (0xc60,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16), (0x55555555555555555555555555555555,16), (0x555555,3), (0x6183,2), (0x3060,2)],
  #[(0x618,2), (0xaaaaaa,3), (0x8630,2), (0xc183,2), (0xc306,2), (0x306,2), (0x618c,2), (0x3180,2), (0xc618,2), (0x18c,2), (0x30c,2), (0x3186,2), (0xc18c,2), (0x1863,2), (0xc063,2), (0x5555555555,5)],
  #[(0x3183,2), (0xc31860,3), (0xaaaaaaaaaa,5), (0x860c,2), (0x180c,2), (0xc060,2), (0xc30,2), (0xc603,2), (0x555555555555,6), (0x6180,2), (0xc030,2), (0x183,2), (0xaaaaaaaaaaaa,6), (0x1bd5,2), (0xc300,2), (0x55555555555555,7)],
  #[(0x1860c0,3), (0x60c,2), (0x63018,3), (0xaaaaaaaaaaaaaa,7), (0x61830,3), (0xc181,2), (0xc180,2), (0x60c18,3), (0x3063,2), (0x180,2), (0xc31860,4), (0xfeec,2), (0xc3186,3), (0xc1860c,3), (0xf555,2), (0xfdd8,2)],
  #[(0xc3060,3), (0xdea,2), (0x30c618,3), (0x180c60,3), (0x19ea,2), (0xc303,2), (0x6181,2), (0xfbb0,2), (0xc6030,3), (0x618c300,4), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,24), (0xc318,2), (0x18630c,3), (0x18306183,4), (0x18630,3), (0xf55555,3)],
  #[(0x7bcf,2), (0x7eec,2), (0x618c30,3), (0xc0630c18,4), (0x30c0,2), (0x603,2), (0x3018,2), (0x181,2), (0xd555,2), (0xfbb3,2), (0xf79e,2), (0xd55555,3), (0xaaaaaaaaaaaaaaaaab,9), (0x5555555555555555555555,11), (0x63060,3), (0x318630,3)],
  #[(0x5618,2), (0xc60306,3), (0x3c78,2), (0x31ea,2), (0xc6183,3), (0xc1830,3), (0x618c30060,5), (0x7aaaaa,3), (0x618c03,3), (0x30c6180,4), (0xf55555555555,6), (0xc18630,3), (0xe7bc,2), (0x7aaaaaaaaaaa,6), (0x60,2), (0xc1860,3)],
  #[(0x7aaaaaaa,4), (0x555555555555555555,9), (0x180c18,3), (0x30c0c,3), (0xf3de,2), (0xc6183180,4), (0x78f1,2), (0xc31860c60306,7), (0x79ef,2), (0x60c60,3), (0x600c31860,5), (0x6300,2), (0xcf1e,2), (0x3fbb,2), (0x31830c6030,5), (0xf766,2)],
  #[(0xc3060618,4), (0xc61830,3), (0xc0c303,3), (0xc186,2), (0x7aaa,2), (0x31830c18,4), (0x186300,3), (0x60618,3), (0x7f76,2), (0x186,2), (0x31860c,3), (0xc030c6183180,6), (0x8dea,2), (0xf555555555,5), (0x5555555555555555555555555555555555555555555555555555555555555555,32), (0x30c180,3)],
  #[(0x3180c6,3), (0xc1830c18,4), (0x618c30060c0630c18,9), (0xaaaaaaaaab,5), (0xc180,3), (0xc1830630,4), (0x180c618c03,5), (0x618c0600c31860,7), (0x33d5,2), (0x60c1831830c6030,8), (0xc19e,2), (0x30c6183,4), (0xeecc,2), (0xc1831830,4), (0x55555555555555555555,10), (0x1830c183,4)],
  #[(0xc3063,3), (0x180c6031830c18,7), (0xaaaaaaaaaaaaaaaaac,9), (0x5860,2), (0xc18c18630,5), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab,17), (0x79e,2), (0x31860c0,4), (0xff76,2), (0xc1bd,2), (0x5555555555555555555555555555,14), (0x618180,3), (0xfdd9,2), (0xc18186,3), (0xc18183,3), (0xaaab,2)],
  #[(0x186300c030c6183180,9), (0x3de0,2), (0x79e0,2), (0x8f1e,2), (0xc3180c,3), (0x3060c18c,4), (0x30c18,3), (0x60c1860,4), (0xf555555555555555,8), (0xaaac,2), (0xaaaaaaaaaaaaaaaab0,9), (0xc18c1863018,6), (0x63018c318,5), (0xc0600c3186,5), (0xc1818630,4), (0x3d5555555555,6)],
  #[(0x61bd,2), (0xc3060c60,4), (0x3060c60,4), (0x6030,2), (0xc6180,3), (0x1fdd,2), (0x30c0c063018,6), (0x7aaaaaaaaaaaaaaa,8), (0xf3c7,2), (0x630c6,3), (0x306031860c0,6), (0x3060c6,3), (0x7fbb,2), (0x180c183063,5), (0x3de7,2), (0x183060,3)],
  #[(0xc79e,2), (0x79e3,2), (0x18c0630,4), (0xc18c06,3), (0x318f,2), (0xc1bd5,3), (0x619e,2), (0xc063018c,4), (0x630c18183,5), (0x7aaaaaaaaaaaaa,7), (0x6f55555555555555,8), (0xc61830306,5), (0xc1830630618c0600c31860,11), (0x3018c063,4), (0x180c1830630618,7), (0xc030c6183,5)],
  #[(0x3cf1,2), (0x78f0,2), (0xf760,2), (0x31bd,2), (0xf5555555,4), (0x830c18,3), (0xaaaaac,3), (0xd5555555,4), (0x30c0c063018c,6), (0xf55555555555555555,9), (0xc30630,3), (0x3c7b,2), (0x18630c0,4), (0x183060c60,5), (0x18030c618,5), (0x3060c18c1863,6)],
  #[(0xc180c61830306,7), (0xc0c30,3), (0x183063060,5), (0x3180c618,4), (0xc18c060c1831830c6030,10), (0xdd86,2), (0xc060c18c,4), (0xc60300,3), (0xc1830c18186,6), (0x618300,3), (0x7aaaaaaaaa,5), (0x3d555555,4), (0xde1,2), (0xc3060618180c6031830c18,11), (0x60c1860c0c303,7), (0x18c3060,4)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .scan 142209675 280979908 163 2
private def z0 : Certificate := (decode 4096 (inflate 93 0x6bb3bc0ebc7ba05c178f5b05c6c7479e2e80f0f6965796bbe938f05598024fb0ca987192282acc07198b9823b0692c4e5b5d4c305dfb13c07aa01e785d9c75b8218360c782acc32ef01b02e8787ba0d8f059b1823b0660769372a1e56aceab0033cf6d531b657b04)).1
private def s1 : State := .scan 142209675 280979908 127 2
private def z1 : Certificate := (decode 4096 (inflate 116 0xe42f03d627ba3f62f00f54002e360bbec57673a3c1e3c1e079e07b6f2aa94b46fb762575ee7c2814647c1218ba9dcaa790af7fbb9513b6c2d6c5f6ea6d81c99cc5a71edda7b0303788c2d7a9f6ea61bc0fbc00d81743c3dd06c7d9bc6d81e01b3f653e8615c674737879e1503c07b4dc85e07ac4f747ec5e01e3db56185729bed638d)).1
private def s2 : State := .scan 142209675 280979908 101 2
private def z2 : Certificate := (decode 4096 (inflate 119 0xc285879845e0d06907ca975584c736d240601b6e6061c6a72c0f9c947b008663907cc1ba783c0f3c0f5c77c0f54006c36783ec50895fcb9706bdd4e2f0e01d5d00c0898320c617548a950b56a2e7e60304f64ddd9a50b0f308bc1a0d20f952eab098e6d8f54ad2b33506f934639591849832140a97c71f7b83c1cc6069f638aed19db00fb0d)).1
private def s3 : State := .scan 41098596075 81219667804 103 2
private def z3 : Certificate := (decode 4096 (inflate 90 0x20fbe955522919b77d8316785ac55ef733af1e000f7fbb959184983212633c0694b16ffd6915feff7b7a00cd44616cec46f00d4efa441860f80430c77d95e5aefbb018f4ab0c32df6ca0cb45de0da981411011c01dde83ba630022114cc434b1191bee77104)).1
private def s4 : State := .scan 260307675 506129932 43 2
private def z4 : Certificate := (decode 4096 (inflate 114 0x1e1b679e03da6e42f03d627ba3f62f00f54002e360bbc7b02862f276f15e1e3908f3c0f6d803bb831ebaa395f462e31e69b62f7d9dd9de1e554155caf6ea61e174a8005ce8f3c0f5df2f2b19f394689462352d8f9594f9c3c5e39c80e44b15c4f6eecfc374a86fd23476f781c36cad4899ae3be07aa10231b0c3c7a558c5df28)).1
private def s5 : State := .power 492075 915244 23 2 2
private def z5 : Certificate := (decode 4096 (inflate 135 0x7391917304760d25cefdea5318433e050c302fd77620f2cc7e76318783c7b90c98df282b89ddcc147d8ba20c30a1e44ab11f8b52554c740783c8de351fbf2e0f9d8cf8345e1c03aba018113065be5356996d3d94c005524b0e03002280c83443200c994da7906e78024e03958180d89834d8c0379152a170b85b813ef733a32f5f0a06ae4f07df4aaa9148c83e5f04861650f593e9581ebb)).1
private def s6 : State := .power 492075 915244 29 2 2
private def z6 : Certificate := (decode 4096 (inflate 140 0x7ba0f2d77ddc6b805586159a7473030e99898578e5e76a8860ceaa6c6b118f747d8a3b4181ae07e768d18eb06eac8018d41552cc1e661bade06b33c62fb9f0931be510c2c2bf38636f03ef003605d0f0f741b1f66f1b607806cf3dd6218d49d9e2e95000b9d1e78e74cd56b37b99d78f170db2b407912acc77fba781c36cc69c2a2f1b67459f0d2b3bd763171b7878f747dc1981be82a9663d4cbaee0ab)).1
private def s7 : State := .power 492075 915244 31 1 2
private def z7 : Certificate := (decode 4096 (inflate 116 0xb8d9f62bc73902ea912e87e760db3cf030d6e3503593c37878f7478f3c89b7730c3cf1b659d5a5f3b1818ebc9f261ef1155c3f014b33c89643f3b1986e8fb15e39cbd8f9a2a2f1b67459f0d2b3bd77e37030e0ede88b36fe675e5e03c7bad95d5ebb06b8d8c0c1bc055c5f3b1bc3cf1b653cb8be763006eaa66540aa59478de22ab)).1
private def s8 : State := .scan 492075 915244 19 3
private def z8 : Certificate := (decode 4096 (inflate 143 0x1d1e18df4aaa9148cdbbed72f1c3618563acec316b0c5a61f8afc5568714a4b01871ab6d296c0f7b99d1806a77d324181bc8a16ac4bbdcc77cc3e42df1ce48057b5d3dd45e28cc4c2a41343180718aa82abd5edd4f552f2314f44560c1c64060ad5bf9997e307e37eaa7a5f1f5b28c78b8dbd01678df72cc78ecde7582d8f9d8c63c3ceb0994f7aeb05833ab18ebd2b18eb0675e3c5de552cb99ea595e3d57b0d)).1
private def s9 : State := .scan 3555241875 7078880908 523 2
private def z9 : Certificate := (decode 4096 (inflate 114 0x263379b676d119e5806460c035562b26cc40a090c305bb960c9bc4e15248742281c3ab0606f4a5870bed07634e7037b8a55407575eca21858b28c20e6398c5cc11b834aa6a8063aaa16c083482212a0c70660c033c2e4bae854921d08931bf3c58884a831c10c19d55ba0c4a831c1a24cd60c6005900d98869620d63552c19f0c)).1
private def s10 : State := .scan 3555241875 7078880908 433 2
private def z10 : Certificate := (decode 4096 (inflate 117 0x6aba1a690a8af0bed07634e7037b8a554075741c420ec09770e151bb1c8a950b589bfc5148c8c3e38fbdc1e0e630370ad60c8444c3134ab4920d54c1c4007393183e3f04c77e70506844afe5cb835eea7178700eae806044c196f94d580d98aee3a52600c4c22f0683483e54baac2639b6920300db73030e353967cbf1d469180cfb5d)).1
private def s11 : State := .scan 3555241875 7078880908 367 2
private def z11 : Certificate := (decode 4096 (inflate 117 0x139ceda233cb00c8c1806aac564c30a321801250c47a9149e04a31cfc1fbb9811cb9482212a0c7066125e1c3e8b10848300dd2fbd480db8c72307eee9ec66ddf6b9482212a0c7066125e1c3e8b10848300dd2fbf033d8e2e00e763018490618fbdc1e0e630370ad60c8444c3134ab4920d54c1c40073931c662ede81d2b4af6d400cfb04)).1
private def s12 : State := .scan 6507691875 12751208932 67 2
private def z12 : Certificate := (decode 4096 (inflate 106 0x78f741b78f6c0784f215ef9c8c18d445542d7c9f6ec8e1f27d8657812f821bafbd4bb39f66f0a81e03d4ee9d06450557a1dee63604264f4dde59e0aad37b753109d04673f44ae2aefe06a86cbc0ef03af0f0f36ac1107c41874ec72c59865de3cd36c6b52c584a461d3b526d8110f1c34cc006796dab2f)).1
private def s13 : State := .scan 10345876875 20083730524 37 2
private def z13 : Certificate := (decode 4096 (inflate 107 0xf0c1f0a06ae4f07df4aaa9148cdbbed72f1c371c5d63d1e9606a77d2cd1ea0c4616b02fb7536cfbb39f66f0a81e03d4e8e4c6d5042b08e8ec061ccb23f36053e08575be720f189743a49da2ea7d7738835328cea9136358bce8b0d9f781ebaa06b21f9d818f747d8af1fa581822806f2263a03d756e6f128)).1
private def s14 : State := .power 12301875 23058244 31 1 2
private def z14 : Certificate := (decode 4096 (inflate 140 0x3a0c07b0ee756010c2f33ddccf84e82339f0c6120ab65f9daece30f1ed8f23b82ac0c7bc1cf8ac7863aaedacce8df3635a780f01fce479e2c4f17787b8f0559f153c0ff5b05de1ef038dbc0fe887a0305569bdba9b67de079a6d8bdf667a82b0b58e743a7ae87807fadbd2c5693dba9878af3a2c367de37ea1ac81878f7478f0f2ea88b76ff10c1feccc3c7ba3c7970e83c5cf01619e5d4cd73ab5d593)).1
private def s15 : State := .scan 12301875 23058244 37 3
private def z15 : Certificate := (decode 4096 (inflate 95 0x33d834760a3e0056331e390874f5d0f2ea81ab11edd4db78f7d01e0f1ef035603dba9e78db3a35b2b9bd763171b78795a80aac606f3d335cc7a6f4459e7b6f0f1ee8f1e79136eea5bdd1e0c37c00ae2f5dce1bcf52b18eb0594f332f83d71b3e1a9879b58cfaff5b54cd3e)).1
private def s16 : State := .scan 12301875 23058244 17 3
private def z16 : Certificate := (decode 4096 (inflate 160 0x7d90f1653787837250030299ecb98180d8d8215de4ff5d8300dd2fbd4a932618511550b6a17def290180eae838841d812ee1c2abe18b4d0801d688d296aa79fd03875683d1907f1aa8024f1df75a40d6a82430dc4fa386228279f430fcbf5d8dd1ffc460c3f65733e71990f6f0f06fe5e4cfa1d2ded3cf38788b8c18d4480aad11a837c2bdfeee56461260c80f6e30c6b4ec3f582f8f9d99a0dc53e26f802468e18c1d9e8b4155fe9581f3b1adec0f5d8cde34f)).1
private def s17 : State := .scan 307546875 576633244 31 3
private def z17 : Certificate := (decode 4096 (inflate 182 0x28ffe20e63200659d5edf3b00e0ede80d14f4ad7564c62e3b13dd06de3db01e03c7ba1a15ef03c2d609f6ec8e7119cfe587b5d33d45bd743c03fd6c17787bc0ea82b4a7e638d54a21d497ba6b3088746a2d8d2f07d763033a79e10e0f4455edf3b1bc3c7be87ecc6cf3c3ceb0606f2cc32ebb6b1d0db26030e99bf3a545bc336f781c2e75ebaa06c09f98c3c7bc1d0622edbf830f7d07bc055630378f4b2bd76babcc3146b8d9fe167c34b2be760186eaa6adfc3ccc9f165783363af0f7582c2f9d99a59e11861e7a9657b00)).1
private def s18 : State := .scan 307546875 576633244 23 3
private def z18 : Certificate := (decode 4096 (inflate 118 0x3d76436eed30fc57e2ab2437ca2185b77bba27b0ee032890185ab1cef733a333f96bbf5754e89deca3dc418472bcc31ec10b85f5dc1a5d0ea1b7a58abe20f4df712b0bd763173c8ff1559218eb7043727ddccfa6ef00d4e8e4dc629e99c15e988bb38c3c7818509860f8f9588eeecd3c5ce838d1be04563c740196759b5604581f3b1be55)).1
private def s19 : State := .scan 7688671875 14416008244 31 3
private def z19 : Certificate := (decode 4096 (inflate 115 0x5c78131c662e608ec1a4b9d939ea16c2c41e2312e8750f063d82168bebb033dd4f9cea9e2a2c030e315edf3b18c3c7be87ecc0cf3c3df5e3c379be3e58180c1828f801d2a2c619b7bc0e0e0408c15183b18183788bb6ff198ed9d66031e9657aeaf3429870767c34b2be760c0cf0166180c0c6a0ee4be76303d536d52b1e57b00)).1
private def s20 : State := .power 19683 29524 5 2 3
private def z20 : Certificate := (decode 4096 (inflate 180 0xb9d7aea6b9d8cebc78b8c3c78a90f6005a2faeeca3063032c70155c665a55431eedb838ecd060de81ac07e76839beceabeaaf61a5ace3dd0c181ba3c1ae08a00c36d70bbb9867b6aca1179c0cdb21f3d0678e1a74a8c221c03b82b0603060a3e00563d64c0edd4d3fb5e5d6ca79e1cf6f0f06e836ac7caedbac9e8fe55573b186fb2eb653c3c8531f7291d41f5f5af49dfde2e17045785f683b1a7381bdc52aa03aba0e2107604bb870aaf862d342006ad8114066260d07060de454a85c2d74079fbf60089ac9f4d6bb)).1
private def s21 : State := .power 19683 29524 5 2 3
private def z21 : Certificate := (decode 4096 (inflate 1 0x1f)).1
private def s22 : State := .scan 22326918975 44394825464 277 2
private def z22 : Certificate := (decode 4096 (inflate 95 0x52580c38d51258ab436a20fbe95551861eae26b500300443434c01c6b1b042d05e8f13e34f67957435aa085d73d1d8006ff74a1d69ed410b867a3c1e1ffda607a670556b4e7f64b77f4306f81411010ee34f4183788eebf2c0ebc25bd2c560c2ad0837c00b00c1e96fcf0c)).1
private def s23 : State := .scan 23180177025 46080704912 283 2
private def z23 : Certificate := (decode 4096 (inflate 85 0x189aad0e2949c17ea0aae45cfc196e304f64ddd9a5080c1e85b8c7ff5835378d3d9e0051f0c2b3a676300054e9bc69ecf03caad280315f8aad0f00c31ec30b164b77f65b9e2b0064726eec42c6aad142655dd034b63fab6078caa5806bbe1b0c)).1
private def s24 : State := .scan 25739951175 51138343256 277 2
private def z24 : Certificate := (decode 4096 (inflate 93 0x136c0c3ffb4c0183e1b0c2ba26763098f6269e898486891185abdc73f06000c60c95ffcc13d9377668306351223a58372b2309306428116a7c32c16ec57e2ab438a01b71042c7fcc13d93776216396416a71583fa25b042c4d3d1c755cd0180c8479346601baf6010c)).1
private def s25 : State := .scan 27446467275 54510102152 277 2
private def z25 : Certificate := (decode 4096 (inflate 92 0xa94c7b134f44c242f594430d21f77514015298f6269e89852cc2ea9642d5ec39f8300063064affe609ec9bbb341bc461714ca6061ffd9f4325355986461260c8033311f821580063835378d83b5411018198c3f5727e3aac018092185d52c587e580c780ac19f0c)).1
private def s26 : State := .scan 30006241425 59567740496 271 2
private def z26 : Certificate := (decode 4096 (inflate 74 0x32ff0a06ae4f07d68de94b00c6f7298187ff431da864a4c13cca6061ffd96c7e19c38c8c263d89a7a0306f2ac321d6ea9d378cc799d701800ab453fc015ed7500188a7f83caad14226c30877ed010ec22af7f04)).1
private def s27 : State := .scan 31712757525 62939499392 241 2
private def z27 : Certificate := (decode 4096 (inflate 85 0x124f641c3114ff74a1d1a30a1e94cc1fb750113c3ef7298187ff5eb28861629192a6f1a7b6a8668c316987e2bf155a1c531b0c2c0300063064affe609ec98612d8fc1346c08386229fe0f40f44300054e9a0f82183b110cc4a0c18a03aac7b0c)).1
private def s28 : State := .scan 142209675 280979908 241 3
private def z28 : Certificate := (decode 4096 (inflate 132 0x87ef8316987e2bf1550c5c216b00c6f7298187e0031415542d612ac9536e67a85c940709f803067588243add538399eb80c0055a2806c6982119a88b05d503d14dc6148c941cdf1f8221bddca63c477418004622a0396c08ad079887a072e3d37a66ac037ba2a0384b1e03ba0c00231150f40d590f0651202ab0601d7b28b0018011b006a61a568381aceb060bab2739eaaf4ade9)).1
private def s29 : State := .scan 142209675 280979908 181 3
private def z29 : Certificate := (decode 4096 (inflate 155 0xcf17b8bcf8ac807faec011baba1a680c31b560893e65924ddd9a50b0f0967ea8ba17a3f3d87ff304f64ddd9a5080c0696c02185764ced3ed5ae982700087d4be38f31d9e0af65fb7501e89848431098707a59055722e7e638343cc13d937766942c3cb6010c5d73257319e653030ffed30076dd29a3500f752aab90a0055a29fee943ad26030a1e070b5f13def1687d4a63d89a7a261210c3d6510c3687ddd2589afe5e588c8c0ceeadcc6c1bb8)).1
private def s30 : State := .scan 142209675 280979908 151 3
private def z30 : Certificate := (decode 4096 (inflate 169 0x74037830c0780f2360d7043d82bc01b54dedf7730c19a0ad995beee92cc61f52f88de0aaf55cfe52c6a0548180cb1d7115a80c003572783efa54f5ae9e0beee957a261210c63608fee67fedf82e943a35d681d7001fd8e8f6ba58c7980c190a076ac12401c1d9f0de1e60b2ea99d29729f6ea050678fe2301e0390b7a2b0601c6a816a2b8b676bf8fc11a93b9886d806f851e03c188a03cae407faee573101c1f7d2aaa30c3d0182ab4573fd0d3007731bc0e0af45ffd4fd2cae4186fe7)).1
private def s31 : State := .scan 11193230025 22269717008 367 2
private def z31 : Certificate := (decode 4096 (inflate 105 0x301f4a1d693051a46030c6533a18dc430acc59df1a7b3caba1a690a8af098067a52ad85a8a0063434c01c6a8018604c66ecf9443356c0c2d30071aa0061813103505550b5806261210c427f2c60043c6f33ae4d38860a348c0618006a6bbf9c141a10014f4060b2e9563cc6036ac7e8d23019efcf0c)).1
private def s32 : State := .scan 15878768175 31380055784 103 2
private def z32 : Certificate := (decode 4096 (inflate 109 0x18983d0b0f308bc1a0d20f952eab098e6da480c036dcc0c38d4e581d497c131c5c6bd65bc7801fb769ec8386229fee94383d01a52c5bedd4f6c4615feff7b7a00cd44616cec46f00d4efa441860f80430c77d95e5aefbb018f4ab0c32df6ca0cb45de0da981411011c01dde83ba630022114cc434b1191bee77104)).1
private def s33 : State := .scan 17440614225 34416835376 97 2
private def z33 : Certificate := (decode 4096 (inflate 91 0xc263d89a7a261210c427f2c60043f960c9bb3e1b8e2b3c676f18965fe140d5c9e0fbe955519f1f82430b207acb78f003cb5df7769a7c30e77df5c94c1c1aff7ee437966ea8127d833e05043043e4f8695463c7712b73c314b0301e44b00c45cdf002c18f7f04)).1
private def s34 : State := .scan 260307675 506129932 73 3
private def z34 : Certificate := (decode 4096 (inflate 139 0xc3de1187d3254db9c23d30c34afd763ce1cf215eff77298f2285ac8bedd4f3cd8018635be39c99cc5a712b033d754c89dbc5c757f2fce55e94043b78067aca0b106f9b1e44b08981d54cfd523c0287433c230036b5a8cc03619e0c60c07c08b28147b76b218e8b78074dde07a23057b4fc7a73a8b78f28019c72bcc33d64e0cc36ac7cb00f2b8dddcc3a22ae414159ecb4119f22187b024f1bc796a)).1
private def s35 : State := .scan 260307675 506129932 43 3
private def z35 : Certificate := (decode 4096 (inflate 180 0x1b19e0c603a05c28c181be5606d0354ac847faee32038c8c0df1f530fddd45af52eaa18ed174473b03000610a8af0bed07630057b2f82165ef47a2c1a112bf972e0c63079561897e60300142c3cc22f0683483e4de81c2dc2bf6ea037d2aaa452336efb5ca401e9142d7aaff16281eea9142d6e9ffa8df674480b9310608c03e0cc03787ad4572be70307837f11e1d3dc266b2187872e0d7ba9c5e1c03aba018113065be5356de3d7550c3a23eb2efac1713ebb03781c0fd801643ebb0f498c2e15e46c07141bd706fe7)).1
private def s36 : State := .scan 12828887325 25509680768 337 2
private def z36 : Certificate := (decode 4096 (inflate 103 0x3032309306428152f8e3ef7078398c0d70a52ac19a8d3c1f5b55a1c52938283422572b3d5296140d5c9e0fbe955522919b7300cf3385ab2132aeecd285879845fab00866ad8185a600e35400c303b30592c3ad260a348c06180f40f45308dd5d0d34a0ccd590f0c4261c0799cba5433ac1be1b0c)).1
private def s37 : State := .scan 12828887325 25509680768 271 2
private def z37 : Certificate := (decode 4096 (inflate 107 0x7c71f7b83c1cc606e15ae9f0c2cade8e189760a0d0895fcb97063187a070b5626e7f0eb49828d2301863299d8398e62379642d9cbf6ea018110d0d30071aa006181319bcda272db8c30c85f775178d3d9e55d0d3485457852567e7a185f73d1d812b9a7a261210c427f2c60043f960c1ed7618574ccecfb04)).1
private def s38 : State := .scan 15311897775 30292745912 151 2
private def z38 : Certificate := (decode 4096 (inflate 81 0x119cce4a9bc663aaa94ac5bf8a8517ee7c281465ecbe185d57bb9818bee7c24c6f94430b0af77450180cb45df77691819e230b59a7dba808e00eefbb8d75a675c850022d38f6d2e82aaae002370ada863b45831c1a632d801831b04)).1
private def s39 : State := .scan 413835075 797177524 67 3
private def z39 : Certificate := (decode 4096 (inflate 117 0xc0d0464316a39d458c7807fae3d31e58f6e26da89e299291830719226e6b101429775a44ac6033ef03c03af61a569e03e005631f3907582b0306eaa66b9d7b1f2b5261d2433cb15a2f6ef961118fdc8f805537c08cc31700c2852e8776558c0a64a46f2266032b57480e0c6eaa59865de7a561ec6f03561e018033d2de02cc07958df0d)).1
private def s40 : State := .scan 413835075 797177524 59 3
private def z40 : Certificate := (decode 4096 (inflate 114 0x1e03a231b101890442c71158f17cb088c6da3c061ec1247291874c6f2c584600eb7ae482df1ce4ce62d38f6b7a670559f150120034b6005721d6436c75e079e060e0d7c1803a0c4744077b98f0600f5634eb51604625d0efd2e17e763019d795a01df1e12d9420c1946754056619778f34c3d77c08ad269f199e6ccecaac3e55)).1
private def s41 : State := .scan 413835075 797177524 43 3
private def z41 : Certificate := (decode 4096 (inflate 141 0x1e3df40790ab0eeed30fc57e2ab2437dc618795faec7860304760d25cefdea531ec6fe18745faef9c8018a333f96bb831ebaa395f7d72530706be0c07dc5010ede019eb282c41be6c7912c226075533f545c0faec187837cd03120ac1749eee61dbe39705df1624c0bcc82216a87490198461b6dab5d375640c3d71b0cf18f84c9e9bd95eafced09d04660ecf979f6a31b004e2337058307190182acc3f00)).1
private def s42 : State := .scan 564410025 1112936704 127 2
private def z42 : Certificate := (decode 4096 (inflate 110 0x61ebb3bc0ebc7ba05c178f5b05c6c7479e2e9c782ab58fe230706bfdfe68f7545631d66339fcb5dedb5c08eb17915a049f0d2a63512030559861e2e7d9bc2a0780f699e6cfcf15819d163af03d7403a05df042c0cd8e8f3c0f6d80f0f4b15979afd0644cc01c922c3d812624861c64059860ad3ceb680379657b04)).1
private def s43 : State := .scan 564410025 1112936704 89 2
private def z43 : Certificate := (decode 4096 (inflate 100 0x31c1a9bc69ecf2ae869a42a2b150619e074a5d93efe1ebb3bc3c7b60b80795a01b1d06def0c3ffb4c01dc294ab3ecfe2d99c95378d9a555295cb7bfd6b90bc0f589ee8fd8bc03d5000b8d82efb1536e7c785ab5aef730a1a9df4c941fad2c85be7106f01ec3b906fdc30bacfce01dab02)).1
private def s44 : State := .scan 655935975 1288663552 83 2
private def z44 : Certificate := (decode 4096 (inflate 110 0x239c99cc5a71edda539bcaad29a7588398c3e4fb0898186f3382bd3106171b781f7673ecde1503c07b4cf781c1571c589472bdc1af8301f02822f6b278e42f03cf171df3635a780f1eb5d4ed1e2190b7c73923dcf169bebb1ba034119cf8607b712ca0066c75e079e2e3be489593289dc15630ab6a600595e03ccde9)).1
private def s45 : State := .scan 655935975 1288663552 61 2
private def z45 : Certificate := (decode 4096 (inflate 117 0x3cab7066125e1c3e8b10848300dd2fbd4a9326ab4266c3089c57130a90466bd9b034dc0117604966a80870f73d8ec7171c73b3db1d06def0bc5c6cfc3e8698038d50030c098cde6d9d8b0f6058e2b1267630cbfc281ab93c1f7d2aaa452db4a57a0f58bc7ba0d8fb378db03c0367ecac5ce4783c3c3c87eae4e18f4c30ae5b7dac5cf5b)).1
private def s46 : State := .scan 15254325 29287808 61 3
private def z46 : Certificate := (decode 4096 (inflate 152 0xe20ceb65e2faec180cafb03c85d4faee680c30e3154c31eaf63e661edb1e01e3c3dd06de1e745ab0452d1dbd50d96823218dc15dceee66b86d95a01df1e15082265f6b170a3c1e3db60c00d6a3303078f78930fce660f540f2ea552c0de5946bb2d463618783d50d9498df282b89ddccd73a3c1e3db63c03d6d55b8dee63618783d50a24459818bc61158c3f3a18677c0f543656a3a544f1415987aceb3f0b1d0e9ea7a62c6cd756e6f10d)).1
private def s47 : State := .scan 15254325 29287808 53 3
private def z47 : Certificate := (decode 4096 (inflate 133 0xc3c49f61dc1ec02185c67bba6a8ccfe5a7527dfc10acc3a399d5807bf8c5ce83a1e0e0d1e854b73c596faec3d3cc22d17e7630509bdaf39dfc0d50d9682dacf0cbbc7989b82b2b53359c224f4dde01a9cde81c1569c5419e01f068f4c61f2796dc4be5f5d80e133e2ba5f38675e56800c39944f8eab05bdcc6c06052cdf002b29f39899f1980d503cb9fccf14f3dd54de912b1be55)).1
private def s48 : State := .scan 15254325 29287808 41 3
private def z48 : Certificate := (decode 4096 (inflate 194 0x2e06301a4d549271da69f7b99d1926eecd285879845e0d06907ca975584c736d240601a6e617540e950b5a0bdee63be4de3d0a0c443d5cf630322ec096c30ae93ace062796bbc1b532f8219afbce400ce395ee0d7c7b9e87492decf869823b58300dd57fa82adcfad95e3cdeaeb7733eec8141ffcc13d937766942c3cc22f0683483e4c3fd42e16b827f898764ef6f7298187e025b2f8636a76f141e5aefbb8d700ab0c2b34df6b173a1d66031e69a15209a18c1f712b35ddcc146bac577f19b78f00f834780d2637dc53cf3604c4c7582db56085717aec633e)).1
private def s49 : State := .scan 14659406325 28174871296 41 3
private def z49 : Certificate := (decode 4096 (inflate 92 0x78a35c6c33c63c610ede0180f5c68cfcc018c8fcd8163ae2867e63065ba4f4d8471d5938aba0f08b07b636089b775f0780084c9e9b3261d9e0ac69fc5a360061cca260cf49c6a330afb0eb70ea22b5d593c4c4243a00f4b156d3f1450038c59f9f470e07c357b02)).1
private def s50 : State := .power 492075 915244 31 1 3
private def z50 : Certificate := (decode 4096 (inflate 162 0x1e061918f06f126072402bd8015ce747e9cc61f270c1be5080874c9bd03564de3d705643d8ead7540e0aae47b755ed52ca3c36c0b58300d57400600710da4541800bdc5e2b318dcc664039580231250c30215b4065b8010e0180236060018c1906aa45c0708875b987079b1826d8f301825d390661e40000346400c097302494641c43013693c6a72c0904280c008a4c46f4a85c2e170b85c2e16ac5d3fdba8f9363ef7078398c0d15061bf54796fe707f0034545f4ab)).1
private def s51 : State := .scan 782891325 1530287968 59 2
private def z51 : Certificate := (decode 4096 (inflate 115 0x6da3d0a0c443d5cf630322ec0a269453ac5eb8fa1eb60bbf62780f5403cf0bb38dabaa544ecf1c85e079e2e3be6c6b4f01e3d6ba9da3b021327a6cc9876782b1b58bc378f34db17beceecef1edc4b25f5d8783174a80021d24ed1753ebb18186d8f7430022837962b186cfbc0f34d03619e0c60c0f7998d5003f983067552cef12f)).1
private def s52 : State := .scan 18206775 34779272 59 3
private def z52 : Certificate := (decode 4096 (inflate 98 0x317c0f5436541912f87e76061bc3de1ba1edbd9321f8a7a0cf1c0931d01e0f5d5e63c0f4b28f86958c0189e833c702d1c383de69f1651e3d71df03c7b6f40d583747d88f75b2b1bc3c7879d60ac3c1baceceac3c1bc3c79752a9667879b3caa561eba9554b79b54b2ea66bbcdf00)).1
private def s53 : State := .scan 18206775 34779272 47 3
private def z53 : Certificate := (decode 4096 (inflate 131 0x78790a9007a22f0c418c3c787ba018d6f8e72402bdaea768e675e3c03d764031adecfb8b968f5f60425bd9305dfc636cad00d9f326f4cd763f3b0f30f21c6965014261d9d563019b78f6dedc9efc6bd97a606142db31e44b45f9d8c63cad3cd81b293863706ea88618e874f5d0f00f063d65089a3c3a3552df96c3ebbea58af1ce43cb18e806030e5b004c00cf4ab1be4c633e)).1
private def s54 : State := .scan 18206775 34779272 41 3
private def z54 : Certificate := (decode 4096 (inflate 125 0xf1d98c3bfdedee53036381e958b3fc2fce553c856d65baa2ea3ddcc018a7954b6e2a618db1904d0c7198b9823bfa82b03103c06626cead57b75301890d0602ab45dfc0d50d90f1e06300e3258b08b0df5e314f3cd81b263634c0de59f45ab0436564f2e140a018113065be5230a240e0ace4fdfe151c8efbb9591849832140a9031eb5d8615df75907d60ced5)).1
private def s55 : State := .scan 827178075 1576965412 43 3
private def z55 : Certificate := (decode 4096 (inflate 179 0xf1e10e96958a75995d0f067ac9beefe300f1e1ee80635be39c9a7c10c7510cbbf9c80e42f2bcc33d6e97e768d54a21d4941753ebb18af0795a79b03a2de1eca0aea77731d00c061d301f1f33001871da0f9980cf3db54c6d95ecbcc28f98d4a2190eacbcb05f5dd5e2518db37a58ad27fd660c3a603e3e5663bba7b6d564ab0121a0c895a8f6ea05193061c77f4ad07fd6683788aceb6668ccc1872d8695c0eee8f440675bd1f00aa6f8026334f173a7a02b03030f08b30c3cdaa59752a960606f2cc36db6a99d37e7)).1
private def s56 : State := .scan 21159225 40270736 47 3
private def z56 : Certificate := (decode 4096 (inflate 130 0x1f3918472bcde962b55edd4c46aa510c86e0cd51630f0795a79b0364de962b89edd4187bc374a803e3e5623bbb234c33c896618e421d3d7481ac5c1982ca3edacc0c4d284c3dfa46b21b6f781c36c7baf6045643bbb34f173ece22b0304529e98e861162e788aae701e3df407aea88e69e2e780b051e554c33cb758334665a55433df5e31b61eeb08679b5536dedc9edb75b)).1
private def s57 : State := .scan 492075 915244 29 4
private def z57 : Certificate := (decode 4096 (inflate 153 0x1b63a19e0c788b35c6067806e961e03c4a7b173046e83225b91e7f653dbea235c54cfde2e746bed2fac778f233248745681ab93c1f7d2aaa452336efb5ca4110605ab1c92e67ad806b7d4b156b37bd48c2e15e46c07ea83b051f003f5f40114b3c95bcaa5833eba5b0faec72fd2a9651ee01baac665f563cdec6f1f2ce543063683ce588530f08ab060f4b75b4c00e14de80ac030de558f4aa661819d5aea58bab5f0fa0add58de558c5df02)).1
private def s58 : State := .scan 10345876875 20083730524 61 3
private def z58 : Certificate := (decode 4096 (inflate 133 0x693185c2bc8d800311e061be1a6dbec1a4a608a030c7e72b6260cde88c95838cd7f56ba5623bb9806f9a06db0af775163a03ad99efbc48ce7e486f9415c8747e981b415b2b006474f406a4abd681d7019408347818617540de5880c67e4861c64897bc589302f3209a18c3d335874e636380ca99e552b00cf4b788e8a132a31833130a9001a893355f13aa56f268e30036b53cad6a)).1
private def s59 : State := .scan 14110250625 28038824704 313 2
private def z59 : Certificate := (decode 4096 (inflate 89 0x3b754e9bc69ecf2ae869a42a2bc26f2aa170b97033b134f44c2421884fe58c00181bebb0c3076269e8984843109fcb1800375552957ffb7e0ba50eb49828c9ed2803fb4c01c6b8f059e80c07d287468c28755570180c0346660de81ab30e3780ac0df0c)).1
private def s60 : State := .scan 14110250625 28038824704 241 2
private def z60 : Certificate := (decode 4096 (inflate 104 0x8443ad260a348c0618ca6760e6398c5cdf71861b4beee92c4e5734f44c2421884fe58c0087f2c193763cb294ab666a22bfee943ad260a348c0618ca6760e63e3d29ba3ffae9f2309306428152f8e3ef7078398c0d15e3d295c539f830012e3054e9bc69ecf2ae869a42a2bc2679571c5e63d1dbf71)).1
private def s61 : State := .scan 16398399375 32466007552 157 2
private def z61 : Certificate := (decode 4096 (inflate 79 0x5fb254de34f67957430f605048615d033bcce4a9bc69e833c79e8615d774789d3be992a680e832c85abcaef7e181a9df4c9062d50c714ee2f4efa599bd33ae002370af7ce460c6a2447458a8aeec7b2f2c41a1e6f2aa3e5f04)).1
private def s62 : State := .scan 23262845625 45747556096 67 2
private def z62 : Certificate := (decode 4096 (inflate 92 0xa2c1a112bf972e0d7ba9c5e1c03aba018113065be53569930e5b9ec739f983c31f121f8afc5568714a4e0a0d0895cae106780c2e16b147bdcc77caf706bfdf0c597b504544ede28caf706bfdf0c5b60ab2e2a79e6c00cb824f4d8471d58f031d5d0784583d9eb5d)).1
private def s63 : State := .scan 381358125 737863808 71 3
private def z63 : Certificate := (decode 4096 (inflate 112 0xf5000114b1c458d3f30a180114f21d6a31b00bb5d52c56318780c3795907590030c7a5533d4580de3c03ec51e98f2f0905754fc30c307c01cb590cbbc79a6854800d4499aac0d2d333cd81096f2a96f3363a01815f60792470eac5819f0d2b180074c1ec02c11b9f27a02cc831bcaa98679e5c2eadcbd4ac3d758dd7b02)).1
private def s64 : State := .scan 381358125 737863808 47 3
private def z64 : Certificate := (decode 4096 (inflate 124 0x6183ff88c1807831176f0f6085a4faee7078183050e867846000de5ff150d0a19b6eb1042d07d76301e0dfca7830a3cae63a3c6001d3a7e8d8d3e821bab2183f2b032e3bbeeed30fc5597352c85ae4bedd478f0f2814f1e1ee80635be39c900a3eba5d6faec0eaf37b7530c0e4232bdc18d8de0305571bdba8307955eb593cb9800cf996a61b60f1dc53f0d)).1
private def s65 : State := .scan 455169375 876213272 67 3
private def z65 : Certificate := (decode 4096 (inflate 98 0x61291874f311f6ad6436cfd9781df1983b1eb84b7b98f7d188d5a8f55160532523791330195a79b05d5e68ed0554cc33af1efb90db58df1f3045a3600f54b650f9a3fe630cf8021a82de81b30c7258b46c00de912b1814c30a1e06cc0656a7c833d335df02478050faf183d8df0d)).1
private def s66 : State := .scan 455169375 876213272 53 3
private def z66 : Certificate := (decode 4096 (inflate 141 0x11578b850c1e55a667f8f604264f07eb4cdf53f304636d1e0350667218ad8f733e821983c0191d9db9880c0623d31b1c0d71c5f2c2231b68f76559380600646636ac08b0630607a66ab9001d799fcb4e98c1e9141575c540a0e86c781afd7e763183fd71e98c3e4f1d01d6e085e6faec3d3c004506f9325dfe35520351206b71f9d8c0675e568077cc695a781e80acc32ef1e69a22b0e0158de3d754b18f58)).1
private def s67 : State := .scan 455169375 876213272 43 3
private def z67 : Certificate := (decode 4096 (inflate 125 0x1e79b1a7381bdc52aa03aba0e2107604bb870aaf86007faa52ad587f6ea3ec524cdf7b7b94c0d8e070b5625dee6746182bfdfef6f4075b86332775a00379e018c8fce553ca0c0e0abce2a7a9030874c9872d8f962686300e3207f6fdc8ed504305446e8f06b82292b830c53d115631def29635bd838c81adb8b12605e6400696c0b47270f2cdab5d6de70fa55)).1
private def s68 : State := .scan 528980625 1014562736 59 3
private def z68 : Certificate := (decode 4096 (inflate 127 0xc2395e8a3d650571bbb981189743a87833d41570bf3b4262d1b007a9eb282ba9ddd3d01860de552c1bedab30c0c6d95a01df1e0186f4cd763f3b61e43a00f4cda9ac4618d86cfbc0f34dd9624fde018a675a06cca731a9e66031e99e7ac9cc61f168d83e3e5b0faefa962bc7393d2258b8060306f40566036aa6eb6609830e3bfa5875b5fd400a7954cc3dd60b14f)).1
private def s69 : State := .scan 12301875 23058244 43 4
private def z69 : Certificate := (decode 4096 (inflate 156 0x7830f0f740a33934f31df60d91c85a8b08f774f4074cc4c2a4006f4c8e5230e9e623f60973da7d042b1835d069035604e89dc43216f60e3258ae77fd613a08cc1f35055d2fced400c48683115847061676f4b1661f80218781898832bec0a24895e8ffacd284c3df981861e88ac0313061dc1606f2a95832ed7540556300600e0fad1be4fe267f34f8b00c060dd54ad752de02cc0018e214fa32f4ad3e300dd7a567a958c6061ea6daa9e5531d7b0d)).1
private def s70 : State := .scan 12301875 23058244 37 4
private def z70 : Certificate := (decode 4096 (inflate 130 0x2e1f29e0dfc40619d54fac40622ec0c18f600580351154c03795a9f042b11f38fd2c18cf6c7433c3f26398c3e4f2d8f97c1eeea2d0f070661b565070bef120d1e03498df2843521ea6781c159af733a3c0d3918472bd140618dab042b35ddcc30657d810993c1cdf042fa7d7734064586f015830718b7912b00d8790c98df282b89ddd3d019e96f0361c6a89afb82ac6ed5)).1
private def s71 : State := .scan 12301875 23058244 29 4
private def z71 : Certificate := (decode 4096 (inflate 133 0x1a63c30eece141819e6d58122276f171b9e9e5607aefa9fc47c00ac63be41cde015e45f856b06422272db895810ff5d800310895fcb9706bdc78193e8615d7b3bc51ff3c5631d1d82e1418601ae3e8489565bbfdd2a00030c8e7957434d21515e17da0ec69ce06f714aa80eae838876617a54d6a0f0f74030fddcac8c24c190a054be38f3180dabaa86158c33b5fcbcc3513f6bc3e55)).1
private def s72 : State := .scan 9533953125 18452263808 61 3
private def z72 : Certificate := (decode 4096 (inflate 115 0x187837f2edbe72a060deb8719f980c73187c9f0cc09f410f97de241a3d3187c9c306fb8a1a9030eb405614158bbe3f04404858d84558367f8f3049e9bbc0301e235c7dbde52c399647e6c0a7c10aeb777484073289fe9611c1edc6c10992e82339f0c0f6e25f2faee0d2e8750e7be9b04b831d48019e66b0fcc70616767957811f)).1
private def s73 : State := .scan 11379234375 21912063272 43 3
private def z73 : Certificate := (decode 4096 (inflate 132 0xfe2f261108a0de22ad2bbdcc312634e6a46f941befbc48ce7f2c03ac410ba0f7730e659f9245bb2b0a049e3a1e912ae57326f445570619b6dab1f821580eeebe0f0c1209a18e3317304760ccf81410c57db7c9e9bbc030f6ba77a8cc2bec084b1b7f608d80187fbb030fb2b00c46c00c399647d2574bbba7a03a603e1ba36351154de81ab0618f31830de552b065daea88ac3811f)).1
private def s74 : State := .scan 307546875 576633244 23 4
private def z74 : Certificate := (decode 4096 (inflate 104 0x1833cac2f5d8c0ce867866bcc1f3b1bc0cf0899e3f8bd81186fa3c37f11e1d378b8e280d700dd3d1182ab45edd4f0f0f2fa88ac0cebe561edac631e31d1f24afb0213270c0de0adc9f980c1168d80228f5941caa3301baac7b022b4560f426181e44ab51f8a294fd199d54b781df0180f2db54df1f)).1
private def s75 : State := .power 19683 29524 5 2 4
private def z75 : Certificate := (decode 4096 (inflate 197 0x36f332b43c31b0cf06063c4558067866a02b08987b5ffb2b2ed663d74bf4acbb59f3b66f030af1ea5f27bba8b7670a0c0cf36ac08f97d9a7f118300f0622edeb118dab04b046c07ea0db1d1e0cf4c498006a41bcb84f773006eaa61b6dab0243521ea67914157c7d6ca0df4aa5ab7532ef64d67c2f38c0601ae01bf94f06f06079550556a2f58ef1e6241ae087b05787837ce5e0de0c03c3c0384b0d8fe53c180c0374037a4c6170af5d503a52b46ef733a0c300e7ec10c5516f035c6c33cbaa02d5bf99836cf3c18182bc3c1be045c1f3b19e3c7e9581ebb18cf8d6bb)).1
private def s76 : State := .power 19683 29524 5 2 4
private def z76 : Certificate := (decode 4096 (inflate 1 0x1f)).1
private def s77 : State := .scan 564410025 1112936704 193 3
private def z77 : Certificate := (decode 4096 (inflate 82 0x61800587771aeb40744b7f1423e80696e78b063836647b2f2b4560d1d07c00b00c31b56c07a5bc4745170018e0d25cec9c0f0182c8581ef00af650588343f805530bb3d260844d8c19d636fcad15834b4cf2c5662a2bd586a035304)).1
private def s78 : State := .scan 564410025 1112936704 163 3
private def z78 : Certificate := (decode 4096 (inflate 108 0x839bf12375634e7f7b9e00353022e91e8e03927b25b2854732c906bf441860f8217ddeee92c4c074803634c117604b61b293059d60187ac334736e1d99bd2c5b83def1600677ef523d4155af7f142bdf391831a88aa82ab56ef78b43f9ec60645d814482c9626038558e02ab8c81a7d600f2a99f1f821806fe7)).1
private def s79 : State := .scan 564410025 1112936704 127 3
private def z79 : Certificate := (decode 4096 (inflate 124 0x7844cf1fc4603c07216f454181b63a19e01803b847ff507959e33bf2430dd7d83300c2e38a035c03789079812b07c00ac099dc6e4d4937c7d89cc95cc4191760532d45601c929cde914b9801837c34ac0300baa03a501c501ae01bc4adcc3ada0b9800b337b2628d406301bd01b56505f03d1f9ec0da6246f22564c8063d8121a723788ac0301e80c2d638d)).1
private def s80 : State := .scan 83303868825 164948934656 151 2
private def z80 : Certificate := (decode 4096 (inflate 82 0x3254d07c0a085648cec0748c95347baa2bb067706bf64a0fd685bff110730c4be9920c53e186e5faeeae808b4e3dbb4f641c3114b842db3880c302efbbb4c3deb0c2c46671edda7b2db0590b03df391be8a6e301831a7c601baac7b0c)).1
private def s81 : State := .scan 655935975 1288663552 157 3
private def z81 : Certificate := (decode 4096 (inflate 104 0x65a2efbbb48c0df0d86272770f6057fbfde92bd7545601c23bfde6f44774c600443d50737ca0ac0031c19806781c859e6fcf15a2a0c01ec32b16b6c164ac69cc5a712b989bf3d120050a2ecf8f96233381ec00b0631ec1347363031a73169c03e5f12000c18d4f40bbe3e58833001e554f79ba928)).1
private def s82 : State := .scan 655935975 1288663552 103 3
private def z82 : Certificate := (decode 4096 (inflate 163 0xc5c2830c035c6c7435be280696c359dcc00c8fb110cc4bd25cc8500c015298f600cf5aebe3980031c437b94c0d8e07055d03def16879833bf7a94c6119a964156adf6ea022787de80226d5821580724f641fd286f7457b2ab9cf129fa360611560c0f2aa94b35f9d8312e0c45d9f5b87490018bee41ac803fd42dd388018600d4efa59a3dd581431053b87b02bfdfef6f5eb0c2b00e11dfef300cf2282d2c011d83496274499ac00709b0d0606acc5079577082b1dab28)).1
private def s83 : State := .scan 62344426275 123477398528 157 2
private def z83 : Certificate := (decode 4096 (inflate 89 0x17af850357279695618c4e6538316987e2bf1550c59f4a10d473cc7edda7b20e188a7f83d2c85ac9bedd403024361ddda61f8afc7674a359fdef37dedee52316380c2d5800baf720c3d97c122d0fe7b181917605307b9e3043f7d44f342308ac183d4df0c)).1
private def s84 : State := .scan 67927509225 134372463104 151 2
private def z84 : Certificate := (decode 4096 (inflate 83 0x683dbb4f641c3114ff467d30c634ee9df4c953407419642d5e57f106221eae7b1819176053257ff306a63f0c2d8bddd140600f61dc0653e185601c23bfde928306f3382d2c011d834973ac61edc4b1199c7b5bd2c55d90019a80acdab5d)).1
private def s85 : State := .scan 930513825 1815844096 97 3
private def z85 : Certificate := (decode 4096 (inflate 102 0x24d3c857bfddcac8f6616b52fb7624c098c3e4fb0caf6a085947bb98732cfe5800c3c26ea8127c330dab2f4044f2d6d55d94186f2a9583d11dd4706000904d0c7198b9823b06601bf54d09dce2afe5f9b037080874c9872d8115b85e38695a0e675bc060b2101cc83037d780daabd86d83a928)).1
private def s86 : State := .scan 74608903575 147376249856 87 2
private def z86 : Certificate := (decode 4096 (inflate 95 0x5c0630600c3d0156a6f58e3ff74a1d1a30a1e5905658fdbb126066fbdbdca6061f1403512590b5635def0e924e23317304760d25cefdf8055861d6fb2bde01a9d1c9bc82156385b8b11c2aff7fbcde99c16280c01ec353712c41a553c0619e58ac8be267c5603af4ab0c)).1
private def s87 : State := .scan 15254325 29287808 67 4
private def z87 : Certificate := (decode 4096 (inflate 149 0xc3f13dba98678f95e8f6ea3ec537f9caa790af78053d0b5c27dbb12605e6413431c662e60b868a7157f2f5204589a18eceab95e119f04b046c01388ce7e4916c26eba731b1c0654cf2a9583cde99ab236009c0f4aa56dc70dbcab51bdcc6d5330c5ce8f0030e87838347a1418884506f2282af38b12605e641343187a66b0e98187a5531b7a66ac9c032dd27a6db5593800a79bd2c908f5d52c58b9d1e008e0c07b002db54df02)).1
private def s88 : State := .scan 15254325 29287808 43 4
private def z88 : Certificate := (decode 4096 (inflate 194 0x6cf3c0dd1f191bc45923f6ea7860de8a83036c7433c0300ffe201e2e0b5410eabf5d87bc33800af3c3133c7f1180191d97531f6d73001ca89f1dfc3f6ec4a2600a94c6113547e78c21f774962603a459a3d4155572337a83030df71949827994637a500c084300303781c5001a986a1806dea52ad03ac79bea44bd3eb60c60678b85790961b0edaab4bb75300678b85790967c7d31e16f030675b2b18c0cf38c03e0cc094c3f15f8aad0dbd3382aed1fe27f4b15a2f6ea7861740c4ba57ff304f64ddd8858e16fe1ffd6143bdc265f6b173a3c0eea88aac3f0d)).1
private def s89 : State := .scan 52453718775 104059581824 193 2
private def z89 : Certificate := (decode 4096 (inflate 93 0x1dba06ad8c1e88c158a3f6ec48014c95ffcc13d930c1ebaa2b2467600da7b20e188a7f8f50b5610e7e638341cc710dee53030f8a07955a55ecfe0d0fcbfc2832282c7bddcacd40f752ac90606f11d1018011bca4633128875ba3dd58fca6aa1837c3500186f6e69f0c)).1
private def s90 : State := .scan 57151066725 113241309632 167 2
private def z90 : Certificate := (decode 4096 (inflate 82 0x2cb1c8efbb959184980628781e9481a88d667254db9efe18576dd1d8c00a145fb9f0a075a670b66e200063834973bf7a94c7b006f24322d0fe7b1819176053257191bcb375cf606d29cc36aca101f78b662056003001877058061eb0c)).1
private def s91 : State := .scan 782891325 1530287968 103 3
private def z91 : Certificate := (decode 4096 (inflate 82 0x38803d8773ab00861799eee61ccb3f96bb833b3baa049f60c781e8a6f1e8506221eaa7c121c068cc5cc01837ca1011c018f600583183e3f04893000d481843b78f594182131c8437a45f60f44560c147ca347f7eb6e47abd2a9607bda)).1
private def s92 : State := .scan 782891325 1530287968 73 3
private def z92 : Certificate := (decode 4096 (inflate 130 0x61b61805c2839243ffb4f8216ccf47ab453fdd2875b6b8e4d4443959184983200cdc410aeb19d9fa66b25f9dbc0e033a32490e8ad03572783ef99e55861d13eee90ce62d38f6ed3d9070c45263449142d6c5ffac2b6bc99cc5a71edda3d618c49dedbe72a9e42bdfc7d14de3d0a0c443d5cf635aa090e034662e608ec1986d59795807080646b811f890027c9e96689efe7)).1
private def s93 : State := .scan 1110613275 2156314864 67 3
private def z93 : Certificate := (decode 4096 (inflate 146 0x66def0380c121b0eeed30fc57e3b3a51aeb1c7b0ee41819c081431f93b8d80215838347a1418887aa892282adb8a86a40c21dbc036e0c1098e7277e56e146f1b230cbb5d522ae0781837d7f52c4188e72673169c7b769899f431a93b7860e0d1e8506221eae7b18183799d71633f31832dd27a6ef00d4f8243a496f60e3222b0931be0060cc1beba58e4200c118db47a636382c862a37d7dc1593806000ceaa6f4459f1f)).1
private def s94 : State := .scan 18206775 34779272 59 4
private def z94 : Certificate := (decode 4096 (inflate 97 0x1319f3c68e3741f54aa5643bb9871a9f1819f0d4c31daa830f50558c6f0380c719cfe5a74c6fd570433f30472bdc1af8301f5d2bbdddd2101cca27d58fc3a48f69f410b1c84018231b661b560560a2d6ec11bc22df26036aaf4cc3173a3c011c1801a9f6067c010c7bb82b3a3e7)).1
private def s95 : State := .scan 18206775 34779272 43 4
private def z95 : Certificate := (decode 4096 (inflate 140 0xf5d9c77670a0c0cf00dd2c3c078944c1941552c85fe287c4ffe609ebd6505664cef95130651266ad09cfcc131ec01a8933559e35003000625c60a9863310491caffe636aca2c16ec550606c0b27ed00c6a22aa94d4c4030f06093dd9c2830361e87d49415df33b039fb44ef6ea78fd115643dbc1f65bdcc287433d4ae67774f6daac600c5c2bd2b39ddcc060a1d3d01624fcc10e0f798306781acc3f00)).1
private def s96 : State := .scan 21159225 40270736 61 4
private def z96 : Certificate := (decode 4096 (inflate 130 0x22a7892c760d25cefdea531ec5b616c9c4781c0608750f07068f42a5b9e2badddcc30662615209a18c038c554155eaf6ec49817918a7a22b060e334478cc158c61ef08c5183088642dec755415953f304636d1e988df7518006a4abda47d8a63d6552b5d4b7c9818794455f52c54c948c3a63799fa98109636fe24c17548959d1600dd7a56f21600cf52db58c61ef0d3cb758)).1
private def s97 : State := .scan 492075 915244 47 5
private def z97 : Certificate := (decode 4096 (inflate 83 0x4180cf08701da5ac7544558301844db75b2c0c18f115661ec701c1cfac07a5bc45592a06b82294fd19851f005e954b00c060ceb0bd2b4f8b280063f53ebb036115830cc16eb08063ab5d4b7552ce0f415bab18c3c7a959ea59752b0f75b)).1
private def s98 : State := .scan 492075 915244 41 5
private def z98 : Certificate := (decode 4096 (inflate 130 0x61970669806f061bcaa582faee4cf06f4b4aa5753bba7a0f2db5650674181802bc84b0d867b6ac090d10b1c067a3d8170c60c143a19ef039ed3ec1096f405bd0366b8506060307a5a552e27d76008a07a5b002b11ddd45831e5d50155c406f22564a9bda0ad9a2a2067843bf686884f8b030d4c08b28078378196380aac02bc0c1be0146430f4aa56060de22b31fc00ced5)).1
private def s99 : State := .scan 492075 915244 29 5
private def z99 : Certificate := (decode 4096 (inflate 131 0x6c58e867831a7c5733bb99e1837cd1e0de96c08e15178b8186c33c63cde0c37956c03755db64ade5b2fced400db79560d77c0ac1301baac1aef817977056378c5c678e4206461b63a19e01807ff100f3ac410debf5d8f0df643c594de1e0dc9478374300dab0282159d7598c00df52c5683fea3c1bf94f2ea81b75ee673f2a962e1461e06e8f06b8228015e963b4b3ce3f4b33e)).1
private def s100 : State := .scan 12301875 23058244 37 5
private def z100 : Certificate := (decode 4096 (inflate 120 0x31e1bc1b9e8f06e9ec980dee67478183c1b9e80cf6d5e03ab26014f0619e5534d46603755835df02b04c1ea86f218229d9563c53d0607ff1194f6cd1e281e0db0e5b002b09ddd3d019e960cf37c7cb1f130b85783781ab260f55ec36c10961d6cc0c30f48958f0304ab1f186f2a9c53f33ade073dfde8e1c3d801bcaa5601c6a5a552db54df02)).1
private def s101 : State := .power 19683 29524 5 2 5
private def z101 : Certificate := (decode 4096 (inflate 106 0x795a1e18daa8f8015976b3e720cf81f3b18c3c78619e0c784616b1c6c143a19e10e07835df1f2c035c1140f5c157f130b857aea88ac21c0f82185f5015ab7532e30307a5a552b09ddccd73a7aa01e060307837430de22b91f9d803231e0dd0de42b11ddd45831e0df70564c1eabd979581ebb18cf8d6bb)).1
private def s102 : State := .power 19683 29524 5 2 6
private def z102 : Certificate := (decode 4096 (inflate 68 0xd33cd9e552d672b43c30319e6d550d658c1b63a1a7c5e5f3b1e06063ab03cb7c9818f0cf03035c6c33df9cce83030057a5837954b1416f445563c870180eac1bee4f75bd1b051e5b6ac7cd6bb)).1
private def s103 : State := .power 19683 29524 5 2 7
private def z103 : Certificate := (decode 4096 (inflate 5 0x1a679b54d6bb)).1
private def s104 : State := .power 19683 29524 5 2 8
private def z104 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s105 : State := .power 19683 29524 5 2 9
private def z105 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s106 : State := .power 19683 29524 5 2 10
private def z106 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s107 : State := .power 19683 29524 5 2 11
private def z107 : Certificate := (decode 4096 (inflate 0 0x0)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s21.Closed ∧ s76.Closed ∧ s101.Closed ∧ s102.Closed ∧ s103.Closed ∧ s104.Closed ∧ s105.Closed ∧ s106.Closed ∧ s107.Closed := by
  have h0 : s0.Closed :=
    checkCertificate_sound z0 s0 [] True.intro (by decide +kernel)
  have h1 : s1.Closed :=
    checkCertificate_sound z1 s1 [s0] ⟨h0,True.intro⟩ (by decide +kernel)
  have h2 : s2.Closed :=
    checkCertificate_sound z2 s2 [s1] ⟨h1,True.intro⟩ (by decide +kernel)
  have h3 : s3.Closed :=
    checkCertificate_sound z3 s3 [] True.intro (by decide +kernel)
  have h4 : s4.Closed :=
    checkCertificate_sound z4 s4 [] True.intro (by decide +kernel)
  have h5 : s5.Closed :=
    checkCertificate_sound z5 s5 [s4] ⟨h4,True.intro⟩ (by decide +kernel)
  have h6 : s6.Closed :=
    checkCertificate_sound z6 s6 [] True.intro (by decide +kernel)
  have h7 : s7.Closed :=
    checkCertificate_sound z7 s7 [] True.intro (by decide +kernel)
  have h8 : s8.Closed :=
    checkCertificate_sound z8 s8 [s7,s6,s5] ⟨h7,⟨h6,⟨h5,True.intro⟩⟩⟩ (by decide +kernel)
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
    checkCertificate_sound z14 s14 [] True.intro (by decide +kernel)
  have h15 : s15.Closed :=
    checkCertificate_sound z15 s15 [] True.intro (by decide +kernel)
  have h16 : s16.Closed :=
    checkCertificate_sound z16 s16 [s15,s14,s13,s12,s11] ⟨h15,⟨h14,⟨h13,⟨h12,⟨h11,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h17 : s17.Closed :=
    checkCertificate_sound z17 s17 [] True.intro (by decide +kernel)
  have h18 : s18.Closed :=
    checkCertificate_sound z18 s18 [s17] ⟨h17,True.intro⟩ (by decide +kernel)
  have h19 : s19.Closed :=
    checkCertificate_sound z19 s19 [] True.intro (by decide +kernel)
  have h20 : s20.Closed :=
    checkCertificate_sound z20 s20 [s8,s2,s3,s16,s18,s19] ⟨h8,⟨h2,⟨h3,⟨h16,⟨h18,⟨h19,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h21 : s21.Closed :=
    checkCertificate_sound z21 s21 [s20] ⟨h20,True.intro⟩ (by decide +kernel)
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
    checkCertificate_sound z29 s29 [s28,s27,s26,s25,s24] ⟨h28,⟨h27,⟨h26,⟨h25,⟨h24,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h30 : s30.Closed :=
    checkCertificate_sound z30 s30 [s29,s23,s22] ⟨h29,⟨h23,⟨h22,True.intro⟩⟩⟩ (by decide +kernel)
  have h31 : s31.Closed :=
    checkCertificate_sound z31 s31 [] True.intro (by decide +kernel)
  have h32 : s32.Closed :=
    checkCertificate_sound z32 s32 [] True.intro (by decide +kernel)
  have h33 : s33.Closed :=
    checkCertificate_sound z33 s33 [] True.intro (by decide +kernel)
  have h34 : s34.Closed :=
    checkCertificate_sound z34 s34 [] True.intro (by decide +kernel)
  have h35 : s35.Closed :=
    checkCertificate_sound z35 s35 [s34,s33,s32,s31] ⟨h34,⟨h33,⟨h32,⟨h31,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h36 : s36.Closed :=
    checkCertificate_sound z36 s36 [] True.intro (by decide +kernel)
  have h37 : s37.Closed :=
    checkCertificate_sound z37 s37 [s36] ⟨h36,True.intro⟩ (by decide +kernel)
  have h38 : s38.Closed :=
    checkCertificate_sound z38 s38 [] True.intro (by decide +kernel)
  have h39 : s39.Closed :=
    checkCertificate_sound z39 s39 [] True.intro (by decide +kernel)
  have h40 : s40.Closed :=
    checkCertificate_sound z40 s40 [s39] ⟨h39,True.intro⟩ (by decide +kernel)
  have h41 : s41.Closed :=
    checkCertificate_sound z41 s41 [s40] ⟨h40,True.intro⟩ (by decide +kernel)
  have h42 : s42.Closed :=
    checkCertificate_sound z42 s42 [] True.intro (by decide +kernel)
  have h43 : s43.Closed :=
    checkCertificate_sound z43 s43 [s42] ⟨h42,True.intro⟩ (by decide +kernel)
  have h44 : s44.Closed :=
    checkCertificate_sound z44 s44 [] True.intro (by decide +kernel)
  have h45 : s45.Closed :=
    checkCertificate_sound z45 s45 [s44] ⟨h44,True.intro⟩ (by decide +kernel)
  have h46 : s46.Closed :=
    checkCertificate_sound z46 s46 [] True.intro (by decide +kernel)
  have h47 : s47.Closed :=
    checkCertificate_sound z47 s47 [s46] ⟨h46,True.intro⟩ (by decide +kernel)
  have h48 : s48.Closed :=
    checkCertificate_sound z48 s48 [s47,s45] ⟨h47,⟨h45,True.intro⟩⟩ (by decide +kernel)
  have h49 : s49.Closed :=
    checkCertificate_sound z49 s49 [] True.intro (by decide +kernel)
  have h50 : s50.Closed :=
    checkCertificate_sound z50 s50 [s48,s43,s49] ⟨h48,⟨h43,⟨h49,True.intro⟩⟩⟩ (by decide +kernel)
  have h51 : s51.Closed :=
    checkCertificate_sound z51 s51 [] True.intro (by decide +kernel)
  have h52 : s52.Closed :=
    checkCertificate_sound z52 s52 [] True.intro (by decide +kernel)
  have h53 : s53.Closed :=
    checkCertificate_sound z53 s53 [s52] ⟨h52,True.intro⟩ (by decide +kernel)
  have h54 : s54.Closed :=
    checkCertificate_sound z54 s54 [s53,s51] ⟨h53,⟨h51,True.intro⟩⟩ (by decide +kernel)
  have h55 : s55.Closed :=
    checkCertificate_sound z55 s55 [] True.intro (by decide +kernel)
  have h56 : s56.Closed :=
    checkCertificate_sound z56 s56 [] True.intro (by decide +kernel)
  have h57 : s57.Closed :=
    checkCertificate_sound z57 s57 [s56,s55,s54,s50,s41,s38,s37] ⟨h56,⟨h55,⟨h54,⟨h50,⟨h41,⟨h38,⟨h37,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h58 : s58.Closed :=
    checkCertificate_sound z58 s58 [] True.intro (by decide +kernel)
  have h59 : s59.Closed :=
    checkCertificate_sound z59 s59 [] True.intro (by decide +kernel)
  have h60 : s60.Closed :=
    checkCertificate_sound z60 s60 [s59] ⟨h59,True.intro⟩ (by decide +kernel)
  have h61 : s61.Closed :=
    checkCertificate_sound z61 s61 [] True.intro (by decide +kernel)
  have h62 : s62.Closed :=
    checkCertificate_sound z62 s62 [] True.intro (by decide +kernel)
  have h63 : s63.Closed :=
    checkCertificate_sound z63 s63 [] True.intro (by decide +kernel)
  have h64 : s64.Closed :=
    checkCertificate_sound z64 s64 [s63,s62] ⟨h63,⟨h62,True.intro⟩⟩ (by decide +kernel)
  have h65 : s65.Closed :=
    checkCertificate_sound z65 s65 [] True.intro (by decide +kernel)
  have h66 : s66.Closed :=
    checkCertificate_sound z66 s66 [s65] ⟨h65,True.intro⟩ (by decide +kernel)
  have h67 : s67.Closed :=
    checkCertificate_sound z67 s67 [s66] ⟨h66,True.intro⟩ (by decide +kernel)
  have h68 : s68.Closed :=
    checkCertificate_sound z68 s68 [] True.intro (by decide +kernel)
  have h69 : s69.Closed :=
    checkCertificate_sound z69 s69 [s68] ⟨h68,True.intro⟩ (by decide +kernel)
  have h70 : s70.Closed :=
    checkCertificate_sound z70 s70 [s69,s67] ⟨h69,⟨h67,True.intro⟩⟩ (by decide +kernel)
  have h71 : s71.Closed :=
    checkCertificate_sound z71 s71 [s70,s64,s61,s60,s58] ⟨h70,⟨h64,⟨h61,⟨h60,⟨h58,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h72 : s72.Closed :=
    checkCertificate_sound z72 s72 [] True.intro (by decide +kernel)
  have h73 : s73.Closed :=
    checkCertificate_sound z73 s73 [] True.intro (by decide +kernel)
  have h74 : s74.Closed :=
    checkCertificate_sound z74 s74 [s73,s72] ⟨h73,⟨h72,True.intro⟩⟩ (by decide +kernel)
  have h75 : s75.Closed :=
    checkCertificate_sound z75 s75 [s57,s35,s30,s71,s74] ⟨h57,⟨h35,⟨h30,⟨h71,⟨h74,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h76 : s76.Closed :=
    checkCertificate_sound z76 s76 [s75] ⟨h75,True.intro⟩ (by decide +kernel)
  have h77 : s77.Closed :=
    checkCertificate_sound z77 s77 [] True.intro (by decide +kernel)
  have h78 : s78.Closed :=
    checkCertificate_sound z78 s78 [s77] ⟨h77,True.intro⟩ (by decide +kernel)
  have h79 : s79.Closed :=
    checkCertificate_sound z79 s79 [s78] ⟨h78,True.intro⟩ (by decide +kernel)
  have h80 : s80.Closed :=
    checkCertificate_sound z80 s80 [] True.intro (by decide +kernel)
  have h81 : s81.Closed :=
    checkCertificate_sound z81 s81 [] True.intro (by decide +kernel)
  have h82 : s82.Closed :=
    checkCertificate_sound z82 s82 [s81,s80] ⟨h81,⟨h80,True.intro⟩⟩ (by decide +kernel)
  have h83 : s83.Closed :=
    checkCertificate_sound z83 s83 [] True.intro (by decide +kernel)
  have h84 : s84.Closed :=
    checkCertificate_sound z84 s84 [] True.intro (by decide +kernel)
  have h85 : s85.Closed :=
    checkCertificate_sound z85 s85 [] True.intro (by decide +kernel)
  have h86 : s86.Closed :=
    checkCertificate_sound z86 s86 [] True.intro (by decide +kernel)
  have h87 : s87.Closed :=
    checkCertificate_sound z87 s87 [s86] ⟨h86,True.intro⟩ (by decide +kernel)
  have h88 : s88.Closed :=
    checkCertificate_sound z88 s88 [s87,s85,s84,s83,s82] ⟨h87,⟨h85,⟨h84,⟨h83,⟨h82,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h89 : s89.Closed :=
    checkCertificate_sound z89 s89 [] True.intro (by decide +kernel)
  have h90 : s90.Closed :=
    checkCertificate_sound z90 s90 [] True.intro (by decide +kernel)
  have h91 : s91.Closed :=
    checkCertificate_sound z91 s91 [] True.intro (by decide +kernel)
  have h92 : s92.Closed :=
    checkCertificate_sound z92 s92 [s91,s90] ⟨h91,⟨h90,True.intro⟩⟩ (by decide +kernel)
  have h93 : s93.Closed :=
    checkCertificate_sound z93 s93 [] True.intro (by decide +kernel)
  have h94 : s94.Closed :=
    checkCertificate_sound z94 s94 [s93] ⟨h93,True.intro⟩ (by decide +kernel)
  have h95 : s95.Closed :=
    checkCertificate_sound z95 s95 [s94,s92,s89] ⟨h94,⟨h92,⟨h89,True.intro⟩⟩⟩ (by decide +kernel)
  have h96 : s96.Closed :=
    checkCertificate_sound z96 s96 [] True.intro (by decide +kernel)
  have h97 : s97.Closed :=
    checkCertificate_sound z97 s97 [] True.intro (by decide +kernel)
  have h98 : s98.Closed :=
    checkCertificate_sound z98 s98 [s97,s96] ⟨h97,⟨h96,True.intro⟩⟩ (by decide +kernel)
  have h99 : s99.Closed :=
    checkCertificate_sound z99 s99 [s98,s95,s88,s79] ⟨h98,⟨h95,⟨h88,⟨h79,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h100 : s100.Closed :=
    checkCertificate_sound z100 s100 [] True.intro (by decide +kernel)
  have h101 : s101.Closed :=
    checkCertificate_sound z101 s101 [s99,s100] ⟨h99,⟨h100,True.intro⟩⟩ (by decide +kernel)
  have h102 : s102.Closed :=
    checkCertificate_sound z102 s102 [] True.intro (by decide +kernel)
  have h103 : s103.Closed :=
    checkCertificate_sound z103 s103 [] True.intro (by decide +kernel)
  have h104 : s104.Closed :=
    checkCertificate_sound z104 s104 [] True.intro (by decide +kernel)
  have h105 : s105.Closed :=
    checkCertificate_sound z105 s105 [] True.intro (by decide +kernel)
  have h106 : s106.Closed :=
    checkCertificate_sound z106 s106 [] True.intro (by decide +kernel)
  have h107 : s107.Closed :=
    checkCertificate_sound z107 s107 [] True.intro (by decide +kernel)
  exact ⟨h21, h76, h101, h102, h103, h104, h105, h106, h107⟩

private theorem close0 : (State.power 19683 29524 5 2 3).Closed := allRoots.1
private theorem close1 : (State.power 19683 29524 5 2 4).Closed := allRoots.2.1
private theorem close2 : (State.power 19683 29524 5 2 5).Closed := allRoots.2.2.1
private theorem close3 : (State.power 19683 29524 5 2 6).Closed := allRoots.2.2.2.1
private theorem close4 : (State.power 19683 29524 5 2 7).Closed := allRoots.2.2.2.2.1
private theorem close5 : (State.power 19683 29524 5 2 8).Closed := allRoots.2.2.2.2.2.1
private theorem close6 : (State.power 19683 29524 5 2 9).Closed := allRoots.2.2.2.2.2.2.1
private theorem close7 : (State.power 19683 29524 5 2 10).Closed := allRoots.2.2.2.2.2.2.2.1
private theorem close8 : (State.power 19683 29524 5 2 11).Closed := allRoots.2.2.2.2.2.2.2.2

end V9


namespace V10
private def dictionary : Array (Array (ℕ × ℕ)) := #[
  #[(0x5555,2), (0xaaaa,2), (0x55555555,4), (0xaaaaaaaa,4), (0x5555555555555555,8), (0xaaaaaaaaaaaaaaaa,8), (0xc18,2), (0x1830,2), (0xc60,2), (0x630,2), (0x555555,3), (0xaaaaaa,3), (0x6183,2), (0xc318,2), (0x55555555555555555555555555555555,16), (0x8630,2)],
  #[(0x618,2), (0x618c,2), (0x3060,2), (0xc183,2), (0x3063,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16), (0xc18c,2), (0x1863,2), (0x3180,2), (0xc306,2), (0xc618,2), (0x3186,2), (0x555555555555555555555555,12), (0xc603,2), (0xaaaaaaaaaa,5), (0x183,2)],
  #[(0xc18c0,3), (0x18c,2), (0x1860,2), (0xaaaaaaaaaaaa,6), (0x30c,2), (0x5555555555,5), (0xc31860,3), (0xd55555,3), (0x60c,2), (0x60c18,3), (0x618c3,3), (0x63018,3), (0xfdd8,2), (0xc6031,3), (0x180,2), (0xdea,2)],
  #[(0xf5555555,4), (0xc186,2), (0xc3186,3), (0xc18c0630,4), (0xf55555,3), (0x618318,3), (0xfbb0,2), (0x630c,2), (0x61830,3), (0xd555,2), (0xc030,2), (0x60c60,3), (0x6180,2), (0xc180,2), (0xc060,2), (0x30630183,4)],
  #[(0xd5555555,4), (0x79ef,2), (0xaaaaaaaaaaaaaa,7), (0x18630,3), (0xaaaaaaaaaaaaaaaaab,9), (0xfeec,2), (0x7aaa,2), (0xc18c060,4), (0x618c30630183,6), (0xf3c7,2), (0x186,2), (0xcf1e,2), (0xc31860,4), (0xf3de,2), (0xf555,2), (0x7eec,2)],
  #[(0x3de7,2), (0xc60180,3), (0x18630c,3), (0x5555555556,5), (0x60c6,2), (0xfbb3,2), (0x3030,2), (0x618c03,3), (0xc063,2), (0x306,2), (0x3d5555,3), (0x18306183,4), (0xc18c063,4), (0xaaaaab,3), (0x3c78,2), (0xbd55,2)],
  #[(0xc1860,3), (0x7aaaaaaaaaaaaa,7), (0x180c,2), (0x1860c0,3), (0xaaaaaaab,4), (0x180618c3,4), (0x5555555558,5), (0x6f555555,4), (0x618c30,3), (0xc181,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab,17), (0x79e3,2), (0xbd5555,3), (0x830c18,3), (0x601863,3), (0x618c30630183060c60,9)],
  #[(0x7aaaaaaaaaaa,6), (0xfdd9,2), (0x60c18c1,4), (0x60c306,3), (0x19ea,2), (0x8dea,2), (0xc18c0630c60180,7), (0x3f76,2), (0x37aa,2), (0xaaaaaaaaaaaaaaaaac,9), (0x183060c6,4), (0x180618c30630,6), (0xf79e,2), (0xc1831830,4), (0x18c3180,4), (0x3d555555,4)],
  #[(0xf1e3,2), (0xf766,2), (0x618030,3), (0x7aaaaaaa,4), (0xc31860c603,6), (0xc1860c,3), (0x6183180c18,5), (0xc31806,3), (0x6018630c18c060,7), (0xc78f,2), (0xc3180c,3), (0x555555555555555555555555555555555555555555555555,24), (0xeecc,2), (0x6f5555,3), (0x60c3060,4), (0x3180c0,3)],
  #[(0xc300,2), (0x30c618,3), (0x3fbb,2), (0x1bd5,2), (0x863018,3), (0x60c18c1863018,7), (0xc60318630,5), (0x3183,2), (0xbc1e,2), (0xc303,2), (0xc1830c18,4), (0x7f76,2), (0xf1e7,2), (0x9eaa,2), (0xc030c618,4), (0xdeaaaaaaaa,5)],
  #[(0x180c618c03,5), (0xaaaaaaaaab,5), (0xf760,2), (0x60,2), (0x555555555555555556,9), (0x6183063,4), (0x60de,2), (0xfdd860,3), (0x30c6183180c18,7), (0x180618c30630183060c6,10), (0xc31860c60,5), (0xf1ef,2), (0x6181,2), (0xc3060,3), (0x30c0,2), (0xc0630c18,4)],
  #[(0xc3063,3), (0x3060c306,4), (0x3d55,2), (0xf55555555555,6), (0x60c18c1863018030c,9), (0xf1e1,2), (0x1e78,2), (0xc030c6183180c18,8), (0x6f5,2), (0x3180c018630c,6), (0xc3180c018630c,7), (0x63018c31806,6), (0x186300,3), (0xc18c0630c60,6), (0xaaaaaaaaaaaaaaaab0,9), (0xc31860c603060,7)],
  #[(0x6018630c18c060c1831830,11), (0xdd80,2), (0xc60300,3), (0x18c306,3), (0x3180c6,3), (0x55555555555555555555555555555555555555555555555555555555,28), (0x181,2), (0xc378,2), (0x318f,2), (0xc1860c18c0630c60180,10), (0xf767,2), (0xc603183,4), (0xde3c,2), (0x3180c183,4), (0x3060c3060618,6), (0xe78f,2)],
  #[(0x31ea,2), (0xc3063018,4), (0x8630c0,3), (0xdd86,2), (0xd55555555555,6), (0x30630c,3), (0x8786,2), (0xc6030,3), (0x18630c18c,5), (0x6183180c,4), (0x186300c030c618,7), (0xc61830,3), (0xc180c61830,5), (0xc0600c3186,5), (0xaaaaaaaaaaab,6), (0xdeaa,2)],
  #[(0x5bd5,2), (0x6f55555555555555,8), (0xf783,2), (0xc18dea,3), (0xc618c030,4), (0x378,2), (0x3de0,2), (0x79e,2), (0xcf78,2), (0xde7b,2), (0x18630c0,4), (0xc3180c018630c0,7), (0x603,2), (0xc1830,3), (0x1bd,2), (0xc3060c,3)],
  #[(0x618306,3), (0x618303,3), (0xe7bc,2), (0xf555555,4), (0xc180c,3), (0x600c31860,5), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,24), (0x1fbb,2), (0x1bd55555,4), (0xc31860c603060c18c,9), (0xcf555555,4), (0x1e3c,2), (0x30630618,4), (0xc18c06,3), (0x1830c183,4), (0x55555555555555555555555556,13)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .scan 426629025 842949241 163 2
private def z0 : Certificate := (decode 4096 (inflate 89 0x1e5d581d78f740b82823c3db05c7893c5341e1e8aad13fc1bb5be1b7f8e1650063bf7018d4e8e1650280f26ffc70b82b30c17c780f01f50479e2bcf1754077c0c8c621bd0559865de0360534f1e263c167b6e90785373a1e5f0f55d0033cf6d531b657b04)).1
private def s1 : State := .scan 426629025 842949241 127 2
private def z1 : Certificate := (decode 4096 (inflate 109 0xdef36018ebca081d014d3c03c3c0fb5b0f352230711eb8b2ba6e6d6ff5c1f872930303321ea15a8eb7140703856894426d283035c22aad4be05e17ee070ad00697c062aaf33e046e83f4b01e03cbe79b00c75e5040e80a69e01f008715c673637879e07bf407bcf49cc579ee8ff33c03c7b6ac38ae537dac5eb02)).1
private def s2 : State := .scan 426629025 842949241 97 2
private def z2 : Certificate := (decode 4096 (inflate 136 0x3c47e3f09304498d06318035f18f8f1900c089832c1820c4afd752006ba7df0007be0d1018d7f8b0e8715980ff5dc1a6e03926b430c0945c93d42a2219fe7637860312db6d480724d6861812894cf6fb5790c498d4a060300dec01ca2adacb67161cf13faec19edb4a1bd818844665400606660d098ffbb165e33d54f1379e44a360cf6da50dec0c422332a003033306848f78a630fe300f40)).1
private def s3 : State := .scan 780923025 1518406939 43 2
private def z3 : Certificate := (decode 4096 (inflate 108 0x7d0406c0a69e3c5890f6733003679e5c15ea840e2afecd9e1bdc9a401ac3055c87dba9818a78074b7806335c82ac10ae57c60628350405251806984093355034424c0c18636045a4faec62e1f95f0074b91ae6ee3cb5b0d9f411e3d6a6477771e92874f535eb022caf2d6c3679ee806361878f4ab18bbe0102)).1
private def s4 : State := .power 1476225 2745763 23 2 2
private def z4 : Certificate := (decode 4096 (inflate 118 0x3cf3f27e62f2ec8d6407f8871581755c4c1f2390865857377b03021b371ec94b3f71e5ce547a81b053d1e5707cec6743422c73e300c2259988488180690c2785689500019560c48a7a3089d6695cb90c24c124f84a4018f9f5a5010c84982c41e8f7da2b158ab213fca467d7e9f1c76b1011d83da61f3ad746643f3e29650f553e9581ebb)).1
private def s5 : State := .power 1476225 2745763 29 2 2
private def z5 : Certificate := (decode 4096 (inflate 112 0x8498efdc06f47a0ab64fb750710936c0037591aad67ca460c6db1797c0d71773c6716f03598633dcdad54c57550c78bd2c0780f2f9e6c031d794103a029b4e871d725fbbe3cd816b6f03cf2eaa13b2e2efaf506a08175479b1715e3dd1f5ea08f5df253853f38bcb5fe8acef5dc5398f747e0d981b63e75663d4cbacf564)).1
private def s6 : State := .power 1476225 2745763 31 1 2
private def z6 : Certificate := (decode 4096 (inflate 102 0x7879e783ea0bc780f64a5723bba1a639c0c33eb0bb9bcf14d1e3ce4e5d5f3b3f8c785b570321a7261ef64e7434cf1e595dccc3747d7a83505ec94d14fce2f2d7fa2b3bd76314618187076f42d9b8133af2821e3dc9caeaf5dced87f865bb99ae3e63ded85c5f3b18178661ed9e552ca3c6f64)).1
private def s7 : State := .scan 1476225 2745763 19 3
private def z7 : Certificate := (decode 4096 (inflate 102 0x3570988fd7e9f1944524fff60d15e281405bfd707e1ca3670e69514f2e0606c243fed060e0af69660a677396db208f59b46801fde842e323780d10aedd4ca69f8c3799f032e31e0606f015baa998cf0c6aeb4b3c619d07b22ca65c6c7b621d58c75e958c73933af356552cb99ea595e3d57b0a)).1
private def s8 : State := .power 36905625 69175513 23 2 2
private def z8 : Certificate := (decode 4096 (inflate 108 0x8937a8caf4f9d8c6c7467361311fafd3e38ed62023a18bc7d95cb7d162aaf84da1873b6a74cb35ac63d574e371461ed8f6d8c7935430c6c70f9920f003a313b82d57e763060bfa378f2b95edd4c065df504052731126f6fad1101be84629e79b02d6de01e4e4a58d7060cf0b56378003780b33dd5f8215d9ebb)).1
private def s9 : State := .power 36905625 69175513 29 2 2
private def z9 : Certificate := (decode 4096 (inflate 102 0x67c731ce4b03e7633f47afadc90192bc2ccb8c869c422b2039dcfa2d3087438de1f7730e11653d40d5817c0d36bc60bb522b51c44516ad33b9e5aff0476d565031e948a3b74a13b2e281430301831e96ccd94f630f36bf2be1eb4223d17a292874f3df438eb3965196b6f4058e9ed99581ebb)).1
private def s10 : State := .power 36905625 69175513 31 1 2
private def z10 : Certificate := (decode 4096 (inflate 130 0x2b309a8d20f5446cdc5c60ca572f4a0f2ae91aeeea58f01831b6cc0ac0383b7a02c30795b6698a4a78787b60bbfcc780f1ee96f03c60399308e19b243cdb7898d6099b1ab5042d37d76374f534f00f1e1ed82effdbcdab0430d3de6c367d0479e71ebbe015353e3031ccdafc9eebda9a1f1818a68f339643bb753117884c1314d1e3ce4e58a68f5d4aa619e5d4cd73ab5d5a1)).1
private def s11 : State := .scan 36905625 69175513 37 3
private def z11 : Certificate := (decode 4096 (inflate 81 0x1b6a4a1d3d4d3cbaa06ac47b7537e963a78783c7baf6cdf71eb8fd14985ab9be763031d7941ad15b4cf54db31eabd85279eebca0878f2eaae8dfa7086186e725657aec600c37954cd5a4dd2c7ae3fd26066d633aa9560c3db54cd4e)).1
private def s12 : State := .scan 922640625 1729919263 31 3
private def z12 : Certificate := (decode 4096 (inflate 140 0x1e0dd0d5a2ca3c32e3bb5be1b2fa151013a7e8e6a311a600ce4fa43bbb99aefa82029398c052e0aad17b761f91c84d669022f27d77149c6459f2570d56870c0f42d5edf3b18c3c7b63a7afe60f43ce73a659865d77063a1ac70d9b8f64a74a7b7867ccdab9d7aea81b025863884c65f0b76e060d311bd7460336aa61bcde85c35bc0ccb832609b7752e8cac6f065c0c697aa9585f3b181ea9b6a958f36c)).1
private def s13 : State := .power 59049 88573 5 8 3
private def z13 : Certificate := (decode 4096 (inflate 97 0x1f96003c1bf79e9bd64a564d0336899ee4e58d32b5d50b6b9d8cebc18306be8bc6065c2bc8937a6083c65520e63bf7023a7a8ab0b36788d6426b08988f6085a2faeebcf147c21861e85ac030c1af960ceb78f2b032e30cb8e7030cfac2ee78d59eaba1e3d2cc32ef2b4c0d6bb)).1
private def s14 : State := .power 59049 88573 5 4 3
private def z14 : Certificate := (decode 4096 (inflate 210 0x4fe33af2928c89318183143c0d5af7d145a31c06f42e8839d3dcf2db718636385751cda19218d803a313063d60871a7f5695cbb0ab236007ad7e08585f3b18e9e3c66a31e4fccd2385751d571307b4c3e3570595dc0707b4a186fa1066c24e9e8f307943f80b5cec6787b0579291ba3c1ae01807836c300b8f5f1f030deba843ff058c0c9460d5a617f9db5a18604a2e48782ad00fa730559811990e8e7de380de4772c067190d3884566b32f81c15cabf6edb6133ad746643a3601bfff0706032ad3d318020f308221a5c60860018c0019c9ecc608600182ea59f521d0e7d515bc660fb317e3378cd0d6bb)).1
private def s15 : State := .power 59049 88573 5 2 3
private def z15 : Certificate := (decode 4096 (inflate 82 0x17e3363f59e11a005eb751f90c4acfff1dcdbfb09a8dbfd70798438cf9201e8309b430a1e031558a7f8376b7e28039d8aac93fd383426a36fcfc167d51a46e2085831802490cba42d58006364cad468aae6ee6f0f03e7289aa9f4d6bb)).1
private def s16 : State := .scan 426629025 842949241 193 3
private def z16 : Certificate := (decode 4096 (inflate 118 0x2123c0783218788344ad1343687ddcc095568ae91a2d5a55835f83f44300799e474484005c28c8949a687d0fbba7d1301f5c0d93b375c0d302c18030033d574028785ef8072261cb860c6ba40d983fe0c4c0d109f4be07588fc9cb0600c568c17882c998112b4c3ee9015642437392c180f4ab1ec94b10689061bcab06bbcaa560796e4f04)).1
private def s17 : State := .scan 47636304525 94141230218 103 2
private def z17 : Certificate := (decode 4096 (inflate 95 0x46c1932e321a7108ac80ec305569aee2ef1e002f5ba8fc862460c2832ac18ac443a0aafb2b8eef7ec832af84da608c2ea85c559d9bddf625397ebca81f008718f2403ddf625397eb818f56a54e9e7a63846a65f0bbcceef70737956090f00644629e81b001861ceab2611c)).1
private def s18 : State := .scan 52321842675 103251671852 97 2
private def z18 : Certificate := (decode 4096 (inflate 91 0xc25109b4a0e71aeac486c7260c48a180063000606fe2959e34578a30c1eb83f0e5260606664309864927860d621a9dc5681fd763d70a034184da4f2690e39e4a8f73cb6dc6f23df6b63bda8c33e386089477b431afe920e600c61c0f1e58062318d2c18f651c)).1
private def s19 : State := .scan 780923025 1518406939 73 3
private def z19 : Certificate := (decode 4096 (inflate 110 0x196b6030e137add47e43123061419560c30dab8b53515e280cf7361311fafd3e21e8f455939b3de432fa5bf621836c8e1cb2547b9e58183d82182453363006d95301cee37d081ab224c1752ce731c31b1d661e031e181d1cd46234c09a410aeb777498072b89cbe06ac8a03e010233a0e440395fe8b063a01626fb3)).1
private def s20 : State := .scan 45935693325 90879263774 151 2
private def z20 : Certificate := (decode 4096 (inflate 82 0x23bb49e44a360cf6da50decb118dab8b2b16e6d91e6c2623f5fa7c71dac47e2d7545dbff3ba00ee6c6c3155897fa7060c61fb129cbf5e55a361d021c9ca2cef53ba98470b063006a3f8c0c6c10b1219fced867aa14998112fd181eb1c)).1
private def s21 : State := .scan 1241505225 2391559573 61 3
private def z21 : Certificate := (decode 4096 (inflate 81 0x10798ef7532f91d1063717186389c930af63880a2dad80cfb5832952db654cf126d81ea06b08d4d2a60c78a1801d1cd0c50eaaa21adee63a5818f72697c2d6716181ea039f561e060cf8026312661e031e30f6f40633786f5936d30)).1
private def s22 : State := .scan 1241505225 2391559573 43 3
private def z22 : Certificate := (decode 4096 (inflate 108 0xf1ed8e9e1e51efbc2b44a2136941ce35d5800dd7ecb26fb753d56fcc5e5d91ac80ec713b84555c97e52f06003adeefb128ba48e0ae4cd8631f31de8603d44004672d2f91ac20e63908c50f1e5644980f52b5860ae09618f8e3060f59e0c6b82aceedd4c01b6abc9130d863db6408cdfb1bdb770678f2ccfb00)).1
private def s23 : State := .scan 1693230075 3338847808 127 2
private def z23 : Certificate := (decode 4096 (inflate 100 0x65ad8f98a681d03f2d581d1f3b6186e811c5c517936f6f50a0ab30fb75310898ef6cb2b19ce6385847bb99ae0adeee87fa82263135ef17a580f01e5f2690441edb56075e3dd02e03dd02a60cc03781f4101b1e46ab8fe82e0b3004762e0f8119bd9170f42d9860be3ce4e80379657b04)).1
private def s24 : State := .scan 1967807925 3866034304 83 2
private def z24 : Certificate := (decode 4096 (inflate 97 0x6cb6dff9dda35a8d371405cf2db78a5fe38e8a2b018f98c052fcd7c780f01f504f40e8881960c26773cb0301f1c5ed543149cc60297e6be3c07930822766d10e258266c6ad410b4df5d8dd01b090ff831b282165003363e63014b8f2b257133d592ac1860db0b2bc07999eb04)).1
private def s25 : State := .scan 1967807925 3866034304 61 2
private def z25 : Certificate := (decode 4096 (inflate 116 0x7846e4030b4a01813e304c6515660588076288fd6640091182ad13007c25003ae7b0310860443dfed0018f8c808980c01ef31c9f170e87438b2e3a29e3b9ce0c4b6db5201c935a18604a2533dbed5ee1158aac89ef730a1831dd007739c1896af6150e2b0868be960b8f1278a680c016894426d2839c6bab121c9e2cae5b7dac5cf27)).1
private def s26 : State := .scan 45762975 87864416 61 3
private def z26 : Certificate := (decode 4096 (inflate 119 0x5d63171d410149cc6029705568bdbb0f8d6426b0863c157f773783ea0bc786dbc4de3d50958cf6ea3f8d0f8d00ee0b300446361eb20c067e967c01067a661bccfde0f41f239086585737737d7a8350403cfa85ffb878072488cc0cc006186e72660f42d58314f1e2ad1a6181fbca37b98e327a80accf0f00c0631a5940ba99aea552b2830a)).1
private def s27 : State := .scan 45762975 87864416 47 3
private def z27 : Certificate := (decode 4096 (inflate 163 0x730c1dce70625b6da900e480c1819e85155a13f44c30661bf9dd007739c1ba040a1cdaa2bc507a0c26d0c35f87159a6fb58f3e494ae5e941e55d235ddcc384b02451dad9eaf31b004503d01efc15727d6ca0c3d18f27e62f2ec883e010e2b8ce6c6031e3a3bda8c33e011c58515e283ae63a3bbc6f42e0ace965250137c178f4306c81853d640619e84ac8b71393111bc0e0aad03bdea800e8e6b894e8215daeee67d4b0533d3415852ca4a026e614f40561e35bf786f39)).1
private def s28 : State := .scan 45762975 87864416 37 3
private def z28 : Certificate := (decode 4096 (inflate 172 0x3a35c13a1800f470d31cb8c13d84424006f92c3960df7dac5ce83b1c4c1993811754f55f2eac3c18ee803b9ce0c4b6db5201e0fecaf7be8a3bb49e44a37348e2da8ac6a69e3c5890f3c223f5fa7c71dac47e2d7545d4eea3e7aa15e4af817818e11a9dd07ad479b8a04fd235590f948f1e183332184c32493c306b10c0c01860f56a613fcec3c78b83b357c2654067ab50a6e2e3e4dbdbd4282acc3edde901b97a5908c502ea555128f733d57400c30f2a957eef047176ee66b9d3eaf2f9d8fa55)).1
private def s29 : State := .scan 2348673975 4590915736 53 2
private def z29 : Certificate := (decode 4096 (inflate 129 0x106cbf5e55a3d7d6e480c95e16640147f14c01fc6062ed6fc50073b157566cde78ce23c3cf03dfa03de7a4e62bd348e1ab25fbd581d7878a4a3cf1505e03eff0433d3c6110e258266de80c1562bf3b1bc36cf00f3cf03d71b1d3c3c3db3caba42bbb98e86060c7a5228efe2045733e32871a01c19bd235980ea0bc78078f5649501eba314f3cd82ea552ac0d74567a68102)).1
private def s30 : State := .scan 54620325 104338994 53 3
private def z30 : Certificate := (decode 4096 (inflate 108 0x1878670d9bd2a5a8f8554dceee8b1e0f137c133e01664faec3e63c08c79f24b46ccb1495ec08b2830cb8d810d9bfba4a5763bb9828d71d2e5593811a29ef147d7bf0587bd74600c379550cf7552ac63f2b5b0d9e7b6ac090d9c4180f06cd71d2cf501c499a685878731e739336733aaca3435eeaa6f2ccf727)).1
private def s31 : State := .scan 54620325 104338994 41 3
private def z31 : Certificate := (decode 4096 (inflate 106 0x1e28f0f0c36ffcee803b9d081da98b2c18db631e4fc862cf1c2b98eaac68a487fda00030c3740d200df6b1e780c7968887126966304680706cfab2363dd233d76374f07d54b0c4c1e6773cb4be037977b75060cc14cee67a82abc5edd4f0c5ce8c8d803a2dea12eeee3c78b8030c30dce50c7bb0aac634e)).1
private def s32 : State := .scan 2481534225 4730949649 43 3
private def z32 : Certificate := (decode 4096 (inflate 121 0xcc031a95cbd2c84636c821ce9e19778f305333030cf5be5f9d87a986f078f726d807a46ab69bdcc74b00dd56727b341a3778560bf82c086e34aca77730f5a61b61598eeec2ecccd4a838c1bd5d31e88c7381bc2d5a0fe9c4067392b4beba30844666870a7c24c29e80ac180c3a377d57971eb8d9f5a3031d54cc31b79574658699667b6a99d3740)).1
private def s33 : State := .scan 63477675 120813572 47 3
private def z33 : Certificate := (decode 4096 (inflate 96 0xc3c07a66a7b18783c78f4a44de91ab89edd41ed9e0f08d30c1f252b11ddd133d2af915e3c18e5f640f1ea06cc0c01b2659fb8c57ae3a5cab27023453c32efdb3c5d55d0f330c6cfd916e4e98e40f5c74b98183d0f7552ac786fc6a607b9d665043d4e30af5d778561edb727)).1
private def s34 : State := .scan 1476225 2745763 31 4
private def z34 : Certificate := (decode 4096 (inflate 129 0x6061c18f06f064f1e72781346aac6daaf244c3618fc87368d01d6f055737cec788900233d085b1a59118d80232f5811c69f6318c3d8727865d15aead0d2a2126060cfa8e99b43000c67a965d50b56559828785b7a3cb303bd4c6d7758f1fa9b67ab0600c0665c1983ac01837392c185d4de80ab18117034d100c67a965d4abcb9ecf4ac3d4059818019e95aebbc330f740)).1
private def s35 : State := .scan 1476225 2745763 23 4
private def z35 : Certificate := (decode 4096 (inflate 172 0x1ba19ea70aa8f1eebc18a05c0789b86e7d133c3c1bc0300b857830fdc267ade7c2ff82de590bdef733d7d95ee7e52053cba5f9d8c03c1bd7cb29f5df201e3d3fc00e54f0c52512fd80167ee1e060c0cf5d18bf6cc3e7631d79a6f298c06c0784686e808981b6abc03000c28f2a9d0beee8c81ae8aa5602f4f1f8874216b267e88315b1ed98cf36e1801835f2c6e3c18b2e93ddd89a82f1e000d7d6e480c95e1665c6434e25f428aba47fd3840ee69022b99ddd2661f1cc72fb218f027e552b1be55)).1
private def s36 : State := .scan 49195198125 97399122304 157 2
private def z36 : Certificate := (decode 4096 (inflate 90 0xc710ee803b9ce0c4b6db52ad62dc07f5dc7e77eb83f0e526060666430986490cf0bfb2f5bfd3837e62f2ec8d640763cd063c30e3d2fd772ee070ad12884da51f25871917ebb84002dfeb0c0de2ac00661bf9dd0f40ef31b0600f2b7fb341a246f2aa3e151c)).1
private def s37 : State := .scan 1144074375 2213616416 61 3
private def z37 : Certificate := (decode 4096 (inflate 163 0x47c31638c7d327042c9deab1ac81835f5b920325785997190d38845669dc52e31df6b1e780f1d1ded7340d348e1eb243c31c87fda0a63183d1ebca1def688f862113183305d542587f40d2f5530db7408216066c6ec4a72fd79568f5f5b0f48e2aae2bbdcc74b881823b5bdddfe0877a7bc50135844c64137c6c10b8df5d832795c034c0b1547ae90781833c059863a5c2581228ed6c0c336ac10ae577733e12c0914760e614f6fa340060d7fc28faf4a219392b3d7c102)).1
private def s38 : State := .scan 1144074375 2213616416 37 3
private def z38 : Certificate := (decode 4096 (inflate 148 0xf38f224def298c06c0784686e808981a526060666e0ac59cb20fce9a408fc9f77666c79a0c19e84ab2a3fcec03006ba0fc3949819f00823b0febb83564076389832e8aadf300072189181829e91ac0076389dc35e3d4f4060b6a18cb0de66a69ed9e00185a61f3ad7464f5442d3fcec188c4ea55a3d7d6e480c95e1665eec59d83eee61cd2a6177730c183c1ba1a686aa7b01bc0c18185cf6421e040e8678432fe5b5f3b1bf0a)).1
private def s39 : State := .scan 1365508125 2628669494 59 3
private def z39 : Certificate := (decode 4096 (inflate 90 0x6c7433c218075bc799860ac63a3bda18a1e3d055721f948cd8487fd6288fce087ba7dad81e89bd2a5f03563c26e014f42d60c6b0b053c374f3c181228ec1cc28fd225ddcc74f18d80cfa907a16c384f7d6fa10f0306739330c79f2430dd554c33dd00c7fa)).1
private def s40 : State := .scan 1586941875 3043722572 47 3
private def z40 : Certificate := (decode 4096 (inflate 105 0x3037878378501c5e8cb0f1ade84b30073060cf2e97d77383d8f64a5630b80c72f5c2fced2230d7cbc9f5dc4067402ca30314d3de43b3e12ea7d76030f2aca781e403ea08c1801ae9de09bdcc6c7598780cf67ac08c13197aacc78118f3c1e3d70a3066d5a98f1e2ea80ce99e552b4bd58c61e3d4ad30)).1
private def s41 : State := .scan 36905625 69175513 41 4
private def z41 : Certificate := (decode 4096 (inflate 123 0xc51ae3e38c183d67831ac2b33eb65c13d305196cbf3b062231bf99fa9f638dd390c7bb84f8c1118de0d5c4f6edb7706f8121a20339c95a6056378f961078354ace5763bbb33068bcbec9109820181190306e8083a32c19f672ca00c018c28306f0356559829e80ace7260ab77d6eaaefaac61218bc9d0db82dce500de7af80b28c0c3d8de563d2ac3d30)).1
private def s42 : State := .scan 36905625 69175513 29 4
private def z42 : Certificate := (decode 4096 (inflate 139 0x19d3d494180e0c7837830c287ef08f4437b69e0de0c30af64a560c48987c79b87a478501c27beb36a960ceb7a201dba9b65bd4c71983bc1bc18cfacaee6fa0ed9e030d4eea3f218918dab02871645eee67862b108d4ee80f01b5266e2ef060023b5bddd0fc70382abc0ef7ecd8266c6d995a955c3d40d610731fce19b28e163ee0d71f1c60c1eb3cfa8dbc6795e0de060c0c2e15ebabbc307ec00b34e)).1
private def s43 : State := .scan 922640625 1729919263 37 4
private def z43 : Certificate := (decode 4096 (inflate 125 0xcf0df1c60c1eb3c234036d83ddcc30f5e41edd4f41a12639c98b25608edd216ee960c27b37c13057b254303304cf8143dbd23564a8013597e8456f7b9c86360785ab3ab4e37d4c31638dde1560c7b4c0b0306f77878674181a871a01d72c2ab39bdf588187c6a49f8813266d0c0037958f5b3581810d9b87a3cae47b75060cfc6b33adeb20f20e3d379557b0a)).1
private def s44 : State := .power 59049 88573 5 4 4
private def z44 : Certificate := (decode 4096 (inflate 111 0x506bc7a58baa02d73b19d78f07c0f9d8c61e3c5791b01b0c3d03695c5c6c1eb3c2180f063fc1eee9300c7a567ac1100ded686391007ecd9810ca32adb6f7b403ecf530c48a7c0c1859cfb4fead2b06ac8d81e46acb1f56b59d619eaf23f8015976b3a823c0db55e58c6f0f61c9e6a6f2a960c77f8115d9ebb18d38d6bb)).1
private def s45 : State := .power 59049 88573 5 2 4
private def z45 : Certificate := (decode 4096 (inflate 132 0x17b31ee8f07d417830acbc20fa61e0dd00c03c1bc19e781c155e377bf65e01b868780f0f60af2523747835c0300f06d87b2871cf25597806e1a1e03c3d82bc948dd1e0d700c03c1b61d1ad4a99641cde015e0c502e03c4dc373e899e1e0de01805c2bce8406d449d3cf4df083c07b86f083e983cc30797d8f360c0018cf52c1bcf51558065f51e82ac6ee6f3e97cec6633b54d6bb)).1
private def s46 : State := .scan 1967807925 3866034304 127 3
private def z46 : Certificate := (decode 4096 (inflate 124 0x8a00578783e00f4f310c30e13342b3ae6c180c442323781ab52ef78880265342c7b8b74082160c1c2184c818678f3a736030c01a87e38f2c0bfd383426a3111bc8d571f0c01a94f58143c06d531d02cc00f24ca5f236766e0e600c61e95b32c480617f2c18c007a59c9ecded0655c00de8f2c031183060d611d6df50b0609ed50036c88dfd01167a959eb04)).1
private def s47 : State := .scan 2791541475 5447593792 97 3
private def z47 : Certificate := (decode 4096 (inflate 93 0x12eb7e2a9da455cda340098ef75361bcb1defd9e4986bf042c696fc617550a7d3363006d902434180d7855fce0858304680197d2dfadd2037957fec39b7f71d1d8b80e4f53a54826e63ea182251d0c1becc6060a7bbf44064f28e6061d1956036aaf614560c7220102)).1
private def s48 : State := .scan 2791541475 5447593792 67 3
private def z48 : Certificate := (decode 4096 (inflate 118 0x6fd23c1823a787845c3caa5610f4f130c41a29b88115cb7360c45e8f13b0b373618606100d7055802372d7542d591b0607957468ab4ae2e307835c28c18078311861d1efac6bfc08e2bf5d802dec30dd02045755cdb6f14dc410b62f777bc07dae687a03448f8600dd8943d6090f0064630cf929624314f9da0ceb785c55992c783050f40)).1
private def s49 : State := .scan 3066119325 5974780288 73 3
private def z49 : Certificate := (decode 4096 (inflate 127 0x18f030783783190fcc5c035f821997ebb90766af84b957e38d4a281b7ba9a74718945036f6f70731b563858304f4c708b2caef1448f8600dd89a40a1e001837a02c07bc062af8963c27a6089e83092998f42474444cb26fa38ed6f760781c17a3fe0c3d60480f80de16b00c5e158f582432440395e6a311a63aaa89473030c3d01564929c6176baa8526ac8ce73e1)).1
private def s50 : State := .scan 45762975 87864416 43 4
private def z50 : Certificate := (decode 4096 (inflate 124 0xf3e7118374031e02ae5bbdcc6cf030023a78daa0c0cf00dc343c0787e7e0aae03bdcc3d6840dd1e1e839bc02bc18a05c0789bfe2389d9b4682eea82bd744c15e539978c019e958c7460fcac0c7bb553c30860021b0898ef431108c8de3d055e07dbbd20372f4a1ea12c3fa06d918dbd4256757471daddc1591400a79bd23930f5d5235843001161856bc1e1)).1
private def s51 : State := .scan 2348673975 4590915736 103 3
private def z51 : Certificate := (decode 4096 (inflate 77 0xc9e00fb5cd84c44f50382abccef7ecf269006ad470b1a5bf6233f79036f6f734827c2fc600c63604808b00eb4583183cab1ce94eead0c95c3669023048a66de8f4fa2c1e85ac1828f80598c1c230e75583daf9607be1)).1
private def s52 : State := .scan 2348673975 4590915736 73 3
private def z52 : Certificate := (decode 4096 (inflate 104 0xc4681f2037fee24c384986eb01680ff82c38fcef3eaf5bbde2200a401a5fde1acb2433fdc54f860147c011e5587164bebbdb0c01ae1460c25d6f86d6a087c5faee8f13d061252cf2ac70ae139b6b63bdae681a9dfface5b6e336ac73e17eb74198740a980e120c921857b25878029c9e91de46f40)).1
private def s53 : State := .scan 3331839825 6469017628 67 3
private def z53 : Certificate := (decode 4096 (inflate 124 0x18f5c6cf03613690c6affcd73661c2353ba98470becf7749800c6e4c4628014f47a8861d3c7407a5bf59ea74a904dcc7d43044a3a1837d98c0c14f37a470559b1879128a5fb81c230dd555157566e4519cb6de28060dd0238d8a2c6c011490ffb407a80efbfb8e634c0b1101bc0561745bc2ef363ead2b9710bc4164d59bc2af06acea800ceaa6f42d9f25)).1
private def s54 : State := .scan 54620325 104338994 43 4
private def z54 : Certificate := (decode 4096 (inflate 128 0xa58f0dffb8937bca6301b01e11a1ba018f1e82ad43edd4187831186f578c0c15e019e0c603a05c28c8969954bb6ff058f6a1df293f648fd1966006f519983d75f2156063c31d0c0cf656f77d87affc8736898621131de8600d308217dbebb064f2b928186360486840cdb739825ce3f22d803e4a589bfccb154ba2ab3eac78db6513c19c9cac1867c010c7bc1ab22fd4)).1
private def s55 : State := .scan 63477675 120813572 61 4
private def z55 : Certificate := (decode 4096 (inflate 103 0x3032e301e13698230baad4a5963c27b228ed6f7730823b66d909ac22635ca3511d6f7b447ec46785ab2287aa20f0c71901c8b612183b051e55822566d1618443890637c12d11fa337a46ab9c41987b2f01bea60c78db6131a01d72c2acead2818636ad9a6e1e91e14067b6a9be049e9c4d0b739)).1
private def s56 : State := .scan 1476225 2745763 31 5
private def z56 : Certificate := (decode 4096 (inflate 136 0x3c3c578797030d863c8d835cf5d3acb26e007844cf00d70a301e03619ea0ab70ff4fafb541819e01b868787b0440b8506067806e1a1eb0aae3e067806e1a1eb0fbfca630f5763e18d915830c7b510dee6147cbd5adf3b1ddd4ab0f062267879c9cd9551f95ab20d71c9fe00756ba96727330c03037479ea02b30037a8ccc1ebac6f392c03032ed752a966036aa61e2831e031ea567af80df02)).1
private def s57 : State := .power 59049 88573 5 2 5
private def z57 : Certificate := (decode 4096 (inflate 95 0xf2f8ab2eb653d4946507daf06f51959b830af64a831e1bc1ae36a9580eeef78f06f5f2c0f4df024f7b5e1df58061eabd2b4d0ad0730bbcaabd9295976b31ebb1bc79f93c34dee2cfdc183df0408c15503671183741d19c1a760f59e2ea552b00cf1752ae5fa11bce4d6bb)).1
private def s58 : State := .power 59049 88573 5 2 5
private def z58 : Certificate := (decode 4096 (inflate 1 0x1f)).1
private def s59 : State := .power 59049 88573 5 2 6
private def z59 : Certificate := (decode 4096 (inflate 25 0x1e77aab9d8cfb5b1878f36c18e4e83065d160c1b621819932b4c0d6bb)).1
private def s60 : State := .power 59049 88573 5 2 7
private def z60 : Certificate := (decode 4096 (inflate 2 0x1e7b)).1
private def s61 : State := .power 59049 88573 5 2 8
private def z61 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s62 : State := .power 59049 88573 5 2 9
private def z62 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s63 : State := .power 59049 88573 5 2 10
private def z63 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s64 : State := .power 59049 88573 5 2 11
private def z64 : Certificate := (decode 4096 (inflate 0 0x0)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s15.Closed ∧ s45.Closed ∧ s58.Closed ∧ s59.Closed ∧ s60.Closed ∧ s61.Closed ∧ s62.Closed ∧ s63.Closed ∧ s64.Closed := by
  have h0 : s0.Closed :=
    checkCertificate_sound z0 s0 [] True.intro (by decide +kernel)
  have h1 : s1.Closed :=
    checkCertificate_sound z1 s1 [s0] ⟨h0,True.intro⟩ (by decide +kernel)
  have h2 : s2.Closed :=
    checkCertificate_sound z2 s2 [s1] ⟨h1,True.intro⟩ (by decide +kernel)
  have h3 : s3.Closed :=
    checkCertificate_sound z3 s3 [] True.intro (by decide +kernel)
  have h4 : s4.Closed :=
    checkCertificate_sound z4 s4 [s3] ⟨h3,True.intro⟩ (by decide +kernel)
  have h5 : s5.Closed :=
    checkCertificate_sound z5 s5 [] True.intro (by decide +kernel)
  have h6 : s6.Closed :=
    checkCertificate_sound z6 s6 [] True.intro (by decide +kernel)
  have h7 : s7.Closed :=
    checkCertificate_sound z7 s7 [s6,s5,s4] ⟨h6,⟨h5,⟨h4,True.intro⟩⟩⟩ (by decide +kernel)
  have h8 : s8.Closed :=
    checkCertificate_sound z8 s8 [] True.intro (by decide +kernel)
  have h9 : s9.Closed :=
    checkCertificate_sound z9 s9 [] True.intro (by decide +kernel)
  have h10 : s10.Closed :=
    checkCertificate_sound z10 s10 [] True.intro (by decide +kernel)
  have h11 : s11.Closed :=
    checkCertificate_sound z11 s11 [] True.intro (by decide +kernel)
  have h12 : s12.Closed :=
    checkCertificate_sound z12 s12 [] True.intro (by decide +kernel)
  have h13 : s13.Closed :=
    checkCertificate_sound z13 s13 [] True.intro (by decide +kernel)
  have h14 : s14.Closed :=
    checkCertificate_sound z14 s14 [s11,s10,s9,s8,s12,s13] ⟨h11,⟨h10,⟨h9,⟨h8,⟨h12,⟨h13,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h15 : s15.Closed :=
    checkCertificate_sound z15 s15 [s7,s2,s14] ⟨h7,⟨h2,⟨h14,True.intro⟩⟩⟩ (by decide +kernel)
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
    checkCertificate_sound z22 s22 [s21] ⟨h21,True.intro⟩ (by decide +kernel)
  have h23 : s23.Closed :=
    checkCertificate_sound z23 s23 [] True.intro (by decide +kernel)
  have h24 : s24.Closed :=
    checkCertificate_sound z24 s24 [] True.intro (by decide +kernel)
  have h25 : s25.Closed :=
    checkCertificate_sound z25 s25 [s24] ⟨h24,True.intro⟩ (by decide +kernel)
  have h26 : s26.Closed :=
    checkCertificate_sound z26 s26 [] True.intro (by decide +kernel)
  have h27 : s27.Closed :=
    checkCertificate_sound z27 s27 [s26] ⟨h26,True.intro⟩ (by decide +kernel)
  have h28 : s28.Closed :=
    checkCertificate_sound z28 s28 [s27,s25,s23] ⟨h27,⟨h25,⟨h23,True.intro⟩⟩⟩ (by decide +kernel)
  have h29 : s29.Closed :=
    checkCertificate_sound z29 s29 [] True.intro (by decide +kernel)
  have h30 : s30.Closed :=
    checkCertificate_sound z30 s30 [] True.intro (by decide +kernel)
  have h31 : s31.Closed :=
    checkCertificate_sound z31 s31 [s30,s29] ⟨h30,⟨h29,True.intro⟩⟩ (by decide +kernel)
  have h32 : s32.Closed :=
    checkCertificate_sound z32 s32 [] True.intro (by decide +kernel)
  have h33 : s33.Closed :=
    checkCertificate_sound z33 s33 [] True.intro (by decide +kernel)
  have h34 : s34.Closed :=
    checkCertificate_sound z34 s34 [s33,s32,s31,s28] ⟨h33,⟨h32,⟨h31,⟨h28,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h35 : s35.Closed :=
    checkCertificate_sound z35 s35 [s34,s22,s20,s19,s18,s17] ⟨h34,⟨h22,⟨h20,⟨h19,⟨h18,⟨h17,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h36 : s36.Closed :=
    checkCertificate_sound z36 s36 [] True.intro (by decide +kernel)
  have h37 : s37.Closed :=
    checkCertificate_sound z37 s37 [] True.intro (by decide +kernel)
  have h38 : s38.Closed :=
    checkCertificate_sound z38 s38 [s37,s36] ⟨h37,⟨h36,True.intro⟩⟩ (by decide +kernel)
  have h39 : s39.Closed :=
    checkCertificate_sound z39 s39 [] True.intro (by decide +kernel)
  have h40 : s40.Closed :=
    checkCertificate_sound z40 s40 [] True.intro (by decide +kernel)
  have h41 : s41.Closed :=
    checkCertificate_sound z41 s41 [s40] ⟨h40,True.intro⟩ (by decide +kernel)
  have h42 : s42.Closed :=
    checkCertificate_sound z42 s42 [s41,s39,s38] ⟨h41,⟨h39,⟨h38,True.intro⟩⟩⟩ (by decide +kernel)
  have h43 : s43.Closed :=
    checkCertificate_sound z43 s43 [] True.intro (by decide +kernel)
  have h44 : s44.Closed :=
    checkCertificate_sound z44 s44 [s42,s43] ⟨h42,⟨h43,True.intro⟩⟩ (by decide +kernel)
  have h45 : s45.Closed :=
    checkCertificate_sound z45 s45 [s35,s16,s44] ⟨h35,⟨h16,⟨h44,True.intro⟩⟩⟩ (by decide +kernel)
  have h46 : s46.Closed :=
    checkCertificate_sound z46 s46 [] True.intro (by decide +kernel)
  have h47 : s47.Closed :=
    checkCertificate_sound z47 s47 [] True.intro (by decide +kernel)
  have h48 : s48.Closed :=
    checkCertificate_sound z48 s48 [s47] ⟨h47,True.intro⟩ (by decide +kernel)
  have h49 : s49.Closed :=
    checkCertificate_sound z49 s49 [] True.intro (by decide +kernel)
  have h50 : s50.Closed :=
    checkCertificate_sound z50 s50 [s49,s48,s46] ⟨h49,⟨h48,⟨h46,True.intro⟩⟩⟩ (by decide +kernel)
  have h51 : s51.Closed :=
    checkCertificate_sound z51 s51 [] True.intro (by decide +kernel)
  have h52 : s52.Closed :=
    checkCertificate_sound z52 s52 [s51] ⟨h51,True.intro⟩ (by decide +kernel)
  have h53 : s53.Closed :=
    checkCertificate_sound z53 s53 [] True.intro (by decide +kernel)
  have h54 : s54.Closed :=
    checkCertificate_sound z54 s54 [s53,s52] ⟨h53,⟨h52,True.intro⟩⟩ (by decide +kernel)
  have h55 : s55.Closed :=
    checkCertificate_sound z55 s55 [] True.intro (by decide +kernel)
  have h56 : s56.Closed :=
    checkCertificate_sound z56 s56 [s55,s54,s50] ⟨h55,⟨h54,⟨h50,True.intro⟩⟩⟩ (by decide +kernel)
  have h57 : s57.Closed :=
    checkCertificate_sound z57 s57 [s56] ⟨h56,True.intro⟩ (by decide +kernel)
  have h58 : s58.Closed :=
    checkCertificate_sound z58 s58 [s57] ⟨h57,True.intro⟩ (by decide +kernel)
  have h59 : s59.Closed :=
    checkCertificate_sound z59 s59 [] True.intro (by decide +kernel)
  have h60 : s60.Closed :=
    checkCertificate_sound z60 s60 [] True.intro (by decide +kernel)
  have h61 : s61.Closed :=
    checkCertificate_sound z61 s61 [] True.intro (by decide +kernel)
  have h62 : s62.Closed :=
    checkCertificate_sound z62 s62 [] True.intro (by decide +kernel)
  have h63 : s63.Closed :=
    checkCertificate_sound z63 s63 [] True.intro (by decide +kernel)
  have h64 : s64.Closed :=
    checkCertificate_sound z64 s64 [] True.intro (by decide +kernel)
  exact ⟨h15, h45, h58, h59, h60, h61, h62, h63, h64⟩

private theorem close0 : (State.power 59049 88573 5 2 3).Closed := allRoots.1
private theorem close1 : (State.power 59049 88573 5 2 4).Closed := allRoots.2.1
private theorem close2 : (State.power 59049 88573 5 2 5).Closed := allRoots.2.2.1
private theorem close3 : (State.power 59049 88573 5 2 6).Closed := allRoots.2.2.2.1
private theorem close4 : (State.power 59049 88573 5 2 7).Closed := allRoots.2.2.2.2.1
private theorem close5 : (State.power 59049 88573 5 2 8).Closed := allRoots.2.2.2.2.2.1
private theorem close6 : (State.power 59049 88573 5 2 9).Closed := allRoots.2.2.2.2.2.2.1
private theorem close7 : (State.power 59049 88573 5 2 10).Closed := allRoots.2.2.2.2.2.2.2.1
private theorem close8 : (State.power 59049 88573 5 2 11).Closed := allRoots.2.2.2.2.2.2.2.2

end V10


namespace V11
private def dictionary : Array (Array (ℕ × ℕ)) := #[

]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 256
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 256)

private def s0 : State := .power 177147 265720 5 2 3
private def z0 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s1 : State := .power 177147 265720 5 2 4
private def z1 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s2 : State := .power 177147 265720 5 2 5
private def z2 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s3 : State := .power 177147 265720 5 2 6
private def z3 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s4 : State := .power 177147 265720 5 2 7
private def z4 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s5 : State := .power 177147 265720 5 2 8
private def z5 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s6 : State := .power 177147 265720 5 2 9
private def z6 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s7 : State := .power 177147 265720 5 2 10
private def z7 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s8 : State := .power 177147 265720 5 2 11
private def z8 : Certificate := (decode 4096 (inflate 0 0x0)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s0.Closed ∧ s1.Closed ∧ s2.Closed ∧ s3.Closed ∧ s4.Closed ∧ s5.Closed ∧ s6.Closed ∧ s7.Closed ∧ s8.Closed := by
  have h0 : s0.Closed :=
    checkCertificate_sound z0 s0 [] True.intro (by decide +kernel)
  have h1 : s1.Closed :=
    checkCertificate_sound z1 s1 [] True.intro (by decide +kernel)
  have h2 : s2.Closed :=
    checkCertificate_sound z2 s2 [] True.intro (by decide +kernel)
  have h3 : s3.Closed :=
    checkCertificate_sound z3 s3 [] True.intro (by decide +kernel)
  have h4 : s4.Closed :=
    checkCertificate_sound z4 s4 [] True.intro (by decide +kernel)
  have h5 : s5.Closed :=
    checkCertificate_sound z5 s5 [] True.intro (by decide +kernel)
  have h6 : s6.Closed :=
    checkCertificate_sound z6 s6 [] True.intro (by decide +kernel)
  have h7 : s7.Closed :=
    checkCertificate_sound z7 s7 [] True.intro (by decide +kernel)
  have h8 : s8.Closed :=
    checkCertificate_sound z8 s8 [] True.intro (by decide +kernel)
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩

private theorem close0 : (State.power 177147 265720 5 2 3).Closed := allRoots.1
private theorem close1 : (State.power 177147 265720 5 2 4).Closed := allRoots.2.1
private theorem close2 : (State.power 177147 265720 5 2 5).Closed := allRoots.2.2.1
private theorem close3 : (State.power 177147 265720 5 2 6).Closed := allRoots.2.2.2.1
private theorem close4 : (State.power 177147 265720 5 2 7).Closed := allRoots.2.2.2.2.1
private theorem close5 : (State.power 177147 265720 5 2 8).Closed := allRoots.2.2.2.2.2.1
private theorem close6 : (State.power 177147 265720 5 2 9).Closed := allRoots.2.2.2.2.2.2.1
private theorem close7 : (State.power 177147 265720 5 2 10).Closed := allRoots.2.2.2.2.2.2.2.1
private theorem close8 : (State.power 177147 265720 5 2 11).Closed := allRoots.2.2.2.2.2.2.2.2

end V11


namespace V12
private def dictionary : Array (Array (ℕ × ℕ)) := #[
  #[(0xaaaa,2), (0x5555,2), (0xaaaaaaaa,4), (0x55555555,4), (0xaaaaaaaaaaaaaaaa,8), (0x5555555555555555,8), (0x1830,2), (0x1860,2), (0xc306,2), (0xaaaaaa,3), (0x555555,3), (0xc18,2), (0xc60,2), (0x6183,2), (0x618c,2), (0x18c3,2)],
  #[(0x18c,2), (0x630,2), (0x3186,2), (0xc183,2), (0xc30,2), (0xaaaaaaaaaa,5), (0xf555,2), (0x3180,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16), (0x1bd5,2), (0x630c,2), (0x63018c,3), (0xc18c,2), (0xc618,2), (0xc603,2), (0x61830,3)],
  #[(0x180c,2), (0x3183,2), (0xaaaaaaaaaaaa,6), (0x7eec,2), (0x7aaaaaaa,4), (0x8630,2), (0xc030,2), (0x55555555555555555555555555555555,16), (0x30c,2), (0xfdd8,2), (0x5555555556,5), (0xc186,2), (0x618c30,3), (0xfbb0,2), (0x5555555555,5), (0x618,2)],
  #[(0xeaaa,2), (0x183,2), (0xaaaaaaaaaaaaaaaaab,9), (0xc31860,3), (0x555555555555,6), (0xeaaaaaaa,4), (0xeaaaaa,3), (0xc3060,3), (0x60c306,3), (0x318630,3), (0x3d555555,4), (0x618c3,3), (0x7f76,2), (0x1863,2), (0x3060,2), (0xc18c0,3)],
  #[(0x63018c1830,5), (0xfdd9,2), (0xc01860,3), (0x8030,2), (0x18630c,3), (0xf55555555555,6), (0xc183180c,4), (0xf5555555,4), (0xc18c0630,4), (0xc601,2), (0x3c78,2), (0x7aaaaa,3), (0xc3063018c1830,7), (0x63018c3180,5), (0x6183063018c3180,8), (0x555555555555555555,9)],
  #[(0x3180c183,4), (0x7aaa,2), (0x79ef,2), (0xfeec,2), (0xc31860,4), (0xc01860c603,5), (0xc0c,2), (0xf766,2), (0x180c60,3), (0x1860c0,3), (0xc060,2), (0xc306,3), (0x7aaaaaaaaaaa,6), (0xf55555,3), (0xfdd860,3), (0xfbb3,2)],
  #[(0xc181,2), (0xaaaaaaaaab,5), (0x5555555558,5), (0x8dea,2), (0xc1bd,2), (0x18306183,4), (0xc18c063,4), (0xc030,3), (0x618c06,3), (0xc183183,4), (0x8180,2), (0x306,2), (0xf3de,2), (0x78f0,2), (0x1eaaaaaa,4), (0x8630c0,3)],
  #[(0x186,2), (0x618030,3), (0xd555,2), (0x30c618c30,5), (0xaaaaaaaaaaab,6), (0xadea,2), (0xe0c306,3), (0x19ea,2), (0xc1860,3), (0x60c6,2), (0x618c03,3), (0xc618c3,3), (0x6bbb,2), (0x618300,3), (0x7aaaaaaaaaaaaaaaaa,9), (0xf760c306,4)],
  #[(0x7aaaaaaaaaaaaaaa,8), (0xc6183180c183,6), (0xc030c6183180c183,9), (0x630618c06,5), (0x31bd,2), (0x618180,3), (0x7bd5,2), (0xe78f,2), (0x3d5555555555,6), (0xf3c7,2), (0x180c60c186,5), (0x6183,3), (0xeecc,2), (0x3fbb,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,32), (0xc0c306,3)],
  #[(0xc60318630,5), (0xc0c3,2), (0xc19e,2), (0x6f5555,3), (0xf78f,2), (0xfdd9e3,3), (0xdd98,2), (0x1fbb,2), (0x9fbb,2), (0xdeaaaaaaaa,5), (0x7aaaaaaaaaaaaa,7), (0x555555555555555556,9), (0xd55555,3), (0x6f5555555556,6), (0xc30630,3), (0x183061830630,6)],
  #[(0x183180,3), (0xc18c0630c601,6), (0xbf76,2), (0x8f5555,3), (0x318306183063018c3180,10), (0xf0de,2), (0xde1,2), (0x1806,2), (0xc3,2), (0x7bcf,2), (0xc6183,3), (0x1bd555555555,6), (0x1e78f0,3), (0x3de7,2), (0xc6031863,4), (0xf79e,2)],
  #[(0xaaaaaaaaaaaaaaaaaaaaaaaaaa,13), (0x6030,2), (0x303,2), (0x55555558,4), (0x5f76,2), (0xaaaaaaab,4), (0xdeaaa,3), (0x3f76,2), (0x59bd,2), (0xeaaaaaac,4), (0xc79e,2), (0x79e,2), (0x1ef0,2), (0x6183030,4), (0x7eec30,3), (0xc1818630c,5)],
  #[(0xdeaaaaaaa,5), (0xde0c306,4), (0x378f,2), (0x60c3,2), (0xb0cf,2), (0xc18f,2), (0xf1e3,2), (0xc183180c618c03,7), (0xc1860c,3), (0x18600c30,4), (0xaaaaaaaaaab0,6), (0x3d5555,3), (0xc60c306,4), (0xf76183,3), (0x318600,3), (0xdeab,2)],
  #[(0xc60c,2), (0x1bd555,3), (0xaaab,2), (0x5bd5,2), (0xc18c06,3), (0x18630,3), (0xc60c3,3), (0x80618c30,4), (0x300618c3,4), (0xc1831830c60,6), (0xc3060618180,6), (0x3060c3060618180,8), (0xc618303060c3060618180,11), (0xc180c618303060c3060618180,13), (0xc318600c180c618303060c3060618180,17), (0x630618c0600c318600c180c618303060c3060618180,22)],
  #[(0x618c31bd555555555,9), (0x1e78f0f3de,5), (0x318630c01860c603,8), (0x5555555555555555555555555555,14), (0xc603186300c030c6183180c183,13), (0x186f,2), (0xaaaaaaaaaaaaaaaaaaaaaaaa,12), (0x60c,2), (0x606,2), (0x59e3,2), (0x3eec,2), (0xc7bd,2), (0xef1e,2), (0xdd9e,2), (0xeaaaaaab,4), (0x33de,2)],
  #[(0xc1bc,2), (0xe783,2), (0x3d55555555555555,8), (0x7bc1,2), (0xdeaa,2), (0x60de,2), (0xf555555555,5), (0xf761,2), (0xc1818630c61,6), (0xaaaaaaaaaaaaaaaaad,9), (0x5555555555555555555555555555555555555555555555555555555555555555,32), (0x3c37,2), (0x3067,2), (0xaaaaab,3), (0xc78f,2), (0xdbd5,2)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .scan 3839661225 7586581237 127 2
private def z0 : Certificate := (decode 4096 (inflate 93 0x30c543bf1e8cc164e5e37bb99e0f5954dbc00c2155d953633c3527803757a9d9ec0066d18734f01ae36f03ea582c1ea2a318754f01ae363af03cf3a4f5cc7310375a407a8c34a78030f2a9661e31b181e7831e083d00994c74fd5ea60160c6004ee74808caf60705)).1
private def s1 : State := .scan 7028307225 13665731023 37 2
private def z1 : Certificate := (decode 4096 (inflate 142 0x3c3031d6c0db200a05072f8364401b1c806251718e8030b8f065c217068a46eb121005120d3e60443d16bab00ed200ad07b618ec72b912ff3b480036f8306211e7acb0edde6760fdba9b6f1ed80f01e6be193e8e4f403438edac07e581c9cff8d0618c0d37f20f7c65c47e321f8bc542d8eaa992aeaf56f160199415e1e2a5ad4062644ae27b751fe1d4e21232d9c780cc31c383c7aef81a3c029e553330d34)).1
private def s2 : State := .scan 13286025 24711991 31 3
private def z2 : Certificate := (decode 4096 (inflate 105 0x3c0ce1ee75c5d6dc1921db2b01f966f0f3283cae95cdebb884f696d5abc422c987bed4603d3248d986ff0ea6b8d0cab3cf1894f4255adf3b19d67ef1e6507bee6bfb5e3ec3db7a00aeda18fd6ea567af660c8364cde554ca7862e36f458b7eac92ac674a8b7a5aa999833cf2e36a965de554db3cb772)).1
private def s3 : State := .scan 13286025 24711991 23 3
private def z3 : Certificate := (decode 4096 (inflate 111 0x1bc7ae141fa2770706514e52301fe10f7411fdd0286ab44bec83c4173d4c77607cedf585c6b2676df18f7b997057b259966b8f79a93c07b76f0ea764612ffa4615ca77b98f756c3c03c79f377fc8bb9806fc6e7882de5c6e9e78e1c1fad5ebaa04ae07b750c3c7ba0c18199ab76ae0c3dee9e3b9f861b70ed9aab1be55)).1
private def s4 : State := .scan 13286025 24711991 17 3
private def z4 : Certificate := (decode 4096 (inflate 119 0x7819fbb79e2f39a55a4eaef170182176998c4787a701c1e380385c8019e8bc70e5001403022f1dad0322554b801807288347cc060934728b0593fe8be03a9bc6d51e835824b261863e20003056a3818b4cbe4c1884432b35ad8cf9860397ddf618e5612e82ef1e00e8a89af9e385c1c586380f694dc6392457abdbb6f031eaebf9da198ced5)).1
private def s5 : State := .scan 332150625 622582741 31 3
private def z5 : Certificate := (decode 4096 (inflate 160 0x63a19e11301f5a96ac889857b014307aeb6118e1e94f741b78f6c0780f2250c9f4723334cd98e5ac086e2a7f1a31e720aadafd4b5a80c4af03dc6678f736177730ead39a1319eb343548d828dbb780d123e28f271245b9f5b2bca9078f3b90cfb22df55986fff2a1e0c5c2839443866d5819672e375e65295523d40961b70dee9e06147c28babe76714f0f363574cc0d77ee1dbb9c238d9f6d6f4259af7300dd5657cb1ec6772333c3fc787bff7f8acfa7137101)).1
private def s6 : State := .scan 332150625 622582741 23 3
private def z6 : Certificate := (decode 4096 (inflate 110 0x2e363a32a1df6f48a30ab56ca461e4c1ea0306780461f53c3c4720dc7aa4780d458295d86fb58fc4017bc5d62c90586f24c601b1c55591200bb661045f1f5b28f1e4c6213e30722283087b565d055e1fd763c8741b8f548f01ab93208e558e8c3cb8323447aca88eeec93c7e203e02ac786384458acf5b17a9be55)).1
private def s7 : State := .scan 8303765625 15569351491 31 3
private def z7 : Certificate := (decode 4096 (inflate 97 0x14a84640192886c820c6397b00df272c13ddccf87c1e98c79912dee637d48d81642ba1f18068c9fabe18b60f1e3ee031efd655f49eeb960430322c5dcb8c51994a5796c597f3c8696edabc427b4b5980c7bb8dcf5a0ccf851657cecfe4019860bced959b4303d536d52b1e57b01)).1
private def s8 : State := .power 531441 797161 5 2 3
private def z8 : Certificate := (decode 4096 (inflate 103 0x6edeeab2eb653d89461e5c32560cc1564be681a5f2b9d1824351e21be5c581830f98068cc28ac07774201aef85434f4b7da975b29e78421e2e15e564de7191c5a542f5dff10cf089ef5bd09744a79806a3960c10de599f947d6cb7e00d73b19e4bf00342f840d73c26c2f5a0af0fcab2eb653f7c)).1
private def s9 : State := .scan 7028307225 13665731023 67 3
private def z9 : Certificate := (decode 4096 (inflate 115 0x5e186c33c46800c031c30301e8ab9a79a0604aecd0cc049a8d0eae2b00d3f8d18dab62303050063a8ac233e348cb71f313d2ac9b5e0c4ee48ac4bbde5803cfc3f4e3d829cb1b3f304e2191218baa4526a3186c76198c461e7a81420181e55e2337370c5328d0e07c2a0a7b91f3861406f4573d16950639c308dd1d0c0ccec3c7b34)).1
private def s10 : State := .scan 11173547025 21524144161 43 3
private def z10 : Certificate := (decode 4096 (inflate 120 0x18f6ec00631e9562daf0c01912061be065725cb63b31a7182fcad23f364178a43183d2255d6e191218bab95068de12c460b03a958f5f1b06bffe9041f43d73183e159b31cb73c1889c2e2f1d930306fe65807dba8385c463a03b366958308d5c0199d87dba055aaae7e2d0536c8eb33960466150d83d757b62305f6f75155c2f9f24564f5ab2e)).1
private def s11 : State := .scan 17710271325 34794483328 67 2
private def z11 : Certificate := (decode 4096 (inflate 107 0x742236041ef580c08dd66661883df58c009f4fba00685c4e1919977e9247f5d8f2d1d9ec000c0c031c2ecb28064443164a7c9ceabf5d878f28031b54bc8fc6033e6ef034df5d67636ae0ac0a9c1d8dcb5ed7c31895e6f2719006cda08ac77b768764809ae46de000cee459400cd8ebc88f0f1067479e39705)).1
private def s12 : State := .scan 411866775 790783712 61 3
private def z12 : Certificate := (decode 4096 (inflate 106 0x239af01b3f787b89832fcb4d1033c41818cd604af67e5986cfa90f3763d703dd7b0a81967301e01dcc0d45336a2893a2b180cebcd7f480cf54c3799e55950300d3be49be685713e30ce8f07eb578f00f514bf970f00e510ea399b51d1335b959bdbd81ee8a3bfd2d66187806031932ca05d4cd982b2a50a)).1
private def s13 : State := .scan 411866775 790783712 47 3
private def z13 : Certificate := (decode 4096 (inflate 112 0x37ef1f6af7730c0720bd0f654d396df6ab9f8b414dbbe8d5c21921978dd550499dac6330bacc92f9618b85011d6051ce78d0031af148637c8f98d065328c6fa7a765b7dbde2c31452c1823b28a3960c7c081330078ab3601a13c0356c601889c2c628fa79f77d1ab8d23eb04614a460c140468c29e802c183635bdd06f72)).1
private def s14 : State := .scan 411866775 790783712 37 3
private def z14 : Certificate := (decode 4096 (inflate 148 0x1e1bf5921efc7a0d60b78dfcd187fcf0f11dcf41af20c8bb028931884f8c1c88a0c66b028c2dcbfed79b020dc7aa4780d0b958de1302991c72aded9538c13ddb4cab7900600efd5ad0e8e55063043fa25601e6a6443fba3f8331905e8f56114d7a57668666958c77bcb2638ab35fb3c1883717672f8b1601aeaccfe5be76378f2f30631d6c0db200a05072f8364401b1c806251718e8030b91ae63956bc3fb750eea57ed0fa55)).1
private def s15 : State := .scan 491582925 939055658 47 3
private def z15 : Certificate := (decode 4096 (inflate 115 0xc3c3ca671e750533c8e2355b28f60a574bbb9877397c5d8d4781b665b7d8efd15833ffcd0b283f3f883147819ba47bfb8b3e6858cc0326f0e8907ae92f1bd8461f8400de44f8948625756890de2ad0af43407c0b2404b28c0cbbfc3f6307201bee18a3c7879982ac3c3d4de70c11306458b28c3cb9fa41e552c01aea5bab1bd47)).1
private def s16 : State := .scan 491582925 939055658 41 3
private def z16 : Certificate := (decode 4096 (inflate 132 0x30c5c749eb9be5ce2a9de3428030d8e08ae63fdd0d0cd21824904604f26f0fe498c0363912c2383097e12c51abf2b53e7637d2b417b6ac28ba4fc61bc3c3c9f7903d22fc91dee60dd0f5c194a719e1304563bdba80a67160a8daf861bc78078f3e7ec9bb1a2d054abed62e0185ef172037c2a065dcc7639263cd33019af79b030d0a304ceba66f79e2a2ab035dd58dec3414ced5)).1
private def s17 : State := .scan 13286025 24711991 43 4
private def z17 : Certificate := (decode 4096 (inflate 73 0x36187819569cd09bd225713dba8086dce8a64df0c2c125ccac0cf025644f99e03448e230db72c3223d2a96f389801f328e6090d4789934c649e2ef2a9581aeb1baa9581b6de70b06389fff2698033d4b3a3)).1
private def s18 : State := .scan 13286025 24711991 23 4
private def z18 : Certificate := (decode 4096 (inflate 149 0x1bb3c37a1f727e54f8dd0fddbcf0608f00e7a0063ed473290c300c70c8cecd9eee606857b032b94e5b13004758f09ad37aebb0725047f0260d5c7ae3033c036c38cc04ae539698d86788d01d0d0ce100cf615af5811831d199f1b318c99f60eccabe954b30c697a2594bbabfcd60c33c3c3c3041e3d9f87c669e571bbb9811ab8d23877e5868a0f0e8956c62ea912f76f370c73fe49e1e06222614f40160c0e7d45601be7c919b5d)).1
private def s19 : State := .scan 10296669375 19922647712 61 3
private def z19 : Certificate := (decode 4096 (inflate 96 0xc6966f78d0a05d5047a4f20fa431b569e90a9f38614089862752ad0302c8552c1ee493200d0e3a3784ab8af7fb8433486f85415bb2daae7e1f19a795c6eee9980e2218b2428ac18c253d0d1f83d322777992af9b07a633e0a588d002f31637c2a06838581b55722b3d7a703)).1
private def s20 : State := .scan 12289573125 23658144158 43 3
private def z20 : Certificate := (decode 4096 (inflate 110 0x34cbcac81baacf819917ebb8a43f4f701bc89729f6edbe19a437d3cbc0f776783106a3186c7155600e1717637d8c13e635ba115c822c36e78e30034860a246615052b90e5ac086e2acd0ca5cc9b77f8844ab6f5950639ccfd998c7b34d8cce98c79912eff108903e150df2957a7034347c186146cc18786851819f2e)).1
private def s21 : State := .power 531441 797161 5 4 4
private def z21 : Certificate := (decode 4096 (inflate 105 0xf7598f70e18d2860679c2c69b468606464ad24569dccc7b843d4f95f031e0de0c0ccd983577819d1f0b1ba01bc7ab08c72ba6460c03da06f528c1f0b741161a23c3c5cf35c93e962ef2ca338d4992c740766c03b2530db981aef7409dfc1f9dd97e13dca30e8cac18bbab66ab363a0c06d67af4e5d7c)).1
private def s22 : State := .power 531441 797161 5 2 4
private def z22 : Certificate := (decode 4096 (inflate 24 0x7b31e28307e9918300f681bc1e60379a53c8b66c4eee66b9dab7c)).1
private def s23 : State := .scan 13286025 24711991 37 5
private def z23 : Certificate := (decode 4096 (inflate 154 0x32e3a50dd02e75533a532c0f52d58af6ea0e16067831ba258bc9e9573a955b4c01be47ee4adeba032286170af22407912b20f268d458c28d9830c3cb78aab00d1f7833dfb2d8ed167131bbdd7899d0c41e4c633d5d56f09581851f34f48f20dc10019d54bdd141f6cbed143c3d225863c070706cd9955e8ef2e1c37e55f583635baab32ac0347c192ca5aae16c307c061cf5b10c18280379e95b355863c3dfd922b1e060930cdabd3379557b0a)).1
private def s24 : State := .power 531441 797161 5 2 5
private def z24 : Certificate := (decode 4096 (inflate 97 0x3679e5c6c61e962bb7cf7865ceab03e586e9e56740df1fd2861bd6121bdcce8ce17043c19760c53d2255b5fda3c0c0f22407fe92f9ac33c46a7459cc47f4c8d98421ea6f971601906d2c3e48ab71dfc02bc18a7ba50b679573a18ac8dd0c37e9030f4dedacbc6335812c6bb7c)).1
private def s25 : State := .power 531441 797161 5 2 5
private def z25 : Certificate := (decode 4096 (inflate 1 0x1f)).1
private def s26 : State := .power 531441 797161 5 2 6
private def z26 : Certificate := (decode 4096 (inflate 4 0xb61e22d7c)).1
private def s27 : State := .power 531441 797161 5 2 7
private def z27 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s28 : State := .power 531441 797161 5 2 8
private def z28 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s29 : State := .power 531441 797161 5 2 9
private def z29 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s30 : State := .power 531441 797161 5 2 10
private def z30 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s31 : State := .power 531441 797161 5 2 11
private def z31 : Certificate := (decode 4096 (inflate 0 0x0)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s8.Closed ∧ s22.Closed ∧ s25.Closed ∧ s26.Closed ∧ s27.Closed ∧ s28.Closed ∧ s29.Closed ∧ s30.Closed ∧ s31.Closed := by
  have h0 : s0.Closed :=
    checkCertificate_sound z0 s0 [] True.intro (by decide +kernel)
  have h1 : s1.Closed :=
    checkCertificate_sound z1 s1 [] True.intro (by decide +kernel)
  have h2 : s2.Closed :=
    checkCertificate_sound z2 s2 [] True.intro (by decide +kernel)
  have h3 : s3.Closed :=
    checkCertificate_sound z3 s3 [s2,s1] ⟨h2,⟨h1,True.intro⟩⟩ (by decide +kernel)
  have h4 : s4.Closed :=
    checkCertificate_sound z4 s4 [s3,s0] ⟨h3,⟨h0,True.intro⟩⟩ (by decide +kernel)
  have h5 : s5.Closed :=
    checkCertificate_sound z5 s5 [] True.intro (by decide +kernel)
  have h6 : s6.Closed :=
    checkCertificate_sound z6 s6 [s5] ⟨h5,True.intro⟩ (by decide +kernel)
  have h7 : s7.Closed :=
    checkCertificate_sound z7 s7 [] True.intro (by decide +kernel)
  have h8 : s8.Closed :=
    checkCertificate_sound z8 s8 [s4,s6,s7] ⟨h4,⟨h6,⟨h7,True.intro⟩⟩⟩ (by decide +kernel)
  have h9 : s9.Closed :=
    checkCertificate_sound z9 s9 [] True.intro (by decide +kernel)
  have h10 : s10.Closed :=
    checkCertificate_sound z10 s10 [] True.intro (by decide +kernel)
  have h11 : s11.Closed :=
    checkCertificate_sound z11 s11 [] True.intro (by decide +kernel)
  have h12 : s12.Closed :=
    checkCertificate_sound z12 s12 [] True.intro (by decide +kernel)
  have h13 : s13.Closed :=
    checkCertificate_sound z13 s13 [s12] ⟨h12,True.intro⟩ (by decide +kernel)
  have h14 : s14.Closed :=
    checkCertificate_sound z14 s14 [s13,s11] ⟨h13,⟨h11,True.intro⟩⟩ (by decide +kernel)
  have h15 : s15.Closed :=
    checkCertificate_sound z15 s15 [] True.intro (by decide +kernel)
  have h16 : s16.Closed :=
    checkCertificate_sound z16 s16 [s15] ⟨h15,True.intro⟩ (by decide +kernel)
  have h17 : s17.Closed :=
    checkCertificate_sound z17 s17 [] True.intro (by decide +kernel)
  have h18 : s18.Closed :=
    checkCertificate_sound z18 s18 [s17,s16,s14,s10,s9] ⟨h17,⟨h16,⟨h14,⟨h10,⟨h9,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h19 : s19.Closed :=
    checkCertificate_sound z19 s19 [] True.intro (by decide +kernel)
  have h20 : s20.Closed :=
    checkCertificate_sound z20 s20 [] True.intro (by decide +kernel)
  have h21 : s21.Closed :=
    checkCertificate_sound z21 s21 [s20,s19] ⟨h20,⟨h19,True.intro⟩⟩ (by decide +kernel)
  have h22 : s22.Closed :=
    checkCertificate_sound z22 s22 [s18,s21] ⟨h18,⟨h21,True.intro⟩⟩ (by decide +kernel)
  have h23 : s23.Closed :=
    checkCertificate_sound z23 s23 [] True.intro (by decide +kernel)
  have h24 : s24.Closed :=
    checkCertificate_sound z24 s24 [s23] ⟨h23,True.intro⟩ (by decide +kernel)
  have h25 : s25.Closed :=
    checkCertificate_sound z25 s25 [s24] ⟨h24,True.intro⟩ (by decide +kernel)
  have h26 : s26.Closed :=
    checkCertificate_sound z26 s26 [] True.intro (by decide +kernel)
  have h27 : s27.Closed :=
    checkCertificate_sound z27 s27 [] True.intro (by decide +kernel)
  have h28 : s28.Closed :=
    checkCertificate_sound z28 s28 [] True.intro (by decide +kernel)
  have h29 : s29.Closed :=
    checkCertificate_sound z29 s29 [] True.intro (by decide +kernel)
  have h30 : s30.Closed :=
    checkCertificate_sound z30 s30 [] True.intro (by decide +kernel)
  have h31 : s31.Closed :=
    checkCertificate_sound z31 s31 [] True.intro (by decide +kernel)
  exact ⟨h8, h22, h25, h26, h27, h28, h29, h30, h31⟩

private theorem close0 : (State.power 531441 797161 5 2 3).Closed := allRoots.1
private theorem close1 : (State.power 531441 797161 5 2 4).Closed := allRoots.2.1
private theorem close2 : (State.power 531441 797161 5 2 5).Closed := allRoots.2.2.1
private theorem close3 : (State.power 531441 797161 5 2 6).Closed := allRoots.2.2.2.1
private theorem close4 : (State.power 531441 797161 5 2 7).Closed := allRoots.2.2.2.2.1
private theorem close5 : (State.power 531441 797161 5 2 8).Closed := allRoots.2.2.2.2.2.1
private theorem close6 : (State.power 531441 797161 5 2 9).Closed := allRoots.2.2.2.2.2.2.1
private theorem close7 : (State.power 531441 797161 5 2 10).Closed := allRoots.2.2.2.2.2.2.2.1
private theorem close8 : (State.power 531441 797161 5 2 11).Closed := allRoots.2.2.2.2.2.2.2.2

end V12


namespace V13
private def dictionary : Array (Array (ℕ × ℕ)) := #[
  #[(0x5555,2), (0xaaaa,2), (0x55555555,4), (0xaaaaaaaa,4), (0x5555555555555555,8), (0xaaaaaaaaaaaaaaaa,8), (0x1830,2), (0xaaaaaa,3), (0x555555,3), (0xc306,2), (0x618,2), (0x1860,2), (0xc60,2), (0xc18,2), (0x8630,2), (0xc61,2)],
  #[(0x3060,2), (0x8306,2), (0xc618,2), (0x3180,2), (0x1863,2), (0x55555555555555555555555555555555,16), (0x5555555555,5), (0x18c,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16), (0x1bd5,2), (0xc18c,2), (0xf5555555,4), (0xaaaaaaaaaa,5), (0xaaaaaaaaaaaaaa,7), (0xc31860,3), (0xc603,2)],
  #[(0xc30630,3), (0x3186,2), (0x3061,2), (0xc3060,3), (0xdea,2), (0xc030,2), (0x8c30,2), (0xc186,2), (0xaaab,2), (0x7eec,2), (0xc183,2), (0xc01,2), (0x8303,2), (0x183063,3), (0x31bd,2), (0x3f76,2)],
  #[(0xc6031,3), (0xf555,2), (0xcf1e,2), (0x6181,2), (0xc30,2), (0xc181,2), (0x555555555555,6), (0x61830,3), (0xaaaaab,3), (0xf0de,2), (0x19ea,2), (0xc618c30,4), (0xbd555555,4), (0xc31860,4), (0xfbb3,2), (0xc180,2)],
  #[(0x60c306,3), (0xaaaaaaaaaaaa,6), (0xfdd9,2), (0x8630c0,3), (0xd555,2), (0x9e3c,2), (0xaaaaaaab,4), (0xfdd8,2), (0x6bbb,2), (0x31ea,2), (0x18c3,2), (0x9ef3,2), (0xc18c06,3), (0xc03,2), (0xfeec,2), (0x30618c,3)],
  #[(0xc18306,3), (0xfbb0,2), (0x4fdd,2), (0x79ef,2), (0x7aaa,2), (0x60c6,2), (0xc6018,3), (0x7bc7,2), (0xf555555555,5), (0xd55555,3), (0x5603,2), (0xf761,2), (0xc063,2), (0x618c3,3), (0x7aaaaaaaaaaaaaaa,8), (0x1eaaaa,3)],
  #[(0x186300,3), (0xc0186,3), (0x600c31860,5), (0x30618c0600c31860,8), (0x3180c18306,5), (0xeecf1e,3), (0x618180,3), (0xc060,2), (0x60c,2), (0x3def,2), (0xe78f,2), (0x78f0,2), (0x3de7,2), (0x1860c603,4), (0x183063018c,5), (0x8306183063018c,7)],
  #[(0xdd86,2), (0x37aaaaaaaa,5), (0x618c30630,5), (0xc60180618c30630,8), (0xc303,2), (0x5663,2), (0x3063,2), (0x3cf7,2), (0x6f55,2), (0x619ea,3), (0xc0c3,2), (0x6f5555,3), (0x8dea,2), (0x7aaaaaaaaa,5), (0x598f,2), (0x56f5555555,5)],
  #[(0x183061,3), (0xbb061830,4), (0xc306018,4), (0x3030,2), (0xadea,2), (0x7aadea,3), (0x5618,2), (0x555555555555555555555555,12), (0x18630,3), (0x6018630,4), (0x1806018630,5), (0xc030c618,4), (0x186300c030c618,7), (0x4fee,2), (0xc3186,3), (0x3180c618,4)],
  #[(0xc60c3,3), (0x3d5555,3), (0x3180c1830630618c0600c31860,13), (0x618180c603,5), (0xc3060618180c603,8), (0x60c3060618180c603,9), (0x8303060c3060618180c603,11), (0xc618303060c3060618180c603,13), (0xc180c618303060c3060618180c603,15), (0x5555555555555555555555555555555555555555555555555555555555555555,32), (0xd55555555555,6), (0x60c186,3), (0x318060,3), (0xc6180,3), (0x303,2), (0x60c3060618c3,6)],
  #[(0x3d5555555555,6), (0xf3de,2), (0x1e78f0,3), (0x318630c0,4), (0xc318630c0,5), (0xc18c30,3), (0x18630c01,4), (0x183060c6,4), (0x31bd55,3), (0x30c18,3), (0x3dea,2), (0x3d55,2), (0xeecd,2), (0x7bc79e3c,4), (0x7aaaaaab,4), (0xbb3c,2)],
  #[(0x1fbb3c,3), (0x8630c618,4), (0x6f5,2), (0xf55555555555,6), (0xfbb1,2), (0x1803,2), (0x60c18,3), (0x7863,2), (0x7dd9,2), (0xf767,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,32), (0x30c618,3), (0xc60318630,5), (0xe18f,2), (0x61bd5,3), (0x67aaaaaaaaaa,6)],
  #[(0xcf5555555,5), (0x555555555555555556,9), (0x318f,2), (0xc60318306183063018c,10), (0x6f555555,4), (0x1e1b,2), (0x37aaab,3), (0xf766,2), (0xe1bc,2), (0x1830c181,4), (0xc0630c60180618c30630,10), (0x1bd55555555555,7), (0xc01860c603,5), (0x18c183,3), (0xc30630,4), (0x619e,2)],
  #[(0xf555555,4), (0x5555555556,5), (0x37aa,2), (0x830c18,3), (0x7f76,2), (0x318607,3), (0xf5555555555555,7), (0xaaaaaaaaac,5), (0xaaaaaab0,4), (0xc18063,3), (0x67bc,2), (0xdeaaaaaaab,5), (0xbb0618300c618c30,8), (0xf0de18c3,4), (0xc187,2), (0xb0c6,2)],
  #[(0x1806018630c18c06,8), (0xaaaaaaaaaaaaaaaaab,9), (0x186301,3), (0x3060c18c,4), (0xc603060c18c,6), (0xc31860c603060c18c,9), (0xc0300c31860c603060c18c,11), (0x3180c618c0300c31860c603060c18c,15), (0x83060c60c3,5), (0x8061,2), (0xc601,2), (0xc603186300c030c618,9), (0x3180c1830630618c0600c318600c180c618303060c3060618180c603,28), (0xd555555555555555555555555555,14), (0x33d555555555555555555555555555,15), (0x60c30,3)],
  #[(0x80c0,2), (0xc180c183,4), (0x30618303,4), (0x630618303,5), (0xd5555555555555,7), (0x9eaa,2), (0xe78f0f,3), (0x6631,2), (0x1e78f0f3de,5), (0xae4fdd,3), (0xfdd98c,3), (0x3180c6,3), (0x6183180c6,5), (0x3180601863,5), (0x83018c,3), (0x18630c0183018c,7)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .scan 11518983675 22759753228 103 2
private def z0 : Certificate := (decode 4096 (inflate 90 0x33d17f9e74c133435343000f8c1a5b68ce4861b259afc2cf9bf7fbb32584bcf9bc7801863d91982454bc6fb2bc0f1ebc96462a5c67bb9814c187abd32631807d018b0cc62ad4a7437cfe247c54b58d84d3719139557fc20141f82bddf005747b08404667987)).1
private def s1 : State := .scan 21084921675 40997210212 37 2
private def z1 : Certificate := (decode 4096 (inflate 101 0x788d6a4300c0601ad10b305d257f0c7d9f1d3d00a180d9e0641a6e60304969910d44573257223fd763d71dcf4e0c89b03ff718c2fd3f7018dbffb0d67e1d914ed2ff0190b8d5520aba5f9d8c1a4b6d7999fa3c54ed88079b1e83f941fe0f6cfd0246a39f8cc0beff6b4c091e01fab30f7f4)).1
private def s2 : State := .scan 39858075 74136004 31 3
private def z2 : Certificate := (decode 4096 (inflate 77 0x1ef9aec7405dd81be1527d72ddbb457ac02eac678fdad8bcac1590f65d6c6cdd3ea987aae9e8dbaddccf3c3dd1f698015c5ebbbb379eb756f41d58794cb8c3d69802cf596a0f4a0787a59eacb2ef1e1e957aa599edb744)).1
private def s3 : State := .scan 39858075 74136004 17 3
private def z3 : Certificate := (decode 4096 (inflate 151 0x3c0c2e780b9284bc3c6d40c0303432cf1a837a900c6968021206cf00502838541af400300c379b5ceeec01666f40631ba7c07f72df80ab2a49b60af0f06fbcc1d6bb84ca1a73063780dac477730c7abd811707cec63bb03e7630b8d87b7ac999e2830c43d18039ec7f6cc1876d419788a95ca7b471b3ea63c03a787ae07bcf2047694c8419a4d99b252ded6ddd3cf78e2e25f06634d0cf463bb7531768531e0eb301ecaea7b3d5186f44)).1
private def s4 : State := .scan 996451875 1867749004 31 3
private def z4 : Certificate := (decode 4096 (inflate 131 0x715875f5631e8af0307aec830e261efcee618050dc3e140382b7d639d78f74f00e64f0aba3e49056151e67b1d4b7a82ada9260628c85dea297d5683dba988549f806e9f063423c79d64b0336f6a954c15e9986eb78e2b0f19f0c6fd652f37d4ff158304a46283c807a0ebbdc446457c80b301aeb974f10c37464537d002caf9d8f173c059bbd030c2f656303d536d52b1e57b00)).1
private def s5 : State := .power 1594323 2391484 5 6 3
private def z5 : Certificate := (decode 4096 (inflate 92 0xf1ee6431e44419e6f81201867b01d6d075f560c0df7fa40cdbd0b6f2a98bc7064e4314980ac3708c0c427794d87a0c300c96c29806f8a9631acf0c47a68638bc198fe125ee51e1ea7c52b35a0c71818f6d9a0c7863864277d082b01ecb698418dbcb30cbbeff48)).1
private def s6 : State := .power 1594323 2391484 5 2 3
private def z6 : Certificate := (decode 4096 (inflate 84 0x2be696c747f8bd1cb3aafd770ae569e37042fe36e980888c295e0924720aaf43bde811790f3b9a7a82c8399cb2c18e9adba2410f93e0f1e5c70c93c379418f71611f651e67c31bf594bc07c9435610d0a1bc056f1c60f1cfd282eb653f48)).1
private def s7 : State := .scan 1235600325 2372352128 59 3
private def z7 : Certificate := (decode 4096 (inflate 85 0x740a1d54faa398224c3aa2b05edde9ecb7eb30c0c697ccc023f82977749fa4fcfd5de97cc8cc220499da38066d5bf00ed97c5533cf6d5e88300dbe2a9713ebb18d16ee9e78303967c949e07b7ee856a1b1980346a3cf947083cccaa2b0f759)).1
private def s8 : State := .scan 1235600325 2372352128 43 3
private def z8 : Certificate := (decode 4096 (inflate 106 0x1e3caabd4bae3a70627ec683442130a0c4c3a714a680c1982605a36df1c0232fbba5913f728cf6063a5058c2b96ef731cc80dc3fec92070570750f127e1c4f890433ca5ee86005da2f0667c58b155e8410bcbe760c506789ce0b566d94dd8195fefd79cbc700af36ed96fe061f7c55427a4dea0acc3f00)).1
private def s9 : State := .power 39858075 74136004 31 1 3
private def z9 : Certificate := (decode 4096 (inflate 89 0x1e1e1bf443188d8f31c9a1dc60b187ff50f1129069c1913607fe219b064d2931d8c2dcbedda5b0353e78a57a0ab70fdc2183091444614ac537a03055848e3f60600de0aacdb572add630c462f2e801806f1d82ad25e189c83245c8eac7556776ea6dd4ab)).1
private def s10 : State := .scan 1474748775 2817168152 47 3
private def z10 : Certificate := (decode 4096 (inflate 97 0x1689a5ed3b51a50039f07578bee10a8f4928cb37bd022fa82c19d6f1d5980183b10f41d5acf6ea06593bbeab2a4869beed87a0a0560cc019643d19715f4bfe70fbe40d692f0c42ef47aec5eeea06d6ddfafc99e7ded59131b1d667a80ab3009e9470b54ab0f2a961245bab1bd1b)).1
private def s11 : State := .scan 39858075 74136004 43 4
private def z11 : Certificate := (decode 4096 (inflate 75 0xecec0bd6993d1cfcfa6593bd999253839ac39bd035819faf256348cc28c977450eeeae42a93380603067445ec00b2801831a69c4ad0638c0c7b4c4b28c0cbbc3d3130379675460af678809536dab7b4c6cafd00)).1
private def s12 : State := .scan 39858075 74136004 37 4
private def z12 : Certificate := (decode 4096 (inflate 115 0x7b9b6b84d2554c0ea60a3d24ec697225831831eb04364f8f2e363a33370de54b7e9045453a0d4c8842779c08227768ec630dd3dcee6c37510432ca4f1247650906d630769ee860076c79da184c6ff0231bd70ccf035861eea83b9a8f3b854ba2c85a8dd277798e3d28e30ec9e959d62b418c018939ea0374c2aa9806fc2ce06ed5)).1
private def s13 : State := .scan 39858075 74136004 23 4
private def z13 : Certificate := (decode 4096 (inflate 125 0x1ea98f0f183ee8077b362e27d760084f163c3ca4c75914730185060f06b864c1e8ccd8ad82060ce88eda8c4ba186eace07bc107aec606f030f06f43dbb56045733bb99e1837cdfba01dec10b9b083030f4ac63d6d0d3047c20c03fee4286f1c58696f3d88975ab406e7061bd1c6d51c61d9cedc640c1754a2fab0604262f2198e1a5d7f2c0c18f1d5633d8f44)).1
private def s14 : State := .scan 996451875 1867749004 37 4
private def z14 : Certificate := (decode 4096 (inflate 107 0x33c36c33c0c3bc867844802bd7053a37022c6c20d17989d07ebb067f2365e6ff72f3039030275380619e82ac8518ec20c31b56045a2ff735d0d61d51bdd7c1f6419782b06fb6063d47166c63c443490b6307a82ae67dc20dbb618039f4158cbe46f6ac18307358731a750355c29eb0099fd7b63c830f6f13c)).1
private def s15 : State := .power 1594323 2391484 5 2 4
private def z15 : Certificate := (decode 4096 (inflate 91 0x1e97de559ea505d6cd2d86e09f061e6c60dc78794981b0a84e3ef219e0614183c18375907dbb431eaf608601bf4e15c65dd6d003067c00e729eac7560c08480ec3ae55d6d070be043982ea8e2b2172531c9157858eaac1f59573b19f06ee83fa227d639dab48)).1
private def s16 : State := .power 1594323 2391484 5 2 5
private def z16 : Certificate := (decode 4096 (inflate 79 0x3ed8aa6b9dbb4f1718186e83922a9a14271835c6c33c0de0ef5adc478ac780ac032fe97eacc2bd8b20c786788bc7913a81ac254006f49154c30795a626018baf0b0759d4002bc7ae1a3378ad0796eaa6f41e120c1e96f3548)).1
private def s17 : State := .power 1594323 2391484 5 2 5
private def z17 : Certificate := (decode 4096 (inflate 1 0x1f)).1
private def s18 : State := .power 1594323 2391484 5 2 6
private def z18 : Certificate := (decode 4096 (inflate 4 0xb9d7b48)).1
private def s19 : State := .power 1594323 2391484 5 2 7
private def z19 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s20 : State := .power 1594323 2391484 5 2 8
private def z20 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s21 : State := .power 1594323 2391484 5 2 9
private def z21 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s22 : State := .power 1594323 2391484 5 2 10
private def z22 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s23 : State := .power 1594323 2391484 5 2 11
private def z23 : Certificate := (decode 4096 (inflate 0 0x0)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s6.Closed ∧ s15.Closed ∧ s17.Closed ∧ s18.Closed ∧ s19.Closed ∧ s20.Closed ∧ s21.Closed ∧ s22.Closed ∧ s23.Closed := by
  have h0 : s0.Closed :=
    checkCertificate_sound z0 s0 [] True.intro (by decide +kernel)
  have h1 : s1.Closed :=
    checkCertificate_sound z1 s1 [] True.intro (by decide +kernel)
  have h2 : s2.Closed :=
    checkCertificate_sound z2 s2 [] True.intro (by decide +kernel)
  have h3 : s3.Closed :=
    checkCertificate_sound z3 s3 [s2,s1,s0] ⟨h2,⟨h1,⟨h0,True.intro⟩⟩⟩ (by decide +kernel)
  have h4 : s4.Closed :=
    checkCertificate_sound z4 s4 [] True.intro (by decide +kernel)
  have h5 : s5.Closed :=
    checkCertificate_sound z5 s5 [] True.intro (by decide +kernel)
  have h6 : s6.Closed :=
    checkCertificate_sound z6 s6 [s3,s4,s5] ⟨h3,⟨h4,⟨h5,True.intro⟩⟩⟩ (by decide +kernel)
  have h7 : s7.Closed :=
    checkCertificate_sound z7 s7 [] True.intro (by decide +kernel)
  have h8 : s8.Closed :=
    checkCertificate_sound z8 s8 [s7] ⟨h7,True.intro⟩ (by decide +kernel)
  have h9 : s9.Closed :=
    checkCertificate_sound z9 s9 [s8] ⟨h8,True.intro⟩ (by decide +kernel)
  have h10 : s10.Closed :=
    checkCertificate_sound z10 s10 [] True.intro (by decide +kernel)
  have h11 : s11.Closed :=
    checkCertificate_sound z11 s11 [] True.intro (by decide +kernel)
  have h12 : s12.Closed :=
    checkCertificate_sound z12 s12 [s11,s10] ⟨h11,⟨h10,True.intro⟩⟩ (by decide +kernel)
  have h13 : s13.Closed :=
    checkCertificate_sound z13 s13 [s12,s9] ⟨h12,⟨h9,True.intro⟩⟩ (by decide +kernel)
  have h14 : s14.Closed :=
    checkCertificate_sound z14 s14 [] True.intro (by decide +kernel)
  have h15 : s15.Closed :=
    checkCertificate_sound z15 s15 [s13,s14] ⟨h13,⟨h14,True.intro⟩⟩ (by decide +kernel)
  have h16 : s16.Closed :=
    checkCertificate_sound z16 s16 [] True.intro (by decide +kernel)
  have h17 : s17.Closed :=
    checkCertificate_sound z17 s17 [s16] ⟨h16,True.intro⟩ (by decide +kernel)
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
  exact ⟨h6, h15, h17, h18, h19, h20, h21, h22, h23⟩

private theorem close0 : (State.power 1594323 2391484 5 2 3).Closed := allRoots.1
private theorem close1 : (State.power 1594323 2391484 5 2 4).Closed := allRoots.2.1
private theorem close2 : (State.power 1594323 2391484 5 2 5).Closed := allRoots.2.2.1
private theorem close3 : (State.power 1594323 2391484 5 2 6).Closed := allRoots.2.2.2.1
private theorem close4 : (State.power 1594323 2391484 5 2 7).Closed := allRoots.2.2.2.2.1
private theorem close5 : (State.power 1594323 2391484 5 2 8).Closed := allRoots.2.2.2.2.2.1
private theorem close6 : (State.power 1594323 2391484 5 2 9).Closed := allRoots.2.2.2.2.2.2.1
private theorem close7 : (State.power 1594323 2391484 5 2 10).Closed := allRoots.2.2.2.2.2.2.2.1
private theorem close8 : (State.power 1594323 2391484 5 2 11).Closed := allRoots.2.2.2.2.2.2.2.2

end V13


private theorem allBranches (v r : ℕ) (vLo : 8 ≤ v) (vHi : v < 14) (rLo : 3 ≤ r) (rHi : r ≤ 11) :
    Power (3^v) (powerSum 3 v) 5 2 r := by
  interval_cases v

  · interval_cases r <;> first | exact V8.close0 | exact V8.close1 | exact V8.close2 | exact V8.close3 | exact V8.close4 | exact V8.close5 | exact V8.close6 | exact V8.close7 | exact V8.close8

  · interval_cases r <;> first | exact V9.close0 | exact V9.close1 | exact V9.close2 | exact V9.close3 | exact V9.close4 | exact V9.close5 | exact V9.close6 | exact V9.close7 | exact V9.close8

  · interval_cases r <;> first | exact V10.close0 | exact V10.close1 | exact V10.close2 | exact V10.close3 | exact V10.close4 | exact V10.close5 | exact V10.close6 | exact V10.close7 | exact V10.close8

  · interval_cases r <;> first | exact V11.close0 | exact V11.close1 | exact V11.close2 | exact V11.close3 | exact V11.close4 | exact V11.close5 | exact V11.close6 | exact V11.close7 | exact V11.close8

  · interval_cases r <;> first | exact V12.close0 | exact V12.close1 | exact V12.close2 | exact V12.close3 | exact V12.close4 | exact V12.close5 | exact V12.close6 | exact V12.close7 | exact V12.close8

  · interval_cases r <;> first | exact V13.close0 | exact V13.close1 | exact V13.close2 | exact V13.close3 | exact V13.close4 | exact V13.close5 | exact V13.close6 | exact V13.close7 | exact V13.close8


end OddWeirdTinySearch

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro b q j vLo vHi twoFive evenFive base prime coprime largest
  dsimp only
  intro bound odd abundant primitive many deficiency remainder primeEq before after divides positive cases
  exact OddWeirdTinySearch.tinyImpossible OddWeirdTinySearch.allBranches vLo vHi twoFive base prime
    coprime largest (by omega) odd many deficiency primeEq bound positive cases
