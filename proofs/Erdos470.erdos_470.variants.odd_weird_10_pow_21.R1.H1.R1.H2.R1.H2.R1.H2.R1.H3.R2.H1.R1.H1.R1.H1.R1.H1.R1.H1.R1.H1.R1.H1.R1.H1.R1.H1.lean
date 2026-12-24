import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
At valuation three with a factor five, centered divisor intervals bound the
positive excess below 315. Congruences and representative subsets of the
prefix divisors exclude every remaining excess.

Research by Maurizio Parton with Codex. Uses the coordinate lemmas from #15985
and the interval criteria of the direct ancestors.
-/


namespace OddWeirdThreeFiveTiny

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

end OddWeirdThreeFiveTiny

namespace OddWeirdThreeFiveCoordinates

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


end OddWeirdThreeFiveCoordinates

namespace OddWeirdThreeFiveCoordinates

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

theorem index_one_le {p : ℕ} (hp : 0 < p) (e : ℕ) : (1:ℚ) ≤ index p e := by
  have pos : (0:ℚ)<(p:ℚ)^e := pow_pos (by exact_mod_cast hp) _
  rw [index,le_div_iff₀ pos,one_mul]
  exact_mod_cast powerSum_ge_pow p e

theorem coordinate_one_le {xs : Coordinates} (h : ∀ x ∈ xs, 0 < x.1) :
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

theorem index_mono_exponent {p : ℕ} (hp : 0 < p) : Monotone (index p) := by
  apply monotone_nat_of_le_succ
  intro e
  have hpow : (0:ℚ)<(p:ℚ)^e := pow_pos (by exact_mod_cast hp) _
  have hpq : (0:ℚ)<p := by exact_mod_cast hp
  rw [index,index,powerSum_succ_mul]
  push_cast
  rw [pow_succ,div_le_div_iff₀ hpow (mul_pos hpow hpq)]
  nlinarith

theorem index_antitone_base {p q e : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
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

theorem tailDen_pos {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 < tailDen p r := by
  induction r generalizing p with
  | zero => simp [tailDen]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

theorem tailUpper_eq {p : ℕ} (hp : 1 < p) (r : ℕ) :
    tailUpper p r = (tailNum p r:ℚ)/(tailDen p r:ℚ) := by
  induction r generalizing p with
  | zero => simp [tailUpper,tailNum,tailDen]
  | succ r ih =>
    rw [tailUpper,ih (by omega)]
    simp only [limitingIndex,tailNum,tailDen,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one,
      div_mul_div_comm]

end OddWeirdThreeFiveCoordinates


/-
Exception classification for the valuation-15 odd primitive-abundant slice.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The sound search calculus is adapted from the verified OddWeirdThreeFiveCoordinates.Core
module (itself extending H4, PR #149992). Here the rejected predicate excludes
the listed cofactor values, and a new terminal rule recognizes those values.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdThreeFiveCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1 ≤ p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdThreeFiveCoordinates

namespace OddWeirdThreeFiveCoordinates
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

end OddWeirdThreeFiveCoordinates

namespace OddWeirdThreeFiveCoordinates
open Finset

theorem lastRepeated_of_max {xs : Coordinates} {q e : ℕ}
    (ho : xs.Pairwise (fun x y => x.1 < y.1)) (mem : (q,e)∈xs)
    (max : ∀ x∈xs, x.1 ≤ q) (rep : 2 ≤ e) : LastRepeated xs := by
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

end OddWeirdThreeFiveCoordinates



namespace OddWeirdThreeFiveArithmetic

open OddWeirdThreeFiveCoordinates

private def Candidate (b s q e : ℕ) : Prop :=
  (¬ 3 ∣ s ∧ ¬ 5 ∣ s) ∧ b ≤ s ∧ s < 2*b ∧
    (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧ OddWeirdThreeFiveTiny.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdThreeFiveTiny.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdThreeFiveTiny.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdThreeFiveTiny.powerSum q e := by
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
  have hn : 0 < n := by
    by_contra! h
    have zero : n=0 := by omega
    have absurd := candidate.2.2.1
    simp [zero] at absurd
  have denom : 0 < n*tailDen p (r+1) := Nat.mul_pos hn (tailDen_pos positive _)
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
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdThreeFiveTiny.powerSum q e at actual
  have full : 2*(n*number tail) < s*divisorSum tail := by
    simpa only [tail,totalNumber,totalSigma,Nat.mul_assoc] using actual
  have nTail : 0 < n*number tail := Nat.mul_pos hn (number_pos (tail_primes fits))
  have excessive : (2:ℚ) < ((s*divisorSum tail:ℕ):ℚ)/((n*number tail:ℕ):ℚ) := by
    rw [lt_div_iff₀ (by exact_mod_cast nTail)]
    exact_mod_cast full
  rw [prefix_index] at excessive
  exact (not_lt_of_ge limit) excessive

private theorem prefix_high_mono (n s p : ℕ) {e a : ℕ} (order : e ≤ a)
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
  have hp0 : 0 < p := by omega
  have h := index_le_limitingIndex (p:=p) (e:=a) positive
  unfold index limitingIndex at h
  rw [div_le_div_iff₀ (pow_pos (by exact_mod_cast hp0) _) (sub_pos.mpr hp)] at h
  have geom : powerSum p a*(p-1) ≤ p*p^a := by
    exact_mod_cast (show (powerSum p a : ℚ)*((p-1:ℕ):ℚ) ≤ (p:ℚ)*(p:ℚ)^a by
      rwa [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one])
  have le : (s*powerSum p a*tailNum (p+2) (r+1))*(p-1) ≤
      (2*(n*p^a)*tailDen (p+2) (r+1))*(p-1) := by
    calc
      _ = (s*tailNum (p+2) (r+1))*(powerSum p a*(p-1)) := by ac_rfl
      _ ≤ (s*tailNum (p+2) (r+1))*(p*p^a) := Nat.mul_le_mul_left _ geom
      _ = (s*p*tailNum (p+2) (r+1))*p^a := by ac_rfl
      _ ≤ (2*n*(p-1)*tailDen (p+2) (r+1))*p^a := Nat.mul_le_mul_right _ bound
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_right le (by omega : 0 < p-1)

theorem close_terminal {n s p : ℕ} (check : OddWeirdThreeFiveTiny.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdThreeFiveTiny.checkTerminal_sound check current.2.1 current.2.2.1.le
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
  decide (3 ∣ s ∨ 5 ∣ s) || OddWeirdThreeFiveTiny.checkTerminal (10^21) n s p ||
    !(primeTest (OddWeirdThreeFiveTiny.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (divides | arithmetic) | composite
  · exact close_sigma divides
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdThreeFiveTiny.lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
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
      decide (1 < p ∧ s*tailNum p (r+1) ≤ 2*n*tailDen p (r+1))
  | .power n s p e r =>
      decide (3 ∣ s ∨ 5 ∣ s) || decide (0 < p ∧ 10^21 ≤ (n*p^e)*tailMinimum (p+2) (r+1)) ||
      decide (2*(n*p^e) ≤ s*powerSum p e) ||
      decide (1 < p ∧ s*p*tailNum (p+2) (r+1) ≤ 2*n*(p-1)*tailDen (p+2) (r+1))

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

end OddWeirdThreeFiveArithmetic

namespace OddWeirdThreeFiveFloors

open OddWeirdThreeFiveCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdThreeFiveArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdThreeFiveArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdThreeFiveFloors

namespace OddWeirdThreeFiveDeficiency

private theorem bernoulliRatio {r k : ℕ} (rOne : 1 < r) (more : k < r) :
    ((r:ℚ)/((r:ℚ)-1))^k ≤ (r:ℚ)/((r:ℚ)-k) := by
  have rp : (0:ℚ) < r := by exact_mod_cast (show 0 < r by omega)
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
  have kPos : 0 < k := by by_contra! zero; simp [show k=0 by omega] at natural
  have wider := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left beyond (by decide : 0<2)) kPos
  have need := Nat.mul_le_mul_right r enough
  have rotate : 2*(9*r)*k = (18*k)*r := by ring
  rw [rotate] at wider
  exact natural.not_ge (wider.le.trans need)

open OddWeirdThreeFiveCoordinates

private theorem productIndexBound {xs : Coordinates} {r : ℕ} (rOne : 1 < r)
    (lower : ∀ x ∈ xs, r ≤ x.1) :
    (xs.map fun x => index x.1 x.2).prod ≤ ((r:ℚ)/((r:ℚ)-1))^xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨p,e⟩
    have h := lower (p,e) (by simp)
    have first := (index_le_limitingIndex (e:=e) (show 1 < p by omega)).trans (limitingIndex_antitone rOne h)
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
  have rounded : s*d ≤ n*m := by exact_mod_cast le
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
    simp [number,pow_pos (by omega : 0 < p),pow_pos (by decide : 0<(3:ℕ)),pow_pos (by decide : 0<(5:ℕ))]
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
        (Nat.pow_le_pow_right (by decide : 0 < 5) (show 2 ≤ a by omega)) (large.trans floorP))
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
    !(OddWeirdThreeFiveArithmetic.primeTest p && OddWeirdThreeFiveArithmetic.primeTest r &&
      decide (11 ≤ p ∧ p < r ∧ m<950000 ∧ s<2*m)) || decide (216 ≤ 2*m-s)

theorem smallNextPrefixDeficit {v a p b r c : ℕ} (vLo : 5 ≤ v) (vHi : v ≤ 6)
    (aPos : 0 < a) (bPos : 0 < b) (cPos : 0 < c) (pLo : 11 ≤ p) (rLo : 13 ≤ r)
    (pPrime : p.Prime) (rPrime : r.Prime) (after : p < r) (least : 2 ≤ a → 17 ≤ p)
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
    have big := (Nat.pow_le_pow_left pLo 2).trans (Nat.pow_le_pow_right pPrime.pos (show 2 ≤ b by omega))
    exact small.not_ge ((by decide : 950000 ≤ 3^5*(5*(11^2*13))).trans
      (floor fiveOne big (rLo.trans rOne)))
  have cOne : c=1 := by
    by_contra unequal
    have big := (Nat.pow_le_pow_left rLo 2).trans (Nat.pow_le_pow_right rPrime.pos (show 2 ≤ c by omega))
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
  exact decide_eq_true_eq.mp (by simpa only [(OddWeirdThreeFiveArithmetic.primeTest_true p).mpr pPrime,
    (OddWeirdThreeFiveArithmetic.primeTest_true r).mpr rPrime,pLo,after,small,deficient,and_self,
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
  have factor (d k : ℕ) (dLo : d ≤ v) (kLo : k ≤ a) : 3^d*5^k*p ∈ n.properDivisors := by
    have prod := mul_dvd_mul_right (mul_dvd_mul (pow_dvd_pow 3 dLo) (pow_dvd_pow 5 kLo)) p
    exact Nat.mem_properDivisors.mpr ⟨prod.trans divides,
      (Nat.le_of_dvd (by positivity) prod).trans_lt small⟩
  have after : 11 ≤ p := by
    by_contra! h
    have eq : p=7 := by interval_cases p <;> first | decide | exact ((by decide : ¬ Nat.Prime _) pPrime).elim
    subst p
    exact sevenFiveNotDeficient (primitive _ (factor 3 1 (by omega) aLo))
  refine ⟨after,?_⟩
  intro high
  by_contra! h
  have cases : p=11 ∨ p=13 := by interval_cases p <;> first | decide | exact ((by decide : ¬ Nat.Prime _) pPrime).elim
  exact twoFiveSmallPrime cases (primitive _ (factor 5 2 vLo high))

theorem enoughProperSum {b q j p r t : ℕ} (bPos : 0 < b) (b3 : 3 ∣ b) (pPrime : p.Prime) (rPrime : r.Prime)
    (pLo : 11 ≤ p) (order : p < r) (last : r+2 ≤ t)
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
    have cap (P R T : ℕ) (hp : P ≤ p) (hr : R ≤ r) (ht : T ≤ t)
        (numerical : 2004078*3 ≤ 3^5*5*P*R*T) : 2004078*3 ≤ 3^5*5*p*r*t :=
      numerical.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) hr) ht)
    by_cases largeP : 17 ≤ p
    · exact cap 17 18 20 largeP (by omega) (by omega) (by decide)
    · have pSplit : p=11 ∨ p=13 := by
        interval_cases p <;> first | decide | exact ((by decide : ¬ Nat.Prime _) pPrime).elim
      rcases pSplit with rfl | rfl
      · have rLarge : 23 ≤ r := by
          by_contra! h
          interval_cases r <;> first
          | exact (notCases (by decide)).elim
          | exact ((by decide : ¬ Nat.Prime _) rPrime).elim
        exact cap 11 23 25 (by decide) rLarge (by omega) (by decide)
      · have rLarge : 19 ≤ r := by
          by_contra! h
          interval_cases r <;> first
          | exact (notCases (by decide)).elim
          | exact ((by decide : ¬ Nat.Prime _) rPrime).elim
        exact cap 13 19 21 (by decide) rLarge (by omega) (by decide)
  have member : b/3 ∈ b.properDivisors := Nat.mem_properDivisors.mpr
    ⟨Nat.div_dvd_of_dvd b3,Nat.div_lt_self bPos (by decide)⟩
  have lower := (Nat.le_div_iff_mul_le (by decide : 0<3)).mpr (large.trans (Nat.le_of_dvd bPos divides))
  exact lower.trans (Finset.single_le_sum (fun d _ => Nat.zero_le d) member)

end OddWeirdThreeFiveDeficiency


namespace OddWeirdThreeFiveIntervals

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


end OddWeirdThreeFiveIntervals
namespace OddWeirdThreeFiveIntervals

open OddWeirdThreeFiveCoordinates Finset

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


end OddWeirdThreeFiveIntervals

namespace OddWeirdThreeFiveArithmetic

open OddWeirdThreeFiveCoordinates ArithmeticFunction Finset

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


end OddWeirdThreeFiveArithmetic

namespace OddWeirdThreeFiveIntervals

open OddWeirdThreeFiveCoordinates OddWeirdThreeFiveDeficiency OddWeirdThreeFiveFloors Finset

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
  have positiveP : 0 < p := by omega
  have positiveR : 0 < r := by omega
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
    (value : 5 ≤ v) (upper : v≤6) (five : 1 ≤ k)
    (fits : TailFits 5 ((5,k)::(p,a)::(r,b)::(t,c)::(zs++[(q,j+2)])))
    (valid : PrimeCoordinates ((3,v)::(5,k)::(p,a)::(r,b)::(t,c)::(zs++[(q,j+2)])))
    (cap : let n := 3^v*5^k*p^a*r^b*t^c*number zs*q^(j+2); n<10^21)
    (oddB : Odd (3^v*5^k*p^a*r^b*t^c*number zs))
    (abundant : (3^v*5^k*p^a*r^b*t^c*number zs*q^(j+2)).Abundant)
    (primitive : ∀ d∈(3^v*5^k*p^a*r^b*t^c*number zs*q^(j+2)).properDivisors,d.Deficient) :
    ∃ L, 1 ≤ L ∧ L≤315 ∧ 2004078 ≤ (∑ d ∈ (3^v*5^k*p^a*r^b*t^c*number zs).properDivisors,d) ∧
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
  have ap : 0 < a := pf.2.2.2.2.1
  have bp : 0 < b := rf.2.2.2.2.1
  have cp : 0 < c := tf.2.2.2.2.1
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
  have aGap := initialPrefixDeficit value (show 0 < k by omega) ap pLo largeK
  change 216 ≤ 2*number first-divisorSum first at aGap
  have aCount : afterFirst.length ≤ 12 := by simp [afterFirst,tail] at length ⊢; omega
  have aFit : 9*r ≤ number first := stepUsingDeficit (A:=first) (x:=(r,b)) (xs:=(t,c)::suffix) valid firstPos
    (by change afterFirst.length < r; omega) (by omega) aDef (by change 18*afterFirst.length ≤ _; omega) abundance
  have nextPos : 0 < number next := by simp [next,number,pow_pos pPrime.pos a,pow_pos rPrime.pos b]
  have bFit : 9*t ≤ number next := by
    by_cases large : 950000 ≤ number next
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
    · have aGap' := smallNextPrefixDeficit value upper (show 0 < k by omega) ap bp pLo rLo pPrime rPrime
        (by have := rf.1; omega) largeK (by omega : number next<950000) bDef
      change 216 ≤ 2*number next-divisorSum next at aGap'
      have count : afterNext.length ≤ 11 := by simp [afterNext,tail] at length ⊢; omega
      exact stepUsingDeficit (A:=next) (x:=(t,c)) (xs:=suffix) valid nextPos
        (by change afterNext.length < t; omega) (by omega) bDef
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
  have basePos : 0 < base := by simp [base,pow_pos pPrime.pos a,pow_pos rPrime.pos b,pow_pos tPrime.pos c,positiveZ]
  have large := (by decide : 729<3^5*5*11).trans_le ((Nat.mul_le_mul_left (3^5*5) pLo).trans (Nat.le_of_dvd basePos seed))
  obtain ⟨L,lo,hi,centre⟩ := central_seeded oddB large final pPrime (by omega) pHi seed
  have part : 3^5*5*p*r*t ∣ base := by
    exact (mul_dvd_mul (mul_dvd_mul start (dvd_pow_self r bp.ne')) (dvd_pow_self t cp.ne')).trans (dvd_mul_right _ _)
  have firstThree : 3 ∣ 3^5*5*p := ((dvd_pow_self 3 (by decide : (5:ℕ)≠0)).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  have b3 : 3 ∣ base := firstThree.trans seed
  exact ⟨L,lo,hi,enoughProperSum (j:=j) basePos b3 pPrime rPrime pLo (by have := rf.1; omega)
    tf.1 primitive qPrime part,centre⟩

theorem canonicalFiveSixCenter {b q j : ℕ} (value : 5 ≤ b.factorization 3) (upper : b.factorization 3 ≤ 6)
    (fiveDvd : 5 ∣ b) (base : 1 < b) (qPrime : q.Prime) (largest : ∀ p∈b.primeFactors,p < q)
    (size : b*q^(j+2)<10^21) (odd : Odd (b*q^(j+2))) (abundant : (b*q^(j+2)).Abundant)
    (primitive : ∀ d∈(b*q^(j+2)).properDivisors,d.Deficient)
    (many : 5 < (b*q^(j+2)).primeFactors.card) :
    ∃ L, 1 ≤ L ∧ L≤315 ∧ 2004078≤(∑ d∈b.properDivisors,d) ∧ central b.properDivisors L := by
  have nz : b≠0 := by omega
  have totalFactors : (b*q^(j+2)).primeFactors = insert q b.primeFactors := by
    rw [Nat.primeFactors_mul nz (pow_ne_zero _ qPrime.ne_zero),Nat.primeFactors_pow _ (by omega),qPrime.primeFactors]
    simp
  have absent : q∉b.primeFactors := fun h => (Nat.lt_irrefl _ ) (largest _ h)
  rw [totalFactors,Finset.card_insert_of_notMem absent] at many
  have oddB : Odd b := odd.of_dvd_nat (dvd_mul_right _ _)
  have oddQ : Odd q := odd.of_dvd_nat ((dvd_pow_self _ (by omega)).trans (dvd_mul_left _ _))
  have three : 3 ∣ b := (Nat.prime_three.dvd_iff_one_le_factorization nz).mpr (by omega)
  obtain ⟨xs,coords⟩ := OddWeirdThreeFiveArithmetic.baseCoordinates oddB three fiveDvd
  have count := primeCoordinates_length b
  rw [coords] at count
  simp only [List.length_cons] at count
  have xsLen : 3 ≤ xs.length := by omega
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
  have lower (x : ℕ×ℕ) (mem : x∈tail) : 5 ≤ x.1 := by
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

end OddWeirdThreeFiveIntervals



namespace OddWeirdThreeFiveIntervals

private theorem dense_mul_with_endpoint {b lower upper p : ℕ} (covered : dense b lower upper)
    (endpoint : upper ∣ b) (positive : 0 < p) (overlap : lower*p ≤ 2*upper) :
    dense (b*p) lower (upper*p) := by
  intro x low high
  by_cases first : x < upper
  · obtain ⟨d,dvd,le,lt⟩ := covered x low first
    exact ⟨d,dvd.trans (dvd_mul_right b p),le,lt⟩
  by_cases middle : x < lower*p
  · exact ⟨upper,endpoint.trans (dvd_mul_right b p),Nat.le_of_not_gt first,middle.trans_le overlap⟩
  have dividedLow : lower ≤ x/p := (Nat.le_div_iff_mul_le positive).mpr (Nat.le_of_not_gt middle)
  have dividedHigh : x/p < upper := (Nat.div_lt_iff_lt_mul positive).mpr high
  obtain ⟨d,dvd,le,lt⟩ := covered (x/p) dividedLow dividedHigh
  refine ⟨d*p,mul_dvd_mul_right dvd p,?_,?_⟩
  · exact (Nat.mul_le_mul_right p le).trans (Nat.div_mul_le_self x p)
  · simpa only [Nat.mul_assoc] using (Nat.div_lt_iff_lt_mul positive).mp lt

private theorem dense_pow_with_endpoint {b lower upper p : ℕ} (covered : dense b lower upper)
    (endpoint : upper ∣ b) (positive : 0 < p) (overlap : lower*p ≤ 2*upper) (e : ℕ) :
    dense (b*p^e) lower (upper*p^e) := by
  induction e with
  | zero => simpa using covered
  | succ e ih =>
    have wider : upper ≤ upper*p^e := Nat.le_mul_of_pos_right _ (pow_pos positive _)
    have divides := mul_dvd_mul_right endpoint (p^e)
    have widened := overlap.trans (Nat.mul_le_mul_left 2 wider)
    simpa only [pow_succ,Nat.mul_assoc] using dense_mul_with_endpoint ih divides positive widened

theorem dense_thirds_pow_relaxed {b p : ℕ} (multiple : 3 ∣ b) (covered : dense b 3 (b/3))
    (positive : 0 < p) (fits : 9*p ≤ 2*b) (e : ℕ) : dense (b*p^e) 3 (b*p^e/3) := by
  obtain ⟨k,rfl⟩ := multiple
  have overlap : 3*p ≤ 2*k := by omega
  have divide : (3*k)/3 = k := Nat.mul_div_cancel_left _ (by decide : 0 < 3)
  have last : (3*k*p^e)/3 = k*p^e := by rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  rw [last]
  rw [divide] at covered
  exact dense_pow_with_endpoint covered (dvd_mul_left _ _) positive overlap e

theorem fit_of_cap_relaxed {b p k N : ℕ} (positive : 0 < b) (power : k ≠ 0)
    (cap : b*p^k < N) (scale : 9^k*N ≤ 2^k*b^(k+1)) : 9*p ≤ 2*b := by
  apply fit_of_cap (b:=2*b) (N:=2*N) (Nat.mul_pos (by decide) positive) power
  · simpa only [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left cap (by decide : 0 < 2)
  · rw [mul_pow,pow_succ' (2:ℕ) k]
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_le_mul_left 2 scale

end OddWeirdThreeFiveIntervals

namespace OddWeirdThreeFiveFloors

private theorem afterFiveAtFourOne {r : ℕ} (lo : 4 ≤ r) (hi : r ≤ 13) :
    ¬ possible (3^4*5) 90 r ((121/81)*(6/5)) := by
  interval_cases r <;> decide +kernel

private theorem afterFiveAtFourMany {r : ℕ} (lo : 4 ≤ r) (hi : r ≤ 13) :
    ¬ possible (3^4*25) 90 r ((121/81)*(5/4)) := by
  interval_cases r <;> decide +kernel

end OddWeirdThreeFiveFloors

namespace OddWeirdThreeFiveFourDensity

open OddWeirdThreeFiveCoordinates OddWeirdThreeFiveIntervals OddWeirdThreeFiveDeficiency OddWeirdThreeFiveFloors Finset

private theorem fourIndex : index 3 4 = (121/81:ℚ) := by norm_num [index,powerSum]

private theorem boundedSecond {k p a : ℕ} {xs : Coordinates} (five : 0 < k)
    (lo : 4 ≤ ((p,a)::xs).length) (hi : ((p,a)::xs).length ≤ 13)
    (fits : TailFits 7 ((p,a)::xs)) (repeatTail : LastRepeated ((p,a)::xs))
    (cap : number ((3,4)::(5,k)::(p,a)::xs) < 10^21)
    (abundance : 2*number ((3,4)::(5,k)::(p,a)::xs) < divisorSum ((3,4)::(5,k)::(p,a)::xs)) : p ≤ 89 := by
  by_contra! beyond
  let pre : Coordinates := [(3,4),(5,k)]
  let tail : Coordinates := (p,a)::xs
  have fit : TailFits 90 tail := ⟨by omega,fits.2⟩
  have pos : 0 < number pre := by simp [pre,number]
  change number (pre++tail) < 10^21 at cap
  change 2*number (pre++tail) < divisorSum (pre++tail) at abundance
  rw [number_append] at cap abundance
  rw [divisorSum_append] at abundance
  have indexEq : ((divisorSum pre):ℚ)/number pre = (121/81)*index 5 k := by
    rw [← coordinate_index_eq]
    simp [pre,fourIndex]
  by_cases one : k=1
  · have size : 3^4*5 ≤ number pre := by simp [pre,number,one]
    have ratio : ((divisorSum pre):ℚ)/number pre ≤ (121/81)*(6/5) := by
      rw [indexEq,one]
      norm_num [index,powerSum]
    obtain ⟨small,large⟩ := feasible pos (by decide) ratio fit repeatTail cap abundance
    exact afterFiveAtFourOne lo hi ⟨(Nat.mul_le_mul_right _ size).trans_lt small,large⟩
  · have size : 3^4*25 ≤ number pre := by
      change 3^4*25 ≤ 3^4*(5^k*1)
      rw [mul_one]
      exact Nat.mul_le_mul_left (3^4) (Nat.pow_le_pow_right (by decide : 0<5) (show 2 ≤ k by omega))
    have index5 : index 5 k ≤ (5/4:ℚ) := by
      have h := index_le_limitingIndex (p:=5) (e:=k) (by decide)
      norm_num [limitingIndex] at h
      exact h
    have ratio : ((divisorSum pre):ℚ)/number pre ≤ (121/81)*(5/4) := by
      rw [indexEq]
      exact mul_le_mul_of_nonneg_left index5 (by norm_num)
    obtain ⟨small,large⟩ := feasible pos (by decide) ratio fit repeatTail cap abundance
    exact afterFiveAtFourMany lo hi ⟨(Nat.mul_le_mul_right _ size).trans_lt small,large⟩

private theorem fourInitialPrime {n p k : ℕ} (primitive : ∀ d ∈ n.properDivisors,d.Deficient)
    (prime : p.Prime) (primeLo : 7 ≤ p) (five : 1 ≤ k)
    (divides : 3^4*5^k*p ∣ n) (small : 3^4*5^k*p < n) :
    11 ≤ p ∧ (2 ≤ k → 13 ≤ p) ∧ (3 ≤ k → 17 ≤ p) := by
  have divisor {j : ℕ} (jLo : j ≤ k) : 3^4*5^j*p∈n.properDivisors := by
    have factor := mul_dvd_mul_right (mul_dvd_mul_left (3^4) (pow_dvd_pow 5 jLo)) p
    exact Nat.mem_properDivisors.mpr ⟨factor.trans divides,(Nat.le_of_dvd (by positivity) factor).trans_lt small⟩
  have lo : 11 ≤ p := by
    by_contra! other
    have seven : p=7 := by interval_cases p <;> first | decide | exact ((by decide : ¬ Nat.Prime _) prime).elim
    subst p
    have factor : 945∣3^4*5^1*7 := by decide +kernel
    have range := Nat.mem_properDivisors.mp (divisor five)
    exact sevenFiveNotDeficient (primitive _ (Nat.mem_properDivisors.mpr
      ⟨factor.trans range.1,(Nat.le_of_dvd (by decide) factor).trans_lt range.2⟩))
  refine ⟨lo,?_,?_⟩
  · intro high
    by_contra! other
    have eleven : p=11 := by interval_cases p <;> first | decide | exact ((by decide : ¬ Nat.Prime _) prime).elim
    subst p
    exact productNotDeficient (xs:=[(3,4),(5,2),(11,1)]) (by unfold PrimeCoordinates; decide +kernel)
      (by decide +kernel) (by simpa [number] using primitive _ (divisor high))
  · intro high
    by_contra! other
    have lowCases : p=11 ∨ p=13 := by interval_cases p <;> first | decide | exact ((by decide : ¬ Nat.Prime _) prime).elim
    rcases lowCases with rfl | rfl
    · exact productNotDeficient (xs:=[(3,4),(5,3),(11,1)]) (by unfold PrimeCoordinates; decide +kernel)
        (by decide +kernel) (by simpa [number] using primitive _ (divisor high))
    · exact productNotDeficient (xs:=[(3,4),(5,3),(13,1)]) (by unfold PrimeCoordinates; decide +kernel)
        (by decide +kernel) (by simpa [number] using primitive _ (divisor high))

private theorem halfDeficit {m s n d : ℕ} (mPos : 0 < m) (dPos : 0 < d) (gap : 2*d=n+1)
    (ratio : (s:ℚ)/m ≤ (n:ℚ)/d) (size : 108*d ≤ m) : 108 ≤ 2*m-s := by
  have dbl : ((2*s:ℕ):ℚ)/((2*m:ℕ):ℚ) = (s:ℚ)/m := by
    push_cast
    exact mul_div_mul_left _ _ (by norm_num : (2:ℚ)≠0)
  have ratio2 : ((2*s:ℕ):ℚ)/((2*m:ℕ):ℚ) ≤ (n:ℚ)/d := by rw [dbl]; exact ratio
  have h := lowerDeficit (Nat.mul_pos (by decide : 0<2) mPos) dPos gap ratio2 (show 216*d ≤ 2*m by omega)
  omega

private theorem firstGap {k p a : ℕ} (kPos : 0 < k) (aPos : 0 < a) (prime : p.Prime)
    (pLo : 11 ≤ p) (least : 2 ≤ k → 13 ≤ p) (large : 3 ≤ k → 17 ≤ p)
    (deficient : divisorSum [(3,4),(5,k),(p,a)] < 2*number [(3,4),(5,k),(p,a)]) :
    108 ≤ 2*number [(3,4),(5,k),(p,a)]-divisorSum [(3,4),(5,k),(p,a)] := by
  let pre : Coordinates := [(3,4),(5,k),(p,a)]
  let m := number pre
  let s := divisorSum pre
  have pos : 0 < m := by simp [m,pre,number,pow_pos prime.pos a]
  have idx : (s:ℚ)/m = (121/81)*(index 5 k*index p a) := by
    rw [← coordinate_index_eq]
    simp [m,s,pre,fourIndex]
  have floorP := Nat.le_self_pow aPos.ne' p
  have limit (q : ℕ) (qOne : 1 < q) (order : q ≤ p) : index p a ≤ limitingIndex q :=
    (index_le_limitingIndex prime.one_lt).trans (limitingIndex_antitone qOne order)
  by_cases one : k=1
  · have five : index 5 k = (6/5:ℚ) := by rw [one]; norm_num [index,powerSum]
    have pBound := limit 11 (by decide) pLo
    norm_num [limitingIndex] at pBound
    have ratio : (s:ℚ)/m ≤ 79/40 := by
      rw [idx,five]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pBound (by norm_num)) (by norm_num)).trans (by norm_num)
    have size : 108*40 ≤ m := (by decide : 108*40≤3^4*(5*11)).trans (by
      change 3^4*(5*11) ≤ 3^4*(5^k*(p^a*1))
      simp only [one,pow_one,mul_one]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (pLo.trans floorP)))
    exact halfDeficit pos (by decide) (by decide) ratio size
  · have two : 2 ≤ k := by omega
    by_cases largePrime : 17 ≤ p
    · have pBound := limit 17 (by decide) largePrime
      norm_num [limitingIndex] at pBound
      have five := index_le_limitingIndex (p:=5) (e:=k) (by decide)
      norm_num [limitingIndex] at five
      have ratio : (s:ℚ)/m ≤ 255/128 := by
        rw [idx]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul five pBound (index_nonneg _ _) (by norm_num))
          (by norm_num)).trans (by norm_num)
      have fivePow := Nat.pow_le_pow_right (by decide : 0<5) two
      have size : 108*128 ≤ m := (by decide : 108*128≤3^4*(5^2*17)).trans (by
        change 3^4*(5^2*17) ≤ 3^4*(5^k*(p^a*1))
        rw [mul_one]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul fivePow (largePrime.trans floorP)))
      exact halfDeficit pos (by decide) (by decide) ratio size
    · have low := least two
      have eqP : p=13 := by interval_cases p <;> first | decide | exact ((by decide : ¬ Nat.Prime _) prime).elim
      have eqK : k=2 := by by_contra! h; exact largePrime (large (by omega))
      subst p
      subst k
      have eqA : a=1 := by
        by_contra! h
        have enough := OddWeirdThreeFiveArithmetic.prefix_high_mono (3^4*5^2) (powerSum 3 4*powerSum 5 2) 13
          (show 2 ≤ a by omega) (by decide +kernel)
        exact deficient.not_ge (by simpa only [divisorSum,number,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
          mul_one,Nat.mul_assoc] using enough)
      subst a
      decide +kernel

private def smallPrefixes : Bool :=
  (List.range 38).all fun p => (List.range 127).all fun r =>
    let m := number [(3,4),(5,1),(p,1),(r,1)]
    let s := divisorSum [(3,4),(5,1),(p,1),(r,1)]
    !(OddWeirdThreeFiveArithmetic.primeTest p && OddWeirdThreeFiveArithmetic.primeTest r &&
      decide (11 ≤ p ∧ p < r ∧ m<565000 ∧ s<2*m)) || decide (108≤2*m-s)

private theorem secondGap {k p a r b : ℕ} (kPos : 0 < k) (aPos : 0 < a) (bPos : 0 < b)
    (pPrime : p.Prime) (rPrime : r.Prime) (pLo : 11 ≤ p) (rLo : 13 ≤ r) (after : p < r)
    (least : 2 ≤ k → 13 ≤ p) (small : number [(3,4),(5,k),(p,a),(r,b)] < 565000)
    (deficient : divisorSum [(3,4),(5,k),(p,a),(r,b)] < 2*number [(3,4),(5,k),(p,a),(r,b)]) :
    108 ≤ 2*number [(3,4),(5,k),(p,a),(r,b)]-divisorSum [(3,4),(5,k),(p,a),(r,b)] := by
  have f1 := Nat.le_self_pow kPos.ne' 5
  have p1 := Nat.le_self_pow aPos.ne' p
  have r1 := Nat.le_self_pow bPos.ne' r
  have floor {A B C : ℕ} (fa : A≤5^k) (fb : B ≤ p^a) (fc : C ≤ r^b) :
      3^4*(A*(B*C)) ≤ number [(3,4),(5,k),(p,a),(r,b)] := by
    change 3^4*(A*(B*C)) ≤ 3^4*(5^k*(p^a*(r^b*1)))
    rw [mul_one]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul fa (Nat.mul_le_mul fb fc))
  have aOne : a=1 := by
    by_contra! h
    have pow := (Nat.pow_le_pow_left pLo 2).trans (Nat.pow_le_pow_right pPrime.pos (show 2 ≤ a by omega))
    exact small.not_ge ((by decide : 565000 ≤ 3^4*(5*(11^2*13))).trans (floor f1 pow (rLo.trans r1)))
  have bOne : b=1 := by
    by_contra! h
    have pow := (Nat.pow_le_pow_left rLo 2).trans (Nat.pow_le_pow_right rPrime.pos (show 2 ≤ b by omega))
    exact small.not_ge ((by decide : 565000 ≤ 3^4*(5*(11*13^2))).trans (floor f1 (pLo.trans p1) pow))
  have kOne : k=1 := by
    by_contra! h
    have two : 2 ≤ k := by omega
    have f2 := Nat.pow_le_pow_right (by decide : 0<5) two
    have p13 := least two
    have pSmall : p<17 := by
      by_contra! large
      exact small.not_ge ((by decide : 565000 ≤ 3^4*(25*(17*18))).trans
        (floor f2 (large.trans p1) ((show 18 ≤ r by omega).trans r1)))
    have eqP : p=13 := by interval_cases p <;> first | decide | exact ((by decide : ¬ Nat.Prime _) pPrime).elim
    have eqK : k=2 := by
      by_contra! high
      have f3 := Nat.pow_le_pow_right (by decide : 0<5) (show 3 ≤ k by omega)
      exact small.not_ge ((by decide : 565000 ≤ 3^4*(125*(13*13))).trans
        (floor f3 (p13.trans p1) (rLo.trans r1)))
    have rSmall : r<22 := by
      by_contra! large
      exact small.not_ge ((by decide : 565000 ≤ 3^4*(25*(13*22))).trans
        (floor f2 (p13.trans p1) (large.trans r1)))
    have rAfter : 13 < r := by omega
    have rCases : r=17 ∨ r=19 := by interval_cases r <;> first | decide | exact ((by decide : ¬ Nat.Prime _) rPrime).elim
    subst p k a b
    rcases rCases with rfl | rfl <;> exact deficient.not_ge (by decide +kernel)
  have pSmall : p<38 := by
    by_contra! high
    exact small.not_ge ((by decide : 565000≤3^4*(5*(38*38))).trans
      (floor f1 (high.trans p1) ((show 38 ≤ r by omega).trans r1)))
  have rSmall : r<127 := by
    by_contra! high
    exact small.not_ge ((by decide : 565000≤3^4*(5*(11*127))).trans
      (floor f1 (pLo.trans p1) (high.trans r1)))
  subst k a b
  have checked : smallPrefixes = true := by decide +kernel
  unfold smallPrefixes at checked
  have row := List.all_eq_true.mp checked p (List.mem_range.mpr pSmall)
  have cell := List.all_eq_true.mp row r (List.mem_range.mpr rSmall)
  exact decide_eq_true_eq.mp (by simpa only [(OddWeirdThreeFiveArithmetic.primeTest_true p).mpr pPrime,
    (OddWeirdThreeFiveArithmetic.primeTest_true r).mpr rPrime,pLo,after,small,deficient,and_self,
    decide_true,Bool.true_and,Bool.not_true,Bool.false_or] using cell)

private theorem relaxedStep {m s r : ℕ} {xs : Coordinates}
    (pos : 0 < m) (rOne : 1 < r) (count : xs.length < r) (lower : ∀ x∈xs,r ≤ x.1)
    (deficient : s ≤ 2*m) (enough : 9*xs.length ≤ 2*m-s) (abundance : 2*(m*number xs) < s*divisorSum xs) :
    9*r ≤ 2*m := by
  apply fitFromPrefix (m:=2*m) (s:=2*s) (by omega) rOne count lower (by omega) (by omega)
  simpa only [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left abundance (by decide : 0 < 2)

end OddWeirdThreeFiveFourDensity

namespace OddWeirdThreeFiveFourSeed

open OddWeirdThreeFiveIntervals Finset

private structure CentralSeed where
  prime : ℕ
  margin : ℕ
  top : ℕ
  divisors : List ℕ

private def validSeed (s : CentralSeed) : Bool :=
  decide s.divisors.Nodup &&
  decide (1 ≤ s.margin ∧ s.margin ≤ (if s.prime ≤ 19 then 27 else 203) ∧ 3 ≤ s.top ∧ s.top ≤ 729 ∧ s.top ∈ s.divisors) &&
  decide (∀ d ∈ s.divisors, d ∣ 3^4*5*s.prime ∧ d ≤ s.top) &&
  decide (2*s.top + 2*s.margin ≤ (∑ d ∈ s.divisors.toFinset, d)+1) &&
  centralBits s.divisors s.margin

private def seedData : List CentralSeed := [
  ⟨11,23,45,[1, 3, 5, 9, 11, 15, 27, 33, 45]⟩,
  ⟨13,12,39,[1, 3, 5, 9, 13, 15, 27, 39]⟩,
  ⟨17,12,27,[1, 3, 5, 9, 15, 17, 27]⟩,
  ⟨19,27,57,[1, 3, 5, 9, 15, 19, 27, 45, 57]⟩,
  ⟨23,35,81,[1, 3, 5, 9, 15, 23, 27, 45, 69, 81]⟩,
  ⟨29,68,135,[1, 3, 5, 9, 15, 27, 29, 45, 81, 87, 135]⟩,
  ⟨31,39,93,[1, 3, 5, 9, 15, 27, 31, 45, 81, 93]⟩,
  ⟨37,72,135,[1, 3, 5, 9, 15, 27, 37, 45, 81, 111, 135]⟩,
  ⟨41,80,135,[1, 3, 5, 9, 15, 27, 41, 45, 81, 123, 135]⟩,
  ⟨43,39,129,[1, 3, 5, 9, 15, 27, 43, 45, 81, 129]⟩,
  ⟨47,39,135,[1, 3, 5, 9, 15, 27, 45, 47, 81, 135]⟩,
  ⟨53,80,159,[1, 3, 5, 9, 15, 27, 45, 53, 81, 135, 159]⟩,
  ⟨59,39,81,[1, 3, 5, 9, 15, 27, 45, 59, 81]⟩,
  ⟨61,84,183,[1, 3, 5, 9, 15, 27, 45, 61, 81, 135, 183]⟩,
  ⟨67,39,81,[1, 3, 5, 9, 15, 27, 45, 67, 81]⟩,
  ⟨71,68,213,[1, 3, 5, 9, 15, 27, 45, 71, 81, 135, 213]⟩,
  ⟨73,108,365,[1, 3, 5, 9, 15, 27, 45, 73, 81, 135, 219, 365]⟩,
  ⟨79,72,237,[1, 3, 5, 9, 15, 27, 45, 79, 81, 135, 237]⟩,
  ⟨83,203,415,[1, 3, 5, 9, 15, 27, 45, 81, 83, 135, 249, 405, 415]⟩,
  ⟨89,116,405,[1, 3, 5, 9, 15, 27, 45, 81, 89, 135, 267, 405]⟩
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem all_seed_rows : seedData.all validSeed = true := by decide +kernel

private def coveredPrime (p : ℕ) : Bool :=
  !(decide (11 ≤ p ∧ p.Prime)) || decide (p ∈ seedData.map CentralSeed.prime)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem all_primes_covered : (List.range 90).all coveredPrime = true := by decide +kernel

set_option maxHeartbeats 0 in
/-- Every small second prime has a seed large enough to start the dense-divisor extension. -/
theorem small_seed {p : ℕ} (prime : p.Prime) (lower : 11 ≤ p) (upper : p ≤ 89) :
    ∃ (L top : ℕ) (D : Finset ℕ), 1 ≤ L ∧ L ≤ (if p ≤ 19 then 27 else 203) ∧ 3 ≤ top ∧ top ≤ 729 ∧ top ∈ D ∧
      (∀ d ∈ D, d ∣ 3^4*5*p ∧ d ≤ top) ∧
      2*top + 2*L ≤ (∑ d ∈ D, d)+1 ∧ central D L := by
  have listed : p ∈ List.range 90 := List.mem_range.mpr (by omega)
  have checked := List.all_eq_true.mp all_primes_covered p listed
  have membership : p ∈ seedData.map CentralSeed.prime := by
    simpa [coveredPrime, lower, prime] using checked
  obtain ⟨seed, inside, eq⟩ := List.mem_map.mp membership
  have verified := List.all_eq_true.mp all_seed_rows seed inside
  simp only [validSeed, Bool.and_eq_true, decide_eq_true_eq] at verified
  obtain ⟨⟨⟨⟨distinct,bounds⟩,divides⟩,width⟩,cover⟩ := verified
  obtain ⟨lo,hi,topLo,topHi,topMem⟩ := bounds
  refine ⟨seed.margin, seed.top, seed.divisors.toFinset,lo,by simpa only [eq] using hi,topLo,topHi,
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
    (prime : p.Prime) (lower : 11 ≤ p) (upper : p ≤ 89) (divides : 3^4*5*p ∣ b) :
    ∃ L, 1 ≤ L ∧ L ≤ (if p ≤ 19 then 27 else 203) ∧ central b.properDivisors L := by
  obtain ⟨L,top,D,lo,hi,topLo,topHi,_,seedDiv,width,center⟩ := small_seed prime lower upper
  have small : D ⊆ b.properDivisors := by
    intro d hd
    obtain ⟨dvd,le⟩ := seedDiv d hd
    exact Nat.mem_properDivisors.mpr ⟨dvd.trans divides,lt_of_le_of_lt (le.trans topHi) large⟩
  refine ⟨L,lo,hi,?_⟩
  exact central_of_dense covered (fun d hd => odd_proper_le_third odd hd) (Nat.div_le_self _ _)
    small topLo (fun d hd => (seedDiv d hd).2) width center

end OddWeirdThreeFiveFourSeed

namespace OddWeirdThreeFiveFourDensity
open OddWeirdThreeFiveCoordinates OddWeirdThreeFiveIntervals Finset
private theorem denseLater {xs : List (ℕ × ℕ)} {m q j : ℕ}
    (valid : validFactors q xs) (lower : 565000 ≤ m)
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
    have scale : 9^3*10^21 ≤ 2^3*m^(3+1) :=
      (by decide : 9^3*10^21 ≤ 2^3*(565000:ℕ)^(3+1)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lower _))
    have fits := fit_of_cap_relaxed mp (by decide : 3 ≠ 0) capped scale
    have more := dense_thirds_pow_relaxed multiple covered hp fits a
    have copied : 3 ∣ m*p^a := Nat.dvd_mul_right_of_dvd multiple _
    have larger : 565000 ≤ m*p^a := lower.trans (Nat.le_mul_of_pos_right m (pow_pos hp a))
    have nextBound : m*p^a*powerProduct xs*q^(j+2) < 10^21 := by
      simpa only [product_cons,Nat.mul_assoc] using bound
    simpa only [product_cons,Nat.mul_assoc] using ih remaining larger copied more nextBound


end OddWeirdThreeFiveFourDensity
namespace OddWeirdThreeFiveFourDensity

open OddWeirdThreeFiveCoordinates OddWeirdThreeFiveIntervals OddWeirdThreeFiveFloors Finset

private theorem adjacentFit {A : Coordinates} {x : ℕ × ℕ} {xs : Coordinates}
    (valid : PrimeCoordinates (A++x::xs)) (positive : 0 < number A) (length : (x::xs).length < x.1)
    (minimum : 1 < x.1) (deficient : divisorSum A < 2*number A)
    (enough : 9*(x::xs).length ≤ 2*number A-divisorSum A)
    (abundance : 2*number (A++x::xs) < divisorSum (A++x::xs)) : 9*x.1 ≤ 2*number A := by
  rw [number_append,divisorSum_append] at abundance
  have sorted := (List.pairwise_append.mp valid.2).2.1
  have after := (List.pairwise_cons.mp sorted).1
  apply relaxedStep positive minimum length _ deficient.le enough abundance
  intro y mem
  rcases List.mem_cons.mp mem with rfl | later
  · exact le_rfl
  · exact (after y later).le

private theorem firstDense {k p a : ℕ} (five : 1 ≤ k) (pLo : 11 ≤ p) (pHi : p≤89) (ap : 0 < a) :
    let m := 3^4*5^k*p^a
    dense m 3 (m/3) ∧ 3^4*5*11 ≤ m ∧ 3 ∣ m := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le five
  have start : dense (3^4*5) 3 (3^4*5/3) := by simpa using dense_three_five (v:=4) (by decide)
  have multiple : 3 ∣ 3^4*5 := by decide
  have first := dense_thirds_pow multiple start (by decide : 0<5) (by decide) t
  have mMin : 3^4*5 ≤ 3^4*5^(1+t) := Nat.mul_le_mul_left _ (Nat.le_pow (by omega))
  have fit : 9*p ≤ 2*(3^4*5^(1+t)) :=
    (Nat.mul_le_mul_left 9 pHi).trans ((by decide : 9*89≤2*(3^4*5)).trans (Nat.mul_le_mul_left 2 mMin))
  have three : 3 ∣ 3^4*5^(1+t) := (show 3∣3^4 by decide).trans (dvd_mul_right _ _)
  have beforeP : dense (3^4*5^(1+t)) 3 (3^4*5^(1+t)/3) := by
    simpa only [pow_add,pow_one,Nat.mul_assoc] using first
  exact ⟨dense_thirds_pow_relaxed three beforeP (by omega) fit a,
    Nat.mul_le_mul mMin (pLo.trans (Nat.le_self_pow ap.ne' p)),three.trans (dvd_mul_right _ _)⟩

private theorem enoughProper {b p r t L : ℕ} (bPos : 0 < b) (b3 : 3∣b) (pLo : 11 ≤ p)
    (rLo : p+2 ≤ r) (tLo : r+2 ≤ t) (divides : 3^4*5*p*r*t∣b) (margin : L ≤ (if p≤19 then 27 else 203)) :
    (2*L+3)*(10*L+16) ≤ ∑ d∈b.properDivisors,d := by
  have topMem : b/3∈b.properDivisors := Nat.mem_properDivisors.mpr
    ⟨⟨3,(Nat.div_mul_cancel b3).symm⟩,Nat.div_lt_self bPos (by decide)⟩
  have topSum : b/3 ≤ ∑ d∈b.properDivisors,d :=
    Finset.single_le_sum (f:=id) (fun d _ => Nat.zero_le d) topMem
  have bigger : 3^4*5*p*r*t ≤ b := Nat.le_of_dvd bPos divides
  have floor {A B C : ℕ} (ap : A ≤ p) (br : B ≤ r) (ct : C ≤ t) : 3^4*5*A*B*C ≤ b :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ap) br) ct).trans bigger
  apply le_trans _ topSum
  apply (Nat.le_div_iff_mul_le (by decide : 0<3)).mpr
  by_cases small : p≤19
  · simp only [if_pos small] at margin
    have width := Nat.mul_le_mul (show 2*L+3≤57 by omega) (show 10*L+16≤286 by omega)
    exact (Nat.mul_le_mul_right 3 width).trans ((by decide : 57*286*3≤3^4*5*11*13*15).trans
      (floor pLo (by omega) (by omega)))
  · simp only [if_neg small] at margin
    have width := Nat.mul_le_mul (show 2*L+3≤409 by omega) (show 10*L+16≤2046 by omega)
    exact (Nat.mul_le_mul_right 3 width).trans ((by decide : 409*2046*3≤3^4*5*20*22*24).trans
      (floor (by omega) (by omega) (by omega)))

private theorem afterFourth {m p a r c q j : ℕ} {xs : Coordinates}
    (initial : 3^4*5*11 ≤ m) (three : 3∣m) (cover : dense m 3 (m/3))
    (pLo : 13 ≤ p) (rLo : 15 ≤ r) (pa : 0 < a) (rc : 0 < c)
    (pFits : 9*p ≤ 2*m) (rFits : 9*r ≤ 2*(m*p^a)) (valid : validFactors q xs)
    (cap : m*p^a*r^c*powerProduct xs*q^(j+2)<10^21) :
    dense (m*p^a*r^c*powerProduct xs) 3 (m*p^a*r^c*powerProduct xs/3) := by
  have threeP : 3 ∣ m*p^a := three.trans (dvd_mul_right _ _)
  have threeR : 3 ∣ m*p^a*r^c := threeP.trans (dvd_mul_right _ _)
  have withP := dense_thirds_pow_relaxed three cover (by omega : 0 < p) pFits a
  have withR := dense_thirds_pow_relaxed threeP withP (by omega : 0 < r) rFits c
  have floor := Nat.mul_le_mul (Nat.mul_le_mul initial (pLo.trans (Nat.le_self_pow pa.ne' p)))
    (rLo.trans (Nat.le_self_pow rc.ne' r))
  have bigger : 565000 ≤ m*p^a*r^c := (by decide : 565000 ≤ 3^4*5*11*13*15).trans floor
  exact denseLater valid bigger threeR withR cap

end OddWeirdThreeFiveFourDensity

namespace OddWeirdThreeFiveFourDensity
open OddWeirdThreeFiveCoordinates OddWeirdThreeFiveIntervals OddWeirdThreeFiveFloors Finset
theorem factorizedFourCenter {k p a r b t c q j : ℕ} {zs : Coordinates}
    (five : 1 ≤ k)
    (fits : TailFits 5 ((5,k)::(p,a)::(r,b)::(t,c)::(zs++[(q,j+2)])))
    (valid : PrimeCoordinates ((3,4)::(5,k)::(p,a)::(r,b)::(t,c)::(zs++[(q,j+2)])))
    (cap : let n := 3^4*5^k*p^a*r^b*t^c*number zs*q^(j+2); n<10^21)
    (oddB : Odd (3^4*5^k*p^a*r^b*t^c*number zs))
    (abundant : (3^4*5^k*p^a*r^b*t^c*number zs*q^(j+2)).Abundant)
    (primitive : ∀ d∈(3^4*5^k*p^a*r^b*t^c*number zs*q^(j+2)).properDivisors,d.Deficient) :
    ∃ L, 1 ≤ L ∧ L≤315 ∧ (2*L+3)*(10*L+16) ≤ (∑ d ∈ (3^4*5^k*p^a*r^b*t^c*number zs).properDivisors,d) ∧
      central (3^4*5^k*p^a*r^b*t^c*number zs).properDivisors L := by
  let suffix : Coordinates := zs++[(q,j+2)]
  let tail : Coordinates := (5,k)::(p,a)::(r,b)::(t,c)::suffix
  let whole : Coordinates := (3,4)::tail
  let base := 3^4*5^k*p^a*r^b*t^c*number zs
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
  have ap : 0 < a := pf.2.2.2.2.1
  have bp : 0 < b := rf.2.2.2.2.1
  have cp : 0 < c := tf.2.2.2.2.1
  have repeated : LastRepeated tail := by
    simpa [tail,suffix] using (last_repeated_at_end ([(5,k),(p,a),(r,b),(t,c)]++zs) q j)
  have bound : number whole < 10^21 := by simpa [equality,base] using cap
  have abundance : 2*number whole < divisorSum whole :=
    numberFullAbundant valid (by simpa [equality,base] using abundant)
  have wholePrimitive : ∀ d∈(number whole).properDivisors,d.Deficient := by
    simpa [equality,base] using primitive
  have length : tail.length ≤ 13 := by
    by_contra! h
    have tooBig : 10^21 ≤ 3^4*minimum 5 14 := by decide +kernel
    have longer := (minimum_mono_length (p:=5) (by decide) h).trans (minimum_le fits repeated)
    exact bound.not_ge (tooBig.trans (Nat.mul_le_mul_left (3^4) longer))
  have pHi : p≤89 := boundedSecond (by omega) (by simp [suffix]) (by simp [tail] at length ⊢; omega)
    pf repeated bound abundance
  let first : Coordinates := [(3,4),(5,k),(p,a)]
  let next : Coordinates := [(3,4),(5,k),(p,a),(r,b)]
  let afterFirst : Coordinates := (r,b)::(t,c)::suffix
  let afterNext : Coordinates := (t,c)::suffix
  have lastPower := suffixGreaterOne (xs:=zs) (j:=j) qPrime (fun x hx => valid.1 x (by simp [hx]))
  have afterFirstBig : 1 < number afterFirst := by
    have positive : 0 < r^b*t^c := Nat.mul_pos (pow_pos rPrime.pos _) (pow_pos tPrime.pos _)
    simpa [afterFirst,number_cons,Nat.mul_assoc] using lastPower.trans_le (Nat.le_mul_of_pos_left _ positive)
  have afterNextBig : 1 < number afterNext := by
    simpa [afterNext,number_cons] using lastPower.trans_le (Nat.le_mul_of_pos_left _ (pow_pos tPrime.pos c))
  have firstDvd : 3^4*5^k*p ∣ number first := by
    change 3^4*5^k*p ∣ 3^4*(5^k*(p^a*1))
    rw [mul_one,← Nat.mul_assoc]
    exact mul_dvd_mul_left (3^4*5^k) (dvd_pow_self p ap.ne')
  have firstPos : 0 < number first := by simp [first,number,pow_pos pPrime.pos a]
  have intoTotal : number first ∣ number whole := by
    change number first ∣ number (first++afterFirst)
    rw [number_append]
    exact dvd_mul_right _ _
  have prefixSmall : 3^4*5^k*p < number whole := by
    have firstLe := Nat.le_of_dvd firstPos firstDvd
    change 3^4*5^k*p < number (first++afterFirst)
    rw [number_append]
    exact firstLe.trans_lt (lt_mul_of_one_lt_right firstPos afterFirstBig)
  obtain ⟨pLo,least,largeK⟩ := fourInitialPrime wholePrimitive pPrime pf.1 five (firstDvd.trans intoTotal) prefixSmall
  have rLo : 13 ≤ r := by have := rf.1; omega
  have tLo : 15 ≤ t := by have := tf.1; omega
  have aDef := prefixDeficient (ys:=first) (xs:=afterFirst) valid afterFirstBig wholePrimitive
  have bDef := prefixDeficient (ys:=next) (xs:=afterNext) valid afterNextBig wholePrimitive
  have aGap := firstGap (show 0 < k by omega) ap pPrime pLo least largeK aDef
  change 108 ≤ 2*number first-divisorSum first at aGap
  have aCount : afterFirst.length ≤ 11 := by simp [afterFirst,tail] at length ⊢; omega
  have aFit : 9*r≤2*number first := adjacentFit (A:=first) (x:=(r,b)) (xs:=(t,c)::suffix) valid firstPos
    (by change afterFirst.length < r; omega) (by omega) aDef (by change 9*afterFirst.length ≤ _; omega) abundance
  have nextPos : 0 < number next := by simp [next,number,pow_pos pPrime.pos a,pow_pos rPrime.pos b]
  have bFit : 9*t≤2*number next := by
    by_cases large : 565000 ≤ number next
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
      have scale := (by decide : 9^3*10^21 ≤ 2^3*(565000:ℕ)^(3+1)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left large _))
      exact fit_of_cap_relaxed nextPos (by decide : 3 ≠ 0) small scale
    · have aGap' := secondGap (show 0 < k by omega) ap bp pPrime rPrime pLo rLo
        (by have := rf.1; omega) least (by omega : number next<565000) bDef
      change 108 ≤ 2*number next-divisorSum next at aGap'
      have count : afterNext.length ≤ 10 := by simp [afterNext,tail] at length ⊢; omega
      exact adjacentFit (A:=next) (x:=(t,c)) (xs:=suffix) valid nextPos
        (by change afterNext.length < t; omega) (by omega) bDef
        (by change 9*afterNext.length≤_; omega) abundance
  let m := 3^4*5^k*p^a
  have meq : number first=m := by simp [m,first,number,Nat.mul_assoc]
  have nextEq : number next=m*r^b := by simp [m,next,number,Nat.mul_assoc]
  obtain ⟨starting,lower,three⟩ := firstDense five pLo pHi ap
  have localValid : validFactors q zs := by
    intro x hx
    have all := (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp valid.2).2).2).2).2
    have lowerT := (List.pairwise_cons.mp all).1 x (by simp [hx])
    have upperQ := ((List.pairwise_append.mp (List.pairwise_cons.mp all).2).2.2) x hx (q,j+2) (by simp)
    have found : TailFits (t+2) suffix := tf.2.2.2.2.2
    have positive := exponentsPositive found x (by simp [suffix,hx])
    exact ⟨by omega,upperQ.le,positive⟩
  have final := afterFourth (m:=m) (q:=q) (j:=j) lower three starting rLo tLo bp cp
    (by simpa only [meq] using aFit) (by simpa only [nextEq] using bFit) localValid
    (by simpa only [product_eq_number,m,base] using cap)
  rw [product_eq_number] at final
  have start : 3^4*5*p ∣ m :=
    mul_dvd_mul (mul_dvd_mul (dvd_refl (3^4)) (dvd_pow_self 5 (by omega))) (dvd_pow_self p ap.ne')
  have seed : 3^4*5*p ∣ base := start.trans ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
  have basePos : 0 < base := by simp [base,pow_pos pPrime.pos a,pow_pos rPrime.pos b,pow_pos tPrime.pos c,positiveZ]
  have large := (by decide : 729<3^4*5*11).trans_le ((Nat.mul_le_mul_left (3^4*5) pLo).trans (Nat.le_of_dvd basePos seed))
  obtain ⟨L,lo,hi,centre⟩ := OddWeirdThreeFiveFourSeed.central_seeded oddB large final pPrime (by omega) pHi seed
  have part : 3^4*5*p*r*t ∣ base := by
    exact (mul_dvd_mul (mul_dvd_mul start (dvd_pow_self r bp.ne')) (dvd_pow_self t cp.ne')).trans (dvd_mul_right _ _)
  have firstThree : 3 ∣ 3^4*5*p := ((dvd_pow_self 3 (by decide : (4:ℕ)≠0)).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  have b3 : 3 ∣ base := firstThree.trans seed
  have hi315 : L≤315 := by split_ifs at hi <;> omega
  exact ⟨L,lo,hi315,enoughProper basePos b3 pLo rf.1 tf.1 part hi,centre⟩

theorem canonicalFourCenter {b q j : ℕ} (value : b.factorization 3 = 4)
    (fiveDvd : 5 ∣ b) (base : 1 < b) (qPrime : q.Prime) (largest : ∀ p∈b.primeFactors,p < q)
    (size : b*q^(j+2)<10^21) (odd : Odd (b*q^(j+2))) (abundant : (b*q^(j+2)).Abundant)
    (primitive : ∀ d∈(b*q^(j+2)).properDivisors,d.Deficient)
    (many : 5 < (b*q^(j+2)).primeFactors.card) :
    ∃ L, 1 ≤ L ∧ L≤315 ∧ (2*L+3)*(10*L+16)≤(∑ d∈b.properDivisors,d) ∧ central b.properDivisors L := by
  have nz : b≠0 := by omega
  have totalFactors : (b*q^(j+2)).primeFactors = insert q b.primeFactors := by
    rw [Nat.primeFactors_mul nz (pow_ne_zero _ qPrime.ne_zero),Nat.primeFactors_pow _ (by omega),qPrime.primeFactors]
    simp
  have absent : q∉b.primeFactors := fun h => (Nat.lt_irrefl _ ) (largest _ h)
  rw [totalFactors,Finset.card_insert_of_notMem absent] at many
  have oddB : Odd b := odd.of_dvd_nat (dvd_mul_right _ _)
  have oddQ : Odd q := odd.of_dvd_nat ((dvd_pow_self _ (by omega)).trans (dvd_mul_left _ _))
  have three : 3 ∣ b := (Nat.prime_three.dvd_iff_one_le_factorization nz).mpr (by omega)
  obtain ⟨xs,coords⟩ := OddWeirdThreeFiveArithmetic.baseCoordinates oddB three fiveDvd
  rw [value] at coords
  have count := primeCoordinates_length b
  rw [coords] at count
  simp only [List.length_cons] at count
  have xsLen : 3 ≤ xs.length := by omega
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
  let tail : Coordinates := (5,k)::(xs++[(q,j+2)])
  have tailOrder := (List.pairwise_cons.mp valid.2).2
  have lower (x : ℕ×ℕ) (mem : x∈tail) : 5 ≤ x.1 := by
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
  have bNum : b = 3^4*5^k*number xs := by
    have facts : number (primeCoordinates b) = b := primeCoordinates_prod nz
    rw [coords,number_cons,number_cons] at facts
    simpa [k,Nat.mul_assoc] using facts.symm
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
        have eq : b = 3^4*5^k*p^a*r^d*t^c*number zs := by simpa [number_cons,Nat.mul_assoc] using bNum
        have center := factorizedFourCenter (zs:=zs) (q:=q) (j:=j) nonzeroFive fits valid
          (by rwa [← eq]) (by rwa [← eq]) (by rwa [← eq]) (by rwa [← eq])
        rw [eq]
        exact center


end OddWeirdThreeFiveFourDensity
namespace OddWeirdThreeFiveIntervals

open Finset ArithmeticFunction OddWeirdThreeFiveCoordinates

private def smallDivisors : List ℕ := [1,3,5,9,15,27,45,81,135]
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

theorem smallExcessCasesAtFour {b q e : ℕ} (vLo : 4 ≤ b.factorization 3) (five : 5 ∣ b)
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
      (dvd_pow_self 3 (by decide : (4:ℕ) ≠ 0)).trans (threePower.trans intoTotal)
    have EDivides : (3:ℤ) ∣ E := by
      have hsum : (3:ℤ) ∣ (sigma 1 (b*q^e) : ℤ) := by exact_mod_cast sigmaDivides
      have hnum : (3:ℤ) ∣ ((b*q^e : ℕ) : ℤ) := by exact_mod_cast numDivides
      exact dvd_sub hsum (dvd_mul_of_dvd_right hnum 2)
    have uDivides : 3 ∣ E.toNat := by exact_mod_cast (show (3:ℤ) ∣ (E.toNat : ℤ) by rwa [toNat])
    have lifts := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : (3^4).Coprime 5) threePower five
    have divs : ∀ d ∈ smallDivisors, d ∣ 3^4*5 := by decide +kernel
    have witness := liftsSmallSubset (by decide : smallDivisors.Nodup) divs lifts positive
      (coversMultiplesOfThree smallNat uDivides)
    rw [toNat] at witness
    exact noSubset witness
  have second : 2 ≤ b.factorization 5 := by obtain ⟨k,hk⟩ := even; omega
  have fiveSquare := (Nat.prime_five.pow_dvd_iff_le_factorization positive.ne').mpr second
  have lifts := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : (3^4).Coprime (5^2)) threePower fiveSquare
  have selected : E.toNat ∈ exceptionalExcess := by
    by_contra outside
    have divs : ∀ d ∈ smallDivisorsSquared, d ∣ 3^4*5^2 := by decide +kernel
    have witness := liftsSmallSubset (by decide : smallDivisorsSquared.Nodup) divs lifts positive
      (coversOutsideFour smallNat outside)
    rw [toNat] at witness
    exact noSubset witness
  refine ⟨second,even,?_⟩
  simp only [exceptionalExcess,Finset.mem_insert,Finset.mem_singleton] at selected
  rcases selected with x | x | x | x <;> omega

end OddWeirdThreeFiveIntervals



namespace OddWeirdThreeFiveIntervals

open Finset

private theorem liftSummands {A B : Finset ℕ} {p x y : ℕ} (positive : 0 < p)
    (separate : Disjoint A (B.image (p * ·))) (left : represented A x) (right : represented B y) :
    represented (A ∪ B.image (p * ·)) (x+p*y) := by
  obtain ⟨S,hs,totalS⟩ := left
  obtain ⟨T,ht,totalT⟩ := right
  have scaled := Finset.image_subset_image ht (f := (p * ·))
  have disjoint : Disjoint S (T.image (p * ·)) := separate.mono hs scaled
  refine ⟨S ∪ T.image (p * ·), Finset.union_subset_union hs scaled, ?_⟩
  rw [Finset.sum_union disjoint, totalS, Finset.sum_image, ← Finset.mul_sum, totalT]
  intro a _ b _ eq
  exact Nat.eq_of_mul_eq_mul_left positive eq

private theorem coveredDecomposition {p a b L u : ℕ} (positive : 0 < p) (Lpos : 0 < L)
    (firstWidth : p*L+2*L ≤ a+1) (secondWidth : 2*L ≤ b) (lo : L ≤ u) (hi : u+L ≤ a+p*b) :
    ∃ x y, L ≤ x ∧ x+L ≤ a ∧ (y=0 ∨ y=b ∨ L ≤ y ∧ y+L ≤ b) ∧ u=x+p*y := by
  by_cases first : u < p*L+L
  · exact ⟨u,0,lo,by omega,Or.inl rfl,by simp⟩
  have cut : p*(b-L)+p*L = p*b := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (by omega : L ≤ b)]
  by_cases top : a-L+p*(b-L) < u
  · have xlo : L+p*b ≤ u := by omega
    exact ⟨u-p*b,b,by omega,by omega,Or.inr (Or.inl rfl),by omega⟩
  let y := min (b-L) ((u-L)/p)
  have yLow : L ≤ y := le_min (by omega) ((Nat.le_div_iff_mul_le positive).mpr (by rw [Nat.mul_comm L p]; omega))
  have yHigh : y ≤ b-L := min_le_left _ _
  have py : p*y ≤ u-L := by
    exact (Nat.mul_le_mul_left p (min_le_right _ _)).trans (Nat.mul_div_le _ _)
  have residual : u - p*y + L ≤ a := by
    by_cases atCap : b-L ≤ (u-L)/p
    · have eq : y = b-L := min_eq_left atCap
      rw [eq]
      omega
    · have eq : y = (u-L)/p := min_eq_right (by omega)
      have remBound : (u-L)%p < p := Nat.mod_lt _ positive
      have divide := Nat.mod_add_div (u-L) p
      have pSmall : p ≤ p*L := by
        simpa using Nat.mul_le_mul_left p (show 1 ≤ L by omega)
      rw [eq]
      omega
  exact ⟨u-p*y,y,by omega,residual,Or.inr (Or.inr ⟨yLow,by omega⟩),by omega⟩

theorem addScaledCentral {A B : Finset ℕ} {p L : ℕ} (positive : 0 < p) (Lpos : 0 < L)
    (coverA : central A L) (coverB : central B L) (separate : Disjoint A (B.image (p * ·)))
    (firstWidth : p*L+2*L ≤ (∑ d ∈ A, d)+1) (secondWidth : 2*L ≤ ∑ d ∈ B, d) :
    central (A ∪ B.image (p * ·)) L := by
  intro u lo hi
  have total : ∑ d ∈ A ∪ B.image (p * ·), d = (∑ d ∈ A, d)+p*(∑ d ∈ B, d) := by
    rw [Finset.sum_union separate, Finset.sum_image, ← Finset.mul_sum]
    intro a _ b _ eq
    exact Nat.eq_of_mul_eq_mul_left positive eq
  rw [total] at hi
  obtain ⟨x,y,xLo,xHi,yCases,rfl⟩ := coveredDecomposition positive Lpos firstWidth secondWidth lo hi
  apply liftSummands positive separate (coverA x xLo xHi)
  rcases yCases with rfl | rfl | ⟨lo,hi⟩
  · exact ⟨∅,empty_subset _,sum_empty⟩
  · exact ⟨B,Subset.rfl,rfl⟩
  · exact coverB y lo hi

private theorem newPowerNotDivides {m p : ℕ} (prime : p.Prime) (coprime : m.Coprime p)
    (k : ℕ) : ¬ p^(k+1) ∣ m*p^k := by
  intro divides
  have onlyPower := ((coprime.pow_right (k+1)).symm.dvd_mul_left).mp divides
  have tooSmall : p^k < p^(k+1) := by
    rw [pow_succ]
    simpa using Nat.mul_lt_mul_of_pos_left prime.one_lt (pow_pos prime.pos k)
  exact tooSmall.not_ge (Nat.le_of_dvd (pow_pos prime.pos _) onlyPower)

private theorem smallerInOldLayer {m p k d : ℕ} (prime : p.Prime)
    (divides : d ∣ m*p^(k+1)) (notNew : ¬ p^(k+1) ∣ d) : d ∣ m*p^k := by
  obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul divides
  obtain ⟨e,he,rfl⟩ := (Nat.dvd_prime_pow prime).mp hy
  have lower : e ≤ k := by
    by_contra! h
    have eq : e = k+1 := by omega
    subst e
    exact notNew (dvd_mul_left _ _)
  exact mul_dvd_mul hx (pow_dvd_pow _ lower)

private theorem newProperDivisors {m p : ℕ} (mPos : 0 < m) (prime : p.Prime) (k : ℕ) :
    (m*p^(k+1)).properDivisors = insert (m*p^k)
      ((m*p^k).properDivisors ∪ m.properDivisors.image (p^(k+1) * ·)) := by
  have pK := pow_pos prime.pos k
  have pNext := pow_pos prime.pos (k+1)
  have oldSize : m*p^k < m*p^(k+1) := by
    rw [pow_succ,← Nat.mul_assoc]
    simpa using Nat.mul_lt_mul_of_pos_left prime.one_lt (Nat.mul_pos mPos pK)
  have oldDvd : m*p^k ∣ m*p^(k+1) := mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))
  ext d
  simp only [Nat.mem_properDivisors,Finset.mem_insert,Finset.mem_union,Finset.mem_image]
  constructor
  · intro ⟨divides,small⟩
    by_cases new : p^(k+1) ∣ d
    · obtain ⟨z,rfl⟩ := new
      rw [Nat.mul_comm m] at divides small
      have divides' : z ∣ m := Nat.dvd_of_mul_dvd_mul_left pNext divides
      have small' : z < m := Nat.lt_of_mul_lt_mul_left small
      exact Or.inr (Or.inr ⟨z,⟨divides',small'⟩,rfl⟩)
    · have old := smallerInOldLayer prime divides new
      have le := Nat.le_of_dvd (Nat.mul_pos mPos pK) old
      by_cases equals : d = m*p^k
      · exact Or.inl equals
      · exact Or.inr (Or.inl ⟨old,lt_of_le_of_ne le equals⟩)
  · rintro (rfl | ⟨divides,small⟩ | ⟨z,⟨divides,small⟩,rfl⟩)
    · exact ⟨oldDvd,oldSize⟩
    · exact ⟨divides.trans oldDvd,small.trans oldSize⟩
    · rw [Nat.mul_comm m]
      exact ⟨mul_dvd_mul_left _ divides,Nat.mul_lt_mul_of_pos_left small pNext⟩

theorem centralPrimePowers {m p L : ℕ} (mPos : 0 < m) (prime : p.Prime) (coprime : m.Coprime p)
    (Lpos : 0 < L) (cover : central m.properDivisors L)
    (width : p*L+2*L ≤ ∑ d ∈ m.properDivisors, d)
    (lastFits : m+2*L ≤ p*(∑ d ∈ m.properDivisors, d)) (e : ℕ) :
    central (m*p^e).properDivisors L := by
  induction e with
  | zero => simpa using cover
  | succ k ih =>
    let A := (m*p^k).properDivisors
    let B := m.properDivisors
    let P := ∑ d ∈ B, d
    let t := p^k
    let s := p^(k+1)
    have tPos : 0 < t := pow_pos prime.pos _
    have sPos : 0 < s := pow_pos prime.pos _
    have sEq : s = p*t := by simp [s,t,pow_succ']
    have sums (scale : ℕ) (positive : 0 < scale) : ∑ d ∈ B.image (scale * ·), d = scale*P := by
      rw [Finset.sum_image,Finset.mul_sum]
      intro x _ y _ eq
      exact Nat.eq_of_mul_eq_mul_left positive eq
    have projected : B.image (t * ·) ⊆ A := by
      intro d mem
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp mem
      obtain ⟨divides,small⟩ := Nat.mem_properDivisors.mp hx
      apply Nat.mem_properDivisors.mpr
      change t*x ∣ m*t ∧ t*x < m*t
      rw [Nat.mul_comm m]
      exact ⟨mul_dvd_mul_left _ divides,Nat.mul_lt_mul_of_pos_left small tPos⟩
    have oldEnough : t*P ≤ ∑ d ∈ A, d := sums t tPos ▸ Finset.sum_le_sum_of_subset projected
    have layerNeverOld : ∀ d ∈ B.image (s * ·), ¬ d ∣ m*p^k := by
      intro d mem dvd
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp mem
      exact newPowerNotDivides prime coprime k ((dvd_mul_right s x).trans dvd)
    have separate : Disjoint A (B.image (s * ·)) := by
      rw [Finset.disjoint_left]
      intro d old new
      exact layerNeverOld d new (Nat.mem_properDivisors.mp old).1
    have repeatWidth : s*L+2*L ≤ ∑ d ∈ A, d := by
      have longer := (Nat.mul_le_mul_left t width).trans oldEnough
      have second : 2*L ≤ t*(2*L) := Nat.le_mul_of_pos_left _ tPos
      rw [Nat.mul_add] at longer
      have scaled : t*(p*L) = s*L := by rw [sEq]; ac_rfl
      rw [scaled] at longer
      omega
    have firstWidth : s*L+2*L ≤ (∑ d ∈ A, d)+1 := by omega
    have secondWidth : 2*L ≤ ∑ d ∈ B, d := width.trans' (Nat.le_add_left _ _)
    have new := addScaledCentral sPos Lpos (show central A L from ih)
      (show central B L from cover) separate firstWidth secondWidth
    have fresh : m*p^k ∉ A ∪ B.image (s * ·) := by
      intro mem
      rcases Finset.mem_union.mp mem with old | new
      · exact (Nat.mem_properDivisors.mp old).2.false
      · exact layerNeverOld _ new (dvd_refl _)
    have endFits : m*p^k +2*L ≤ (∑ d ∈ A ∪ B.image (s * ·), d) + 1 := by
      have wide := Nat.mul_le_mul_right t lastFits
      rw [Nat.add_mul] at wide
      have right : (p*P)*t = s*P := by rw [sEq]; ac_rfl
      rw [right] at wide
      have scaled : 2*L ≤ (2*L)*t := Nat.le_mul_of_pos_right _ tPos
      have layers : (∑ d ∈ B.image (s * ·), d) ≤ ∑ d ∈ A ∪ B.image (s * ·), d :=
        Finset.sum_le_sum_of_subset Finset.subset_union_right
      rw [sums _ sPos] at layers
      change m*t+2*L ≤ _
      omega
    rw [newProperDivisors mPos prime k]
    exact insert_central fresh endFits new

end OddWeirdThreeFiveIntervals

namespace OddWeirdThreeFiveFourDensity
open OddWeirdThreeFiveIntervals Finset
theorem excessAtMargin {D : Finset ℕ} {L : ℕ} {E G : ℤ}
    (margin : 1 ≤ L) (cover : central D L)
    (size : (2*L+3)*(10*L+16) ≤ ∑ d∈D,d)
    (remaining : ∀ l g : ℤ, 1 ≤ l → 1 ≤ g →
      (2*g+1)*(2*l+8*g+8) ≤ ∑ d ∈ D, (d : ℤ) →
      (∀ y : ℤ, l ≤ y → y ≤ (∑ d ∈ D, (d : ℤ))-l → representedInt D y) →
      (∀ k : ℤ, 0 ≤ k → k < ∑ d ∈ D, (d : ℤ) → ∃ i, representedInt D i ∧ k-g < i ∧ i ≤ k) →
      E < l ∧ G < l) : E < L ∧ G < L := by
  have sizeInt : (2*((L:ℤ)+1)+1)*(2*(L:ℤ)+8*((L:ℤ)+1)+8) ≤ ∑ d∈D,(d:ℤ) := by
    rw [← Nat.cast_sum]
    have converted : (2*(L:ℤ)+3)*(10*(L:ℤ)+16) ≤ ((∑ d∈D,d : ℕ):ℤ) := by exact_mod_cast size
    convert converted using 1
    ring
  have width : 2*L ≤ ∑ d∈D,d := (show 2*L ≤ 10*L+16 by omega).trans
    ((Nat.le_mul_of_pos_left _ (by omega : 0<2*L+3)).trans size)
  exact remaining L ((L:ℤ)+1) (by exact_mod_cast margin) (by omega) sizeInt
    (fun _ lo hi => central_int cover lo hi) (fun _ lo hi => gap_int cover width lo hi)


end OddWeirdThreeFiveFourDensity

namespace OddWeirdThreeFiveFloors

private theorem afterFiveAtThreeMany {r : ℕ} (lo : 4 ≤ r) (hi : r ≤ 13) :
    ¬ possible (3^3*25) 90 r ((40/27)*(5/4)) := by
  interval_cases r <;> decide +kernel

end OddWeirdThreeFiveFloors

namespace OddWeirdThreeFiveManyFive

open OddWeirdThreeFiveCoordinates OddWeirdThreeFiveFourDensity OddWeirdThreeFiveFloors Finset

private theorem threeIndex : index 3 3 = (40/27:ℚ) := by norm_num [index,powerSum]

private theorem boundedSecond {k p a : ℕ} {xs : Coordinates} (five : 2 ≤ k)
    (lo : 4 ≤ ((p,a)::xs).length) (hi : ((p,a)::xs).length ≤ 13)
    (fits : TailFits 7 ((p,a)::xs)) (repeatTail : LastRepeated ((p,a)::xs))
    (cap : number ((3,3)::(5,k)::(p,a)::xs) < 10^21)
    (abundance : 2*number ((3,3)::(5,k)::(p,a)::xs) < divisorSum ((3,3)::(5,k)::(p,a)::xs)) : p ≤ 89 := by
  by_contra! beyond
  let pre : Coordinates := [(3,3),(5,k)]
  let tail : Coordinates := (p,a)::xs
  have fit : TailFits 90 tail := ⟨by omega,fits.2⟩
  have pos : 0 < number pre := by simp [pre,number]
  change number (pre++tail) < 10^21 at cap
  change 2*number (pre++tail) < divisorSum (pre++tail) at abundance
  rw [number_append] at cap abundance
  rw [divisorSum_append] at abundance
  have indexEq : ((divisorSum pre):ℚ)/number pre = (40/27)*index 5 k := by
    rw [← coordinate_index_eq]
    simp [pre,threeIndex]
  have size : 3^3*25 ≤ number pre := by
    change 3^3*25 ≤ 3^3*(5^k*1)
    rw [mul_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<5) five)
  have index5 := index_le_limitingIndex (p:=5) (e:=k) (by decide)
  norm_num [limitingIndex] at index5
  have ratio : ((divisorSum pre):ℚ)/number pre ≤ (40/27)*(5/4) := by
    rw [indexEq]
    exact mul_le_mul_of_nonneg_left index5 (by norm_num)
  obtain ⟨small,large⟩ := feasible pos (by decide) ratio fit repeatTail cap abundance
  exact afterFiveAtThreeMany lo hi ⟨(Nat.mul_le_mul_right _ size).trans_lt small,large⟩

private theorem firstGap {k p a : ℕ} (kLo : 2 ≤ k) (aPos : 0 < a) (prime : p.Prime)
    (pLo : 13 ≤ p) (restricted : 3 ≤ k → p=13 → a=1) :
    108 ≤ 2*number [(3,3),(5,k),(p,a)]-divisorSum [(3,3),(5,k),(p,a)] := by
  let pre : Coordinates := [(3,3),(5,k),(p,a)]
  let m := number pre
  let s := divisorSum pre
  have pos : 0 < m := by simp [m,pre,number,pow_pos prime.pos a]
  have idx : (s:ℚ)/m = (40/27)*(index 5 k*index p a) := by
    rw [← coordinate_index_eq]
    simp [pre,threeIndex]
  have floorK : 25 ≤ 5^k := Nat.pow_le_pow_right (by decide : 0 < (5:ℕ)) kLo
  have floorP := Nat.le_self_pow aPos.ne' p
  have upperFive := index_le_limitingIndex (p:=5) (e:=k) (by decide)
  norm_num [limitingIndex] at upperFive
  have limit (q : ℕ) (qOne : 1 < q) (order : q ≤ p) : index p a ≤ limitingIndex q :=
    (index_le_limitingIndex prime.one_lt).trans (limitingIndex_antitone qOne order)
  by_cases largePrime : 17 ≤ p
  · have pBound := limit 17 (by decide) largePrime
    norm_num [limitingIndex] at pBound
    have ratio : (s:ℚ)/m ≤ 63/32 := by
      rw [idx]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul upperFive pBound (index_nonneg _ _) (by norm_num))
        (by norm_num)).trans (by norm_num)
    have size : 108*32 ≤ m := (by decide : 108*32≤3^3*(25*17)).trans (by
      change 3^3*(25*17) ≤ 3^3*(5^k*(p^a*1))
      rw [mul_one]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul floorK (largePrime.trans floorP)))
    exact halfDeficit pos (by decide) (by decide) ratio size
  have thirteen : p=13 := by interval_cases p <;> first | decide | exact ((by decide : ¬ Nat.Prime _) prime).elim
  by_cases two : k=2
  · by_cases aOne : a=1
    · subst k p a
      decide +kernel
    · have pBound := limit 13 (by decide) pLo
      norm_num [limitingIndex] at pBound
      have five : index 5 k = (31/25:ℚ) := by rw [two]; norm_num [index,powerSum]
      have ratio : (s:ℚ)/m ≤ 255/128 := by
        rw [idx,five]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pBound (by norm_num))
          (by norm_num)).trans (by norm_num)
      have power : 13^2 ≤ p^a := by rw [thirteen]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have size : 108*128 ≤ m := (by decide : 108*128≤3^3*(25*13^2)).trans (by
        change 3^3*(25*13^2) ≤ 3^3*(5^k*(p^a*1))
        rw [mul_one]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul floorK power))
      exact halfDeficit pos (by decide) (by decide) ratio size
  · have kLarge : 3 ≤ k := by omega
    have aOne := restricted kLarge thirteen
    have pIndex : index p a = (14/13:ℚ) := by rw [thirteen,aOne]; norm_num [index,powerSum]
    have ratio : (s:ℚ)/m ≤ 399/200 := by
      rw [idx,pIndex]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right upperFive (by norm_num))
        (by norm_num)).trans (by norm_num)
    have floor : 125 ≤ 5^k := Nat.pow_le_pow_right (by decide : 0 < (5:ℕ)) kLarge
    have size : 108*200 ≤ m := (by decide : 108*200≤3^3*(125*13)).trans (by
      change 3^3*(125*13) ≤ 3^3*(5^k*(p^a*1))
      rw [mul_one]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul floor (pLo.trans floorP)))
    exact halfDeficit pos (by decide) (by decide) ratio size

private def smallPrefixes : Bool :=
  (List.range 29).all fun p => (List.range 65).all fun r =>
    let m := number [(3,3),(5,2),(p,1),(r,1)]
    let s := divisorSum [(3,3),(5,2),(p,1),(r,1)]
    !(OddWeirdThreeFiveArithmetic.primeTest p && OddWeirdThreeFiveArithmetic.primeTest r &&
      decide (13 ≤ p ∧ p < r ∧ m<565000 ∧ s<2*m)) || decide (108≤2*m-s)

private theorem secondGap {k p a r b : ℕ} (kLo : 2 ≤ k) (aPos : 0 < a) (bPos : 0 < b)
    (pPrime : p.Prime) (rPrime : r.Prime) (pLo : 13 ≤ p) (rLo : 15 ≤ r) (after : p < r)
    (small : number [(3,3),(5,k),(p,a),(r,b)] < 565000)
    (deficient : divisorSum [(3,3),(5,k),(p,a),(r,b)] < 2*number [(3,3),(5,k),(p,a),(r,b)]) :
    108 ≤ 2*number [(3,3),(5,k),(p,a),(r,b)]-divisorSum [(3,3),(5,k),(p,a),(r,b)] := by
  have f2 := Nat.pow_le_pow_right (by decide : 0<5) kLo
  have p1 := Nat.le_self_pow aPos.ne' p
  have r1 := Nat.le_self_pow bPos.ne' r
  have floor {A B C : ℕ} (fa : A≤5^k) (fb : B ≤ p^a) (fc : C ≤ r^b) :
      3^3*(A*(B*C)) ≤ number [(3,3),(5,k),(p,a),(r,b)] := by
    change 3^3*(A*(B*C)) ≤ 3^3*(5^k*(p^a*(r^b*1)))
    rw [mul_one]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul fa (Nat.mul_le_mul fb fc))
  have aOne : a=1 := by
    by_contra! h
    have pow := (Nat.pow_le_pow_left pLo 2).trans (Nat.pow_le_pow_right pPrime.pos (show 2 ≤ a by omega))
    exact small.not_ge ((by decide : 565000≤3^3*(25*(13^2*15))).trans (floor f2 pow (rLo.trans r1)))
  have bOne : b=1 := by
    by_contra! h
    have pow := (Nat.pow_le_pow_left rLo 2).trans (Nat.pow_le_pow_right rPrime.pos (show 2 ≤ b by omega))
    exact small.not_ge ((by decide : 565000≤3^3*(25*(13*15^2))).trans (floor f2 (pLo.trans p1) pow))
  have kTwo : k=2 := by
    by_contra! high
    have f3 := Nat.pow_le_pow_right (by decide : 0<5) (show 3 ≤ k by omega)
    exact small.not_ge ((by decide : 565000≤3^3*(125*(13*15))).trans (floor f3 (pLo.trans p1) (rLo.trans r1)))
  have pSmall : p<29 := by
    by_contra! high
    exact small.not_ge ((by decide : 565000≤3^3*(25*(29*29))).trans
      (floor f2 (high.trans p1) ((show 29 ≤ r by omega).trans r1)))
  have rSmall : r<65 := by
    by_contra! high
    exact small.not_ge ((by decide : 565000≤3^3*(25*(13*65))).trans
      (floor f2 (pLo.trans p1) (high.trans r1)))
  subst k a b
  have checked : smallPrefixes = true := by decide +kernel
  unfold smallPrefixes at checked
  have row := List.all_eq_true.mp checked p (List.mem_range.mpr pSmall)
  have cell := List.all_eq_true.mp row r (List.mem_range.mpr rSmall)
  exact decide_eq_true_eq.mp (by simpa only [(OddWeirdThreeFiveArithmetic.primeTest_true p).mpr pPrime,
    (OddWeirdThreeFiveArithmetic.primeTest_true r).mpr rPrime,pLo,after,small,deficient,and_self,
    decide_true,Bool.true_and,Bool.not_true,Bool.false_or] using cell)

end OddWeirdThreeFiveManyFive

namespace OddWeirdThreeFiveManyFive

open OddWeirdThreeFiveCoordinates OddWeirdThreeFiveDeficiency OddWeirdThreeFiveIntervals OddWeirdThreeFiveFourDensity Finset

private theorem initialPrime {n p k : ℕ} (primitive : ∀ d ∈ n.properDivisors,d.Deficient)
    (prime : p.Prime) (primeLo : 7 ≤ p) (five : 2 ≤ k)
    (divides : 3^3*5^k*p∣n) (small : 3^3*5^k*p < n) : 13 ≤ p := by
  by_contra! before
  have cases : p=7 ∨ p=11 := by interval_cases p <;> first | decide | exact ((by decide : ¬ Nat.Prime _) prime).elim
  have cut : 3^3*25*p ∣ 3^3*5^k*p := mul_dvd_mul_right (mul_dvd_mul_left _ (pow_dvd_pow _ five)) p
  have member : 3^3*25*p∈n.properDivisors := Nat.mem_properDivisors.mpr
    ⟨cut.trans divides,(Nat.le_of_dvd (by positivity) cut).trans_lt small⟩
  rcases cases with rfl | rfl
  · exact productNotDeficient (xs:=[(3,3),(5,2),(7,1)]) (by unfold PrimeCoordinates; decide +kernel)
      (by decide +kernel) (by simpa [number] using primitive _ member)
  · exact productNotDeficient (xs:=[(3,3),(5,2),(11,1)]) (by unfold PrimeCoordinates; decide +kernel)
      (by decide +kernel) (by simpa [number] using primitive _ member)

private theorem restrictedExponent {n k a : ℕ} (primitive : ∀ d ∈ n.properDivisors,d.Deficient)
    (five : 3 ≤ k) (positive : 0 < a) (divides : 3^3*5^k*13^a∣n) (small : 3^3*5^k*13^a < n) : a=1 := by
  by_contra! other
  have power : 2 ≤ a := by omega
  have cut : 3^3*5^3*13^2 ∣ 3^3*5^k*13^a :=
    mul_dvd_mul (mul_dvd_mul_left _ (pow_dvd_pow _ five)) (pow_dvd_pow _ power)
  have member : 3^3*5^3*13^2∈n.properDivisors := Nat.mem_properDivisors.mpr
    ⟨cut.trans divides,(Nat.le_of_dvd (by positivity) cut).trans_lt small⟩
  exact productNotDeficient (xs:=[(3,3),(5,3),(13,2)]) (by unfold PrimeCoordinates; decide +kernel)
    (by decide +kernel) (by simpa [number] using primitive _ member)

private theorem firstDense {k p a : ℕ} (five : 2 ≤ k) (pLo : 13 ≤ p) (pHi : p≤89) (ap : 0 < a) :
    let m := 3^3*5^k*p^a
    dense m 3 (m/3) ∧ 3^3*25*13 ≤ m ∧ 3∣m := by
  obtain ⟨t,kt⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
  have start : dense (3^3*5) 3 (3^3*5/3) := by simpa using dense_three_five (v:=3) (by decide)
  have multiple : 3∣3^3*5 := by decide
  have first := dense_thirds_pow multiple start (by decide : 0<5) (by decide) t
  have mMin : 3^3*25 ≤ 3^3*5^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<5) five)
  have fit : 9*p ≤ 2*(3^3*5^k) :=
    (Nat.mul_le_mul_left 9 pHi).trans ((by decide : 9*89≤2*(3^3*25)).trans (Nat.mul_le_mul_left 2 mMin))
  have three : 3∣3^3*5^k := (show 3∣3^3 by decide).trans (dvd_mul_right _ _)
  have beforeP : dense (3^3*5^k) 3 (3^3*5^k/3) := by
    simpa only [kt,pow_add,pow_one,Nat.mul_assoc] using first
  exact ⟨dense_thirds_pow_relaxed three beforeP (by omega) fit a,
    Nat.mul_le_mul mMin (pLo.trans (Nat.le_self_pow ap.ne' p)),three.trans (dvd_mul_right _ _)⟩

private theorem afterFourth {m p a r c q j : ℕ} {xs : Coordinates}
    (initial : 3^3*25*13 ≤ m) (three : 3∣m) (cover : dense m 3 (m/3))
    (pLo : 15 ≤ p) (rLo : 17 ≤ r) (pa : 0 < a) (rc : 0 < c)
    (pFits : 9*p ≤ 2*m) (rFits : 9*r ≤ 2*(m*p^a)) (valid : validFactors q xs)
    (cap : m*p^a*r^c*powerProduct xs*q^(j+2)<10^21) :
    dense (m*p^a*r^c*powerProduct xs) 3 (m*p^a*r^c*powerProduct xs/3) := by
  have threeP : 3∣m*p^a := three.trans (dvd_mul_right _ _)
  have threeR : 3∣m*p^a*r^c := threeP.trans (dvd_mul_right _ _)
  have withP := dense_thirds_pow_relaxed three cover (by omega : 0 < p) pFits a
  have withR := dense_thirds_pow_relaxed threeP withP (by omega : 0 < r) rFits c
  have floor := Nat.mul_le_mul (Nat.mul_le_mul initial (pLo.trans (Nat.le_self_pow pa.ne' p)))
    (rLo.trans (Nat.le_self_pow rc.ne' r))
  have bigger : 565000 ≤ m*p^a*r^c := (by decide : 565000 ≤ 3^3*25*13*15*17).trans floor
  exact denseLater valid bigger threeR withR cap

private theorem enoughProper {b p r t L : ℕ} (bPos : 0 < b) (b3 : 3∣b) (pLo : 13 ≤ p)
    (rLo : 15 ≤ r) (tLo : 17 ≤ t) (divides : 3^3*25*p*r*t∣b) (margin : L≤23) :
    (2*L+3)*(10*L+16) ≤ ∑ d∈b.properDivisors,d := by
  have topMem : b/3∈b.properDivisors := Nat.mem_properDivisors.mpr
    ⟨⟨3,(Nat.div_mul_cancel b3).symm⟩,Nat.div_lt_self bPos (by decide)⟩
  have topSum : b/3 ≤ ∑ d∈b.properDivisors,d := Finset.single_le_sum (f:=id) (fun d _ => Nat.zero_le d) topMem
  have floor := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (3^3*25) pLo) rLo) tLo
  have larger := floor.trans (Nat.le_of_dvd bPos divides)
  have width := Nat.mul_le_mul (show 2*L+3≤49 by omega) (show 10*L+16≤246 by omega)
  apply le_trans _ topSum
  apply (Nat.le_div_iff_mul_le (by decide : 0<3)).mpr
  exact (Nat.mul_le_mul_right 3 width).trans ((by decide : 49*246*3≤3^3*25*13*15*17).trans larger)

private def seedDivisors : List ℕ := [1,3,5,9,15,25,27,45,75]

private theorem fixedSeed {b : ℕ} (odd : Odd b) (large : 75 < b)
    (covered : dense b 3 (b/3)) (divides : 3^3*25∣b) : central b.properDivisors 23 := by
  have localDivisors : ∀ d ∈ seedDivisors, d ∣ 3^3*25 ∧ d≤75 := by decide +kernel
  have small : seedDivisors.toFinset ⊆ b.properDivisors := by
    intro d hd
    have known := localDivisors d (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨known.1.trans divides,known.2.trans_lt large⟩
  have seed : central seedDivisors.toFinset 23 :=
    central_of_bits (by decide : seedDivisors.Nodup) (by decide +kernel)
  exact central_of_dense covered (fun d hd => OddWeirdThreeFiveFourSeed.odd_proper_le_third odd hd)
    (Nat.div_le_self _ _) small (by decide : 3≤75)
    (fun d hd => (localDivisors d (List.mem_toFinset.mp hd)).2) (by decide +kernel) seed

end OddWeirdThreeFiveManyFive

namespace OddWeirdThreeFiveManyFive

open OddWeirdThreeFiveCoordinates OddWeirdThreeFiveIntervals OddWeirdThreeFiveFourDensity OddWeirdThreeFiveFloors Finset

theorem factorizedManyCenter {k p a r b t c q j : ℕ} {zs : Coordinates}
    (five : 2 ≤ k)
    (fits : TailFits 5 ((5,k)::(p,a)::(r,b)::(t,c)::(zs++[(q,j+2)])))
    (valid : PrimeCoordinates ((3,3)::(5,k)::(p,a)::(r,b)::(t,c)::(zs++[(q,j+2)])))
    (cap : let n := 3^3*5^k*p^a*r^b*t^c*number zs*q^(j+2); n<10^21)
    (oddB : Odd (3^3*5^k*p^a*r^b*t^c*number zs))
    (abundant : (3^3*5^k*p^a*r^b*t^c*number zs*q^(j+2)).Abundant)
    (primitive : ∀ d∈(3^3*5^k*p^a*r^b*t^c*number zs*q^(j+2)).properDivisors,d.Deficient) :
    ∃ L, 1 ≤ L ∧ L≤315 ∧ (2*L+3)*(10*L+16) ≤ (∑ d ∈ (3^3*5^k*p^a*r^b*t^c*number zs).properDivisors,d) ∧
      central (3^3*5^k*p^a*r^b*t^c*number zs).properDivisors L := by
  let suffix : Coordinates := zs++[(q,j+2)]
  let tail : Coordinates := (5,k)::(p,a)::(r,b)::(t,c)::suffix
  let whole : Coordinates := (3,3)::tail
  let base := 3^3*5^k*p^a*r^b*t^c*number zs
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
  have ap : 0 < a := pf.2.2.2.2.1
  have bp : 0 < b := rf.2.2.2.2.1
  have cp : 0 < c := tf.2.2.2.2.1
  have repeated : LastRepeated tail := by
    simpa [tail,suffix] using (last_repeated_at_end ([(5,k),(p,a),(r,b),(t,c)]++zs) q j)
  have bound : number whole < 10^21 := by simpa [equality,base] using cap
  have abundance : 2*number whole < divisorSum whole :=
    numberFullAbundant valid (by simpa [equality,base] using abundant)
  have wholePrimitive : ∀ d∈(number whole).properDivisors,d.Deficient := by
    simpa [equality,base] using primitive
  have length : tail.length ≤ 13 := by
    by_contra! h
    have tooBig : 10^21 ≤ 3^3*minimum 5 14 := by decide +kernel
    have longer := (minimum_mono_length (p:=5) (by decide) h).trans (minimum_le fits repeated)
    exact bound.not_ge (tooBig.trans (Nat.mul_le_mul_left (3^3) longer))
  have pHi : p≤89 := boundedSecond five (by simp [suffix] <;> omega) (by simp [tail] at length ⊢ <;> omega)
    pf repeated bound abundance
  let first : Coordinates := [(3,3),(5,k),(p,a)]
  let next : Coordinates := [(3,3),(5,k),(p,a),(r,b)]
  let afterFirst : Coordinates := (r,b)::(t,c)::suffix
  let afterNext : Coordinates := (t,c)::suffix
  have lastPower := suffixGreaterOne (xs:=zs) (j:=j) qPrime (fun x hx => valid.1 x (by simp [hx]))
  have afterFirstBig : 1 < number afterFirst := by
    have positive : 0 < r^b*t^c := Nat.mul_pos (pow_pos rPrime.pos _) (pow_pos tPrime.pos _)
    simpa [afterFirst,number_cons,Nat.mul_assoc] using lastPower.trans_le (Nat.le_mul_of_pos_left _ positive)
  have afterNextBig : 1 < number afterNext := by
    simpa [afterNext,number_cons] using lastPower.trans_le (Nat.le_mul_of_pos_left _ (pow_pos tPrime.pos c))
  have firstDvd : 3^3*5^k*p ∣ number first := by
    change 3^3*5^k*p ∣ 3^3*(5^k*(p^a*1))
    rw [mul_one,← Nat.mul_assoc]
    exact mul_dvd_mul_left (3^3*5^k) (dvd_pow_self p ap.ne')
  have firstPos : 0 < number first := by simp [first,number,pow_pos pPrime.pos a]
  have intoTotal : number first ∣ number whole := by
    change number first ∣ number (first++afterFirst)
    rw [number_append]
    exact dvd_mul_right _ _
  have prefixSmall : 3^3*5^k*p < number whole := by
    have firstLe := Nat.le_of_dvd firstPos firstDvd
    change 3^3*5^k*p < number (first++afterFirst)
    rw [number_append]
    exact firstLe.trans_lt (lt_mul_of_one_lt_right firstPos afterFirstBig)
  have pLo : 13 ≤ p := initialPrime wholePrimitive pPrime pf.1 five (firstDvd.trans intoTotal) prefixSmall
  have pPowerDvd : 3^3*5^k*p^a ∣ number whole := by
    simpa [first,number,Nat.mul_assoc] using intoTotal
  have pPowerSmall : 3^3*5^k*p^a < number whole := by
    change 3^3*5^k*p^a < number (first++afterFirst)
    rw [number_append]
    simpa [first,number,Nat.mul_assoc] using lt_mul_of_one_lt_right firstPos afterFirstBig
  have restricted (high : 3 ≤ k) (eq : p=13) : a=1 := by
    subst p
    exact restrictedExponent wholePrimitive high ap pPowerDvd pPowerSmall
  have rLo : 15 ≤ r := by have := rf.1; omega
  have tLo : 17 ≤ t := by have := tf.1; omega
  have aDef := prefixDeficient (ys:=first) (xs:=afterFirst) valid afterFirstBig wholePrimitive
  have bDef := prefixDeficient (ys:=next) (xs:=afterNext) valid afterNextBig wholePrimitive
  have aGap := firstGap five ap pPrime pLo restricted
  change 108 ≤ 2*number first-divisorSum first at aGap
  have aCount : afterFirst.length ≤ 11 := by simp [afterFirst,tail] at length ⊢; omega
  have aFit : 9*r≤2*number first := adjacentFit (A:=first) (x:=(r,b)) (xs:=(t,c)::suffix) valid firstPos
    (by change afterFirst.length < r; omega) (by omega) aDef (by change 9*afterFirst.length ≤ _; omega) abundance
  have nextPos : 0 < number next := by simp [next,number,pow_pos pPrime.pos a,pow_pos rPrime.pos b]
  have bFit : 9*t≤2*number next := by
    by_cases large : 565000 ≤ number next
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
      have scale := (by decide : 9^3*10^21 ≤ 2^3*(565000:ℕ)^(3+1)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left large _))
      exact fit_of_cap_relaxed nextPos (by decide : 3 ≠ 0) small scale
    · have aGap' := secondGap five ap bp pPrime rPrime pLo rLo
        (by have := rf.1; omega) (by omega : number next<565000) bDef
      change 108 ≤ 2*number next-divisorSum next at aGap'
      have count : afterNext.length ≤ 10 := by simp [afterNext,tail] at length ⊢; omega
      exact adjacentFit (A:=next) (x:=(t,c)) (xs:=suffix) valid nextPos
        (by change afterNext.length < t; omega) (by omega) bDef
        (by change 9*afterNext.length≤_; omega) abundance
  let m := 3^3*5^k*p^a
  have meq : number first=m := by simp [m,first,number,Nat.mul_assoc]
  have nextEq : number next=m*r^b := by simp [m,next,number,Nat.mul_assoc]
  obtain ⟨starting,lower,three⟩ := firstDense five pLo pHi ap
  have localValid : validFactors q zs := by
    intro x hx
    have all := (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp valid.2).2).2).2).2
    have lowerT := (List.pairwise_cons.mp all).1 x (by simp [hx])
    have upperQ := ((List.pairwise_append.mp (List.pairwise_cons.mp all).2).2.2) x hx (q,j+2) (by simp)
    have found : TailFits (t+2) suffix := tf.2.2.2.2.2
    have positive := exponentsPositive found x (by simp [suffix,hx])
    exact ⟨by omega,upperQ.le,positive⟩
  have final := afterFourth (m:=m) (q:=q) (j:=j) lower three starting rLo tLo bp cp
    (by simpa only [meq] using aFit) (by simpa only [nextEq] using bFit) localValid
    (by simpa only [product_eq_number,m,base] using cap)
  rw [product_eq_number] at final
  have start : 3^3*25*p ∣ m :=
    mul_dvd_mul (mul_dvd_mul_left _ (pow_dvd_pow _ five)) (dvd_pow_self p ap.ne')
  have seed : 3^3*25 ∣ base := (dvd_mul_right _ p).trans
    (start.trans ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))))
  have basePos : 0 < base := by simp [base,pow_pos pPrime.pos a,pow_pos rPrime.pos b,pow_pos tPrime.pos c,positiveZ]
  have large := (by decide : 75<3^3*25).trans_le (Nat.le_of_dvd basePos seed)
  have centre := fixedSeed oddB large final seed
  have part : 3^3*25*p*r*t ∣ base := by
    exact (mul_dvd_mul (mul_dvd_mul start (dvd_pow_self r bp.ne')) (dvd_pow_self t cp.ne')).trans (dvd_mul_right _ _)
  have b3 : 3 ∣ base := (by decide : 3 ∣ 3^3*25).trans seed
  exact ⟨23,by decide,by decide,enoughProper basePos b3 pLo rLo tLo part le_rfl,centre⟩


theorem canonicalManyCenter {b q j : ℕ} (value : b.factorization 3 = 3)
    (five : 2 ≤ b.factorization 5) (base : 1 < b) (qPrime : q.Prime) (largest : ∀ p∈b.primeFactors,p < q)
    (size : b*q^(j+2)<10^21) (odd : Odd (b*q^(j+2))) (abundant : (b*q^(j+2)).Abundant)
    (primitive : ∀ d∈(b*q^(j+2)).properDivisors,d.Deficient)
    (many : 5 < (b*q^(j+2)).primeFactors.card) :
    ∃ L, 1 ≤ L ∧ L≤315 ∧ (2*L+3)*(10*L+16)≤(∑ d∈b.properDivisors,d) ∧ central b.properDivisors L := by
  have nz : b≠0 := by omega
  have totalFactors : (b*q^(j+2)).primeFactors = insert q b.primeFactors := by
    rw [Nat.primeFactors_mul nz (pow_ne_zero _ qPrime.ne_zero),Nat.primeFactors_pow _ (by omega),qPrime.primeFactors]
    simp
  have absent : q∉b.primeFactors := fun h => (Nat.lt_irrefl _ ) (largest _ h)
  rw [totalFactors,Finset.card_insert_of_notMem absent] at many
  have oddB : Odd b := odd.of_dvd_nat (dvd_mul_right _ _)
  have oddQ : Odd q := odd.of_dvd_nat ((dvd_pow_self _ (by omega)).trans (dvd_mul_left _ _))
  have three : 3 ∣ b := (Nat.prime_three.dvd_iff_one_le_factorization nz).mpr (by omega)
  have fiveDvd := (Nat.prime_five.dvd_iff_one_le_factorization nz).mpr (by omega : 1 ≤ b.factorization 5)
  obtain ⟨xs,coords⟩ := OddWeirdThreeFiveArithmetic.baseCoordinates oddB three fiveDvd
  rw [value] at coords
  have count := primeCoordinates_length b
  rw [coords] at count
  simp only [List.length_cons] at count
  have xsLen : 3 ≤ xs.length := by omega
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
  let tail : Coordinates := (5,k)::(xs++[(q,j+2)])
  have tailOrder := (List.pairwise_cons.mp valid.2).2
  have lower (x : ℕ×ℕ) (mem : x∈tail) : 5 ≤ x.1 := by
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
  have bNum : b = 3^3*5^k*number xs := by
    have facts : number (primeCoordinates b) = b := primeCoordinates_prod nz
    rw [coords,number_cons,number_cons] at facts
    simpa [k,Nat.mul_assoc] using facts.symm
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
        have eq : b = 3^3*5^k*p^a*r^d*t^c*number zs := by simpa [number_cons,Nat.mul_assoc] using bNum
        have center := factorizedManyCenter (zs:=zs) (q:=q) (j:=j) five fits valid
          (by rwa [← eq]) (by rwa [← eq]) (by rwa [← eq]) (by rwa [← eq])
        rw [eq]
        exact center

end OddWeirdThreeFiveManyFive

namespace OddWeirdThreeFiveSingleFive

open OddWeirdThreeFiveCoordinates OddWeirdThreeFiveDeficiency OddWeirdThreeFiveFloors Finset

private theorem fromRatio {m s D : ℕ} {gap : ℚ} (mPos : 0 < m)
    (ratio : (s:ℚ)/m ≤ 2-gap) (size : (D:ℚ)≤gap*m) : D≤2*m-s := by
  have enough := (div_le_iff₀ (by exact_mod_cast mPos : (0:ℚ) < m)).mp ratio
  have bound : (D:ℚ)+(s:ℚ)≤2*(m:ℚ) := by linarith
  have natural : D+s≤2*m := by exact_mod_cast bound
  omega

private theorem firstGap {p a : ℕ} (pPrime : p.Prime) (pLo : 11 ≤ p) (aPos : 0 < a) :
    90 ≤ 2*number [(3,3),(5,1),(p,a)]-divisorSum [(3,3),(5,1),(p,a)] := by
  let pre : Coordinates := [(3,3),(5,1),(p,a)]
  let m := number pre
  let s := divisorSum pre
  have pos : 0 < m := by simp [m,pre,number,pow_pos pPrime.pos a]
  have idx : (s:ℚ)/m = (16/9)*index p a := by
    rw [← coordinate_index_eq]
    have three : index 3 3 = (40/27:ℚ) := by norm_num [index,powerSum]
    have five : index 5 1 = (6/5:ℚ) := by norm_num [index,powerSum]
    simp only [pre,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,three,five]
    ring
  by_cases after : 13 ≤ p
  · have upper := (index_le_limitingIndex (p:=p) (e:=a) pPrime.one_lt).trans
      (limitingIndex_antitone (by decide : 1<13) after)
    norm_num [limitingIndex] at upper
    have ratio : (s:ℚ)/m ≤ 2-2/27 := by rw [idx]; linarith
    have pPower := after.trans (Nat.le_self_pow aPos.ne' p)
    have floor : 135*13 ≤ m := by
      change 135*13 ≤ 27*(5*(p^a*1))
      simpa only [Nat.mul_one,← Nat.mul_assoc] using Nat.mul_le_mul_left 135 pPower
    have floorRat : (135*13:ℚ) ≤ m := by exact_mod_cast floor
    exact fromRatio pos ratio (by linarith)
  have eleven : p=11 := by
    interval_cases p <;> first | decide | exact ((by decide : ¬ Nat.Prime _) pPrime).elim
  subst p
  by_cases first : a=1
  · subst a
    decide +kernel
  have upper := index_le_limitingIndex (p:=11) (e:=a) (by decide)
  norm_num [limitingIndex] at upper
  have ratio : (s:ℚ)/m ≤ 2-2/45 := by rw [idx]; linarith
  have pPower := Nat.pow_le_pow_right (by decide : 0<11) (show 2 ≤ a by omega)
  have floor : 135*11^2 ≤ m := by
    change 135*11^2 ≤ 27*(5*(11^a*1))
    simpa only [Nat.mul_one,← Nat.mul_assoc] using Nat.mul_le_mul_left 135 pPower
  have floorRat : (135*11^2:ℚ) ≤ m := by exact_mod_cast floor
  exact fromRatio pos ratio (by linarith)

private def firstPrimes : List ℕ := [11,13,17,19,23,29]
private def smallPowers : List (ℕ×ℕ) := [(1,1),(1,2),(2,1)]

private theorem firstPrimeListed {p : ℕ} (pPrime : p.Prime) (pLo : 11 ≤ p) (pHi : p≤29) : p∈firstPrimes := by
  interval_cases p <;> first | decide | exact ((by decide : ¬ Nat.Prime _) pPrime).elim

private def gapsChecked : Bool := firstPrimes.all fun p => (List.range 381).all fun r =>
  smallPowers.all fun (a,b) =>
    let m := number [(3,3),(5,1),(p,a),(r,b)]
    let s := divisorSum [(3,3),(5,1),(p,a),(r,b)]
    !(OddWeirdThreeFiveArithmetic.primeTest r && decide (p < r ∧ m<565000 ∧ s<2*m)) || decide (90≤2*m-s)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verifiedGaps : gapsChecked = true := by decide +kernel

private theorem secondGap {p a r b : ℕ} (pPrime : p.Prime) (rPrime : r.Prime)
    (pLo : 11 ≤ p) (pHi : p≤29) (after : p < r) (aPos : 0 < a) (bPos : 0 < b)
    (small : number [(3,3),(5,1),(p,a),(r,b)]<565000)
    (deficient : divisorSum [(3,3),(5,1),(p,a),(r,b)]<2*number [(3,3),(5,1),(p,a),(r,b)]) :
    90≤2*number [(3,3),(5,1),(p,a),(r,b)]-divisorSum [(3,3),(5,1),(p,a),(r,b)] := by
  have p1 := pLo.trans (Nat.le_self_pow aPos.ne' p)
  have rLo : 13 ≤ r := by
    by_contra! h
    have twelve : r=12 := by omega
    exact (by decide : ¬ Nat.Prime 12) (twelve ▸ rPrime)
  have r1 := rLo.trans (Nat.le_self_pow bPos.ne' r)
  have p2 : 2 ≤ a → 11^2 ≤ p^a := fun h =>
    (Nat.pow_le_pow_left pLo 2).trans (Nat.pow_le_pow_right pPrime.pos h)
  have lower {A B : ℕ} (ap : A ≤ p^a) (br : B ≤ r^b) :
      135*(A*B) ≤ number [(3,3),(5,1),(p,a),(r,b)] := by
    change 135*(A*B) ≤ 27*(5*(p^a*(r^b*1)))
    simpa only [Nat.mul_one,← Nat.mul_assoc] using Nat.mul_le_mul_left 135 (Nat.mul_le_mul ap br)
  have aSmall : a≤2 := by
    by_contra! h
    have hp := (Nat.pow_le_pow_left pLo 3).trans (Nat.pow_le_pow_right pPrime.pos (show 3 ≤ a by omega))
    exact small.not_ge ((by decide : 565000≤135*(11^3*13)).trans (lower hp r1))
  have bSmall : b≤2 := by
    by_contra! h
    have hr := (Nat.pow_le_pow_left rLo 3).trans (Nat.pow_le_pow_right rPrime.pos (show 3 ≤ b by omega))
    exact small.not_ge ((by decide : 565000≤135*(11*13^3)).trans (lower p1 hr))
  have notBoth : ¬ (2 ≤ a ∧ 2 ≤ b) := by
    rintro ⟨hp,hr⟩
    have rPower := (Nat.pow_le_pow_left rLo 2).trans (Nat.pow_le_pow_right rPrime.pos hr)
    exact small.not_ge ((by decide : 565000≤135*(11^2*13^2)).trans (lower (p2 hp) rPower))
  have exponents : (a,b)∈smallPowers := by
    simp only [smallPowers,List.mem_cons,List.mem_nil_iff,Prod.mk.injEq,or_false]
    omega
  have rSmall : r<381 := by
    by_contra! high
    have min := high.trans (Nat.le_self_pow bPos.ne' r)
    exact small.not_ge ((by decide : 565000≤135*(11*381)).trans (lower p1 min))
  have checked := verifiedGaps
  unfold gapsChecked at checked
  have row := List.all_eq_true.mp checked p (firstPrimeListed pPrime pLo pHi)
  have cell := List.all_eq_true.mp row r (List.mem_range.mpr rSmall)
  have entry := List.all_eq_true.mp cell (a,b) exponents
  exact decide_eq_true_eq.mp (by simpa only [(OddWeirdThreeFiveArithmetic.primeTest_true r).mpr rPrime,
    after,small,deficient,and_self,decide_true,Bool.true_and,Bool.not_true,Bool.false_or] using entry)

private theorem firstPrime {n p : ℕ} (primitive : ∀ d ∈ n.properDivisors,d.Deficient)
    (prime : p.Prime) (lower : 7 ≤ p) (divides : 135*p∣n) (small : 135*p < n) : 11 ≤ p := by
  by_contra! h
  have seven : p=7 := by interval_cases p <;> first | decide | exact ((by decide : ¬ Nat.Prime _) prime).elim
  subst p
  exact sevenFiveNotDeficient (primitive _ (Nat.mem_properDivisors.mpr ⟨divides,small⟩))

private theorem strongerSecond {n p r : ℕ} (primitive : ∀ d ∈ n.properDivisors,d.Deficient)
    (pPrime : p.Prime) (rPrime : r.Prime) (pLo : 11 ≤ p) (after : p < r)
    (divides : 135*p*r∣n) (small : 135*p*r < n) : (p=11 → 37 ≤ r) ∧ (p=13 → 23 ≤ r) := by
  have valid : PrimeCoordinates [(3,3),(5,1),(p,1),(r,1)] := by
    constructor
    · simp [Nat.prime_three,Nat.prime_five,pPrime,rPrime]
    · simp [List.pairwise_cons,show 3 < p by omega,show 3 < r by omega,show 5 < p by omega,show 5 < r by omega,after]
  have defic : (number [(3,3),(5,1),(p,1),(r,1)]).Deficient := by
    rw [show number [(3,3),(5,1),(p,1),(r,1)] = 135*p*r by simp [number,← Nat.mul_assoc]]
    exact primitive _ (Nat.mem_properDivisors.mpr ⟨divides,small⟩)
  have check := (deficient_iff_divisorSum_lt valid).mp defic
  constructor
  · intro pEq
    by_contra! tooSmall
    have last : r≤31 := by
      by_contra! large
      interval_cases r <;> exact ((by decide : ¬ Nat.Prime _) rPrime).elim
    subst p
    simp [number,divisorSum,powerSum,Nat.mul_add,Nat.add_mul] at check
    omega
  · intro pEq
    by_contra! tooSmall
    have last : r≤19 := by
      by_contra! large
      interval_cases r <;> exact ((by decide : ¬ Nat.Prime _) rPrime).elim
    subst p
    simp [number,divisorSum,powerSum,Nat.mul_add,Nat.add_mul] at check
    omega

private theorem firstCount {m : ℕ} {xs : Coordinates} (floor : 135*11 ≤ m)
    (fit : TailFits 13 xs) (rep : LastRepeated xs) (bound : m*number xs<10^21) : xs.length≤10 := by
  by_contra! high
  have min := (minimum_mono_length (p:=13) (by decide) (show 11 ≤ xs.length by omega)).trans (minimum_le fit rep)
  exact bound.not_ge ((by decide +kernel : 10^21≤(135*11)*minimum 13 11).trans (Nat.mul_le_mul floor min))

private theorem secondCount {m : ℕ} {xs : Coordinates} (floor : 135*11*13 ≤ m)
    (fit : TailFits 15 xs) (rep : LastRepeated xs) (bound : m*number xs<10^21) : xs.length≤9 := by
  by_contra! high
  have min := (minimum_mono_length (p:=15) (by decide) (show 10 ≤ xs.length by omega)).trans (minimum_le fit rep)
  exact bound.not_ge ((by decide +kernel : 10^21≤(135*11*13)*minimum 15 10).trans (Nat.mul_le_mul floor min))

end OddWeirdThreeFiveSingleFive

namespace OddWeirdThreeFiveSingleFiveSeed

open OddWeirdThreeFiveIntervals Finset

private structure CentralSeed where
  prime : ℕ
  margin : ℕ
  top : ℕ
  divisors : List ℕ

private def validSeed (s : CentralSeed) : Bool :=
  decide s.divisors.Nodup &&
  decide (1 ≤ s.margin ∧ s.margin ≤ (if s.prime ≤ 19 then 27 else 68) ∧ 3 ≤ s.top ∧ s.top ≤ 729 ∧ s.top ∈ s.divisors) &&
  decide (∀ d ∈ s.divisors, d ∣ 3^3*5*s.prime ∧ d ≤ s.top) &&
  decide (2*s.top + 2*s.margin ≤ (∑ d ∈ s.divisors.toFinset, d)+1) &&
  centralBits s.divisors s.margin

private def seedData : List CentralSeed := [
  ⟨11,23,45,[1, 3, 5, 9, 11, 15, 27, 33, 45]⟩,
  ⟨13,12,39,[1, 3, 5, 9, 13, 15, 27, 39]⟩,
  ⟨17,12,27,[1, 3, 5, 9, 15, 17, 27]⟩,
  ⟨19,27,57,[1, 3, 5, 9, 15, 19, 27, 45, 57]⟩,
  ⟨23,35,115,[1, 3, 5, 9, 15, 23, 27, 45, 69, 115]⟩,
  ⟨29,68,145,[1, 3, 5, 9, 15, 27, 29, 45, 87, 135, 145]⟩
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem all_seed_rows : seedData.all validSeed = true := by decide +kernel

private def coveredPrime (p : ℕ) : Bool :=
  !(decide (11 ≤ p ∧ p.Prime)) || decide (p ∈ seedData.map CentralSeed.prime)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem all_primes_covered : (List.range 30).all coveredPrime = true := by decide +kernel

set_option maxHeartbeats 0 in
/-- Every small second prime has a seed large enough to start the dense-divisor extension. -/
theorem small_seed {p : ℕ} (prime : p.Prime) (lower : 11 ≤ p) (upper : p ≤ 29) :
    ∃ (L top : ℕ) (D : Finset ℕ), 1 ≤ L ∧ L ≤ (if p ≤ 19 then 27 else 68) ∧ 3 ≤ top ∧ top ≤ 729 ∧ top ∈ D ∧
      (∀ d ∈ D, d ∣ 3^3*5*p ∧ d ≤ top) ∧
      2*top + 2*L ≤ (∑ d ∈ D, d)+1 ∧ central D L := by
  have listed : p ∈ List.range 30 := List.mem_range.mpr (by omega)
  have checked := List.all_eq_true.mp all_primes_covered p listed
  have membership : p ∈ seedData.map CentralSeed.prime := by
    simpa [coveredPrime, lower, prime] using checked
  obtain ⟨seed, inside, eq⟩ := List.mem_map.mp membership
  have verified := List.all_eq_true.mp all_seed_rows seed inside
  simp only [validSeed, Bool.and_eq_true, decide_eq_true_eq] at verified
  obtain ⟨⟨⟨⟨distinct,bounds⟩,divides⟩,width⟩,cover⟩ := verified
  obtain ⟨lo,hi,topLo,topHi,topMem⟩ := bounds
  refine ⟨seed.margin, seed.top, seed.divisors.toFinset,lo,by simpa only [eq] using hi,topLo,topHi,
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
    (prime : p.Prime) (lower : 11 ≤ p) (upper : p ≤ 29) (divides : 3^3*5*p ∣ b) :
    ∃ L, 1 ≤ L ∧ L ≤ (if p ≤ 19 then 27 else 68) ∧ central b.properDivisors L := by
  obtain ⟨L,top,D,lo,hi,topLo,topHi,_,seedDiv,width,center⟩ := small_seed prime lower upper
  have small : D ⊆ b.properDivisors := by
    intro d hd
    obtain ⟨dvd,le⟩ := seedDiv d hd
    exact Nat.mem_properDivisors.mpr ⟨dvd.trans divides,lt_of_le_of_lt (le.trans topHi) large⟩
  refine ⟨L,lo,hi,?_⟩
  exact central_of_dense covered (fun d hd => odd_proper_le_third odd hd) (Nat.div_le_self _ _)
    small topLo (fun d hd => (seedDiv d hd).2) width center

end OddWeirdThreeFiveSingleFiveSeed

namespace OddWeirdThreeFiveSingleFive

open OddWeirdThreeFiveCoordinates OddWeirdThreeFiveIntervals OddWeirdThreeFiveFourDensity Finset

private theorem firstDense {p a : ℕ} (pLo : 11 ≤ p) (pHi : p≤29) (aPos : 0 < a) :
    let m := 135*p^a
    dense m 3 (m/3) ∧ 135*11 ≤ m ∧ 3∣m := by
  have start : dense (3^3*5) 3 (3^3*5/3) := by simpa using dense_three_five (v:=3) (by decide)
  have bound : 9*p≤2*135 := by omega
  exact ⟨dense_thirds_pow_relaxed (by decide : 3∣135) start (by omega) bound a,
    Nat.mul_le_mul_left 135 (pLo.trans (Nat.le_self_pow aPos.ne' p)),
    (by decide : 3∣135).trans (dvd_mul_right _ _)⟩

private theorem thirdScale {p r t : ℕ} (pPrime : p.Prime) (pLo : 11 ≤ p) (rLo : p+2 ≤ r) (tLo : r+2 ≤ t)
    (afterEleven : p=11 → 37 ≤ r) (afterThirteen : p=13 → 23 ≤ r) : 565000≤135*p*r*t := by
  have floor {A B C : ℕ} (ap : A ≤ p) (br : B ≤ r) (ct : C ≤ t) : 135*A*B*C≤135*p*r*t :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 135 ap) br) ct
  by_cases large : 17 ≤ p
  · exact (by decide : 565000≤135*17*19*21).trans (floor large (by omega) (by omega))
  have pCases : p=11 ∨ p=13 := by
    interval_cases p <;> first | decide | exact ((by decide : ¬ Nat.Prime _) pPrime).elim
  rcases pCases with rfl | rfl
  · have lower := afterEleven rfl
    exact (by decide : 565000≤135*11*37*39).trans (floor le_rfl lower (by omega))
  · have lower := afterThirteen rfl
    exact (by decide : 565000≤135*13*23*25).trans (floor le_rfl lower (by omega))

private theorem addRest {m r b t c q j : ℕ} {xs : Coordinates}
    (cover : dense m 3 (m/3)) (three : 3∣m) (rPos : 0 < r) (tPos : 0 < t)
    (rFits : 9*r≤2*m) (tFits : 9*t≤2*(m*r^b)) (large : 565000 ≤ m*r^b*t^c)
    (valid : validFactors q xs) (cap : m*r^b*t^c*powerProduct xs*q^(j+2)<10^21) :
    dense (m*r^b*t^c*powerProduct xs) 3 (m*r^b*t^c*powerProduct xs/3) := by
  have threeR : 3∣m*r^b := three.trans (dvd_mul_right _ _)
  have threeT : 3∣m*r^b*t^c := threeR.trans (dvd_mul_right _ _)
  have withR := dense_thirds_pow_relaxed three cover rPos rFits b
  have withT := dense_thirds_pow_relaxed threeR withR tPos tFits c
  exact denseLater valid large threeT withT cap

private theorem enoughProper {b L : ℕ} (large : 565000 ≤ b) (three : 3∣b) (margin : L≤68) :
    (2*L+3)*(10*L+16) ≤ ∑ d∈b.properDivisors,d := by
  have pos : 0 < b := by omega
  have member : b/3∈b.properDivisors := Nat.mem_properDivisors.mpr
    ⟨⟨3,(Nat.div_mul_cancel three).symm⟩,Nat.div_lt_self pos (by decide)⟩
  have top : b/3 ≤ ∑ d∈b.properDivisors,d := Finset.single_le_sum (f:=id) (fun d _ => Nat.zero_le d) member
  have width : (2*L+3)*(10*L+16) ≤ 139*696 :=
    Nat.mul_le_mul (show 2*L+3≤139 by omega) (show 10*L+16≤696 by omega)
  have enough : 139*696 ≤ b/3 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr ((by decide : (139*696)*3 ≤ 565000).trans large)
  exact width.trans (enough.trans top)

end OddWeirdThreeFiveSingleFive

namespace OddWeirdThreeFiveSingleFive

open OddWeirdThreeFiveCoordinates OddWeirdThreeFiveIntervals OddWeirdThreeFiveFourDensity OddWeirdThreeFiveFloors Finset

theorem factorizedSmallCenter {k p a r b t c q j : ℕ} {zs : Coordinates}
    (five : k=1) (pHi : p≤29)
    (fits : TailFits 5 ((5,1)::(p,a)::(r,b)::(t,c)::(zs++[(q,j+2)])))
    (valid : PrimeCoordinates ((3,3)::(5,1)::(p,a)::(r,b)::(t,c)::(zs++[(q,j+2)])))
    (cap : let n := 3^3*5^1*p^a*r^b*t^c*number zs*q^(j+2); n<10^21)
    (oddB : Odd (3^3*5^1*p^a*r^b*t^c*number zs))
    (abundant : (3^3*5^1*p^a*r^b*t^c*number zs*q^(j+2)).Abundant)
    (primitive : ∀ d∈(3^3*5^1*p^a*r^b*t^c*number zs*q^(j+2)).properDivisors,d.Deficient) :
    ∃ L, 1 ≤ L ∧ L≤315 ∧ (2*L+3)*(10*L+16) ≤ (∑ d ∈ (3^3*5^1*p^a*r^b*t^c*number zs).properDivisors,d) ∧
      central (3^3*5^1*p^a*r^b*t^c*number zs).properDivisors L := by
  subst k
  let suffix : Coordinates := zs++[(q,j+2)]
  let tail : Coordinates := (5,1)::(p,a)::(r,b)::(t,c)::suffix
  let whole : Coordinates := (3,3)::tail
  let base := 3^3*5^1*p^a*r^b*t^c*number zs
  have suffixEq : number suffix = number zs*q^(j+2) := by simp [suffix,number_append,number]
  have equality : number whole=base*q^(j+2) := by
    change 3^3*(5^1*(p^a*(r^b*(t^c*number suffix)))) = 3^3*5^1*p^a*r^b*t^c*number zs*q^(j+2)
    simp only [suffixEq,Nat.mul_assoc]
  have positiveZ : 0 < number zs := number_pos fun x hx => valid.1 x (by simp [hx])
  have qPrime := valid.1 (q,j+2) (by simp)
  have pPrime := valid.1 (p,a) (by simp)
  have rPrime := valid.1 (r,b) (by simp)
  have tPrime := valid.1 (t,c) (by simp)
  have pf : TailFits 7 ((p,a)::(r,b)::(t,c)::suffix) := fits.2.2.2.2.2
  have rf : TailFits (p+2) ((r,b)::(t,c)::suffix) := pf.2.2.2.2.2
  have tf : TailFits (r+2) ((t,c)::suffix) := rf.2.2.2.2.2
  have ap : 0 < a := pf.2.2.2.2.1
  have bp : 0 < b := rf.2.2.2.2.1
  have cp : 0 < c := tf.2.2.2.2.1
  have repeated : LastRepeated tail := by
    simpa [tail,suffix] using (last_repeated_at_end ([(5,1),(p,a),(r,b),(t,c)]++zs) q j)
  have bound : number whole < 10^21 := by simpa [equality,base] using cap
  have abundance : 2*number whole < divisorSum whole :=
    numberFullAbundant valid (by simpa [equality,base] using abundant)
  have wholePrimitive : ∀ d∈(number whole).properDivisors,d.Deficient := by
    simpa [equality,base] using primitive
  let first : Coordinates := [(3,3),(5,1),(p,a)]
  let next : Coordinates := [(3,3),(5,1),(p,a),(r,b)]
  let afterFirst : Coordinates := (r,b)::(t,c)::suffix
  let afterNext : Coordinates := (t,c)::suffix
  let m := 135*p^a
  have meq : number first=m := by
    change 27*(5*(p^a*1)) = 135*p^a
    simp only [Nat.mul_one,← Nat.mul_assoc]
  have nextEq : number next=m*r^b := by
    change 27*(5*(p^a*(r^b*1))) = (135*p^a)*r^b
    simp only [Nat.mul_one,← Nat.mul_assoc]
  have lastPower := suffixGreaterOne (xs:=zs) (j:=j) qPrime (fun x hx => valid.1 x (by simp [hx]))
  have afterFirstBig : 1 < number afterFirst := by
    have positive : 0 < r^b*t^c := Nat.mul_pos (pow_pos rPrime.pos _) (pow_pos tPrime.pos _)
    simpa [afterFirst,number_cons,Nat.mul_assoc] using lastPower.trans_le (Nat.le_mul_of_pos_left _ positive)
  have afterNextBig : 1 < number afterNext := by
    simpa [afterNext,number_cons] using lastPower.trans_le (Nat.le_mul_of_pos_left _ (pow_pos tPrime.pos c))
  have firstDvd : 3^3*5^1*p ∣ number first := by
    change 3^3*5^1*p ∣ 3^3*(5^1*(p^a*1))
    rw [mul_one,← Nat.mul_assoc]
    exact mul_dvd_mul_left (3^3*5^1) (dvd_pow_self p ap.ne')
  have firstPos : 0 < number first := by simp [first,number,pow_pos pPrime.pos a]
  have intoTotal : number first ∣ number whole := by
    change number first ∣ number (first++afterFirst)
    rw [number_append]
    exact dvd_mul_right _ _
  have prefixSmall : 3^3*5^1*p < number whole := by
    have firstLe := Nat.le_of_dvd firstPos firstDvd
    change 3^3*5^1*p < number (first++afterFirst)
    rw [number_append]
    exact firstLe.trans_lt (lt_mul_of_one_lt_right firstPos afterFirstBig)
  have pLo : 11 ≤ p := firstPrime wholePrimitive pPrime pf.1 (firstDvd.trans intoTotal) prefixSmall
  have rLo : 13 ≤ r := by have := rf.1; omega
  have tLo : 15 ≤ t := by have := tf.1; omega
  have pr : p < r := by have := rf.1; omega
  have aDef := prefixDeficient (ys:=first) (xs:=afterFirst) valid afterFirstBig wholePrimitive
  have bDef := prefixDeficient (ys:=next) (xs:=afterNext) valid afterNextBig wholePrimitive
  have aGap := firstGap pPrime pLo ap
  change 90≤2*number first-divisorSum first at aGap
  have firstFloor : 135*11 ≤ number first := by
    rw [meq]
    exact Nat.mul_le_mul_left 135 (pLo.trans (Nat.le_self_pow ap.ne' p))
  have nextFloor : 135*11*13 ≤ number next := by
    rw [nextEq,← meq]
    exact Nat.mul_le_mul firstFloor (rLo.trans (Nat.le_self_pow bp.ne' r))
  have aRepeat : LastRepeated afterFirst := by
    exact last_repeated_at_end ([(r,b),(t,c)]++zs) q j
  have bRepeat : LastRepeated afterNext := by
    exact last_repeated_at_end ([(t,c)]++zs) q j
  have aBound : number first*number afterFirst<10^21 := by
    rw [← number_append]
    exact bound
  have bBound : number next*number afterNext<10^21 := by
    rw [← number_append]
    exact bound
  have aCount : afterFirst.length ≤ 10 := firstCount firstFloor (weaken (by omega : 13 ≤ p+2) rf) aRepeat aBound
  have bCount : afterNext.length ≤ 9 := secondCount nextFloor (weaken (by omega : 15 ≤ r+2) tf) bRepeat bBound
  have aFit : 9*r≤2*number first := adjacentFit (A:=first) (x:=(r,b)) (xs:=(t,c)::suffix) valid firstPos
    (aCount.trans_lt (by omega)) (by omega) aDef ((Nat.mul_le_mul_left 9 aCount).trans aGap) abundance
  have nextPos : 0 < number next := by simp [next,number,pow_pos pPrime.pos a,pow_pos rPrime.pos b]
  have bFit : 9*t≤2*number next := by
    by_cases large : 565000 ≤ number next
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
      have scale := (by decide : 9^3*10^21 ≤ 2^3*(565000:ℕ)^(3+1)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left large _))
      exact fit_of_cap_relaxed nextPos (by decide : 3 ≠ 0) small scale
    · have aGap' := secondGap pPrime rPrime pLo pHi pr ap bp (by omega : number next<565000) bDef
      change 90≤2*number next-divisorSum next at aGap' 
      exact adjacentFit (A:=next) (x:=(t,c)) (xs:=suffix) valid nextPos
        (bCount.trans_lt (by omega)) (by omega) bDef
        ((Nat.mul_le_mul_left 9 bCount).trans ((by decide : 9*9≤90).trans aGap')) abundance
  obtain ⟨starting,lower,three⟩ := firstDense pLo pHi ap
  have seedAtP : 135*p∣m := mul_dvd_mul_left _ (dvd_pow_self p ap.ne')
  have seedAtR : 135*p*r∣number next := by
    rw [nextEq]
    exact mul_dvd_mul seedAtP (dvd_pow_self r bp.ne')
  have nextIntoWhole : number next∣number whole := by
    change number next∣number (next++afterNext)
    rw [number_append]
    exact dvd_mul_right _ _
  have nextLess : 135*p*r < number whole := by
    change 135*p*r < number (next++afterNext)
    rw [number_append]
    exact (Nat.le_of_dvd nextPos seedAtR).trans_lt (lt_mul_of_one_lt_right nextPos afterNextBig)
  obtain ⟨afterEleven,afterThirteen⟩ := strongerSecond wholePrimitive pPrime rPrime pLo pr
    (seedAtR.trans nextIntoWhole) nextLess
  have part : 135*p*r*t∣m*r^b*t^c := by
    exact mul_dvd_mul (mul_dvd_mul seedAtP (dvd_pow_self r bp.ne')) (dvd_pow_self t cp.ne')
  have scale := thirdScale pPrime pLo rf.1 tf.1 afterEleven afterThirteen
  have mPos : 0 < m*r^b*t^c := by simp [m,pow_pos pPrime.pos a,pow_pos rPrime.pos b,pow_pos tPrime.pos c]
  have fullScale := scale.trans (Nat.le_of_dvd mPos part)
  have localValid : validFactors q zs := by
    intro x hx
    have all := (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp valid.2).2).2).2).2
    have lowerT := (List.pairwise_cons.mp all).1 x (by simp [hx])
    have upperQ := ((List.pairwise_append.mp (List.pairwise_cons.mp all).2).2.2) x hx (q,j+2) (by simp)
    have found : TailFits (t+2) suffix := tf.2.2.2.2.2
    have positive := exponentsPositive found x (by simp [suffix,hx])
    exact ⟨by omega,upperQ.le,positive⟩
  have final := addRest (q:=q) (j:=j) starting three rPrime.pos tPrime.pos
    (by simpa only [meq] using aFit) (by simpa only [nextEq] using bFit) fullScale localValid
    (by rw [product_eq_number]; exact cap)
  rw [product_eq_number] at final
  have seed : 135*p∣base := seedAtP.trans
    ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
  have basePos : 0 < base := by simp [base,pow_pos pPrime.pos a,pow_pos rPrime.pos b,pow_pos tPrime.pos c,positiveZ]
  have baseScale : 565000 ≤ base := fullScale.trans (Nat.le_mul_of_pos_right _ positiveZ)
  obtain ⟨L,lo,hi,centre⟩ := OddWeirdThreeFiveSingleFiveSeed.central_seeded (b:=base) oddB (by omega) final pPrime pLo pHi seed
  have b3 : 3∣base := ((by decide : 3∣135).trans (dvd_mul_right _ p)).trans seed
  have upper : L≤68 := by split_ifs at hi <;> omega
  exact ⟨L,lo,by omega,enoughProper baseScale b3 upper,centre⟩

end OddWeirdThreeFiveSingleFive

namespace OddWeirdThreeFiveResidues

open OddWeirdThreeFiveIntervals ArithmeticFunction Finset

private theorem dividesSigmaFromCoordinate {b p e d : ℕ} (b0 : b≠0) (pIn : p∈b.primeFactors)
    (valuation : b.factorization p=e) (localSum : d∣∑ i∈range (e+1),p^i) : d∣sigma 1 b := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1) b0]
  apply dvd_trans _ (Finset.dvd_prod_of_mem _ pIn)
  simpa only [mul_one,valuation] using localSum

private theorem excessDivisible {b q e d : ℕ} (coprime : b.Coprime q) (bDiv : d∣b) (sDiv : d∣sigma 1 b) :
    (d:ℤ) ∣ (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ) := by
  have wholeSum : d∣sigma 1 (b*q^e) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (coprime.pow_right _)]
    exact dvd_mul_of_dvd_left sDiv _
  have wholeNum : d∣b*q^e := bDiv.trans (dvd_mul_right _ _)
  have sigmaCast : (d:ℤ) ∣ (sigma 1 (b*q^e) : ℤ) := by exact_mod_cast wholeSum
  have numberCast : (d:ℤ) ∣ ((b*q^e:ℕ):ℤ) := by exact_mod_cast wholeNum
  exact dvd_sub sigmaCast (dvd_mul_of_dvd_right numberCast _)

theorem excessDivisibleFive {b q e : ℕ} (bPos : 0 < b) (valuation : b.factorization 3 = 3)
    (five : 5∣b) (coprime : b.Coprime q) :
    (5:ℤ) ∣ (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ) := by
  have three : 3∣b := (Nat.prime_three.dvd_iff_one_le_factorization bPos.ne').mpr (by omega)
  have threeIn : 3∈b.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,three,bPos.ne'⟩
  have localSum : 5∣∑ i∈range (3+1),3^i := by decide +kernel
  exact excessDivisible coprime five (dividesSigmaFromCoordinate bPos.ne' threeIn valuation localSum)

theorem excessDivisibleThree {b q e : ℕ} (bPos : 0 < b) (three : 3∣b) (valuation : b.factorization 5=1)
    (coprime : b.Coprime q) : (3:ℤ) ∣ (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ) := by
  have five : 5∣b := (Nat.prime_five.dvd_iff_one_le_factorization bPos.ne').mpr (by omega)
  have fiveIn : 5∈b.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_five,five,bPos.ne'⟩
  have localSum : 3∣∑ i∈range (1+1),5^i := by decide +kernel
  exact excessDivisible coprime three (dividesSigmaFromCoordinate bPos.ne' fiveIn valuation localSum)

private def fiveSquaredSeed : List ℕ := [1,3,5,9,15,25,27,45,75,135,225]

private theorem smallFiveMultiples {x : ℕ} (small : x<315) (five : 5∣x) :
    (subsetBits fiveSquaredSeed).testBit x = true := by
  have checked : ((List.range 315).all fun u => !(decide (5∣u)) || (subsetBits fiveSquaredSeed).testBit u) = true := by
    decide +kernel
  have row := List.all_eq_true.mp checked x (List.mem_range.mpr small)
  simpa [five] using row

theorem squareFiveContradiction {b q e : ℕ} (bPos : 0 < b) (valuation : b.factorization 3=3)
    (twoFive : 2 ≤ b.factorization 5) (coprime : b.Coprime q)
    (positive : 0 < (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ))
    (small : (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ) < 315)
    (noSubset : ¬ ∃ S⊆b.divisors,
      (∑ d∈S,(d:ℤ)) = (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ)) : False := by
  let E := (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ)
  have toNat : (E.toNat:ℤ) = E := Int.toNat_of_nonneg positive.le
  have size : E.toNat<315 := by omega
  have threePower := (Nat.prime_three.pow_dvd_iff_le_factorization bPos.ne').mpr valuation.ge
  have fivePower := (Nat.prime_five.pow_dvd_iff_le_factorization bPos.ne').mpr twoFive
  have five := (dvd_pow_self 5 (show (2:ℕ)≠0 by decide)).trans fivePower
  have divides : 5∣E.toNat := by
    exact_mod_cast (show (5:ℤ)∣(E.toNat:ℤ) by rw [toNat]; exact excessDivisibleFive bPos valuation five coprime)
  obtain ⟨S,sub,total⟩ := represented_of_testBit (by decide : fiveSquaredSeed.Nodup) (smallFiveMultiples size divides)
  have seedDivides : ∀ d ∈ fiveSquaredSeed, d∣3^3*5^2 := by decide +kernel
  have intoBase := (by decide : (3^3:ℕ).Coprime (5^2)).mul_dvd_of_dvd_of_dvd threePower fivePower
  refine noSubset ⟨S,?_,?_⟩
  · intro d mem
    exact Nat.mem_divisors.mpr ⟨(seedDivides d (List.mem_toFinset.mp (sub mem))).trans intoBase,bPos.ne'⟩
  · rw [← Nat.cast_sum,total,toNat]

private theorem excessDivisibleFifteen {b q e : ℕ} (bPos : 0 < b) (threeValue : b.factorization 3=3)
    (fiveValue : b.factorization 5=1) (coprime : b.Coprime q) :
    (15:ℤ) ∣ (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ) := by
  let E := (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ)
  have three : 3∣b := (Nat.prime_three.dvd_iff_one_le_factorization bPos.ne').mpr (by omega)
  have five : 5∣b := (Nat.prime_five.dvd_iff_one_le_factorization bPos.ne').mpr (by omega)
  have h3 : (3:ℤ)∣E := excessDivisibleThree bPos three fiveValue coprime
  have h5 : (5:ℤ)∣E := excessDivisibleFive bPos threeValue five coprime
  have co : IsCoprime (3:ℤ) 5 := ⟨2,-1,by decide⟩
  exact co.mul_dvd h3 h5

private def divisorsOf135 : List ℕ := [1,3,5,9,15,27,45,135]
private def smallSingleSeed (p : ℕ) : List ℕ := divisorsOf135 ++ divisorsOf135.map (p*·)

private theorem smallSingleSeedVerified {p : ℕ} (prime : p.Prime) (lower : 11 ≤ p) (upper : p≤29) :
    (smallSingleSeed p).Nodup ∧ ∀ u<315, 15∣u → (subsetBits (smallSingleSeed p)).testBit u = true := by
  have pListed : p∈[11,13,17,19,23,29] := by
    interval_cases p <;> first | decide | exact ((by decide : ¬ Nat.Prime _) prime).elim
  have check : ([11,13,17,19,23,29] : List ℕ).all (fun t => decide (smallSingleSeed t).Nodup &&
      (List.range 315).all fun u => !(decide (15∣u)) || (subsetBits (smallSingleSeed t)).testBit u) = true := by
    decide +kernel
  have row := List.all_eq_true.mp check p pListed
  simp only [Bool.and_eq_true,decide_eq_true_eq] at row
  refine ⟨row.1,?_⟩
  intro u bound divides
  have entry := List.all_eq_true.mp row.2 u (List.mem_range.mpr bound)
  simpa [divides] using entry

theorem smallSingleContradiction {b q e p : ℕ} (bPos : 0 < b) (threeValue : b.factorization 3=3)
    (fiveValue : b.factorization 5=1) (coprime : b.Coprime q) (prime : p.Prime)
    (pLo : 11 ≤ p) (pHi : p≤29) (seedDivides : 135*p∣b)
    (positive : 0 < (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ))
    (small : (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ) < 315)
    (noSubset : ¬ ∃ S⊆b.divisors,
      (∑ d∈S,(d:ℤ)) = (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ)) : False := by
  let E := (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ)
  have toNat : (E.toNat:ℤ)=E := Int.toNat_of_nonneg positive.le
  have bound : E.toNat<315 := by omega
  have fifteen : 15∣E.toNat := by
    exact_mod_cast (show (15:ℤ)∣(E.toNat:ℤ) by rw [toNat]; exact excessDivisibleFifteen bPos threeValue fiveValue coprime)
  obtain ⟨distinct,all⟩ := smallSingleSeedVerified prime pLo pHi
  obtain ⟨S,sub,total⟩ := represented_of_testBit distinct (all _ bound fifteen)
  have baseDivides : ∀ d ∈ divisorsOf135, d∣135 := by decide +kernel
  refine noSubset ⟨S,?_,?_⟩
  · intro d mem
    have member := List.mem_toFinset.mp (sub mem)
    unfold smallSingleSeed at member
    have one : d∣135*p := by
      rcases List.mem_append.mp member with left | right
      · exact (baseDivides d left).trans (dvd_mul_right _ _)
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp right
        simpa [Nat.mul_comm] using mul_dvd_mul_left p (baseDivides a ha)
    exact Nat.mem_divisors.mpr ⟨one.trans seedDivides,bPos.ne'⟩
  · rw [← Nat.cast_sum,total,toNat]

end OddWeirdThreeFiveResidues

namespace OddWeirdThreeFiveExtension

open OddWeirdThreeFiveIntervals OddWeirdThreeFiveCoordinates ArithmeticFunction Finset

private def sumProper (m : ℕ) : ℕ := ∑ d ∈ m.properDivisors,d

private def Robust (m L : ℕ) : Prop :=
  central m.properDivisors L ∧ 2*m ≤ 3*sumProper m

private theorem deltaSum (m p e : ℕ) (mp : m.Coprime p) :
    p^e*sumProper m ≤ sumProper (m*p^e) := by
  have sigma (m : ℕ) : ArithmeticFunction.sigma 1 m = sumProper m+m := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    rfl
  have relativelyPrime := mp.pow_right e
  have equality := (isMultiplicative_sigma (k:=1)).map_mul_of_coprime relativelyPrime
  rw [sigma (m*p^e),sigma m] at equality
  have bottom : p^e ≤ ArithmeticFunction.sigma 1 (p^e) := by
    by_cases zero : p^e=0
    · simp [zero]
    rw [sigma]
    omega
  have grows := Nat.mul_le_mul_left (sumProper m+m) bottom
  rw [← equality,Nat.add_mul] at grows
  rw [Nat.mul_comm (p^e)]
  omega

private theorem fitFromCap {m p k L : ℕ} (mPos : 0 < m) (kPos : k ≠ 0)
    (cap : m*p^k < 10^21) (fit : (9*L)^k*10^21 ≤ m*(5*m)^k) : 9*L*p ≤ 5*m := by
  by_contra! wide
  have powers := Nat.pow_lt_pow_left wide kPos
  have below := Nat.mul_lt_mul_of_pos_left powers mPos
  have bound : m*(9*L*p)^k ≤ (9*L)^k*10^21 := by
    rw [mul_pow,show m*((9*L)^k*p^k) = (9*L)^k*(m*p^k) by ac_rfl]
    exact Nat.mul_le_mul_left _ cap.le
  exact below.not_ge (bound.trans fit)

private theorem robustExtendAtWidth {m p e L : ℕ} (mPos : 0 < m) (prime : p.Prime) (pLo : 13 ≤ p)
    (coprime : m.Coprime p) (Lpos : 0 < L) (cover : Robust m L) (width : p*L+2*L ≤ sumProper m) :
    Robust (m*p^e) L := by
  have last : m+2*L ≤ p*sumProper m := by
    have edge : 4*sumProper m ≤ p*sumProper m := Nat.mul_le_mul_right _ (by omega)
    have abundantMargin := cover.2
    omega
  refine ⟨centralPrimePowers mPos prime coprime Lpos cover.1 width last e,?_⟩
  have lower := Nat.mul_le_mul_right (p^e) cover.2
  have bigger := Nat.mul_le_mul_left 3 (deltaSum m p e coprime)
  calc
    2*(m*p^e) ≤ (3*sumProper m)*p^e := by simpa only [Nat.mul_assoc] using lower
    _ = 3*(p^e*sumProper m) := by ac_rfl
    _ ≤ 3*sumProper (m*p^e) := bigger

private theorem robustExtend {m p e L : ℕ} (mPos : 0 < m) (prime : p.Prime) (pLo : 13 ≤ p)
    (coprime : m.Coprime p) (Lpos : 0 < L) (cover : Robust m L) (fits : 9*L*p ≤ 5*m) :
    Robust (m*p^e) L := by
  have enough : 3*(p*L+2*L) ≤ 2*m := by
    apply Nat.le_of_mul_le_mul_left (c:=5) _ (by decide)
    calc
      5*(3*(p*L+2*L)) = (15*p+30)*L := by ring
      _ ≤ (18*p)*L := Nat.mul_le_mul_right L (by omega)
      _ = 2*(9*L*p) := by ring
      _ ≤ 5*(2*m) := by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_le_mul_left 2 fits
  have width : p*L+2*L ≤ sumProper m := Nat.le_of_mul_le_mul_left (enough.trans cover.2) (by decide)
  exact robustExtendAtWidth mPos prime pLo coprime Lpos cover width

private def Scale (k m L : ℕ) : Prop := (9*L)^k*10^21 ≤ m*(5*m)^k

private theorem scale_mono {k m larger L : ℕ} (h : m ≤ larger) (scale : Scale k m L) :
    Scale k larger L := by
  exact scale.trans (Nat.mul_le_mul h (Nat.pow_le_pow_left (Nat.mul_le_mul_left 5 h) _))

private def Valid (m q : ℕ) (xs : Coordinates) : Prop := PrimeCoordinates xs ∧
  ∀ x ∈ xs, 13 ≤ x.1 ∧ x.1 ≤ q ∧ 0 < x.2 ∧ m.Coprime x.1

private theorem validAfter {m q p a : ℕ} {xs : Coordinates} (valid : Valid m q ((p,a)::xs)) :
    Valid (m*p^a) q xs := by
  have primes : ∀ x ∈ xs, x.1.Prime := fun x hx => valid.1.1 x (by simp [hx])
  have ⟨prior,ordered⟩ := List.pairwise_cons.mp valid.1.2
  refine ⟨⟨primes,ordered⟩,?_⟩
  intro x mem
  obtain ⟨minimum,upper,pos,coprime⟩ := valid.2 x (by simp [mem])
  have separate := Nat.coprime_pow_primes a 1 (valid.1.1 (p,a) (by simp))
    (primes x mem) (prior x mem).ne
  exact ⟨minimum,upper,pos,coprime.mul_left (by simpa only [pow_one] using separate)⟩

private theorem robustLater {m q e L : ℕ} {xs : Coordinates} (mPos : 0 < m) (Lpos : 0 < L) (qRepeat : 2 ≤ e)
    (valid : Valid m q xs) (cover : Robust m L) (scale : Scale 3 m L)
    (cap : m*number xs*q^e < 10^21) : Robust (m*number xs) L := by
  induction xs generalizing m with
  | nil => simpa [number] using cover
  | cons x xs ih =>
    rcases x with ⟨p,a⟩
    have prime := valid.1.1 (p,a) (by simp)
    obtain ⟨min,upper,pos,coprime⟩ := valid.2 (p,a) (by simp)
    have restPos := number_pos (validAfter valid).1.1
    have last : p^2 ≤ q^e := (Nat.pow_le_pow_left upper 2).trans (Nat.pow_le_pow_right (by omega) qRepeat)
    have size : p^3 ≤ number ((p,a)::xs)*q^e := by
      rw [number_cons,show p^3=p*p^2 by ring]
      exact Nat.mul_le_mul ((Nat.le_self_pow pos.ne' _).trans (Nat.le_mul_of_pos_right _ restPos)) last
    have small : m*p^3 < 10^21 := (Nat.mul_le_mul_left m size).trans_lt (by simpa [Nat.mul_assoc] using cap)
    have fits := fitFromCap mPos (by decide : 3 ≠ 0) small scale
    have new := robustExtend mPos prime min coprime Lpos cover fits (e:=a)
    have pa := pow_pos prime.pos a
    have middle := ih (Nat.mul_pos mPos pa) (validAfter valid) new
      (scale_mono (Nat.le_mul_of_pos_right m pa) scale) (by simpa [number_cons,Nat.mul_assoc] using cap)
    simpa [number_cons,Nat.mul_assoc] using middle

theorem robustInitial {m q e L r : ℕ} {xs : Coordinates} (mPos : 0 < m) (Lpos : 0 < L) (qRepeat : 2 ≤ e)
    (enough : 2 ≤ xs.length) (lower : ∀ x∈xs, r ≤ x.1) (valid : Valid m q xs) (cover : Robust m L)
    (startScale : Scale 4 m L) (afterScale : Scale 3 (m*r) L)
    (cap : m*number xs*q^e < 10^21) : Robust (m*number xs) L := by
  cases xs with
  | nil => simp at enough
  | cons x xs =>
    cases xs with
    | nil => simp at enough
    | cons y ys =>
      rcases x with ⟨p,a⟩
      rcases y with ⟨t,c⟩
      have prime := valid.1.1 (p,a) (by simp)
      obtain ⟨min,upper,pos,coprime⟩ := valid.2 (p,a) (by simp)
      obtain ⟨_,_,posT,_⟩ := valid.2 (t,c) (by simp)
      have order : p ≤ t := ((List.pairwise_cons.mp valid.1.2).1 (t,c) (by simp)).le
      have restPos : 0 < number ys := number_pos fun x hx => valid.1.1 x (by simp [hx])
      have last : p^2 ≤ q^e := (Nat.pow_le_pow_left upper 2).trans (Nat.pow_le_pow_right (by omega) qRepeat)
      have size : p^4 ≤ number ((p,a)::(t,c)::ys)*q^e := by
        rw [number_cons,number_cons,show p^4=p*(p*p^2) by ring]
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.le_self_pow pos.ne' p)
            ((order.trans (Nat.le_self_pow posT.ne' t)).trans (Nat.le_mul_of_pos_right _ restPos))) last
      have small : m*p^4 < 10^21 := (Nat.mul_le_mul_left m size).trans_lt (by simpa [Nat.mul_assoc] using cap)
      have fits := fitFromCap mPos (by decide : 4 ≠ 0) small startScale
      have new := robustExtend mPos prime min coprime Lpos cover fits (e:=a)
      have nextBound := Nat.mul_le_mul_left m ((lower (p,a) (by simp)).trans (Nat.le_self_pow pos.ne' p))
      have middle := robustLater (Nat.mul_pos mPos (pow_pos prime.pos a)) Lpos qRepeat (validAfter valid) new
        (scale_mono nextBound afterScale) (by simpa [number_cons,Nat.mul_assoc] using cap)
      simpa [number_cons,Nat.mul_assoc] using middle

theorem excessAtMargin {D : Finset ℕ} {L : ℕ} {E G : ℤ}
    (margin : 1 ≤ L) (cover : central D L)
    (size : (2*L+3)*(10*L+16) ≤ ∑ d∈D,d)
    (remaining : ∀ l g : ℤ, 1 ≤ l → 1 ≤ g →
      (2*g+1)*(2*l+8*g+8) ≤ ∑ d ∈ D, (d : ℤ) →
      (∀ y : ℤ, l ≤ y → y ≤ (∑ d ∈ D, (d : ℤ))-l → representedInt D y) →
      (∀ k : ℤ, 0 ≤ k → k < ∑ d ∈ D, (d : ℤ) → ∃ i, representedInt D i ∧ k-g < i ∧ i ≤ k) →
      E < l ∧ G < l) : E < L ∧ G < L := by
  have sizeInt : (2*((L:ℤ)+1)+1)*(2*(L:ℤ)+8*((L:ℤ)+1)+8) ≤ ∑ d∈D,(d:ℤ) := by
    rw [← Nat.cast_sum]
    have converted : (2*(L:ℤ)+3)*(10*(L:ℤ)+16) ≤ ((∑ d∈D,d : ℕ):ℤ) := by exact_mod_cast size
    convert converted using 1
    ring
  have width : 2*L ≤ ∑ d∈D,d := (show 2*L ≤ 10*L+16 by omega).trans
    ((Nat.le_mul_of_pos_left _ (by omega : 0<2*L+3)).trans size)
  exact remaining L ((L:ℤ)+1) (by exact_mod_cast margin) (by omega) sizeInt
    (fun _ lo hi => central_int cover lo hi) (fun _ lo hi => gap_int cover width lo hi)

end OddWeirdThreeFiveExtension

namespace OddWeirdThreeFiveSeeds

open Finset OddWeirdThreeFiveIntervals OddWeirdThreeFiveFloors

private def base (p r v a c : ℕ) : ℕ := 3^v*p^a*r^c

private def coordinateTuples (v a c : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (v+1)).product ((List.range (a+1)).product (List.range (c+1)))

private def coordinateValues (p r v a c : ℕ) : List ℕ :=
  (coordinateTuples v a c).map fun (i,j,k) => 3^i*p^j*r^k

private theorem coordinateValues_nodup {p r v a c : ℕ} (pPrime : p.Prime) (rPrime : r.Prime)
    (pLarge : 3 < p) (rLarge : p < r) : (coordinateValues p r v a c).Nodup := by
  have f (i j k : ℕ) : (3^i*p^j*r^k).factorization =
      Finsupp.single 3 i + Finsupp.single p j + Finsupp.single r k := by
    rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ pPrime.ne_zero))
      (pow_ne_zero _ rPrime.ne_zero),Nat.factorization_mul (pow_ne_zero _ (by decide))
      (pow_ne_zero _ pPrime.ne_zero),Nat.prime_three.factorization_pow,pPrime.factorization_pow,rPrime.factorization_pow]
  have injective : Function.Injective (fun t : ℕ × ℕ × ℕ => 3^t.1*p^t.2.1*r^t.2.2) := by
    rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ equal
    have h := congrArg Nat.factorization equal
    change (3^i*p^j*r^k).factorization = (3^i'*p^j'*r^k').factorization at h
    rw [f,f] at h
    have ip := congrArg (fun x : ℕ →₀ ℕ => x 3) h
    have jp := congrArg (fun x : ℕ →₀ ℕ => x p) h
    have kp := congrArg (fun x : ℕ →₀ ℕ => x r) h
    have p3 : p ≠ 3 := by omega
    have r3 : r ≠ 3 := by omega
    have rp : r ≠ p := by omega
    simp [p3,p3.symm,r3,r3.symm,rp,rp.symm] at ip jp kp
    exact Prod.ext ip (Prod.ext jp kp)
  exact ((List.nodup_range).product ((List.nodup_range).product List.nodup_range)).map injective

private def coordinateDivisors (p r v a c : ℕ) : Finset ℕ :=
  (coordinateValues p r v a c).toFinset.erase (base p r v a c)

private theorem coordinateDivisors_eq {p r v a c : ℕ} (pPrime : p.Prime) (rPrime : r.Prime) :
    coordinateDivisors p r v a c = (base p r v a c).properDivisors := by
  have pos : 0 < base p r v a c := Nat.mul_pos
    (Nat.mul_pos (pow_pos (by decide : 0 < 3) _) (pow_pos pPrime.pos _)) (pow_pos rPrime.pos _)
  ext d
  simp only [coordinateDivisors,coordinateValues,coordinateTuples,Finset.mem_erase,List.mem_toFinset,
    List.mem_map,Nat.mem_properDivisors]
  constructor
  · intro ⟨neq,⟨i,j,k⟩,present,equal⟩
    have outer := (List.mem_product (l₁:=List.range (v+1)) (l₂:=(List.range (a+1)).product (List.range (c+1)))).mp present
    have inner := (List.mem_product (l₁:=List.range (a+1)) (l₂:=List.range (c+1))).mp outer.2
    have hi := List.mem_range.mp outer.1
    have hj := List.mem_range.mp inner.1
    have hk := List.mem_range.mp inner.2
    rw [← equal] at neq ⊢
    have divides : 3^i*p^j*r^k ∣ base p r v a c :=
      mul_dvd_mul (mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))) (pow_dvd_pow _ (by omega))
    exact ⟨divides,lt_of_le_of_ne (Nat.le_of_dvd pos divides) neq⟩
  · intro ⟨divides,small⟩
    obtain ⟨m,z,hm,hz,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul divides
    obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hm
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hx
    obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow pPrime).mp hy
    obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow rPrime).mp hz
    exact ⟨small.ne,(i,j,k),by simp [show i < v+1 by omega,show j < a+1 by omega,show k < c+1 by omega],rfl⟩

private def rawRest (p r v a c : ℕ) (seed : List ℕ) : List ℕ :=
  (coordinateValues p r v a c).filter fun d => decide (d ≠ base p r v a c ∧ (243 < d ∨ d ∉ seed))

private def mergeFuel : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs++ys
  | _+1, [], ys => ys
  | _+1, x::xs, [] => x::xs
  | fuel+1, x::xs, y::ys =>
      if x ≤ y then x::mergeFuel fuel xs (y::ys) else y::mergeFuel fuel (x::xs) ys

private theorem mergeFuel_perm (fuel : ℕ) (xs ys : List ℕ) : List.Perm (mergeFuel fuel xs ys) (xs++ys) := by
  induction fuel generalizing xs ys with
  | zero => rfl
  | succ fuel ih =>
    cases xs with
    | nil => simp [mergeFuel]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeFuel]
      | cons y ys =>
        simp only [mergeFuel]
        split
        · exact List.Perm.cons x (ih xs (y::ys))
        · exact (List.Perm.cons y (ih (x::xs) ys)).trans List.perm_middle.symm

private def sortFuel : ℕ → List ℕ → List ℕ
  | 0, values => values
  | fuel+1, values =>
      if values.length ≤ 1 then values
      else
        let half := values.length/2
        mergeFuel values.length (sortFuel fuel (values.take half)) (sortFuel fuel (values.drop half))

private theorem sortFuel_perm (fuel : ℕ) (values : List ℕ) : List.Perm (sortFuel fuel values) values := by
  induction fuel generalizing values with
  | zero => rfl
  | succ fuel ih =>
    rw [sortFuel]
    split
    · rfl
    · exact (mergeFuel_perm _ _ _).trans (by
        simpa only [List.take_append_drop] using
          (ih (values.take (values.length/2))).append (ih (values.drop (values.length/2))))

private def rest (p r v a c : ℕ) (seed : List ℕ) : List ℕ :=
  sortFuel 13 (rawRest p r v a c seed)

private def fits : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | L, total, d::ds => decide (d+2*L ≤ total+1) && fits L (total+d) ds

private theorem fits_sound {L total : ℕ} {ds : List ℕ} (checked : fits L total ds = true) :
    appendFits L total ds := by
  induction ds generalizing total with
  | nil => trivial
  | cons d ds ih =>
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at checked
    exact ⟨checked.1, ih checked.2⟩

private def checkGiven (p r v a c L : ℕ) (seed : List ℕ) : Bool :=
  let tail := rest p r v a c seed
  fits L seed.sum tail &&
    decide (2*base p r v a c ≤ 3*(seed.sum+tail.sum))

private theorem checkGiven_sound {p r v a c L : ℕ} {seed : List ℕ}
    (pPrime : p.Prime) (rPrime : r.Prime) (pLarge : 3 < p) (rLarge : p < r) (distinct : seed.Nodup)
    (located : ∀ d ∈ seed, d≤243 ∧ d∈(base p r v a c).properDivisors)
    (centralSeed : centralBits seed L = true) (verified : checkGiven p r v a c L seed = true) :
    central (base p r v a c).properDivisors L ∧ 2*base p r v a c ≤ 3*(∑ d ∈ (base p r v a c).properDivisors,d) := by
  simp only [checkGiven,Bool.and_eq_true,decide_eq_true_eq] at verified
  let ds := coordinateDivisors p r v a c
  let tail := rest p r v a c seed
  let extra := ds.filter fun d => d ∉ seed.toFinset
  have all : ds = (base p r v a c).properDivisors := coordinateDivisors_eq pPrime rPrime
  have tailSet : tail.toFinset = extra := by
    ext d
    change d ∈ (sortFuel 13 (rawRest p r v a c seed)).toFinset ↔ d∈extra
    rw [List.mem_toFinset,(sortFuel_perm _ _).mem_iff]
    simp only [rawRest,extra,ds,List.mem_toFinset,
      List.mem_filter,decide_eq_true_eq,Finset.mem_filter,coordinateDivisors,Finset.mem_erase]
    by_cases inSeed : d∈seed
    · have small : ¬ 243 < d := by have := (located d inSeed).1; omega
      simp [inSeed,small]
    · simp [inSeed,and_comm]
  have seedInside : seed.toFinset ⊆ ds := by
    intro d mem
    rw [all]
    exact (located d (List.mem_toFinset.mp mem)).2
  have coverSet : seed.toFinset ∪ tail.toFinset = ds := by
    rw [tailSet]
    ext d
    constructor
    · intro h
      rcases Finset.mem_union.mp h with old | new
      · exact seedInside old
      · exact (Finset.mem_filter.mp new).1
    · intro mem
      by_cases existsAlready : d ∈ seed.toFinset
      · exact Finset.mem_union_left _ existsAlready
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem,existsAlready⟩)
  have tailNodup : tail.Nodup := (sortFuel_perm _ _).nodup_iff.mpr
    ((coordinateValues_nodup pPrime rPrime pLarge rLarge).filter _)
  have fresh : ∀ d ∈ tail, d ∉ seed.toFinset := by
    intro d mem
    have inExtra : d ∈ extra := tailSet ▸ List.mem_toFinset.mpr mem
    exact (Finset.mem_filter.mp inExtra).2
  have disjoint : Disjoint seed.toFinset tail.toFinset := Finset.disjoint_left.mpr fun d s t =>
    fresh d (List.mem_toFinset.mp t) s
  have seedSum : (∑ d ∈ seed.toFinset,d) = seed.sum := by
    simpa using List.sum_toFinset id distinct
  have covers := append_central (central_of_bits distinct centralSeed) tailNodup fresh
    (fits_sound (by simpa only [seedSum] using verified.1))
  rw [coverSet,all] at covers
  have sumAll := Finset.sum_union (f:=id) disjoint
  rw [coverSet,all,List.sum_toFinset _ tailNodup] at sumAll
  simp only [id_eq,seedSum] at sumAll
  exact ⟨covers,by simpa [sumAll] using verified.2⟩

private def checkExponents (p r L a : ℕ) (seed : List ℕ) : Bool :=
  (List.range 17).all fun c =>
    decide (10^21 ≤ base p r 8 (a+1) (c+1)*minimum (r+2) 3) ||
      checkGiven p r 8 (a+1) (c+1) L seed

private def checkBounded (p r L : ℕ) (seed : List ℕ) : Bool :=
  (List.range 17).all fun a => checkExponents p r L a seed

private theorem checkBounded_sound {p r L a c : ℕ} {seed : List ℕ}
    (pPrime : p.Prime) (rPrime : r.Prime) (pLarge : 3 < p) (rLarge : p < r)
    (distinct : seed.Nodup) (anchored : ∀ d∈seed, d≤243 ∧ d < base p r 8 1 1 ∧ d∣base p r 8 1 1)
    (centralSeed : centralBits seed L = true)
    (verified : checkBounded p r L seed = true)
    (aLo : 0 < a) (aHi : a ≤ 17) (cLo : 0 < c) (cHi : c ≤ 17)
    (size : base p r 8 a c*minimum (r+2) 3 < 10^21) :
    central (base p r 8 a c).properDivisors L ∧ 2*base p r 8 a c ≤ 3*(∑ d ∈ (base p r 8 a c).properDivisors,d) := by
  have seedDivides : base p r 8 1 1 ∣ base p r 8 a c :=
    mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow _ aLo)) (pow_dvd_pow _ cLo)
  have pos : 0 < base p r 8 a c := Nat.mul_pos
    (Nat.mul_pos (pow_pos (by decide : 0<3) _) (pow_pos pPrime.pos _)) (pow_pos rPrime.pos _)
  have located (d : ℕ) (mem : d∈seed) : d≤243 ∧ d∈(base p r 8 a c).properDivisors := by
    obtain ⟨small,proper,divides⟩ := anchored d mem
    exact ⟨small,Nat.mem_properDivisors.mpr ⟨divides.trans seedDivides,
      proper.trans_le (Nat.le_of_dvd pos seedDivides)⟩⟩
  obtain ⟨a0,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a by omega)
  obtain ⟨c0,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ c by omega)
  unfold checkBounded at verified
  have exp := List.all_eq_true.mp verified a0 (List.mem_range.mpr (by omega))
  unfold checkExponents at exp
  have case := List.all_eq_true.mp exp c0 (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,decide_eq_true_eq] at case
  have exactCase : checkGiven p r 8 (1+a0) (1+c0) L seed = true := by
    rcases case with tooLarge | good
    · have large : 10^21 ≤ base p r 8 (1+a0) (1+c0)*minimum (r+2) 3 := by
        simpa [Nat.add_comm] using tooLarge
      exact (size.not_ge large).elim
    · simpa [Nat.add_comm] using good
  exact checkGiven_sound pPrime rPrime pLarge rLarge distinct located centralSeed exactCase

private structure Seed where
  first : ℕ
  second : ℕ
  margin : ℕ
  divisors : List ℕ

private def Seed.anchor (seed : Seed) : Bool :=
  decide (seed.first.Prime ∧ seed.second.Prime ∧ 7 ≤ seed.first ∧ seed.first < seed.second ∧
    seed.divisors.Nodup ∧ 1 ≤ seed.margin ∧ seed.margin ≤ 147) &&
  (seed.divisors.all fun d => decide (d≤243 ∧ d < base seed.first seed.second 8 1 1 ∧ d∣base seed.first seed.second 8 1 1)) &&
  centralBits seed.divisors seed.margin

private def Seed.checkAt (seed : Seed) (a : ℕ) : Bool := checkExponents seed.first seed.second seed.margin a seed.divisors

private def Seed.check (seed : Seed) : Bool := seed.anchor && checkBounded seed.first seed.second seed.margin seed.divisors

theorem Seed.check_of_parts {seed : Seed} (anchor : seed.anchor = true)
    (remaining : ∀ a < 17, seed.checkAt a = true) : seed.check = true := by
  rw [Seed.check,Bool.and_eq_true]
  refine ⟨anchor,?_⟩
  unfold checkBounded
  apply List.all_eq_true.mpr
  intro a ha
  exact remaining a (List.mem_range.mp ha)

theorem Seed.centralAtEight {seed : Seed} {a c : ℕ} (check : seed.check = true)
    (aLo : 0 < a) (aHi : a ≤ 17) (cLo : 0 < c) (cHi : c ≤ 17)
    (size : base seed.first seed.second 8 a c*minimum (seed.second+2) 3 < 10^21) :
    central (base seed.first seed.second 8 a c).properDivisors seed.margin ∧
      2*base seed.first seed.second 8 a c ≤ 3*(∑ d ∈ (base seed.first seed.second 8 a c).properDivisors,d) := by
  simp only [Seed.check,Seed.anchor,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨⟨⟨pPrime,rPrime,pLarge,rLarge,distinct,_,_⟩,located⟩,bits⟩,closed⟩ := check
  have anchored d mem := decide_eq_true_eq.mp (List.all_eq_true.mp located d mem)
  exact checkBounded_sound pPrime rPrime (by omega) rLarge distinct anchored bits closed aLo aHi cLo cHi size

example : checkGiven 7 11 8 1 1 27 [1,3,7,9,11,21,27,33,63] = true := by
  decide +kernel

end OddWeirdThreeFiveSeeds

namespace OddWeirdThreeFiveIntervals

open Finset

private theorem appendFits_mono {L total larger : ℕ} {ds : List ℕ}
    (le : total ≤ larger) (fits : appendFits L total ds) : appendFits L larger ds := by
  induction ds generalizing total larger with
  | nil => trivial
  | cons d ds ih => exact ⟨by have := fits.1; omega, ih (Nat.add_le_add_right le d) fits.2⟩

private theorem appendFits_scale {L s total : ℕ} {ds : List ℕ}
    (margin : 0 < L) (positive : 0 < s) (fits : appendFits L total ds) :
    appendFits L (s*total) (ds.map (s*·)) := by
  induction ds generalizing total with
  | nil => trivial
  | cons d ds ih =>
    have width : d+(2*L-1) ≤ total := by have := fits.1; omega
    have scaled := Nat.mul_le_mul_left s width
    rw [Nat.mul_add] at scaled
    have spare : 2*L-1 ≤ s*(2*L-1) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (2*L-1) (show 1 ≤ s from positive)
    constructor
    · change s*d+2*L ≤ s*total+1
      omega
    · change appendFits L (s*total+s*d) (ds.map (s*·))
      rw [← Nat.mul_add]
      exact ih fits.2

private theorem scaledProper {m s : ℕ} (positive : 0 < s) :
    m.properDivisors.image (s*·) ⊆ (s*m).properDivisors := by
  intro d mem
  obtain ⟨z, proper, rfl⟩ := Finset.mem_image.mp mem
  obtain ⟨dvd, strict⟩ := Nat.mem_properDivisors.mp proper
  exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left s dvd, Nat.mul_lt_mul_of_pos_left strict positive⟩

private theorem properSum_scale_bound {m s : ℕ} (positive : 0 < s) :
    s*(∑ d ∈ m.properDivisors,d) ≤ ∑ d ∈ (s*m).properDivisors,d := by
  have image : ∑ d ∈ m.properDivisors.image (s*·), d = s*(∑ d ∈ m.properDivisors,d) := by
    rw [Finset.mul_sum,Finset.sum_image]
    intro a _ b _ eq
    exact Nat.eq_of_mul_eq_mul_left positive eq
  rw [← image]
  exact sum_le_sum_of_subset (scaledProper positive)

private theorem properDensity_mul {m s : ℕ} (positive : 0 < s)
    (enough : 2*m ≤ 3*(∑ d ∈ m.properDivisors,d)) :
    2*(s*m) ≤ 3*(∑ d ∈ (s*m).properDivisors,d) := by
  calc
    _ = s*(2*m) := by ac_rfl
    _ ≤ s*(3*(∑ d ∈ m.properDivisors,d)) := Nat.mul_le_mul_left s enough
    _ = 3*(s*(∑ d ∈ m.properDivisors,d)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left 3 (properSum_scale_bound positive)

private theorem appendFits_of_initial_bound {L total : ℕ} {ds : List ℕ}
    (bounds : ∀ d ∈ ds, d+2*L ≤ total+1) : appendFits L total ds := by
  induction ds generalizing total with
  | nil => trivial
  | cons d ds ih =>
    refine ⟨bounds d (by simp),ih ?_⟩
    intro x member
    have old := bounds x (by simp [member])
    omega

private theorem central_add_remaining {A D : Finset ℕ} {L : ℕ} (inside : A ⊆ D)
    (cover : central A L) (bounds : ∀ d∈D, d+2*L ≤ (∑ e∈A,e)+1) : central D L := by
  let rest := (D \ A).toList
  have remaining : rest.toFinset = D \ A := Finset.toList_toFinset _
  have fresh (d : ℕ) (member : d∈rest) : d∉A := by
    have lookup : d ∈ D \ A := remaining ▸ List.mem_toFinset.mpr member
    exact (Finset.mem_sdiff.mp lookup).2
  have fits := appendFits_of_initial_bound (ds:=rest) (L:=L) (total:=∑ e∈A,e) fun d member => by
    have lookup : d ∈ D \ A := remaining ▸ List.mem_toFinset.mpr member
    exact bounds d (Finset.mem_sdiff.mp lookup).1
  have result := append_central cover (Finset.nodup_toList _) fresh fits
  rw [remaining,Finset.union_sdiff_of_subset inside] at result
  exact result

private theorem twiceProper_le {d M : ℕ} (member : d∈M.properDivisors) : 2*d ≤ M := by
  obtain ⟨dvd,small⟩ := Nat.mem_properDivisors.mp member
  obtain ⟨k,eq⟩ := dvd
  have large : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all
  rw [eq,Nat.mul_comm 2 d]
  exact Nat.mul_le_mul_left d large

private theorem central_scaled_growth {m M s L : ℕ} {ds : List ℕ}
    (mDvd : m∣M) (mLe : m ≤ M) (sPos : 0 < s) (margin : 0 < L)
    (cover : central (s*m).properDivisors L) (nodup : ds.Nodup)
    (layer : ds.toFinset = M.properDivisors \ m.properDivisors)
    (firstFits : appendFits L (∑ e∈m.properDivisors,e) ds)
    (density : 2*M ≤ 3*(∑ d∈M.properDivisors,d)) (room : 12*L ≤ M) :
    central (s*M).properDivisors L := by
  let A := (s*m).properDivisors
  let next := ds.map (s*·)
  let enlarged := A ∪ next.toFinset
  have mapSet : next.toFinset = ds.toFinset.image (s*·) := by
    ext d
    simp only [next,List.mem_toFinset,List.mem_map,Finset.mem_image]
  have fresh (d : ℕ) (member : d∈next) : d∉A := by
    obtain ⟨x,present,rfl⟩ := List.mem_map.mp member
    have lookup : x ∈ M.properDivisors \ m.properDivisors := layer ▸ List.mem_toFinset.mpr present
    intro old
    obtain ⟨dvd,strict⟩ := Nat.mem_properDivisors.mp old
    exact (Finset.mem_sdiff.mp lookup).2 (Nat.mem_properDivisors.mpr
      ⟨Nat.dvd_of_mul_dvd_mul_left sPos dvd,Nat.lt_of_mul_lt_mul_left strict⟩)
  have newDistinct : next.Nodup := nodup.map fun _ _ h => Nat.eq_of_mul_eq_mul_left sPos h
  have propagated : central enlarged L := append_central cover newDistinct fresh
    (appendFits_mono (properSum_scale_bound sPos) (appendFits_scale margin sPos firstFits))
  have subOld : A ⊆ (s*M).properDivisors := by
    intro d member
    obtain ⟨dvd,strict⟩ := Nat.mem_properDivisors.mp member
    exact Nat.mem_properDivisors.mpr ⟨dvd.trans (mul_dvd_mul_left s mDvd),strict.trans_le (Nat.mul_le_mul_left s mLe)⟩
  have subNext : next.toFinset ⊆ (s*M).properDivisors := by
    rw [mapSet,layer]
    exact (Finset.image_subset_image Finset.sdiff_subset).trans (scaledProper sPos)
  have previousScaled : M.properDivisors.image (s*·) ⊆ enlarged := by
    intro d mem
    obtain ⟨x,prior,rfl⟩ := Finset.mem_image.mp mem
    by_cases old : x∈m.properDivisors
    · exact Finset.mem_union_left _ (scaledProper sPos (Finset.mem_image.mpr ⟨x,old,rfl⟩))
    · apply Finset.mem_union_right A
      rw [mapSet,layer]
      exact Finset.mem_image.mpr ⟨x,Finset.mem_sdiff.mpr ⟨prior,old⟩,rfl⟩
  have scaleSum : ∑ d∈M.properDivisors.image (s*·),d = s*(∑ d∈M.properDivisors,d) := by
    rw [Finset.mul_sum,Finset.sum_image]
    intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left sPos h
  have oldEnough : s*(∑ d∈M.properDivisors,d) ≤ ∑ d∈enlarged,d :=
    scaleSum ▸ sum_le_sum_of_subset previousScaled
  have large : 2*(s*M) ≤ 3*(∑ d∈enlarged,d) := by
    calc
      _ = s*(2*M) := by ac_rfl
      _ ≤ s*(3*(∑ d∈M.properDivisors,d)) := Nat.mul_le_mul_left s density
      _ = 3*(s*(∑ d∈M.properDivisors,d)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left 3 oldEnough
  have moreRoom : 12*L ≤ s*M := room.trans
    (by simpa only [one_mul] using Nat.mul_le_mul_right M (show 1 ≤ s from sPos))
  apply central_add_remaining (Finset.union_subset subOld subNext) propagated
  intro d member
  change d+2*L ≤ (∑ e∈enlarged,e)+1
  have half := twiceProper_le member
  omega

private theorem central_power_of_first_lift {w p L : ℕ} {ds : List ℕ}
    (wPos : 0 < w) (prime : p.Prime) (coprime : w.Coprime p) (margin : 0 < L)
    (initial : central (w*p).properDivisors L) (nodup : ds.Nodup)
    (newDivisors : ds.toFinset = insert (w*p) (w.properDivisors.image (p^2*·)))
    (firstFits : appendFits L (∑ e ∈ (w*p).properDivisors,e) ds) (k : ℕ) :
    central (w*p^(k+1)).properDivisors L := by
  induction k with
  | zero => simpa using initial
  | succ k ih =>
    let s := p^k
    let D := (w*p^(k+1)).properDivisors
    let next := ds.map (s*·)
    have sPos : 0 < s := pow_pos prime.pos _
    have one : s*(w*p)=w*p^(k+1) := by simp [s,pow_succ,Nat.mul_left_comm]
    have two : s*p^2=p^(k+2) := (pow_add p k 2).symm
    have nextSet : next.toFinset = insert (w*p^(k+1)) (w.properDivisors.image (p^(k+2)*·)) := by
      have mapped : next.toFinset = ds.toFinset.image (s*·) := by
        ext d
        simp only [next,List.mem_toFinset,List.mem_map,Finset.mem_image]
      have linear : ((s*·) ∘ (p^2*·)) = (p^(k+2)*·) := by
        funext x
        change s*(p^2*x) = p^(k+2)*x
        rw [← Nat.mul_assoc,two]
      rw [mapped,newDivisors,Finset.image_insert,one,Finset.image_image,linear]
    have fresh : ∀ d ∈ next, d ∉ D := by
      intro d listed old
      have member := List.mem_toFinset.mpr listed
      rw [nextSet,Finset.mem_insert] at member
      rcases member with rfl | other
      · exact (Nat.lt_irrefl _) (Nat.mem_properDivisors.mp old).2
      · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp other
        exact newPowerNotDivides prime coprime (k+1)
          ((dvd_mul_right _ z).trans (Nat.mem_properDivisors.mp old).1)
    have numbered : next.Nodup := nodup.map fun _ _ eq => Nat.eq_of_mul_eq_mul_left sPos eq
    have floor : s*(∑ e ∈ (w*p).properDivisors,e) ≤ ∑ e ∈ D,e := by
      simpa only [D,one] using properSum_scale_bound (m:=w*p) sPos
    have enlarged := append_central ih numbered fresh (appendFits_mono floor (appendFits_scale margin sPos firstFits))
    rw [nextSet,Finset.union_insert,← newProperDivisors wPos prime] at enlarged
    exact enlarged

end OddWeirdThreeFiveIntervals

namespace OddWeirdThreeFiveSeeds

open OddWeirdThreeFiveIntervals OddWeirdThreeFiveCoordinates ArithmeticFunction Finset

private def liftTail (w q : ℕ) (proper : List ℕ) : List ℕ :=
  sortFuel 13 (w*q :: proper.map (q^2*·))

private theorem liftTail_cert {w q : ℕ} {proper : List ℕ}
    (prime : q.Prime) (coprime : w.Coprime q)
    (properSet : proper.toFinset = w.properDivisors) (nodup : proper.Nodup) :
    (liftTail w q proper).toFinset = insert (w*q) (w.properDivisors.image (q^2*·)) ∧
      (liftTail w q proper).Nodup := by
  have perm := sortFuel_perm 13 (w*q :: proper.map (q^2*·))
  have expPos : 0 < q^2 := pow_pos prime.pos _
  have lowerMap : (proper.map (q^2*·)).toFinset = w.properDivisors.image (q^2*·) := by
    rw [← properSet]
    ext d
    simp only [List.mem_toFinset,List.mem_map,Finset.mem_image]
  constructor
  · rw [← lowerMap,← List.toFinset_cons]
    ext d
    simpa only [List.mem_toFinset,liftTail] using perm.mem_iff (a:=d)
  · apply perm.nodup_iff.mpr
    refine List.nodup_cons.mpr ⟨?_,nodup.map fun _ _ eq => Nat.eq_of_mul_eq_mul_left expPos eq⟩
    intro listed
    obtain ⟨d,_,eq⟩ := List.mem_map.mp listed
    have divides : q^2 ∣ w*q := eq ▸ dvd_mul_right (q^2) d
    exact newPowerNotDivides prime coprime 1 (by simpa only [pow_one] using divides)

private theorem liftWithCoordinates {w q L k : ℕ} {proper : List ℕ}
    (wPos : 0 < w) (prime : q.Prime) (coprime : w.Coprime q) (margin : 0 < L)
    (properSet : proper.toFinset = w.properDivisors) (nodup : proper.Nodup)
    (firstCover : central (w*q).properDivisors L)
    (firstWidth : appendFits L (∑ e ∈ (w*q).properDivisors,e) (liftTail w q proper)) :
    central (w*q^(k+1)).properDivisors L := by
  obtain ⟨exactSet,separate⟩ := liftTail_cert prime coprime properSet nodup
  exact central_power_of_first_lift wPos prime coprime margin firstCover separate exactSet
    firstWidth k

private def pairProper (p r v a c : ℕ) : List ℕ :=
  (coordinateValues p r v a c).filter fun d => decide (d ≠ base p r v a c)

private theorem pairProper_cert {p r v a c : ℕ}
    (pPrime : p.Prime) (rPrime : r.Prime) (pLo : 3 < p) (order : p < r) :
    (pairProper p r v a c).toFinset = (base p r v a c).properDivisors ∧
      (pairProper p r v a c).Nodup := by
  refine ⟨?_, (coordinateValues_nodup pPrime rPrime pLo order).filter _⟩
  rw [← coordinateDivisors_eq pPrime rPrime]
  ext d
  simp [pairProper,coordinateDivisors,and_comm]

private def firstLiftCheck (p r v a c q L : ℕ) : Bool :=
  let w := base p r v a c
  let s := powerSum 3 v * powerSum p a * powerSum r c
  fits L (s*(q+1)-w*q) (liftTail w q (pairProper p r v a c))

private theorem pairSigma {p r v a c : ℕ} (pPrime : p.Prime) (rPrime : r.Prime)
    (pLo : 3 < p) (order : p < r) :
    sigma 1 (base p r v a c) = powerSum 3 v * powerSum p a * powerSum r c := by
  let coords : Coordinates := [(3,v),(p,a),(r,c)]
  have pairwise : PrimeCoordinates coords := by
    refine ⟨?_,?_⟩
    · intro x member
      simp only [coords,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl
      · exact Nat.prime_three
      · exact pPrime
      · exact rPrime
    · simp [coords,pLo,pLo.trans order,order]
  have eq : number coords = base p r v a c := by simp [coords,number,base,Nat.mul_assoc]
  calc
    _ = divisorSum coords := by rw [divisorSum_eq pairwise,eq,sigma_one_apply]
    _ = _ := by simp [coords,divisorSum,Nat.mul_assoc]

private theorem firstLiftFits {p r v a c q L : ℕ}
    (pPrime : p.Prime) (rPrime : r.Prime) (pLo : 3 < p) (order : p < r)
    (prime : q.Prime) (coprime : (base p r v a c).Coprime q) (checked : firstLiftCheck p r v a c q L = true) :
    appendFits L (∑ e ∈ (base p r v a c*q).properDivisors,e) (liftTail (base p r v a c) q (pairProper p r v a c)) := by
  let w := base p r v a c
  let s := powerSum 3 v * powerSum p a * powerSum r c
  have qSum : sigma 1 q = q+1 := by
    simpa only [pow_one] using (show sigma 1 (q^1) = q+1 by
      rw [sigma_one_apply_prime_pow prime]
      simp [Finset.sum_range_succ, Nat.add_comm])
  have product : sigma 1 (w*q) = s*(q+1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime coprime,qSum,pairSigma pPrime rPrime pLo order]
  have total : (∑ e ∈ (w*q).properDivisors,e) = s*(q+1)-w*q := by
    rw [← product,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  change fits L (s*(q+1)-w*q) (liftTail w q (pairProper p r v a c)) = true at checked
  rw [← total] at checked
  exact fits_sound checked

private theorem firstLiftCheck_sound {p r v a c q L k : ℕ}
    (pPrime : p.Prime) (rPrime : r.Prime) (pLo : 3 < p) (order : p < r)
    (prime : q.Prime) (coprime : (base p r v a c).Coprime q) (margin : 0 < L)
    (cover : central (base p r v a c*q).properDivisors L) (checked : firstLiftCheck p r v a c q L = true) :
    central (base p r v a c*q^(k+1)).properDivisors L := by
  have wPos : 0 < base p r v a c := by simp [base,pow_pos pPrime.pos a,pow_pos rPrime.pos c]
  obtain ⟨equal,nodup⟩ := pairProper_cert pPrime rPrime pLo order (v:=v) (a:=a) (c:=c)
  exact liftWithCoordinates wPos prime coprime margin equal nodup cover
    (firstLiftFits pPrime rPrime pLo order prime coprime checked)

private theorem pairCoprime {p r q v a c : ℕ} (pPrime : p.Prime) (rPrime : r.Prime) (qPrime : q.Prime)
    (qLo : 3 < q) (neP : p ≠ q) (neR : r ≠ q) : (base p r v a c).Coprime q := by
  have three := Nat.coprime_pow_primes v 1 Nat.prime_three qPrime qLo.ne
  have first := Nat.coprime_pow_primes a 1 pPrime qPrime neP
  have second := Nat.coprime_pow_primes c 1 rPrime qPrime neR
  simpa only [base,pow_one] using (three.mul_left first).mul_left second

private theorem liftScaledFromInitial {w0 w q L k : ℕ} {proper : List ℕ}
    (w0Pos : 0 < w0) (wPos : 0 < w) (divides : w0∣w) (prime : q.Prime) (coprime : w0.Coprime q)
    (margin : 0 < L) (room : 12*L ≤ w0*q^2)
    (properSet : proper.toFinset = w0.properDivisors) (nodup : proper.Nodup)
    (initial : central (w*q).properDivisors L)
    (density : 2*(w0*q) ≤ 3*(∑ d∈(w0*q).properDivisors,d))
    (firstFits : appendFits L (∑ e∈(w0*q).properDivisors,e) (liftTail w0 q proper)) :
    central (w*q^(k+1)).properDivisors L := by
  obtain ⟨_,newDistinct⟩ := liftTail_cert prime coprime properSet nodup
  let baseDivisors := (w0*q).properDivisors
  let larger := (w0*q^2).properDivisors
  let added := (liftTail w0 q proper).toFinset
  have addedEq : added = insert (w0*q) (w0.properDivisors.image (q^2*·)) :=
    (liftTail_cert prime coprime properSet nodup).1
  have union : baseDivisors ∪ added = larger := by
    rw [addedEq,Finset.union_insert]
    simpa only [baseDivisors,larger,pow_one] using (newProperDivisors w0Pos prime 1).symm
  have fresh (x : ℕ) (member : x∈added) : x∉baseDivisors := by
    rw [addedEq,Finset.mem_insert] at member
    rcases member with rfl | other
    · exact fun old => (Nat.lt_irrefl _) (Nat.mem_properDivisors.mp old).2
    · obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp other
      intro old
      apply newPowerNotDivides prime coprime 1
      simpa only [pow_one] using (dvd_mul_right (q^2) d).trans (Nat.mem_properDivisors.mp old).1
  have layer : added = larger \ baseDivisors := by
    rw [← union]
    ext d
    simp only [Finset.mem_sdiff,Finset.mem_union]
    exact ⟨fun h => ⟨Or.inr h,fresh d h⟩,fun h => h.1.resolve_left h.2⟩
  have mDvd : w0*q ∣ w0*q^2 := by
    simpa only [pow_one] using mul_dvd_mul_left w0 (pow_dvd_pow q (show 1 ≤ 2 by decide))
  have mLe := Nat.le_of_dvd (Nat.mul_pos w0Pos (pow_pos prime.pos _)) mDvd
  have bigEq : q*(w0*q)=w0*q^2 := by rw [pow_two]; ac_rfl
  have largeDensity : 2*(w0*q^2) ≤ 3*(∑ d∈larger,d) := by
    simpa only [larger,bigEq] using properDensity_mul prime.pos density
  obtain ⟨b,wEq⟩ := divides
  have bPos : 0 < b := Nat.pos_of_mul_pos_left (wEq ▸ wPos)
  induction k with
  | zero => simpa using initial
  | succ k ih =>
    have scalePos : 0 < b*q^k := Nat.mul_pos bPos (pow_pos prime.pos _)
    have smallEq : (b*q^k)*(w0*q)=w*q^(k+1) := by rw [wEq,pow_succ]; ac_rfl
    have largeEq : (b*q^k)*(w0*q^2)=w*q^(k+2) := by rw [wEq,pow_add]; ac_rfl
    have earlier : central ((b*q^k)*(w0*q)).properDivisors L := by simpa only [smallEq] using ih
    have result := central_scaled_growth mDvd mLe scalePos margin earlier newDistinct layer firstFits largeDensity room
    simpa only [largeEq] using result

private theorem firstLiftCheck_scale {p r v a c q L w k : ℕ}
    (pPrime : p.Prime) (rPrime : r.Prime) (pLo : 3 < p) (order : p < r)
    (prime : q.Prime) (coprime : (base p r v a c).Coprime q) (margin : 0 < L)
    (wPos : 0 < w) (divides : base p r v a c ∣ w) (room : 12*L ≤ base p r v a c*q^2)
    (cover : central (w*q).properDivisors L)
    (density : 2*(base p r v a c*q) ≤ 3*(∑ d∈(base p r v a c*q).properDivisors,d))
    (checked : firstLiftCheck p r v a c q L = true) : central (w*q^(k+1)).properDivisors L := by
  have w0Pos : 0 < base p r v a c := by simp [base,pow_pos pPrime.pos a,pow_pos rPrime.pos c]
  obtain ⟨equal,nodup⟩ := pairProper_cert pPrime rPrime pLo order (v:=v) (a:=a) (c:=c)
  exact liftScaledFromInitial w0Pos wPos divides prime coprime margin room equal nodup cover density
    (firstLiftFits pPrime rPrime pLo order prime coprime checked)

private theorem preserveOrLift {p r v a c q L e : ℕ}
    (pPrime : p.Prime) (rPrime : r.Prime) (pLo : 3 < p) (order : p < r)
    (prime : q.Prime) (qLo : 3 < q) (neP : p ≠ q) (neR : r ≠ q)
    (margin : 0 < L) (positive : 0 < e)
    (cover : central (base p r v a c*q).properDivisors L)
    (checked : 1 < e → firstLiftCheck p r v a c q L = true) :
    central (base p r v a c*q^e).properDivisors L := by
  by_cases large : 1 < e
  · have step := firstLiftCheck_sound pPrime rPrime pLo order prime
      (pairCoprime pPrime rPrime prime qLo neP neR) margin cover (checked large) (k:=e-1)
    simpa only [show e-1+1=e by omega] using step
  · simpa only [show e=1 by omega,pow_one] using cover

private theorem tripleCenterWithFirstLifts {v p r t a c d L : ℕ}
    (pPrime : p.Prime) (rPrime : r.Prime) (tPrime : t.Prime)
    (pLo : 3 < p) (orderPR : p < r) (orderRT : r < t)
    (aPos : 0 < a) (cPos : 0 < c) (dPos : 0 < d) (margin : 0 < L)
    (cover : central (3^v*p*r*t).properDivisors L)
    (pStep : 1 < a → firstLiftCheck r t v 1 1 p L = true)
    (rStep : 1 < c → firstLiftCheck p t v a 1 r L = true)
    (tStep : 1 < d → firstLiftCheck p r v a c t L = true) :
    central (3^v*p^a*r^c*t^d).properDivisors L := by
  have rLo := pLo.trans orderPR
  have orderPT := orderPR.trans orderRT
  have tLo := rLo.trans orderRT
  have eqP : base r t v 1 1*p = 3^v*p*r*t := by simp only [base,pow_one]; ac_rfl
  have eqR : base p t v a 1*r = base r t v 1 1*p^a := by simp only [base,pow_one]; ac_rfl
  have eqT : base p r v a c*t = base p t v a 1*r^c := by simp only [base,pow_one]; ac_rfl
  have first := preserveOrLift rPrime tPrime rLo orderRT pPrime pLo orderPR.ne.symm orderPT.ne.symm
    margin aPos (by simpa only [eqP] using cover) pStep
  have second := preserveOrLift pPrime tPrime pLo orderPT rPrime rLo orderPR.ne orderRT.ne.symm
    margin cPos (by simpa only [eqR] using first) rStep
  have third := preserveOrLift pPrime rPrime pLo orderPR tPrime tLo orderPT.ne orderRT.ne
    margin dPos (by simpa only [eqT] using second) tStep
  exact third

private theorem tripleCenterWithScaledLifts {v p r t a c d L : ℕ}
    (pPrime : p.Prime) (rPrime : r.Prime) (tPrime : t.Prime)
    (pLo : 3 < p) (orderPR : p < r) (orderRT : r < t)
    (aPos : 0 < a) (cPos : 0 < c) (dPos : 0 < d) (margin : 0 < L)
    (cover : central (3^v*p*r*t).properDivisors L)
    (density : 2*(3^v*p*r*t) ≤ 3*(∑ e∈(3^v*p*r*t).properDivisors,e))
    (room : 12*L ≤ 3^v*p*r*t)
    (pStep : firstLiftCheck r t v 1 1 p L = true)
    (rStep : firstLiftCheck p t v 1 1 r L = true)
    (tStep : firstLiftCheck p r v 1 1 t L = true) :
    central (3^v*p^a*r^c*t^d).properDivisors L := by
  let m := 3^v*p*r*t
  have roomAt {w0 q : ℕ} (same : w0*q=m) (positive : 0 < q) : 12*L ≤ w0*q^2 := by
    rw [pow_two,← Nat.mul_assoc,same]
    exact room.trans (Nat.le_mul_of_pos_right _ positive)
  have rLo := pLo.trans orderPR
  have orderPT := orderPR.trans orderRT
  have tLo := rLo.trans orderRT
  have eqP : base r t v 1 1*p = m := by simp only [base,pow_one,m]; ac_rfl
  have eqR : base p t v 1 1*r = m := by simp only [base,pow_one,m]; ac_rfl
  have eqT : base p r v 1 1*t = m := by simp only [base,pow_one,m]
  have copP := pairCoprime rPrime tPrime pPrime pLo orderPR.ne.symm orderPT.ne.symm (v:=v) (a:=1) (c:=1)
  have copR := pairCoprime pPrime tPrime rPrime rLo orderPR.ne orderRT.ne.symm (v:=v) (a:=1) (c:=1)
  have copT := pairCoprime pPrime rPrime tPrime tLo orderPT.ne orderRT.ne (v:=v) (a:=1) (c:=1)
  have first := firstLiftCheck_scale rPrime tPrime rLo orderRT pPrime copP margin
    (w:=base r t v 1 1) (by simp [base,rPrime.pos,tPrime.pos]) (dvd_refl _)
    (roomAt eqP pPrime.pos) (by simpa only [eqP] using cover) (by simpa only [eqP] using density)
    pStep (k:=a-1)
  rw [show a-1+1=a by omega] at first
  have eqRactual : base p t v a 1*r = base r t v 1 1*p^a := by simp only [base,pow_one]; ac_rfl
  have divR : base p t v 1 1 ∣ base p t v a 1 :=
    mul_dvd_mul_right (mul_dvd_mul_left _ (pow_dvd_pow p aPos)) _
  have second := firstLiftCheck_scale pPrime tPrime pLo orderPT rPrime copR margin
    (w:=base p t v a 1) (by simp [base,pow_pos pPrime.pos a,tPrime.pos]) divR
    (roomAt eqR rPrime.pos) (by simpa only [eqRactual] using first) (by simpa only [eqR] using density)
    rStep (k:=c-1)
  rw [show c-1+1=c by omega] at second
  have eqTactual : base p r v a c*t = base p t v a 1*r^c := by simp only [base,pow_one]; ac_rfl
  have divT : base p r v 1 1 ∣ base p r v a c :=
    mul_dvd_mul (mul_dvd_mul_left _ (pow_dvd_pow p aPos)) (pow_dvd_pow r cPos)
  have third := firstLiftCheck_scale pPrime rPrime pLo orderPR tPrime copT margin
    (w:=base p r v a c) (by simp [base,pow_pos pPrime.pos a,pow_pos rPrime.pos c]) divT
    (roomAt eqT tPrime.pos) (by simpa only [eqTactual] using second) (by simpa only [eqT] using density)
    tStep (k:=d-1)
  simpa only [show d-1+1=d by omega,base] using third

end OddWeirdThreeFiveSeeds

namespace OddWeirdThreeFiveLargePrime

open OddWeirdThreeFiveCoordinates OddWeirdThreeFiveFloors

private theorem afterFiveImpossible {r : ℕ} (lo : 4 ≤ r) (hi : r≤12) :
    ¬ possible 135 61 r (16/9) := by interval_cases r <;> decide +kernel

private theorem afterFirstImpossible {r : ℕ} (lo : 3 ≤ r) (hi : r≤11) :
    ¬ possible (135*31) 71 r ((16/9)*(31/30)) := by interval_cases r <;> decide +kernel

private theorem afterSecondImpossible {r : ℕ} (lo : 2 ≤ r) (hi : r≤10) :
    ¬ possible (135*31*37) 97 r ((16/9)*(31/30)*(37/36)) := by interval_cases r <;> decide +kernel

private theorem twoAfterSecondImpossible :
    ¬ possible (135*31*37) 41 2 ((16/9)*(31/30)*(37/36)) := by decide +kernel

private theorem firstIndex (p a : ℕ) :
    ((divisorSum [(3,3),(5,1),(p,a)]:ℕ):ℚ)/number [(3,3),(5,1),(p,a)] = (16/9)*index p a := by
  rw [← coordinate_index_eq]
  have three : index 3 3 = (40/27:ℚ) := by norm_num [index,powerSum]
  have five : index 5 1 = (6/5:ℚ) := by norm_num [index,powerSum]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,three,five]
  ring

private theorem secondIndex (p a r c : ℕ) :
    ((divisorSum [(3,3),(5,1),(p,a),(r,c)]:ℕ):ℚ)/number [(3,3),(5,1),(p,a),(r,c)] =
      (16/9)*index p a*index r c := by
  rw [← coordinate_index_eq]
  have three : index 3 3 = (40/27:ℚ) := by norm_num [index,powerSum]
  have five : index 5 1 = (6/5:ℚ) := by norm_num [index,powerSum]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,three,five]
  ring

private theorem firstBound {p a : ℕ} {xs : Coordinates}
    (count : 4≤((p,a)::xs).length) (limit : ((p,a)::xs).length≤12)
    (fit : TailFits 7 ((p,a)::xs)) (repeatTail : LastRepeated ((p,a)::xs))
    (bound : 135*number ((p,a)::xs)<10^21)
    (abundant : 2*(135*number ((p,a)::xs))<240*divisorSum ((p,a)::xs)) : p<61 := by
  by_contra! h
  exact afterFiveImpossible count limit (feasible (m:=135) (s:=240) (by decide) (by decide)
    (show (240:ℚ)/135≤16/9 by norm_num) (show TailFits 61 ((p,a)::xs) from ⟨h,fit.2⟩)
    repeatTail bound abundant)

private theorem secondBound {p a r c : ℕ} {xs : Coordinates} (pPrime : p.Prime) (pLo : 31 ≤ p) (aPos : 0 < a)
    (count : 3≤((r,c)::xs).length) (limit : ((r,c)::xs).length≤11)
    (fit : TailFits (p+2) ((r,c)::xs)) (repeatTail : LastRepeated ((r,c)::xs))
    (bound : number ([(3,3),(5,1),(p,a)]++(r,c)::xs)<10^21)
    (abundant : 2*number ([(3,3),(5,1),(p,a)]++(r,c)::xs)<divisorSum ([(3,3),(5,1),(p,a)]++(r,c)::xs)) : r<71 := by
  by_contra! h
  rw [number_append] at bound abundant
  rw [divisorSum_append] at abundant
  have pLower := pLo.trans (Nat.le_self_pow aPos.ne' p)
  have floor : 135*31 ≤ number [(3,3),(5,1),(p,a)] := by
    change 135*31 ≤ 27*(5*(p^a*1))
    simp only [Nat.mul_one,← Nat.mul_assoc]
    exact Nat.mul_le_mul_left 135 pLower
  have capIndex := (index_le_limitingIndex (p:=p) (e:=a) pPrime.one_lt).trans
    (limitingIndex_antitone (by decide : 1<31) pLo)
  have ratio : ((divisorSum [(3,3),(5,1),(p,a)]:ℕ):ℚ)/number [(3,3),(5,1),(p,a)] ≤ (16/9)*(31/30) := by
    rw [firstIndex]
    have limiting : limitingIndex 31 = (31/30:ℚ) := by norm_num [limitingIndex]
    rw [limiting] at capIndex
    exact mul_le_mul_of_nonneg_left capIndex (by norm_num)
  obtain ⟨cap,rich⟩ := feasible (by omega) (by decide) ratio
    (show TailFits 71 ((r,c)::xs) by exact ⟨h,fit.2⟩) repeatTail bound abundant
  exact afterFirstImpossible count limit ⟨(Nat.mul_le_mul_right _ floor).trans_lt cap,rich⟩

private theorem thirdBounds {p a r c t d : ℕ} {xs : Coordinates}
    (pPrime : p.Prime) (rPrime : r.Prime) (pLo : 31 ≤ p) (rLo : 37 ≤ r) (aPos : 0 < a) (cPos : 0 < c)
    (count : 2≤((t,d)::xs).length) (limit : ((t,d)::xs).length≤10)
    (fit : TailFits (r+2) ((t,d)::xs)) (repeatTail : LastRepeated ((t,d)::xs))
    (bound : number ([(3,3),(5,1),(p,a),(r,c)]++(t,d)::xs)<10^21)
    (abundant : 2*number ([(3,3),(5,1),(p,a),(r,c)]++(t,d)::xs)<divisorSum ([(3,3),(5,1),(p,a),(r,c)]++(t,d)::xs)) :
    t<97 ∧ 3≤((t,d)::xs).length ∧
      possible (135*p*r) t ((t,d)::xs).length ((16/9)*limitingIndex p*limitingIndex r) := by
  rw [number_append] at bound abundant
  rw [divisorSum_append] at abundant
  let pre : Coordinates := [(3,3),(5,1),(p,a),(r,c)]
  have floor : 135*p*r ≤ number pre := by
    change 135*p*r ≤ 27*(5*(p^a*(r^c*1)))
    simp only [Nat.mul_one,← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 135 (Nat.le_self_pow aPos.ne' p)) (Nat.le_self_pow cPos.ne' r)
  have smallFloor : 135*31*37 ≤ number pre :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 135 pLo) rLo).trans floor
  have pos : 0 < number pre := by omega
  have pIndex := index_le_limitingIndex (p:=p) (e:=a) pPrime.one_lt
  have rIndex := index_le_limitingIndex (p:=r) (e:=c) rPrime.one_lt
  have indexLimit : ((divisorSum pre):ℚ)/number pre ≤ (16/9)*limitingIndex p*limitingIndex r := by
    rw [secondIndex]
    exact mul_le_mul (mul_le_mul_of_nonneg_left pIndex (by norm_num)) rIndex
      (index_nonneg _ _) (mul_nonneg (by norm_num) (limitingIndex_nonneg pPrime.one_lt))
  have pRatio := limitingIndex_antitone (by decide : 1<31) pLo
  have rRatio := limitingIndex_antitone (by decide : 1<37) rLo
  norm_num [limitingIndex] at pRatio rRatio
  have ratio : ((divisorSum pre):ℚ)/number pre ≤ (16/9)*(31/30)*(37/36) :=
    indexLimit.trans (mul_le_mul (mul_le_mul_of_nonneg_left pRatio (by norm_num)) rRatio
      (limitingIndex_nonneg rPrime.one_lt) (by norm_num))
  have t41 : 41 ≤ t := by
    have tPrime := fit.2.2.1
    have low : 39 ≤ t := by have near : r+2 ≤ t := fit.1; omega
    by_contra! h
    interval_cases t <;> exact ((by decide : ¬ Nat.Prime _) tPrime).elim
  have tHi : t<97 := by
    by_contra! h
    obtain ⟨cap,rich⟩ := feasible pos (by decide) ratio (show TailFits 97 ((t,d)::xs) from ⟨h,fit.2⟩)
      repeatTail bound abundant
    exact afterSecondImpossible count limit ⟨(Nat.mul_le_mul_right _ smallFloor).trans_lt cap,rich⟩
  have enough : 3≤((t,d)::xs).length := by
    by_contra! h
    have two : ((t,d)::xs).length=2 := by omega
    obtain ⟨cap,rich⟩ := feasible pos (by decide) ratio (show TailFits 41 ((t,d)::xs) from ⟨t41,fit.2⟩)
      repeatTail bound abundant
    apply twoAfterSecondImpossible
    rw [two] at cap rich
    exact ⟨(Nat.mul_le_mul_right _ smallFloor).trans_lt cap,rich⟩
  obtain ⟨cap,rich⟩ := feasible pos (by omega : 1 < t) indexLimit
    (show TailFits t ((t,d)::xs) from ⟨le_rfl,fit.2⟩) repeatTail bound abundant
  exact ⟨tHi,enough,(Nat.mul_le_mul_right _ floor).trans_lt cap,rich⟩

end OddWeirdThreeFiveLargePrime

namespace OddWeirdThreeFiveLargePrime

open OddWeirdThreeFiveSeeds OddWeirdThreeFiveIntervals OddWeirdThreeFiveExtension OddWeirdThreeFiveFloors Finset

private instance (k m L : ℕ) : Decidable (Scale k m L) :=
  inferInstanceAs (Decidable ((9*L)^k*10^21 ≤ m*(5*m)^k))

private def initialBase (p r a c : ℕ) : ℕ := 5 * (3^3*p^a*r^c)

private def allValues (p r a c : ℕ) : List ℕ :=
  let noFive := coordinateValues p r 3 a c
  noFive ++ noFive.map (5*·)

private theorem mem_without_five {p r a c d : ℕ} (pPrime : p.Prime) (rPrime : r.Prime) :
    d∈coordinateValues p r 3 a c ↔ d∣3^3*p^a*r^c := by
  let m := base p r 3 a c
  have pos : 0 < m := by
    unfold m base
    exact Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos pPrime.pos _)) (pow_pos rPrime.pos _)
  have eq := coordinateDivisors_eq (a:=a) (c:=c) (v:=3) pPrime rPrime
  change _ ↔ d∣m
  by_cases same : d=m
  · subst d
    constructor
    · exact fun _ => dvd_refl _
    · intro _
      exact List.mem_map.mpr ⟨(3,a,c),by simp [coordinateTuples],rfl⟩
  · constructor
    · intro mem
      have proper : d∈coordinateDivisors p r 3 a c :=
        Finset.mem_erase.mpr ⟨same,List.mem_toFinset.mpr mem⟩
      rw [eq] at proper
      exact (Nat.mem_properDivisors.mp proper).1
    · intro dvd
      have proper : d∈m.properDivisors := Nat.mem_properDivisors.mpr
        ⟨dvd,lt_of_le_of_ne (Nat.le_of_dvd pos dvd) same⟩
      have atCoord : d∈coordinateDivisors p r 3 a c := eq.symm ▸ proper
      exact List.mem_toFinset.mp (Finset.mem_erase.mp atCoord).2

private theorem allValues_mem {p r a c d : ℕ} (pPrime : p.Prime) (rPrime : r.Prime) :
    d∈allValues p r a c ↔ d∣initialBase p r a c := by
  constructor
  · intro mem
    rcases List.mem_append.mp mem with unscaled | scaled
    · exact ((mem_without_five pPrime rPrime).mp unscaled).trans (dvd_mul_left _ _)
    · obtain ⟨k,inside,rfl⟩ := List.mem_map.mp scaled
      exact mul_dvd_mul_left 5 ((mem_without_five pPrime rPrime).mp inside)
  · intro dvd
    obtain ⟨k,l,dk,dl,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul dvd
    have which := (Nat.dvd_prime Nat.prime_five).mp dk
    rcases which with rfl | rfl
    · simpa only [one_mul,allValues] using
        List.mem_append_left ((coordinateValues p r 3 a c).map (5*·)) ((mem_without_five pPrime rPrime).mpr dl)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨l,(mem_without_five pPrime rPrime).mpr dl,rfl⟩)

private theorem allValues_nodup {p r a c : ℕ} (pPrime : p.Prime) (rPrime : r.Prime) (pLo : 5 < p) (before : p < r) :
    (allValues p r a c).Nodup := by
  have clear := coordinateValues_nodup (a:=a) (c:=c) (v:=3) pPrime rPrime (by omega) before
  have injective : Function.Injective (fun d : ℕ => 5*d) := by
    intro x y eq
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<5) eq
  refine clear.append (clear.map injective) ?_
  apply List.disjoint_left.mpr
  intro d beforeScale afterScale
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp afterScale
  have dvd := (dvd_mul_right 5 k).trans ((mem_without_five pPrime rPrime).mp beforeScale)
  have cp : (5:ℕ).Coprime (p^a) := by
    simpa only [pow_one] using Nat.coprime_pow_primes 1 a Nat.prime_five pPrime (by omega)
  have cr : (5:ℕ).Coprime (r^c) := by
    simpa only [pow_one] using Nat.coprime_pow_primes 1 c Nat.prime_five rPrime (by omega)
  have co := ((by decide : (5:ℕ).Coprime (3^3)).mul_right cp).mul_right cr
  exact (Nat.prime_five.coprime_iff_not_dvd.mp co) dvd

private def properTail (m : ℕ) (values seed : List ℕ) : List ℕ :=
  sortFuel 13 (values.filter fun d => decide (d≠m ∧ d∉seed))

private def checkGiven (p r a c L : ℕ) (seed : List ℕ) : Bool :=
  let m := initialBase p r a c
  let tail := properTail m (allValues p r a c) seed
  fits L seed.sum tail && decide (2*m ≤ 3*(seed.sum+tail.sum))

private theorem checkGiven_sound {p r a c L : ℕ} {seed : List ℕ}
    (pPrime : p.Prime) (rPrime : r.Prime) (pLo : 5 < p) (before : p < r)
    (distinct : seed.Nodup) (located : ∀ d ∈ seed, d∈(initialBase p r a c).properDivisors)
    (centralSeed : centralBits seed L = true) (verified : checkGiven p r a c L seed = true) :
    Robust (initialBase p r a c) L := by
  simp only [checkGiven,Bool.and_eq_true,decide_eq_true_eq] at verified
  let m := initialBase p r a c
  let tail := properTail m (allValues p r a c) seed
  let extra := m.properDivisors.filter (fun d => d∉seed.toFinset)
  have pos : 0 < m := by simp [m,initialBase,pow_pos pPrime.pos a,pow_pos rPrime.pos c]
  have tailSet : tail.toFinset = extra := by
    ext d
    rw [List.mem_toFinset]
    change d∈sortFuel 13 ((allValues p r a c).filter fun k => decide (k≠m ∧ k∉seed)) ↔ d∈extra
    rw [(sortFuel_perm _ _).mem_iff]
    simp only [extra,Finset.mem_filter,List.mem_filter,decide_eq_true_eq,List.mem_toFinset,
      Nat.mem_properDivisors,allValues_mem pPrime rPrime,m]
    constructor
    · exact fun ⟨dvd,neq,notSeed⟩ => ⟨⟨dvd,lt_of_le_of_ne (Nat.le_of_dvd pos dvd) neq⟩,notSeed⟩
    · exact fun ⟨⟨dvd,lt⟩,notSeed⟩ => ⟨dvd,lt.ne,notSeed⟩
  have seedInside : seed.toFinset ⊆ m.properDivisors := fun d hd => located d (List.mem_toFinset.mp hd)
  have coverSet : seed.toFinset ∪ tail.toFinset = m.properDivisors := by
    rw [tailSet]
    ext d
    constructor
    · intro h
      rcases Finset.mem_union.mp h with old | new
      · exact seedInside old
      · exact (Finset.mem_filter.mp new).1
    · intro hb
      by_cases existsAlready : d∈seed.toFinset
      · exact Finset.mem_union_left _ existsAlready
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb,existsAlready⟩)
  have tailNodup : tail.Nodup := (sortFuel_perm _ _).nodup_iff.mpr ((allValues_nodup pPrime rPrime pLo before).filter _)
  have fresh : ∀ d∈tail, d∉seed.toFinset := by
    intro d mem
    have out : d∈extra := tailSet ▸ List.mem_toFinset.mpr mem
    exact (Finset.mem_filter.mp out).2
  have disjoint : Disjoint seed.toFinset tail.toFinset := Finset.disjoint_left.mpr fun d s t =>
    fresh d (List.mem_toFinset.mp t) s
  have seedSum : (∑ d∈seed.toFinset,d) = seed.sum := by simpa using List.sum_toFinset id distinct
  have covers := append_central (central_of_bits distinct centralSeed) tailNodup fresh
    (fits_sound (by simpa only [seedSum] using verified.1))
  rw [coverSet] at covers
  have sumAll := Finset.sum_union (f:=id) disjoint
  rw [coverSet,List.sum_toFinset _ tailNodup] at sumAll
  simp only [id_eq,seedSum] at sumAll
  refine ⟨covers,?_⟩
  change 2*m ≤ 3*(∑ d∈m.properDivisors,d)
  rw [sumAll]
  simpa only [List.map_id_fun',id_eq] using verified.2

private structure Row where
  first : ℕ
  second : ℕ
  nextPrimes : List ℕ
  margin : ℕ
  seed : List ℕ

private def Row.anchors (row : Row) : Bool :=
  decide (row.first.Prime ∧ row.second.Prime ∧ 31 ≤ row.first ∧ row.first < row.second ∧
    row.seed.Nodup ∧ 1 ≤ row.margin ∧ row.margin≤162) &&
  (row.seed.all fun d => decide (d∣initialBase row.first row.second 1 1 ∧ d < initialBase row.first row.second 1 1)) &&
  centralBits row.seed row.margin

private def Row.baseCheck (row : Row) : Bool :=
  checkGiven row.first row.second 1 1 row.margin row.seed

private def Row.lifts (row : Row) : Bool :=
  firstLiftCheck row.first row.second 3 1 1 5 row.margin &&
  firstLiftCheck 5 row.second 3 1 1 row.first row.margin &&
  firstLiftCheck 5 row.first 3 1 1 row.second row.margin

private def Row.steps (row : Row) : Bool := row.nextPrimes.all fun t =>
  let m := initialBase row.first row.second 1 1
  decide (9*row.margin*t≤5*m ∧ Scale 3 (m*t) row.margin ∧
    3*((2*row.margin+3)*(10*row.margin+16))≤2*m*t)

private def Row.residueDivisors (row : Row) (t : ℕ) : List ℕ :=
  let baseDivisors := allValues row.first row.second 1 1
  (baseDivisors ++ baseDivisors.map (t*·)).filter (fun d => decide (d<315))

private def Row.residues (row : Row) : Bool := row.nextPrimes.all fun t =>
  let ds := row.residueDivisors t
  decide ds.Nodup && (List.range 21).all (fun k => (subsetBits ds).testBit (15*k))

private theorem Row.residueSubset {row : Row} {t b E : ℕ} (pPrime : row.first.Prime) (rPrime : row.second.Prime)
    (verified : row.residues = true) (next : t∈row.nextPrimes) (seed : initialBase row.first row.second 1 1*t∣b)
    (bPos : 0 < b) (small : E<315) (fifteen : 15∣E) : ∃ S⊆b.divisors,∑ d∈S,d=E := by
  obtain ⟨k,rfl⟩ := fifteen
  have kBound : k<21 := by omega
  unfold Row.residues at verified
  have data := List.all_eq_true.mp verified t next
  simp only [Bool.and_eq_true,decide_eq_true_eq] at data
  have hit := List.all_eq_true.mp data.2 k (List.mem_range.mpr kBound)
  obtain ⟨S,sub,total⟩ := represented_of_testBit data.1 hit
  refine ⟨S,?_,total⟩
  intro d mem
  have remembered := List.mem_toFinset.mp (sub mem)
  unfold Row.residueDivisors at remembered
  have inBase : d∣initialBase row.first row.second 1 1*t := by
    rcases List.mem_append.mp (List.mem_filter.mp remembered).1 with alone | scaled
    · exact ((allValues_mem pPrime rPrime).mp alone).trans (dvd_mul_right _ _)
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp scaled
      simpa only [Nat.mul_comm] using mul_dvd_mul_left t ((allValues_mem pPrime rPrime).mp ha)
  exact Nat.mem_divisors.mpr ⟨inBase.trans seed,bPos.ne'⟩

private theorem base_le {p r a c a' c' : ℕ} (pPos : 0 < p) (rPos : 0 < r) (ha : a ≤ a') (hc : c ≤ c') :
    initialBase p r a c ≤ initialBase p r a' c' :=
  Nat.mul_le_mul_left 5 (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pPos ha))
    (Nat.pow_le_pow_right rPos hc))

private theorem Row.prove {row : Row} {a c t : ℕ}
    (anchors : row.anchors = true) (check : row.baseCheck = true ∧ row.lifts = true) (steps : row.steps = true)
    (aLo : 0 < a) (cLo : 0 < c) (tIn : t∈row.nextPrimes) :
    let m := initialBase row.first row.second a c
    1 ≤ row.margin ∧ row.margin≤162 ∧ Robust m row.margin ∧ 9*row.margin*t≤5*m ∧
      Scale 3 (m*t) row.margin ∧ 3*((2*row.margin+3)*(10*row.margin+16))≤2*m*t := by
  simp only [Row.anchors,Bool.and_eq_true,decide_eq_true_eq] at anchors
  obtain ⟨⟨⟨pPrime,rPrime,pLo,order,distinct,LLo,LHi⟩,seedOk⟩,bits⟩ := anchors
  let m0 := initialBase row.first row.second 1 1
  let m := initialBase row.first row.second a c
  have f : m0 ≤ m := base_le pPrime.pos rPrime.pos aLo cLo
  have mDiv : m0∣m := mul_dvd_mul_left _ (mul_dvd_mul
    (mul_dvd_mul_left _ (pow_dvd_pow _ aLo)) (pow_dvd_pow _ cLo))
  have located (d : ℕ) (member : d∈row.seed) : d∈m0.properDivisors :=
    Nat.mem_properDivisors.mpr (decide_eq_true_eq.mp (List.all_eq_true.mp seedOk d member))
  have initial : Robust m0 row.margin :=
    checkGiven_sound pPrime rPrime (by omega) order distinct located bits check.1
  have headEq : 3^3*5*row.first*row.second = m0 := by
    simp only [m0,initialBase,pow_one]
    ac_rfl
  have finalEq : 3^3*5^1*row.first^a*row.second^c = m := by
    simp only [m,initialBase,pow_one]
    ac_rfl
  have room : 12*row.margin ≤ 3^3*5*row.first*row.second := by
    calc
      _ ≤ 12*162 := Nat.mul_le_mul_left 12 LHi
      _ ≤ 135*31*31 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left 135 pLo) (pLo.trans order.le)
  have lifts := check.2
  simp only [Row.lifts,Bool.and_eq_true] at lifts
  obtain ⟨⟨fiveLift,firstLift⟩,secondLift⟩ := lifts
  have centered := tripleCenterWithScaledLifts (v:=3) Nat.prime_five pPrime rPrime (by decide : 3<5)
    (by omega : 5 < row.first) order (by decide : 0<1) aLo cLo (by omega : 0 < row.margin)
    (by simpa only [headEq] using initial.1) (by simpa only [headEq,sumProper] using initial.2)
    room fiveLift firstLift secondLift
  have stillDense : 2*m ≤ 3*sumProper m := by
    obtain ⟨scale,eq⟩ := mDiv
    have mPos : 0 < m := Nat.mul_pos (by decide : 0<5)
      (Nat.mul_pos (Nat.mul_pos (by decide : 0<3^3) (pow_pos pPrime.pos a)) (pow_pos rPrime.pos c))
    have scalePos : 0 < scale := Nat.pos_of_ne_zero fun zero => by simp [eq,zero] at mPos
    simpa only [eq,Nat.mul_comm,sumProper] using properDensity_mul (m:=m0) scalePos initial.2
  have result : Robust m row.margin := ⟨by simpa only [finalEq] using centered,stillDense⟩
  unfold Row.steps at steps
  obtain ⟨fit,scale,enough⟩ := decide_eq_true_eq.mp (List.all_eq_true.mp steps t tIn)
  have mt := Nat.mul_le_mul_right t f
  exact ⟨LLo,LHi,result,fit.trans (Nat.mul_le_mul_left 5 f),scale_mono mt scale,
    enough.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 mt)⟩

end OddWeirdThreeFiveLargePrime

namespace OddWeirdThreeFiveLargePrime

open OddWeirdThreeFiveFloors OddWeirdThreeFiveCoordinates Finset

private def row31_37 : Row := ⟨31,37,[41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],27,[1, 3, 5, 9, 15, 27, 31, 37]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row31_37_verified : row31_37.anchors = true ∧
    (row31_37.baseCheck = true ∧ row31_37.lifts = true) ∧ row31_37.steps = true ∧ row31_37.residues = true := by
  exact ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

private def row31_41 : Row := ⟨31,41,[43, 47, 53, 59, 61, 67, 71, 73, 79, 83],39,[1, 3, 5, 9, 15, 27, 31, 41]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row31_41_verified : row31_41.anchors = true ∧
    (row31_41.baseCheck = true ∧ row31_41.lifts = true) ∧ row31_41.steps = true ∧ row31_41.residues = true := by
  exact ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

private def row31_43 : Row := ⟨31,43,[47, 53, 59, 61, 67, 71, 73, 79, 83],39,[1, 3, 5, 9, 15, 27, 31, 43, 45]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row31_43_verified : row31_43.anchors = true ∧
    (row31_43.baseCheck = true ∧ row31_43.lifts = true) ∧ row31_43.steps = true ∧ row31_43.residues = true := by
  exact ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

private def row31_47 : Row := ⟨31,47,[53, 59, 61, 67, 71, 73, 79],39,[1, 3, 5, 9, 15, 27, 31, 45]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row31_47_verified : row31_47.anchors = true ∧
    (row31_47.baseCheck = true ∧ row31_47.lifts = true) ∧ row31_47.steps = true ∧ row31_47.residues = true := by
  exact ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

private def row31_53 : Row := ⟨31,53,[59, 61, 67, 71, 73, 79],39,[1, 3, 5, 9, 15, 27, 31, 45]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row31_53_verified : row31_53.anchors = true ∧
    (row31_53.baseCheck = true ∧ row31_53.lifts = true) ∧ row31_53.steps = true ∧ row31_53.residues = true := by
  exact ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

private def row31_59 : Row := ⟨31,59,[61, 67, 71, 73],39,[1, 3, 5, 9, 15, 27, 31, 45]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row31_59_verified : row31_59.anchors = true ∧
    (row31_59.baseCheck = true ∧ row31_59.lifts = true) ∧ row31_59.steps = true ∧ row31_59.residues = true := by
  exact ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

private def row31_61 : Row := ⟨31,61,[67, 71, 73],39,[1, 3, 5, 9, 15, 27, 31, 45, 61]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row31_61_verified : row31_61.anchors = true ∧
    (row31_61.baseCheck = true ∧ row31_61.lifts = true) ∧ row31_61.steps = true ∧ row31_61.residues = true := by
  exact ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

private def row31_67 : Row := ⟨31,67,[71, 73],39,[1, 3, 5, 9, 15, 27, 31, 45, 67]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row31_67_verified : row31_67.anchors = true ∧
    (row31_67.baseCheck = true ∧ row31_67.lifts = true) ∧ row31_67.steps = true ∧ row31_67.residues = true := by
  exact ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

private def row37_41 : Row := ⟨37,41,[43, 47, 53, 59, 61, 67, 71, 73, 79],35,[1, 3, 5, 9, 15, 27, 37, 41, 45]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row37_41_verified : row37_41.anchors = true ∧
    (row37_41.baseCheck = true ∧ row37_41.lifts = true) ∧ row37_41.steps = true ∧ row37_41.residues = true := by
  exact ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

private def row37_43 : Row := ⟨37,43,[47, 53, 59, 61, 67, 71, 73],35,[1, 3, 5, 9, 15, 27, 37, 43]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row37_43_verified : row37_43.anchors = true ∧
    (row37_43.baseCheck = true ∧ row37_43.lifts = true) ∧ row37_43.steps = true ∧ row37_43.residues = true := by
  exact ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

private def row37_47 : Row := ⟨37,47,[53, 59, 61, 67, 71, 73],35,[1, 3, 5, 9, 15, 27, 37, 45, 47]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row37_47_verified : row37_47.anchors = true ∧
    (row37_47.baseCheck = true ∧ row37_47.lifts = true) ∧ row37_47.steps = true ∧ row37_47.residues = true := by
  exact ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

private def row37_53 : Row := ⟨37,53,[59, 61, 67, 71],35,[1, 3, 5, 9, 15, 27, 37, 45, 53]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row37_53_verified : row37_53.anchors = true ∧
    (row37_53.baseCheck = true ∧ row37_53.lifts = true) ∧ row37_53.steps = true ∧ row37_53.residues = true := by
  exact ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

private def row37_59 : Row := ⟨37,59,[61, 67, 71],35,[1, 3, 5, 9, 15, 27, 37, 45, 59]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row37_59_verified : row37_59.anchors = true ∧
    (row37_59.baseCheck = true ∧ row37_59.lifts = true) ∧ row37_59.steps = true ∧ row37_59.residues = true := by
  exact ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

private def row37_61 : Row := ⟨37,61,[67, 71],35,[1, 3, 5, 9, 15, 27, 37, 45, 61]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row37_61_verified : row37_61.anchors = true ∧
    (row37_61.baseCheck = true ∧ row37_61.lifts = true) ∧ row37_61.steps = true ∧ row37_61.residues = true := by
  exact ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

private def row41_43 : Row := ⟨41,43,[47, 53, 59, 61, 67, 71, 73],39,[1, 3, 5, 9, 15, 27, 41, 43, 45, 123]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row41_43_verified : row41_43.anchors = true ∧
    (row41_43.baseCheck = true ∧ row41_43.lifts = true) ∧ row41_43.steps = true ∧ row41_43.residues = true := by
  exact ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

private def row41_47 : Row := ⟨41,47,[53, 59, 61, 67, 71],39,[1, 3, 5, 9, 15, 27, 41, 45, 47, 123]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row41_47_verified : row41_47.anchors = true ∧
    (row41_47.baseCheck = true ∧ row41_47.lifts = true) ∧ row41_47.steps = true ∧ row41_47.residues = true := by
  exact ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

private def row41_53 : Row := ⟨41,53,[59, 61, 67, 71],162,[1, 3, 5, 9, 15, 27, 41, 45, 53, 123, 135, 159]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row41_53_verified : row41_53.anchors = true ∧
    (row41_53.baseCheck = true ∧ row41_53.lifts = true) ∧ row41_53.steps = true ∧ row41_53.residues = true := by
  exact ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

private def row41_59 : Row := ⟨41,59,[61, 67, 71],39,[1, 3, 5, 9, 15, 27, 41, 45, 59]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row41_59_verified : row41_59.anchors = true ∧
    (row41_59.baseCheck = true ∧ row41_59.lifts = true) ∧ row41_59.steps = true ∧ row41_59.residues = true := by
  exact ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

private def row41_61 : Row := ⟨41,61,[67],39,[1, 3, 5, 9, 15, 27, 41, 45, 61]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row41_61_verified : row41_61.anchors = true ∧
    (row41_61.baseCheck = true ∧ row41_61.lifts = true) ∧ row41_61.steps = true ∧ row41_61.residues = true := by
  exact ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

private def row43_47 : Row := ⟨43,47,[53, 59, 61, 67, 71],39,[1, 3, 5, 9, 15, 27, 43, 45, 47, 129]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row43_47_verified : row43_47.anchors = true ∧
    (row43_47.baseCheck = true ∧ row43_47.lifts = true) ∧ row43_47.steps = true ∧ row43_47.residues = true := by
  exact ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

private def row43_53 : Row := ⟨43,53,[59, 61, 67, 71],39,[1, 3, 5, 9, 15, 27, 43, 45, 53, 129, 135]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row43_53_verified : row43_53.anchors = true ∧
    (row43_53.baseCheck = true ∧ row43_53.lifts = true) ∧ row43_53.steps = true ∧ row43_53.residues = true := by
  exact ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

private def row43_59 : Row := ⟨43,59,[61, 67],39,[1, 3, 5, 9, 15, 27, 43, 45]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row43_59_verified : row43_59.anchors = true ∧
    (row43_59.baseCheck = true ∧ row43_59.lifts = true) ∧ row43_59.steps = true ∧ row43_59.residues = true := by
  exact ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

private def row43_61 : Row := ⟨43,61,[67],39,[1, 3, 5, 9, 15, 27, 43, 45]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row43_61_verified : row43_61.anchors = true ∧
    (row43_61.baseCheck = true ∧ row43_61.lifts = true) ∧ row43_61.steps = true ∧ row43_61.residues = true := by
  exact ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

private def row47_53 : Row := ⟨47,53,[59, 61, 67],39,[1, 3, 5, 9, 15, 27, 45, 47, 53, 135]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row47_53_verified : row47_53.anchors = true ∧
    (row47_53.baseCheck = true ∧ row47_53.lifts = true) ∧ row47_53.steps = true ∧ row47_53.residues = true := by
  exact ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

private def row47_59 : Row := ⟨47,59,[61, 67],39,[1, 3, 5, 9, 15, 27, 45, 47, 59, 135, 141]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row47_59_verified : row47_59.anchors = true ∧
    (row47_59.baseCheck = true ∧ row47_59.lifts = true) ∧ row47_59.steps = true ∧ row47_59.residues = true := by
  exact ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

private def row47_61 : Row := ⟨47,61,[67],39,[1, 3, 5, 9, 15, 27, 45, 47]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row47_61_verified : row47_61.anchors = true ∧
    (row47_61.baseCheck = true ∧ row47_61.lifts = true) ∧ row47_61.steps = true ∧ row47_61.residues = true := by
  exact ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

private def row53_59 : Row := ⟨53,59,[61, 67],39,[1, 3, 5, 9, 15, 27, 45, 53, 59]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row53_59_verified : row53_59.anchors = true ∧
    (row53_59.baseCheck = true ∧ row53_59.lifts = true) ∧ row53_59.steps = true ∧ row53_59.residues = true := by
  exact ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

private def row53_61 : Row := ⟨53,61,[67],39,[1, 3, 5, 9, 15, 27, 45, 53, 61]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row53_61_verified : row53_61.anchors = true ∧
    (row53_61.baseCheck = true ∧ row53_61.lifts = true) ∧ row53_61.steps = true ∧ row53_61.residues = true := by
  exact ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

private def row59_61 : Row := ⟨59,61,[67],39,[1, 3, 5, 9, 15, 27, 45, 59]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem row59_61_verified : row59_61.anchors = true ∧
    (row59_61.baseCheck = true ∧ row59_61.lifts = true) ∧ row59_61.steps = true ∧ row59_61.residues = true := by
  exact ⟨by decide +kernel,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

private def readyRows : List Row := [row31_37,row31_41,row31_43,row31_47,row31_53,row31_59,row31_61,row31_67,row37_41,row37_43,row37_47,row37_53,row37_59,row37_61,row41_43,row41_47,row41_53,row41_59,row41_61,row43_47,row43_53,row43_59,row43_61,row47_53,row47_59,row47_61,row53_59,row53_61,row59_61]

private theorem everyRow {row : Row} (mem : row∈readyRows) : row.anchors = true ∧
    (row.baseCheck = true ∧ row.lifts = true) ∧ row.steps = true ∧ row.residues = true := by
  simp only [readyRows,List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row31_37_verified
  · exact row31_41_verified
  · exact row31_43_verified
  · exact row31_47_verified
  · exact row31_53_verified
  · exact row31_59_verified
  · exact row31_61_verified
  · exact row31_67_verified
  · exact row37_41_verified
  · exact row37_43_verified
  · exact row37_47_verified
  · exact row37_53_verified
  · exact row37_59_verified
  · exact row37_61_verified
  · exact row41_43_verified
  · exact row41_47_verified
  · exact row41_53_verified
  · exact row41_59_verified
  · exact row41_61_verified
  · exact row43_47_verified
  · exact row43_53_verified
  · exact row43_59_verified
  · exact row43_61_verified
  · exact row47_53_verified
  · exact row47_59_verified
  · exact row47_61_verified
  · exact row53_59_verified
  · exact row53_61_verified
  · exact row59_61_verified

private def firstPrimes : List ℕ := [31,37,41,43,47,53,59]
private def secondPrimes : List ℕ := [37,41,43,47,53,59,61,67]
private def thirdPrimes : List ℕ := [41,43,47,53,59,61,67,71,73,79,83,89]

private def possibleTriples : List (ℕ×ℕ×ℕ) :=
  firstPrimes.flatMap fun p => secondPrimes.flatMap fun r =>
    (thirdPrimes.filter fun t => decide (p < r ∧ r < t) && (List.range 8).any fun i =>
      decide (possible (135*p*r) t (i+3) ((16/9)*limitingIndex p*limitingIndex r))).map fun t => (p,r,t)

private def verifiedTriples : List (ℕ×ℕ×ℕ) :=
  readyRows.flatMap fun row => row.nextPrimes.map fun t => (row.first,row.second,t)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem triplesCovered : possibleTriples.toFinset = verifiedTriples.toFinset := by
  decide +kernel

private theorem rowFor {p r t slots : ℕ} (pPrime : p.Prime) (rPrime : r.Prime) (tPrime : t.Prime)
    (pLo : 31 ≤ p) (pHi : p<61) (rLo : 37 ≤ r) (rHi : r<71) (tLo : 41 ≤ t) (tHi : t<97)
    (afterP : p < r) (afterR : r < t) (enough : 3 ≤ slots) (few : slots≤10)
    (feasible : possible (135*p*r) t slots ((16/9)*limitingIndex p*limitingIndex r)) :
    ∃ row : Row, row.first=p ∧ row.second=r ∧ t∈row.nextPrimes ∧ row.anchors=true ∧
      (row.baseCheck=true ∧ row.lifts=true) ∧ row.steps=true ∧ row.residues=true := by
  have pListed : p∈firstPrimes := by
    interval_cases p <;> first | decide | exact ((by decide : ¬ Nat.Prime _) pPrime).elim
  have rListed : r∈secondPrimes := by
    interval_cases r <;> first | decide | exact ((by decide : ¬ Nat.Prime _) rPrime).elim
  have tListed : t∈thirdPrimes := by
    interval_cases t <;> first | decide | exact ((by decide : ¬ Nat.Prime _) tPrime).elim
  have projected : (p,r,t)∈possibleTriples := by
    unfold possibleTriples
    refine List.mem_flatMap.mpr ⟨p,pListed,List.mem_flatMap.mpr ⟨r,rListed,List.mem_map.mpr ⟨t,?_,rfl⟩⟩⟩
    apply List.mem_filter.mpr
    refine ⟨tListed,Bool.and_eq_true_iff.mpr ⟨decide_eq_true_eq.mpr ⟨afterP,afterR⟩,?_⟩⟩
    apply List.any_eq_true.mpr
    exact ⟨slots-3,List.mem_range.mpr (by omega),by simpa only [show slots-3+3=slots by omega,decide_eq_true_eq] using feasible⟩
  have included := List.mem_toFinset.mpr projected
  rw [triplesCovered] at included
  obtain ⟨row,present,hit⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp included)
  obtain ⟨next,inside,equal⟩ := List.mem_map.mp hit
  cases equal
  exact ⟨row,rfl,rfl,inside,everyRow present⟩

end OddWeirdThreeFiveLargePrime


namespace OddWeirdThreeFiveLargePrime

open OddWeirdThreeFiveCoordinates OddWeirdThreeFiveFloors OddWeirdThreeFiveFourDensity OddWeirdThreeFiveIntervals OddWeirdThreeFiveExtension Finset

private theorem coprimeAfter {p r s a c : ℕ} (pPrime : p.Prime) (rPrime : r.Prime) (sPrime : s.Prime)
    (pLo : 5 < p) (before : p < r) (after : r < s) : (initialBase p r a c).Coprime s := by
  have c5 : (5:ℕ).Coprime s := Nat.prime_five.coprime_iff_not_dvd.mpr fun dvd => by
    have h := (Nat.dvd_prime sPrime).mp dvd
    omega
  have c3 : (3^3:ℕ).Coprime s := by
    simpa only [pow_one] using Nat.coprime_pow_primes 3 1 Nat.prime_three sPrime (by omega)
  have cp : (p^a).Coprime s := by
    simpa only [pow_one] using Nat.coprime_pow_primes a 1 pPrime sPrime (by omega)
  have cr : (r^c).Coprime s := by
    simpa only [pow_one] using Nat.coprime_pow_primes c 1 rPrime sPrime (by omega)
  unfold initialBase
  rw [Nat.mul_comm 5]
  exact (((c3.mul_left cp).mul_left cr).mul_left c5)

theorem factorizedLargeCenter {p a r c t d q j : ℕ} {zs : Coordinates} (pLo : 31 ≤ p)
    (fits : TailFits 7 ((p,a)::(r,c)::(t,d)::(zs++[(q,j+2)])))
    (valid : PrimeCoordinates ((3,3)::(5,1)::(p,a)::(r,c)::(t,d)::(zs++[(q,j+2)])))
    (cap : initialBase p r a c*t^d*number zs*q^(j+2)<10^21)
    (abundant : (initialBase p r a c*t^d*number zs*q^(j+2)).Abundant) :
    ∃ L, 1 ≤ L ∧ L≤162 ∧
      (2*L+3)*(10*L+16) ≤ sumProper (initialBase p r a c*t^d*number zs) ∧
      central (initialBase p r a c*t^d*number zs).properDivisors L ∧
      ∃ row : Row, row.first=p ∧ row.second=r ∧ t∈row.nextPrimes ∧ row.residues=true := by
  let suffix : Coordinates := zs++[(q,j+2)]
  let afterSecond : Coordinates := (t,d)::suffix
  let afterFirst : Coordinates := (r,c)::afterSecond
  let tail : Coordinates := (p,a)::afterFirst
  let whole : Coordinates := (3,3)::(5,1)::tail
  let m := initialBase p r a c
  have last : LastRepeated suffix := OddWeirdThreeFiveArithmetic.last_repeated zs (by omega)
  have repT : LastRepeated afterSecond := last_repeated_at_end ([(t,d)]++zs) q j
  have repR : LastRepeated afterFirst := last_repeated_at_end ([(r,c),(t,d)]++zs) q j
  have repP : LastRepeated tail := last_repeated_at_end ([(p,a),(r,c),(t,d)]++zs) q j
  have pf : TailFits 7 tail := fits
  have rf : TailFits (p+2) afterFirst := pf.2.2.2.2.2
  have tf : TailFits (r+2) afterSecond := rf.2.2.2.2.2
  have qPrime := valid.1 (q,j+2) (by simp)
  have pPrime := pf.2.2.1
  have rPrime := rf.2.2.1
  have tPrime := tf.2.2.1
  have ap := pf.2.2.2.2.1
  have cp := rf.2.2.2.2.1
  have dp := tf.2.2.2.2.1
  have pOrder : p < r := by have := rf.1; omega
  have rOrder : r < t := by have := tf.1; omega
  have rLo : 37 ≤ r := by
    have lower : 33 ≤ r := by have near : p+2 ≤ r := rf.1; omega
    by_contra! h
    interval_cases r <;> exact ((by decide : ¬ Nat.Prime _) rPrime).elim
  have tLo : 41 ≤ t := by
    have lower : 39 ≤ t := by have near : r+2 ≤ t := tf.1; omega
    by_contra! h
    interval_cases t <;> exact ((by decide : ¬ Nat.Prime _) tPrime).elim
  have suffixEq : number suffix = number zs*q^(j+2) := by simp [suffix,number_append,number]
  have eq : number whole = m*t^d*number zs*q^(j+2) := by
    change 3^3*(5^1*(p^a*(r^c*(t^d*number suffix)))) = (5*(3^3*p^a*r^c))*t^d*number zs*q^(j+2)
    rw [suffixEq,pow_one]
    ac_rfl
  have size : number whole<10^21 := by simpa only [eq,m] using cap
  have rich : 2*number whole < divisorSum whole := numberFullAbundant valid (by simpa only [eq,m] using abundant)
  have sizeTail : 135*number tail<10^21 := by
    change 27*(5*number tail)<10^21 at size
    rwa [← Nat.mul_assoc] at size
  have richTail : 2*(135*number tail)<240*divisorSum tail := by
    change 2*(27*(5*number tail)) < 40*(6*divisorSum tail) at rich
    rw [← Nat.mul_assoc 27 5,← Nat.mul_assoc 40 6] at rich
    exact rich
  have lengthTail : tail.length≤12 := by
    by_contra! beyond
    have min := (minimum_mono_length (p:=7) (by decide) (show 13 ≤ tail.length by omega)).trans (minimum_le pf repP)
    exact sizeTail.not_ge ((by decide +kernel : 10^21≤135*minimum 7 13).trans (Nat.mul_le_mul_left 135 min))
  have pHi := firstBound (by simp [tail,afterFirst,afterSecond,suffix]) lengthTail pf repP sizeTail richTail
  have countR : afterFirst.length≤11 := by
    change afterFirst.length+1≤12 at lengthTail
    omega
  have rHi := secondBound pPrime pLo ap (by simp [afterFirst,afterSecond,suffix]) countR rf repR size rich
  have countT : afterSecond.length≤10 := by
    change afterSecond.length+1≤11 at countR
    omega
  obtain ⟨tHi,enough,possible⟩ := thirdBounds pPrime rPrime pLo rLo ap cp
    (by simp [afterSecond,suffix]) countT tf repT size rich
  obtain ⟨row,pEq,rEq,inRow,anchors,replay,steps,residue⟩ :=
    rowFor pPrime rPrime tPrime pLo pHi rLo rHi tLo tHi pOrder rOrder enough countT possible
  have initial := Row.prove anchors replay steps ap cp inRow
  change 1 ≤ row.margin ∧ row.margin≤162 ∧ Robust (initialBase row.first row.second a c) row.margin ∧
    _ at initial
  rw [pEq,rEq] at initial
  obtain ⟨marginLo,marginHi,firstCenter,nextFit,scale,enoughSum⟩ := initial
  have mPos : 0 < m := by simp [m,initialBase,pow_pos pPrime.pos a,pow_pos rPrime.pos c]
  have copT := coprimeAfter (a:=a) (c:=c) pPrime rPrime tPrime (by omega) pOrder rOrder
  have stepCenter := robustExtend mPos tPrime (by omega) copT (by omega : 0 < row.margin) firstCenter nextFit (e:=d)
  have scaleFull := scale_mono (Nat.mul_le_mul_left m (Nat.le_self_pow dp.ne' t)) scale
  have positiveFull := Nat.mul_pos mPos (pow_pos tPrime.pos d)
  have chain := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
    (List.pairwise_cons.mp (List.pairwise_cons.mp valid.2).2).2).2).2).2
  have chainRest := List.pairwise_append.mp chain
  have validZ : Valid (m*t^d) q zs := by
    refine ⟨⟨fun x hx => valid.1 x (by simp [hx]),chainRest.1⟩,?_⟩
    intro x hx
    have after := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp valid.2).2).2).2).2
    have past := (List.pairwise_cons.mp after).1 x (by simp [hx])
    have upper := chainRest.2.2 x hx (q,j+2) (by simp)
    have pos := exponentsPositive tf.2.2.2.2.2 x (by simp [suffix,hx])
    have xp := valid.1 x (by simp [hx])
    have cop := coprimeAfter (a:=a) (c:=c) pPrime rPrime xp (by omega) pOrder (by omega)
    have cot : (t^d).Coprime x.1 := by
      simpa only [pow_one] using Nat.coprime_pow_primes d 1 tPrime xp (by omega)
    exact ⟨by omega,upper.le,pos,cop.mul_left cot⟩
  have final := robustLater positiveFull (by omega : 0 < row.margin) (by omega : 2 ≤ j+2)
    validZ stepCenter scaleFull cap
  have sizeFull : m*t ≤ m*t^d*number zs :=
    (Nat.mul_le_mul_left m (Nat.le_self_pow dp.ne' t)).trans (Nat.le_mul_of_pos_right _ (number_pos validZ.1.1))
  have compares : 2*initialBase p r a c*t ≤ 3*sumProper (m*t^d*number zs) := by
    simpa only [m,Nat.mul_assoc] using (Nat.mul_le_mul_left 2 sizeFull).trans final.2
  have criterion := enoughSum.trans compares
  exact ⟨row.margin,marginLo,marginHi,Nat.le_of_mul_le_mul_left criterion (by decide),final.1,row,pEq,rEq,inRow,residue⟩

end OddWeirdThreeFiveLargePrime

namespace OddWeirdThreeFiveClosure

open OddWeirdThreeFiveCoordinates OddWeirdThreeFiveIntervals OddWeirdThreeFiveFourDensity OddWeirdThreeFiveResidues Finset ArithmeticFunction

private def IntervalLimits (b : ℕ) (E G : ℤ) : Prop :=
  ∀ L g : ℤ, 1 ≤ L → 1 ≤ g →
    (2*g+1)*(2*L+8*g+8) ≤ ∑ d∈b.properDivisors,(d:ℤ) →
    (∀ y : ℤ, L ≤ y → y ≤ (∑ d∈b.properDivisors,(d:ℤ))-L → representedInt b.properDivisors y) →
    (∀ u : ℤ, 0 ≤ u → u < ∑ d∈b.properDivisors,(d:ℤ) →
      ∃ i, representedInt b.properDivisors i ∧ u-g < i ∧ i ≤ u) → E < L ∧ G < L

theorem fiveImpossible {b q j : ℕ} (value : b.factorization 3=3) (fiveDvd : 5∣b)
    (base : 1 < b) (qPrime : q.Prime) (coprime : b.Coprime q) (largest : ∀ p∈b.primeFactors,p < q)
    (size : b*q^(j+2)<10^21) (odd : Odd (b*q^(j+2))) (abundant : (b*q^(j+2)).Abundant)
    (primitive : ∀ d∈(b*q^(j+2)).properDivisors,d.Deficient)
    (many : 5 < (b*q^(j+2)).primeFactors.card)
    (noSubset : ¬ ∃ S⊆b.divisors,
      (∑ d∈S,(d:ℤ))=(sigma 1 (b*q^(j+2)):ℤ)-2*((b*q^(j+2):ℕ):ℤ))
    (positive : 0<(sigma 1 (b*q^(j+2)):ℤ)-2*((b*q^(j+2):ℕ):ℤ))
    (interval : IntervalLimits b ((sigma 1 (b*q^(j+2)):ℤ)-2*((b*q^(j+2):ℕ):ℤ)) (Nat.gcd (sigma 1 b) (2*b))) : False := by
  let E := (sigma 1 (b*q^(j+2)):ℤ)-2*((b*q^(j+2):ℕ):ℤ)
  have bPos : 0 < b := by omega
  have atLeastOne := (Nat.prime_five.dvd_iff_one_le_factorization bPos.ne').mp fiveDvd
  by_cases two : 2 ≤ b.factorization 5
  · obtain ⟨L,lo,hi,wide,cover⟩ := OddWeirdThreeFiveManyFive.canonicalManyCenter value two base qPrime largest
      size odd abundant primitive many
    have small : E<315 := (excessAtMargin lo cover wide interval).1.trans_le (by exact_mod_cast hi)
    exact squareFiveContradiction bPos value two coprime positive small noSubset
  have fiveValue : b.factorization 5=1 := by omega
  have nz : b≠0 := by omega
  have totalFactors : (b*q^(j+2)).primeFactors = insert q b.primeFactors := by
    rw [Nat.primeFactors_mul nz (pow_ne_zero _ qPrime.ne_zero),
      Nat.primeFactors_prime_pow (by omega : j+2≠0) qPrime, Finset.union_singleton]
  have absent : q∉b.primeFactors := fun h => (Nat.lt_irrefl _ ) (largest _ h)
  rw [totalFactors,Finset.card_insert_of_notMem absent] at many
  have oddB : Odd b := odd.of_dvd_nat (dvd_mul_right _ _)
  have oddQ : Odd q := odd.of_dvd_nat ((dvd_pow_self _ (by omega)).trans (dvd_mul_left _ _))
  have three : 3 ∣ b := (Nat.prime_three.dvd_iff_one_le_factorization nz).mpr (by omega)
  obtain ⟨xs,coords⟩ := OddWeirdThreeFiveArithmetic.baseCoordinates oddB three fiveDvd
  rw [value] at coords
  have count := primeCoordinates_length b
  rw [coords] at count
  simp only [List.length_cons] at count
  have xsLen : 3 ≤ xs.length := by omega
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
  let tail : Coordinates := (5,k)::(xs++[(q,j+2)])
  have tailOrder := (List.pairwise_cons.mp valid.2).2
  have lower (x : ℕ×ℕ) (mem : x∈tail) : 5 ≤ x.1 := by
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
  have bNum : b = 3^3*5^k*number xs := by
    have facts : number (primeCoordinates b) = b := primeCoordinates_prod nz
    rw [coords,number_cons,number_cons] at facts
    simpa [k,Nat.mul_assoc] using facts.symm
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
        have eq : b = 3^3*5^k*p^a*r^d*t^c*number zs := by simpa [number_cons,Nat.mul_assoc] using bNum
        have pPrime := valid.1 (p,a) (by simp)
        have rPrime := valid.1 (r,d) (by simp)
        have tf : TailFits 7 ((p,a)::(r,d)::(t,c)::(zs++[(q,j+2)])) := fits.2.2.2.2.2
        have nextFit := tf.2.2.2.2.2
        have thirdFit := nextFit.2.2.2.2.2
        have ap : 0 < a := tf.2.2.2.2.1
        have rp : 0 < d := nextFit.2.2.2.2.1
        have tp : 0 < c := thirdFit.2.2.2.2.1
        have kOne : k=1 := fiveValue
        have valueEq : b=3^3*5^1*p^a*r^d*t^c*number zs := by simpa only [kOne] using eq
        have eqOne : b=135*p^a*r^d*t^c*number zs := valueEq
        have fitsOne : TailFits 5 ((5,1)::(p,a)::(r,d)::(t,c)::(zs++[(q,j+2)])) := by
          change TailFits 5 ((5,k)::(p,a)::(r,d)::(t,c)::(zs++[(q,j+2)])) at fits
          simpa only [kOne] using fits
        have validOne : PrimeCoordinates ((3,3)::(5,1)::(p,a)::(r,d)::(t,c)::(zs++[(q,j+2)])) := by
          change PrimeCoordinates ((3,3)::(5,k)::(p,a)::(r,d)::(t,c)::(zs++[(q,j+2)])) at valid
          simpa only [kOne] using valid
        have seed : 135*p∣b := by
          rw [eqOne]
          exact (mul_dvd_mul_left 135 (dvd_pow_self p ap.ne')).trans
            ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
        by_cases smallP : p≤29
        · obtain ⟨L,lo,hi,wide,cover⟩ := OddWeirdThreeFiveSingleFive.factorizedSmallCenter
            (zs:=zs) (q:=q) (j:=j) rfl smallP fitsOne validOne
            (by simpa only [← valueEq] using size) (by simpa only [← valueEq] using oddB)
            (by simpa only [← valueEq] using abundant) (by simpa only [← valueEq] using primitive)
          rw [← valueEq] at wide cover
          have small : E<315 := (excessAtMargin lo cover wide interval).1.trans_le (by exact_mod_cast hi)
          have proper : 135*p < b*q^(j+2) := (Nat.le_of_dvd bPos seed).trans_lt
            (lt_mul_of_one_lt_right bPos (qPrime.one_lt.trans_le (Nat.le_self_pow (by omega) q)))
          have pLow := OddWeirdThreeFiveSingleFive.firstPrime primitive pPrime tf.1 (seed.trans (dvd_mul_right _ _)) proper
          exact smallSingleContradiction bPos value fiveValue coprime pPrime pLow smallP seed positive small noSubset
        have pLo : 31 ≤ p := by
          by_contra! h
          have pEq : p=30 := by omega
          exact (by decide : ¬ Nat.Prime 30) (pEq ▸ pPrime)
        have eqLarge : b=OddWeirdThreeFiveLargePrime.initialBase p r a d*t^c*number zs := by
          rw [valueEq,OddWeirdThreeFiveLargePrime.initialBase,pow_one]
          ac_rfl
        obtain ⟨L,lo,hi,wide,cover,row,pEq,rEq,inRow,verified⟩ := OddWeirdThreeFiveLargePrime.factorizedLargeCenter
          (zs:=zs) (q:=q) (j:=j) pLo tf validOne (by rwa [← eqLarge]) (by rwa [← eqLarge])
        change (2*L+3)*(10*L+16) ≤ ∑ d'∈(OddWeirdThreeFiveLargePrime.initialBase p r a d*t^c*number zs).properDivisors,d' at wide
        rw [← eqLarge] at wide cover
        have small : E<315 := (excessAtMargin lo cover wide interval).1.trans_le (by exact_mod_cast (show L≤315 by omega))
        have tSeed : OddWeirdThreeFiveLargePrime.initialBase row.first row.second 1 1*t∣b := by
          rw [pEq,rEq,eqLarge]
          apply (mul_dvd_mul _ (dvd_pow_self t tp.ne')).trans (dvd_mul_right _ _)
          exact mul_dvd_mul_left _ (mul_dvd_mul (mul_dvd_mul_left _ (pow_dvd_pow _ ap)) (pow_dvd_pow _ rp))
        have toNat : (E.toNat:ℤ)=E := Int.toNat_of_nonneg positive.le
        have fifteen : 15∣E.toNat := by
          exact_mod_cast (show (15:ℤ)∣(E.toNat:ℤ) by
            rw [toNat]; exact excessDivisibleFifteen bPos value fiveValue coprime)
        obtain ⟨S,sub,total⟩ := OddWeirdThreeFiveLargePrime.Row.residueSubset (by simpa only [pEq] using pPrime)
          (by simpa only [rEq] using rPrime) verified inRow tSeed bPos (by omega) fifteen
        exact noSubset ⟨S,sub,by rw [← Nat.cast_sum,total,toNat]⟩

end OddWeirdThreeFiveClosure


theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro b q j lower upper five base prime qLower coprime largest
  dsimp only
  intro bound odd abundant primitive three count deficiency rem primeEq stepLo stepHi noSubset gcdDivides excessPositive interval
  have value : b.factorization 3=3 := by omega
  exact (OddWeirdThreeFiveClosure.fiveImpossible value five base prime coprime largest bound odd
    abundant primitive count noSubset excessPositive interval).elim
