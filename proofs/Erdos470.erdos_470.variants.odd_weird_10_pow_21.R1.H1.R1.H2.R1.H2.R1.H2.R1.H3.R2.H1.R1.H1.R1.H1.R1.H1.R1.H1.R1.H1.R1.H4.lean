import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
Check the four possible excess values at valuation 6. The final prime
is determined by the deficient base. A prime-factor prefix is impossible
whenever its divisor sum is divisible by three or five. The proof checks
the finite certificate and the final prime-power recurrence in the kernel.

Research by Maurizio Parton with Codex. Uses the coordinate lemmas from
#15985 and the arithmetic and central interval criteria of the direct ancestors.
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

namespace OddWeirdFiveSixProofCoordinates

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


end OddWeirdFiveSixProofCoordinates

namespace OddWeirdFiveSixProofCoordinates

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

end OddWeirdFiveSixProofCoordinates


/-
Exception classification for the valuation-15 odd primitive-abundant slice.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The sound search calculus is adapted from the verified OddWeirdFiveSixProofCoordinates.Core
module (itself extending H4, PR #149992). Here the rejected predicate excludes
the listed cofactor values, and a new terminal rule recognizes those values.
The generator remains untrusted; each finite certificate is checked in Lean.
-/


namespace OddWeirdFiveSixProofCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdFiveSixProofCoordinates

namespace OddWeirdFiveSixProofCoordinates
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

end OddWeirdFiveSixProofCoordinates

namespace OddWeirdFiveSixProofCoordinates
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

end OddWeirdFiveSixProofCoordinates



namespace OddWeirdTinySearch

open OddWeirdFiveSixProofCoordinates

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

open OddWeirdFiveSixProofCoordinates ArithmeticFunction Finset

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
    (branches : ∀ v r : ℕ, 6 ≤ v → v < 7 → 3 ≤ r → r ≤ 11 →
      Power (3^v) (powerSum 3 v) 5 2 r)
    {b q e : ℕ} (vLo : 6 ≤ b.factorization 3) (vHi : b.factorization 3 < 7)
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
    have huge : 10^21 ≤ (3^6*5)*tailMinimum 7 13 := by decide +kernel
    have minimum := Nat.mul_le_mul (Nat.mul_le_mul minThree minFive) (minTail.trans right)
    have final : (3^6*5)*tailMinimum 7 13 ≤ b*q^e := by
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
open OddWeirdFiveSixProofCoordinates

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
  #[(0x5555,2), (0xaaaa,2), (0x55555555,4), (0xaaaaaaaa,4), (0x5555555555555555,8), (0xaaaaaaaaaaaaaaaa,8), (0xc18,2), (0x55555555555555555555555555555555,16), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16), (0x1830,2), (0x3060,2), (0xc60,2), (0x1860,2), (0x630,2), (0xc183,2), (0x555555,3)],
  #[(0x3180,2), (0x6183,2), (0x618,2), (0x3186,2), (0x618c,2), (0xaaaaaa,3), (0x60c,2), (0x1863,2), (0x8630,2), (0xc18c,2), (0x18c,2), (0xc618,2), (0xc603,2), (0xc060,2), (0xc306,2), (0x180c,2)],
  #[(0xc180,2), (0x183,2), (0xc063,2), (0x30c,2), (0x555555555555555555555555,12), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,32), (0x603,2), (0x60c18,3), (0x5555555555555555555555555555555555555555555555555555555555555555,32), (0xc31860,3), (0xc030,2), (0x180,2), (0xaaaaaaaaaaaaaaaaaaaaaaaa,12), (0x3063,2), (0x3183,2), (0xc3186,3)],
  #[(0x61830,3), (0x3030,2), (0x63018,3), (0xc186,2), (0x618c3,3), (0xc60c,2), (0xc181,2), (0x6180,2), (0xf555,2), (0x1bd5,2), (0x18630,3), (0x600,2), (0x555555555555,6), (0x55555555555555,7), (0x60c60,3), (0xfeec,2)],
  #[(0xc318,2), (0x183060,3), (0x618c30,3), (0x18630c,3), (0xaaaaaaaaaa,5), (0x30c18,3), (0x180c60,3), (0x60,2), (0xc1831830,4), (0x1860c0,3), (0xaaaaaaaaaaaa,6), (0xc0c,2), (0x186,2), (0x181,2), (0xfbb0,2), (0xdea,2)],
  #[(0x6181,2), (0x30c618,3), (0xd555,2), (0xaaaaaaaaaaaaaa,7), (0xf55555,3), (0x3180c0,3), (0x30c0,2), (0x63060,3), (0x300,2), (0xfdd8,2), (0xc3060,3), (0x183063,3), (0xc0c3,2), (0xc6183,3), (0xf5555555,4), (0xc18630,3)],
  #[(0x3060c,3), (0x30c6180,4), (0x318060,3), (0xc1830,3), (0x318630,3), (0x5555555555,5), (0x7aaaaaaa,4), (0x7aaa,2), (0x7aaaaa,3), (0x180c18,3), (0xc318600,4), (0xc18c060,4), (0x18630c0,4), (0xc60300,3), (0xc6030,3), (0x19ea,2)],
  #[(0x3de7,2), (0x55555555555555555555,10), (0x7f76,2), (0x6300,2), (0xfbb3,2), (0x30c6183,4), (0xc6031830,4), (0xc3180c,3), (0xc3060c60,4), (0xd5555555,4), (0xc1830c18,4), (0x1800,2), (0x618c0600,4), (0x3180c183,4), (0x79e3,2), (0xaaaaaaaaaaaaaaaaab,9)],
  #[(0xf3de,2), (0x3180c60c,4), (0x18c3,2), (0x860c,2), (0x3fbb,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab,17), (0xc60180,3), (0x79ef,2), (0x555555555555555555,9), (0x7bcf,2), (0xc18183,3), (0x18c3060,4), (0x80c0,2), (0x30603,3), (0x3c78,2), (0xf760,2)],
  #[(0xff76,2), (0xc6031863,4), (0xc78f,2), (0xc0c3030,4), (0x618c300,4), (0x60c186,3), (0x3180c618,4), (0xaaaaaaaaaaaaaaaaaaaaaaaaaa,13), (0xc31806,3), (0xf79e,2), (0x186060,3), (0x3d555555,4), (0x63018c,3), (0x3180c018630c,6), (0x183060c60c,5), (0xbd555555,4)],
  #[(0x3060c18c,4), (0xc79e,2), (0xfdd9,2), (0xc030c618,4), (0xc3,2), (0xc06,2), (0x18030c618,5), (0xc18c063,4), (0xd55555,3), (0xf1e3,2), (0x618c0600c31860,7), (0x18c063,3), (0xc1860c,3), (0x30630183,4), (0x60c183183,5), (0x3180c1830630,6)],
  #[(0xc60300618c30,6), (0x8dea,2), (0xf555555555,5), (0x18630c18c,5), (0xaaab,2), (0x3de0,2), (0x3060c0,3), (0xc31860c603,5), (0x3186300c,4), (0x630c,2), (0x18c306,3), (0x3180601863,5), (0xc1860,3), (0xaaaaaaaaaaaaaaaaaaaaaa,11), (0xc0630c18,4), (0x78f0,2)],
  #[(0x618c30630,5), (0x30630618,4), (0x31860c,3), (0x7eec,2), (0xc61830,3), (0xc18c060c1831830,8), (0xc6018,3), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,48), (0x18030c6180,5), (0xc18060,3), (0x3060c18c1863,6), (0x18c0,2), (0xc18300,3), (0xaaaaaaaaaaaaaaaaaa,9), (0x5860,2), (0xf55555555555,6)],
  #[(0xc3060618,4), (0x603180c60,5), (0x60c3060,4), (0xc060c18c,4), (0xf1ef,2), (0x55555555555555555555555555,13), (0xc3180c018630c0,7), (0x5603,2), (0xc063018c,4), (0x7fbb,2), (0x180c618c,4), (0x31ea,2), (0x3c7b,2), (0x7aaaaaaaaa,5), (0xc0600c318600,6), (0xc180c1831830,6)],
  #[(0xaaaaaaaaaaaaaaaaaaaa,10), (0x7aaaaaaaaaaa,6), (0xc31860c60,5), (0xc603186300,5), (0xcf1e,2), (0xc7bc,2), (0x181860,3), (0x30181,3), (0x3018,2), (0xf783,2), (0x300c31860c603,7), (0x618180,3), (0xc600,2), (0x555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555,48), (0xe78f,2), (0x80c183,3)],
  #[(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaa,14), (0x30180,3), (0x306,2), (0x31bd,2), (0x618c30630183,6), (0xc18186,3), (0xc18c0630,4), (0xc60300618c3,6), (0x63,2), (0xf555555555555555,8), (0x61bd,2), (0x60c18c18630,6), (0x60c1860,4), (0x18c0630,4), (0x5555555555555555555555555555,14), (0x180c1830630618,7)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .scan 5267025 10402081 163 2
private def z0 : Certificate := (decode 4096 (inflate 112 0x1f936b99780f01f70479e31dd40f5a258b0c91e2e0bc0780d9f7e6f03c3ddc6ac90cc0c3db05dfb53c07b121e781e3a90f821650678b82f01e0367df9bc0f1ee20cd1addc19806fc4262e0bc0780d9f7e6f03c7b8840378f6c0780f3323d77cf0b2bc7ba05c1871e73d0cf01e03ee09e81aac6e8003aa958c07bed01f3d)).1
private def s1 : State := .scan 5267025 10402081 131 2
private def z1 : Certificate := (decode 4096 (inflate 115 0x181e03ccced753e5c381d01803c63692c7a2421645f6ea6066de3db01e03ccced753e5c381d01800c7c81f0f8395ce7743c033a8075e3dd02e0c3f7182e3c91e3000f001bcab0732e10612d8d6ef8b1c03e1593a25e1e3d2de3db01e03ccced753e5c381d02ea842b44ef731b3f1de96f1ed80f01e6676ba9f2e1c1f073f6103f02)).1
private def s2 : State := .scan 5267025 10402081 103 2
private def z2 : Certificate := (decode 4096 (inflate 123 0x3c1f7e61e4b1c7970b83d2de1e3c5c2e75e3c0783c783cd8e81778037e78ea0781e1e1eb8f42f01e079e6cf9e4a0ae299fbc578f00f0f03cf3c54c2add8a4ca7cd11007b2150a9a81ad1255698f44bc18af30e0740600f00f0f03e937acd6061542c9b3fab072b9067ec03db030078f4e483cf173af03c03679e5c18eb823c1e1e1e3c5cf4ac2857455e)).1
private def s3 : State := .scan 5267025 10402081 89 2
private def z3 : Certificate := (decode 4096 (inflate 132 0x3c55a3e038feaad59a98f3222068b51645d1604d22d63fc537df58bc4aaf71b970326e639d8036cc093002290a8a0624d43af413db286f8fddccc1e0f5c7e40f62406c36783f1c1e7801d1e0747879e2e0d4b78798701b05df8e7ba07dc0f03a1d06c3c90f0787970b9d00f03c079e0f5f695d2b3f787428d2e8350c0723ad72e2d27efc50078b6353296069366e0928777646f52)).1
private def s4 : State := .scan 1522170225 3006811303 151 2
private def z4 : Certificate := (decode 4096 (inflate 113 0x6ea01d78f740b830fdc60b82916dfd1560e75c2018f1d403af1ee817061fb8c170522381e842b84f8ff26d732f01e03ee08f3c41b82c78acb15721ed7a87b712b18357c6e04e20898ed56252c6fc965181ec001d02e75e752436782ac019620c1be045631ed4f01ec487867528115819586f45566780301d3d382b01d7b88)).1
private def s5 : State := .scan 1522170225 3006811303 97 2
private def z5 : Certificate := (decode 4096 (inflate 130 0x2340391d6b971693f7e2803c5b1a994b0349ac131a8218011dd5dbb29420f52b8ec55fb753c30bd66b030aa164e417384d6e4d3eaf8321b0e0c4c06138824a0ea9f7747627543a27ddccd70032d8181bd2956b0c81801987ee305c6c741c27611686e2a603063d4e10ac6be3f47af8a0180f15bf8574481467abf73987c10b82f77335c10bdc5d6d32d033d6487dc20ddab3c)).1
private def s6 : State := .power 18225 33883 17 2 2
private def z6 : Certificate := (decode 4096 (inflate 133 0x3c18185c2bc89800306f2a9997ebb8330223da018f6cad49fc9e450b9cd94e38490cca801ea22aec60c30ec768014f37be0f8d1278781f80be3448c78a024063b742e1b14034ec6000184d90182ac44ff9cb90c2640308a5276d0c950c26e006049a8b20ac31a8f37300321ac087574070b915350c008e862bf588880e2400604766c80954c2e63db2fb651286003e7ec76a96c3ebb)).1
private def s7 : State := .scan 2375100225 4660979363 73 2
private def z7 : Certificate := (decode 4096 (inflate 115 0xfcaf740b830fdc60b8f2478186c22d5483958e6fb58b850d0abc6e2eb1fb7e5d58477b99a7d2e98672c41837c90c18498878f1e96f0f2fde50f602d105561bdba81400c23357bc4e2085b2faec62bc78078f1e96f0f2fde59c411ab4e9b8c233578f1ea0ab33c692650ea7d29660033a3cf03d77c3cc03147954ac60379657b04)).1
private def s8 : State := .power 18225 33883 19 4 2
private def z8 : Certificate := (decode 4096 (inflate 110 0xf1e53c180c7c6b32b1cf8f8f000192d8d4261d1ffd5c4c7c31830c0111a34ce0cdee6baab3b9a3c72d0ac1bf81caf7330c5dfbcae00ffb11b0982a18301defbf5b8b58a2706954db18def049562cf7b98d8c0f0f7718f18e442b8563faf463d388241caedba730c01b7fdf2215c2b1b3e79073e2fd7637a915c5ebb)).1
private def s9 : State := .scan 9641025 18737299 53 2
private def z9 : Certificate := (decode 4096 (inflate 118 0x32911a36b1eb042f17d76336f1e01fdc60bbc3c3c78b9f9af2d1202b943a6030df3c2b29ddccc786031201f71edab3c54dd036c743a7b0078078f1eb3c44dd31d87b8203014a5f0fcedd28a44f645743bb998de1e3c5c2e75e667645743bb99e7879b1d0e9ec06c8b2814352c6f15558cc3dbfc059957210f6d066303d2cc3cac63a6dab02)).1
private def s10 : State := .scan 9641025 18737299 37 2
private def z10 : Certificate := (decode 4096 (inflate 160 0x1b78780f3c00d8e83c96fcf1d40f0f1ee8170667b8c079b1d0e8361b05c2e3d087878f079b00f03c079e2e0bc0f00d9e79700f332003cb85c0f079e4802e75edc7da5a7bdd18d8e7ba3f6af00f62402e360bbf1c7878fb81e3c1e079e07bd08f07999b341610cfb918f8dc0a0b1a9eaabf81744997781d78f740b830fdc60b8f2478c003c02e75e3c5d4aa842bd4ef79bb1b79f6c34525a3d9215c877403af0f0f3c91e2e0bc0780d9f7e6f03faa5721dd03f00)).1
private def s11 : State := .scan 5100102225 9912844363 37 2
private def z11 : Certificate := (decode 4096 (inflate 152 0x1b022d27efc50078b635329606935826350430023babb765285a4f3a1a0d45184283067cbf1d5c81c806291b08b4371530ab76292dee6c21ff723786d82efda9e03d890f3c37e609ae743d01842c53edd4300e13119966366069c490ba0f77332874c85cba25db82abc5edd4c5598743a6030c6d59e1693ebb1ba78783cccbcd8079755115e8f6ea3c30f363a1d3d80eeabc1edd433c22323fd408b2bcbf30d9e7bbc98d806f2aa61eb3c)).1
private def s12 : State := .scan 15327225 29512093 31 2
private def z12 : Certificate := (decode 4096 (inflate 121 0x3c33af01e00dbfef910a89d7a0e5779dd079a96f03f0e0360600f1e9c9079e2e75e0f60ef89f8622913d24c98f53559cdee663783ee0bc78078f1e96acf0aea7777937f80c481e94c8d12325d068bd3e06b81f9d8cc336f0f1e2e173af364580faee16c384b1e2aae6f9d8c61e3de873676ba0026bf3801651e78c066d316f66b9d57f34c3d4df02)).1
private def s13 : State := .power 18225 33883 31 1 2
private def z13 : Certificate := (decode 4096 (inflate 139 0xf2473848d3987096353e02cd7b9851f002b198797e61b3f0e3d7540d643f3b1e5cebcbf30d9f022faf9d8de7ba3c7ae3f245558df3b1e3cb871ec00ae2f5d8c5c6de7a958c6de8aab3cb7e61b3f0e3d8115d0eee6633cf0f363a1d3d8081aad06f733af30e1e3c579b6ee66b9d79870f5a156d76ea651e78c00f1ef155595dba9e3c3dd1e3d8018ae9dcd0d50c574030f5de55330f5c7524c3de2aab)).1
private def s14 : State := .scan 18225 33883 37 3
private def z14 : Certificate := (decode 4096 (inflate 64 0x18796eaa660c5c6de9c1f2e97e67954ac19758dd54ac663dd1e1e78bab68676ea6fc967598cf247ba9158f0f5330f1ea5631d48ce8c79b54cc674f2ac7aec6f2ac6e994f3d4de55)).1
private def s15 : State := .scan 18225 33883 23 3
private def z15 : Certificate := (decode 4096 (inflate 133 0x74f6264f318db0c0067a52f87e76e9450629e81aad86f7a821a96378aaac0dcf305d09eec0f9d8c2fd41bb9981b8c8306fb469bdcc2860c6b29f15580fced0937d9956375e6a5bc0fc380f47af8a66e485609bed62e307dc178f00f1e1ee87a9af47e760c3c26d188df85643f3b1bc32ef0f6ff01b23070c628fdac7abc76ba0187ae367ce600981ba7958de7b578ac777633d8f52)).1
private def s16 : State := .scan 131675625 262065331 457 2
private def z16 : Certificate := (decode 4096 (inflate 98 0x70cf344401ec8542a6b278742e3f1186d68c1dbf8421590af344401ec8542a6b278742e3f1186d68c2ea9661419586047a3547e9da65d1295062f07aa5616970a0c51fa7699744a5554922025748adc58628fb896243578531a0c633d5fe420693458cf0358580df0f300cdab07)).1
private def s17 : State := .scan 131675625 262065331 373 2
private def z17 : Certificate := (decode 4096 (inflate 120 0x604a7cd11007b2150a9ac9e1d0b8fc461b5a304c43109a820e96309300323a6eef1d82bf6ea0e0c0c86c46c260a860c077befd6e2d6289c1a5536c64772b1698b023e033d71d70af7bd43192e8350c0723ad72e2d27efc50078b635329606935826267f04955806985440d12a4c420d0697486af409343233458fe962d39b2ca0ac0c18186a904)).1
private def s18 : State := .scan 131675625 262065331 331 2
private def z18 : Certificate := (decode 4096 (inflate 109 0x11de9da65d1295062f1498e980610a6180e250cd2ff76194064c7cd201843be54c85fcffded2e20e7f1700426b7269f57c190d8706261e88fc1aad33897c7399db648f4b303056980c143cb38eab201fdba836f6fc628c1864e417384d6e4d3eaf8321b0e0c4c3d11f8355a6712f8e733b3a67d97da5726cfcfb65)).1
private def s19 : State := .scan 131675625 262065331 283 2
private def z19 : Certificate := (decode 4096 (inflate 140 0x61c4a135ca38c21764e454401ebae45a9906848325b1aa34b80117b1eda3406934581945970023a038631a5f1abd8021d588fd306f53e3c9558d9c803e8f409343233458fe97f86061c8e56c0cb77a534c935146130301825519abe040114db732651ffcca2505f51cfde28c0c4ba252a0c5e2931d300c214c301c4a19a5feec3280c98f9a4030877ca990b9746aaf750349c1f65944a0b2239fbc03f3c)).1
private def s20 : State := .scan 131675625 262065331 271 2
private def z20 : Certificate := (decode 4096 (inflate 109 0x112ef4a69926a28c26060304aa3357c080229b6e64cad331ad4d7e35d84c6eae00b00328e30897439364e486031d2a821b490d63c564b2592af52f59184980191d3586251fad302198ad24ca41769d43ac0000c474c1b695520193b89c2e5218900020d3195b022f068b81a571b8f0051f24f6ca0ac827faec7b38)).1
private def s21 : State := .scan 131675625 262065331 223 2
private def z21 : Certificate := (decode 4096 (inflate 170 0x22f30b1cc019bc000c256c08f42800c08879830038d0c21529ae424311d9bfa21b14003029333004c6826018032990660002aac3007acc12a90498312b005022c30061eaa72592c9564517fb753cf363a30c000b00328e30897439364e486031d2a821b490d8cc7c00308a0001955aac3a76308a7c4c0609dd7edbcce5c2c018a06541071a9dc7581640c43407098e562f74960033d782b00c216008cd26133585506b41884b028fe74342d812bb98c06752944a25128942d13f4e3c6a5bf3c)).1
private def s22 : State := .scan 59377505625 117426609113 127 2
private def z22 : Certificate := (decode 4096 (inflate 89 0x1618570ac7f5e8c7a6807a561491900c44347afd541abb60851be7b07554fe57f49f75a13ba8b73e0ed29fc341975fff7a411b1bc0f0a05ac9824063e37033d558bd3e10ac9f063819e8833fab1800546fa0619b567a6086c662d3981160c7061e95aa924)).1
private def s23 : State := .scan 241025625 472059049 67 2
private def z23 : Certificate := (decode 4096 (inflate 122 0xf1e4dae65e03c07dc11e78c77503c7b60bbe0e5827bb9867bc90f031969578a14def82e43edd4db79e07bc963bd2de3db01e03cccdc32eaf03bdcc74007f7182efe947273882f97d763033af1e01e3c7a58dbc6f4155e2f6ea630f70403cfca1e79b56785837dc100f3f28186f4a5637b1201f71e3c2c33cb8078f031d9956374300d9e3d8016501f9)).1
private def s24 : State := .power 455625 853633 23 2 2
private def z24 : Certificate := (decode 4096 (inflate 155 0x3c3c3c307d27dd684eebf95c1ecf60e7a5faee619cddf16381e842b84ef733a30c12e98673770667f54c9840f6fc1942894418c3d9ec46180c9683eca58dc83f105f1f3b18e808341a5d21abd024d0c8cd163fa5fe181872395b032dde94d324d45184c0c060953057bd5f695c80ff5d8c5c1198be9b1b49bd66b030aa10307b24839803eee6618c36d60ddd006cfbf3781e1eee685e07807dc100f170664798e79e4a79072b8adf6b19c15d9ebb)).1
private def s25 : State := .scan 383180625 743514343 37 2
private def z25 : Certificate := (decode 4096 (inflate 149 0x3679e078074f3cd81bfc48783c3cbf30d9e0f03af03cf1f703ee08170b9d0e9e1e00e73fe83aa3b23c3781d78f1401822fc5d85a210c6b91bc36c17787879a96f03f0e0360600f199cbaf03edd4f00fc8f03de4b1cf74031a73882b0dddccc3c30d9f871e01d3c3d70baa94af27b753033f207b1279707855c8f6ea60c11e9a060df653c70d8cf1f703ee0bcd91590eeed0bc7dc0f1ebaa2aab06b8fc968599e1e6c780e84df3c)).1
private def s26 : State := .scan 14124375 27316256 43 2
private def z26 : Certificate := (decode 4096 (inflate 102 0x19b99b8c23357619ea0ae2d1265cebccc80fc8f03db1ea6ab39bde2818a1cdc60cf9e1613ebb18a3c1f705e3c03c787acf0c5c3914c060c69cc08e1c3679e1e6c743a7b01b22b81ddccc8318e255e330c5cebcbf5e531a178b9d3d156661c3c78af2018c3d2a998cebcb3b3cf2ea66bbcdf02)).1
private def s27 : State := .power 455625 853633 31 1 2
private def z27 : Certificate := (decode 4096 (inflate 129 0x1e1e7500ebc7ba00c117e2db4de5583997095da34cf4fc60f456fe7b7b99b007807f7182ef0f0f352d582178bebb064bead0c8e1eaa6ccd120e6151618f6ca91ba448c7301bc0d7e7d6caf30e1e3c3de2aab031ef43b4030f4ac631e9beca5941c33ed86fa4fa803d83a127ecc3de4b1de96f1ed80f01e6676bd4ff1f309b51e7500ebc3c3cf2478b87815eaf6ea6dd4ab)).1
private def s28 : State := .scan 455625 853633 37 3
private def z28 : Certificate := (decode 4096 (inflate 136 0x18f0c63c304780d39879580eeef20f5df0f3319d797e61b3f0e3d8115d0eee6618e171e034e61e5603bb998cf1eb8fc81e3db5604fb77502be61cfa6ddccd77878f7a1cd9657cec604ba9fb418bbc3d8987a60f6374f2b18cf6379be1e675e3dd1e3d71b3eccf57b99d787bd0bcf5072ba0187aef2a9987aeada0c53cf5331851e0619d48b28f0f3cea45943acc3cac6f2a966c74db54cd38)).1
private def s29 : State := .scan 3291890625 6553646581 487 2
private def z29 : Certificate := (decode 4096 (inflate 108 0x1d161b2190d5e14c6835cf7d1088f9f190ea5ce4ab28a860eb106834ba4357a049a1919a2c7c187aa9c2158000649fbf1401e2d8d4ca5e6e0e5890d5e14c6835cf7d108880ecf859081a4d3eaf8321b0e0c07a58ac005222803c5b183dbd58504c14093431bd4a5600e171ffd595018663578b1737aaf60107)).1
private def s30 : State := .scan 3291890625 6553646581 421 2
private def z30 : Certificate := (decode 4096 (inflate 119 0x652b94586c8643578531a0d73df44223e7c643819bc9bfa265779d37a2bc75606eb20c184da312aab47a3547e9da65d1295062f1498e980610a6180e250cd2ff6381e80f1d5a6bac8c241b901c8eb5cb8b49fbf1401e2d8d4ca581a4d6098d410c006019f7b258f5350d3085e367dd384e198d5b0047a4de741c4a135cfc3560928e7060fb04)).1
private def s31 : State := .scan 3291890625 6553646581 337 2
private def z31 : Certificate := (decode 4096 (inflate 121 0x11a01e2d8d4ca581a4d6098d410c008eeaedd94a169006014f54e4abc63d66bb47e9da65d1295062f1498e980610a6180e250cd2ff76194a7e5e4aab681fdba814041a0d2e90d5e8126864668b1fd2ff0c0c391cad8196ef4a73724942407eeed6532610bc6cfba709c331ab6008f49bce8389426b9471842ec9c81837955c75583b20180c036a904)).1
private def s32 : State := .scan 6025640625 11805102799 67 2
private def z32 : Certificate := (decode 4096 (inflate 105 0x177879e1893c07b67aeb7018f58554d662306cb4abc5a09cff8ac63ba060f792c77a5bc7b603c3c433a9490d9840f002234699e9c18636adc4e7c36046e8b22e931a71044add007705e3c03c78f4b7bb8d59e95ad4c39933e785631dc100f3f2879e752811581830890c50f4466b8247398016501f9)).1
private def s33 : State := .scan 9579515625 18593570593 37 2
private def z33 : Certificate := (decode 4096 (inflate 110 0x7951c6d26f59ac0c2a8593905ce135b034e2505768cfea32af172b4df207c3e0e5739dd0f07bc963bd2de3db01e1e219d4a486cc20322510636f3ecc61edc4b4df5dc298743a642fe73d3b70e330a8a44c1f652d87d7637465f986cfc38f5d5035783dba831eb8fc81e3db7a06ac84b051f0f4c6847aea552b30f3c)).1
private def s34 : State := .power 11390625 21347383 31 1 2
private def z34 : Certificate := (decode 4096 (inflate 147 0x3c339bbe2ec03d01842b8cef733a326e308cd5d871633f355caf6ea7878794661c3c1819de4c0cfdfb7a02cf0db6dab022b18f258ef4b78f6c0780f333b5d4b1d7bfe2f23ddccf01f91e07bc963bd2de3db7bc0b95f9d8de1977dc100f3f287b52cf8215dceeef207b1279700f3a87aa52b89edd4c3dd797e61b3f0e3db2a86e8061e3dd1e3c3cbaa2add7b99a2533cd99878f7478f2cda178b9e02c33cba99ae756baa06ab)).1
private def s35 : State := .scan 11390625 21347383 37 3
private def z35 : Certificate := (decode 4096 (inflate 93 0x606f2e07e76849bed0ab198f0c7e40f6270f653c70dbd870f6ff010357b7cec786f0f1ee8f1e57936ee661e1ee8fb8455981b6f2ccf29e5bc5566de7ba3c7ae367e6ccd4e630f5c6c39cc0196ee66061eebd2aa62705631b58cc78ea0f6009879b58cfb4ee354cd38)).1
private def s36 : State := .scan 11390625 21347383 17 3
private def z36 : Certificate := (decode 4096 (inflate 169 0x363c6182bc938dd1e0c835146037a52d96f590651d872395b032dde94d324d45180f6e3072b971febba5c1aad33897c7399db648f4b3033fc210b233d64c18b635329606935826350430023babb765285a4f3af6cb282eb8e7e9fd4491353f6f07837291e6c8b29f5d8cc670edfb7ab418a01be0111b7ab5d54a5f1f5b28f995879e5943dd0f0c386e7b3b21c5e57261867c120e5c37bb982fd803cddccc0c3c1bd0988c1aa878e1c362368564c59e552b6c8aede7632deaf75d8cde354)).1
private def s37 : State := .scan 284765625 533691133 31 3
private def z37 : Certificate := (decode 4096 (inflate 184 0x61e0ceeaac9826d1888e6faf096f405860f2b73d31a9f26d732f01e03ee083b4cb6d12c5791def3788d1a67a7061bee25c6faec6e8cccbcd817e6f03cf0f173dfde6f788c8e85121bd2956937b9981aef98545bd035590dee660661e2433bcaeddccd71b3cf0f367c3cc6cf3c3df68067aa61bcdea22c5c28c3cb82b917a7c0d5e0f6ea6d9e3d71f903ddd7ebdcc28d71b3f7ecf879657cec60a3cf180aa1981aef2caf5daea80ab3e6e367efdbd1566e3e333865bb998033d2b18f01599e0c7e53dea1303759d9d861e7a9657b00)).1
private def s38 : State := .scan 284765625 533691133 23 3
private def z38 : Certificate := (decode 4096 (inflate 125 0x18e78a335b3eeb42775fcae00e343d8241cae1ba718e6598d9ebadc069cc1cae53ba31aaf78dc5d63f389216c1eeed08f00743a642e5c1e82b0e1ac08647273652c6e40eaabfb9dba9878b8630c084eebf95c01ff62367c2ba320788cc261ddaf507b2eab70e89c6c74c31878f17045227b22ba1ddcc14f3c5ce8301d3e2aab1e18d9e069c15b64576f3b1be55)).1
private def s39 : State := .scan 7119140625 13342284883 31 3
private def z39 : Certificate := (decode 4096 (inflate 114 0x6c741cc339bbb5c3a73fe3d61079b9a144b03399e95dceee91354b89f5d8c25d4f5534344808a59d5adf3b18c3c7bd0da156063db1d54ac7baf6ca60bd4e6005e0faec629e3de84794f8aabdbe7685b0e12cf879657cec604b8186f80158c06f2caf5d5015642d87096f4559af730a3caa59464f9bd015630db2bd2a99d7b00)).1
private def s40 : State := .power 729 1093 5 4 3
private def z40 : Certificate := (decode 4096 (inflate 232 0x3a79eeab2eb653cf363a30f2e18c46c076657b3dba868345c0d6f80ab00ddb55835df652c0cebf1101d9956f76ee0c36de8ac79ea6f8795976b31eb85060678b85794989ce10c7b3d5295e9f3b18342f0bd181814037c08bc1f5dc6a92c3eeb0e47392a96dab022f9ed668f9c169dccc78b85183037c840c0d71b0cf00cb3c1558d77b999e07f5535cec6d7eab9d8cf01ca5bd600db1d0cf00c03c1ae1403c5c1c21e57a0e725faec60f017ba954ae4bbdcccf143a7b001809bea06bd1f9d8cc617e31d0618ef483890a8f01adff055b432078bb4466598d9bd6485621dd3241bd08325e3781aad878f67efe6d9f2b1e18e861e954adb22bb79d8cb7abdd763378d50d6bb)).1
private def s41 : State := .power 729 1093 5 2 3
private def z41 : Certificate := (decode 4096 (inflate 10 0x2fc6bb98fc6633b54d6bb)).1
private def s42 : State := .scan 510901425 1019403938 997 2
private def z42 : Certificate := (decode 4096 (inflate 109 0x112c0cca412f83504011c01c840c06a659a0b0856516af81004536dcc995a663f983e33b17b94e2a770b98d04cf44842b23e0384cea1d60000623a608533e0107304c6750eb0000311d30429bd085818000c6a098240038fe96cd7f83428c12001c7f4b6682b0e2d21004ca733c305eeaadea548006075533e0507)).1
private def s43 : State := .scan 510901425 1019403938 883 2
private def z43 : Certificate := (decode 4096 (inflate 126 0x61a4f3a1a0d451842a1976d5cec60c6a098240038f8324e189818c0d2b601eb8eb060001811d88ced87168344b0332904be0d410047007210301a9906e48de5925583023b41ad3024111a3762f729c54ee1731a098219190c1ea952561c5a8f8ad24ca41769d43ac0000c474c1b69543a7328e7480600c96c6a8d2e0045ec7b68d01a4d160648cf52c842b0fbfe)).1
private def s44 : State := .scan 510901425 1019403938 823 2
private def z44 : Certificate := (decode 4096 (inflate 91 0xe194c935146130301825519abe040114db732656998d6a6bf1aec25bd03e3abd6b900c474070cb566a63cc8881a2d459174581348b58ff14df7d62f12abdb1adf44e3ab22600898033531e64440d16a2c8ba2c09a45ac7f8a6fbeb178950600eaae3aac1bf9)).1
private def s45 : State := .scan 510901425 1019403938 751 2
private def z45 : Certificate := (decode 4096 (inflate 132 0x641a2581994825f06a08023803908180d4c83724611a96e526a01754b24aab4b9fdba814181a2d459174581348b58ff14df7d62f12abdc6e5c0c9b98e4d52924a0b23b9fcc58003a28c26060304aa3357c080229b6e64cad331ad4d7e35d84c6c0c375571d56b33fb75012a91e966060ad3024111a3762f729c54ee1731a098219190c498018286c506f15e3aacfa7f6ea01bf88)).1
private def s46 : State := .scan 510901425 1019403938 661 2
private def z46 : Certificate := (decode 4096 (inflate 132 0x604aa900c9dc4e17290c4800106988051f7183978a2ff5d8000d268b0328b2e00474070c634be357b0043806017565e10b011e42120cb1fe29befac5e2557b8dcb8193731cec01b66f4064ab121e4007f10c482ed3a8758000188e9836d2aa4032771385ca431200059e0b255fbdeb218c0cca412f83504011c01c840c06a641b92308d4b729350003ee3282b8f9febb891f61f04)).1
private def s47 : State := .scan 542503575 1081816424 823 2
private def z47 : Certificate := (decode 4096 (inflate 118 0x31de94d324d45184c0c06095466af81004536cc15ed96505831cac1937a8803d75c8b5320d09064b63546970022e3dff41e851a18693ce8683514610a865db56060f4170b06007aeb916a641a120c96c6a8d2e3d54e10c30000fce8683514610a865d830de80c2187f130480610ef953217f39221a0c00877ca99cfe7483b6ab079be7907)).1
private def s48 : State := .scan 542503575 1081816424 751 2
private def z48 : Certificate := (decode 4096 (inflate 114 0x29912f8e733b6c91e966060ad3024111a3762f729c54ee1731a0985d505e3ab00d12f8e733b6c91e966060ad3024111a3762f729c54ee173184985d54ae3aae9630000c21764e454401ebae45a9906848325b1aa34b80117b1eda3406aa4925056ac302c9c8a8803d75c8b5320d09064b63546970022f638530dab0494201bf88)).1
private def s49 : State := .scan 542503575 1081816424 691 2
private def z49 : Certificate := (decode 4096 (inflate 119 0x4c43109a820e96309300323a6b0c4a3f5a6043315a499482ed3a8758000188e9836d2aa4032771385b0cf52c92c963a601845a6350430023babb765285a4f3a1a0d451842a1976d5cec60c6a098240038f8324e189818c0d669671d57a401c4a19a5feec3280c98f9a4030877ca990b9746aaf750349c01558ecd90111030dfe1c756060c3f9)).1
private def s50 : State := .scan 542503575 1081816424 661 2
private def z50 : Certificate := (decode 4096 (inflate 94 0x311f8355a6712f8e733b6c91e966060ad3024111a3762f729c54ee1731a098219190c498018286d0a16c00001aa9ed94165a73f007a23f06ab4ce25f1ce676d923d2cc0c15a604822346ec5ee538a9dc2e634130432321893003050da142d8138f6ca0ea4fa73050f79)).1
private def s51 : State := .scan 542503575 1081816424 631 2
private def z51 : Certificate := (decode 4096 (inflate 104 0x6180e250cd2ff76194064c7cd201843be54c85cba3557ba81a4e00aac766c8088d5e3ff88357d812e00002826007c3fdb285d8fddcc0a820e2509ae51c610bb2722a200f5d722d4c83424192d8d51a5c008bd8f6d1a0349a2c0ca2cb8011d01c318d2f8d5ec010e0183e1fed9415998ff5dc186f79)).1
private def s52 : State := .scan 542503575 1081816424 601 2
private def z52 : Certificate := (decode 4096 (inflate 131 0x4ad8196ef4a69926a28c26060304aa3357c080229b6e64cad331ad4d7e35d84c6eae00b00328e300f71e4ae82fe3c6126006474d618947eb4c08662b4932905da750eb0000311d306da5548064ee270b948624000834c656c7e3c955805c801a25f1ce676d923d2cc0c15a604822346ec5ee538a9dc2e634130432321893003050da142d800093ded806f2afb65189a73180f79)).1
private def s53 : State := .scan 542503575 1081816424 547 2
private def z53 : Certificate := (decode 4096 (inflate 134 0x2251fad302198ad24ca41769d43ac0000c474c1b695520193b89c2e5218900020d3195b022f068b8183d5392c956ed7acc1a156a94d324d45184c0c06095466af81004536dcc995a6635a9afc6bb098dd5c01600651c61128f66e09289415c14ff5dc6a7729b566a63cc8881a2d459174581348b58ff14df7d62f12abdc6e5c0c9b98e7600db3024c00a119f2f2592af52f59830ddab3c)).1
private def s54 : State := .scan 542503575 1081816424 487 2
private def z54 : Certificate := (decode 4096 (inflate 123 0x45800188e9836d2aa4032771385ca431200041a632b6045e0d17034ae371e9599e2bc76e83eb26088e92c70a865db573b1831a82609000e3e0c938626063034ad810d8cd0c0709004840d3bf45d4070b95608f52592aac8e7f6ea000d26a28c26060304aa3357c080229b6e64cad331ad4d7e35d84c6eae00b00328e3089742406f9e4a2506c37bed63f9)).1
private def s55 : State := .scan 668912175 1331466368 463 2
private def z55 : Certificate := (decode 4096 (inflate 93 0xc01c8eb5cb8b49fbf1401e2d8d4ca581a4df29c4a39c18034c2178d9f74e13866356c011e9366e0907434c018008542a6b278742e3f1186ce20e560049a7dd384e1a3637f82c0073ee9c270cc69cc93de0390d5f31f93049e1d0b3d52961413037954ac1eaf60107)).1
private def s56 : State := .scan 668912175 1331466368 397 2
private def z56 : Certificate := (decode 4096 (inflate 113 0x14d8c4aaad1e8d51fa7699744a5418bc5263a60184298603894334bfdb69873fed2eb5e9cc08e863592fa6a1a610bc6cfba709c331ab6008f49bce8389426b9471857a49282c52e1542c9c82e709adc9a7d5f064361c18987a23f06ab4ce259b824a0b030906e40723ad72e2d27efc50078b635329606935806f0392b0cfb04)).1
private def s57 : State := .scan 668912175 1331466368 337 2
private def z57 : Certificate := (decode 4096 (inflate 106 0x2915b8b58a2706954db191dcac5a62c08f80e3faab566a63cc8881a2d45917458138944a0ca0fa76e8074586c8643578531a0d73df44223e7c643819bc9bfa265d6a1802ad1d889ea0bc7558bb2006895262106834ba4357a049a1919a2c7f4bfc3030e472b6065bbd29a60183d53e3aaced90060c0c3f9)).1
private def s58 : State := .scan 668912175 1331466368 307 2
private def z58 : Certificate := (decode 4096 (inflate 126 0x25536c64772b1698b023e038feaad59a98f3222068b51645d1604d22d63fc537df58bc4aaf71bf9ffa51282b891febb064361c18987a23f06ab4ce25f1ce676d923d2cc0c15a604822346ec5ee538a9dc2e6341304323339b8ca250563c3fd760c000c2b716b144e0d2a9b6323b958b4c5811f01c7f556acd4c799110345a8b22e8b026916af4a250dc1fbb98f79)).1
private def s59 : State := .scan 668912175 1331466368 277 2
private def z59 : Certificate := (decode 4096 (inflate 119 0x32d923d2cc0c15a604822346ec5ee538a9dc2e634130432321893003050da142d800093dee3b2fa5cb80122ae8025430de572474caec243147a0002733d944a2506e57d3aefaab566a63cc8881a2d459174581348b58ff14df7d62f12abdc6e5c0c9b98e7600db3024c008a42a28189345e0c06a6a00c1d00c19d552592c957897ac8300f79)).1
private def s60 : State := .scan 795320775 1581116312 337 2
private def z60 : Certificate := (decode 4096 (inflate 99 0x18e0d0988c8c1932d64be9a869842f1b3ee9c258d9b9475e9309faf463d94ae5161b2190c34df71839626156ec52653e688803d90a8537a0b08564325430d5cc2a20689526214f5542159310c436236130543061e964762361305410c3dc41823d1a1852c6f035642831398073a7107)).1
private def s61 : State := .scan 795320775 1581116312 283 2
private def z61 : Certificate := (decode 4096 (inflate 107 0xffb11b0982a18301defbf5b8b58a2706954db191dcac5a62def8495622fc78c0017acd6061542c9c82e709adc9a7d5f064361c18980cdab0494158b33f98c2ba1469741a860391d6b971693f7e2803c5b1a987a82c9560cf7bcdc190dc54c2add8a4ca7cd11007b2150a9ac9e1dc6e7ca0d89f7731dab3c)).1
private def s62 : State := .scan 795320775 1581116312 241 2
private def z62 : Certificate := (decode 4096 (inflate 101 0x60efd6e2d6289c1a5536c64772b1698b023e038feaad59a98f3222068b5164406aa493da5e41cfc3c3c84cd61542c9c82e709adc9a7d5f064361c18987a23f06ab4ce25f1ce7ccabed2b3567f32d64be9a869842f1b3ee9c270cc6ad8023d26f3a0e2509ae51c6779924a0fc5f7730cfb65)).1
private def s63 : State := .scan 795320775 1581116312 211 2
private def z63 : Certificate := (decode 4096 (inflate 96 0x903032dde94d324d45184c0c06095466af81004536dcc995a6635a9afc6bb098dd5c01600651c6112e8726c9c90c4e7abed942c17eee604b83130f447e0d5699c4be39ccedb247a598182b4c0904468dd8bdca7153b85cc68260864643126004e24928941d09f746f1e1ef79)).1
private def s64 : State := .scan 826922925 1643528798 331 2
private def z64 : Certificate := (decode 4096 (inflate 92 0x64371530ab7629329f344401ec8542a6b9b9241cb18bcae4f5730a881a25498841a0c314f65e10ac86c8061119183265ac97d350d3085f7610aca2e6b030aa164e40630f45610b08880181d8a4ca7cc67cbac1811d0c6b25e014f54d580698547baab981ec7b07)).1
private def s65 : State := .scan 826922925 1643528798 277 2
private def z65 : Certificate := (decode 4096 (inflate 105 0x14cc9eae61510344a93108341a5d21abd024d0c8cd163fa5b44164aab6e6421933c9eae61510344a93108341a5d21abd024d0c8cd14303dc44a0b667a70628fc2b1fd7a31eca5728b0d90c86af0a6341ae6dea2495744f7bd41078bcae4f5730a881a25498841a0d2e90d5d8739814a145d90601dab3c)).1
private def s66 : State := .scan 826922925 1643528798 223 2
private def z66 : Certificate := (decode 4096 (inflate 105 0x11184d6e2d6289c1a5536c64772b1698b023e038feaad59a98f3222068b51645d16001a71289417c873fcc8f0c060a860c077befd6e2d6289c1a5536c64772b1698b023e038feaad41837cf7daebec81d1f1698b03b14994f9a2200f642a153593c3a171f88c36b4609886213fa924a0e05f7731dab3c)).1
private def s67 : State := .scan 826922925 1643528798 193 2
private def z67 : Certificate := (decode 4096 (inflate 120 0x85cc799110345a8b22e8b026916b1fe29befac5e2557b8dcb8193731cec01b66049801148545031268bc180d4d40183a10c064b60d206000e24c0005dc071f834280712600dfe12592c955a4dc81ee55738f49bce8389426b9471842ec9c8a8803d75c8b5320d09064b63546970022f63db4680d268b0328b2e004740767964964aad44e400f79)).1
private def s68 : State := .scan 858525075 1705941284 313 2
private def z68 : Certificate := (decode 4096 (inflate 93 0x18c6d26f59ac0c2a8593905ce135b1eca39d2be242ba1469741a860391d6b9606b441610b001d26f59ac0c2a85939018c06d58241d01c4e97aeed368c4a860c3bcc90ad4cc9eae61510301adff0564325430d5cc060c6b7c1559310c436221e81c74c29e552b2bd24)).1
private def s69 : State := .scan 858525075 1705941284 271 2
private def z69 : Certificate := (decode 4096 (inflate 101 0x14d41cc2add8a4ca7cd11007b2150a9ac9e1d0b8fc461a0c19b567b282b8667f5db042bd7769b46255568f46a8fd3b4cba252ac1458df3d941654f4e61e2f2b93d5cc2a206895262106834ba4357a049a73659415d933f9dc4c0120e242ba1469741a860391d6b971693c81bd1592b0cfb65)).1
private def s70 : State := .scan 858525075 1705941284 211 2
private def z70 : Certificate := (decode 4096 (inflate 109 0x117934fabe0c86c383130f447e0d5699c4be39ccedb247a598182b4c0904468dd8bdb0e2fa8944a0d60fa70306120b9c26b7269f57c190d8706261e88fc1aad33897c7399db648f4b30304e209ed2bb767f991e1826b0aa164e417384d6e4d3eaf8321b0e0c4c3d11f8355a6712f898c1e55f6a57b207418181bf9)).1
private def s71 : State := .scan 858525075 1705941284 181 2
private def z71 : Certificate := (decode 4096 (inflate 119 0x18e8dd8bdca7153b85cc682608646431260060a1b4285b000127bdc765f4b97002455d004a861bcae48e995d848628f400045e5663a6a0e2d47a049800cfb2ca251284fafddcc171c326fe89975a8600ab476233b61c5a0d12c0cca412f83504011c01c840c06a641b92308d4b729350051e6c80064ee535c84e96a904f6ca0e6cfba3780f79)).1
private def s72 : State := .scan 953331525 1893178742 277 2
private def z72 : Certificate := (decode 4096 (inflate 107 0x69b1b49bd66b030aa164e41739cc3e49073707ddcc3003028721c5e5727ab985440d12a48c51ffe8395ab182a3efa13119183265ac97d357b3c83f398109dd7f2b803fec46c26fb2c1d0c008fc46c10af5dda6d9f9215bf10684c46460c996b2a92440713a5eb631ea94ab00740314fa22c22200679573f24)).1
private def s73 : State := .scan 953331525 1893178742 211 2
private def z73 : Certificate := (decode 4096 (inflate 108 0x934266d189555a3d1aa3f4ed32e894a83178a4c74c0308530c07128669403b1e3b497edd40446460c996b25f4d434c2178d9f74e13866356c011e9379d1f249437bb37047c7e2360857aeed368c4aaad1e8d51fa7699744a54186f52a4ac51fb75070e8958615c2b1fd7a31eca5728b0d9083e505708cfcfb04)).1
private def s74 : State := .scan 1016535825 2018003714 271 2
private def z74 : Certificate := (decode 4096 (inflate 97 0xccec871795c9eae61510344a732483a03611686e2a6156ec52652189ce220e560c4ee5306aed8215ebbb4da30c01bc170b2b064de15c2b1fd7a2c31e9560f11a3efa13119183264c78acb1560c000c375fcae00c039f8220375fcae00c3dcd56436403088e6d0111b3aac7bd5)).1
private def s75 : State := .scan 1111342275 2205241172 241 2
private def z75 : Certificate := (decode 4096 (inflate 89 0xc6186aa0d5db042bd7769b462555667f560e740fbba3b0e01fde8fbe84c46460c994cf9f0730676438bcae4f561e81c2186006050e438bcae4f0552839601800dcc871795a58de591e00483890a8f0f6e2860047e23f2a7d115800e20c0df02ebc5f5124)).1
private def s76 : State := .scan 5267025 10402081 241 3
private def z76 : Certificate := (decode 4096 (inflate 85 0x393c5f4d8da4c38195492203611686e280cf59273b910a89d2ed17f958326f0a89f3f9cc084d99560c00baecd058ef3361161ec126e60b53057b3c2b563043d2af39bcad7540d572b305a9bd4a8e80c306f2a960dfdd584a80eacaf2019f3d)).1
private def s77 : State := .scan 5267025 10402081 211 3
private def z77 : Certificate := (decode 4096 (inflate 112 0xac3028721c5e5727ab985440d12a4c420c7a92b487edd4f3cd8e9f8aaac00cfbf31b95a6c6d26f59ac0c2a28336adc60e563dd3a835c8fdb213bafe570060f8041cc19d90e2f2b4b180df0a0cac50a2d0dc54c060cf87c90c0308d0c22d0dc5019eb042b4262d0d9b23e7bce95c6c6f155580227382b5a258b36f1e06f79)).1
private def s78 : State := .scan 5267025 10402081 181 3
private def z78 : Certificate := (decode 4096 (inflate 143 0x48636c08b49fbf1401e2d8d4ca581a4d6098d410c008eeaedd94a1693ce86835166261754b38ed00fbdccebc0bbaa2ac0783180e8170a306f4456318f6c0857428d2e8350c0723ad72e2d27efc50078b6353296061edc650f6ec8023949bd66b030aa164e417384d6e4d3eafe946f4a92abd27a277e3abec084eebf95c01ff62361305430603bdc821d6f554956c8fc7c29829f555fc0c0740b876315563780f79)).1
private def s79 : State := .scan 5267025 10402081 151 3
private def z79 : Certificate := (decode 4096 (inflate 154 0x2bc3c7a58d31ad4d7e35d84c6eae00b00328e30897439364e486031d2a821b490d8cc7c00308a0001955aac3a76308a7c4c067e3c9578a3c81ed803fa22b44f8f67e39e2800043ab11f9d7d615da850600c0690c1a1937184665b260041ae603b75ba1520835ce3a180c0053d2592bd89f591f3f61e5771d38ce8f0f1fa031d6f00cf06301b01e11b1ba018fbd59801bc033c18c06c07846c6e83a9411307806b85180f01ca5bc7aa9aac6f79)).1
private def s80 : State := .scan 5267025 10402081 127 3
private def z80 : Certificate := (decode 4096 (inflate 149 0x15e03ee08f8bc1a40c001c498000bb80e3f068500e24c019b5609073825e7e1ec73c263cc8881a2d459174581348b58ff14df7d62f12abdc6e5c0c9b98e7600db3024c008a42a28189345e0c06a6a00c1d0860325b0690300071260002ee030c53e072592c955ccdc807e0ab12fb7500f01e44c1ae08530578783783e1f04494fd806f859e03dba78505bc3c1ba7a58eeb91be8ede019e0c603603c23637f7819eb244a4fdbf0f)).1
private def s81 : State := .scan 5267025 10402081 97 3
private def z81 : Certificate := (decode 4096 (inflate 176 0x1e035c11e0f06d87a461d140cf003a3e420678b8214deba87a02ab518ff1e03d30cdab3c6b27e9cc6a38624000834c656c0b7fc15e447fb750120aec2637570058019471859b0ace1fbde22073f65e10bc57bdccebcae83c3c0c18185c2814037a473161ea0dc179fd265c0000504c1f118710613501c6b8558604a8c28fff41ce2279f8c3050da142d800093dee3b2fa5cb80122ae8025430831be1f282d3c5febb0600c0eea554215c53ac98cf061752a9ac3f6ea6d82bc3c1be56f06f73ce81f773300f79)).1
private def s82 : State := .scan 2375100225 4660979363 127 3
private def z82 : Certificate := (decode 4096 (inflate 116 0x90da4c70661ea0ae6ba70c25e0c33c0d625f6ea0019759cc08bc2f7730e2c038b80254c6e7f5e1a0c01d9959100f2ac7b712b06221d386e1bf53d2d13dddd386e18df3d2b50431981ec08c12d0037a02b06307a94ab0042bc6c0fca1a0d0d630073fd7868f6008619d4a0480e646d803781c758c3d2ac5365cee4b795aea5530dab3d)).1
private def s83 : State := .scan 356717925 712017362 1097 2
private def z83 : Certificate := (decode 4096 (inflate 106 0xc120850023803908180d4c83724611a96e518c3db8c1d00600047007210301a9906e48c2352dca318f505c2cec180301c840c06a641b92308d4b6681e8ae16570698d6a6bf1aec258cf5839836d45970023a038631acd055800e7d2abdc6c6eaabfc1a620c9d8c53d4a584ad80061bd11580300a3ecb07)).1
private def s84 : State := .scan 356717925 712017362 1033 2
private def z84 : Certificate := (decode 4096 (inflate 117 0xc994825f06a08023803908180d4c83724611a96e526a00001bf112830474312097c1a82008e00e4206035320dc91846a5b949a8001f3c9463181348b58ff14df7d62f12abdc6e5c0c9b98e779b9416061f8b1eda3406934581945970023a038631a5f1a0c07a2b2c842c21c0693802ab1d9b20223578ffe20d5f604b807a89241d3f04)).1
private def s85 : State := .scan 356717925 712017362 967 2
private def z85 : Certificate := (decode 4096 (inflate 117 0x3a33026916b1fe29befac5e2557b8dcb8193731cec01b66059a0b255c80f2141c0cca412f83504011c01c840c06a641b92308d4b729350051d8287cbc9566f7ac8630332904be0d410047007210301a9906e48c2352dca4d4014760a1fe12573b7f1f499746aaf750349c01558ecd90111abc7ff106afb025c0000062a9049475cfb04)).1
private def s86 : State := .scan 356717925 712017362 853 2
private def z86 : Certificate := (decode 4096 (inflate 131 0x46431260060a1b4285b000127bdc765f4bf9c920e56461fddd29908180d4c83724611a96e526a00a3cd9000c9dca59e55941e88f3f185a6635a9afc6bb098dd5c01600651c61341e9565057221fddcc300562656998d6a6bf1aec2637570058019471801b65282b260feee61fc460c6a098240038f8324e189818c0d2b60436334301c240121034ec6139824a0ce079fed8fbfe)).1
private def s87 : State := .scan 414564075 824441156 367 2
private def z87 : Certificate := (decode 4096 (inflate 110 0x24306cd6061542c9c82e709adc9a7d5f06435bd1592cabebd18f652b94586c8643578531a0d7363aaa4bac0180ffb11b0982a18301defbf5bb3c1610b06047431ac97d350d3085e362c678ac216018a4ca7cd11007b2143037c1cb030906e40723ad72c0d5482444015ca2c340eaabf832b0c08f01e06b06033cab07)).1
private def s88 : State := .scan 414564075 824441156 307 2
private def z88 : Certificate := (decode 4096 (inflate 114 0x265ac97d350d3085e367dd384e198d5b0047a4de741c4a135ca38df8edc5fb750c03fec46c260a860c077befd6e2d6289c1a5536c64772b1698b7be125588bdef37ad7aeed368c4aaad1e8d51fa7699744a5418bc5263a6019b56e3282f39e9d09faf463d94ae5161b2190d5e14c6835cf7d108880c028fb8ca11dd98d0c0c3f9)).1
private def s89 : State := .scan 414564075 824441156 271 2
private def z89 : Certificate := (decode 4096 (inflate 104 0x905ce135b934fabe0c86c383130f447e0d5699c4be39ccedb247a59818018336adc7daefec81a1911007b2150a9ac9e1d0b8fc461b5a304c43109a820e96309300323a6b0c4a3f4f82f1dc6bf6ea7ac550c180ef7dfadc5ac513834aa6d8c8ee562d316047c071fd54bc02eaa271d5616c803c03b2)).1
private def s90 : State := .scan 414564075 824441156 223 2
private def z90 : Certificate := (decode 4096 (inflate 108 0xab50ed923d2cc0c15a604822346ec5ee538a9dc2e634130432321893003050da142d800093dee3b2fa5cb80122ae8025430de572474caec2431b2944a2507057dd1bc7878a0c3130f447e0d5699c4be39ccedb247a598182b4c0904468dd8bdca7153b85cc68260864643126004e7ab28941b09f4e3c6a5bf3c)).1
private def s91 : State := .scan 414564075 824441156 193 2
private def z91 : Certificate := (decode 4096 (inflate 105 0xc6ab482394785062ee030c46a2f4d40030015a3043580c00654107dd92ba5dfa2778026a008a6db9932b4cc6b535f8d76131bab802c00ca38c225d0e4d9392180c74aa086d2436331f000c2280006556ab0e9d8c229f130182775fb6f33970b00628195041c6a771d6044fb72592c964ab441e400f79)).1
private def s92 : State := .scan 21297024225 42290083843 277 2
private def z92 : Certificate := (decode 4096 (inflate 98 0x3611686e2a6156ec52653e68880ea524839e83eee61801814390e2f2b93d5cc2a2068943182ea96616560c9bc2b8563faf463d946f51210ac8541abb60857aeed368c30ef307e74af890ae851a5c0c9cff8c10dc54c2add80c1bfaa58aed1fa018a7d2a55f5030f6ca83830f73f24)).1
private def s93 : State := .scan 27081639225 53644887037 163 2
private def z93 : Certificate := (decode 4096 (inflate 87 0x72215c2b1fd7a31eca5728b0d03c56598538642839ecec871795c9eae25dbe6e143b598330e1b9ecec871795c9ce67b072bbae9dece067b3b21c59819f028395bf1c5d845a1acf8395b75219f75a7371ebc9e2f4d754555932cda18029e552b2bd24)).1
private def s94 : State := .scan 33560408025 66348775759 127 2
private def z94 : Certificate := (decode 4096 (inflate 85 0x135cec871795c9eae615103448306feac1cba07a746677a3d7eaa0d5d0187a89085e17dba818c032ebffef4818d5e839ff0800dc5d7ffde67c3e0eac9fedb7175ffc8b512440467d52799d520856e58036e06f0aac0113858de2aab061851ffe)).1
private def s95 : State := .scan 588102525 1161712538 157 2
private def z95 : Certificate := (decode 4096 (inflate 107 0x3352de07e1c06c0c01e3d3920f3c5cebc0f0f60e5c27bb9829eee305dfb53c07b121e781e352de1e3dd0f088ef8f47affd7f8cdfdc37d00d4fdeab18122e3702126fb8958c6075e3dd02e0c3f7182e36f7355803e3701eb3c2b18f6a780f6243cf3a9408ac0cac4a58dcf333c0180f1ebbe0058033d9eb04)).1
private def s96 : State := .scan 588102525 1161712538 107 2
private def z96 : Certificate := (decode 4096 (inflate 122 0x215c2b1fd7a31eca5703d03842e89ef7333c2772983576c10af5dda6d18600de0b085730f448019b3efcde0787bb9a1781e01f70403c5c1c2b1fd47b3d83b6a7e18e067b3b21c5e5418f59e41cc4bf5d8c377c5d845a1ac14f40e10ae0bbdcccf09966367aefb8f4ab072bb4ee81bf287b000740b9d79d403a3c3c3d71b3cf03c03a7a71076a4fcfb3c)).1
private def s97 : State := .scan 645948675 1274136332 131 2
private def z97 : Certificate := (decode 4096 (inflate 106 0x299a7e37033d2ebcc90b04f773300730ce6eed70eb7fc15e477b999e1638776ab1296307a58b30c3c7dc1e78624f01e03a79e7e5af410c1a1ee305dfb53c07b123dc415819a96f03f0e0360601eb04407d98d4d755296600f1b1e88ac6048a173987965181ec001f3e56a60dd54b30cbbc7a5547999eb04)).1
private def s98 : State := .scan 645948675 1274136332 97 2
private def z98 : Certificate := (decode 4096 (inflate 124 0x7ed5e01ec4805c6c1778f0310988c8c1932d64be9a8698030c7a89241cb487a731a0d5fe442b8563faf463d9467c920e7f5faec6e8d706a7cb8703a030078078781e7830302f59ac08cea504839b57ebb01c3239fbe442b8563fa8183d53c2bd744bc95fd27dd684ee80c3db2c1d253f600632478b82f01e0367df9bc0f0f77342f03c0795508695c8fb02)).1
private def s99 : State := .scan 703794825 1386560126 107 2
private def z99 : Certificate := (decode 4096 (inflate 103 0x78f47afbe500cf01843eae46f9867377c56303e0e61c20c21a7bc963bd2de3db01e03cccdc32eb20fb75028cabde371753d4b15641d120500c6de7db0c61cfc10ccf0b1c3bb40f9e958c61e1e6a5bc0fc383e7a830f1e3a8075e66688ac0cb8fca1e79de4b10661ea1300619b54ac60379657b88)).1
private def s100 : State := .scan 9641025 18737299 97 3
private def z100 : Certificate := (decode 4096 (inflate 131 0x7b4932bd6598f01bf96dee6618078f1e96f0f2fde50f602a90431f0c194c85cba606303f81b5a25e0022346d61eaa6ab18018f1e96f66cb10b18a7a02ab98ce4aa9b67d94ad5888d1a670661d4a08b5a746c0119030de2ab063c0d59351844a20c6de33e0856378021976fd4f0ac60067501f002c030c7524c1ec6f0356433e5db552b2a8595e0003037552b5d4aa59805df02)).1
private def s101 : State := .scan 9641025 18737299 73 3
private def z101 : Certificate := (decode 4096 (inflate 185 0x171b0c0749bd66b030aa164e417384ce6e3072e29ee912aff2215c2b1fd7a31eca570067a96614419030b9d02e75e7500e8f0f0f5c6cf3c0f00e9e79b037fba939be7907794fc628cf57ef910a89d3e2b8542e8979705e03c06cfbf3781e1eee685e07807dc101d487c1cf7840fc0d62e14780e619cddf158c3d83ae27ef141c262332cc6cc0d4fcbabd0ef7a14868d33d3830df8888c7e0c6780ab0067a561eea5042ca0c071a84c3bb5eab3cb15c877b99d1860bb4466598a657a09d7a746c0119abc787b3c88c7cf4cf821983f0f)).1
private def s102 : State := .scan 9641025 18737299 63 3
private def z102 : Certificate := (decode 4096 (inflate 95 0x3cf0f38752e65ac97d350d3085fcabd0770f64607e80aad86f730af2fcc0a041b83de9071215d0a34b87b8883974deee67c322fc5d845a1b8a0378610be2fb753cf36058e1ddaf545a73fe35612d660bc6e01f884044665983d529572199503c2c38b03caa67f82ccfa55)).1
private def s103 : State := .scan 9641025 18737299 53 3
private def z103 : Certificate := (decode 4096 (inflate 176 0x3a79e6c00c4ba4357cc3d608cc1fbb987328fc46c10af5dda6d189555a3d1aa3f4e3e7a92ba47edd40c618109dd7f2b803fec46c260a860c077b904383033a94a0b0c7a71fe7a79e1b053c1e3c3022d27efc501fd53a03ee8de3c05dd5035a8fced1107835c28caf18b87e40f0c32720b9c26b7269f57c190d8706261e88fc1aad33897c7399db60f679ed3137ddd4085cba0d4301c8eb538921e8beee66b850730ab7629329f344401ec8542a6b278742e3f1186d68c2eae6c95d63f6ea3f505f0faecfa55)).1
private def s104 : State := .scan 9641025 18737299 41 3
private def z104 : Certificate := (decode 4096 (inflate 139 0xd8d061ba3c1ae01807836c300b8f7dbf8883e96067806f583c1baf6e3072cbbddccd73af03e7eda3a744e01ba3c3d0933bb43f8f18482e709adc987b712b2f67f1001d1a3d94ae5161b21908186f03842cc5f8fde57007fd88d84c150c180ef72060af67b072b8e67f13ad70ac7f5e8c7b295ca2c36436882e14499001c9c196c84eebf95c01ff623613054306039cf560eb8ec83dab073a6106338)).1
private def s105 : State := .scan 5100102225 9912844363 67 3
private def z105 : Certificate := (decode 4096 (inflate 143 0x6f583c185058d5e674fe26000c65a55e219b56e2e49fcb69a838365a552fb4415615af1ca98d39c47bfb558619eaa6abb18322803b32b22c6f2ae7e48e1ba4d615b3938dea6b92fb770714f501a9f7f5cd67720085ccf4fc68947866d5921d3096b305e2c8f59e162619cf9d94c10a8e4e61f11034e24883834ed8732bd659bde05cafced820006220c6a7c5560c1d8c0d57066180031106f405574f8ad00df3c)).1
private def s106 : State := .power 18225 33883 23 2 3
private def z106 : Certificate := (decode 4096 (inflate 181 0xf1e3c51ae01bc60780fa7d1158677b99d1e1e183050e867846c011b883053d035f97dba86b765a552f0619efe69accfb71759cc10bc4f7774e1b868a0cdab04e7480c7c6034e6ca6096801815e8a00dac7a842f87e762fc0d82f7331e2406f006fe126f0f7c81ae363c60780678438f01e84bc0311fc7558f4eb67d66120caa1c9cf3f98b028e308974393646f65dd64fac830070b600024f7b8ecbe972ed25e60e6913cfe255f604b80000a0983e230e20c26a033d52a10af023fdbb180c01dd5bd92b5d7edd4f9581ebb)).1
private def s107 : State := .scan 475143975 944386976 331 2
private def z107 : Certificate := (decode 4096 (inflate 89 0x12be242ba1469741a860391d6b971693c819f282c62f2b93d5cc2a206895262106834b87bfe8398385218366b030aa164e4173f0c21615af5dda6d189555a3d1acdc1cb030e4983030aa164d9fd52b0623e0384cda312afcf5e8b4301f8559491baac7b07)).1
private def s108 : State := .scan 475143975 944386976 277 2
private def z108 : Certificate := (decode 4096 (inflate 105 0x1496180ffb11b0982a18301defbf5b8b58a2706954db191d31de609283ba7ddccf867428d2e8350c0723ad72e2d27efc50078b63532960603552092847766571f88d8215ebbb4da312aab47a3547e9da65d12957864aaf49d64c120e242ba1469741a860391d6b971693f7e283db2ca1c5d90601dab3c)).1
private def s109 : State := .scan 475143975 944386976 223 2
private def z109 : Certificate := (decode 4096 (inflate 108 0xabc298d06b9efa2111f3e321c0cde4dfd132eb50c01568ec4676c38b41a2581994825e0cb44964aab1c1fdba9e79b1d1860a860c077befd6e2d6289c1a5536c64772b1698b023e038feaad50c30baaa7c75b9bf1fa963a3335818550b2720b9c26b7269f57c190d8706261e88fc1aaccfeaca0f05f7731dab3c)).1
private def s110 : State := .scan 475143975 944386976 193 2
private def z110 : Certificate := (decode 4096 (inflate 120 0xdb43315a499482ed3a8758000188e9836d2aa4032771385ca431200041a632b6045e0d17034ae371e95980c109fac4a8b1e850c0015f000c2db1c01c9c015fd2d3500189c7b65128369bee8dea6a1a9606935826350430023babb765285a4f3a1a0d451842a1976d5cec60c6a098240038f8324e189818c0d2b60436336ff84964aac64e400f79)).1
private def s111 : State := .scan 567107325 1121459534 173 2
private def z111 : Certificate := (decode 4096 (inflate 108 0x306e2ebff8ecbc07a883b327ec09171b819ecece20e6618624f01e03a79e7e50f639ee8fdabc03c7bbcc90ad3a065d7ff226ac90ac63da9e03d890f3c0f1a96f0f3d2de962b03006d9eb81861756f59ae00c07b121e781e352defc98032efee305c6cf8115819adb32b1bc038fd50cc060f2a998607a9587b88)).1
private def s112 : State := .scan 567107325 1121459534 137 2
private def z112 : Certificate := (decode 4096 (inflate 105 0x19ecec871795c9861bd44842cdbedd4db03c5cad3636937af0e146ba24603ee08f3c63ba81e3db05c03ccc80241c485478f54a84396e40c0f01d3cf3f287b1cf747ed5e01ec4d1f7c18d941cac4ba718f6a780f6243cf03c6a5bc3cf4b030e3c90c686f03842fd3edd40a3377c5d845b37073be1063b2)).1
private def s113 : State := .scan 567107325 1121459534 97 2
private def z113 : Certificate := (decode 4096 (inflate 172 0xb850030877ca990b9746aaf750349c01558ecd90111abc7ff106afb025c0000504c1f118710613501c6b8558604aa2323060c2251385c76430b004500d1a0349c612185c7c0758180187b00f6ca2506b37dd1bc308a00f16c6a652c0d26b04c6a08600477576eca50b49e74341a8a3085432edab9d8c18d4130480071fd29eaa72592aace87f6ea79e10b9741a86030f5fd659030030f00fb8201e2e0e158febd18f652b945868053d1596615e1908977a41c4857428c3147c0a0e5843dd03f65)).1
private def s114 : State := .scan 25765065225 50849336239 97 2
private def z114 : Certificate := (decode 4096 (inflate 95 0x4337d0988c8c1932d64be9a869842f1b3ee9c258c3d814a0ae899fbc50c18ef483890ae851a5d06a180e475aaa4920e88ecdc101e8cc6cf5d6eca19e2b086b5c8315599e9f8dc08499fe0aca2e5a55e2edc56ff2199663663db8f3a4063e301b9e808c80c7b002c18c7bd5)).1
private def s115 : State := .scan 659070675 1298532092 107 2
private def z115 : Certificate := (decode 4096 (inflate 105 0x3ed7abf618919850f01842c53edd4db021ddaf57eedf15962ad13a2400c0f792c77a5bc7b603c07999dace24874c24caf596954bc186fea9e309310c5eb2d2a060df7aac6f486619c881be0898c963bd2de3db0dab3c30687b8c177dc288ab031e3a8075e57baf0db42b1803147954ac60379657b88)).1
private def s116 : State := .scan 659070675 1298532092 73 2
private def z116 : Certificate := (decode 4096 (inflate 157 0x741c5a6350430023babb765285a4f3a1a0d451842a1976d5cec60c6a098240038f8324e189818c0d2b60436334301c240121034efd0f59e7b6508b1fbb98f18c54c2add8a4ca7cd11007b2150a6357a09072ea9ee90dd541abb60857aeed368c4aaad1eb3cb30a60c8185c60367df9bc0f0f77342f03c03ee08078b81ef83b1b053d4a842b0aef78a7abf7c88570bbb085a17dba9b67e1c06c0c01e3d3920f3c5cebc0f00d9e797063acd08775c8fb02)).1
private def s117 : State := .power 15327225 29512093 61 1 2
private def z117 : Certificate := (decode 4096 (inflate 119 0x5c2bca4c4c6fb48337957e1661e1ee8f0f1e3a8075e3dd02e0c3f7182e36f7c1f1720c4418dbcfb61a2837962ad03a25e5f9bc0f3c3c7dc1e78624f01eb34159d597833cf060064b6350960a7afecb7b9981ae75e44f493260a3e087ee1b0d9f871e01d3c3d70baa88aca1d329f036619d78f00f1e2bc56060c00d685637802ea558de94ab)).1
private def s118 : State := .scan 15327225 29512093 67 3
private def z118 : Certificate := (decode 4096 (inflate 136 0x1e0cd810cbb4461b6782ab55edd4db3cf2e01e7500ebc3c3cf437f65bdcc6c307dc1183089441bd53598fcec6061b3cf1b9a653e88ac61b3f0e3c07c3cb151b4330cebc79d49063d2caf1ef4a61865df70400c233576f4158559780dd5a4f6ea61e0336f6087b0033a33e656af158de1e0c3c301820019e94cc0c5fabb792ca053d80b3ab0306f2aa61bccf8118d861e079be009819b58df0f)).1
private def s119 : State := .scan 15327225 29512093 53 3
private def z119 : Certificate := (decode 4096 (inflate 165 0x30f0c22323064cb592fa6a1a610bc6cfba709c331ab6008f01bf32835a7ddd20874375506aed8215ebbb3053de08431ee47861c5c01a3d7eaa0d66843bae43c78b80c00c96c6a130e8f98763e063689c679700325b1a84c3adf7f55bdccebc78484314f80ac1bcaabfcb6ebffef483890a8f01a733c839795eee99e9f8dc0cf4419f072e13ddccf0c5da2332cc4e983b1962bc0ef731b3c1e6603624f2e0064b6347aa9b3c32ef1e53018617540d563d70a05d5535633d8f52)).1
private def s120 : State := .scan 15327225 29512093 31 3
private def z120 : Certificate := (decode 4096 (inflate 192 0x79f907860f45d4070b95062532aa580e615661802230c9acee13ec89474311d307321386950c0074761c5e56609042e1b476057d81208e51e1418bb80c311a8bd35000c00568c07a82c964b25559b47f8f7cbf61e5771bed62ef01be95e4f6ea7878f1713f600590faec6ebc79bd4c1c3f4c262803c5b1a994b034980766962bca3903c71215d0a34ba0d4301c8eb5cb8b49fbf1401e2d8c7aa9c95da3f6ea3f1c1888ccb31b3d7030c779921fb083c8a4261ddaf501acf2c5584744ef1e51eed119930e7304e7473e56fda001bcab0f3d6485d5f3b18fa8)).1
private def s121 : State := .scan 12890196225 24820686703 43 3
private def z121 : Certificate := (decode 4096 (inflate 122 0x6e8678444012faa1c97ebb8366299b22eb3ddd29fc74b22036ac11a13f96d3507068831a73653043232061bc0d572186d9987167b5524881ba64a8d33d3f1a696882ab08ef788e9fa5e363ef55cef6ea0e0d0d8dd158f4a61c35801833c0e806f9e75e1ac0865da221ee6bcab2309018ebba8e731adeaa6f40d5931906e4de552b065daea8aac3f565)).1
private def s122 : State := .scan 20904075 41201728 127 2
private def z122 : Certificate := (decode 4096 (inflate 116 0x79ef258ef4b78f6c0780f333b5d4b3ffc5711d3bca7879e48f1705e03c06cf864703d9755b8744833c0f5c7a1ee305dfb53c07b7437cbaccf00d71e87b8c177ed4f01ee6b3379f66301ea6acc963bd2de3db01e0f58223c3c78ea01d78f740b9ea6b1f7079e1893c785861edae65ef035981b6af75ec00b2833c0f4aa66783d4b1f9)).1
private def s123 : State := .scan 20904075 41201728 89 2
private def z123 : Certificate := (decode 4096 (inflate 137 0x106dcc871795c9eae61510344a93108341be6559416c8f7407f7182e3c91e3000f00b9d78f00f0f03cf363a1d1e1edfbcd86c17781f9b0869dc8303ccced5e2e08cc5f4d8da4de8f54a842d4bedd4db05c187ee305c7923c6001e0173af1e01e1e079e6c743a3fc30864dc830de3db01e03ccced5e0608cc5f4d8d9cc3e0e6fc20dd0db5ccbc0780fb823cf106e0c765f388396c9eee6601dab02)).1
private def s124 : State := .scan 20904075 41201728 73 2
private def z124 : Certificate := (decode 4096 (inflate 109 0x361e926520bb4ea1d60000623a60db4aa900c9dc4e17290c480010698cad81178345c0d2b8dc7a566030427eb12a2c7a14300057c0030b6c7007270057f4b4d4006007348fd80017318a1e0bc792c95583dc80f1e281405da6d189555a3d1aa3f4ed32e894a83178a4c74c0308530c07129cf56505f0bdd03f00)).1
private def s125 : State := .scan 949722975 1868173088 97 2
private def z125 : Certificate := (decode 4096 (inflate 118 0x1e1e3c7500ebc7ba05c187ee305c7923c602cd2c56b1f1f7acb4abc50a63fc15651d1230f792c77a5bc7b603c07999dabc5d5975f07dba838d4261ddaac4a58c7a962ac43a25e06220c6de7db0dfa922027ec00cb8dbc0f3c3c7dc1e78624f6d582162172e9818c03b1a9acc071a84c3adf44599e24e6780aac628f0f1e2a860d0aa99f04)).1
private def s126 : State := .scan 949722975 1868173088 67 2
private def z126 : Certificate := (decode 4096 (inflate 109 0x38f42a14c6835cf7d1088f9f190e066f26fe89975a8600ab476233b61c5a0d12c0cca414f554964abe43d64c19ca4ca7cd11007b21433a941cae659fb78f15db042bd7769b46255568f46a8fd3b4cba24c0edd124ad91fb751e0cfa4fbad09dd7f2b8030f54f0a75d120c1914f57ef903030baa03855ce890f79)).1
private def s127 : State := .scan 24293925 47707264 89 2
private def z127 : Certificate := (decode 4096 (inflate 117 0x143af0f0f3c91e2e0bc0780d9f7e6f03c7bd52b30ee80f1e7500ebc3c3cf2478b82f01e1edeaed7e760c5f9bc0f3c3c7dc1e78624f01eaf411db743c078f1e96f0f2fde50f602d1055cafcec1b605f9bc0f3c3c7dc1e78626e25f2faec6e8601f91e07bc963b337f18078f1e96f0f5d515587943cf17540558c15e079e7522caf07b3d)).1
private def s128 : State := .scan 24293925 47707264 61 2
private def z128 : Certificate := (decode 4096 (inflate 163 0x783dbfda83c3c0f0f0f5c6c171f94f18003a0dbc78ea00fc81e0783c0e8747878f07879b0d9e01703c36b99781e01f7040600f000a86323d4fe6f1dd6bf6ea3c3c03679e5c18eb823c1e1e1e3c5c2e743a0dbc0f3c3cd8e874f3cd80f079b0fc8075e005cf257e0fdba9e0787bb9a1781e2c30ae158febd18f0f6e30731afd763740b9d79d403a3c3c3d71b3cf03c03a79e6c0dfe243c1e1e5f98f4ac2a56b3803c7500ebc7ba05c187ee305c792dfb181f0730e10635e)).1
private def s129 : State := .scan 1248029775 2447165792 71 2
private def z129 : Certificate := (decode 4096 (inflate 108 0x365a55e2e569acf850ce897bee0f3c312780f01d3cf3f287b1cf747ed6bd242b04df6b170a3357d2f1ca9bd2c605c8c0c088d1a67a70618dab7156dd00770403cfca1ed4f907b8872d3a85128831a0c67bf8c53cf3605f9bc0f3c3c5ce9e82ac26e30fb18dab3c333c2990bf9c08ac6006752ceb07aa6dab3d)).1
private def s130 : State := .scan 1587014775 3104224928 59 2
private def z130 : Certificate := (decode 4096 (inflate 124 0x1f1b819ecec863433bcc1cb02f77335c61edae65e03c07dc11e78c77503c7b60b81eb072d13ddda1781ef258ef4b78f6c0780f3327a962d03edd43432ed119966337043bf0dbc074f6d5ee8f0f1e3a8075e667c0ae37b751f2fab432edfa82160bebb8545227a49937aa6ab180cdbd8900fbaca83064dc67794c33cf2e01e579060c07c00ccf01e958df3d)).1
private def s131 : State := .scan 564975 1084256 61 3
private def z131 : Certificate := (decode 4096 (inflate 178 0x24218948325b1a84b3e08570bbb99e183c6e66e308c8f6785633bbb423c01860de552c1bfc2ccc3dc100f3f287b52cf3d41560bf3b1e3018900fb8f170a9aad66f7333dd0e9ec01e01fdc60baa94ab69bdcc6c30f07b127970775563030b9d7999aa158c2e75e3d4ac1b6f2ccf6d58175cf6d53319d3c3c1e665e6c03cbaa88af47b7536dedfe031201755116c3f3b0f062e173af1ef9f3303078f75e954ac678aacdbc3c78b85cebcccf858e80ae5a1980f2b1be00595e1e0c6c367c00cc0d7637a02c7433d8df0f)).1
private def s132 : State := .scan 564975 1084256 47 3
private def z132 : Certificate := (decode 4096 (inflate 209 0x10c6f0f06e838343582ea552bc5eddc19850f0158318f553589f5b29e060c22323064cb592fa6a1a610bc6cf99f718398d3eee66b81e01ec4805c7be84c46460c996b25f4d434c2179b9241cec1f7731d02e0c3f7182e3c91e3000f00b9d78f08b4366c8fb2c1cbc2f7735dd5b40bb75300678b85790c60bb39e5943ba9998e33ac0c29e8aacf121e781ef258ef4b78f6c0780f5d5bd56bbdba8f0db3c03ee3c0f5c7a11e62710562bbba8129064b6350967c10ae1777335ce9ec01e01fdc60bbc3d5356b3dba8f061e287371833e785940545860781acc07705e4e0b030633d4ac631ebbcaa9ea22ac6f52)).1
private def s133 : State := .scan 20088816075 39636062336 97 2
private def z133 : Certificate := (decode 4096 (inflate 91 0x45a26009071215d0a34ba0d4301c8eb5cb8b49dbcaa92ab547a271d6e25de9071215d0a34ba0d4301d9a0b0857bddee675e3c27db8baffe3b2f9c41cb64f7733e65098776bd43d9215a99a7e344a3c336adc4c10af1ca98d6f82ab36db8eec758c1e552b1eb24)).1
private def s134 : State := .scan 23346461925 45894387968 67 2
private def z134 : Certificate := (decode 4096 (inflate 92 0xe8c7b295ca2c364321abc298d06b9efa2111f3e321c0cde4dc6f1596495662f7b99d1830d845a1b8a9855bb14994f9a2207f84215843acbcd8e8140a32130eed7a87bd52b30ee8c6dacba619cddd3e58e0b91e578f30019d074699c19bd4a558f396617533e1f04)).1
private def s135 : State := .scan 542940975 1043054272 61 3
private def z135 : Certificate := (decode 4096 (inflate 130 0x232f00f1e1ee80636f2336782ae97e76b530e1b39b29a786c6c062403ee3c42d8f055f8fcec3c0344a520ce796501516181e06b301dc178f780ac0c3b156318f6de558f5d54458182b943a6030c6d59e1eb86c61e0f332f3605f9bd4a5713dba8fa6c6237dd5980229f380165029e7a99d7b023042a29130037a88ab71e3e3c1e8ab30c71d8a0de2ab3001bcaa66b4684df0f)).1
private def s136 : State := .scan 542940975 1043054272 41 3
private def z136 : Certificate := (decode 4096 (inflate 158 0xc7837cc0186f2b9ce9d0e0c4e0b24f774a67d2e896cbaf4e8c8180c3d2a985daeadebf5ee667baf07e554dbba803747831f02f776b00111a34cc7b3c2d37d7706a2c8a2c336acf0acd7774a407326f455861ef02e4fad941819e030888186f155d87dba86994381939811701eeed600e874c85fce78560c44c011e1bc0d575d6ac113003849851f0f2f83ddcc0865dbf5652badddcc386b02191c0c76e94af17b75070686c6f378330a7954ad755119b54)).1
private def s137 : State := .scan 1133540325 2218455542 61 2
private def z137 : Certificate := (decode 4096 (inflate 118 0x1e0fc380d81803c7a7241e78b9d781e01b3cf2e0ee6a20e5e67bbb43a9f26d732f01e03ee08f3c772a524316134fd2f1ca98d39923027edebf3781e7878fb83cf0c49e03d9b821df8678a144a20c6de33f10e5ba019e71b61802234663c157e3f3b180cebccc80fc8f0e795ad51ed919866de3c03c796655c48063d80158de009c26dab3c)).1
private def s138 : State := .scan 28995975 56652376 61 2
private def z138 : Certificate := (decode 4096 (inflate 120 0xa642af1b8bac7edf975611dee66079e1e3ee0f3c312780f01d3cf3f287b2eae43bdcc6c079f943da9f26d732f0aa410ae377733c32e01e7500ebc3c3cf24789c410ebc36f600f00fee305de1e1e75310a57dac5ce8c1e665e6c0bf3783d537a689060fb82f1e01e3c73cb2874f600f00f8795836cf3cb9e02cd73af1eeaa560dd3cac6f1edab3c)).1
private def s139 : State := .power 674325 1287554 43 1 2
private def z139 : Certificate := (decode 4096 (inflate 124 0x67c5a9ef4b9516459b2eb7d760cab43239dd55aaf1f1e8d44c00de8aaae0cc303c055aeaa9b319f8d9f74e13866356c011e9379d071284d728e3085d939151007aeb916a641a120c968076397e3aaca07f6ea61e7e50f639ee8fdabc03d8900b837d0988c8c190d9cc120e5a37bb9987879e48f1705e03c06cfbf3781e1eee685e2ea8acb15ac77b999f5b4)).1
private def s140 : State := .power 674325 1287554 47 2 2
private def z140 : Certificate := (decode 4096 (inflate 132 0x84c486f0155a6f1fb99b8c19f0238f0eacc3a18057b022ba9dddac01ce7f4eaa52b233abe37033d550c1bcab072e93ddccc865da2332cc0073f042bbdddccd705f9bc0f3c3c7dc1e78624f2eaf039ab2f75e66407e4781ef243c7ac10e3c319b3cf1b9a642c629ea9adc7e76378630f70403cfca3d9eba5f6b170a3c1e0ca10f6ca9898c6d8768558c066de7a961ec633d9ea94ab)).1
private def s141 : State := .scan 674325 1287554 59 3
private def z141 : Certificate := (decode 4096 (inflate 123 0x4447a552b91ddd2289552a086b3acea459430606eaa56a3dba99f703ee0bc780f6ca5723bbb42f1f703ee0bd7540d560d71f900d3987999e3ee07e6cc6c33d8de2ab30c0cdbc3c78b85c2bd811818eaa6618fc9382b4e0cc039c998cebcbf30d9fdd679e1e79287a6f423d2a95878f3b42b03cb319b7878f3a9199e2e75e954c6d52b1ed8ebd2b3d53752)).1
private def s142 : State := .scan 674325 1287554 41 3
private def z142 : Certificate := (decode 4096 (inflate 147 0x3cf113c9eae61510344a93108341a5d21abd024c183795650563ccfe1d5dfff7a41c4854780d6fa542158d77b9987fb433b753af87e4aa866780aac678f85450639f2f87d774b851876315581853d0366065de3d70a006119abb7a0ac2d12050cf52b99ddccc1e665e6c0bf3781e7b6acf532fb58fb81f705e3c03de155b8dee614f6fde11b6181e88ab51bdcccf1f703ee0bc7bd1162e14780e9fb4181e99aea81b30fb00)).1
private def s143 : State := .scan 1317357675 2568737996 47 2
private def z143 : Certificate := (decode 4096 (inflate 122 0x748d845a1b8a9855bb14994860f52c843007edd4c0c22332cc6cf5c0c37c3e485671dd00d128831b79f6630073f043df0d863d3ef0d9e01f71e07ae3d0f718752822d5f6b173a7b007807f7182ef0f7e4b69f5d830c2e75e3dd0da486bd6785753bb99ae361b3f0e3c03a787aef9eb25f6b170a3c1e3ca16c8cc0c1e44c6f01558c066de7a965df3d)).1
private def s144 : State := .scan 30636225 58380409 53 3
private def z144 : Certificate := (decode 4096 (inflate 99 0x621351618f60489ba067dc0fb82f1e1e15d0fcec0c7ba3f1d871ebaa06ac84cdb3e6618fb83d01561e1ec6f81260628c7ba3f1d87811603ebb031ef423d75405606061d9d66187baa98f01563025c0caa2180cf52dd4931801e3cea4560db1d7a554db1d7a569c18d867b1baac7b00)).1
private def s145 : State := .scan 783675 1490852 53 3
private def z145 : Certificate := (decode 4096 (inflate 126 0x27dd06f40d703f3b00e12c14f4558603a7aaed0b3033c7dc0f1eb8519b22f07d77c119ea0e1c3679e1e6c743a79ef035703dba8f1eb8fc96855835c6cf1e954ac6f0f1e5d4aa63c5566008a060cf155806182bd2a960df675657212de80aac62e75e5fb50561e3dd1e3d2a95836de599edb752330c0cebd752c5d8de552cc1e6633af2cecf3db58df6758bbcdf00)).1
private def s146 : State := .scan 18225 33883 47 4
private def z146 : Certificate := (decode 4096 (inflate 70 0x3e40f379557a552b1818114a4b7a06fd7b99862e75e5f9bd1556065de1e9c1818eaa6619d5aea80b3031a1ea400b0336f2b1efb4181ecf4acd0add54deda0c07a5941865d63d2caf5daea5631d3752)).1
private def s147 : State := .scan 18225 33883 41 4
private def z147 : Certificate := (decode 4096 (inflate 189 0x7b61be987219c95deeee665a9bd15696891980c4802231f31b567ab9a718c3c1ec49e5c00c19d4a045613bbb592f1bc0db1a2465f986cfc38f07b652b0f00c069c1650eb3f0b317e552ca31e060600c51e552c1beceb1754056630a0d7286014f529f15984cda30c69cc08bc1f5dd2e1461cf9606f035981b120088d1b587abfb2dee66063c3007b6180222187acf0aca7773321461d8c0589a24f0f0799979b00f2eaa22bd1edd47861e6c743a7b007b6ac08bc1f5d835c7e40f1e187dd599e1e6c743a79ef0363a187aea5987a88cc1f954ced5)).1
private def s148 : State := .scan 18225 33883 31 4
private def z148 : Certificate := (decode 4096 (inflate 198 0x353e401bf600590faecdeea56305790c61b0cf1b901b60c11c1eaf7105743bb998cf2fb5c0eee679e47eab5bb7530c3dfb7ab40c31b54ae03a74ce9eaa7756772036db56087aba0c5c060b54a69926a28c26060304aa3357c080229b6e64cad331ad4d7e35d84c6eae00b00328e30897439364e486031d2a821b490d8c862cd2592c9556f93fb7530fe5697cecbf8020c786747cc21c181ec09b13f9f4ba60631ecf0aef77747b4932bd3d608b5a7444011b61800cf035846461686f54d58f0303025d068bf7560c08f0f60059752a960180c1bcaa5b6a9be049947b58fa55)).1
private def s149 : State := .scan 18225 33883 17 4
private def z149 : Certificate := (decode 4096 (inflate 201 0x1f703c1ae1460c0074037c01353f96d301ae01bc60780f9e1d70921033c037400f01ea6b84fb77de7806b85180f07cf50d06033c18c074f40e3ac603c0560c60f45658af47b7531e40bce0acc777335c61e781bc0eaa5f37dba9e181be16780f6e9e6d59e1659eeed0830007830470f0f170a0c0cf00dd003c037aafd760c37ff8b0df5d832ac7830470f0f170a0c0cf00c3d8774ef60c18d6f552b1af8f030dd54cfff15caeee9493dd5055717cec6630bf18ebd70a0c0cf0b330ae40c30b85791301b0e1a1b60bb12f8ff99605eee61c5807392aa0dab2474dd1df524cbec6f52)).1
private def s150 : State := .scan 16148716875 32100015332 331 2
private def z150 : Certificate := (decode 4096 (inflate 93 0xc86e2a6156ec52653e688803d9388241cadf8834262323064cb592fa6a1a610b1ec120fd7a4c27ebd18f652b9450f456112afaf463d94ae5147b0083a0e0c06e8c7b295c01d3e58aba581a3549948603067e6ac0314994860306f9e9606120dc8f601837a96dab07)).1
private def s151 : State := .scan 16148716875 32100015332 223 2
private def z151 : Certificate := (decode 4096 (inflate 116 0x90830df006d0fddd298f46a8fd3b4fce486b6fbba3b0e064cb592fa6a1a610bc6cf9bd44843d17edd40a1ba31eca5728b0d90c840c33a940a0e5d0bd39815c01ff62361305430603bdc821d399e41caef99fcecc70684c46460c996b25f4d434c217f20f7370a34c847e2360857aeed368c4aaad1e8d51d9f71839c93eee618067124)).1
private def s152 : State := .scan 17594870625 34932369626 271 2
private def z152 : Certificate := (decode 4096 (inflate 98 0x3ad09dd7f2b803fec46c260a860ed12c8448b4d8da4deb35818550a963019de60907e772215c2b1fd7a31eca5707b7183980611a1845a1b8a9855bb1496f4070b06c6d26f59ac08c0de5583cde4d49bd66a20de962b001c4857423e67deef807301837a06b0060c0c2ea80ac3f5fe)).1
private def s153 : State := .scan 23379485625 46261786802 151 2
private def z153 : Certificate := (decode 4096 (inflate 85 0x106e0f7a41c4857428d2e834e6e307674fe7dcad3636937acd0c50f05c2936b3c0cf676438bcad2c66d59e41cb2af7730e2c30c37d27dd684e0acd857cd660d2af172b4c0f2ac1e2800f172a42d5b895bf1c56307a0ab0e241a5b66560187bd5)).1
private def s154 : State := .scan 24825639375 49094141096 127 2
private def z154 : Certificate := (decode 4096 (inflate 96 0x60c26947df4262323064cb592fa6a1a610bf957a49072b0467f2d95fd27dd684eebf8c7a54215a57c781b67aefbd1f7c18d941cac4ba70c30df49f75a1382b3615f35930480c7c6e067aab173d4216018ddf16387a962c3d9c0a0b1bf26086c662d3981160c7061e95aa924)).1
private def s155 : State := .scan 241025625 472059049 113 3
private def z155 : Certificate := (decode 4096 (inflate 82 0x1e1210c58e1ddaf549d839f9219b0800bc6e2eb691be5d59279171b816f80dfec60c8a5618739b29620d2acd960c607f02c2333bbc6e07b3d2c41b2cc01bd2961cc634e0c2ea81b020d9663d11610e03aa99f0f2c41866dba9159eb3c)).1
private def s156 : State := .scan 241025625 472059049 73 3
private def z156 : Certificate := (decode 4096 (inflate 168 0x33dd00dec7654073ee9c270cc69cc91083f773028593905ce135b934fabf4f81e154d90e5c26add8a4ca7cd11007b2150a9ac9e1c7a964215af3acd1613119183265ac97d350d3085e367d1d60ec62b2c843b47edd8c4cc318da4deb35818550b2720b9c26b6060f2aa4aab6c64007277f4215e077b98e6cea55badee6601860ceaa578bdba980cbbee0801862a6156ec52653e688803d90a854d64f0e85c7e22061bd4e4add1fb753d0b1dbd6786361ce4b28ccc805f501563dd3f65)).1
private def s157 : State := .scan 16476766875 32714631092 277 2
private def z157 : Certificate := (decode 4096 (inflate 88 0x31e9b1b49bd66b030aa164d829ecbc21612a9a51f7d0988c8c1932d64be9a860359a0b088e80e1906aed8215ebbb7d46f15c2c1b1b49bd66b030a37c020f3793526f59a883187bd5304371530ab48803b1deab21b201844647dd56514306781eb2a924)).1
private def s158 : State := .scan 16476766875 32714631092 193 2
private def z158 : Certificate := (decode 4096 (inflate 103 0x182a18301defbf5b8b58a27cf83999beeea069007fd88d84c150c180ef7dfadc586287cbc21782fc781bf95c01ff62361305430603bdf7eb606a7c565908570ceb263834871795c9eae61510344a93108341a5d210f4064aab3c6400727cec871795c9eae61510344a93f3ff41cb4877dac6a904)).1
private def s159 : State := .scan 383180625 743514343 73 3
private def z159 : Certificate := (decode 4096 (inflate 95 0x32fcc09ac2bc7a3d79873f242ea3ddccf0c062f596957886752921b30970400c23357bc7ce09118fc18df00304e4cfbd63a0182ec183d55b4e6359966003d86dee618c379562b7b99e02b3f93d530cf3cb80192d8d063f29e79b000c7a56baa2ab177965199901ea0df02)).1
private def s160 : State := .scan 383180625 743514343 61 3
private def z160 : Certificate := (decode 4096 (inflate 175 0x30de1edf8c26b9d90e2f2b93d5cc2a206895be598510640f0c386e7b3b21c5e5727826ac120ea69fe6400c6adc6b77c56303e0e61c20f0311d305e37175b45fc0178dc00e9f055856e35623d54d871601c5c3d01558053cde8acb1683f3b031e28390d5e14c6835cf7d1088f9f190e066f0c287cbe14e07f6ea3f1c18cc6cf5df7a3c8a9f15842bdcef733a30c1e3d1ebef8c39c9560ed49fe6400c685cba619cdd9ea58c0b9062ab33d3f86550e0c59959276f40560c7cbac5c11e0f06e521e6f54d9b38)).1
private def s161 : State := .scan 522601875 1038017728 283 2
private def z161 : Certificate := (decode 4096 (inflate 104 0x35b213bafe57007fd88d84c150c180ef7206795650e4eccac19378570ac7f5e8c7b295ca28f6e30788d1f7d0988c8c1932d64be9a86035bea708560c001be84c46460c996b25e014f4070a00e158febd18f4d00eaa842b21b2018446460c994cecf055651735817ac10c11ea6a018d666180c7b07)).1
private def s162 : State := .scan 522601875 1038017728 223 2
private def z162 : Certificate := (decode 4096 (inflate 109 0x18d5cc2a206895262106834ba4357a049a1919a2c7f4bfc3030e460143c56592555acb21890f42a6793d5cc2a206895262106834ba4357a049a1919a2ce609282c99e9c78d4b1a26009071215d0a34ba0d4301c8eb5cb8b49e40cf87ca159d98b44c0120e242ba1469741a860391d6b971693b3e01285a7647bf9)).1
private def s163 : State := .scan 522601875 1038017728 181 2
private def z163 : Certificate := (decode 4096 (inflate 125 0xc8355a6712f8e733b6c91e966060ad3024111a3762f729c54ee1731a098219190c498018286d0a16c00049ef6c037cf3db283e33e9c78e9c270cc6ad8023d26f3a0e2509ae51c610bb2722a200f5d722d4c83424192d8d51a5c008bc1a626f814a2506047dd1bd1a9b982a18301defbf5b8b58a2706954db191dcac5a62c08f80e3faa97f878eba37e3cfb65)).1
private def s164 : State := .scan 522601875 1038017728 157 2
private def z164 : Certificate := (decode 4096 (inflate 113 0x60603001921064500d219dc43972101cd31b1f95c80c76e85c3628069d8c000309b20305581bc178eb30de42bb098dd5c01600651c6112e8726c9c90c063a550436921b198f800611400032ab55874ec6114f8980c13bafdb799cb85803140ca820e353b8eb02c8188680e131cac5ee92c0061be09ed944a0dec79fea5bf0f)).1
private def s165 : State := .scan 23743074375 47065909088 193 2
private def z165 : Certificate := (decode 4096 (inflate 93 0x638977a41c4857428d2e8350c0723060df2f085720eb263a3f2b4d8da4deb3581181bee3073eafd77f8e2ec22d0dc54c2acc037c120e615faeeba00874375506aed80606f8041faf278be9b1a1837dc4b1f7a3b05d505618018143908f67b8c86b0ea5ce679573f24)).1
private def s166 : State := .scan 607348125 1201915264 191 2
private def z166 : Certificate := (decode 4096 (inflate 95 0x66367aefb83e0e5631ed4f01ec4879e078d4b7879e96050e4367c281a57f49f5de74de8acb19ae00c07b121e781e352de1e7a5816f8adfc00cfbf3781e1eee685e16f82ab2191c93ccc6f53599e217a09cd953169968f60466181e352de1ebaa06c0064e4aa983d8cdab04)).1
private def s167 : State := .scan 607348125 1201915264 151 2
private def z167 : Certificate := (decode 4096 (inflate 131 0xc31a96f0f3d2c0c38f2438bcae4f57301831adfe0c28f6b2336f03c3ddcd0bc0f00fb820215c2b1fd7a2dee6c2174df6ea0ee08f3c63ba81e3db05c03c7ba180120e242ba0183d54e10af6be3ea3afd541818614f2aa10cdb918061e2e569be40f2ac1cf8bf5d8c257f49f758303755421785f6ea618cf01e03ee08f3c63ba81e3db05c03c89802411b19b560507614fc3f65)).1
private def s168 : State := .scan 607348125 1201915264 103 2
private def z168 : Certificate := (decode 4096 (inflate 151 0xd8d4130480071f0649c31303181a56c086c6686038480242069dfa2ea0385ca831299552c0730ab30c0111864d67709f644a3a188e9839909c34a86003a3b0e2f2b30482170da3b02bec0904728f0a0c5dc06188d45c0f0392c964b2557041fedd4f3cd8018bd66b030aa164e417384d6e4d3eaf8321b0e0c4c06138824a16dd9c5e57261867dc4d49f77332d520e242ba1399218c3eee66b820d5fe442b856367c3e485700cfdbf3c)).1
private def s169 : State := .scan 31200744375 61652789792 103 2
private def z169 : Certificate := (decode 4096 (inflate 97 0x18c0c2a8593905ce135b934fabfa51bcb30a72c862400188ed23611686e2a6156ec4e609072b96e9d190346b77c5d801ad1085699f1fabe37033d9d9c41cacd3a769f8dc0cf555eb072f13ddcc38b00e2e00d1df40c37deab27c189a4c86f05587b2251e1bc0d800c379573f24)).1
private def s170 : State := .scan 861586875 1693607872 89 2
private def z170 : Certificate := (decode 4096 (inflate 115 0x31b4fc6e067a20c175421689f6ea60f07bc963bd2de3db01e03ccced5e2eacbab50f8fbb44665989d307632c5781dee6618a3cf03d71e87b8c177ed4f01e3db7a58b00fb7507a7e978d815e8216dbebb1ba006119abde2c95482169bebb18018f1e96f0f2fcc7a52b2650e064e60456301825c06b7c5558de00a3caa9867961eb04)).1
private def s171 : State := .scan 946333125 1857505408 73 2
private def z171 : Certificate := (decode 4096 (inflate 125 0x3679e03c074f3cfca1ec73dd1fb57807b120171c88195e8395816fb58b8519098776bd5169cff8d58418452af78dc48cc29e962b40ef7330781fdc60bbc3c3cd4b781f8707c3e08ada7532172e9818c03b1e6ac57e76318f00e9edabdd1e1e3c7501f882b35ddd33d24caf5f3c4199e14c85cb80d6fa52b1801971b781e7975405571a0355130187a9657b04)).1
private def s172 : State := .scan 14124375 27316256 73 3
private def z172 : Certificate := (decode 4096 (inflate 138 0xe8f064b63509877680603bcc11fb749db0e657acb37bc0ac37b753078679e5c03cea01d787879b1d7b042b25ddd5f60432ec614f41558c6c4807dc781eb8f435355c4a8b220f5299ae0a2b00df022b18018f1752b1e67aa9b1d0c3c97d5a18c60f529870d60431bd035831adf155648373371833e04560c44c00de8ab0e73004c42637686619d78f7552b2decd73c06447a56bac628f333d4df02)).1
private def s173 : State := .scan 14124375 27316256 61 3
private def z173 : Certificate := (decode 4096 (inflate 165 0xf06f030606170af5d503558c5c603fec46c260a860c077befd6e2d6289c1a5536c64772b16180dfe1255f0bdef37306fa13119183265ac97d350d3085e367ccf9417d8f743de85e07807dc100f1706641963faf463d94ae48ecf2c842d81ef731b0e2e00d1ebf5506067ea05077e4fd975e47c18c7c5d845a1b8a980c18f53842b1aef7331f95831466af8dc0cf5562f67842e93edd47e3a180c96c6a130e0c4e208b5ba318f0c3004468d33a7c15611b0030762aa6f54d9b38)).1
private def s174 : State := .scan 14124375 27316256 53 3
private def z174 : Certificate := (decode 4096 (inflate 155 0x19d797e604675df7a3efa13119183264c7e6c2158b77b99d1818e067b3b21c598182bdb2c1cb62f7733cf2e0fe7db0df4035a258d4b9062ab33d3f183d7f005e2c94fa52c2b71a18a1e88acdb3d4ad689638344833c4ba252ad91e91f74630c31530ab7629329f344401ec8542a6b2787030df009436bb21edf8c2f1b8baffd8f087e5c8f0c384c466598d9c5a71242b08ee8de3c0023357bc44c6fcd584640d1619d48ac015e9587aea962b1be55)).1
private def s175 : State := .scan 14124375 27316256 37 3
private def z175 : Certificate := (decode 4096 (inflate 117 0x1d413ce1e13f7ba01e719e950b2720b9c26b7269f4cc6f53843997edd4030c07fd88d84c150c180ef7dfad81a9fe0c288b2000bd66b030aa164e417384d6e4d1633fc210af19d64c120a8e36937acd6061542c9c82e709b7c95788fc78c5fb882bb5ddccd73a7cfcab39bdcce8c3c062b7269f57c190d60a3faa5a21cfde75444dd03f00)).1
private def s176 : State := .scan 13573524375 26278238272 61 3
private def z176 : Certificate := (decode 4096 (inflate 114 0x18e8678446433261ce61e5a27bb987638747cdf652d23ddd2901ccaf4f59e21a1731fd401006f2aa1d6f97601be610b974c0c601d8d295641ac9818732bd0c51f3d2b9dddd2901cca1c0ce7a1a16375edc79d110044a20c6de465eb0431f0c60c3004468d338337b9aeaacee68f1cb42b06f535643255b900e7d0c37da031edcf)).1
private def s177 : State := .scan 724899375 1427274376 103 2
private def z177 : Certificate := (decode 4096 (inflate 100 0x78a3c3cf0c49e03c074f3cfca1ec73dd1fb5780f4ab07524feb5e3d1ebe2966962bd8ef7333c0c7d2f1e8efb6896392e460067500ebc3c3cf2478b82f01e036f4b3b10987768060f87c11314699e9e167abf8dd0195d3f85661878fb83cf0d9183423cc4c3cb033c940100de558c5df88)).1
private def s178 : State := .scan 724899375 1427274376 73 2
private def z178 : Certificate := (decode 4096 (inflate 104 0xf55a3d1aa3f4ed32e894a83178a4c74c0308530c071286697fbb0ca03262180c1bf11ed53f643c18ef483890ae851a5d06a180e475ae5d7a49074c7665bc5d845a1b8a9855a440fc441d8d3f61b0dbc7b603c07999daea7cb8703a0300780787aa9072bace9df6c37d27d779d33e010736e106f79)).1
private def s179 : State := .scan 16858125 32438054 67 3
private def z179 : Certificate := (decode 4096 (inflate 119 0xd8770400c233578f3d60879e1b7b1279700f3a8075e1e1e6d59e9582eee63a18783c7bc61810c6f529563030b9d19130037a06ab180cdbd89b3aae24cf2a96519995531d67dd55830c6cfc3832990bf9cf4edc33c1e998780cbbc186f2a958f6de81b35c6c30f078f729d9165060f064506f155980c7aef2aa3ccd5e31b0c3c7a558c5df0f)).1
private def s180 : State := .scan 16858125 32438054 59 3
private def z180 : Certificate := (decode 4096 (inflate 169 0x11adc5d7ffde875e60edc9f8618dbcfb61be806aa491913f78a325b1a84c3bb40307c3e085b6faec3c7940af5f37401dc178f0890c51f3c4f0cdbc1891ce61e563db0c7b3d4c1e0c0f539f0e93139c218f7e1661e3d2de1e5fbca1ec001d02e75e3cdab2438613797688ccb315482158eeee66b8079d403af0f0f3c91e2e0bd757818d597831b130c064b634181bc155ecf6ea606180c10022218a7d4d983cccbcd817e6ac08c129a7c0556314f3cd81543030c0f0166b85d637a52ac3e55)).1
private def s181 : State := .scan 16858125 32438054 47 3
private def z181 : Certificate := (decode 4096 (inflate 176 0x1b79e114a4ca7cd11007b2150a9ac9e1d0b8fc461b5a300cea5282b9567ef1464ee5306aed8215ebbb4da312aab47a340f87c920e5943bed63ee01d5ef1b8bac7e73d52f83ddccf8bc6a130eed562806f921681eee679e5c003995ebe73c2b062aade55e6e085637aee5b1c064de15c2b1fd7a31eca5728b0d90c847a55941943eee99ecf5df7a3efa13fab2c1caecbba31a15e3d1ebe2806079560ea49fdf980c679b021976888186fcd562bdba9e19b78f1459145866d59e95b12000c0dd54ad755fc6338)).1
private def s182 : State := .scan 16858125 32438054 41 3
private def z182 : Certificate := (decode 4096 (inflate 185 0xf3c3cd8e8146183ad09dd7f2b803fec46c260a821acf2c842e81ef733a30c11cfdf2215c2b1fd64d1f37e220e795faeee080867db0df49f5029f15962ac1359304700730ce58a8739b8962619cdd9eaff21996600f53566da27db80ac032ed757c15e0f6ea6d9f091856a6bf1aec2637570058019471844ba1c9b27243018e95410da486c663e0018450000caad561d3b18453e260304eebf6de672e1600c5032a0838d4ee3ac0b20621a0384c72b17ba4b0019ebc1580610b003076315964964b2592aac143f7b99d3eaa7ebdcced5)).1
private def s183 : State := .scan 765905625 1470809659 61 3
private def z183 : Certificate := (decode 4096 (inflate 115 0xc0cebc78078f110636f19f8872d3a27569cc3d0b740c603120170a0e3e67a9aad66f731c7628314f45558c08bd3f683019b78f6de552b1e2bd5ed94c0c0ae50c1f022b29ddccc378783d893cb801833a9408ac277731d015c8bd99994c9c1980cf6af16292c3a187a88b61f9d8183033c05563147d350d544c07958de80e84df0f)).1
private def s184 : State := .scan 765905625 1470809659 43 3
private def z184 : Certificate := (decode 4096 (inflate 190 0x2e74641aacc14f40d56e63fb750709857428d2e8350c0723ad72e2d27efc50078b630057b04943ebb23c3043a1baa83576c10af5ddbeb548241cb4ef77684780c8831b79f6c3508dfd53461078674342e5d30ce440c2eadebbb44ef1e51eec6147d94ac188837abd042f2f9d83741efdbd5a1844a20c6d917cbebb8330c01110c78652031e95a710465bb998033c42dbcaa5887dbb8396807630155aef1f1e8d44c011ed91583113d266cad823d54d671a030de02f0b900218c6cd961bebb97d5a18c6d9170bebb980328554e7318f4abf0accfb00)).1
private def s185 : State := .scan 19591875 37559852 61 3
private def z185 : Certificate := (decode 4096 (inflate 121 0x11489da156337b987072f19de5134e8881d6f03558c5c60fb82f1e01e3c3dd0f535e8fcec1878600f6c300444f54a5c8fcec6fc761ee08079d4a045f0faec3c187860030de8aacc0c1e9c95531dd63a1878f170b9d78f74307a88ac47b7537a11e0f332f36ac08c6c30f07a7059419ec6f15a03cd8e874f60206b173af4aa595e1e0c6d54c4e0b752)).1
private def s186 : State := .scan 19591875 37559852 53 3
private def z186 : Certificate := (decode 4096 (inflate 123 0x61e281464261ddaf50f7aa5661d38c0f08cd5ef113edf81ad590c0f4aa6de1b1866de3c5164516181bf10a57dac5c117b3acc7e763053d58c067e1c781e8ab3c32ef1eba9567aa533030cf004468d3383305d5cd5b2fcec0d73af333a4993051f043f70e4661d8ed066f7330cd86cfc38f2980c37cf0aca77731f18deda0c1ec6033af4b2ea81ab1be55)).1
private def s187 : State := .scan 1006475625 1926649681 53 3
private def z187 : Certificate := (decode 4096 (inflate 128 0x300325a0f8795c6eee6046d860088ce60471e18c28737183057b652b19dddac01860de552c1bcf54a6644a520c19b5604f9a70325f569cc08ae277747a13516181e88ab51e3e3d5e2ca3037e40f624f2e0f0ad87e76a2d0ff5022b11ddccc31f903d893db56048fa6af4aa5630bb1bd15564262203a7c55661879b1d0f9f4783cb2bd80202223d801bcb28cc3954b7a8)).1
private def s188 : State := .scan 455625 853633 53 4
private def z188 : Certificate := (decode 4096 (inflate 98 0x255368c46c7b652e87d760384cda30de81ab41edd434c06f1559d48b28c0cbbc3dbfc040d60608f0f6005631878f0f780ac5cebd8015ac6de552b18c3c7a958f4ab01b557a66aa2625c3d71b3eceab0353d58c61eba96fb403035d637558f1bcaa56301eabd2b18d9e37559e95938)).1
private def s189 : State := .scan 455625 853633 29 4
private def z189 : Certificate := (decode 4096 (inflate 216 0xc3c1bc18aa3dd763170af24cc33c1831d5d07878183030b8502806f00cf03060a1d0cf0600df9b085a83dee675e1bc02bcdfc3aaf0a6341ae7be18e7e0856583fd760163bea94af03bde6ef08c819e6d58118f87191e0de30c03c1818cf59e3a6e94c060f06f18601e0c0c6fc9743ebb183fe1e5f3daccf03067958a7748db0c02e1418601ae363a18f55355b2dee674787d7f15558c4fe561e34df4cf0fb6579a96378b95a6c6d26f5176acf20e5635d38c73edc5d7ff1d7ac1cb44f7733f57d2f1e8c629ecbb22e43c1ea36e801d8bcb44814f600f1459107aa6b36362401110c7859e797059e0ab317b54b2e17d2cc3f0f)).1
private def s190 : State := .scan 9579515625 18593570593 67 3
private def z190 : Certificate := (decode 4096 (inflate 106 0x6e83830050fb452d64c018cc5995a677bd08074699e9c186f823827f2da6a0e0c314f40e550e9cc00b1069c739bd97583023d21996639e5c27bb9870b99e9e167aa9ae43edd8c3027d2e9818c0f0561cca12c780aaf483d2a960f76682eb0070d60432edfa824618006a7aaeccac9683006dbd416dab02)).1
private def s191 : State := .scan 13065046875 25958417728 307 2
private def z191 : Certificate := (decode 4096 (inflate 103 0x44c0120e242ba1469741a860391d6b97168b3d6518390e2f2b93d5cc2a206895262106a7fc210c3000321b8a9855bb14994f9a2200630f609072c62f2b93d5cc2a2068943182eaa54237c039855bb14994862a924305258603fec46c26fea96061c930606146f9e958311f0186067a84033cdf07)).1
private def s192 : State := .scan 13065046875 25958417728 223 2
private def z192 : Certificate := (decode 4096 (inflate 114 0xd12a4c420d0697486af4093432327aa9e15ad90c144a172e8350c0723ad72e2d27efc50071a1bfc210f45fb77df1688d8215ebbb4da312aab47a3547e9da65d1263c564af51fb7501be84c46460c996b25f4d434c2178d9f74e12de8ac956c4f7bd41078bcae4f5730a881a25498841a0d2e90d5dbd1592aac899001806a904)).1
private def s193 : State := .scan 15183703125 30057115264 157 2
private def z193 : Certificate := (decode 4096 (inflate 87 0x1823317d3636937acd6061542a7ef610ad7be3cc1cad3636937acd604606fb8c1cfabf5dd8f47afd541abb60181be79072c2bddcc08a7abf7c88544e9f15c2a16b373baffe3b2f01ea2486086c675d6e034e6e25831c1b5d0b1bd2957218b3daa924)).1
private def s194 : State := .scan 21539671875 42353207872 67 2
private def z194 : Certificate := (decode 4096 (inflate 98 0x2a206895262106834ba4357a049a1919a2c7f4bfc3030e472b6065a3b4fe3aac4d903c3028721c5e5727ab985440d12a4c420d4f92ad11ef731f900d2e98673776b60af7fc72c20f0de7885ccf4fc6894786f975e07dba8f333c5e6bf3b18019a98d4261c18fca7adddb5587abd04)).1
private def s195 : State := .scan 353109375 683116256 71 3
private def z195 : Certificate := (decode 4096 (inflate 128 0xf568611218a1e06be5f9da874c0618dab024ad3a36036b3d678563187806189c3027ec08637a02f6d12057ae7403cfcb5761c58df882c97d773403c0556314f3cd817ebb1853d05581853caa66b9d30031e4e4acf59e161e01886c6c0766564b41801cfc619f0233002c8c175405592d060f6008619ea0cd16f995530cf3cb85d4aa563dd54ac033d4de59463d57b02)).1
private def s196 : State := .scan 353109375 683116256 53 3
private def z196 : Certificate := (decode 4096 (inflate 123 0x61bc0c18185c2bc89d1d8767765c8311063ab2a90450dd006c33c0c26cef13bde22069c955313f898025a01d8c05592d07dc4b6be763183eab031e241f49f75a13ba8b4e6cb07594fcf2e03d3a2e46031f91e018bd6598037deacd7e760037954d6d12300e9edacba619c1bf81586f6ea0506d52b35ddccd70bac60063c4418d9b2cb818cf582158fb00)).1
private def s197 : State := .power 11390625 21347383 31 1 3
private def z197 : Certificate := (decode 4096 (inflate 128 0xa3c1ae147c00ac63c94186e8063add4f59b9c26b7269f57c190d870600d6f554217a07ac8bdab04744fc603c9680579bf67cf0ae3777335df705e3c00d32d64be9a869842f1b3ee9c270cc6ad8023d26f3a0e25096037a59255732f44e36f00c07f7a3efa13119183265ac97d350d1219d4a49073e07ddcc3fcbe69cc143a19e11b07c19806f0f59e0ae4d123e02ab)).1
private def s198 : State := .scan 421453125 811200554 67 3
private def z198 : Certificate := (decode 4096 (inflate 114 0x3113d24c982bd9e19786c61ba79e6c0bf378070930a7a0aae17b751e06894a4192d3d529e9a240545860030a7a88ac6033f0e3c1ec00ad2f9c19866de3d2ac0cf54db56045897d5a191c9ccf0b69f5dcc019149c739bcad7545558c61e01a2529a7d11993a635be02ab180cdbc7b6a9587a986f37a2aab0f00c3caa59878df0f)).1
private def s199 : State := .scan 421453125 811200554 53 3
private def z199 : Certificate := (decode 4096 (inflate 151 0x794f0608e4e4aa5f27bbb595888d1a663d9e96cbebb8330c0111a34ccf50594fcbb6aa564e208660f00e6063cd9651eee61e9e2d2da9408c18498032851288319eb3ce746e8ade81ab2263d9e998606f03af2130eed56252c67ac90b20f774ce172e036c8dfc36303fb8c171f4b221ef02b4dedd47c36374563d115c2f6ea622529060c0df652b99ddccc06665e6c0bf37a895f60baa02cc33af1e01eaa15818309c199e6cd755298f52)).1
private def s200 : State := .scan 421453125 811200554 43 3
private def z200 : Certificate := (decode 4096 (inflate 138 0x6cf1e183a709c331ab6008f49bce8389426b9471842ec9c81bd2a4abb43d65e6c740a30c018e067b3b218d0c0df02839705eee67c5e35bbe2db62833a941cfb84b820062ef8d4261ddaac500df242b80ee8c74601ba51c0c1be788088c36ccab9081867a8430f7aa7ea7319e2e15e526130e0c0f6045e47bb9860cabb0e2c63a9408c984064df4f1619b5604560c555bcab0f3d6489b77330fa55)).1
private def s201 : State := .scan 489796875 939284852 59 3
private def z201 : Certificate := (decode 4096 (inflate 133 0xc3995ebe70431f0e1b1ba2c8a2c37bf82dee614344a520c9687a94ab69e3e3c01d8acdab022ca303187b8201e7e5030dea6ab19e3cc114898023c37a52aca6f7330dd1e0fb82f1e01e3cbaa88ab09bdcc71d8a44ebc59400c18d392a958c06756baa0736c1cbc60c175511d1a2465f986cfc38f5d503561e2963780ab180f533550b130a8b7a06ac0c19e02cc31b00de554c4e0b154)).1
private def s202 : State := .scan 11390625 21347383 43 4
private def z202 : Certificate := (decode 4096 (inflate 155 0x5c28f0f3c21764af16c9eee6180e13119930e733c3e612600ca144b03399e9583113d24c9bd4a94879bde0664258dbcfb37a94e4b9532172e9818c1f0433f0ea345917498d38822569d110046d8603d415831130f405bd4a5987e00861e0622d2fab4e6ca7ce1cc66d18634e604581831e2aac034c060de8aab27255431eeccccac4d615fa8154307545e954b14b1baa95aea5bc0599f8035bf680ca7adf68015eba96eaa5986066de56ba967a8)).1
private def s203 : State := .scan 11390625 21347383 37 4
private def z203 : Certificate := (decode 4096 (inflate 129 0x170af218c3619e372008c87a02eab9062abacb34a982bd802018eaa59de608e1ba0fcac186f3c5c2bca4d5ef1131bd4d5c877b9850d0b974c0c601d8d4d601f6ec61813e9744bb74455e9dad6682ab1be76df982ad0cbb4440c336ac10ae577730e5f56864703037a9aade78f8f468629eda03272bdb298061318db0c01113d529723f3b569ed5ee7446ceabb32ac6ed5)).1
private def s204 : State := .scan 11390625 21347383 23 4
private def z204 : Certificate := (decode 4096 (inflate 134 0x1e1edab181ae1752a9749f6ea78067878b85060679b56045b07bbb58033c6e40e86858dd1e1e0c0cea50488c30792d00af37ec14f736520386c258eaa57b1f1e1833ed002bd2db560486b71ecf4ac3dd4a48f377330f0f36301b531e06b85d5446c5c8f1a93c0c18287433c23600fb3187b024a4fe5b4d41c1a20c6e7a02230daf1620c3147c3f07399215d0eee65d78aede7633d8f52)).1
private def s205 : State := .scan 8827734375 17078116256 61 3
private def z205 : Certificate := (decode 4096 (inflate 124 0xa3c1ae08f00e13119966274def02b88ef730c60317acb4a81837deabc0ef7a14868d338331ea6ac96d351e552c3de58b00c063816fa22d8bedd41c1a8b22e978dbdbd67564c1128831b79f66f78162bf3b60800188831b37ce633d60856f3488194c85cba6063b3c1595593046e8b228b0cdab3d2b60800181baa95aeaa52c222008c8c270567a96dab02)).1
private def s206 : State := .scan 10536328125 20280263054 43 3
private def z206 : Certificate := (decode 4096 (inflate 128 0xa78f7ac86832ea18a7d29705f6ea1a17b8badbea6ab74d6772008831b79f6c31873f042b80e9d190374a381837cf1011186d995721030cf50861ef54fd74c90628d33d3f1a251e19b56485907bb987a4995eb2cc780dfcb78f8f46a26008f6c8ac1889801bd1561dbe88ab9d46e8b228b0cdab0462d3a22008db0c1f0fc199d54b781aae970ac159d867bbc9819f65)).1
private def s207 : State := .scan 284765625 533691133 29 4
private def z207 : Certificate := (decode 4096 (inflate 109 0xc3c1bc196f80af9ee667818d8f830db00de0c37cf1d13f78af06f18601e0c11c3c3c5c2830306db0af77302283d2ab0a7e314f65df9a271b1d3f1555818f6ea63a19ea59463cc3c3c304bead0c8e4e67a99a7742520c19d4a045613bbb581e6f40d58069854587dd55c4aa9504f2a9bd1555e38603d379557b02)).1
private def s208 : State := .power 729 1093 5 4 4
private def z208 : Certificate := (decode 4096 (inflate 183 0x79f4ee666647863619e0c0c15ebaa2ab00cbb0606780ab214c780b0c7b0235aec66de0c0cdaa7cba09e706b5d8cdbc1f6a9ad763361b01e11b1bfbc0cf170af24cc33c1831c3d2ac1cba2f77335c283034e1e6ee661e1e28170a30606f908181ae3619e01807433c181bfdd56239a82b9f67f5ae5ec91fd998608015ca281bf2746fbb98603a656a859360a79557f756400745a180e460c19b56085818483720391f75590a0c060cf0361e91bd0192ae4bedd419e0c0c15e019e0c603a09fb3d30e1078fd8015d9ebb18ce0d6bb)).1
private def s209 : State := .power 729 1093 5 2 4
private def z209 : Certificate := (decode 4096 (inflate 5 0x17ca7cd6bb)).1
private def s210 : State := .scan 588102525 1161712538 157 3
private def z210 : Certificate := (decode 4096 (inflate 108 0x8537806783180d80f08d8dfde0678b8579669638ae5f206b806f181e03eba78b19bc3c1b63c5658abb1835c28c0780e52deb006d8e867be5e3ac603a05c28c181be4316edb307edd40319ea5833adf7aac8801e31331e9650f4ea0b01bcab0f415815d01c258d5470766420606bbe791485424cf1558061eb24)).1
private def s211 : State := .scan 645948675 1274136332 181 3
private def z211 : Certificate := (decode 4096 (inflate 109 0x30679758f4ef65dc029e81b907edd4041abe180f5115803ac98e0dae858cdab3c3042bea37da0057a5975456ff21bdd223807a52edbedd406be28063d529566dac98e0dae0618ea5023042a6cbd2b0f6e3140000e191c93ccfb75356708072760af604588376e94ac007120d2d1ec0bde3db2c5214189c16dab3d)).1
private def s212 : State := .scan 645948675 1274136332 127 3
private def z212 : Certificate := (decode 4096 (inflate 128 0x90819e01ba00780f1860af24e3747835c1db8acb15649ac982380f0f424de015e0c502e03c6e4371d875bad0bd07e3e20c17540558300659d583d2ac1cc078303057806783180e8170a32141837954ac519fc9e631c0f45561cb33c055830a7aac7b07f79e01ae14603c01141baa95863ac98e0d559cc3d51d990c5819106f405571a0f6d0181e55da258ab830ddab3c)).1
private def s213 : State := .scan 703794825 1386560126 181 3
private def z213 : Certificate := (decode 4096 (inflate 89 0x14c0c6bef8cfb89c57ebb85803e93ebb87b7ab001c3239fb9cc12290acf0c51f3cf78187a678adfe437b8bf16396882b02bbff63c1561c4834b40d3981162c66fc415b960089c2f41399e45215416f4555916e795bf1068b4e60060edc5559c21e96dab3d)).1
private def s214 : State := .scan 703794825 1386560126 157 3
private def z214 : Certificate := (decode 4096 (inflate 107 0x7a126143001839f767669958a107a88ab1864397fb0c48ff5046f4fc011cfd860063dc435a7fc201fec303d9e9620d0a8a59d571ab3b0c7b9f9215ac0309a005d503710fdbb8c9ae747b3d3c07ddd4001ffe3a0c1bf356cdf6ea03050dcf55673718c726911c0f54e3b0e919bcabd79cfe9d5f056429bf0f)).1
private def s215 : State := .scan 703794825 1386560126 97 3
private def z215 : Certificate := (decode 4096 (inflate 129 0xcf01ca5bd600db1d0cf00c03c1aefea9f17ebb1e180df0b3c07b74f0a0b787837c61e5d515963dae582000c03792830dd00dee5bc079c27d09e9d419501a73002b9867f32018f60486958de2ab00c59b0a21ac982380f0f424cee51fb75015f604e6005768cfe212efb83e7ad0ecd1e916d30ec6a6b36fb7631c9a45b4df042c41a15140f405590d9c1850eab3d42163f9)).1
private def s216 : State := .scan 935179425 1836255302 151 3
private def z216 : Certificate := (decode 4096 (inflate 134 0x3198d9ebbee0f2ac1cacb3a76af8dc0cf67671072f93ddcc38b00e2e00d1ebe2967964770df40353f9b400045e0cc037d94c10d60ec7680c37dc501a7e37033d557ac1cbc4f7730e2c038b803477d030cef30440467d406fc95b960094b1abc588d0dd54ad7554d57210346b776b60af6e26096803463143d4e80008bd3e02b00f37aa6ac854aae72a6f40d611c6dde4c12d07954adcf)).1
private def s217 : State := .scan 935179425 1836255302 103 3
private def z217 : Certificate := (decode 4096 (inflate 144 0x7c19806f0f0f2152983033f5653587ddcc0d5418f5535790eb373e5698063db8979deee604373d9d0f6f564df6ec639348b6c5067528218215368c0603d039148751ce0c4e0b03d9e41d1b4e8d8023206fdf2215f39237a7f0be569be41ecbb6ee40386473f7c81819fe0af6bbde2312036cf5df703c21a37201c341975ffc765f66962b221b3d75b80d5e8215bf1c58e0f71118e4d21bd448eb3e0e560c441bf3c)).1
private def s218 : State := .scan 993025575 1948679096 151 3
private def z218 : Certificate := (decode 4096 (inflate 98 0xc1f6c37d27d773d421709f6efbfb5ea93ccfb7159630e2c038b803471060af71058834aa5e0c33d295910a64e0ac075ee21015b8d6eed70eb7e5d61cc8dcaa5e0c30baaa6ab908600d3a6f5128000b3b3e7a60db6e2ea7aa9c770dfa814500eb7a52c3991907c00c3b1da0057b65)).1
private def s219 : State := .scan 9641025 18737299 103 4
private def z219 : Certificate := (decode 4096 (inflate 133 0x11a18486d263e2ec22d9b921d97ebb95fd27dd60c0de10be2fb7502803045f8bb0033d60e685faeec60c8a7abf618919853caa842c031bbe2c700f9755c2c01f49f37a0ab001c323916e7c624067da5a258c38686dd5445846c01199dde3700f8218215e367cf39d20dc9be00581ec08ad47fb3180f4a61c581e5533c5559273d2de02ac1bd1161199d8c0cfb41e9550eb7da03cdf3d)).1
private def s220 : State := .scan 659070675 1298532092 181 3
private def z220 : Certificate := (decode 4096 (inflate 104 0x86473f618919853d01bfb36b373baffe3b4fdeab0011bd7c500c0fb8c6393488e1ea94b0a0d72cec36cbaa2b7f90dee2fc58e01f7aac0046f5f14033d6085831c1b5c0c31d4a0460853051e59757355910fc7158df98a42a82c6a7c0e3ac14f5295600e100e4ede8aaae421e81aaeba036a96dab3d)).1
private def s221 : State := .scan 659070675 1298532092 157 3
private def z221 : Certificate := (decode 4096 (inflate 117 0x361c5a420f87bf3b34d40547e5cf2bb867f10854d73a3d821fd7ebba3f2a5630635bf9abe6fb7631c9a45b4df042c41a1514035a1571a034e0ac180f2a99f07306da8721eeaad9190a298f4c0f9e96c0f4ef6476916d8a0cea5043eafd77f8e2db4c3b1f02c1bedd8c726911c01b567a60854da31685860aa4860f2b5d5f056429bf0f)).1
private def s222 : State := .scan 659070675 1298532092 103 3
private def z222 : Certificate := (decode 4096 (inflate 128 0xc1be16780f6e9e1416f0f06f8c3c1becd2c5da7dbb1860001bd8e303057806783180e8170a325add13d3a82c06050ebc5f43d3bd12330a7a06ac61d64c018919be058c1eaf605072b90e9d1903078790a6186dac699fcd28ecf87959633f880333a07a9af81f8f834bbee0f8217ddeee94b03952b18319eb04ebc9e2f21bc98220c780aac18031e954b1678431dab3c)).1
private def s223 : State := .scan 90691190325 179315477068 127 2
private def z223 : Certificate := (decode 4096 (inflate 85 0x13ae442b8563fa819eb073907ddcc399063819ecec87166060af6cb072d8bddcc0c37d27dd684eeb6507614fc07170068f5faa8359a10b34fb750d0686e1be93ebb83e1f242c41a55e2e507a2b7f85803e8067acf0c10d8c81accace13daa924)).1
private def s224 : State := .scan 934960725 1829749766 103 3
private def z224 : Certificate := (decode 4096 (inflate 135 0x44c01afd541abb60857ea05072e9bddcc3994370df49f75adf01842d53edd4067377c5b6c5067528396c9eee9567377c58e00dab073ce12c60c8a7aa4ecf87c13af0d065d63f399e962e7759cc3cc10d6f2a96f15962c236008c81ba5e3d18c73f0430433ed868a0dd557f90ccb314cfc95a8218a05a157219c9be09ceb6c4664c3eeaae430db347b366093b3e00560c4e0b00c7a96dab3d)).1
private def s225 : State := .scan 934960725 1829749766 67 3
private def z225 : Certificate := (decode 4096 (inflate 157 0x1f2d4c781ae01bc60780fae80c3caa658fdbbef9a51e440ce79ac3eeed1e34306f9e16c8f4e6050e4201d8d29e43f6ee321ac00c0cef3ce600606f1558300f6d59e41caec3ba318792d00af37f0e0180e9eaa57bceb20c86e2a2433a9408ae299fc42d909dd45a73882ba467e00eb42774061ec9111d9ae80e7dd684eea71246f4fe4f31d84587b88406c22c3d824dcc16a60a7aa71d01c307b002b4243d016187a0b851dbdcc7e40306e521f8aaac1bb2)).1
private def s226 : State := .scan 74965457475 148504851976 157 2
private def z226 : Certificate := (decode 4096 (inflate 96 0xa600241c485742bd043d87dddde90712151e034e7aa610fbb9871683707bd20e2429863d2ac1cd6bf5dd3031afd541abbf2a7c0610b86fb763000a8ebf5506ae80ecd085800e191cfdf221513a7c2159c201fef903037c90c10a9b4603003eeac0311db330c00c1756d07b07)).1
private def s227 : State := .scan 1026924075 2006822324 97 3
private def z227 : Certificate := (decode 4096 (inflate 158 0x311300483890ae847cc2eaf82e51ef7a156347afd541aba3d8141cd0bf5ddae2332cc6cf5c0c37c3e485671d3ab5e3d1df40c37f82b24f22e3702126f9215a8218cc4e982bd9e9825a009537a06b08e36ea5242b0622600cb4abc5cad35a210fab9062ab33d3f1a69321be5d5945cb4aa5e0c30baa037f90ccb313a60af711ce9018f8ddd580606281752a959f392461813e98c4664c3f0ab28b2ebc9620c314f405583037cf10d6e033d4b2ea561edab3d)).1
private def s228 : State := .scan 1118887425 2183894882 97 3
private def z228 : Certificate := (decode 4096 (inflate 107 0x4675b3eeb42775fcae00c3d53842bdaef7a1002f1b8baffd8f085b87dba8685cc62332cc4e9bde05856bc72a6f5fe4332cc07a94abb1830c3b1da0053cde9630e1ac0abde371758fce7aa62c25acc178dc7e4b130ce0c50f4a5856e35f381739828f2dd4a094290c7e0c6780ab0067a561edab024342deb3c)).1
private def s229 : State := .scan 15327225 29512093 37 4
private def z229 : Certificate := (decode 4096 (inflate 233 0x7b61b3cf1b9000c03d685f83def118f81e30c15e49c6e8f06b806fe05c97dba803c07b74f0a0b78783741b56e25917bb987400f01e30c15e49c6e8f06b8ef3043fe12c60d70a301e0394b7ac01b63a19eb24304b406c07846c6fef033cea5042c5cc1f5d3c41bb74a560023637f7f75575d0043b368060af6cb0774d3b583caa1588eee66bbc7ae3f2019e03c89835c10a60af0f06f95bc1bd6fcbb16e47c7f40d603f3b06d8e86781851f0f2eaf9d8c01ba3c1ae06187a06b3078783733b3330c0fe56065c60c9bbc23206c5e569630eddfc29902fd295e2f6ea3f1c3f87958787a5631878f170d50b0f363a00c11b00466aede81ab25a0fb2963721e8ab0e1acf2a959eb04)).1
private def s230 : State := .scan 2027695275 4037769344 543 2
private def z230 : Certificate := (decode 4096 (inflate 97 0x148adc5ac513834aa6d8c8ee540d4fe6e164206934fabe0c86c383130f447c196f81c2181069744a5418bc5263a601876e03859081a2d6289c1a5536c637b2eac01c2e3f1186d68c1db8adfe3403c5b1a994b0359a0b400044e0d2a60a1ea6ac93c40c28fb2a1a0c0f2a962bd24)).1
private def s231 : State := .scan 2027695275 4037769344 463 2
private def z231 : Certificate := (decode 4096 (inflate 100 0xac5728b0d90c86af0a6341ae7be88447cf8c870337937f44cbad3987fb66e600c5262106834ba4357a049a1919a2c7f4bfc3030e472b606598779824a10d3006002150a9ac9e1d0b8fc461b5a304c43109a820e96300f495560001c86af0a6341ae7be88447cf8c870320c6796421bf71)).1
private def s232 : State := .scan 2027695275 4037769344 421 2
private def z232 : Certificate := (decode 4096 (inflate 99 0x1a3547e9da65d1295062f1498e980610a6180e250cd2ff76194064c7cd201831f7bc77bafdba809b60c077befd6e2d6289c1a5536c64772b1698b023e038feaad59a98b3f11ed73f666182005728b0d90c86af0a6341ae7be88447cf8c870337937f44cbad43e7fb4e8df7730cfb65)).1
private def s233 : State := .scan 2027695275 4037769344 367 2
private def z233 : Certificate := (decode 4096 (inflate 109 0xcb144e0d2a9b6323b958b4c5811f01c7f556acd4c799110345a8b22e8b7b9bc77187f1f2e894a83178a4c74c0308530c071286697fbb0ca03263e6900c21df2a642e5d1a030dfc1c757147215ab4cba4357a049a1919a2c7f4bfc3030e472b6065bbd29a649a8a3098180c12afb19fe1c75f81eb260300ddab3c)).1
private def s234 : State := .scan 2027695275 4037769344 307 2
private def z234 : Certificate := (decode 4096 (inflate 102 0x2251fad302198ad24ca41769d43ac01e96614467f6ea1a196acd4c799110345a8b22e8b026916830de03256697def378b4c5811f01c7f556acd4c799110345a8b22e8b02251e1ef5650971fbb980c0870337937f44cbad430055a3b119db0e2d0689606652097e6e49282b331febb8d0c0c3f9)).1
private def s235 : State := .scan 2153119725 4284979712 433 2
private def z235 : Certificate := (decode 4096 (inflate 113 0x130a881a25498841a0d2e90d5e8126864668b1fd28f605283047a3430c9c82e709adc9a7d5f064361c18980df2f085642bcd11007b2150a9ac9e1d0b8fc461a0c181be1f04839583006a6e0c077befd6e2d62e178610c3a2cee135b934fabef592160016997486aedee6b020d2e90c34df3d2b5834a3d80160029e552b2a907)).1
private def s236 : State := .scan 2153119725 4284979712 367 2
private def z236 : Certificate := (decode 4096 (inflate 127 0x1b295ca2c364321abc298d06b9efa2111f3e321c0cde4dfd132bbce99f02f69fcbeee8eb0253e688803d90a854d64f0e85c7e230dad182621884d41074b18498019190ea3da7b2fbbb5800ce52653e688803d90a854d64f0e85c7e230dad182621884d41074b1801b3724941652f4e6047431ac97d350d3085e367dd384e198d5b0047a4de74181a733d9475cfb04)).1
private def s237 : State := .scan 2153119725 4284979712 313 2
private def z237 : Certificate := (decode 4096 (inflate 115 0x4ba4357a049a1919a2c7f4bfc3030e472b6065bbd29a649a8a3098180c12a8cd5f0200a11be1f28943b07eee61802178d9f74e13866356c011e9379d071284d728e3085d939151007aeb916a641a12f5927b4b8039fc1a1b2190d5e14c6835cf7d1088f9f190e066f26fe89975a8600ab476233b618f6e3ed2b2f67f0d60a1dab3c)).1
private def s238 : State := .scan 2153119725 4284979712 277 2
private def z238 : Certificate := (decode 4096 (inflate 105 0x301c4a19a5feec3280c98f9a4030877ca990b9746aaf750349c0031cffb4d2cfa7474610a6180e250cd2ff76194064c7cd201843be54c85cba3557ba81a4e036acf3da567a3fd772b9f57c190d8706261e88fc1aad33897c7399db648f4b3030569812088d1bb17b94b051e55944a0ae487faec1bb2)).1
private def s239 : State := .scan 2654817525 5273821184 307 2
private def z239 : Certificate := (decode 4096 (inflate 91 0xe1906aed8215ebbb4da312aab47a3407966160d8da4deb35818550b27203187bc1850600061bafe57007fd88d84c1505ed960e80dd7f2b803fec46c26030a7a2b0856436403088c8c193299d2c6f2c957d7a31e0355208608f535011c0c6c8ac188fbdaa924)).1
private def s240 : State := .scan 2654817525 5273821184 241 2
private def z240 : Certificate := (decode 4096 (inflate 97 0x1f28951a5d06a180e475ae5c5a4fdf8a00f16c6a652c0d2601d9a0b25778fdbbef9349a937acd6061542c9c82e709adc9a7d33d94a0e09f773018109dd7f2b803fec46c260a860c077befd6ecd255da3def118641abb60857aeed368c4aaad1e8d51fa618b4495cc3f6ee30fb04)).1
private def s241 : State := .scan 2654817525 5273821184 193 2
private def z241 : Certificate := (decode 4096 (inflate 118 0x311f88c36b46098862135041d2c6126006474d618947eb4c08662b4932905da750eb0000311d306d98033a941251283ea3ee8de003023d1aa3f4ed32e894a83178a4c74c0308530c071286697fbb0ca03263e66f7378ecb5fb75014994f9a2200f642a153593c3a171f88c36b46098862135041d2c61260064402bd807b4e65f774a5bf3c)).1
private def s242 : State := .scan 3156515325 6262662656 223 2
private def z242 : Certificate := (decode 4096 (inflate 96 0x1872215c2b1fd7a31eca5728b0dcdc920e660fbba52c08cc5f4d8da4deb358185508196682e14019001c9e2fa6c6d26f59a8837a07089169b1b49bd66be70083a1b4d8da4dea1863bcc90ad58c151f7d0988da20b1e00483890a67c10ac18a3f0a9f03605743d15584e61f24)).1
private def s243 : State := .scan 3156515325 6262662656 163 2
private def z243 : Certificate := (decode 4096 (inflate 120 0x1845a4fdf8a00f16c6a652c0d26b04c6a08600477576eca50b49e74341a8a30854318d679671d5e81c81e35218a34ba0d4301c8eb5cb8b49fbf1401e2d8d4ca581a4d60989850ff092be17edd41b1a1595c9eae61510344a93108341a5d21abd024d0c8c83e09287d76478609a51f7d0988c8c1932d64be9a869842f1b3e6f4064afa1fb7503f9)).1
private def s244 : State := .scan 3281939775 6509873024 215 2
private def z244 : Certificate := (decode 4096 (inflate 83 0x42fad09dd7f2b803fec46c26030a3fab0770766ba00874375506aed8215ebbb3053de0842c2835c8fdb213bafe5707b072c7de8fbe84c441f0f9221b4d8da4c38196fcbc74070c83574067aa9ac2410ae173cac18a3fce00601e95abd24)).1
private def s245 : State := .scan 3281939775 6509873024 163 2
private def z245 : Certificate := (decode 4096 (inflate 105 0x162a860c077befd6e2d6289c1a5536c64772b1698b023e038feaa5e03a940bda585bdd32541e851a5d06a180e475ae5c5a4fdf8a00f16c6a652e71049425bb2074645a1b8a9855bb14994f9a2200f642a153593c3bbb25608fdbb1893002851686e2a6156ec52653e6888018c078acb210ac61e89eb3c)).1
private def s246 : State := .scan 3407364225 6757083392 211 2
private def z246 : Certificate := (decode 4096 (inflate 91 0x18e25de9071215d0a34ba0d4301c8c7bd583b83b200e569b1b49bd66b030a30ec7c1085eb7dbb18e4d23611686e2a61569103e7b072c41a15aa83576c037f82c031de907106067962b0600cb64277406cdc13190d6042430dea22c2403030baa2ab0600f73f24)).1
private def s247 : State := .scan 20904075 41201728 193 3
private def z247 : Certificate := (decode 4096 (inflate 100 0x8d003c5cad3636930e065be950860577ffde90713b701844a581cad37c83d2c55c862c0caac5fc322958cef3ce0c00ed0ab03cb15910fc7176006a7e5d575d0043a1b7ca01bf11d793c5c1f002c030c6d52b065daea82ab001c4837063bf93042a6cbd2b0f6785831c1a2d6f80ab1eb3c)).1
private def s248 : State := .scan 20904075 41201728 173 3
private def z248 : Certificate := (decode 4096 (inflate 82 0x1e1e1867b3b21c5e5727ab9854737048396ddeeea05163b48d845a1b8a9855a443d8241ce2bf5d802270be569b1b49bd060df3c83960c706d77de8fbe0c3d60fef0344bbcc15ec10c19d00af678560c4ee53cfc60796779921601b54)).1
private def s249 : State := .scan 20904075 41201728 151 3
private def z249 : Certificate := (decode 4096 (inflate 100 0x90c5ac513834aa6d8c8ee562d316047c071fd55ab3531e64440d16a2c8ba2c09a45ac7f8a6af67b28942687eee60bf4aa6065bd4c1e41e4df890ae851a5d06a180e475ae5c5a4fdf8a00c1f3c942cbb207465aa41c4857428d2e8350c0723ad72e2d169c95650d4ecc2c7f3c43ab18fa8)).1
private def s250 : State := .scan 20904075 41201728 103 3
private def z250 : Certificate := (decode 4096 (inflate 134 0x303c07d74f106850c21764e454401ebae45a9906848325b1aa34b80117b1eda3406aa492506a17bed64fdc424a7e1ba00780f036f5c8de015e019e0c603a7a06ab34e8900375e1e1e792866aedd94a1693ce8683514610a865db573b1831a82609000e3e0c9386260630307a0bc76617f1ef3e7b227e06d4c781ae01ba19eb3c3e612621bc94186e836acf136c0d4c781ae781ab1bf3c)).1
private def s251 : State := .scan 949722975 1868173088 163 3
private def z251 : Certificate := (decode 4096 (inflate 92 0x93fabf76fdeaf0bedd40467d52799f6f7ab0f67033c37e6b02bb69968f6791485424cf1558062bd048881a4218036cf5d6882ac3d9c0adb5678588d6b40db22b6e8028f802f67a588330001b70353e94c0aec7ebc58dc865daeaa22b22000dcce4aa5831da181f9)).1
private def s252 : State := .scan 949722975 1868173088 151 3
private def z252 : Certificate := (decode 4096 (inflate 110 0x199de79883eee60522db141bd4d56fdace57050dcf55671042b3ae9c180c7033d1063ef55a977bc5001e2e507b9aac0046f5e61d8d4e52c0d0578ad60aa4910003fd860074f82b1ee5099bfd27d770f6f5625f6ea0331b3d742ebd042e0bddd400045f8ac67ac10adf8b5c383037a9ca5810a60e7cb00cb7cb16338)).1
private def s253 : State := .scan 1627692975 3244093952 691 2
private def z253 : Certificate := (decode 4096 (inflate 91 0x1a4d6098d410c008eeaedd94a16900607cbe169b8c84b026712f8e733b6c01d3e95085648f7937f44cbad43000c1bd4a842c26f5661d1c610bb2722a20f8041faf2395b032dde94ce20e86890003132eb552085806562371d067ce78808ccedbd1555c2ea907)).1
private def s254 : State := .scan 1627692975 3244093952 613 2
private def z254 : Certificate := (decode 4096 (inflate 110 0x2e7be88447cf8c870337937f44cbad430055a3b119db7a5925587b2bb0dad182621884d41074b184980191d3586251fad31f9b258ec383130f447e0d5699c4be39ccedb247a5981be7b284341a8b1fd2ff0c0c391cad8196ef4a6992601d3e0325560026d8c8ee562d316047c071fd55ab34301baaa4ab060a1ea504)).1
private def s255 : State := .scan 1627692975 3244093952 571 2
private def z255 : Certificate := (decode 4096 (inflate 113 0x10a6341ae7be88447cf8c870337937f44cbad430055a3b119db0e2d4f80f1d56843fb75015b8b58a2706954db191dcac5a62c08f80e3faab566a63cc888183d15e3ab24f09c331ab6008f49bce8389426b9471842ec9c8a8803d75c8b532d12c92ac0196289c1a5536c64772b1698b023e038feaad59a98f30cf9792ab0fb65)).1
private def s256 : State := .scan 1627692975 3244093952 487 2
private def z256 : Certificate := (decode 4096 (inflate 125 0x1e884d41074b184980191d3586251fad302198ad24ca1cd5b8ca0b6d39fcc792c6ad8023d26f3a0e2509ae51c610bb2722a200f5d722d4c83424192db34b24aad78e40010b8fc461b5a304c43109a820e96309300323a6b0c4a3f5a6043314006f2ab8eb463d6613866356c011e9379d071284d728e3085d939151007aeb916a641a1367e3ab5a390f9036a904)).1
private def s257 : State := .scan 1627692975 3244093952 377 2
private def z257 : Certificate := (decode 4096 (inflate 107 0x4c00746604d22c0c9ce20b0817faee9606cd4c799110345a8b22e8b02683d8241d22bf773028594064c7cd201843be54c85cba3557018f7ab07752fdddac007a265d6a1802ad1d88ced87168344b033260af605282f02e7f0a9bfa265d6a1802ad1d88ced87168344b033263d2a4aab2f1fdba8600a1ea524)).1
private def s258 : State := .scan 1773456525 3530337536 463 2
private def z258 : Certificate := (decode 4096 (inflate 113 0x30c9c82e709adc9a7d5f064361c18987a23f06ab3053d4492b0c012a18482e709adc9a7d5f064361c18987a23f4fcbc215931e4c8643578531a0d73df442220fb2c1d012ba456e2d6289c1980f583a02b7269f57c190d87062d12c55c840d269f57c190d67dc5015b8b58be704306dabf4f8aac0183143c055806edaaf3707)).1
private def s259 : State := .scan 1773456525 3530337536 397 2
private def z259 : Certificate := (decode 4096 (inflate 119 0x46c0d12a4c420d0697486af409343233458fe97f86061c8e56c0cb77a8067a271d56a6c80623e3088d84c150c180ef7dfadc5ac513834aa6d8c8ee562d316047c07dab3f1d56eac800e8b4301c8eb5cb8b49fbf1401e2d8d4ca581a4d6098d410c008ece7fd282c0c241b901c8eb5cb8b49fbf1401e2d8d4ca581a4d60989850f5392b0cfb04)).1
private def s260 : State := .scan 1773456525 3530337536 337 2
private def z260 : Certificate := (decode 4096 (inflate 113 0x1278742e3f1186d68c1310c426a083a58c24c00c8e9ac3128fd69810cc56926520bb4ea1df2a7c0e4b257087f1f13d2c6a8fd3b4cba252a0c5e2931d300c214c301c4a19a5feec3280c98f9a40308766e09ed2ebde9c30905ce135b934fabe0c86c383130f447e0d5699c4be39ccedb247a598182cf05e3aac3d90060c0c3f9)).1
private def s261 : State := .scan 1773456525 3530337536 307 2
private def z261 : Certificate := (decode 4096 (inflate 112 0xa6e321c0cde4dfd132eb50c01568ec4676c38b41a2581994825f06a080238039081a7124f6965a73f98cdb191dcac5a62c08f80e3faab566a63cc8881a2d459174581348b58ff14d4033e51282ea4e7e30b058a2706954db191dcac5a62c08f80e3faab566a63cc8881a2d459174581348b58ff00f9e4a250ea1fbb98f79)).1
private def s262 : State := .scan 2356510725 4675311872 223 2
private def z262 : Certificate := (decode 4096 (inflate 104 0x8d4ee5306aed8215ebbb4da312aab47a359b9241dd1d9aec1a5df7a3efa13119183265ac978053d2c843fee40393c5f4d8da4deb343143c570b1a9dca60d5db042bd6de556141958a145a1b8a985598f08564ee26009071214c31ee20ad098b43714067ac110c008fc4407dd5800e18cf87982bd24)).1
private def s263 : State := .scan 2356510725 4675311872 163 2
private def z263 : Certificate := (decode 4096 (inflate 120 0x86c8643578531a0d73df44223e7c643819bc9bfa265d6a1802ad1d88ced871683019eb24f6964073fd4b1aadd8a4ca7cd11007b2150a9ac9e1d0b8fc461b5a304c43109a820c7bd5941d0beee60b8e937acd6061542c9c82e709adc9a7d5f064361c18fcca0ec9f7733cf00094c1abb60857aeed368c4aaad1e8d51e3ac1d8aaa4ada1fb7503f9)).1
private def s264 : State := .scan 2502274275 4961555456 203 2
private def z264 : Certificate := (decode 4096 (inflate 83 0x56e25de9071215d0a34ba0d4301d9a0b0857bdf1e0cd77de8fbe84c46460c994ce9fcd842bd6ef78a42b3d9d90e2f2b4b1876e89088ec3807f7a3ef830f5921833b21c59be1f04e77221513a7f363a0386032df155642819398073abd24)).1
private def s265 : State := .scan 2502274275 4961555456 157 2
private def z265 : Certificate := (decode 4096 (inflate 106 0x3852fa6a1a610bc6cfba709c331ab6008f49bce8389426b9471842ec818cdfb55bd98951a5d06a180e475ae5c5a4fdf8a00f16c6a652c0d26b04c4c29ecbc955a8bd138d8e8cc6d26f59ac0c2a8593905ce135b934f9bd1592aadf19007c266947df4262323064cb592fa6a1a610bf93d650f8ecdc2a502)).1
private def s266 : State := .scan 3085328475 6106529792 157 2
private def z266 : Certificate := (decode 4096 (inflate 85 0x18cf676438bcae4f57301bf830a9dac8c233aefbd1f7d0988c8c190d9cc120e5a37bbbc83c300c3c5cad363692c7a2421645f6ea0d8c7b9578b95a6f903e1f0733a3001e2e54ac60c6b7e5d815dffc7671042c18e0dae061beca58830cea524)).1
private def s267 : State := .scan 24293925 47707264 157 3
private def z267 : Certificate := (decode 4096 (inflate 104 0x60af0f6c177ed431c0cf556df085729f1fdb558c5cc3c303de300cbada65a06af413af0d065d6d237e6d0001178333e046086b3caa563d415606019b54b28f0f0c0f198d9c9ea9042c41a55e219b567b18000c18d6f80ab000de56baaa6c175330f0f140466b0c39cc0a300755d99593e9c16dab02)).1
private def s268 : State := .scan 24293925 47707264 137 3
private def z268 : Certificate := (decode 4096 (inflate 105 0x300af0f07bb1833f5004033cdf3d333c03cc06f3fae400633d4aeb3a74383cb3bc958c606b82f3d5fbe40c0c2ea8ac219d72061bc0ebc7ba00c117e2ec2d108635c80c3755ba744836b18d8c0f3c5cf47af8a07b2eab03a0c3006d9c9c629ef0500011783300cf445600236314f4055913b44156354)).1
private def s269 : State := .scan 24293925 47707264 103 3
private def z269 : Certificate := (decode 4096 (inflate 139 0x1822f06afb025c0000504c1f11831acd0859b8f2078f4b1a610bc6cfba709c331ab6008f49bce8389426b9471842ec9c8a8802a18c8f53f9bc775afdba977540d72bf3b0300e86858dd1e1e849bc02bc18a05c07ba9490fbc36f001e119036a63c0d700de301f2ae89d52c660053db578a1a17d684eebf95c01ff62361301be49072e01e9cfd8796216374787a82c61e955053f8b1bcaa9e82b30fb02)).1
private def s270 : State := .scan 24293925 47707264 97 3
private def z270 : Certificate := (decode 4096 (inflate 117 0x19f71e07950c643819bc9bfa265d6a1802ad1d88ced87168344b0332904be0d410047007210301a9906e48c2352dca4d4000033c578f2559a9eb32d8b58a2706954db191dcac5a62c08f80e3faab566a63cc8881a2d459174581348b58ff01ea54964ab123d64fd03573bdba8170a0c300d71b1f061b601be16780f3d6485e6faec6ed5)).1
private def s271 : State := .scan 24293925 47707264 73 3
private def z271 : Certificate := (decode 4096 (inflate 132 0xf01e30c15e49c6112c0cca412f83504011c01c840c06a64198287f86149e7f6ea00c1119db0e2d0689606652097c1a82008e00e4206035320ccf9e4a0ae667faec180094d324d45184c0c06095466af81004536dcc995a6620c1819f2f255f95eb20c01d7a08725faec3c1b8f035c0378c0f01f5d3cbab9aac13bdccc006f638c0c15e019e0c603a05c28c1bef55a877b9983f0f)).1
private def s272 : State := .scan 1248029775 2447165792 127 3
private def z272 : Certificate := (decode 4096 (inflate 135 0x5acc7c6e067aab17b34b158e7c7e7377c5b699e10ac33e3cc1e3d1ebe280603c215ca77bc440d1adddae1c181bcb16018dddad82bd8215b960094b1accab0044eceb3bcc10ac18aac33ed86fa0f649d79f6e2ea18a7f8159b6dc00e9f4458062206175405583143d4d8106cb4aa5e0c37dc50d0686b1a9aea81ab27d392a95830cfb295ac0038b801bd1555c8431384f40d871607954df3d)).1
private def s273 : State := .scan 1248029775 2447165792 97 3
private def z273 : Certificate := (decode 4096 (inflate 154 0x70c1e4b402875694eb20c9083e1e5638cfc196c0c0de88ab44642830e86df28061755fdbb59060c233aefbda2fe8dacdceebff8ed3f7aac0046f5f140303ee318e4d218c0f9e1620d0afd154c2ed7551210f2ac982360fb5f20606f9e15cc33f01c2760063d415780fc798291b00f2aafe3dac98241b7fd86247fa921795eee8e863819eaadbe58ab12d66e775ffc76bd044060a1b9e8837aff5d0043a1b14f0ab24e336db5605072c6e40f79)).1
private def s274 : State := .scan 1587014775 3104224928 103 3
private def z274 : Certificate := (decode 4096 (inflate 115 0x435800cbaffe3b2f01ea248625faee0cc088ccb31b3d75b8f5085689f1e308776bd52799f6e2b2c5f87dbbefed7aa4ec15effa22068d6ee0cc037e210119ac4a5bd4455c2c02ea5587be12901cca130eed561bdcd9543bb4030f54d615b8d440df3c8881803b15531ea6ac96cac610e9cc00b1069c165d4aa5800c3caa6f2ac7b3d)).1
private def s275 : State := .scan 1587014775 3104224928 73 3
private def z275 : Certificate := (decode 4096 (inflate 131 0x301f06601bc3c3cdb1e956f8c800eb142d93e3b30b834badc069ccf0febf5dd1f954d7554d7cdf6ec6393488e0f679d793c5eceb00c379560d77d960ecd7dac7dc006f6080003fdf20606f9223a7f2da6a3377c5b6c5066d583a727f0bdc5d7ff1d060df0a19ace9f8dc0cf55673072c93ddcc38b00e2e00d1ebcdf24304b401a3be9ea0aac886cebc56fc53d5766962b06f79)).1
private def s276 : State := .scan 1966677975 3839350496 97 3
private def z276 : Certificate := (decode 4096 (inflate 105 0x6031c867dd60c0df2ecbb9608015b8d6ef8b1c1ec1ce384b5982f1b8bace6e256a669f8d34b3c15615b8d58a733d4341a1ac61ec03ae067a9be4911867f3ed86fa01ad12c6a5c8315599e9f8c1ebf802f164a7d29615b8d0c50f44566d9ea56b3dfc1937b5981861e80ab2473830bb5d50361c36733c)).1
private def s277 : State := .scan 1966677975 3839350496 67 3
private def z277 : Certificate := (decode 4096 (inflate 151 0x31aac7830470f07c49d66861e80ac51ef78881a7d77a60dea6c01fb750140837063b4f82b6ee5cbd9eba1633a9410b4af77302bb6996cd1ab3d2b6ea433e61ce60456b006dbd03842b15edd4f0cd8678dc81d0d6e8743755388227a7f0dcf676a9046b4fe1b19d77decd055f97dba86835cf47af8a0180f975705f1f2d0068f5f14030f7ab18005475f14b3c156003864724f331bd4d575d004380c33bc960196f81c21b95979b050f79)).1
private def s278 : State := .scan 2309052825 4571223296 157 2
private def z278 : Certificate := (decode 4096 (inflate 94 0xc1198be9b1b49bd66b030aa10307b24839803eeec54fbad09dd7f2b803fec44076882c2172df6ea7b1da3d7eaa0d5db04b5ab3c83b2a7e1e18a05c117e2ec22d0d60a3e05072b22ee8de007033d9d00e7e4880c14373d558bd3f7ab0e241b83226acf0b10696b5aa924)).1
private def s279 : State := .scan 2515833675 4974566528 151 2
private def z279 : Certificate := (decode 4096 (inflate 103 0x18f01ec14373d9d90e2f2bcf8397c5eee60a35c0780f60a1b9ecec86343033c0f0a85ac8cdbc7b603c3c5cad37c81f0f8395ce74e0645007667b5c8c19c18a3e1e63c24c705398026182efda9e3819eaace61f24303c53cf01e5d7fec79633cf0008bdad829ea52ac011385f6e2aace13dabd04)).1
private def s280 : State := .scan 2515833675 4974566528 97 2
private def z280 : Certificate := (decode 4096 (inflate 131 0x3028600ab476233b61c5a0d12c0cca412f83504011c01c840c06a641b92308d4b729350051e6c80064ee535c848321bc40600eb1aca7d4f8f255f95f44e384d6e2d6289c1a5536c64772b1698b023e038feaad59a98f3222068b51645d16044a3d4f80c964aab1c1fdba9e79b0031b08b4371530ab7629329f344400c61effa0e5750cfde0fc77bb99ae0a64e0d4bf5d8ddab3c)).1
private def s281 : State := .scan 3342957075 6587939456 103 2
private def z281 : Certificate := (decode 4096 (inflate 116 0x6f3c0780f1eb8507ffef482363781c215c17c7ee2eb691baaafe39d12f34fc6e05bd557f14e8900317787879a96f03f0e03d1c418ff07c5c800c6de7db0dfab895c877401c6a130eed00c1f71333c2c70eed1ea94ac630f2fde50f60002bd9e96063ee0f3c31278f0aac0c78ea01d78f75ec08b10661ea130061baa9661e318f4df71)).1
private def s282 : State := .scan 34463475 67223872 107 3
private def z282 : Certificate := (decode 4096 (inflate 82 0x224008cd5ef1b801d9aff6b305e364589818f366096d48c29ea9aac6e8001ccaf59660552088685cc6221e8aac019db552c2deb7a52b181469744bb7445980e350967c08ccf0834e0cddb63c55571a030f4cf1566695ef0166b8dab02)).1
private def s283 : State := .scan 34463475 67223872 101 3
private def z283 : Certificate := (decode 4096 (inflate 134 0x7170068efa1ef02f53edd8c3001957bc6e2eb6f962b10ef788c7f79f6630f67858986706f445856c0f15564b6a5044c477c7a3883073f04724fdbdd2f1e8c62878adfc63a2400c5de075e1e1e7923c5c1780f00500df242b80e9dabe978d815e822628d33d3c2edfcd66b8213119930e73652b18c3c3cd4b781f879e20c3c78ea01e06b033a3c3cf3d420183b1552cc0eac67e20ced5)).1
private def s284 : State := .scan 34463475 67223872 83 3
private def z284 : Certificate := (decode 4096 (inflate 134 0xc2e1419e9cc3f6ec61800cf549e67dbf02b42ef788c7eb5e3d1df40d389216d1eee9543bb5ea8b4e248608578f477d3d4b161cc8dcaa5f4fa52ae42180353365180f37a10cc000c2cebf07bdea0839f5df9e565dd3a3600fb61be91633e5d95720c55667a7e3702bd042b5334fc68947aa904f7f6ab0c39ccf4ad410c662bc588331d54ad754b158c06068f5e6f8215d97741f958fb00)).1
private def s285 : State := .scan 34463475 67223872 67 3
private def z285 : Certificate := (decode 4096 (inflate 136 0x7dc178f0034362361305430603bdf7eb716b144e0d2a9b6323b958b4c5811f01dbf8ef25fb753db578c63910ae158febd18f652b945035524907547645ed59e160bebb061e0de0c9bbc2333ee5535d55355ab6b317e2c703dcd5b97dba80f172802bdb8b2a7fa0ddf158d5e821759eee8ee1be93e6f7815910d9c9deb3c2b7e2d6c15ed96312033ed03d15843b344bd703f4aea77731d3f00)).1
private def s286 : State := .scan 2763292725 5455976192 127 2
private def z286 : Certificate := (decode 4096 (inflate 120 0x18603c074f3c233aefbd1f7d398141cb42f7757c19759cd94becf77330190dc34506f4a55a6744bca2e5a543d9e98708314f1e3a8075e3dd02e08bf158d9b9215dc74e31f936b99780f2eb69968f7fc5819e48f1705e03c01b70353e591dc887a06ac604418d39801650280634e0b28c0f6025714969eaa6b03c33cf006a66c93cf00796dab71)).1
private def s287 : State := .scan 37853325 73729408 103 3
private def z287 : Certificate := (decode 4096 (inflate 107 0xc220c6de7db0d4237f54d1841ba0f4fd2f1b02bd042db7d7630031e3d2de1e5fbca1ea9aae355761c58c6d59e19a4d098887a88cd70427f500330c5c6cf8020cf67aa52b21803995e8629ea9b0e653931d4a04595e000311063418c7528121a16336db5604660048803b180b30187a5637aceac0f2b19f02)).1
private def s288 : State := .scan 37853325 73729408 97 3
private def z288 : Certificate := (decode 4096 (inflate 131 0x52e15e3d1df47bd57c4fd8c3cbf7943d8003a05c28cd6c58cf15962f43edd40a32130eed7a87bd5316106e83a34cf4fc6894786f975e07dba9801f7182ef0f0f352de07e1c1f71405da2332a03d60856301825d3031807634a5637a4312edc559863d08f2a856065faa460678f4ac7b6ac10c12e98673776b67ff8c584064df4fd2c89eaff6b3030c7b00304e4c6dea9aac6ed5)).1
private def s289 : State := .scan 37853325 73729408 83 3
private def z289 : Certificate := (decode 4096 (inflate 113 0x158e54ac6f0573dc831c0cf44182eaf02d4bedd8c303a5e3d1ebcdf0f921651eee61cca130eed561876782ac2b591d23567befed00fc2abb1830de552b07b2ecc00063819e97356e2745faec18038b80347af8a1ea58ab2cd677200bb44665989d307632c5781def118fef3ecc61ecf0b130318076303e9e6f0754821650f52)).1
private def s290 : State := .scan 37853325 73729408 71 3
private def z290 : Certificate := (decode 4096 (inflate 140 0x678183c1b9480e191cfd860074ff02fcbedd4342e5b1addf158c0fff17c9eee9567377c5630f7fc5749d3ab71addf158d549215a8218cc6ce2d39c475e1a0cba860f54a5644274de80aac02ed752aa10be1f9d8df7e607d7a31eca5728b0d90c86af0a6341ae7be88447cf8c60a7b7b2555bf320788de36937acd6061542c9c82e709adc980d549415d633f799e20df3801dd7ebb1803ea5023670cf338)).1
private def s291 : State := .scan 2848038975 5543800928 73 3
private def z291 : Certificate := (decode 4096 (inflate 125 0x1879c8372014f455cc3f6ea1a0d5f0c5d5ab3d2e01e9d1b0078f47af8a0181f0f9215da74e8c81ba5e3d1c4182bdea98219f6c34525a0f87c10b106cb4aa5f4fe6b0e2c038be91ab02404641f0030ec62b2c58b8507a48d4261ddaac4a58c1ecbab10ef7a14868d3383305d553584640c06a7aa986db6acf70737d3c586067a52c232063df85560c9b8f4df3d)).1
private def s292 : State := .scan 41243175 80234944 97 3
private def z292 : Certificate := (decode 4096 (inflate 170 0x190b974c33962a1bd64868c20c53db57ba3c3c78ea01d78f740b80306f9217dbebba2c8ba5e363ef55cef6ea6d800c96c6a130eed5a20aae37b753003ee305de1e1e3c5cf4a586ae2ddb81ab181228b0de06cd705bd9867563d67856a2c8ba5e363ef55cef6ec61813e9701adf0355c19806f3d5299860894418dbcfb31aa90466dd0f1a4995e8628fc419801e4781ef243d8175e8cc781b334a33a9165781ea22b21803993051f02e731abc56378027c31cfa187b002b180183d333d4df02)).1
private def s293 : State := .scan 41243175 80234944 83 3
private def z293 : Certificate := (decode 4096 (inflate 94 0x25663e37033d1063e5d56b9ac983ed86fa4fa819b922527f13a3dda2332cc532bd04ebd3a3206e93181f65404440c33d415ac06f80160cfbd66002f1b8baffdbd159630ae517e978f477d1eff8b88f774a40732bd6598eaabfdacc0c30f4055803a7aac1e6fc41650f52)).1
private def s294 : State := .scan 564975 1084256 83 4
private def z294 : Certificate := (decode 4096 (inflate 96 0x300626e308cd5d871633f355caf6ec61813e1bc5587dd61c35811637954ad542b0619f0f2b180070d60432edfa824618006a7aaeccac9683006dbd416ea46693430192d0f5125354330c26e3067c3cb2bc001be00989c16060de558dd3c6f8018227385e998606f2caf4b7a8)).1
private def s295 : State := .scan 564975 1084256 47 4
private def z295 : Certificate := (decode 4096 (inflate 164 0x66a69aeada2c3200c0780e52deb006d8e86785bf7abc2fb753c37c186d806f859e03dba78505bc3c1ba1e10c2b90f1e2e01fd4a048b7733030f1460606e806f72de03c89835c10a60af0f06f1eff8ac93a74500da98f035c0378c0f01f5d033d5e9d990c58192ed42018c1e552b060f537c020e5641dd1ef544c0c5792d00af37f0e3c035c28c07800303d2a97d0f4ee24ba175e707664316060dd54ac1ea7a2b086f5657eaa66b989eea63a1dea873f335c6c7752b0f3b2)).1
private def s296 : State := .scan 564975 1084256 41 4
private def z296 : Certificate := (decode 4096 (inflate 196 0xf3c5cebcbf3018f830db00df0b3c07b74f0a0b7878374037b0a71ac980de1e1e429bc033c18c06c07846c6fef033c0f6a8c845daac4ec83e01073e610193783300de1e1e68061382e31e9c18aac5e9f035a83def140043a1b7c6f54d7adf6ea035b3ebb87a0aaf1bbde290acf4baa502ebc9c306f2a960f768842b25a0147babc0ae6f9d8de1e780c2406f006fe126f0f7c81ae363c60780678438f01e84bc0311fc70c186c7434481f2b3780579553c6e43d159649574ef7b98e40f06f0601e1e01c3186c757b56e27e0fbb98721035a158777b998fd016abdcced5)).1
private def s297 : State := .scan 1133540325 2218455542 103 3
private def z297 : Certificate := (decode 4096 (inflate 137 0x113fc4867dd684ee80d4f842d9bedd435b83198d9ebbef476f45610f6b900fb5eafd86246614f2ab0ae9accfb7175ffc769f8564d64c12031f1b81416359a0ab00c6eed6cf82162e7759cc3cc10d6f2a96f15962c236008c81ba5e3d18c53dbd565172d2a97ce208608578e54de82b0e2c038b80ef28060ec56f05564b656308747ff565f786337110f455616033c05560c9c954b00c7a96dab3d)).1
private def s298 : State := .scan 1133540325 2218455542 93 3
private def z298 : Certificate := (decode 4096 (inflate 87 0x5791300676438b303053d2c559432018aae8f5faa83576d18532d64312af172b4d8d0c1be1f072b82e9c18cc6cf5df7a3b0f51072b9ce9dcc8dcabc5ca958de111dc37d27d40af410b173bada466d59e1821b19030f6051860a79bd018430cfa55)).1
private def s299 : State := .scan 1133540325 2218455542 61 3
private def z299 : Certificate := (decode 4096 (inflate 141 0x180dd003c078c30579271ba3c1ae01807a730f921ef08060de4a0c374037b96f01e44c1ae085730df003387ddcc0948f6005618cfc612f07c3cb247a75ed8d392b065daea81c21621f6ea7866c38686f25061ba02332da915d533f8858615137acf0b247a700e3f6c849ea0ad41fb76310e9f7583037f02b5ef8f854da3018919850f4a55c6a774033d115830064e9bd03580600eb7a9c21dd5979b1d3f02)).1
private def s300 : State := .scan 1768754475 3512447312 277 2
private def z300 : Certificate := (decode 4096 (inflate 104 0xac50a2d0dc54c2add8a4ca7cd11007b2bd24839750f4e954d28fbe84c46460c996b25f4d434c01863d44920f8c86b0213bafe57007fd88d84c2eaa26160d8da4deb35818550a9f03842c18003c5e5727ab980de10c0aed8215ebbb3057bfe40713a5eb631ea94ab00740314fa22c22200679573f24)).1
private def s301 : State := .scan 1768754475 3512447312 211 2
private def z301 : Certificate := (decode 4096 (inflate 110 0x2ed368c4aaad1e8d51fa7699744a5418bc5263a60184298603894334a015efb4b857a74c2add8a4ca7cd11007b2150a9ac9e1d0b8fc461b5a304c4313987c12509eecd74190dc54c2add8a4ca7cd11007b2150a9ac9e1d0b8f9be79282f89e9d4161802851686e2a6156ec52653e688803d92dbcc920e5708cfcfb04)).1
private def s302 : State := .scan 1768754475 3512447312 163 2
private def z302 : Certificate := (decode 4096 (inflate 125 0x12396c6a8d2e0045ec7b68d01a4d16065165c008e80e18c697c6af600875623f3afac28314ff071d566f3fb753d8e606fa2111f3e321c0cde4dfd132eb50c01568ec4676c38b41a2581994825f06a08023803908180d4cb44164b257d87f1ef140a328fd3b4cba252a0c5e2931d300c214c301c4a19a5feec3280c98f9a4030877c9eb24f6a007eee679e03f3c)).1
private def s303 : State := .scan 1942730325 3852361568 211 2
private def z303 : Certificate := (decode 4096 (inflate 88 0x88c27611686e2a6156ec52652180c1bfab07607640106e0f7a41c4857428d2e834e6e307674ff8403fdf2215c2b1fd64c7aa54223b0e01fde8fbe849bfabd78fdb213ba0366e08560c4ee5306ae80ed105585ee37f20f40d590a065be02ab0601f3f24)).1
private def s304 : State := .scan 1942730325 3852361568 157 2
private def z304 : Certificate := (decode 4096 (inflate 111 0x41b720391d6b971693f7e2803c5b1a994b0349ac131a8218011dd5fdc06d5817b587d9e8c7b295ca2c364321abc298d06b9efa2111f3e321c0cde4dc6f1596495662f7b99d1e1e18483890ae851a5d06a180e475ae5c5a4fdf8a7764aaf09d647860b5483890ae851a5d06a180e475ae5c580cf5941688f746f01dab3c)).1
private def s305 : State := .scan 2116706175 4192275824 163 2
private def z305 : Certificate := (decode 4096 (inflate 93 0xc186c22d0dc54c2add8a4ca7cd1103fc210ac21e89c6c7460623b48d845a1b8a9855bb16782c21977207c2637afd541abb60851853d5384336e47b9578b95a6c6c318f15842c0070c8e7ef910aaf49231c9a46c2a904f781a24c033c55601860ba954b061b573f24)).1
private def s306 : State := .scan 2812609575 5551932848 127 2
private def z306 : Certificate := (decode 4096 (inflate 112 0x3665e03c078f5c283fff7a1da883959e74e86e1a292d3d54dad7230183c72a634e67ad49fb7a4306cb4abf276c20c53c3cd4b781f8701e8efa0619ea24866c201879a96f03f0e03d1df6cf2c60a7bb8c177ed4f1c0b7c06ff218f98763155630220c6aa1980c0f2a965181ec04acc3b1a22b03c336f535d515679e07b71)).1
private def s307 : State := .scan 2986585425 5891847104 113 2
private def z307 : Certificate := (decode 4096 (inflate 114 0xc117b5b057b3d594fd801971b781f8701b01e11bd7df1bcaa8432ae5279171a683d8215c277401cc339620c1bf10d89fb7a4330ce440cf0559861e3ee0f3c312780f6cc7b2441878f1d403af1ee817045e0cdef02b032e3f287b000740187635355c863e61cf958c01860ba954ac6031d54cc30665e14f8aac0f0cf3c4e17b71)).1
private def s308 : State := .scan 28995975 56652376 127 3
private def z308 : Certificate := (decode 4096 (inflate 99 0xe3557bc6e07b712b180c12e98672206fc416579608547273654c64b1de96f73d061e3c7503d1556065c6c75ebab680147954b28759f85593284c3831dd585698d54eb81aceb3bc958c06098c440c3781ca982bd802019e55cf999e121a7aa958033d2b2709860a3cf4ad752c5df02)).1
private def s309 : State := .scan 28995975 56652376 101 3
private def z309 : Certificate := (decode 4096 (inflate 155 0x18e24c780aac4190c10032d2af14299f0f822327f2da6a0e0d96954bc1861756f55945cb4aa5e0c33ef7a70dc34525b6782ab36db807d94c12d0037a02b0631ea58b3adc862c67a22f1bedd4db1dd4ac864c339bb83300cfbd5609def118fef3ed86a11be1f0430433ed8630ec60aac93c8b8c1ea9ac3991b63c5580675bef59ae090cc339bb8333e1f042b28e9d190374bc6c07ac10b130ce440cf535856e343143d1159b67a958f50556300fb0f)).1
private def s310 : State := .scan 28995975 56652376 89 3
private def z310 : Certificate := (decode 4096 (inflate 105 0x3c1bc61810dcf4b9ab3c3aafd776b0c663672718a7b7ab54fb75019cdddae1d6682ab54f8f0c65a55e28533e4879c258c1914f507b9ab00c6ee0cc037cf4b173bace61e60030dd54dec28c0671bb0c2b8563faf463d94ae5161b21b34b30a08c842d87675d03dee66785f40d5e2b96ee8007ec3cb338)).1
private def s311 : State := .scan 28995975 56652376 73 3
private def z311 : Certificate := (decode 4096 (inflate 165 0x1705e3c00d108341a5d21abd024d0c8cd163fa5fe181872395b032dde94d324d45184c0c060600df2fc75e01f44e36f03f9709dd7f2b803fec46c260a860c077befd6ecd255da3f1fec94c1abb60857aeed368c4aaad1e8d51d86d594313b20f6acf0ac977731e30f06f6080030034e0b847a74640db3d7030c6d5821695eee60063819ef9e20ae4ba706255e2d0060df0f8220a7fb6dc5d4316337c3e086096803477d3d4155910d981bc2c0ae862d0abae8f73f0774dd03f00)).1
private def s312 : State := .scan 28995975 56652376 67 3
private def z312 : Certificate := (decode 4096 (inflate 110 0x3d210045215140c49a2f060353500608f59a10bb69e40f1e98e5efbf5b8b58a2706954db191dcac5a62c08f80e3faab566a63cc888180d5e827b4bef7a73f604571bbba523c9680579bf8700edd665f03f1f0aa44707b652baee9dec31f158c3d9e95dd74e01c32392799fe631c9874e61e6096ea20e5d2faec6ed5)).1
private def s313 : State := .scan 99802122975 197608637704 131 2
private def z313 : Certificate := (decode 4096 (inflate 82 0x70d84cd28fbe0c4e2085608cfe0c63d363692de963607edd40523611686b053d975bb7dba86835475faa83030df073b2fd772bd1ebf540cb7c21745f6ec600151d7ea87bfe2b7e38bb07ac92290acf556733debc9e2f67583daa907)).1
private def s314 : State := .scan 108739626525 215044693972 97 2
private def z314 : Certificate := (decode 4096 (inflate 84 0x3c1bc1937e442b85636f6f5708f7bc463f75fff7a411b1bc0610b52fb750030f172b4d8d0c19e2b0874dc80618036cf5df7a3c8acd0860dca8218cc6cf5df73d6164218036cf5d0b19b5649140078b41f92c46b5a06d915b740f2aaf60107)).1
private def s315 : State := .scan 1489583925 2906009378 97 3
private def z315 : Certificate := (decode 4096 (inflate 97 0x695fd27dd684ee80c3db2c1d253f89fe3a5e3d1df6d12c725c8315599e9f8c7a82caa1dda019ea94ac93c8818636ac0b9d0e6a99f7ac386b02172e9867377066f65de1720c55667a7061be7860864640c3781aae430daa15830336ac10b1b9a3c70061e552c5d5158f0cea502)).1
private def s316 : State := .scan 1894178925 3686267102 73 3
private def z316 : Certificate := (decode 4096 (inflate 121 0xcbf303910ae158d82bd9217d0f4e6043a1baa83577e54f8435ee582000632d2af172a563755421649f6ea1a173188ccb31b31ec9101119966274c1d8f83a70dc3187635355d8c191401d99591631b54ad549215878f03006220c6de7db0d4237f54d184064df4fd2631ea94abb59bcaa8f9ef3a36008cd5d861ea22b25a015ebaa88ac8980dab3c)).1
private def s317 : State := .scan 1894178925 3686267102 61 3
private def z317 : Certificate := (decode 4096 (inflate 168 0x60f06f18600326f0a89d2edf535698eb2608e43633aefbd1e454f8acb15ed7c7dd7ffde90319eb072b8ae9deafdf206061752aa10c9b95043198d9ebbee0175406111dc37d27d7700af7fd140078b947abf802270b85307634456708061eda5a210ac67b75078e3c446c03033d11fa3f6ec618000dbfef910ae15520eaa9fcb69a83ed7abf61801d9e10f2b94c339bbe2b181f0730e124332cc6cf5d4ff82c3991b9578866d5821620d2a97830df3c8a0029eaa61b560e5f0faec7b38)).1
private def s318 : State := .scan 2347325325 4559228714 67 3
private def z318 : Certificate := (decode 4096 (inflate 146 0xc7bd08f21b9ecec8716636ac1d6d3f8545f8bb08b435829e8ac21f372c10021578dc5d4316337c3e48a89fcb69a838365a543d8215a99a785dbe94ac93c8a17e1566dbe6552cbabe0cf0c3ce4018cc6cf5df7a3b7a2b087b5ca19f6c37d27d770f6149359dcd1eed119966002bd9221a173188c3764608630763015645a70678adfc3c78185a98732bd7cf1065e1c4c012d07c00b2ea8aab25a0ca3b7954b78aac18dcf)).1
private def s319 : State := .scan 2755966275 5428327664 103 2
private def z319 : Certificate := (decode 4096 (inflate 116 0x1baf03d8003a05cebcea4867d779d30ea5072c33ddcc0fb61be93e61ce7aa5927bb99ae099e9f8dc0a0b1aa9246c4fd80197781d787879e48f1705e03c06cf3c19e58ab20d66172e98673767a963301957bc6e07b714db02157889f6e94b30c3c7dc1e78624f7528116063ee0f3c0f6de81ab032e3f2da1591633c0566036aa627104)).1
private def s320 : State := .scan 3002769225 5907297752 97 2
private def z320 : Certificate := (decode 4096 (inflate 114 0xd7ef287b000740b9d79d490cfa815e9217d1eee8ede37175b4cb73724744fd8c7bc963bd2de3db01e03cccdb8cff05887dba80974c339bb83300dffe684fdbda7e978e54c67ac91013f60065c6de079e1e3ee0f3c3127b6ac10b10b974c0c601d8d4d66038d4261c18e7958de0087032d0ac630f2fda841878f4ab033d9eb04)).1
private def s321 : State := .scan 41133825 79828348 89 3
private def z321 : Certificate := (decode 4096 (inflate 109 0xc3995eb2cc7deb9ab26143692657a18a3f10572bbba52039937a2ac30f5115731a144a20c68319efe314f3cd817e6f03cf0f173c1667a4993057b3c333c2990bf9c08ac60063c5d4ac1e99b64808dd1644067acf0b1b900baecccc3030c01110c53e06ab1ba00192db3330029e5bc556150752a958de01b54b39f)).1
private def s322 : State := .scan 41133825 79828348 71 3
private def z322 : Certificate := (decode 4096 (inflate 109 0x33c3ce419cddf16db1419d4a0e7dc26f3ed86fa4fa815e9217d1eee9480e657acb303b7e0564b69a83830c73e56a6032a88063aa96f15bf8dd1f12d7ea87b242e1bddccc066ef8b6d30ec7e0af73bdccc0fd418e3a188831b79f6c37ea487fe18c2197688cca801edebdab3b9a3dd8df022b060628782b30fb00)).1
private def s323 : State := .scan 3298123575 6478971728 83 2
private def z323 : Certificate := (decode 4096 (inflate 110 0x31969578b952b1837955085d27dba9884c466598d9c9ea924356106037479e07ae3d0f7182efda9e03c7bbcc10b00f77572657acb4aabd043bf0d8c1e3c7a5bc3cbf7943d8003e7e087be1e92657acb31f7ae6d12f00111a34ce0cc36ac10ac60067500ebc3c3cd9f652c42e5c06af158c06018a3e00595e079eb04)).1
private def s324 : State := .scan 45179775 87553672 83 3
private def z324 : Certificate := (decode 4096 (inflate 101 0xc8951645d2630f7105d2faee0cc3004468d331ec10b1b9a3b1a706fb2958c10d8dd16451619b5608c5a74646112883187b3c2c6e406db6ac08cd16898023ddb81aac629e79b02fcded9181860088d9958de000de02ccb42c3040088f76806f2a958c71201da1667807954cd38418f4b39f)).1
private def s325 : State := .scan 674325 1287554 71 4
private def z325 : Certificate := (decode 4096 (inflate 133 0x30c3c2410cbb44665400f6f5ed599b8c23357bc7cee2f5a746c0119030cf50560c7e4b030e4c6c079b8a4e0b0636b578ac6f0f56236c3004468cc782ac23230894418dcf2b60802ea81aac611a89e921bcf2b06226008f6ca30cf879650283064dc6f155631b1203d420c181eda0dd1e669c75e19545e99861fa2b1bc7aea55d995878067c86eaa6f2aeceac60019eeaa6f2a9999b)).1
private def s326 : State := .scan 674325 1287554 61 4
private def z326 : Certificate := (decode 4096 (inflate 149 0x1e56685e0c6835cf7d1088f9f190e066f26fe89975a8600ab476233b61c5a0d12c0cca412f8350400c60f52a4b255c91eb2f03041accee1fb75319ece8f7109e9fb018c0740b9d79d490cfbad09dd01b65072b22e9c18cc6cf5d0b19d4a489c9fb9f64877a9587964d541abb6682ac81ef731c78012e98673770661b56485721d398732bd65a540c1bcb1601f6ec61813e9744bb74455e9dad6882b35c6d7752b0f0fd2a958fa55)).1
private def s327 : State := .scan 674325 1287554 47 4
private def z327 : Certificate := (decode 4096 (inflate 179 0x63520361c343792b1c1abbdd5813f1f0ab54818d399e9843eeea00023317d37cacf7f006400106e0f799f0f82161deee94b0395a6b44163b0e01db80ddd564c80766560c01801cfa018f4ac2a6f1ec67846c1e2f75455c5a2718613ed53d70efcc07f52998187dbd4b2830cfba8ec14f40564cf7bcde851686e2acf05650fdbb18604341975fff7a1da8839817ebb833022306cb4abc5a00c1be1f242b98e9d5af1e8efa1ecbaae4332cc6cc0d4fdeac3991b954bdeb3c304b400c0af4500eb755421d1593f2ac6f52)).1
private def s328 : State := .scan 80358818175 159261755752 151 2
private def z328 : Certificate := (decode 4096 (inflate 92 0x19b5d8b3ffe30ef2754fbba3bc2b1b053d536c8fdba8683676438b3033e486a0fbba3b48d845a1b365eff97d3f880c233aefbd1e440caf490b86f77302bbffef4818d5e92160c706d77de8ecf921620d0abe500c2eaa548b4de1560c0193a67c08ad583d33e0507)).1
private def s329 : State := .scan 88262964225 174674183728 151 2
private def z329 : Certificate := (decode 4096 (inflate 82 0x2430dd541abb60181bcab075f4fe17cad3636930ea7aaa10ad5be3cc7c5d845a1b8a035520e560dd3a1c0cf57ef910ae177610b42fb750119f57ef903033c0610ac886cf5d6e034e64880c14373d1067e22290acf0de88b00c0cea524)).1
private def s330 : State := .scan 1317357675 2568737996 73 3
private def z330 : Certificate := (decode 4096 (inflate 169 0xc743a19e11b90c375506aed8215fa8041dfd3fd68600db3d77de8f220657a0e5605d3a1b86fa4fbac181bc5610bd4fb7501e3d1ebef94030ba9558574d64c12031f1b819e18a3faa58834abc50a60ec79ab0f6702df0355803846f80160c63d8041ce5c3bf4a83198d9ebbef476f45610f6b960801e8bd65a552f061bfaa909fcb69a83836598f4a55802f113d975e7d5ec1d9eff06618003110636f3ecc6a6bab7ab08c81ba4c60f40d594518e7d00c14f2a959f92c6e68f1c1ee7d0df9)).1
private def s331 : State := .scan 1868809725 3619585358 67 3
private def z331 : Certificate := (decode 4096 (inflate 105 0x14f0c35506aed8215ebbb37a89085f03dee63f27e3a5e3d1c419ffe584fc6119abde3712337c90b00f774a40732bd7ce78560c4418eacaa410b2e618fb80111a34cf4f0b9cdc4b2df5d83061128831b7919030dfc0be5f9db04000c4418d9be7319eb04478f031169b8c19f02430cea4614796dab02)).1
private def s332 : State := .scan 30636225 58380409 43 4
private def z332 : Certificate := (decode 4096 (inflate 126 0x7e41e4dde119030fe88daac8cd8678dcd1fa018e7a3bb306601ddd54a5b8fcec797d45560181ba051e5613bb98603a7aac0d5e2b18212de55a8f1e3741d9d60c06f2aed0b303a19e2ea5580f1e374f2a9861e5bc059863753053c31f75b21976889ea0aad17b77073718466aedea9ab2260019b54df3d478f03116fd154de55cf958f1a10600cf6d537c3cdf02)).1
private def s333 : State := .scan 1731138075 3364852964 73 3
private def z333 : Certificate := (decode 4096 (inflate 98 0xc3c78b82ebffef483890a8f0f67907352fd772f18032ebffef43b51072b3ce9d1b00062f596957886ff0745c8315599e9e167aa9caa1d1f30ec606ab90cc9bd1555c1866dba94911e3c0c4ed8732bd659bde05cafced820006303dd8f0de88ac968328f1cb42b06f1555833f565)).1
private def s334 : State := .scan 1731138075 3364852964 61 3
private def z334 : Certificate := (decode 4096 (inflate 166 0x29e1e0f061f5937756ecf7bd0a35ad9f75a13bafe37a070857b5def11b4c8b8dc0cf67671072f93ddd2ace6ef8b1c01b560e79c24866598d9eba175e9215a8218cc6ce2d39c475e1a0cba860f54a5644274de80aac02ed752aa10be1f9d81ae3f2001814390e2f2b4b1876e2b2c7e0fdba86d77de8fbe84c46475e839ad7ebb064df4fc6e067aab39839649eee61cca130eed56252c60f4b2550eed56252def02c2b71add9ea0ac38b00e2e006f45557210c4e33f2470dd19b38)).1
private def s335 : State := .scan 2201343075 4268309276 67 3
private def z335 : Certificate := (decode 4096 (inflate 111 0x31e28c064c6730f3817ddda11e487b5eafd8600767843cae41884c3bb5ea93b3e1f243d6101937d3f4b2203a9410ac18aaeb2a856a659d61395ec913c3173a0c0018bd65a552f06185d52c55a86b2608cd5ef1b801d3e2b7f7dbde8521a36b39e560c4419e6fb8a3c78188b4dc61190373cb1b907c3f9d1b9c16dab02)).1
private def s336 : State := .scan 2727972675 5279106932 61 3
private def z336 : Certificate := (decode 4096 (inflate 142 0x30f36345a1b8a980c19f71617643c78186f3ed86fa4f9bd15962cc3edd4300e1311996636606b3cb15a877bd0a434699e9cf50561cca12de80b01ea6f921819e18fa4fbad09dd7f1bd44843b6e43c781806119abde3700f922f69d2a8cd5ef113edf81ad59dcd1eec6f8115830314f73566c61e3c0c018a2c8ba4c60f7355aaf6ee0e6e308cd5e3cf5821637347630f600bd9e158790a0c44c1f002db57f565)).1
private def s337 : State := .scan 3202879725 6285432032 73 2
private def z337 : Certificate := (decode 4096 (inflate 112 0x1e624f01e03a79e7e50f41a5df7a3b3e1f0733e103d57bc6e2eb1fb7e5d58477b99a7d2e98672c41837c90c18498878f1e96f0f2fde50f602d105561bdba81400c23357bc4e2085b2faec62bc78078f1e96f0f2fde59c411ab4e9b8c233578f1ea0ab33c692650ea7d29660033a3cf03d77c3cc03147954ac60379657b04)).1
private def s338 : State := .scan 47804175 92432824 73 3
private def z338 : Certificate := (decode 4096 (inflate 124 0x78b82234699e9f8d5e82376e95888d1a67a7b3dfdd6f7330186e9e79b02fcde079e1e3eec43169d4289606733d330cdbc7807f7182ef0f3d67858ab4323939b2a6d811218a3e0498018f4cebd9e98e3a18948325a1ea22ae0cc3001853d1555830c39f2b1800743a67756119180f60059752a958c0afb7954ac63624aa606f2cecf223d2b5d6314f3d4df02)).1
private def s339 : State := .scan 52506225 101377936 71 3
private def z339 : Certificate := (decode 4096 (inflate 123 0x436ed119966274cf9215906fb58b8506008db0c01118f9be7b839b8c233dd55832a0eaa5335c6c08dd16451696b56085e2faee631b61802234660af6087ee1b019f871e01d3c3d70baa88aca1d329f036619d78f00f1e2bc56060c00d6f80aac6e80b3b35d503561e01803a183e1fce635bd54de80ab1810d634e4abce633d4b752330187a9b6aa78df02)).1
private def s340 : State := .scan 783675 1490852 61 4
private def z340 : Certificate := (decode 4096 (inflate 106 0x1e594783061e2e569b1b0c67c3e0e7c5faec76f58a183ed86fa4faee1ec2926b2f09046e8b22e931a71044ad3a3230894418d0633c155913000c0de552db5678594faa958797ac6222008db0c00614f40d592d060073e861bc0d5730aa158de1eac46dbcaa560cdb7a84c001bcac9c262d0ac3c3d8df0f)).1
private def s341 : State := .scan 40259025 76473931 59 4
private def z341 : Certificate := (decode 4096 (inflate 94 0x6c3b3b05d67a55cb8791484c3bb5ea0359e58ab08d65e720dccdc6119abb7a0ab08c8c225106373cad82003dbf267461e5c0c089d5a18c61ed94ac1889e933656c1775561e3c0c07a6f8115818f1478f0310d8d87a2ab08c8cea59f2b0f0606f87a7862e15e954df00)).1
private def s342 : State := .scan 18225 33883 53 5
private def z342 : Certificate := (decode 4096 (inflate 129 0xc07965d4cc3033c311ba2c8ba4c69c4112afb58b9d06008db0c006f8160cc28780ade06ab1e18e3d1a18a7b680c9ce7cac3c1bc55829e18b8506075bc556eaa6f6d25a063c31a2529064b41f3d3d70cf060607ccac1b6f40d58f147c1ad0ad752a9829e181853caa56ba96eaa59efe6b0a8a7ce04581833e009863a01bcabedaa962ea5581d5aeb1baa95879733d4df00)).1
private def s343 : State := .scan 18225 33883 37 5
private def z343 : Certificate := (decode 4096 (inflate 188 0x3a7b52f37e954b63e76378f03060af24e3747835c1dba9aac9ba24187a126f00af06281701e3721b8ec3b7ede8acb16e1f6ea6d82ef9f3000127bdc765f4b97002455d1ecf60e6113cfc9f543a61046fd801581ef52b1f9fccd70a3c3cbfda0c0c2e75783dba98679e1e6c7406dff7c88570ac6c14f51210ddb945c01a3d7eaa0d5d1ec0a0e5c17bba531a84c3bb5ea034e2485761d3a3206e978d9f04404466540f0aae433261ce60486833d57bfe60bed647f2a958c0c77b1ddd4aa560c0183c1ba3e00601ba7954c33dea1307e552cc3f00)).1
private def s344 : State := .scan 18225 33883 23 5
private def z344 : Certificate := (decode 4096 (inflate 246 0x32e15e4e106ee6660036c037c2cf01edd3c2126f87c11e93f78b81eca777330ce8f078f5c28c1801e30c15e49c6e8f06b80601eb45fd6b5930470181b601be16780f6e9e1416f0f06e83d4490eb8409bf7107ce186f423c060df187837833645650cfde28d7042982bc3c1be56f06f4e7106d5faec19500fbaa94f0acbc0de55330c7dc017f405561edf83cfe560d3fa0ab03eb65067b1ba7a126f00af06281701e3721b915e6087ec209dea59464258287435792374630dd1e0d704783c1b6f51158df3b1e214336b95ddcc31e0dd0c37da3cf1f1e03ab06f4458060307837da1c959184d9d766564c5828f8015819dba52b342f1f748c371d876fdbd583fe20b46f77300f06f2a95957745fc08e1c33f2a98f52)).1
private def s345 : State := .scan 861586875 1693607872 157 3
private def z345 : Certificate := (decode 4096 (inflate 119 0x1b67aefb83ffc5665d3a1d1addf16da61cfc90aeb3a706377c58e00ea5248a003c5ca0f73558008debcdf3d8c7259f002cbabc0b0a086331b3d75b80d5e921620d2af172a4352924600151d79be08588d6b40de194b0067525ee20ad410c6eed70eb3c1561ece04e604588d4b6d0c39cd94b1066000252de8aab000de56baa2ab0f63d4df3d)).1
private def s346 : State := .scan 861586875 1693607872 127 3
private def z346 : Certificate := (decode 4096 (inflate 144 0x8c81a18de552ec9f8fc6860df023f87ddcc0b54818cf59e253b363854d73b21b441576df6ea01870dcf6740f2c5e37dbb18005475f7ca019f2eab0044e17ca958c1bdbd94b0395216acf7de069a54bae189c2183cad7545610c3994fb95a6019ea58b46fb7501f49f75acf2c5635def11895cf47afbe500df0f9215de74e0c6ef8b6d37ff8b173baffe44d5b89821b19d7030c6d59e960c706938c73fd70f65d8f79)).1
private def s347 : State := .scan 946333125 1857505408 151 3
private def z347 : Certificate := (decode 4096 (inflate 121 0x18cb4abc5ca958c1bcaa842e93edd40a0e6598d9eba17db8acb15649ac9824063e3702b6d5b89825a00d1c419f3d2b72c014033c5560033d2df9ab001cfb7175ffb1e2b2c55d8c1914f501a7104304b401a318a7a94b0f601a72552c079eb0440732372a97830c2eaa9aae4218034e99f652c5cc1e552cbaa88abb1c1981db80ac18c1e8ac89adcf)).1
private def s348 : State := .scan 946333125 1857505408 103 3
private def z348 : Certificate := (decode 4096 (inflate 163 0x300e86858dd00c7553ac7edd40a0237db80aadc990a0ec22c061bf35a83f6efbe1baa835a2fe7dacdce23ffef37a58ab46d6635ad9f5de74c36ac9231c9a45b62837555fe43160644182ea8aac0311daa15830061e954ac1ea54216cbf3b60800188830e1b9ecec8403b1f83cee5b3d77de8ec3bcc91353f036cf5df7a3b7a10f9b95077175ffc765e1e554217a9f6ea0233eafd8624661cfc90b173baffd82eae6ab0011bd79be7b18e4b057b002b0f7fc560c441bf3c)).1
private def s349 : State := .power 1031079375 2021402944 103 1 2
private def z349 : Certificate := (decode 4096 (inflate 82 0x2360f8330223f7a3efabd043607ddcc0854d73b218d0c0dfd52ebbddcc08e7ef910a89d5248b69fc2a41f49f7583033bcc90aecba706377c5d801a71078c002a3afbe500c2eacbab0011bd7df19f0f8246393486303e7858b19bfbb85)).1
private def s350 : State := .scan 1031079375 2021402944 127 3
private def z350 : Certificate := (decode 4096 (inflate 129 0x1218ffa331b3d77dc02ea80c21cd729f6e2ebff8e833e655839749eee6043bb5eafd8607b072b24e9dcc8dcabc50a60e7e08808cfa83d5355c2c014237c3cadf83d2b5d5bd564b656308776bd43d927bfb55894b1acf7fb1832280301b560458833006f01560c53d4a5800e7db891fea0856a0863316655c8431384f40d5721034686281754563ac67a96ef311030f4df3d)).1
private def s351 : State := .scan 1031079375 2021402944 97 3
private def z351 : Certificate := (decode 4096 (inflate 101 0x170a30601e0c5561513a5f855604c8002851686cd97b042c91e9c18ef4823633a9410aca19fc2a8106e0f7a40c69c490b66f774776ffbe40c0cf15963b6e5cb006dff7c8aa490b11ad6cfaef3a61b564918e4d22dbfa8275e4f1790de4c11067c039c7a559ea95085a2fcec197c6e40f79)).1
private def s352 : State := .scan 14124375 27316256 97 4
private def z352 : Certificate := (decode 4096 (inflate 104 0x8b4dc31969578b952b1837955085d27dba8685cc62332cc6cc0c7a962b28b96954bc186fb8f5e7db891fea0856a0863316655c8431384f6f55913004b69a83834418dcf404440ddb8ac7583b1da033c2b08cc99aabd2b0f67b118600e650960a3e1e58890de02b0b7ade06abd3b5b9e56c1005df02)).1
private def s353 : State := .scan 14124375 27316256 61 4
private def z353 : Certificate := (decode 4096 (inflate 218 0x61e3c3787837c61e0de0ce7959833fbf30180dec718182bc033c18c0740b85183037c862d3a67c3dc9d9958c18d6f8ab087edd434ac60c69cc3cad587b6ca0e6cc20325a015e6fe1c7806b8518036d29e9c03a3b7a02ab1c64375a61ed95b1d990c5819558bf86452b19de79c1801da1574d7551210c0b9608007f821819f1701b01e11b1bfbc0cf170af24cc3b44b1605f6ea3f1c181e4b402bcdfc3a4d0c6f455b23f6ee328516030de94ba47bde29f889779829ee6af01f8fd75bb286fb8979deee94b0395a6b44163b0e01db80ddd564c80766560c0180f8075c3d4a842d57e760ebea07a15631878f1703f600561e3c5c3b2)).1
private def s354 : State := .scan 724899375 1427274376 181 3
private def z354 : Certificate := (decode 4096 (inflate 83 0x4ac61e2e54ac6f975785def140078b940147c3e0880c14373d2e6ac1231c9a431b9fef033df7aac9f003e93ea059e0aac0046f5e61d8d4e52c0d04e605ef1ee223000aeda65a067acf0b0638345a730031de4adf88301aceb780ab3e73c)).1
private def s355 : State := .scan 724899375 1427274376 157 3
private def z355 : Certificate := (decode 4096 (inflate 120 0x60c22d9b2bac67f0a61c37554f82b407edd4030e433ebbce987528215db74ef65475f7c61ce61f04332fd760089c2f952b1bc06ff5d0043a1b14030f67bef034498f0158061bcab06bbe0fefd77dc0eaabfb76b20c184675df7cdc10e2bf5dc2c01f49f5dc02bd92203050dcf44182eae6ac38906e0b00df3cebc9e2f67584e53df056429bf0f)).1
private def s356 : State := .scan 724899375 1427274376 127 3
private def z356 : Certificate := (decode 4096 (inflate 116 0xc441bd8e303057806787b03037da2132000b537a06ca1fb7631368c062466143d295e83acc1a157c6f40d593201d9958300603e01d71ed960e86b73c00c37552e49ef788c48196c0c0dea6cc1fb750178eb1eafefdacdcf5b3ebbce99f0f821a57ebb0044e17ca958c1bdbd94b0395216acf7de069a54bae189c2183cad754218f79)).1
private def s357 : State := .scan 1028345625 2011159348 103 3
private def z357 : Certificate := (decode 4096 (inflate 104 0x64dfd5fbe442b85061bd2a10e9b906220c38365a55e2e50057b0730e100178dc5d7fede8acb157219966367271be5d59b6dc5d6df5358063774f81ab2201e558f7aa56c1000315599e9f8c1ebf802f164a7d29615b8d0c51f65888181e554f54d8732a28c73e8060af4aa6780b0018f52db54df3d)).1
private def s358 : State := .scan 1028345625 2011159348 73 3
private def z358 : Certificate := (decode 4096 (inflate 176 0x1807831106f0f28a1837c3cb4e7a743ad520e2429863dc4158633f8918f4d8da4b053d2c5c83def14a3d23611686b051ffe2b2ee9d3ee569b1b0c6f45658ab66d64c706d77de8f22b3cb16141ae47ed9399ea03601ea52b0600cb6785593b89d9d60c15e96dab048398f877e950c305a83917ddd299f72b4d8da4debbb0879dc8311061c6b77c5d807a03085719f1e60f1e8f5f7c61ce4ab076a4fe0d969578b95216ac1cd384b183229ea8b4e6e258834abc4336acf63000a88de2aab000dd5766962b06f79)).1
private def s359 : State := .scan 82453089375 163228287728 151 2
private def z359 : Certificate := (decode 4096 (inflate 89 0xccec8717950653fe0ae21d667dd684eebf8cf83958033f0043a1baa83576c03037c020e5877bb98716d9ebbef47df062bd072e2bddcc09b9822fc5d845a1ac14f40e10b42fb763000a8ebf554ff82b0011bd7df2806f9246393488e0f679d793bd73f24)).1
private def s360 : State := .scan 1129494375 2205787672 97 3
private def z360 : Certificate := (decode 4096 (inflate 125 0x3fdf2215c2b1fd40d9b83959f74e8d80339bbe2db6283780c21b5720c55667a7e3702df2c5856bc7a318a7a037f90ccb313a67e2222068d440c779ebc367067962b25a0c000c21ddaf549e66378acb15671ac982380398673774f555fc0178dc00cf505e9c358c0147cf0ad41c14e4abd7b45fc1937b5981871637c090111b3aac029e55f756119030f4df3d)).1
private def s361 : State := .scan 1230643125 2400415996 97 3
private def z361 : Certificate := (decode 4096 (inflate 91 0x4f831c0cf676431a181be05072b02e9d1bfc74bc7a38831fe0f8b9062ab33d3c2e733d404466540e79620d966f40d590a63ab5d5e061c358003a34cf4fc69a1ea58b80fb750d0b98c4664c3f0ab28a3143c0fa75430a3e0856c1000311061b553d15583057b65)).1
private def s362 : State := .scan 16858125 32438054 61 4
private def z362 : Certificate := (decode 4096 (inflate 124 0xad80579bf871e01ae146487e56857b4eb2008570a9f44608fdbb18e650a2d0d60af6085823d3a835c8fdb212f58275e3f6c0c0cdab3d9b982d4c15ecf0ad58c1005d5015843aa4861ecf60e5c07bb99e1f6a95818f14f3c236014f2e15ef7888601cfd9e187877e60bea2ab177965197e61baa02b173a0c0119184863e6f879851f028a0de02b08cbd4adcf)).1
private def s363 : State := .scan 80071993125 158352336032 127 2
private def z363 : Certificate := (decode 4096 (inflate 88 0x9dca60d5db042bd6c60f61511900c44347afd541abb60851be7b07554fe57f49f75a13ba8b73e0ed29fc341975fff7a411b1bc0f0a05ac9824063e37033d558bd3e10ac9f063819e8833fab1800546fa0619b567a6086c662d3981160c7061e95aa924)).1
private def s364 : State := .scan 1195104375 2328710824 73 3
private def z364 : Certificate := (decode 4096 (inflate 154 0x32e3ae1e9a2bf6ee0ec7f5e8c7abd0438a7ddd29006dff7c88570ac7f57acf20e5755d3a33279171b819eaace60e5927bbba70dc37d27d40a7c5658ae13e3e15e3d1ebcc3b1f82b36db8bac7ecf058ee1a292df0aae1600fd40106d58395d8eeed08f2470af1e8f5f140f4218572c10003110636f3ecc600a1f7aac96d35070618a7a072a60a3e01d7034e13d05564b41947bb44665409c412231f8318f5080fd154c2ed7554e53f219d48df3d)).1
private def s365 : State := .scan 1312655625 2554069936 73 3
private def z365 : Certificate := (decode 4096 (inflate 120 0xd08f01830d845a1b8a9855bb16f81c21620f7bc47ffde9071215d0a37ce09072e9bddd2901cfb7175ffc89ab07624fe5b4d41c1b2d2a97830df0f82162619cddd3f9bd386e18df3d2b5043140b42ae427a5bc5658b1f7001817688ccb314c1bcb1701f6ec61813e974c0c67aa52b25a0143aac7b3dc1cdf4f1619b5604560c4baa5028c301eb3c)).1
private def s366 : State := .scan 455625 853633 53 5
private def z366 : Certificate := (decode 4096 (inflate 88 0xac378183780ac180de5581ad0b00c4e4de554355130006f0f4aa614796ea48063ab5d4b7552cc30336618fc91a89e9264c147c12230c064b403b1a22b226036acf11e3c0c458de555e95abc5971878f0301e9be1e6f2a95818f1478f272552db54df00)).1
private def s367 : State := .scan 455625 853633 43 5
private def z367 : Certificate := (decode 4096 (inflate 117 0x3c85378783741832df446600f7ede060cef25943a3c18f6a7c05986063078f72907baa06f4d139cfcaa58181ea91ba0fcac0f2db58c61edf8334932bd4418d3882161bebb064df4e1e8aab25be161c35811630bab699b8a6c8b0f39018dacf52db567860850c182bd2a9b3873163c05829e80ab00c069c95a9eaa6180e9eabb3330fa55)).1
private def s368 : State := .scan 455625 853633 31 5
private def z368 : Certificate := (decode 4096 (inflate 251 0x1d30f037878790a6f00cf06301b01e11b1ba01bd975f07dba9e79b3cf1b903a1add0e033c5c2bceeacdbedd4037ac01b63a19e2eaa22ad5b59ae9e2c66f0f06d9f3d2bbae9d0e859e03dba78505bd6782ae0bedd404641e0394b7ac139c446000f08d8dfde7aa52c0070c6f7cb65189018ea463d441cddc3971e9584f6ea601ae061d9d5c0f6ea637edea7c05987f87958783741c1aa878e1b7b0e1edf8c06f181e03eba78b19bc3c1b8e8f2bd243de10790a6f00cf06301b01e11b1bfbc0cf170af24ccf8041d493f89815f5535f9f5b063dfb781833d4158debb18035c6c33c0c18f035630d8e867819e2acc7ec00ad82dfb78183037c08f5748701d60c367955b34e88d99610c63aa9584f6ea0c19544301adeaa6f40d9b38)).1
private def s369 : State := .scan 11390625 21347383 37 5
private def z369 : Certificate := (decode 4096 (inflate 144 0xcb8c783741c18f06f061beca5777aef1c307831d6abf3b56836c39c9550c7bf0b00c2bc89ce0e3c3a48dd7a560db7a06ac98c80de569cc3d07067acf0ac78f203006c33c6e6a85633bb987063c1bc18678aaac278f8f00579f32a960c6d6e7e323c1e0db0e730241c180cf75530c7abd8173a22036b550ac0c181be789e8301a600c8a4e39cc67a96ef2608f01d5aea8aac1811e0f4055767587999f002db54df02)).1
private def s370 : State := .power 729 1093 5 4 5
private def z370 : Certificate := (decode 4096 (inflate 113 0x1ec487862e15e954c6de80aacbad94f3cd829e7db7537a11ba19e0c69c1fb86f17030d8678183050e8679d4a04806f030606170af5d50361d141aec57b750c7bb32b29237559ea0ac3aa1ad76336f1e3a81e0deb01e5837cf0aecf5d8c5c6cfbf4cde11107e6cb41f5d805790c61b3e0550c1da1611107c11eebb1bd48d6bb)).1
private def s371 : State := .power 729 1093 5 2 5
private def z371 : Certificate := (decode 4096 (inflate 78 0x1ecc78a78783c7bc61803c07830c29e8ab16e418884781ae01bc60780fa7d4da57207c186e806f72de03c1bc155ec7c7c29bc033c18c06c07bd4d576306b85180f07c0baf0d1e55228036b3d60e6ce1b79ec6633b54d6bb)).1
private def s372 : State := .scan 34463475 67223872 73 4
private def z372 : Certificate := (decode 4096 (inflate 114 0x6287433c2360f83300de1e0fae6b26060a3cb779823a5f6b170a0f481b6b82e9d1b001bc3c3c853787b65784fe5a0143a3c196f80ab01e0c9c954b00c3d2ac196782b0e1ac0018601ae363e0c36cf9e1701eee61ccb7ec15ec00ac07430f4abd71e95a733d2c6e68f1c0787adfb401b0ecec175f75611993379567a561edab71)).1
private def s373 : State := .scan 37853325 73729408 73 4
private def z373 : Certificate := (decode 4096 (inflate 124 0x1be0c78378c3007c8ba74640c3c8537b36f89f83e0c374f4556109378f601ce63cb15a8f6ea0e0c060f0f214de019e5d50355b46b3b9a3c70f0f170a0c0cf36acf39d1c078783154301e0cfb400a79574f82ac23230908601ae363e0cf54a61ccb7ec15ec00ac07430f4abd70f2a9bd535644c012d00a1d06de27bb99f00405bd6eaa63c0d59ad6db54df71)).1
private def s374 : State := .scan 41243175 80234944 97 4
private def z374 : Certificate := (decode 4096 (inflate 87 0x4861a1bc94186e87a9abddedd8c3027c37478783033a940b9d1c0787830378ab01e0c14f40560187a959eb04c1cde0cc037878790a6f529592d00a1d1e0c9cc00c07831d48c0336a9be7a56c100031550c19f680f37957aedb6a9be0486b73d4df3d)).1
private def s375 : State := .scan 564975 1084256 43 5
private def z375 : Certificate := (decode 4096 (inflate 139 0x3c3cf173af0f2e0603c23206d4c78f54a77564c03c9680579bf60af67acda746c0119036a5861ea22b25a0143a3e9eaa5603cf4acb3cb1ab8f3037954c57b9981e5947c25bd8200b85061806b8d8f830db3ee2560bbb99ebf2a96066cf6aa78611107c57580386b027d3188e6d0111b3aac028f2a99e88c39900cf4ac3dd4906d67acf0b1b9a3c707b9fc19becbce8d8023206aa160df0f2b6087b88)).1
private def s376 : State := .scan 28995975 56652376 73 4
private def z376 : Certificate := (decode 4096 (inflate 110 0xde0c9bbc23206d4c781ae3a9410ac977731f06033c6e400de9c9bf09a763e0c36c781b32e407c186d9f0f2c4186e9e80ab25b528273a360060af00cf3d41649eee61ccb7f0e3cbaa2aac07c186e9e8aac031db552c182bd8215b04000c44186c7430f600580f5bd54c033aa987dd55dac7a59752b006d67a96dab71)).1
private def s377 : State := .scan 41133825 79828348 97 4
private def z377 : Certificate := (decode 4096 (inflate 146 0x20cc300b85061806b8d8f830db03f4a29fd7a094290c7e1ac61ec00f784feb1aa85f27bba3b1c0c1be1e5927bb987160f2ac3d535846676c38b18ef3efb7c063d9b3049dbd01583053d0158061ea567ac13073783302233261ce61e5a27bb981119937a06fcb900e7c31cf95ab6d63d529576bad31aa856b01be01ce6f40556001819f680cb3ab00c7a56baaa72901cca473830bb5d4aa601ecf4ad754556119030f4df3d)).1
private def s378 : State := .scan 41133825 79828348 67 4
private def z378 : Certificate := (decode 4096 (inflate 127 0xc7ae38f00c06cf8028a7e306f00cf06301b3e045867bba52030c035c6c7c186d806fa7d4d681f6ea1adcf170a0c0cf17545556038f035cf155645836cf8015a126fff19d187830301e10e3c035c28c07cf0fd840606f25061ba01bc1863d4d621f6ec61813e1ba3c3d093780578f5824463f8e30305783d811603d093783e05ef3c5a157061baf7aa58183050f79)).1
private def s379 : State := .scan 45179775 87553672 97 4
private def z379 : Certificate := (decode 4096 (inflate 124 0x8b4dde1198901a70685faee343140baa02eeb949a2e0f879cf09630618763b400a79bdbd5846c01190374a39398115a99a7eeac2b6078aab214cf37cf50d6e9818ed0ab908f4aa5831ea100181baa95833a920dacf58260e6f6b305e364589818c1f02f7dbe031ea7d29873291dbf680147954c29e80ac0063d2b1e9560f37cf4ad820006220c36ae7d0db2)).1
private def s380 : State := .scan 49225725 95278996 97 4
private def z380 : Certificate := (decode 4096 (inflate 106 0xc11b000307b00714ff5b06cb31e88af63e3e19f6630f6cbd79f44c6f0355d8c7a5543c06fe0c9bdacc0c38b185d50395438315e304298d54c19ea94c39948e72552c031ea5ba920272bd2b7e6230c01cca130eb7c55594518e7d00c147c010d4fa22c2333b6f2ac3d3830bb5d54a5846c00c15e954df02)).1
private def s381 : State := .scan 674325 1287554 59 5
private def z381 : Certificate := (decode 4096 (inflate 116 0x1b30cafa5819d187830476387878b8506067806e80f58275e9cc170a0c300d71b1f061b601bc186fb8bb69d1b004640da98f035c0336cbaa0ac3990fd174e898dd54b74fb750d060f2a98f035600030de552d53edd43418f4b3d415ac07a67c00ac1819b5648608f03ef29e184441f15d600e1ac0030f4ab9f430cea4614796ea502)).1
private def s382 : State := .scan 3202879725 6285432032 73 3
private def z382 : Certificate := (decode 4096 (inflate 114 0x181ba00780f035639dee638f000792d00af37f0e3c035c28cb45fc36f730a18300f83300de1e1e429bc033c18c06d5923569d1b004640c3d6d4fc187a5897dba80064e0f0bf5dd8c1914cda0183b159b560886b756e343147c08ac93a756e35f38173a4063b3ac3baac0043a3ffa814440c0f2aa3e1e56b00f4b2ea80c787bd5)).1
private def s383 : State := .scan 3489704775 6840028976 97 3
private def z383 : Certificate := (decode 4096 (inflate 108 0xdca4792d00af37f0e3c03066d615d398c075ef54ae177730e1ac03c182387878b85073b63c05e37201c369fb406185d52c5846c0119034cb31b236e10073eb253e88d2b900e7d64e7a1a0d0d6355100cf37c139d6d88cc987dd55c8664de8aaaec6f533c0d60039f57b061976baa02ac8b065daeada0327388)).1
private def s384 : State := .scan 47804175 92432824 85 4
private def z384 : Certificate := (decode 4096 (inflate 86 0x31169bd6e35623d5295a277bc463fbcfb3183d4a55802f113edd11615b8d7ce05ce9018eceb0b44155913004b69a83830c50f0355e922c6f879806067da0f604560c44186de558f67b839bdacc11eaa1600d6f5530db6d58121a1637a54a47b65)).1
private def s385 : State := .scan 3832954425 7501967264 97 3
private def z385 : Certificate := (decode 4096 (inflate 128 0x378326ef08cc480d392a9615eee6001802bd8015d174edc03e04bc9fedac94f8aac0303140ba954ac18a7b2ec386b007a86b76e01f022cb3ddcc0f1b039e8c9fcfb71e15927dba86834358c078aaae42189c2186f2c5846c01190374b220f9ea022332a073cb106cb37a06acdb7ccaa583d54d61199dde2bc56b018f511103578c12767c00ac181bc0560187a959eb04)).1
private def s386 : State := .scan 783675 1490852 67 5
private def z386 : Certificate := (decode 4096 (inflate 112 0x33a3218c375405611100464611aabde37138821681eee61cca130e8f9876344565165d792c418628f87a1a9f055846c011903019ea58af447baab8330c00188837aa856aa15b05e1563c061c98d8023357bc44c6fcd584640d1619d48ac015e9587aeaa9ca7e437da599592d06000de56aa15830de81ab292336db54df02)).1
private def s387 : State := .scan 18225 33883 43 6
private def z387 : Certificate := (decode 4096 (inflate 93 0x1a506bbe00980f2b18e8c0cb8df4b39a8c0c4fd801581833aa161f501560187a5533079987860a7a600ca2c8ba5910f7815a6f6ec61813e9701b65110c785570661800311063550ac18af15b05dd55cc20ccf2a9bcab9f2b062923755da1561e80c76223d801bcab9f)).1
private def s388 : State := .scan 18225 33883 23 6
private def z388 : Certificate := (decode 4096 (inflate 126 0x1e3ccc83036c37c70c6ebd811581ebb181bc3c786f4e503748707967792b1bc3c7bd083078378c3001ae363a187b002b88e9d190307879382c078f4ab0f57a085c0faec1ae75737cec637d2a98e868537a705b1f3b1bc78d480579bf871e3c2ae43e3d80f08c81b531e06b9e0aae37b753e7e8aab00c7a558c01aef2a9983f0155d740cf3d460c32ed754059b54)).1
private def s389 : State := .power 729 1093 5 2 6
private def z389 : Certificate := (decode 4096 (inflate 54 0x1f704f2a96add4cbbf1da179c381e3d2aa3e045819b18f2ea7ebdcce83031ef36674642986de558057a5bd4739828f2dd4a046b5d8cdbccd73b54d6bb)).1
private def s390 : State := .power 729 1093 5 2 7
private def z390 : Certificate := (decode 4096 (inflate 26 0x1e3d7795976b3b823c31800c550c0cf031e9583037c02223d2b578d6bb)).1
private def s391 : State := .power 729 1093 5 2 8
private def z391 : Certificate := (decode 4096 (inflate 3 0x1edd6bb)).1
private def s392 : State := .power 729 1093 5 2 9
private def z392 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s393 : State := .power 729 1093 5 2 10
private def z393 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s394 : State := .power 729 1093 5 2 11
private def z394 : Certificate := (decode 4096 (inflate 1 0xf)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s41.Closed ∧ s209.Closed ∧ s371.Closed ∧ s389.Closed ∧ s390.Closed ∧ s391.Closed ∧ s392.Closed ∧ s393.Closed ∧ s394.Closed := by
  have h0 : s0.Closed :=
    checkCertificate_sound z0 s0 [] True.intro (by decide +kernel)
  have h1 : s1.Closed :=
    checkCertificate_sound z1 s1 [s0] ⟨h0,True.intro⟩ (by decide +kernel)
  have h2 : s2.Closed :=
    checkCertificate_sound z2 s2 [s1] ⟨h1,True.intro⟩ (by decide +kernel)
  have h3 : s3.Closed :=
    checkCertificate_sound z3 s3 [s2] ⟨h2,True.intro⟩ (by decide +kernel)
  have h4 : s4.Closed :=
    checkCertificate_sound z4 s4 [] True.intro (by decide +kernel)
  have h5 : s5.Closed :=
    checkCertificate_sound z5 s5 [s4] ⟨h4,True.intro⟩ (by decide +kernel)
  have h6 : s6.Closed :=
    checkCertificate_sound z6 s6 [s3,s5] ⟨h3,⟨h5,True.intro⟩⟩ (by decide +kernel)
  have h7 : s7.Closed :=
    checkCertificate_sound z7 s7 [] True.intro (by decide +kernel)
  have h8 : s8.Closed :=
    checkCertificate_sound z8 s8 [s7] ⟨h7,True.intro⟩ (by decide +kernel)
  have h9 : s9.Closed :=
    checkCertificate_sound z9 s9 [] True.intro (by decide +kernel)
  have h10 : s10.Closed :=
    checkCertificate_sound z10 s10 [s9] ⟨h9,True.intro⟩ (by decide +kernel)
  have h11 : s11.Closed :=
    checkCertificate_sound z11 s11 [] True.intro (by decide +kernel)
  have h12 : s12.Closed :=
    checkCertificate_sound z12 s12 [] True.intro (by decide +kernel)
  have h13 : s13.Closed :=
    checkCertificate_sound z13 s13 [] True.intro (by decide +kernel)
  have h14 : s14.Closed :=
    checkCertificate_sound z14 s14 [] True.intro (by decide +kernel)
  have h15 : s15.Closed :=
    checkCertificate_sound z15 s15 [s14,s13,s12,s10,s11] ⟨h14,⟨h13,⟨h12,⟨h10,⟨h11,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h16 : s16.Closed :=
    checkCertificate_sound z16 s16 [] True.intro (by decide +kernel)
  have h17 : s17.Closed :=
    checkCertificate_sound z17 s17 [s16] ⟨h16,True.intro⟩ (by decide +kernel)
  have h18 : s18.Closed :=
    checkCertificate_sound z18 s18 [s17] ⟨h17,True.intro⟩ (by decide +kernel)
  have h19 : s19.Closed :=
    checkCertificate_sound z19 s19 [s18] ⟨h18,True.intro⟩ (by decide +kernel)
  have h20 : s20.Closed :=
    checkCertificate_sound z20 s20 [s19] ⟨h19,True.intro⟩ (by decide +kernel)
  have h21 : s21.Closed :=
    checkCertificate_sound z21 s21 [s20] ⟨h20,True.intro⟩ (by decide +kernel)
  have h22 : s22.Closed :=
    checkCertificate_sound z22 s22 [] True.intro (by decide +kernel)
  have h23 : s23.Closed :=
    checkCertificate_sound z23 s23 [] True.intro (by decide +kernel)
  have h24 : s24.Closed :=
    checkCertificate_sound z24 s24 [s23] ⟨h23,True.intro⟩ (by decide +kernel)
  have h25 : s25.Closed :=
    checkCertificate_sound z25 s25 [] True.intro (by decide +kernel)
  have h26 : s26.Closed :=
    checkCertificate_sound z26 s26 [] True.intro (by decide +kernel)
  have h27 : s27.Closed :=
    checkCertificate_sound z27 s27 [s26] ⟨h26,True.intro⟩ (by decide +kernel)
  have h28 : s28.Closed :=
    checkCertificate_sound z28 s28 [] True.intro (by decide +kernel)
  have h29 : s29.Closed :=
    checkCertificate_sound z29 s29 [] True.intro (by decide +kernel)
  have h30 : s30.Closed :=
    checkCertificate_sound z30 s30 [s29] ⟨h29,True.intro⟩ (by decide +kernel)
  have h31 : s31.Closed :=
    checkCertificate_sound z31 s31 [s30] ⟨h30,True.intro⟩ (by decide +kernel)
  have h32 : s32.Closed :=
    checkCertificate_sound z32 s32 [] True.intro (by decide +kernel)
  have h33 : s33.Closed :=
    checkCertificate_sound z33 s33 [] True.intro (by decide +kernel)
  have h34 : s34.Closed :=
    checkCertificate_sound z34 s34 [] True.intro (by decide +kernel)
  have h35 : s35.Closed :=
    checkCertificate_sound z35 s35 [] True.intro (by decide +kernel)
  have h36 : s36.Closed :=
    checkCertificate_sound z36 s36 [s35,s34,s33,s32,s31] ⟨h35,⟨h34,⟨h33,⟨h32,⟨h31,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h37 : s37.Closed :=
    checkCertificate_sound z37 s37 [] True.intro (by decide +kernel)
  have h38 : s38.Closed :=
    checkCertificate_sound z38 s38 [s37] ⟨h37,True.intro⟩ (by decide +kernel)
  have h39 : s39.Closed :=
    checkCertificate_sound z39 s39 [] True.intro (by decide +kernel)
  have h40 : s40.Closed :=
    checkCertificate_sound z40 s40 [s28,s27,s25,s24,s22,s21,s36,s38,s39] ⟨h28,⟨h27,⟨h25,⟨h24,⟨h22,⟨h21,⟨h36,⟨h38,⟨h39,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h41 : s41.Closed :=
    checkCertificate_sound z41 s41 [s15,s8,s6,s40] ⟨h15,⟨h8,⟨h6,⟨h40,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h42 : s42.Closed :=
    checkCertificate_sound z42 s42 [] True.intro (by decide +kernel)
  have h43 : s43.Closed :=
    checkCertificate_sound z43 s43 [s42] ⟨h42,True.intro⟩ (by decide +kernel)
  have h44 : s44.Closed :=
    checkCertificate_sound z44 s44 [s43] ⟨h43,True.intro⟩ (by decide +kernel)
  have h45 : s45.Closed :=
    checkCertificate_sound z45 s45 [s44] ⟨h44,True.intro⟩ (by decide +kernel)
  have h46 : s46.Closed :=
    checkCertificate_sound z46 s46 [s45] ⟨h45,True.intro⟩ (by decide +kernel)
  have h47 : s47.Closed :=
    checkCertificate_sound z47 s47 [] True.intro (by decide +kernel)
  have h48 : s48.Closed :=
    checkCertificate_sound z48 s48 [s47] ⟨h47,True.intro⟩ (by decide +kernel)
  have h49 : s49.Closed :=
    checkCertificate_sound z49 s49 [s48] ⟨h48,True.intro⟩ (by decide +kernel)
  have h50 : s50.Closed :=
    checkCertificate_sound z50 s50 [s49] ⟨h49,True.intro⟩ (by decide +kernel)
  have h51 : s51.Closed :=
    checkCertificate_sound z51 s51 [s50] ⟨h50,True.intro⟩ (by decide +kernel)
  have h52 : s52.Closed :=
    checkCertificate_sound z52 s52 [s51] ⟨h51,True.intro⟩ (by decide +kernel)
  have h53 : s53.Closed :=
    checkCertificate_sound z53 s53 [s52] ⟨h52,True.intro⟩ (by decide +kernel)
  have h54 : s54.Closed :=
    checkCertificate_sound z54 s54 [s53] ⟨h53,True.intro⟩ (by decide +kernel)
  have h55 : s55.Closed :=
    checkCertificate_sound z55 s55 [] True.intro (by decide +kernel)
  have h56 : s56.Closed :=
    checkCertificate_sound z56 s56 [s55] ⟨h55,True.intro⟩ (by decide +kernel)
  have h57 : s57.Closed :=
    checkCertificate_sound z57 s57 [s56] ⟨h56,True.intro⟩ (by decide +kernel)
  have h58 : s58.Closed :=
    checkCertificate_sound z58 s58 [s57] ⟨h57,True.intro⟩ (by decide +kernel)
  have h59 : s59.Closed :=
    checkCertificate_sound z59 s59 [s58] ⟨h58,True.intro⟩ (by decide +kernel)
  have h60 : s60.Closed :=
    checkCertificate_sound z60 s60 [] True.intro (by decide +kernel)
  have h61 : s61.Closed :=
    checkCertificate_sound z61 s61 [s60] ⟨h60,True.intro⟩ (by decide +kernel)
  have h62 : s62.Closed :=
    checkCertificate_sound z62 s62 [s61] ⟨h61,True.intro⟩ (by decide +kernel)
  have h63 : s63.Closed :=
    checkCertificate_sound z63 s63 [s62] ⟨h62,True.intro⟩ (by decide +kernel)
  have h64 : s64.Closed :=
    checkCertificate_sound z64 s64 [] True.intro (by decide +kernel)
  have h65 : s65.Closed :=
    checkCertificate_sound z65 s65 [s64] ⟨h64,True.intro⟩ (by decide +kernel)
  have h66 : s66.Closed :=
    checkCertificate_sound z66 s66 [s65] ⟨h65,True.intro⟩ (by decide +kernel)
  have h67 : s67.Closed :=
    checkCertificate_sound z67 s67 [s66] ⟨h66,True.intro⟩ (by decide +kernel)
  have h68 : s68.Closed :=
    checkCertificate_sound z68 s68 [] True.intro (by decide +kernel)
  have h69 : s69.Closed :=
    checkCertificate_sound z69 s69 [s68] ⟨h68,True.intro⟩ (by decide +kernel)
  have h70 : s70.Closed :=
    checkCertificate_sound z70 s70 [s69] ⟨h69,True.intro⟩ (by decide +kernel)
  have h71 : s71.Closed :=
    checkCertificate_sound z71 s71 [s70] ⟨h70,True.intro⟩ (by decide +kernel)
  have h72 : s72.Closed :=
    checkCertificate_sound z72 s72 [] True.intro (by decide +kernel)
  have h73 : s73.Closed :=
    checkCertificate_sound z73 s73 [s72] ⟨h72,True.intro⟩ (by decide +kernel)
  have h74 : s74.Closed :=
    checkCertificate_sound z74 s74 [] True.intro (by decide +kernel)
  have h75 : s75.Closed :=
    checkCertificate_sound z75 s75 [] True.intro (by decide +kernel)
  have h76 : s76.Closed :=
    checkCertificate_sound z76 s76 [] True.intro (by decide +kernel)
  have h77 : s77.Closed :=
    checkCertificate_sound z77 s77 [s76,s75] ⟨h76,⟨h75,True.intro⟩⟩ (by decide +kernel)
  have h78 : s78.Closed :=
    checkCertificate_sound z78 s78 [s77,s74,s73] ⟨h77,⟨h74,⟨h73,True.intro⟩⟩⟩ (by decide +kernel)
  have h79 : s79.Closed :=
    checkCertificate_sound z79 s79 [s78,s71,s67,s63] ⟨h78,⟨h71,⟨h67,⟨h63,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h80 : s80.Closed :=
    checkCertificate_sound z80 s80 [s79,s59] ⟨h79,⟨h59,True.intro⟩⟩ (by decide +kernel)
  have h81 : s81.Closed :=
    checkCertificate_sound z81 s81 [s80,s54,s46] ⟨h80,⟨h54,⟨h46,True.intro⟩⟩⟩ (by decide +kernel)
  have h82 : s82.Closed :=
    checkCertificate_sound z82 s82 [] True.intro (by decide +kernel)
  have h83 : s83.Closed :=
    checkCertificate_sound z83 s83 [] True.intro (by decide +kernel)
  have h84 : s84.Closed :=
    checkCertificate_sound z84 s84 [s83] ⟨h83,True.intro⟩ (by decide +kernel)
  have h85 : s85.Closed :=
    checkCertificate_sound z85 s85 [s84] ⟨h84,True.intro⟩ (by decide +kernel)
  have h86 : s86.Closed :=
    checkCertificate_sound z86 s86 [s85] ⟨h85,True.intro⟩ (by decide +kernel)
  have h87 : s87.Closed :=
    checkCertificate_sound z87 s87 [] True.intro (by decide +kernel)
  have h88 : s88.Closed :=
    checkCertificate_sound z88 s88 [s87] ⟨h87,True.intro⟩ (by decide +kernel)
  have h89 : s89.Closed :=
    checkCertificate_sound z89 s89 [s88] ⟨h88,True.intro⟩ (by decide +kernel)
  have h90 : s90.Closed :=
    checkCertificate_sound z90 s90 [s89] ⟨h89,True.intro⟩ (by decide +kernel)
  have h91 : s91.Closed :=
    checkCertificate_sound z91 s91 [s90] ⟨h90,True.intro⟩ (by decide +kernel)
  have h92 : s92.Closed :=
    checkCertificate_sound z92 s92 [] True.intro (by decide +kernel)
  have h93 : s93.Closed :=
    checkCertificate_sound z93 s93 [] True.intro (by decide +kernel)
  have h94 : s94.Closed :=
    checkCertificate_sound z94 s94 [] True.intro (by decide +kernel)
  have h95 : s95.Closed :=
    checkCertificate_sound z95 s95 [] True.intro (by decide +kernel)
  have h96 : s96.Closed :=
    checkCertificate_sound z96 s96 [s95] ⟨h95,True.intro⟩ (by decide +kernel)
  have h97 : s97.Closed :=
    checkCertificate_sound z97 s97 [] True.intro (by decide +kernel)
  have h98 : s98.Closed :=
    checkCertificate_sound z98 s98 [s97] ⟨h97,True.intro⟩ (by decide +kernel)
  have h99 : s99.Closed :=
    checkCertificate_sound z99 s99 [] True.intro (by decide +kernel)
  have h100 : s100.Closed :=
    checkCertificate_sound z100 s100 [] True.intro (by decide +kernel)
  have h101 : s101.Closed :=
    checkCertificate_sound z101 s101 [s100,s99] ⟨h100,⟨h99,True.intro⟩⟩ (by decide +kernel)
  have h102 : s102.Closed :=
    checkCertificate_sound z102 s102 [s101,s98] ⟨h101,⟨h98,True.intro⟩⟩ (by decide +kernel)
  have h103 : s103.Closed :=
    checkCertificate_sound z103 s103 [s102,s96,s94,s93] ⟨h102,⟨h96,⟨h94,⟨h93,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h104 : s104.Closed :=
    checkCertificate_sound z104 s104 [s103,s92,s91] ⟨h103,⟨h92,⟨h91,True.intro⟩⟩⟩ (by decide +kernel)
  have h105 : s105.Closed :=
    checkCertificate_sound z105 s105 [] True.intro (by decide +kernel)
  have h106 : s106.Closed :=
    checkCertificate_sound z106 s106 [s104,s86,s105] ⟨h104,⟨h86,⟨h105,True.intro⟩⟩⟩ (by decide +kernel)
  have h107 : s107.Closed :=
    checkCertificate_sound z107 s107 [] True.intro (by decide +kernel)
  have h108 : s108.Closed :=
    checkCertificate_sound z108 s108 [s107] ⟨h107,True.intro⟩ (by decide +kernel)
  have h109 : s109.Closed :=
    checkCertificate_sound z109 s109 [s108] ⟨h108,True.intro⟩ (by decide +kernel)
  have h110 : s110.Closed :=
    checkCertificate_sound z110 s110 [s109] ⟨h109,True.intro⟩ (by decide +kernel)
  have h111 : s111.Closed :=
    checkCertificate_sound z111 s111 [] True.intro (by decide +kernel)
  have h112 : s112.Closed :=
    checkCertificate_sound z112 s112 [s111] ⟨h111,True.intro⟩ (by decide +kernel)
  have h113 : s113.Closed :=
    checkCertificate_sound z113 s113 [s112] ⟨h112,True.intro⟩ (by decide +kernel)
  have h114 : s114.Closed :=
    checkCertificate_sound z114 s114 [] True.intro (by decide +kernel)
  have h115 : s115.Closed :=
    checkCertificate_sound z115 s115 [] True.intro (by decide +kernel)
  have h116 : s116.Closed :=
    checkCertificate_sound z116 s116 [s115] ⟨h115,True.intro⟩ (by decide +kernel)
  have h117 : s117.Closed :=
    checkCertificate_sound z117 s117 [] True.intro (by decide +kernel)
  have h118 : s118.Closed :=
    checkCertificate_sound z118 s118 [] True.intro (by decide +kernel)
  have h119 : s119.Closed :=
    checkCertificate_sound z119 s119 [s118,s117] ⟨h118,⟨h117,True.intro⟩⟩ (by decide +kernel)
  have h120 : s120.Closed :=
    checkCertificate_sound z120 s120 [s119,s116,s114,s113,s110] ⟨h119,⟨h116,⟨h114,⟨h113,⟨h110,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h121 : s121.Closed :=
    checkCertificate_sound z121 s121 [] True.intro (by decide +kernel)
  have h122 : s122.Closed :=
    checkCertificate_sound z122 s122 [] True.intro (by decide +kernel)
  have h123 : s123.Closed :=
    checkCertificate_sound z123 s123 [s122] ⟨h122,True.intro⟩ (by decide +kernel)
  have h124 : s124.Closed :=
    checkCertificate_sound z124 s124 [s123] ⟨h123,True.intro⟩ (by decide +kernel)
  have h125 : s125.Closed :=
    checkCertificate_sound z125 s125 [] True.intro (by decide +kernel)
  have h126 : s126.Closed :=
    checkCertificate_sound z126 s126 [s125] ⟨h125,True.intro⟩ (by decide +kernel)
  have h127 : s127.Closed :=
    checkCertificate_sound z127 s127 [] True.intro (by decide +kernel)
  have h128 : s128.Closed :=
    checkCertificate_sound z128 s128 [s127] ⟨h127,True.intro⟩ (by decide +kernel)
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
    checkCertificate_sound z134 s134 [] True.intro (by decide +kernel)
  have h135 : s135.Closed :=
    checkCertificate_sound z135 s135 [] True.intro (by decide +kernel)
  have h136 : s136.Closed :=
    checkCertificate_sound z136 s136 [s135,s134] ⟨h135,⟨h134,True.intro⟩⟩ (by decide +kernel)
  have h137 : s137.Closed :=
    checkCertificate_sound z137 s137 [] True.intro (by decide +kernel)
  have h138 : s138.Closed :=
    checkCertificate_sound z138 s138 [] True.intro (by decide +kernel)
  have h139 : s139.Closed :=
    checkCertificate_sound z139 s139 [s138] ⟨h138,True.intro⟩ (by decide +kernel)
  have h140 : s140.Closed :=
    checkCertificate_sound z140 s140 [] True.intro (by decide +kernel)
  have h141 : s141.Closed :=
    checkCertificate_sound z141 s141 [] True.intro (by decide +kernel)
  have h142 : s142.Closed :=
    checkCertificate_sound z142 s142 [s141,s140,s139,s137] ⟨h141,⟨h140,⟨h139,⟨h137,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h143 : s143.Closed :=
    checkCertificate_sound z143 s143 [] True.intro (by decide +kernel)
  have h144 : s144.Closed :=
    checkCertificate_sound z144 s144 [] True.intro (by decide +kernel)
  have h145 : s145.Closed :=
    checkCertificate_sound z145 s145 [] True.intro (by decide +kernel)
  have h146 : s146.Closed :=
    checkCertificate_sound z146 s146 [] True.intro (by decide +kernel)
  have h147 : s147.Closed :=
    checkCertificate_sound z147 s147 [s146,s145,s144,s143] ⟨h146,⟨h145,⟨h144,⟨h143,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h148 : s148.Closed :=
    checkCertificate_sound z148 s148 [s147,s142,s132,s128,s126,s124,s136,s133] ⟨h147,⟨h142,⟨h132,⟨h128,⟨h126,⟨h124,⟨h136,⟨h133,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h149 : s149.Closed :=
    checkCertificate_sound z149 s149 [s148,s120,s121,s106,s82,s81] ⟨h148,⟨h120,⟨h121,⟨h106,⟨h82,⟨h81,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h150 : s150.Closed :=
    checkCertificate_sound z150 s150 [] True.intro (by decide +kernel)
  have h151 : s151.Closed :=
    checkCertificate_sound z151 s151 [s150] ⟨h150,True.intro⟩ (by decide +kernel)
  have h152 : s152.Closed :=
    checkCertificate_sound z152 s152 [] True.intro (by decide +kernel)
  have h153 : s153.Closed :=
    checkCertificate_sound z153 s153 [] True.intro (by decide +kernel)
  have h154 : s154.Closed :=
    checkCertificate_sound z154 s154 [] True.intro (by decide +kernel)
  have h155 : s155.Closed :=
    checkCertificate_sound z155 s155 [] True.intro (by decide +kernel)
  have h156 : s156.Closed :=
    checkCertificate_sound z156 s156 [s155,s154,s153,s152] ⟨h155,⟨h154,⟨h153,⟨h152,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h157 : s157.Closed :=
    checkCertificate_sound z157 s157 [] True.intro (by decide +kernel)
  have h158 : s158.Closed :=
    checkCertificate_sound z158 s158 [s157] ⟨h157,True.intro⟩ (by decide +kernel)
  have h159 : s159.Closed :=
    checkCertificate_sound z159 s159 [] True.intro (by decide +kernel)
  have h160 : s160.Closed :=
    checkCertificate_sound z160 s160 [s159] ⟨h159,True.intro⟩ (by decide +kernel)
  have h161 : s161.Closed :=
    checkCertificate_sound z161 s161 [] True.intro (by decide +kernel)
  have h162 : s162.Closed :=
    checkCertificate_sound z162 s162 [s161] ⟨h161,True.intro⟩ (by decide +kernel)
  have h163 : s163.Closed :=
    checkCertificate_sound z163 s163 [s162] ⟨h162,True.intro⟩ (by decide +kernel)
  have h164 : s164.Closed :=
    checkCertificate_sound z164 s164 [s163] ⟨h163,True.intro⟩ (by decide +kernel)
  have h165 : s165.Closed :=
    checkCertificate_sound z165 s165 [] True.intro (by decide +kernel)
  have h166 : s166.Closed :=
    checkCertificate_sound z166 s166 [] True.intro (by decide +kernel)
  have h167 : s167.Closed :=
    checkCertificate_sound z167 s167 [s166] ⟨h166,True.intro⟩ (by decide +kernel)
  have h168 : s168.Closed :=
    checkCertificate_sound z168 s168 [s167] ⟨h167,True.intro⟩ (by decide +kernel)
  have h169 : s169.Closed :=
    checkCertificate_sound z169 s169 [] True.intro (by decide +kernel)
  have h170 : s170.Closed :=
    checkCertificate_sound z170 s170 [] True.intro (by decide +kernel)
  have h171 : s171.Closed :=
    checkCertificate_sound z171 s171 [] True.intro (by decide +kernel)
  have h172 : s172.Closed :=
    checkCertificate_sound z172 s172 [] True.intro (by decide +kernel)
  have h173 : s173.Closed :=
    checkCertificate_sound z173 s173 [s172,s171,s170] ⟨h172,⟨h171,⟨h170,True.intro⟩⟩⟩ (by decide +kernel)
  have h174 : s174.Closed :=
    checkCertificate_sound z174 s174 [s173] ⟨h173,True.intro⟩ (by decide +kernel)
  have h175 : s175.Closed :=
    checkCertificate_sound z175 s175 [s174,s169,s168,s165,s164] ⟨h174,⟨h169,⟨h168,⟨h165,⟨h164,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h176 : s176.Closed :=
    checkCertificate_sound z176 s176 [] True.intro (by decide +kernel)
  have h177 : s177.Closed :=
    checkCertificate_sound z177 s177 [] True.intro (by decide +kernel)
  have h178 : s178.Closed :=
    checkCertificate_sound z178 s178 [s177] ⟨h177,True.intro⟩ (by decide +kernel)
  have h179 : s179.Closed :=
    checkCertificate_sound z179 s179 [] True.intro (by decide +kernel)
  have h180 : s180.Closed :=
    checkCertificate_sound z180 s180 [s179] ⟨h179,True.intro⟩ (by decide +kernel)
  have h181 : s181.Closed :=
    checkCertificate_sound z181 s181 [s180] ⟨h180,True.intro⟩ (by decide +kernel)
  have h182 : s182.Closed :=
    checkCertificate_sound z182 s182 [s181,s178] ⟨h181,⟨h178,True.intro⟩⟩ (by decide +kernel)
  have h183 : s183.Closed :=
    checkCertificate_sound z183 s183 [] True.intro (by decide +kernel)
  have h184 : s184.Closed :=
    checkCertificate_sound z184 s184 [s183] ⟨h183,True.intro⟩ (by decide +kernel)
  have h185 : s185.Closed :=
    checkCertificate_sound z185 s185 [] True.intro (by decide +kernel)
  have h186 : s186.Closed :=
    checkCertificate_sound z186 s186 [s185] ⟨h185,True.intro⟩ (by decide +kernel)
  have h187 : s187.Closed :=
    checkCertificate_sound z187 s187 [] True.intro (by decide +kernel)
  have h188 : s188.Closed :=
    checkCertificate_sound z188 s188 [] True.intro (by decide +kernel)
  have h189 : s189.Closed :=
    checkCertificate_sound z189 s189 [s188,s187,s186,s184,s182,s175,s176,s160,s158] ⟨h188,⟨h187,⟨h186,⟨h184,⟨h182,⟨h175,⟨h176,⟨h160,⟨h158,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h190 : s190.Closed :=
    checkCertificate_sound z190 s190 [] True.intro (by decide +kernel)
  have h191 : s191.Closed :=
    checkCertificate_sound z191 s191 [] True.intro (by decide +kernel)
  have h192 : s192.Closed :=
    checkCertificate_sound z192 s192 [s191] ⟨h191,True.intro⟩ (by decide +kernel)
  have h193 : s193.Closed :=
    checkCertificate_sound z193 s193 [] True.intro (by decide +kernel)
  have h194 : s194.Closed :=
    checkCertificate_sound z194 s194 [] True.intro (by decide +kernel)
  have h195 : s195.Closed :=
    checkCertificate_sound z195 s195 [] True.intro (by decide +kernel)
  have h196 : s196.Closed :=
    checkCertificate_sound z196 s196 [s195,s194] ⟨h195,⟨h194,True.intro⟩⟩ (by decide +kernel)
  have h197 : s197.Closed :=
    checkCertificate_sound z197 s197 [s196,s193,s192] ⟨h196,⟨h193,⟨h192,True.intro⟩⟩⟩ (by decide +kernel)
  have h198 : s198.Closed :=
    checkCertificate_sound z198 s198 [] True.intro (by decide +kernel)
  have h199 : s199.Closed :=
    checkCertificate_sound z199 s199 [s198] ⟨h198,True.intro⟩ (by decide +kernel)
  have h200 : s200.Closed :=
    checkCertificate_sound z200 s200 [s199] ⟨h199,True.intro⟩ (by decide +kernel)
  have h201 : s201.Closed :=
    checkCertificate_sound z201 s201 [] True.intro (by decide +kernel)
  have h202 : s202.Closed :=
    checkCertificate_sound z202 s202 [s201] ⟨h201,True.intro⟩ (by decide +kernel)
  have h203 : s203.Closed :=
    checkCertificate_sound z203 s203 [s202,s200] ⟨h202,⟨h200,True.intro⟩⟩ (by decide +kernel)
  have h204 : s204.Closed :=
    checkCertificate_sound z204 s204 [s203,s197,s190] ⟨h203,⟨h197,⟨h190,True.intro⟩⟩⟩ (by decide +kernel)
  have h205 : s205.Closed :=
    checkCertificate_sound z205 s205 [] True.intro (by decide +kernel)
  have h206 : s206.Closed :=
    checkCertificate_sound z206 s206 [] True.intro (by decide +kernel)
  have h207 : s207.Closed :=
    checkCertificate_sound z207 s207 [s206,s205] ⟨h206,⟨h205,True.intro⟩⟩ (by decide +kernel)
  have h208 : s208.Closed :=
    checkCertificate_sound z208 s208 [s189,s156,s151,s204,s207] ⟨h189,⟨h156,⟨h151,⟨h204,⟨h207,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h209 : s209.Closed :=
    checkCertificate_sound z209 s209 [s149,s208] ⟨h149,⟨h208,True.intro⟩⟩ (by decide +kernel)
  have h210 : s210.Closed :=
    checkCertificate_sound z210 s210 [] True.intro (by decide +kernel)
  have h211 : s211.Closed :=
    checkCertificate_sound z211 s211 [] True.intro (by decide +kernel)
  have h212 : s212.Closed :=
    checkCertificate_sound z212 s212 [s211] ⟨h211,True.intro⟩ (by decide +kernel)
  have h213 : s213.Closed :=
    checkCertificate_sound z213 s213 [] True.intro (by decide +kernel)
  have h214 : s214.Closed :=
    checkCertificate_sound z214 s214 [s213] ⟨h213,True.intro⟩ (by decide +kernel)
  have h215 : s215.Closed :=
    checkCertificate_sound z215 s215 [s214] ⟨h214,True.intro⟩ (by decide +kernel)
  have h216 : s216.Closed :=
    checkCertificate_sound z216 s216 [] True.intro (by decide +kernel)
  have h217 : s217.Closed :=
    checkCertificate_sound z217 s217 [s216] ⟨h216,True.intro⟩ (by decide +kernel)
  have h218 : s218.Closed :=
    checkCertificate_sound z218 s218 [] True.intro (by decide +kernel)
  have h219 : s219.Closed :=
    checkCertificate_sound z219 s219 [s218] ⟨h218,True.intro⟩ (by decide +kernel)
  have h220 : s220.Closed :=
    checkCertificate_sound z220 s220 [] True.intro (by decide +kernel)
  have h221 : s221.Closed :=
    checkCertificate_sound z221 s221 [s220] ⟨h220,True.intro⟩ (by decide +kernel)
  have h222 : s222.Closed :=
    checkCertificate_sound z222 s222 [s221] ⟨h221,True.intro⟩ (by decide +kernel)
  have h223 : s223.Closed :=
    checkCertificate_sound z223 s223 [] True.intro (by decide +kernel)
  have h224 : s224.Closed :=
    checkCertificate_sound z224 s224 [] True.intro (by decide +kernel)
  have h225 : s225.Closed :=
    checkCertificate_sound z225 s225 [s224,s223] ⟨h224,⟨h223,True.intro⟩⟩ (by decide +kernel)
  have h226 : s226.Closed :=
    checkCertificate_sound z226 s226 [] True.intro (by decide +kernel)
  have h227 : s227.Closed :=
    checkCertificate_sound z227 s227 [] True.intro (by decide +kernel)
  have h228 : s228.Closed :=
    checkCertificate_sound z228 s228 [] True.intro (by decide +kernel)
  have h229 : s229.Closed :=
    checkCertificate_sound z229 s229 [s228,s227,s226,s225,s222] ⟨h228,⟨h227,⟨h226,⟨h225,⟨h222,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h230 : s230.Closed :=
    checkCertificate_sound z230 s230 [] True.intro (by decide +kernel)
  have h231 : s231.Closed :=
    checkCertificate_sound z231 s231 [s230] ⟨h230,True.intro⟩ (by decide +kernel)
  have h232 : s232.Closed :=
    checkCertificate_sound z232 s232 [s231] ⟨h231,True.intro⟩ (by decide +kernel)
  have h233 : s233.Closed :=
    checkCertificate_sound z233 s233 [s232] ⟨h232,True.intro⟩ (by decide +kernel)
  have h234 : s234.Closed :=
    checkCertificate_sound z234 s234 [s233] ⟨h233,True.intro⟩ (by decide +kernel)
  have h235 : s235.Closed :=
    checkCertificate_sound z235 s235 [] True.intro (by decide +kernel)
  have h236 : s236.Closed :=
    checkCertificate_sound z236 s236 [s235] ⟨h235,True.intro⟩ (by decide +kernel)
  have h237 : s237.Closed :=
    checkCertificate_sound z237 s237 [s236] ⟨h236,True.intro⟩ (by decide +kernel)
  have h238 : s238.Closed :=
    checkCertificate_sound z238 s238 [s237] ⟨h237,True.intro⟩ (by decide +kernel)
  have h239 : s239.Closed :=
    checkCertificate_sound z239 s239 [] True.intro (by decide +kernel)
  have h240 : s240.Closed :=
    checkCertificate_sound z240 s240 [s239] ⟨h239,True.intro⟩ (by decide +kernel)
  have h241 : s241.Closed :=
    checkCertificate_sound z241 s241 [s240] ⟨h240,True.intro⟩ (by decide +kernel)
  have h242 : s242.Closed :=
    checkCertificate_sound z242 s242 [] True.intro (by decide +kernel)
  have h243 : s243.Closed :=
    checkCertificate_sound z243 s243 [s242] ⟨h242,True.intro⟩ (by decide +kernel)
  have h244 : s244.Closed :=
    checkCertificate_sound z244 s244 [] True.intro (by decide +kernel)
  have h245 : s245.Closed :=
    checkCertificate_sound z245 s245 [s244] ⟨h244,True.intro⟩ (by decide +kernel)
  have h246 : s246.Closed :=
    checkCertificate_sound z246 s246 [] True.intro (by decide +kernel)
  have h247 : s247.Closed :=
    checkCertificate_sound z247 s247 [] True.intro (by decide +kernel)
  have h248 : s248.Closed :=
    checkCertificate_sound z248 s248 [s247] ⟨h247,True.intro⟩ (by decide +kernel)
  have h249 : s249.Closed :=
    checkCertificate_sound z249 s249 [s248,s246,s245,s243] ⟨h248,⟨h246,⟨h245,⟨h243,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h250 : s250.Closed :=
    checkCertificate_sound z250 s250 [s249,s241,s238] ⟨h249,⟨h241,⟨h238,True.intro⟩⟩⟩ (by decide +kernel)
  have h251 : s251.Closed :=
    checkCertificate_sound z251 s251 [] True.intro (by decide +kernel)
  have h252 : s252.Closed :=
    checkCertificate_sound z252 s252 [s251] ⟨h251,True.intro⟩ (by decide +kernel)
  have h253 : s253.Closed :=
    checkCertificate_sound z253 s253 [] True.intro (by decide +kernel)
  have h254 : s254.Closed :=
    checkCertificate_sound z254 s254 [s253] ⟨h253,True.intro⟩ (by decide +kernel)
  have h255 : s255.Closed :=
    checkCertificate_sound z255 s255 [s254] ⟨h254,True.intro⟩ (by decide +kernel)
  have h256 : s256.Closed :=
    checkCertificate_sound z256 s256 [s255] ⟨h255,True.intro⟩ (by decide +kernel)
  have h257 : s257.Closed :=
    checkCertificate_sound z257 s257 [s256] ⟨h256,True.intro⟩ (by decide +kernel)
  have h258 : s258.Closed :=
    checkCertificate_sound z258 s258 [] True.intro (by decide +kernel)
  have h259 : s259.Closed :=
    checkCertificate_sound z259 s259 [s258] ⟨h258,True.intro⟩ (by decide +kernel)
  have h260 : s260.Closed :=
    checkCertificate_sound z260 s260 [s259] ⟨h259,True.intro⟩ (by decide +kernel)
  have h261 : s261.Closed :=
    checkCertificate_sound z261 s261 [s260] ⟨h260,True.intro⟩ (by decide +kernel)
  have h262 : s262.Closed :=
    checkCertificate_sound z262 s262 [] True.intro (by decide +kernel)
  have h263 : s263.Closed :=
    checkCertificate_sound z263 s263 [s262] ⟨h262,True.intro⟩ (by decide +kernel)
  have h264 : s264.Closed :=
    checkCertificate_sound z264 s264 [] True.intro (by decide +kernel)
  have h265 : s265.Closed :=
    checkCertificate_sound z265 s265 [s264] ⟨h264,True.intro⟩ (by decide +kernel)
  have h266 : s266.Closed :=
    checkCertificate_sound z266 s266 [] True.intro (by decide +kernel)
  have h267 : s267.Closed :=
    checkCertificate_sound z267 s267 [] True.intro (by decide +kernel)
  have h268 : s268.Closed :=
    checkCertificate_sound z268 s268 [s267] ⟨h267,True.intro⟩ (by decide +kernel)
  have h269 : s269.Closed :=
    checkCertificate_sound z269 s269 [s268,s266,s265] ⟨h268,⟨h266,⟨h265,True.intro⟩⟩⟩ (by decide +kernel)
  have h270 : s270.Closed :=
    checkCertificate_sound z270 s270 [s269,s263] ⟨h269,⟨h263,True.intro⟩⟩ (by decide +kernel)
  have h271 : s271.Closed :=
    checkCertificate_sound z271 s271 [s270,s261] ⟨h270,⟨h261,True.intro⟩⟩ (by decide +kernel)
  have h272 : s272.Closed :=
    checkCertificate_sound z272 s272 [] True.intro (by decide +kernel)
  have h273 : s273.Closed :=
    checkCertificate_sound z273 s273 [s272] ⟨h272,True.intro⟩ (by decide +kernel)
  have h274 : s274.Closed :=
    checkCertificate_sound z274 s274 [] True.intro (by decide +kernel)
  have h275 : s275.Closed :=
    checkCertificate_sound z275 s275 [s274] ⟨h274,True.intro⟩ (by decide +kernel)
  have h276 : s276.Closed :=
    checkCertificate_sound z276 s276 [] True.intro (by decide +kernel)
  have h277 : s277.Closed :=
    checkCertificate_sound z277 s277 [s276] ⟨h276,True.intro⟩ (by decide +kernel)
  have h278 : s278.Closed :=
    checkCertificate_sound z278 s278 [] True.intro (by decide +kernel)
  have h279 : s279.Closed :=
    checkCertificate_sound z279 s279 [] True.intro (by decide +kernel)
  have h280 : s280.Closed :=
    checkCertificate_sound z280 s280 [s279] ⟨h279,True.intro⟩ (by decide +kernel)
  have h281 : s281.Closed :=
    checkCertificate_sound z281 s281 [] True.intro (by decide +kernel)
  have h282 : s282.Closed :=
    checkCertificate_sound z282 s282 [] True.intro (by decide +kernel)
  have h283 : s283.Closed :=
    checkCertificate_sound z283 s283 [s282] ⟨h282,True.intro⟩ (by decide +kernel)
  have h284 : s284.Closed :=
    checkCertificate_sound z284 s284 [s283,s281] ⟨h283,⟨h281,True.intro⟩⟩ (by decide +kernel)
  have h285 : s285.Closed :=
    checkCertificate_sound z285 s285 [s284,s280,s278] ⟨h284,⟨h280,⟨h278,True.intro⟩⟩⟩ (by decide +kernel)
  have h286 : s286.Closed :=
    checkCertificate_sound z286 s286 [] True.intro (by decide +kernel)
  have h287 : s287.Closed :=
    checkCertificate_sound z287 s287 [] True.intro (by decide +kernel)
  have h288 : s288.Closed :=
    checkCertificate_sound z288 s288 [s287] ⟨h287,True.intro⟩ (by decide +kernel)
  have h289 : s289.Closed :=
    checkCertificate_sound z289 s289 [s288] ⟨h288,True.intro⟩ (by decide +kernel)
  have h290 : s290.Closed :=
    checkCertificate_sound z290 s290 [s289,s286] ⟨h289,⟨h286,True.intro⟩⟩ (by decide +kernel)
  have h291 : s291.Closed :=
    checkCertificate_sound z291 s291 [] True.intro (by decide +kernel)
  have h292 : s292.Closed :=
    checkCertificate_sound z292 s292 [] True.intro (by decide +kernel)
  have h293 : s293.Closed :=
    checkCertificate_sound z293 s293 [s292] ⟨h292,True.intro⟩ (by decide +kernel)
  have h294 : s294.Closed :=
    checkCertificate_sound z294 s294 [] True.intro (by decide +kernel)
  have h295 : s295.Closed :=
    checkCertificate_sound z295 s295 [s294,s293,s291,s290,s285,s277,s275,s273] ⟨h294,⟨h293,⟨h291,⟨h290,⟨h285,⟨h277,⟨h275,⟨h273,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h296 : s296.Closed :=
    checkCertificate_sound z296 s296 [s295,s271,s257,s252] ⟨h295,⟨h271,⟨h257,⟨h252,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h297 : s297.Closed :=
    checkCertificate_sound z297 s297 [] True.intro (by decide +kernel)
  have h298 : s298.Closed :=
    checkCertificate_sound z298 s298 [s297] ⟨h297,True.intro⟩ (by decide +kernel)
  have h299 : s299.Closed :=
    checkCertificate_sound z299 s299 [s298] ⟨h298,True.intro⟩ (by decide +kernel)
  have h300 : s300.Closed :=
    checkCertificate_sound z300 s300 [] True.intro (by decide +kernel)
  have h301 : s301.Closed :=
    checkCertificate_sound z301 s301 [s300] ⟨h300,True.intro⟩ (by decide +kernel)
  have h302 : s302.Closed :=
    checkCertificate_sound z302 s302 [s301] ⟨h301,True.intro⟩ (by decide +kernel)
  have h303 : s303.Closed :=
    checkCertificate_sound z303 s303 [] True.intro (by decide +kernel)
  have h304 : s304.Closed :=
    checkCertificate_sound z304 s304 [s303] ⟨h303,True.intro⟩ (by decide +kernel)
  have h305 : s305.Closed :=
    checkCertificate_sound z305 s305 [] True.intro (by decide +kernel)
  have h306 : s306.Closed :=
    checkCertificate_sound z306 s306 [] True.intro (by decide +kernel)
  have h307 : s307.Closed :=
    checkCertificate_sound z307 s307 [] True.intro (by decide +kernel)
  have h308 : s308.Closed :=
    checkCertificate_sound z308 s308 [] True.intro (by decide +kernel)
  have h309 : s309.Closed :=
    checkCertificate_sound z309 s309 [s308,s307] ⟨h308,⟨h307,True.intro⟩⟩ (by decide +kernel)
  have h310 : s310.Closed :=
    checkCertificate_sound z310 s310 [s309,s306] ⟨h309,⟨h306,True.intro⟩⟩ (by decide +kernel)
  have h311 : s311.Closed :=
    checkCertificate_sound z311 s311 [s310,s305] ⟨h310,⟨h305,True.intro⟩⟩ (by decide +kernel)
  have h312 : s312.Closed :=
    checkCertificate_sound z312 s312 [s311,s304] ⟨h311,⟨h304,True.intro⟩⟩ (by decide +kernel)
  have h313 : s313.Closed :=
    checkCertificate_sound z313 s313 [] True.intro (by decide +kernel)
  have h314 : s314.Closed :=
    checkCertificate_sound z314 s314 [] True.intro (by decide +kernel)
  have h315 : s315.Closed :=
    checkCertificate_sound z315 s315 [] True.intro (by decide +kernel)
  have h316 : s316.Closed :=
    checkCertificate_sound z316 s316 [] True.intro (by decide +kernel)
  have h317 : s317.Closed :=
    checkCertificate_sound z317 s317 [s316] ⟨h316,True.intro⟩ (by decide +kernel)
  have h318 : s318.Closed :=
    checkCertificate_sound z318 s318 [] True.intro (by decide +kernel)
  have h319 : s319.Closed :=
    checkCertificate_sound z319 s319 [] True.intro (by decide +kernel)
  have h320 : s320.Closed :=
    checkCertificate_sound z320 s320 [] True.intro (by decide +kernel)
  have h321 : s321.Closed :=
    checkCertificate_sound z321 s321 [] True.intro (by decide +kernel)
  have h322 : s322.Closed :=
    checkCertificate_sound z322 s322 [s321,s320] ⟨h321,⟨h320,True.intro⟩⟩ (by decide +kernel)
  have h323 : s323.Closed :=
    checkCertificate_sound z323 s323 [] True.intro (by decide +kernel)
  have h324 : s324.Closed :=
    checkCertificate_sound z324 s324 [] True.intro (by decide +kernel)
  have h325 : s325.Closed :=
    checkCertificate_sound z325 s325 [] True.intro (by decide +kernel)
  have h326 : s326.Closed :=
    checkCertificate_sound z326 s326 [s325,s324,s323,s322,s319] ⟨h325,⟨h324,⟨h323,⟨h322,⟨h319,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h327 : s327.Closed :=
    checkCertificate_sound z327 s327 [s326,s318,s317,s315,s314,s313] ⟨h326,⟨h318,⟨h317,⟨h315,⟨h314,⟨h313,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h328 : s328.Closed :=
    checkCertificate_sound z328 s328 [] True.intro (by decide +kernel)
  have h329 : s329.Closed :=
    checkCertificate_sound z329 s329 [] True.intro (by decide +kernel)
  have h330 : s330.Closed :=
    checkCertificate_sound z330 s330 [] True.intro (by decide +kernel)
  have h331 : s331.Closed :=
    checkCertificate_sound z331 s331 [] True.intro (by decide +kernel)
  have h332 : s332.Closed :=
    checkCertificate_sound z332 s332 [s331,s330,s329,s328] ⟨h331,⟨h330,⟨h329,⟨h328,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h333 : s333.Closed :=
    checkCertificate_sound z333 s333 [] True.intro (by decide +kernel)
  have h334 : s334.Closed :=
    checkCertificate_sound z334 s334 [s333] ⟨h333,True.intro⟩ (by decide +kernel)
  have h335 : s335.Closed :=
    checkCertificate_sound z335 s335 [] True.intro (by decide +kernel)
  have h336 : s336.Closed :=
    checkCertificate_sound z336 s336 [] True.intro (by decide +kernel)
  have h337 : s337.Closed :=
    checkCertificate_sound z337 s337 [] True.intro (by decide +kernel)
  have h338 : s338.Closed :=
    checkCertificate_sound z338 s338 [] True.intro (by decide +kernel)
  have h339 : s339.Closed :=
    checkCertificate_sound z339 s339 [] True.intro (by decide +kernel)
  have h340 : s340.Closed :=
    checkCertificate_sound z340 s340 [s339,s338,s337] ⟨h339,⟨h338,⟨h337,True.intro⟩⟩⟩ (by decide +kernel)
  have h341 : s341.Closed :=
    checkCertificate_sound z341 s341 [] True.intro (by decide +kernel)
  have h342 : s342.Closed :=
    checkCertificate_sound z342 s342 [] True.intro (by decide +kernel)
  have h343 : s343.Closed :=
    checkCertificate_sound z343 s343 [s342,s341,s340,s336,s335,s334,s332,s327,s312,s302,s299] ⟨h342,⟨h341,⟨h340,⟨h336,⟨h335,⟨h334,⟨h332,⟨h327,⟨h312,⟨h302,⟨h299,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h344 : s344.Closed :=
    checkCertificate_sound z344 s344 [s343,s296,s250,s234,s229,s219,s217,s215,s212,s210] ⟨h343,⟨h296,⟨h250,⟨h234,⟨h229,⟨h219,⟨h217,⟨h215,⟨h212,⟨h210,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h345 : s345.Closed :=
    checkCertificate_sound z345 s345 [] True.intro (by decide +kernel)
  have h346 : s346.Closed :=
    checkCertificate_sound z346 s346 [s345] ⟨h345,True.intro⟩ (by decide +kernel)
  have h347 : s347.Closed :=
    checkCertificate_sound z347 s347 [] True.intro (by decide +kernel)
  have h348 : s348.Closed :=
    checkCertificate_sound z348 s348 [s347] ⟨h347,True.intro⟩ (by decide +kernel)
  have h349 : s349.Closed :=
    checkCertificate_sound z349 s349 [] True.intro (by decide +kernel)
  have h350 : s350.Closed :=
    checkCertificate_sound z350 s350 [] True.intro (by decide +kernel)
  have h351 : s351.Closed :=
    checkCertificate_sound z351 s351 [s350,s349] ⟨h350,⟨h349,True.intro⟩⟩ (by decide +kernel)
  have h352 : s352.Closed :=
    checkCertificate_sound z352 s352 [] True.intro (by decide +kernel)
  have h353 : s353.Closed :=
    checkCertificate_sound z353 s353 [s352,s351,s348,s346] ⟨h352,⟨h351,⟨h348,⟨h346,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h354 : s354.Closed :=
    checkCertificate_sound z354 s354 [] True.intro (by decide +kernel)
  have h355 : s355.Closed :=
    checkCertificate_sound z355 s355 [s354] ⟨h354,True.intro⟩ (by decide +kernel)
  have h356 : s356.Closed :=
    checkCertificate_sound z356 s356 [s355] ⟨h355,True.intro⟩ (by decide +kernel)
  have h357 : s357.Closed :=
    checkCertificate_sound z357 s357 [] True.intro (by decide +kernel)
  have h358 : s358.Closed :=
    checkCertificate_sound z358 s358 [s357] ⟨h357,True.intro⟩ (by decide +kernel)
  have h359 : s359.Closed :=
    checkCertificate_sound z359 s359 [] True.intro (by decide +kernel)
  have h360 : s360.Closed :=
    checkCertificate_sound z360 s360 [] True.intro (by decide +kernel)
  have h361 : s361.Closed :=
    checkCertificate_sound z361 s361 [] True.intro (by decide +kernel)
  have h362 : s362.Closed :=
    checkCertificate_sound z362 s362 [s361,s360,s359,s358] ⟨h361,⟨h360,⟨h359,⟨h358,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h363 : s363.Closed :=
    checkCertificate_sound z363 s363 [] True.intro (by decide +kernel)
  have h364 : s364.Closed :=
    checkCertificate_sound z364 s364 [] True.intro (by decide +kernel)
  have h365 : s365.Closed :=
    checkCertificate_sound z365 s365 [] True.intro (by decide +kernel)
  have h366 : s366.Closed :=
    checkCertificate_sound z366 s366 [] True.intro (by decide +kernel)
  have h367 : s367.Closed :=
    checkCertificate_sound z367 s367 [s366,s365,s364,s363] ⟨h366,⟨h365,⟨h364,⟨h363,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h368 : s368.Closed :=
    checkCertificate_sound z368 s368 [s367,s362,s356,s353] ⟨h367,⟨h362,⟨h356,⟨h353,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h369 : s369.Closed :=
    checkCertificate_sound z369 s369 [] True.intro (by decide +kernel)
  have h370 : s370.Closed :=
    checkCertificate_sound z370 s370 [s368,s369] ⟨h368,⟨h369,True.intro⟩⟩ (by decide +kernel)
  have h371 : s371.Closed :=
    checkCertificate_sound z371 s371 [s344,s370] ⟨h344,⟨h370,True.intro⟩⟩ (by decide +kernel)
  have h372 : s372.Closed :=
    checkCertificate_sound z372 s372 [] True.intro (by decide +kernel)
  have h373 : s373.Closed :=
    checkCertificate_sound z373 s373 [] True.intro (by decide +kernel)
  have h374 : s374.Closed :=
    checkCertificate_sound z374 s374 [] True.intro (by decide +kernel)
  have h375 : s375.Closed :=
    checkCertificate_sound z375 s375 [s374,s373,s372] ⟨h374,⟨h373,⟨h372,True.intro⟩⟩⟩ (by decide +kernel)
  have h376 : s376.Closed :=
    checkCertificate_sound z376 s376 [] True.intro (by decide +kernel)
  have h377 : s377.Closed :=
    checkCertificate_sound z377 s377 [] True.intro (by decide +kernel)
  have h378 : s378.Closed :=
    checkCertificate_sound z378 s378 [s377] ⟨h377,True.intro⟩ (by decide +kernel)
  have h379 : s379.Closed :=
    checkCertificate_sound z379 s379 [] True.intro (by decide +kernel)
  have h380 : s380.Closed :=
    checkCertificate_sound z380 s380 [] True.intro (by decide +kernel)
  have h381 : s381.Closed :=
    checkCertificate_sound z381 s381 [s380,s379,s378] ⟨h380,⟨h379,⟨h378,True.intro⟩⟩⟩ (by decide +kernel)
  have h382 : s382.Closed :=
    checkCertificate_sound z382 s382 [] True.intro (by decide +kernel)
  have h383 : s383.Closed :=
    checkCertificate_sound z383 s383 [] True.intro (by decide +kernel)
  have h384 : s384.Closed :=
    checkCertificate_sound z384 s384 [] True.intro (by decide +kernel)
  have h385 : s385.Closed :=
    checkCertificate_sound z385 s385 [] True.intro (by decide +kernel)
  have h386 : s386.Closed :=
    checkCertificate_sound z386 s386 [s385] ⟨h385,True.intro⟩ (by decide +kernel)
  have h387 : s387.Closed :=
    checkCertificate_sound z387 s387 [s386,s384,s383,s382] ⟨h386,⟨h384,⟨h383,⟨h382,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h388 : s388.Closed :=
    checkCertificate_sound z388 s388 [s387,s381,s376,s375] ⟨h387,⟨h381,⟨h376,⟨h375,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h389 : s389.Closed :=
    checkCertificate_sound z389 s389 [s388] ⟨h388,True.intro⟩ (by decide +kernel)
  have h390 : s390.Closed :=
    checkCertificate_sound z390 s390 [] True.intro (by decide +kernel)
  have h391 : s391.Closed :=
    checkCertificate_sound z391 s391 [] True.intro (by decide +kernel)
  have h392 : s392.Closed :=
    checkCertificate_sound z392 s392 [] True.intro (by decide +kernel)
  have h393 : s393.Closed :=
    checkCertificate_sound z393 s393 [] True.intro (by decide +kernel)
  have h394 : s394.Closed :=
    checkCertificate_sound z394 s394 [] True.intro (by decide +kernel)
  exact ⟨h41, h209, h371, h389, h390, h391, h392, h393, h394⟩

private theorem close0 : (State.power 729 1093 5 2 3).Closed := allRoots.1
private theorem close1 : (State.power 729 1093 5 2 4).Closed := allRoots.2.1
private theorem close2 : (State.power 729 1093 5 2 5).Closed := allRoots.2.2.1
private theorem close3 : (State.power 729 1093 5 2 6).Closed := allRoots.2.2.2.1
private theorem close4 : (State.power 729 1093 5 2 7).Closed := allRoots.2.2.2.2.1
private theorem close5 : (State.power 729 1093 5 2 8).Closed := allRoots.2.2.2.2.2.1
private theorem close6 : (State.power 729 1093 5 2 9).Closed := allRoots.2.2.2.2.2.2.1
private theorem close7 : (State.power 729 1093 5 2 10).Closed := allRoots.2.2.2.2.2.2.2.1
private theorem close8 : (State.power 729 1093 5 2 11).Closed := allRoots.2.2.2.2.2.2.2.2


private theorem allBranches (v r : ℕ) (vLo : 6 ≤ v) (vHi : v < 7) (rLo : 3 ≤ r) (rHi : r ≤ 11) :
    Power (3^v) (powerSum 3 v) 5 2 r := by
  have this : v = 6 := by omega
  subst v
  interval_cases r <;> first | exact close0 | exact close1 | exact close2 | exact close3 | exact close4 | exact close5 | exact close6 | exact close7 | exact close8

end OddWeirdTinySearch

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro b q j value twoFive evenFive base prime coprime largest
  dsimp only
  intro bound odd abundant primitive many deficiency remainder primeEq before after divides positive cases
  exact OddWeirdTinySearch.tinyImpossible OddWeirdTinySearch.allBranches (by omega) (by omega) twoFive base prime
    coprime largest (by omega) odd many deficiency primeEq bound positive cases
