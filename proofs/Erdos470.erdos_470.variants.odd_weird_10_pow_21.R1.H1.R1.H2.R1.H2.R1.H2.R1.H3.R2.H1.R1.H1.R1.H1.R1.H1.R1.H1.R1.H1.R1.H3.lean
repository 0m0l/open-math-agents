import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
Check the four possible excess values at valuation 5. The final prime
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
    (branches : ∀ v r : ℕ, 5 ≤ v → v < 6 → 3 ≤ r → r ≤ 12 →
      Power (3^v) (powerSum 3 v) 5 2 r)
    {b q e : ℕ} (vLo : 5 ≤ b.factorization 3) (vHi : b.factorization 3 < 6)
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
  have slotsHi : ys.length ≤ 12 := by
    by_contra! above
    have right := tailMinimum_le_number fits (last_repeated ys repeatPower)
    simp only [List.length_append,List.length_singleton,totalNumber] at right
    have minTail := (tailMinimum_mono_length (p:=7) (by decide)) (show 14 ≤ ys.length+1 by omega)
    have minThree := Nat.pow_le_pow_right (by decide : 0 < 3) vLo
    have minFive : 5 ≤ 5^b.factorization 5 := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 5) fivePos
    have huge : 10^21 ≤ (3^5*5)*tailMinimum 7 14 := by decide +kernel
    have minimum := Nat.mul_le_mul (Nat.mul_le_mul minThree minFive) (minTail.trans right)
    have final : (3^5*5)*tailMinimum 7 14 ≤ b*q^e := by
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
  #[(0x5555,2), (0xaaaa,2), (0x55555555,4), (0xaaaaaaaa,4), (0x5555555555555555,8), (0xaaaaaaaaaaaaaaaa,8), (0xc18,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16), (0x55555555555555555555555555555555,16), (0x1830,2), (0x3060,2), (0xc60,2), (0x1860,2), (0x630,2), (0x6183,2), (0x555555,3)],
  #[(0x618,2), (0x3180,2), (0x8630,2), (0xc183,2), (0xaaaaaa,3), (0x18c,2), (0xc306,2), (0x618c,2), (0x306,2), (0x1863,2), (0x3186,2), (0x30c,2), (0xc618,2), (0xc18c,2), (0xc063,2), (0xc060,2)],
  #[(0x183,2), (0xc603,2), (0x555555555555555555555555,12), (0x180c,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,32), (0x180,2), (0xc180,2), (0x5555555555555555555555555555555555555555555555555555555555555555,32), (0x3063,2), (0x3030,2), (0xc181,2), (0xc31860,3), (0x60c,2), (0x60c18,3), (0x3183,2), (0xaaaaaaaaaaaaaaaaaaaaaaaa,12)],
  #[(0x61830,3), (0xc186,2), (0x618c3,3), (0xc0c,2), (0xc030,2), (0xc3060,3), (0x18630,3), (0x6180,2), (0x63018,3), (0x60,2), (0x5555555555,5), (0x1bd5,2), (0x1860c0,3), (0x600,2), (0x603,2), (0xc3186,3)],
  #[(0x555555555555,6), (0x6181,2), (0x55555555555555,7), (0xaaaaaaaaaa,5), (0x618c30,3), (0xc03,2), (0x30c618,3), (0xfeec,2), (0xc1830,3), (0x18306,3), (0xc0c3,2), (0x180c60,3), (0xaaaaaaaaaaaa,6), (0xf555,2), (0x183060,3), (0xfdd8,2)],
  #[(0xc318,2), (0xc60c,2), (0xaaaaaaaaaaaaaa,7), (0xdea,2), (0x181,2), (0x18c306,3), (0x30c6180,4), (0xc6183,3), (0xfbb0,2), (0x186,2), (0x3180c0,3), (0x30c18,3), (0xf55555,3), (0xc1831830,4), (0xc61830,3), (0x18630c,3)],
  #[(0xc6030,3), (0xaaaaaaaaaaaaaaaaaaaa,10), (0x300,2), (0x6300,2), (0x7aaa,2), (0xf5555555,4), (0x18630c0,4), (0x318630,3), (0x19ea,2), (0xd555,2), (0xc18630,3), (0xaaaaaaaaaaaaaaaaaaaaaa,11), (0xd5555555,4), (0xc0630c18,4), (0xc6031830,4), (0xc1860c0c,4)],
  #[(0xc18183,3), (0x303018,3), (0xff76,2), (0xc60300,3), (0x30c6183,4), (0x3c78,2), (0x6183030,4), (0x3018c,3), (0x18630180,4), (0xc3180c,3), (0xc18c060,4), (0x180c18,3), (0x1800,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab,17), (0xc1830c18,4), (0x7aaaaa,3)],
  #[(0x3060c306,4), (0x3180c6,3), (0x3060c18,4), (0x18c3,2), (0x7bcf,2), (0xfbb3,2), (0x555555555555555555,9), (0x31860c,3), (0x318060,3), (0x30c0c,3), (0x618180,3), (0xc60180,3), (0xd55555,3), (0xf79e,2), (0x186060,3), (0xc18186,3)],
  #[(0x79ef,2), (0x7fbb,2), (0x618c3063,4), (0x600c31860,5), (0x7f76,2), (0x60c1860,4), (0x30603,3), (0xc79e,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,64), (0x3de7,2), (0x618c300,4), (0xf3de,2), (0xf760,2), (0xc318600,4), (0x7aaaaaaa,4), (0xc60300618c30,6)],
  #[(0x183060c60,5), (0x18630c18c,5), (0xeaaa,2), (0xc1bd,2), (0xc0c063,3), (0x630c18183,5), (0x3060c18c,4), (0x183063,3), (0x18030c6180,5), (0x18c0,2), (0x1863018030c618,7), (0x183018c306,5), (0x306060,3), (0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555,64), (0x79e3,2), (0x18306183,4)],
  #[(0x60c183183,5), (0xfdd9,2), (0xc6018,3), (0x3de0,2), (0x3180c018630c,6), (0x618186,3), (0xc180c6183,5), (0xf3c7,2), (0x3180c618,4), (0x618c30630,5), (0xc31806,3), (0x618c30060,5), (0xc31860c6,4), (0x306031860c0,6), (0x186300,3), (0x3d5555,3)],
  #[(0xf555555555,5), (0xc60318630,5), (0x5860,2), (0xc3180c018630c0,7), (0x8f1e,2), (0xc600,2), (0x555555555555555555555555555555555555555555555555,24), (0xc0300c3186,5), (0x60c1860c0c3,6), (0x60c0630c18183,7), (0x3060c,3), (0xf1ef,2), (0xc1860,3), (0x31ea,2), (0xc030c6183,5), (0x183060c60c,5)],
  #[(0x3060c3060,5), (0x618c060,4), (0x555555555555555556,9), (0x3060c6,3), (0xc603060c18c,6), (0x180c618c,4), (0x183018c,4), (0x8630c0,3), (0x3d555555,4), (0x3fdd,2), (0xaaaaaaaaaaaaaaaaaa,9), (0xf1e3,2), (0xc0c306,3), (0xf766,2), (0x180c603183,5), (0xc3,2)],
  #[(0x31860c0c1830,6), (0x6306183,4), (0xc0c063018c,5), (0x603180c60,5), (0x18630c18c060,6), (0x3060c18c18630,7), (0x31bd,2), (0xbc1e,2), (0xc18c06,3), (0xf783,2), (0x618300,3), (0x630618c,4), (0x1bd,2), (0xc0630c1818306183,8), (0xc60300618c30060,8), (0x30181,3)],
  #[(0xc3063,3), (0x1860603180c6,6), (0x7eec,2), (0xeecc,2), (0x55555555555555555555555556,13), (0x618180c6031830,7), (0xc180c61830,5), (0xaaaaaaaaaaaaaaaaaaaaaaaaab,13), (0x3c7b,2), (0x63018c,3), (0x306031860c0c1830c18,10), (0x3060c0,3), (0x6f5555,3), (0x7aaaaaaaaa,5), (0xc18060,3), (0x303018c063,5)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .scan 1755675 3464188 151 2
private def z0 : Certificate := (decode 4096 (inflate 110 0x21313ead8b7918a6c8930f173f11e1843c0780e9edbf9c7aeafb87879db6f03f20036066cf1e96f5ad561e3c72c0ebc7ba05c1901e612010430f11e1843c0780e9e79b3fa46063f9f360740b9d7aeaa62b183e7cd81d02ef9d158c018dd07a06ac60bbf6678feac036cf3c07afeac6f1ed83a2583783caa66b8dab40)).1
private def s1 : State := .scan 1755675 3464188 107 2
private def z1 : Certificate := (decode 4096 (inflate 146 0x2e0edb1d799003a033678078781fae61b1d1f753cb85c1e96f0f1e2e7b0c1d62df6ea6d9e0fcca3cf175e5878f6c1700f31a0363a0dbc787876d9e1e0f1e5d54cbeb576280cd83f20036066cf1e963f11e2e7f380d9faeb4c20be4f7730ff0c177eccf01ec2079e078edb7879e9601e5d57d14ec5063cedb781f9001b033678f4b1f88f173af07b087c51dbc033c3c5cfc478610f01e03a7b6fe71e1e5d50197b35eb3a)).1
private def s2 : State := .scan 1755675 3464188 89 2
private def z2 : Certificate := (decode 4096 (inflate 149 0x170b9d78f01e0f1e1b74058e13a703462176a064362618bb0624748604c6200392fe769658449cb037c283f203c03a3c0ebc78b85c7971e0f1e0f03db05de1e3c3c336780f078f1ae603dd0175babdd1fbf93a33223d7781d019b3c03c3c0fd730d8e8fba9e5c2e0f4b7878f170b9d78f01e03253263187a032fbeb42e46f0f0f5c6cf3c0f00e9e79b00f0f0c20783c3cd730d9e0f03f9de2e74783f328170baad77d005c8fb00)).1
private def s3 : State := .scan 507390075 1001353444 137 2
private def z3 : Certificate := (decode 4096 (inflate 116 0x96c7b65b9e7c4582ea83ad13edd4db03991d86e2f2520961be1f227451d8c3cd731fcf9b03a05cebce581f897f97b051f75f4b78f6c0780f31bb378baad6ab031e396075e3dd02e0c87e182eab0ac031b8e3830df862ca03f3888cd4ea4cc0643716615ed0130c177eccf01e7ace901170187a28cc33af01fbf2c0c2a6aa599e1eb04)).1
private def s4 : State := .scan 507390075 1001353444 101 2
private def z4 : Certificate := (decode 4096 (inflate 106 0x24b44e4ddbc53c9586219eae28cf1922841e43eee66b8d9e781e01d3cf3601e1e1840f07b994abbf86ac60da832c92fbeb82e50c8eeabf5f19ad10f56b83addbedd4dc7651a0e1eaf9003f67190d476006332bc0780d9fae6f03c3df8cbbc0f00fcca01ef01be9669e188f6cb73cfda6fe107d1faec63c0)).1
private def s5 : State := .power 6075 11284 17 4 2
private def z5 : Certificate := (decode 4096 (inflate 123 0xf35cc0d5cb277405164667b4eb428c76c8215d83478d0021b8bc9683873b804215947945510706dc71e170a67c024458987e7111983300cf2f5869e2b888cc19878c8221a0d0dc59be7458833006f01560c53d14fb88fba3c781822d159cc7e3b23b44bdb6bf6ea60f0f17063479751863fc716cd52ab70d9052615d38318ffb245a13dee67c61643ebb)).1
private def s6 : State := .scan 791700075 1552238324 71 2
private def z6 : Certificate := (decode 4096 (inflate 113 0xcdc71fa9781831ad0aa83af93edd4de5ff0c177eccf01ec2079e078edb7878f743c1d5ac77b98d87068f4b21521df4d1bd2f5fafcec609a7a3010b8d0dec2ae37b7531901e01d3db37bf10f0f36ac10f3f21bf5e196e30a7a0aac6361002e7479e07ae3cbd495710adc780cf5a026d8110c0f00b28019b1d54b07aa6dab42)).1
private def s7 : State := .power 6075 11284 19 4 2
private def z7 : Certificate := (decode 4096 (inflate 145 0x36787acfa88546a9b043907ddd1db16f3cba81819d557d22ec5c730fce23c95d630f610b8a39e0c0c08d77e7113065a20abc5f9d8311aefce2267aa92c23800679557b862c2f9d8cf86e0221de834668b1b9aea6592d935762f77e9d64f552922ac997237865de074066cf00f0f03f5cc363a0e0df19ad1267299568a5f7d485cb66780f6103cf03c76dbc3cf4b03203c03a3c0ebc78b9e07075685dee67b49585ebb)).1
private def s8 : State := .scan 3213675 6240052 53 2
private def z8 : Certificate := (decode 4096 (inflate 108 0x30c4a395b8f019eb422da7d763367e4078074f6cdee8f3d5495acf6ea60612a89470067aa1abd1edd4cb8d86cfc80f00e9ea63e362bcdba1d3d9b3c07a86ab51f7478f170b9d798d03d31643f3b00e132a8937a86cc679e36e874f3cdab0233af35cc367e7959dcdf96530f3cbc056168598cc3ccc3d2cc7b02)).1
private def s9 : State := .scan 3213675 6240052 37 2
private def z9 : Certificate := (decode 4096 (inflate 144 0x7e0c014aad8f684d3c88cf328f0787878f170b9d0e836f03cf1b743a79e6c0783cd86cf0f01d780171b05c6c75e1e2eaf7e21ed80f0c2078f54c922bca7b170b8321f860b8d8e8f3c66c1e0173af1e01e1e07b6e87478f675083a2fd771a8347b65b9e7c458f7d44ec530f173f11e1843c0780e9edbf9eeaf75ec02445751d6187068f4b21521df31ed6ae77b7532e7479e07ae3cbfe182efd99e2cb046ee143f00)).1
private def s10 : State := .scan 1700034075 3301258324 37 2
private def z10 : Certificate := (decode 4096 (inflate 143 0x5c0c0bf7c66b4499ca64d6384e9c0d1885da8190d898600c7aa9491560cb91e0c1e4aee7f92063d50e0ebe2fb7536cf0f1e396075e3dd02e0c87e182e363a3cf0f3b648931471830e717edc4d2cb043bfc982bcc6bcd810c908606f5255bcfba0c78b85cebcc6801bd4355b8fbb3530a35d50155a8fbbae61b3f203c0f50d5c8f6ea3c7ae3678783c7b6f40d583747dd4f78c2b1bc3c7878baa02c7433d8df40)).1
private def s11 : State := .scan 5109075 9828364 31 2
private def z11 : Certificate := (decode 4096 (inflate 130 0x1f75f4b78f6c0780f31bb3edb1d799000a7a0eb84fb75303d71e5ff0c177eccf01ec2079e07bb4c88e83f5d878f078318326e308e9ea98ab29f74de1e0f610f2e01e72e8489c2b79e2e74783f32bc7bd0d5a0f6ea619e3d71b3c0c06b295ddebb19878f7971e6795adf3b06dbc3cf4d4e02ac6f9d8cebcc8078f1652f2f9d8c1479e1ef01661ef2f5c4c0dd667975335df02)).1
private def s12 : State := .power 6075 11284 31 1 2
private def z12 : Certificate := (decode 4096 (inflate 166 0x1f10b7c6b805c0faec7860a8cbafeab2bb750dbf2ca625d06af9be045743fcd9e78dba1d3d9b3d50dc1b171878f797ec1db0beb9dc00f58518bbc3c7bcbd94d5589401a770045fcf961e3db7a02ab0bb75303d330f5de55335fd56300c4c4197f55a0fba7bcb8f078f75ec08e1f26666c78f170b9d7aea81afcfad80c4c69a5e5f3b198cf3c66c79cb811eb0a039d9ab0a1e78b9d795c356146e8f3c66c7aea80aad2edd4f18d8ebca6958c6c75e5fd9879758c5de554c3de28ab)).1
private def s13 : State := .scan 6075 11284 37 3
private def z13 : Certificate := (decode 4096 (inflate 71 0x462a6ab3d2b18678e5954accf5d8dd3c3ca69853cb3b233180c14f2a9747d6ca653df8b49d30a06a9aac6797552b199dbb499d7a99758dd54ac1eaf4cc6619b58cc79752cd9aea599edb299733d4de55)).1
private def s14 : State := .scan 6075 11284 23 3
private def z14 : Certificate := (decode 4096 (inflate 155 0x3cd9f0c8b7079d7b1baabee31d8b8d8e8c184aa251c3d50dd14f85c5a20de81ab252c147c00adfd5581dba9a3f9830a0f7607cec60b743b3cab50d3e5d1ba201ad1435584dee674646621cd8a2dcfad83031e28ab8d3d5894760bbc3c3cedb781f9001b033678f4b3e01223a0fd761e78b85cebcc680d9e1ea62b09edd430dd1f75c80f0df3a50e14f19b1e76ed86eac379e2e75e6421e66c28187ae36f2a95630379e99ae67b594ac777633d8f69)).1
private def s15 : State := .scan 7944429375 15884084216 3557 1
private def z15 : Certificate := (decode 4096 (inflate 98 0x3115a84dc00d39c1ce587ef41cf6f53501c8e6c18c48021d0c63564017c1855c0d0a0054401263181a4b550054000c00047e434b94456580c004964318b14268b7c98c1801219ccac0163930629d628d42e4dfebe5446154406863725000c2120c90494c70684e0c1f008449f5bad)).1
private def s16 : State := .scan 8471131875 16931386472 1675 1
private def z16 : Certificate := (decode 4096 (inflate 101 0x17831d51072c9cd427c006030019200645c0d209ec47532001ccb2d2392c98c76085fac0d3d18000612a4060ec51acaea64109930c22f3cfdcf25337003027d5b935898d399b980190d6044eae0385c7aa8860047c316ab14380710003023f2a404d261630048637590348000cf8449f5bad)).1
private def s17 : State := .scan 43891875 87275188 389 2
private def z17 : Certificate := (decode 4096 (inflate 114 0x61e29e4ac301830e8a5ecc063c1e07b60bbc3c787866cf01e0f062791183418629ea641e68188f4c28c0603572085943a00c12e8357c7b402b18c0ebcd730d9e79701e219eae28c0cf0758732953b8796519ae61b3cf2e00c433d5c5a6c891e0147954b2875980f3280306d4180f8227866c094f701f424f494c06f2a959eb22)).1
private def s18 : State := .scan 43891875 87275188 347 2
private def z18 : Certificate := (decode 4096 (inflate 113 0x130c0443bd068cd163735d4819ebc64dc7cc16fffcc28c06884f06281755320ecc905dbc53c9586219ea630f675084c061e2e74783c783c0f3c0f7971e0f31a0743a7a610b8c462171f8e8606f1497c1d828fba9e5c2e0f4b7878f170b9d78f01e0f1e0309358e13a703728c6d591420b0f00c7c66b4499ca5bd1497b30fb3a)).1
private def s19 : State := .scan 43891875 87275188 313 2
private def z19 : Certificate := (decode 4096 (inflate 132 0x19e1e0f361b05de075e6b986cf3cb80f07970b9d1e00e2c2a155196c4e1723874366a60b8862cb04939bd3eeeee443bd068cd163735d4cb25ba3c3421dd9118019e1db678783c783c6cdee8fbae40780f078f078f1706a6592d935762f77e9d66a7059234fb283ba9e1e2e74783c783c0f3c0f7971e0f31a0743a783c781842e311885c7e3b09c5d78c6036ad0a4e5b53d60fb02)).1
private def s20 : State := .scan 43891875 87275188 283 2
private def z20 : Certificate := (decode 4096 (inflate 117 0x1b678783d8401b0d9e0fba879e120a4c2ba706b1db6230ef7a018113067326e300c4e2f37f83c916aafce0623d30a301a213c88c1a0d2e90434c6d5a1420b057c2800c2e743a0dbc0f3c6dd0e9e79b01e0f361b3c3d159cc7e3b7b97442695585cf23e6018429860f2ac8a4ea1c880f1338b7c6aa8869842e311885b0dabc640e446f6c)).1
private def s21 : State := .scan 43891875 87275188 269 2
private def z21 : Certificate := (decode 4096 (inflate 112 0x344279118341a5d49855427c1837cea106e6ffccc0f079b0d9e1e03af2731f8edee5d109a556173c8f980610a6180e210c0601a2b0dcfe6aa74c83c91aabf6ea0c3d8401b0d9e0fba879e120a4c2ba706b1db6230ef7a018113067326e300c4e387c08449ce0df7747e893394c9ac709d381a310bb50f685086ee446f69)).1
private def s22 : State := .scan 43891875 87275188 229 2
private def z22 : Certificate := (decode 4096 (inflate 110 0x78008b4f8060fa015948ff5dca4190d89862ed68b0b2c3fdd18a32138baf58e2d3ef7a0e2109a54e461c1d4518018aee032b30684fc22bde0046691fb8a818f54ccc2b4a3720042aa32d89c2e470e86830676c91168874760302592d935762f77e987a03076407fbb188ace63f1dbdcba2134aaf62105c7be143f3a)).1
private def s23 : State := .scan 43891875 87275188 211 2
private def z23 : Certificate := (decode 4096 (inflate 136 0x834324c3089c62b30b974540d0aba01a5a00ad47e54808701a15230018e0d6a604b80000a718007251857860c6a2c56354500302690ec48c2211a85c7e410b0045c0d15034b4612085c8fb12293eb4ba9ba3d6cc1371806271c3af80060c08fc3a7b160641a2111a8ce24d3f83538012101d240d59837f861159466aa2009cca9000cc9d2831cd82c1f30ab571fdba8140af4aa7467e14fb00)).1
private def s24 : State := .scan 12684751875 25227646444 337 2
private def z24 : Certificate := (decode 4096 (inflate 108 0xacccfff30a301a213c88c1a0d2e07e1a10563cd1e1b261843b1338b7c6aa8869842e31183d4160eacadfc66b4499ca64d63848606f0583cc68b77f0d58c1b5a2df1829e8a41d86039298e6146034427911dffd0075b8cd163735d4bd644608b454613394c98c67a82c5aa886980f68486929821dd84301b8108)).1
private def s25 : State := .power 151875 284284 17 2 2
private def z25 : Certificate := (decode 4096 (inflate 157 0x746b806f121e03eae78a445e731f8edee5d10600de032f7807f39eae2c2a155196c4c1863b64891f910644279118341a5d498530e77082bbb68f3d85c5b354aadc3641498574deb3a8415d2b47186066b4499ca64d6384e9c0d181ed02105672d1c61544378e2d9aa556e1b20a4c286fda83ac05f9c7f4520eac33f77b70b860623c0088c2400c099d9e726084e0e1a613f4be0ead7c9ff38f14344219f08349980039957244720bd1dee81e01d47ebb)).1
private def s26 : State := .scan 19792501875 39106391324 103 2
private def z26 : Certificate := (decode 4096 (inflate 107 0xc50280b74abaf29ee456731f8edee5d109a556173c8f980610a61c61eb22939f0beee679e5c1f0d070f57c8bb819ebc62b26f0b1d880322f62de7943174b4c20b8cf773023b0dc5e4b4179acd3610d4a3cb63db2dcf3e22c75541e2d45df4d239118987ac2ab900600da1031eaa4b0e2ccbb0809daf61f22)).1
private def s27 : State := .scan 80341875 157209052 67 2
private def z27 : Certificate := (decode 4096 (inflate 120 0x783cf0f173f11e1843c0780e9edbf9f7f225851dee8f3c0f5c797fc305dfb33c01a770f821601eee66b85ce8f3c0f5c797fc305dfb33cbaad6f6a7bc18d8400b9d1e781eb8f2e3d82168bebb1819d3d9b3c03ff0c17787aa4ad67b753190cca036ebd7540d560d73af1e01e3c3dd7b022b1bf3280dbaf604615e3c03d7f56378301e552cc7b40)).1
private def s28 : State := .power 151875 284284 23 2 2
private def z28 : Certificate := (decode 4096 (inflate 163 0x619e5b1f3b1bd7590efa691c88c4fd793dfc20b8cf775761d38dd6840d6497af83edd43ae03edd4c65e172e987e6226f87c10cff23c60c1f0072e166cc6a696d3ebb180cdbd840043830f59d165c799400c19f024f66e0ab63eb6578781860221de834668b1b9aea6592d935762f77e98053d059230fb2987ba05cebce5e8387ab9699e990762e50c60c8bd8b79e5d40c0c2ea80df573b146b831af01e03f328f3c5d7961e3db05c03cc683e01082c33ddcc7b49599ebb)).1
private def s29 : State := .scan 127726875 247611364 37 2
private def z29 : Certificate := (decode 4096 (inflate 141 0x18ddbf9eeaf747ecde01ec2005c6c177dd4f0f173a3c1e3c1e3d68508372fd763c78b9f88f0c21e03c074f6dfce3c0c4bb3d2f66650de1e3c7a5bc3cd731fcf9b03a7ad6b35f9d8f0cf3cb8079cb03af0f1b75ef492ff33db1d0e9ecd9e01e3c3d531623f3b18d8cf173a3c1f995e700ac87f999d793c61cee1e5703fcccebcd730d9e797540d603f3b0f1ee8ffc630c2bc3cb9e02cd71b3c3caa55879eb3a)).1
private def s30 : State := .scan 4708125 9097088 41 2
private def z30 : Certificate := (decode 4096 (inflate 110 0x30879700f396075e1e36f055592fbb298e30c010e919be845633fcd9e0fccaf1e01e3c7a5ab4254d619f068cd5dab3a68e1478f170b9d798d01b56745d0faec60674f0c21c03cf2adeedd4cb9d79ae61b3ffabf3eb650678185446f14599e3363c78baa28cc31b3cf0f3c6263363c79e30b1536633cf14d4f3d8df02)).1
private def s31 : State := .power 151875 284284 31 1 2
private def z31 : Certificate := (decode 4096 (inflate 124 0xe59e1e2e7e23c308780f01d3db7f3fe2d3222b88eb0c0865ba1d38619eac2c6d8af5cebcc680d9e1e781ed8ebda117d3ebb061e0f063064dc60cfa01cbe4c14f3c5ce8f8d9857b022b81fe618cbbc5ce83cf2b180de558c5cebc3cb9e28b173af1ea560db7967fd558c5c12e987e7111983303f9226851d99cb03af0f1b7479e332bc0780d9f223ffc9f4ab)).1
private def s32 : State := .scan 151875 284284 37 3
private def z32 : Certificate := (decode 4096 (inflate 152 0x8ec318f14686c519900f1e1e2ea8a2dcfad89742d877f558ddba9886ff1307b1bc5198cf0cbbc3c787866ffaac07b75319778b9d07d82daf9d8cd71b3cf1b75ec3cbabe760c5de1e3de8e1eabf99ef2ef173af61e5a5f3b1828f3c3de02ccc2154b28f3d8dd7b0f4f434c28dd12acaedd4ca3cf19b1e59556ee6068caa8bf9f2c3d7f62f7478f54ce89677b6f2a956307b1bcaa594c18d8ebd2a96788f3b49651e7b1baa95837598f4cd4d)).1
private def s33 : State := .scan 151875 284284 19 3
private def z33 : Certificate := (decode 4096 (inflate 117 0x36f0f019398fc76f72e884d2ab0b9e47cc0308530c0710b44065f075d01f62f37d40589b14ca1de61e1e46ba9aafd430c6d5a1421f547f4c1a3d2c854877cdeb5b3a9f83001be1ee5c2c62641833c0d623f3b180c776634ee04a1c28619e78dba1d3dc040d60cebcd737a02ab960ced26618b9d7a5531b5674f75d8c9fa7df9bf0fb00)).1
private def s34 : State := .scan 1097296875 2182550188 373 2
private def z34 : Certificate := (decode 4096 (inflate 98 0x618ff1c5b354aadc3641498574e0d63b6c44cf4c924c68b77f0d58c1b5a2df24d5dd3cb22261d14be0eacb8f86ac60dad16f926aee9c3d5283c7e1d56306d68b7c93574303781c1d61ea8e01a213c88c1a0de68048bd54aadc3641201efd03006aa21a8b7cd1d0b85ea679be1f08)).1
private def s35 : State := .scan 1097296875 2182550188 313 2
private def z35 : Certificate := (decode 4096 (inflate 118 0x610eab1836b45be49abba79662235069a4a900c08f982632c94b024603ead920f2455baae57c180623d30a301a213c88c1a0d2ea4c2aa13e86476b7230601b2a606180f7f2293a272359f1c5b354aadc3641498574e0d63b6c461def4030227337ac8a4e590bd62aa00b7ffe61460344279118341a5d49855427d0c8ec6ed152922c5eb42)).1
private def s36 : State := .scan 1097296875 2182550188 277 2
private def z36 : Certificate := (decode 4096 (inflate 106 0x2311885c7e3b09c5d7ac7169f7bd071084d2a7230e0ea28c00c5770195983427e16497c1e48ad40dca130b8c462171f8ec27175eb1c5a7def41c42134a9c8c383a8a300315dc06564195ce349cac7da3cf43119a2c6e6ba9964b64d5d8bddfa7599981a7dca94ed4011f0c47ac0069dc3e11276ee441bc0)).1
private def s37 : State := .scan 1097296875 2182550188 223 2
private def z37 : Certificate := (decode 4096 (inflate 147 0x538c134f442a23510045ff713004e2f7299ab1a8b25abc2638068500231339c8c22116887facffe0c062590afe4135a5d1dd1f1a3c3030c0710860300d1586e7f340cb8c324c3089c62b30b974540d0aba01a5a00ad47e54808701a15230018e0d6a604b80000a718007251831ad15283e61ba9fce42a4d5dd3cb3111a834d254806047cc131964a5812301f57279dc74a626008701a595b8f4fa46636aeb5483f7731dab40)).1
private def s38 : State := .scan 2008546875 3931434052 61 2
private def z38 : Certificate := (decode 4096 (inflate 119 0xf31af01e03f328f3c5d7961e3db05c19d89db210dca39edbc3cd731fcf9b03a05cebce581f895c913228e314601b01c1e71ea5eaf03f771bb37bf10f1cb03af1ee81701eed9042db7d761e0c472b71e9674e9b044ae162b1aefce2267aa92ac17dd03610f2e01e72c1f40304afe1fd5631b080173a3cf6d58120c1959cf335c003b22b19f42)).1
private def s39 : State := .scan 3193171875 6192186364 37 2
private def z39 : Certificate := (decode 4096 (inflate 113 0xf7f3dd5ee8fd9bc377edc4ce2634de31b57ebb1e0c227d5b16f3cb659115dc7853c33c3cf03db1d1f75f4b78f6c0780f5d56b56bbdba868d77e717ef3618cbf260a3c1e3ca24406f4c55a4fba0c31b3c3d32b440d783f3b45e765a0faec66de1e3c5c2e75ebaa28ab41bdcc6cf3c3cf2f14619e36f01599e1e6cf2a9587b3a)).1
private def s40 : State := .power 3796875 7109284 31 1 2
private def z40 : Certificate := (decode 4096 (inflate 179 0x1d1fcc8ec371792d037a292f5987dba86adb7a02ad37b7536cfc80f2b30b97019eb422b05ddcc0a557fd93a54e140709954498dc02d07d7630064b819688a377ba3173af0f2e78a2c0cebcb268ccc375bd0d58c7479e07ae3cbfe182efd99e03d841ec88ae03c2b3cf2e01e72c0ebc3c6dd1f863cfca62f52da7d76330c6433280dbf9ea4bd1f9d818336a9b3e4c63c3c3378400b9e98ad47b753018379580eee66b9d79ae61b3cf6d5812070a1e78b9d787973c5158c61e7a6feccc8078f78c31b3cf2ea563cffaab)).1
private def s41 : State := .scan 3796875 7109284 37 3
private def z41 : Certificate := (decode 4096 (inflate 110 0x1871098832a71457b7ced0937dfd56331e3dd1f75c87f5c1b141c2e2dd82faf9d8cc31b3cf1b75ec3cbabe7642ea0378a3d7ba7bcbbc5cf145e9f5b280318f4aa661eb8d9f00330f5de595ebaa02ac7ba3cf19b1e59556ee61fe18ebd8022fe6187baa9994d2ca3cb298064ecaa98e5d9158c36ca796764678f4cd4d)).1
private def s42 : State := .scan 3796875 7109284 19 3
private def z42 : Certificate := (decode 4096 (inflate 156 0xf0307837eb9e0c0c68dc5ec8b74fb750018a8570d63f5d8024319bfaacd34f304a9d4ac1ec88ae27f9b31e3c4df31e28feca6563b0d6301ea4ad23bdcc2860c607991d86b187b862db7d773006512203143d31611d184406f0356468f5055b1f5b2bcf8cd6893394c98c61e83b617edd4c51a2313f5e4f6dd0a0a1e0b077ee50c6fa552d8fad941878f11cc0c18c6d59d2f70b13f0c6cdf022e07d77158633e1fb5a6af674f75d8c9fa7df9bf0fb00)).1
private def s43 : State := .power 94921875 177734284 31 1 2
private def z43 : Certificate := (decode 4096 (inflate 122 0xc0c38873602b30fb753d46618021d4bd1c110b858980e16c3ec2018c3d2a9857aea81aac62e36f03cf0f173f11e1843c0780e9e79b3cab226051f3678adc7a59286ac10bc5f5d8dd183cc6bcd81ae6f07aa4f4a798eeb901eb850037a62d87e7630378f7971e0f1ef035603dba981ba3c7ae367dfd57296354d54ab18b9d7879754072ef75533ffaab)).1
private def s44 : State := .scan 94921875 177734284 29 3
private def z44 : Certificate := (decode 4096 (inflate 164 0x1ea61e28cd87bbdb899c4c69bc636afd760c379847ebb1ba32511584c4faa0301db2086ff960c010e0c700cbf2604a638c3001853d4c726c502838357ccf43786c518f747dd721fd7053c66de1e3c5cf1458181861e80b30c6cf1e954b0f59d1f5dccd78b9d3cf173a3c1e3d77c08b81f5d8dd1e3d71b3c3d655dbb9863d71b3cf0f78a3d7ba0c3de5e02cc0db79667bc6160c61e78b9d787bc61697cec8368e008bf980cf4ac6f2a958de0c72ec8ac60a796764618f4cd5c)).1
private def s45 : State := .scan 94921875 177734284 17 3
private def z45 : Certificate := (decode 4096 (inflate 141 0x1700de243c07d5cf14837878371f0180ec8de5fb750d301bc518cbf6ea1801de06700ae25a3833fe069dce8e85f775b6310918693d9044043b130d7ad00b030ff1806f146180c7b22841699eee66b857ccf5d8df8946e3f53551807c3e105739d60c7af9c6eb432c9d956445711e158cf0f4603820c07c897afb58b818cf54ae17d861f93019f901e56418636ace8ce8cc68022dc04f3c19fd267aec634d)).1
private def s46 : State := .scan 2373046875 4443359284 31 3
private def z46 : Certificate := (decode 4096 (inflate 122 0xf1db8ac2627d5b1540df222b80eb12bf845612cf821e7e4de0f610f2e01e3c0c60fa1266b15ea330c006fa01b3e54a84e3f8081c280e2131ae158c61e3de5e02ac0cbbcf4ac7bd0d62e18943a366f811703ebb1ba3c7ae36787acabb77302a32ebfabcbe763006346552b185d8de80aae1751975fd56576ea187a55333c03037552ac60f637954b769)).1
private def s47 : State := .power 243 364 5 10 3
private def z47 : Certificate := (decode 4096 (inflate 144 0x3a79e6c143a7954c75ec00acbb59e65303d7baee5d38bf6e18037b0b832878a557eb20c30baa98b31f9d8f0f03045e76552b00cf4b781aac0c78b543b3cdd7b99d07bf33a31eabd8796be78d78b823a3147c01b94785cc60d1e3d50d721f6ea1a196e87435eb4237fca7967604318c3d9d158311a0045b811267f499ebb9433f0738bf605eb045ee1627e18d9be045c0faee2b0c67c3f6b4d5ece9eebb1bda4d6bb)).1
private def s48 : State := .power 243 364 5 2 3
private def z48 : Certificate := (decode 4096 (inflate 123 0x27dcc8f7b2ed663c1ba1863a25da7dba98ccaf007098e01a14008c4ce72308845a21feb3ff830189642b6a006f53248b209dc800ff9d2b28ef77aab9d8cb7cb3dd65d6ca1de61e3c062134141ccc613e0048755568848e6ac0865c3bf38935ba6d13e5000311f307ee695d064f6350b958624c00834a43d4383e61e29fee97d54ab11f74fc6633b54d6bb)).1
private def s49 : State := .scan 170300475 339490424 751 2
private def z49 : Certificate := (decode 4096 (inflate 95 0x566200392fe76966c481a60609ab0182878a4befb54430023e188f5833544effbd0d0601d2063a297c1d614a0058a43aaab4424735605a29907580600d15da59b1206987f210808ee4f3b8e94b7a03f7b0454619a060c39b0558470011c001be048606005d5016183e0108)).1
private def s50 : State := .scan 170300475 339490424 673 2
private def z50 : Certificate := (decode 4096 (inflate 106 0x3597184d050733184f80121d555a21239ab021970efce24d6e00a7a070792458017184d050733184f80121d555a21239ab021970efce24d210c57245272b00c0725185050733184f80121d555a21239ab0219700045b9b03922afbe038843018068ac373f9a065c619261844e3159a9c5248b030a1ed304)).1
private def s51 : State := .scan 170300475 339490424 631 2
private def z51 : Certificate := (decode 4096 (inflate 109 0x115e9d6666069f72a53b50047c311eb066a89dff7a1a0c03a442a196e0c47a7a3063538c126018629bad2c41a50008b4fbde838842695391870751460062bb80cacc1a13f08af780119a44298769914224e868356e460c03654c0c38dc9581b88fe7657599f00e91303018269e885446a200c9356850893980fb3a)).1
private def s52 : State := .scan 170300475 339490424 601 2
private def z52 : Certificate := (decode 4096 (inflate 133 0x30aac2e791f300c214c301c42180c034561b9fcd032e30c930c22718acc2e5d150342ae80696802b51f95200df86d695db0ff5d80c313e86476b7230601b2a6061c6e4ac0dc47f3b2baccf8074898180c134f442a23510045ff713004e031481bf6b30bc63d3e1723874366a60b8c268283998c27c0090eaaad1091cd5810cb877e7126b74da27ca000623e601819e0b98583180f6c)).1
private def s53 : State := .scan 170300475 339490424 547 2
private def z53 : Certificate := (decode 4096 (inflate 143 0x624748604c6200392fe76966c481a60609ab024d0ea5c7a2b7c95dc27b0b94d38c10c8e8627c00c1c36890b600037f08d695968ff5dc8221760c48e90c098c400725fced2cd89034c0c1356049a1d4b8f456f92bb84f61729a7182191d0c4f80183dfc8b5ac91fbb9811dadc8c1806ca981871b92b03711fcecaeb33e01d226060304d3d10a88d440117fdc4c0138bdca66ac6a2c96c92fcc2e84f4f830ddab40)).1
private def s54 : State := .scan 170300475 339490424 523 2
private def z54 : Certificate := (decode 4096 (inflate 107 0x3253b50047c311eb066a89dff7a1a0c03a442a196e0c47a7a3063538c12601c8c192d0c4c0c60692b021b1d8cd161200a4cf46018ba0f68508d695838ff5d803de838842695391870751460062bb80cacc1a13f08af780119a47ee2a0603462675b970023e038631a7f15be00227d8846b4aef47faec3f0f)).1
private def s55 : State := .scan 170300475 339490424 463 2
private def z55 : Certificate := (decode 4096 (inflate 135 0x63a5313004380d2cadc7bc6c08845819480018ea88089d8a2d0b9a5f2392e064dcc73d007ed813e0045e15170c4fa33060355100608b44219f083499800388300017901c8e0d0a1ec8a4fad2d06e8e30067473b2baccf8074898180c134f442a23510045ff713004e2f7299ab1a8b25abc2638068500231339c8c22116887facffe0c062590adaf7e1ade80c9330ab2c9fdba8698035eb42)).1
private def s56 : State := .scan 170300475 339490424 433 2
private def z56 : Certificate := (decode 4096 (inflate 152 0xfcdf257709ec2e534e304323a189f003070da242d800096df23f3f99cb8011eab8018129e652a3759abc243139a8002f063aa20e5939a84f800c060032400c8b81a413d88ea640039965a47ec8048a1127d69880f479e4a626008701a595b8f78d81108b032900031d510113b145a1734be4725c0c9b98e7a00fdb027c008bc2a2e189f4660c06aa200c11688433e10693300071060002f20391c1a1403884d031d89149f5a5b4dd1c6f6c)).1
private def s57 : State := .scan 170300475 339490424 397 2
private def z57 : Certificate := (decode 4096 (inflate 167 0x4626739184422d10ff59ffc180c4b215b5efc363b23000c22e000656ab5139e8c22e0392980c13db55ce2600d4c2c01700650507159ec7d81670c434070990d8af93c600331583e50c216008ecf212c69a8639b52cc6615c647fb750d3e8c0021729a7182191d0c4f8018386d1216c0004b6f91f9fcce5c008f55c00c094f32951bacd5e12189cd40017831d51072c9cd427c006030019200645c0d209ec47532001ccb2d2392c98c76085fac0d3d1800060de82e6330dd07d3c1bc0)).1
private def s58 : State := .scan 170300475 339490424 367 2
private def z58 : Certificate := (decode 4096 (inflate 115 0x4f6d57389803530b005c0194141c567b1f6059c310d01c264362be4f1800cc560f9430858023b3c84b1a6b4e9a86212c17541f30ae533fdba8140302b5139e8c22e0392980c13db55ce2600d4c2c01700650507159ec7d81670c434070990d8af93c600331583e50c216008ecf212c69ad3a6a180c0dd5524cc3095f4f183050f6c)).1
private def s59 : State := .scan 180834525 360275552 613 2
private def z59 : Certificate := (decode 4096 (inflate 119 0xc313e86476b7230601b2a6061c6e4ac0dc47e7f6591422240031c1a230ef7a018113067326e300c4e2f21eb5c1e3f130c5d83123a4302631001c97f23147f190d06adc8c1806ca981871b92b025d6c84182580c034fb9529da8023f3b8470980069f72a53b500300de5591162673d98cb060336ace90141418307b023030c006f2aa3e0108)).1
private def s60 : State := .scan 180834525 360275552 563 2
private def z60 : Certificate := (decode 4096 (inflate 95 0x181811f8ec27175eb1c5a7def41c42134a9c8c383a8a3000c287b5c915800aec5eefd3acccc0d3ee54a76a008f8623d60cd51000deed491614e305427d0c8ed6e460c03654c0c38dc9581b88fe75bd01922b0070b91c3a1b35305c6134141ccc613e00487547a922b0fb40)).1
private def s61 : State := .scan 180834525 360275552 523 2
private def z61 : Certificate := (decode 4096 (inflate 99 0x41a0d2ea4c2aa13e86476b7230601b2a6061c6e4ac0dc47f3b2baccf8074898180cf6b83c9180008fc76f72e884d2ab0b9e47cc0308530c0710860300d1586e7f340cb8c3226d5814224e80d381a310bb50321b130c5d83123a4302631001c97f3b4b36240d1019da611272b00c3f3a)).1
private def s62 : State := .scan 180834525 360275552 457 2
private def z62 : Certificate := (decode 4096 (inflate 129 0x12e884d2ab0b9e47cc0308530c0710860300d1586e7f340cb8c324c3089c62b30b974540d0aba01a5a0088b7a999855a50fedd4369e59888d41a692a403023e6098cb252c09180fab93cee3a5313004380d2cadc7bc6c08845819480f50f30b223d3cc0188c42e3f1d84e2ebd638b4fbde838842695391870751460062bb80cacc1a13f08af783caacc3c83ef7dad14fb04)).1
private def s63 : State := .scan 180834525 360275552 397 2
private def z63 : Certificate := (decode 4096 (inflate 160 0x1c42180c034561b9fcd032e30c930c22718acc2e5d150342ae80696802b51f952021c068548c0063835a9812e000029c6001c94615e18319ebc6d69e59f5860300c2869981a7dca94ed4011f0c47ac19aa277fde868300e910a865b8311e9e8c18d4e304980723064b431303181a4ac086c76bf9e97e615ec9b960a692a403023e6098cb252c09180fab93cee3a5313004380d2cadc7bc6c08845819480018ea88089d8a2d0b60736d79857026e40c18185eb42)).1
private def s64 : State := .scan 180834525 360275552 367 2
private def z64 : Certificate := (decode 4096 (inflate 133 0x3865667c03a44c0c0609a7a21511a88022ffb89802717b94cd58d4592d5e131c03428011899ce461108b443fd67ff060312c856d7bf0d8ec8c00308b800195af361a4fad2d9ae8e0095e771d29898021c069656e3de3604422c0ca4000c7544044ec51685cd2f91c970326e639e803f6c09f0022f0a8b8627d198301aa8803045a210cf841a4cc0019ea8724cc2e8af4f183050f6c)).1
private def s65 : State := .scan 180834525 360275552 331 2
private def z65 : Certificate := (decode 4096 (inflate 174 0x27934ae8327b1a85cac31260041a5325604660d1903496391692980c109c7c42b716850c0016a000c2e721c1002d40c03551001801cca47ca0058e23189646a593801c80011c8fea61779064e4010eb146a7a630652181110187a0f98cc3f11f4f1844c0138bdca66ac6a2c96af098e01a14008c4ce72308845a21feb3ff830189642b6bdf86c7646001845c000cad56a273d1845c0725301827b6ab9c4c01a985802e00ca0a0e2b3d8fb02ce188680e1321b106006d5a06b75a5950bfd76075e0c0c3c0)).1
private def s66 : State := .scan 180834525 360275552 307 2
private def z66 : Certificate := (decode 4096 (inflate 159 0x32410b0045c0d15034b4612085c8c0762184b2ce18968038b6396418c60c835800d188ad6a2218b5062f8c00045a7a639980239099bd8c0d0b8b002d5ea89803d4c098802c523f84f4181ea1c1e499855ab17ef733a3214180301a4106864dc611d944f80106b180ec1608549a0d638f86031251845eb5fb8680ef9ac959823d25184241917034540151ad3027b7601e3a1ac089d16f928984b25d0696d6c0d2c18002f91f874241f42d6eb4c4e7a3bc03f0f)).1
private def s67 : State := .scan 222970725 443416064 367 2
private def z67 : Certificate := (decode 4096 (inflate 105 0x12c857d655d794f722b398fc76f72e884d030de80c91595bf8cd6893394c9ac709d381a310bb5031eb273045aa880b74abaf29ee456731f8edefcd8684708c03085c5b354aadc3641491bc520f1f87558c1b5a2df24ccf8420e0d0d604a7b915007f3a50999ca64c6300baa0aac18516b7d82b0627708)).1
private def s68 : State := .scan 222970725 443416064 307 2
private def z68 : Certificate := (decode 4096 (inflate 119 0x1a716f8d5510d3085c62310b8fc76138baf58e2d3ef7a0e2109a5000c2ea8a4be48ec5fb753dff985180d109e4460d069752615509f4323b5b918300d953030c076497c91584bd8b801830c7f8e2d9aa556e1b20a4c2ba706b1db6230ef7a0f190493bbb23c8bbf86ac60dad16f926aee9e59888d41a692a4033e010493bdb231518185eb42)).1
private def s69 : State := .scan 222970725 443416064 271 2
private def z69 : Certificate := (decode 4096 (inflate 108 0x8b456731f8edee5d109a556173c8f980610a6180e210c0601a2b0dcfe68197186498678ce349d9f91964a64d6384e9c0d1885da8190d89862ec1891d2181318800e4bf9da59b12063d54a0f245583ae47861802955b86c82930ae9c1ac76d88c3bde806044c19cc9b8c03138e1d7c3d4383c9156e6b903c03c0)).1
private def s70 : State := .scan 222970725 443416064 223 2
private def z70 : Certificate := (decode 4096 (inflate 108 0x91d9abe00183023f0e9ec58190688446a338934fe0d4e004840749035660dfe18456519aa8802732a40033274a848321b5ea2d8adf2960432392ecf49330b74bec5df7561c366a60b8c268283998c27c0090eaaad1091cd5810cb877e7126b74da27ca000623e60fdcd2ba0c0303cab22d69909f583c76dbf40)).1
private def s71 : State := .scan 222970725 443416064 193 2
private def z71 : Certificate := (decode 4096 (inflate 152 0x64e5816a6049a433985062f2030c45633544003001353043580c006505071086ce58d358318e614898033980018497b90a00302221886062ee30854ae95090c47e6e300c7ac00cf9149f5a713bd1dee80304b80119a47ee2a0603462675b970023e038631a7f15be002276291cdb1f0aeac283006034820d0c9b8c23b289f0020d6301d82c10a9341ac71f0c0624a308bd6bf70d01df3592b3047a4a300c0de292f83c9330bb01dc80f6c)).1
private def s72 : State := .scan 265106925 526556576 283 2
private def z72 : Certificate := (decode 4096 (inflate 102 0x181901e01d1f15d65bfff30a301a213c88c1aa7245a23f38008b8cf1856300331a03fb60221de834668b891819fb57d1e19d010af063fc716cd5280753a941d66c0bbeb2dfff985180d5c841834b76f14f2a0617541d590d930c21d899c4c69b04304f1877703736a4ac9e5c5bd146180c7b08)).1
private def s73 : State := .scan 265106925 526556576 239 2
private def z73 : Certificate := (decode 4096 (inflate 107 0xc3cad59ec51948c7f8e2d9aa556e1b20a4c2ba706b1db6230e1ec124e5e33d622a30fe1714f85cb060df0f49644612003c517e8feec42319e7b76530cf3cb82eb57e87d655d794f722b398fc74315380c91728fce30d9e79705d6afd0facabaf29ee456731f60a3745245d23f393f01db0ca1f77335eb3a)).1
private def s74 : State := .scan 265106925 526556576 193 2
private def z74 : Certificate := (decode 4096 (inflate 113 0x68574e0d63b6c461def40302260ce64dc60189c70ebe00183023f0e9ec58190688446a338934fc197fcc2ac707f6ea79e00ca24ce5326b1c274e068c42ed40c86c4c31760c48e90c098c400725fced2b3c08449cae8da380fbd068cd163735d4cb25b26aec5eefd3acccc0d3ee54a76a078a4be48f45fb753cf17631dab3a)).1
private def s75 : State := .scan 265106925 526556576 163 2
private def z75 : Certificate := (decode 4096 (inflate 154 0x2e2008e4b8193731cf401fb604f801178545c313e8cc180d54401822d10867c20d266000e20c0005e407238342807109a0600c069cc18c760a445401c58342639090c47c192c01de2c72e85ca64b599980238188a8c214c3007160d31064821716904f62c7aa641f319856361fedd4f5d643ca94ed4011f0c47ac19aa277fde868300e910a865b8311e9e8c18d4e304980723064b431303181a4ac086c763345848029206fec1f30e14fe71ef6c)).1
private def s76 : State := .scan 275640975 547341704 281 2
private def z76 : Certificate := (decode 4096 (inflate 90 0xc0309903e74594607806cf3cb80792387743eb2aebca7b80f2ac8a105800466feb30019d78f0e4ddbc53c95cee75084f0cd81abe45dfc31b30a7a2907563c001edc4ce2635380cbd60039e5fb1d11a8bd7e8039e4271e060f532698f030f67483831ef1922)).1
private def s77 : State := .scan 275640975 547341704 233 2
private def z77 : Certificate := (decode 4096 (inflate 118 0x2b618ae1754f85bbc28df027964462bc3c0f5c283e87d655d794f722b398fc76f72e88301eb3a93a4b233983030c2bd81158e34760512581ea1bebb298004ac196881aad9172300c376dea1aac11723183c02e75e3c03c3cd2ddbc53c9586219eae28de48dceca0cf6c1700f31a0363a02bd808877a0d19a2c6e6a1863c525f077a7653f40)).1
private def s78 : State := .scan 275640975 547341704 193 2
private def z78 : Certificate := (decode 4096 (inflate 101 0x11aa2df24d5dd3cb3111a834d254806047cc131964a5812301f57279dc74a62603b4f1a4e587be15bd159c5be3554434c217188c42e3f1d84e2ebd638b4fbde83884269401754065f245792e9f30c7f8e2d9aa556e1b20a4c2ba706b1db6230ef7af601049398d3eee8fe8e0096c88dd3f3a)).1
private def s79 : State := .scan 275640975 547341704 163 2
private def z79 : Certificate := (decode 4096 (inflate 115 0x18e7b160641a2111a8ce24d3f83538012101d240d59837f861159466aa2009cca9000cc9d2a120c86d7a8b62b7ca5810c8e4ba4b2c88cd83138a73025988184cc00c0b241e49985586cfedd4f5d58d06b1db6230ef7a018113067326e300c4e3875f000c1811f874f62c0c8344223519c49a7f06a700242033d54b30f50fe71ef6c)).1
private def s80 : State := .scan 286175025 568126832 277 2
private def z80 : Certificate := (decode 4096 (inflate 93 0xcf3c0f00e9e79b00f030aaf22efe1ab180c29eb5c1e4cc0aff00b28c0f00d9e79700f2470ee87d655d7e6c160eac000329a56300331a00fb60221de064ecab0833a31e1c9bb78ad11497ab1e000f6e240c33b64110155e400fd900821830f2083595010edf98dab22)).1
private def s81 : State := .scan 286175025 568126832 223 2
private def z81 : Certificate := (decode 4096 (inflate 131 0x183cf0b85dbc53c9586219eae2c2a155196c4e172330a7a99245714e9f2387463805b13e14f1bd6f50d5813d8a0518309643747405664462bcc680d8e80af60221de834668b1b9aea6592d60a7a0324637650060cec998cf5a015c234760032cd097ad09b191180623f9dd1d08d41ff980ec13200baa98af41ec5199003a03367807cfa797ef8cd6893394b79552f83b1dab40)).1
private def s82 : State := .scan 286175025 568126832 181 2
private def z82 : Certificate := (decode 4096 (inflate 104 0x60024d5dd3cb3111a834d254806047cc131964a5812301f57279dc74a626008701a595b6f2aa5f07922acc07f6ea0e3919a2c6e6ba9964b64d5d8bddfa7599981a7dca94ed4011f0c47ac11067c0a11275ee476618b7ffe61460344279118341a5d49855427d0c8ed6e460c3d58648b967e70fb3a)).1
private def s83 : State := .scan 48964020075 97194722716 169 2
private def z83 : Certificate := (decode 4096 (inflate 94 0x606faa23276554ae46160ca463e7c183d41568cfce726ecc0601be1f042f09eb15eddfb6376497af11f9c854aa25a885781829e8a4be3d25a36f6260ca6c8a6e60cefda14c33d4bd617c8e6f58f055849a151a999eaa4c3000321ac14f45156008d54e02b00c33e8508)).1
private def s84 : State := .scan 317777175 630482216 257 2
private def z84 : Certificate := (decode 4096 (inflate 102 0x20d6ad43d7a4600c5a8311b30a1ea4ab94c5e7b5033d3158c61e7a581901e75b596fb8b00df02841819e781e01d3cf3606af900300a3745075648fd90f330c0f00fcca0215e0c78187b083007958c00cbbc79d6d64c6a7da558f26f0ac3c1866d58221801238700ffab001c318f145601acb04)).1
private def s85 : State := .scan 317777175 630482216 211 2
private def z85 : Certificate := (decode 4096 (inflate 109 0x14f61002e360b8e0dafc4ce2df1aaa21a610b8c46216de80c91f5d94018c0e80cd9e01e1e01cf2fdf19ad1267299318c078c91420ac61a3fba3c0c9de18b487c29e25dee8f54ec2e8eca60312ef7478f5615680f628c3c3dd1fb37807b080171fb71338b7c68028f91420c01f773020d2eb0668cf615631dab3a)).1
private def s86 : State := .scan 338845275 672052472 241 2
private def z86 : Certificate := (decode 4096 (inflate 105 0x18baf2c3c7b60b80798d01fdb0110ef0f70d084069fa33f01da60866904273ef582263d73da81be849884dcccf4359863360f00b9d78f0e4cc2cb223033cf03c03a79e6c0d5e55bd0197c9982ea80b30c0f00f612736d8499e5eac0f18018f1430024d1c1bd315706cb060df3a9b8183caa560f57b22)).1
private def s87 : State := .scan 370447425 734407856 233 2
private def z87 : Certificate := (decode 4096 (inflate 104 0x88c4fd793063d644660379751658226182e363a3cf19b07805cebc7872660378a5f4010aa8d6a3353a92ac6106b50600753a62cc0151ad4ee749884c840f0359863360f00b9d783096437470f8220f66f00f1ed87398f54fb5136a958c607403ce39969dd08ac0f0060c02ea80ac18287552b2b904)).1
private def s88 : State := .scan 391515525 775978112 227 2
private def z88 : Certificate := (decode 4096 (inflate 96 0xf86838768fb8dd00c6f2ea2cbd2301834daa3d5856618baf2c3c7b60b80798d007d860675541d8106975800c7aa933007eb0301e98cc01c264207a1b320c63f643d3197781e01e0c9b8c0cf0555818f6c1700f2340067d08c0c755330c0f00f60c02eaa1ac0f0006f2b2b904)).1
private def s89 : State := .scan 1755675 3464188 241 3
private def z89 : Certificate := (decode 4096 (inflate 103 0x3020d2eb01ea98cc01fac0dfd563025d0bb299a583147c00b28cc801d0030635a286ac0cbbc0e801831b80674607800cf8796078f5a0162931063c05601863aa958336ddb0b2803052a765540319ea5837e799803019e9583d5e954ac603d33cac63031ed8eaa563c57abd2a96066de7a96dab02)).1
private def s90 : State := .scan 1755675 3464188 211 3
private def z90 : Certificate := (decode 4096 (inflate 110 0x1803363f9eeaf747ecde01ec24e7db8986cef8c5a37bba63d4d5462c9f71babf188031bd50706d8582640f80410b1068545e7acf9d202e66f8121a4a378a2c030f5821657806d05e66ccf804110113037473cab8a8181f0f9b982b8806f54958c0d85800d3b82182152a89063b05601c8eb886f6154c2eaa1aac6f6c)).1
private def s91 : State := .scan 1755675 3464188 193 3
private def z91 : Certificate := (decode 4096 (inflate 142 0x2591a007db007ab0ac51fdd78035cfe701b3cf2e0bad5fa1f59575e53dc03c065f075710e9e06fc65de07807e6500f1707831fe38b6699f2284203231885f0e13833d4bdbf9437e8387093d4bdaf94301834daa8c1ea5eb31fd010739e1eae593b2ac8961910069fa39dfb736032f5db7dbb12ff5773f2c86e8e01f4c16aa300fc3163dcc36ad08ac18c9832d14c564f63403c643803a256736292f66b80fb00)).1
private def s92 : State := .scan 1755675 3464188 181 3
private def z92 : Certificate := (decode 4096 (inflate 117 0x69cdbc6037a632fb2986f032918ff1c5b354aadc3641498574e0d63b68c502eaa94917e4fce7831ef5a12ab2237403f61e580042bc18fa6c10b027ac7163f9dfb429863dfa1868f2084e7f9206ae488d01f774ad81a6d56f5bd14fbc82580cda7586f61564e2ad0af36190d25a365a77422b58b07396f451570601eff843dd141d9b4d)).1
private def s93 : State := .scan 1755675 3464188 173 3
private def z93 : Certificate := (decode 4096 (inflate 184 0x1ba01818a6307a06ad05d3ec630aaf20060f80410d89f773001937857831e3d9133323579c55a15e060a1e03f7285cb05aadec4ec92f580623f9dfb0c0cf2f560c01966d581aa76155c9419378561deb40e130356f59d70a4ac69dc00c0061baa9561ea1c1d99151e954b697ac0635f89033d680562cd1e2230606af901eb5abcc74f92d1bf53bfa0468f8785f0f572d33c525ebc07e72152a896a2151a999ea5eb00c47f3bf61bdad58300659b57bf82201810d60427067aa1ab21506061857b3a43000316458079579e83ab1be55)).1
private def s94 : State := .scan 1755675 3464188 149 3
private def z94 : Certificate := (decode 4096 (inflate 193 0xf0f0f214de019e0c60360425828f8015dab47c38c31fe36f54958f3a7c1a15abe400c028d755ad5604b900e73edc4819ebf438d1c612bdb7428287557dc3172b160e73ed8dd97a509e4dd99f0f8270a4b5ec00f684560018e0daf1ed00ac039e0606eaa5581d5aeab5c1d58c685c9a0d638f86031251845eb5fb8680ef9ac959823d25184241917034540151ad3027b7601e3a1ac089d16f928984b25d0696d6c0d2c18002f91f8742673a9998c019258e4262f0a8bd2e52c09180e12c69ccd7f904d6eb4c4d7a3a7daa560607daa83babee9a560facc3f0f)).1
private def s95 : State := .scan 1755675 3464188 131 3
private def z95 : Certificate := (decode 4096 (inflate 189 0x606b806f121e03eae788374dea646fbb9818fae277230698832a714752fdba806041b1d11a88dea4ab3e5c8313c61dde1a6f821ad3eee61803596fffd920aab7a5c8073cbf6386287b0abca74fabce62d100c1ea86ab0045a2018e015a6b685bcbe0eac53f741f061ba01bda9780f2340d7042a2777f09ea98d85fb75014abbc34c29ea92c05ef7daccffe063d415afd9403022bacb7dc5806f87c10b8a7ac303db8986d96085d13d618177d65be533b80410b115d65bc6031d1416db18848c19f022b56666378a2ae21cd97c1d5ec7eebc0fb00)).1
private def s96 : State := .scan 507390075 1001353444 193 3
private def z96 : Certificate := (decode 4096 (inflate 105 0x11118668df3a6264401aa3d531f1d98944e5b6a0c46cc2bd82179deee8fc4c0760cf2b271d8430051f0043cbd61c50069af030633d6085877bba56c0d35e06f05564b652c607c00ac030c59160c36aaf70c80aae82f27aa62ae412c060c51f0030798ac1976baaa52b6042a54bd2b079bd03564b69b04)).1
private def s97 : State := .scan 507390075 1001353444 157 3
private def z97 : Certificate := (decode 4096 (inflate 124 0x3c18182bc033c18c0740b85183037c825a630607a02af51d3c015030baa02ab645ca1332ec1608f58be379595c8415a300d700de243c07d5e314d51646412cb1513805d43d60311f9f9ea86c30030233538a2ae4a7bb25f6900d70a30003037954ae09a38028c03cf2b9474f31c1b547aa63e3b2808981ba20ce0162c006b2f08301e80ab00dbf911601bc0)).1
private def s98 : State := .power 6075 11284 17 2 3
private def z98 : Certificate := (decode 4096 (inflate 234 0x3c3c78b80c6c741da4ac89a3bc51e0d700c03c1b61805c6cf8217c0f856f5f037500f01e24c15e4b46e8f06b80601e0db0c7a55842b28f2800a1d1f061ba01bda9780f2340d70429828f3c27ddcc00f2a9fdd9434329a7b0fbba3e030c1bcaa5833ade07075627ed3042c87d763173a0c1e0d70a00c76c2c0df0a0fc80f00e8f03af1e0603fd08b0c7ac319e01807835c28078b830f75183050e869f1e01ae08b1ea87077a76536c7479e3360f013f6745600d1c614e6f0f06e80601e0de0c03a3e2a3030b8e620c1e4a436c03787a0b0758b7dba9b6183eae78a41bc3c1b8f8f06e8601b1d015e78b822c1e0c48dec030795ab9c62baaf0a0033f9cfcaa55ba762f5a01643ebb)).1
private def s99 : State := .scan 76794907275 152119355752 157 2
private def z99 : Certificate := (decode 4096 (inflate 85 0x156857831e7ab5aac31729ce77ed8003536445730d1ff7a6d56f6263d2ac20c6bf5dc8218c6f2ea2151a99cee01087d51e23a1d87ba3c0cb44060eb001c318de5d442a34f58444bfd5dcf81acb044044c0dd1cf2ae2a0607c3e6e67552ac7b08)).1
private def s100 : State := .scan 81545107725 161432785696 151 2
private def z100 : Certificate := (decode 4096 (inflate 83 0x70f57c8cf4bd720fce0625deef687afa00b900227ebc9edb9430fe420e6bf5dd2373cfda75b58de81c1dcb948dd8b79e5d442b0ffd83ad0bedd890028d1189faf275380cbd58008e44627eb9ed40df22897fabb211ed00ad827aaf61f22)).1
private def s101 : State := .scan 791700075 1552238324 127 3
private def z101 : Certificate := (decode 4096 (inflate 138 0x251258e71fa9aa8c572105759d60311ed96e79fb4a6c20be4f773025115c4792bb7337956105e27bba2d45df4d2391189818676c822023b62de461eb422b6a401bcb29622a37552b5d56b564a24a3089f56c52b9087a5eb0d3c5711198330f19044341a1b8b30af6745601c34195c8b8f680569cc761b8ba21bf0c56a7063743d81182500f2a95bfaac96c358dec8795a30375537a28aba43d4df42)).1
private def s102 : State := .scan 118905975 237121976 853 2
private def z102 : Certificate := (decode 4096 (inflate 111 0x18c1966c481a60609ab024d0ea5c7a2b7c95ca91e559395b0600c180019718649861138c566172e8a81a151b30a7ad77d8300315dc065660d09f8457bc008ceff8dc29c9825313004380d2cadc7bc6c36ac0a11c2300c291303018269e8850c50f1497ac22600a718269e819b5608868358a2c3781b0220378a302cb08)).1
private def s103 : State := .scan 118905975 237121976 757 2
private def z103 : Certificate := (decode 4096 (inflate 118 0x295391870751460062bb80cacc1a13f08af780119a47ee2a0603462675b1bdae0f2458528016290eaaad1091cd5810cb877e7126b74da27ca000623e601819e0307922b00d2531d833544effbd0d0601d22150cb70623d3d1831a9c609300c3153b5c915806b066a89dff7a1a0c03a442a196e0c47a7a3063538c126019ea0b2455d803f22)).1
private def s104 : State := .scan 118905975 237121976 727 2
private def z104 : Certificate := (decode 4096 (inflate 111 0x4c659296048c07d5c9e771d29898021c069656e3de3604422c0ca4000c7544044ec51685cd0300781e61591be64dc60189c70ebe00183023f0e9ec58190688446a338934fe0d4e004840749035660dfe18e8b30ab88624613e0048755568848e6ac0865c3bf38935ba6d13e5000311f307ee69130c0dd552f83c918f6c)).1
private def s105 : State := .scan 118905975 237121976 673 2
private def z105 : Certificate := (decode 4096 (inflate 104 0x91d2181318800e4bf9da59b1206981826ac09343a971e8adf257709ec2e534e304323a189f003070da242d8000965a22907cc2fd4f4f303000d3ee54a76a008f8623d60cd513bfef43418074885432dc188f4f460c6a71824c03918325a189818c0d25604363b19a2c247b08d6958060300a1dab40)).1
private def s106 : State := .scan 118905975 237121976 643 2
private def z106 : Certificate := (decode 4096 (inflate 111 0xc0710860300d1586e7f340cb8c324c3089c62b30b974540d0aba01a5a00ad47e54808701a15230018e0d6a604b80000a71800725185786f0583e615c39b95398113067326e300c4e3875f000c1811f874f62c0c8344223519c49a7f06a70024203a481ab306ff0c22b28cd544013995200187aa1c1f30ae4cdc80f6c)).1
private def s107 : State := .scan 118905975 237121976 613 2
private def z107 : Certificate := (decode 4096 (inflate 114 0x18068ac373f9a065c619261844e315985cba2a06855d00d2d0056a3f2a404380d0a91800c706b53025c0000538c003928c2bc30635162b1aa28029569914235a5f05d1e2230a54e461c1d4518018aee032b30684fc22bde0046691fb8a8180d1899d6e5c008f80e18c69fc56f80089d8a4736c7c283153b0c1f30e74fe706f6c)).1
private def s108 : State := .scan 118905975 237121976 601 2
private def z108 : Certificate := (decode 4096 (inflate 110 0x243aaab442473560432e1df9c49add3689f2800188f983f734ae8327b1a85cac31260041a5325604660d1903496391692980c109c787a499857096e56290eaaad1091cd5810cb877e7126b74da27ca000623e60fdcd2ba0c9ec6a172b0c498010694c958119834640d258e45a4a60304259f0f914235a6617bed634d)).1
private def s109 : State := .scan 118905975 237121976 571 2
private def z109 : Certificate := (decode 4096 (inflate 132 0xcee3a5313004380d2cadc7bc6c08845819480018ea88089d8a2d0b9a5f2392e064dcc73d007ed813e0045e15170c4fa33060355100608b44219f083499800388303be7aa949330ab7a9fdba81ebd7c00306047e1d3d8b0320d1088d4671269fc1a9c009080e9206acc1bfc308aca33551004e654800664e950906436bd45b15be52c0864725d25960c53d4c926617257a7c186f6c)).1
private def s110 : State := .scan 118905975 237121976 541 2
private def z110 : Certificate := (decode 4096 (inflate 137 0x10998180c134f442a23510045ff713004e2f7299ab1a8b25abc2638068500231339c8c22116887facffe0c062590adaf7e1b1d91800611700032b55a89cf4611701c94c0600303e010893eb5eabf7747e1d3d8b0320d1088d4671269fc1a9c009080e9206acc1bfc308aca33551004e654800664e950906436bd45b15be52c0864725d25964466c189c539812cc40c33d2f926616e37a7c186f6c)).1
private def s111 : State := .scan 118905975 237121976 487 2
private def z111 : Certificate := (decode 4096 (inflate 162 0xd1899d6e5c008f80e18c69fc56f80089d8a4736c7c2bab0a0c0180d20834326e308eca27c008358c0760b042a4d06b1c7c3018928c22f5afdc34077cd64acc11e928c2120c8b81a2a00a8d69813dbb00f1d0d6044e8b7f97e6330c447d3cc1eaa54e24d6e9b44f94000c47cc1fb9a574193d8d42e5618930020d2992b0233068c81a4b1c8b494c06084e3e215b8b4286000b5000617390e08016a0601aa8800c00e6523e5002c711018f70d0893eb4eaefac01dab40)).1
private def s112 : State := .scan 118905975 237121976 457 2
private def z112 : Certificate := (decode 4096 (inflate 185 0x1239b63e15d5850600c069041a193718476513e0041ac603b058215268358e3e180c4946117ad7ee1a03be6b256608f49461090645c0d1500546b4c09edd8078e86b022745be4a2612c9741a5b5b034b06000be47e1d099cea4f55283e6330ab568fdef379cca9000cc9d2a120c86d7a8b62b7ca5810c8e4ba4b2c88cd83138a73025988184cc00c084c723f4e018622a00848c2890aad5ee1b73e298fa260b156c31159480f1d318a800312e8300e21310672ab34501c40000c9cca63b7c18030ceaa97c1f319857991fedd430050f6c)).1
private def s113 : State := .scan 118905975 237121976 421 2
private def z113 : Certificate := (decode 4096 (inflate 147 0x4e25a00e2d8e5906318320d60034622b5a88862d418be30001169e98e66008e4266f630342e2c00b57aa2600f53026200b148fe13da2862a886928c307181ec0a4fad2e2b5febb92802f20391c1a1403884d03006034e60c63b05222a00e2c1a131c848623e0c9600ef1639742e5325acccc011c0c454610a618038b0698832410b8b4827b16aa20c18009e8c0310ca8800310d01c6ec461755860f24cc2d05772060c0c3c0)).1
private def s114 : State := .scan 5402187675 10751609596 457 2
private def z114 : Certificate := (decode 4096 (inflate 100 0x1c30310cf5716150aa8cb6270b91c3a1b3530736032f83ab21418867ab8b0a855465b1385c8e1d0d9a985d52fbed1401dc8ace63f1dbdcba2134aac2cf54cbecce14189cc7e3b7b97442695c912024b5dd3cb0628f80410b1498574e0c633d415574903728cf0358728df0f300cdab08)).1
private def s115 : State := .scan 5402187675 10751609596 373 2
private def z115 : Certificate := (decode 4096 (inflate 106 0x2ac60dad16f926aee9e59888d41a692a403023e609881aa743922ac0d729a8c0316f8d5510d3085c62310b8fc76138baf58e2d3ef7a0c0d3ba149cae15a3dc7c356306d68b7c935774f2cc446a0d3495201811f37d024e5899c2a893394c9ac709d381a310bb50321b130c5d83123b2c9cac0c18186b904)).1
private def s116 : State := .scan 5402187675 10751609596 307 2
private def z116 : Certificate := (decode 4096 (inflate 124 0x662235069a4a900c08f982632c94b0246039df18aee87faee6ac68358edb11877bd00c089833993718063b1c63223eb0c00049abba79662235069a4a900c08f982632c94b0030f593b207eee604460d069752615509f4323b5b918300d953030e36075549156803fb75015ec1802955b86c82930ae9c1ac76d88c3bde806044c190637cea4e5726d1cfb04)).1
private def s117 : State := .scan 138188025 274562288 313 2
private def z117 : Certificate := (decode 4096 (inflate 115 0x33c02e360bbeea7878b9d07899c5be3554434c21796bfcbe0eb0eb6b1829e82b30028f03af1e2e171e5e67ff985180d109e0c51fc62b0303db743f121230f14f256188643806d5a0420c10c6f2a958de1ea61e0317045a21de834668a0f87c89010ec4ce2df1af615644608b551016ec7bd684560c48c061819e3100c36aaf61f22)).1
private def s118 : State := .scan 138188025 274562288 277 2
private def z118 : Certificate := (decode 4096 (inflate 104 0x63c3081e0f0f35cc367ddfc356306d68b7c935774f2c88985d543922d89f9cfb6022018a9d855893d8a30f0f0c20783c3cd730d8777f0d58c1b5a2df24d5dd3cb0628f9d49cd09f774d3937663dad768fee8019e79705d7328f0787878f1707d655d794f722b398fe8e4e56060c393101bd859bc0)).1
private def s119 : State := .scan 138188025 274562288 233 2
private def z119 : Certificate := (decode 4096 (inflate 114 0x2b719a2ff5565ab9183f33ca819e98ac15ec51860c0cd6893394c9ac709d381a310bb50321b130c5d83123a4302631007c3e45273d17ddcc00c63a23511819e0ab017f76590afab3f0c734ffce4176f15920abc67f7631c8bb81a9bd274d1d8d840f07879ae61b3eefe1ab1836b45be49abba7966230ef5a049cbca77dac5eb3a)).1
private def s120 : State := .scan 138188025 274562288 193 2
private def z120 : Certificate := (decode 4096 (inflate 141 0x10c1842986038843018068ac373f9a065c619261844e315985cba2a06855d00d2d0056a3f2a404380d0a91800c706b53025c0000424c2ea8a41f30ac0cdc8f734935774f2cc446a0d3495201811f304c659296048c07d5c9e771d29898021c069656e3c060f4525f07922cc0f4f960325326b1c274e068c42ed40c86c4c31760c48e90c098c400725fced2cd1b1ed0a11273337ddd1d18033b0d3c88dd3f3a)).1
private def s121 : State := .scan 138188025 274562288 163 2
private def z121 : Certificate := (decode 4096 (inflate 185 0x1670c5f180008b4f4c733004721337b181a1716005abd513007a981310058a47f09ed1431544349461838c4fe672e8a81a20039298e20c00656419cc0180e933e00302191d0000e460c18440312cadce6237c066218600c7cf41917b10018d488ec6c074b86c600018aa44b8b3307c3e0927d6eb4aea81fe158e8f0c4324c3089c62b30b974540d0aba01a5a00ad47e54808701a15230018e0d6a604b80000a718007251857860c6a2c56354500302690ec48c2211a85c7e410b0045c0d15034b4612085c8c061e83c9330c26fe71ef6c)).1
private def s122 : State := .scan 7099008075 14083797364 223 2
private def z122 : Certificate := (decode 4096 (inflate 82 0x27156857831fe38b66a955b03572450854646af2db56a215e0c7f8e2d3203daefa7da7c1a1517c9edba18a635721058f77b7127abed140144e4dd980de8a7de4a0c9bc2b0f0619b57a509e48f684560c4e70f652c454606f87a3e1f22)).1
private def s123 : State := .scan 7099008075 14083797364 163 2
private def z123 : Certificate := (decode 4096 (inflate 105 0x1886c82930ae9c1ac76d88c3bde806044c19cc9b8c03138e1d7c00306037a29079237d7edd4f733eb2aebca7b9159cc7e3b7b97442695585cf23e6018429863d9149cb817ac063c18ff1c5b354aadc3641498574e0d638f032774093bab230b004af6dd0facabaf29ee456731f6f2aa48caeca05eb42)).1
private def s124 : State := .scan 9027213075 17865268876 151 2
private def z124 : Certificate := (decode 4096 (inflate 94 0x2191dd57ebe335a21ead7075bb7dba830c47ebb9fe4ddbc41833d860edbca4363bb0f77b712067ad0a10560dd622745006f3cba88561ea70383ab42f9c94002691c88c4fd793065a1557d8580325a0bcd65eb22304363bb085f360aabab802270d30af6748060a3e0122)).1
private def s125 : State := .scan 11186802675 22096024132 103 2
private def z125 : Certificate := (decode 4096 (inflate 95 0x483a1f59575e53dc8ace63f1dbdcba2134aac2ed152922b067b1778f24bbcf2ea215e0952f681082b2af0ac7f38c23b0dc5e4b4179f61561094a3cd643be9a4722313f5819eb084251e5b1ed96e79fe687c890d0686e2f24014f76a3f8bc91ea86ab85800c2bd8020f1922)).1
private def s126 : State := .scan 196034175 386883224 137 2
private def z126 : Certificate := (decode 4096 (inflate 116 0x96c7b65b9e7c4582ea83ad13edd4db03991d86e2f2520961be1f227451d8c3cd731fcf9b03a05cebce581f897f97b051f75f4b78f6c0780f31bb378baad6ab031e396075e3dd02e0c87e182eab0ac031b8e3830df862ca03f3888cd4ea4cc0643716615ed0130c177eccf01e7ace901170187a28cc33af01fbf2c0c2a6aa599e1eb04)).1
private def s127 : State := .scan 196034175 386883224 101 2
private def z127 : Certificate := (decode 4096 (inflate 121 0x60aff5b596fffcc28c06884f22306064ee4e5748d1dbd9003a033678078781fae61b1d1f753cb85c1e96f0f1e2e173af1e13394c4ed322841584347185773fc9bb78a792b9dc3f8c5b77bb99ae14643af728e8e77ed8088062a75283ab06fdd01b05dfb33c07b081e781e3b6de1e7a581901e01d3d01be9669e188f6cb73cfda6fe107d1faec63c0)).1
private def s128 : State := .scan 215316225 424323536 113 2
private def z128 : Certificate := (decode 4096 (inflate 104 0xf845711e4aedccde55841947ebb180787ae3cbfe182efd99e03d840f3c0f14d9117c1eee60062fdb8e3c2c6f0197ba32860304ba61f9c457deb224db0301c1061ea0acc31e5ff0c177eccf2eaa92c0c6cf0f6cf1af07ace8ac0cedb781f901ec08ac039c30f3cac604bad25940a3caa986796dab04)).1
private def s129 : State := .scan 215316225 424323536 83 2
private def z129 : Certificate := (decode 4096 (inflate 131 0x57861e29e4ac310cf5716150aa8cb6270b91c3a1b35305c6770f8249d3d91fdd7fadacb7ffe6146034427911064ee1f228415dc34761b7b081e781e3b6de1e7a581901e01d1e075e3c5c2e3cb8f078f0783d685082b3aeb0c3006f3cba885781bd43beb9762bd7780d819b3c7a58fc478b9fce03679e5c175cca3c7b02841705eee61c371792d070c3033c6420b2cf77335cf6c)).1
private def s130 : State := .scan 234598275 461763848 101 2
private def z130 : Certificate := (decode 4096 (inflate 119 0x31a0d1ed96e79f1160baa0eb44fb753797fc305dfb33c07b081e781e3b6de1e63629f738d3cc1318347b65b9a731ab9222f23ddccd70a018dcc8ec371792f6156445721e140067479e07ae3cbfe182efd99e5d561580623d2c854863203b4c10cd3ed7ce1873ba1199e14889da228ab18f10f1cb1ec09061e3c3ced256063c5d4ac1e999eb04)).1
private def s131 : State := .scan 3213675 6240052 97 3
private def z131 : Certificate := (decode 4096 (inflate 115 0x5c28d73a01e7e8c0030df862c97d76374f3cd81ae6f03cf0f173a3cf505560dd3c0361ce2260c7ad08b2bc1844223513d50d5630031e1ee8780ab00c37552cc3dc02b0619e79700f2511584b3e08587b1bc79396f2a96f145637836cf0043a96dea62ccf060f87b20459400cd8eaa59b35d514619e5c00f2de3136c300e89995c)).1
private def s132 : State := .scan 3213675 6240052 73 3
private def z132 : Certificate := (decode 4096 (inflate 156 0xf0f0611dd57ebe335a2032a76bbea02e4606064b41c3d5e5586d5a0421554761b1fcf9b03a05cebce581f883d71b3cf03c03a7b6f0183ab54ef731d951e0c3c0623d2c854877d348e0c50eaafb8869ef631fe23d2c854877cc01bcbdfd4f7eb7d763740ba9cdb1400cfd1803d50d563cd499d6f0555c28ce9ed9cba61f98898f19042b9dddcc175b6fba301e76e2b0989c8cc28dd1415569bce30daa7df9378f28019c761a63b615831e6a01983f0f)).1
private def s133 : State := .scan 3213675 6240052 67 3
private def z133 : Certificate := (decode 4096 (inflate 163 0x66ecd89034c0c1356049a1d4b8f456f92bb84f61729a7182191d0c4f8018386d1216c0004b6f91f9fcce5c008f55c00c094f32951bacd5e12189cd4001190f4164998560d6e43c3f2a9575784e9e59888d41a692a403023e6098cb252c09180fab93ce860df2293bd07eeecb8f01988f25773f2c86b3e0508302fd763c304877d348e44627eb9ed43f9085a51f1a0063af00d80e083236615ec88b80f7733c3cf00c426272330af67456acc19876c3074efeb063fdc6ed5)).1
private def s134 : State := .scan 3213675 6240052 59 3
private def z134 : Certificate := (decode 4096 (inflate 151 0x6b980c6cd52ab70d9052615d38358edb11877bd00c08983399371806271799b33e0508939fcbeee67afe005763fccc286060f06fd73c1818dca1819e02ab18d3e214d2c031ea59755855c8f6ea61e1c595d94ac8a7faec606143516f926aee9e59888d41a692a403023e6098cb252c09180e466146e8a0b247dafdba983c3c5c18d1e5d76e874f0781e781eb8d9e1e0f610014aadc3641498574e0c630f50e48d1eca3f18590faec3e55)).1
private def s135 : State := .scan 3213675 6240052 41 3
private def z135 : Certificate := (decode 4096 (inflate 156 0x1b0d80f08e0dd011303582feaf32dc8012301f540cf5a115904ff5dd2181318800e4bf918a3cab224d8fddd1f27baa5ee9ca1bc3c0f752bc8ef733a78f1e9636b2e309a0a0e66309f00243aaab442460c19b564e570a3fd76068c42ed40c86c4c31760c48e90c098c400725fced2cd89031ead72455810fedd4bbaa06eed8a3c798d79b00316fffcc28c06884f22306834ba930aa84fa191dadc8c187ab0c9172cf7b99d1e781e3f6805673fccfb00)).1
private def s136 : State := .scan 1700034075 3301258324 67 3
private def z136 : Certificate := (decode 4096 (inflate 150 0xcebcd75b63f5dcff26ed4a6ad0a1086a38c38fd4d56f5bd4383b47298300062fdb8e3d80cf0197ac43edd4342e530e9c6e87b044043a71500f531592d8f030c6d581709828755dfe5ec7598636e8090efa691c88c4fd73da818745075619def0e836e38fd48c87a29f778d3cc60c9cdba1d38dd762088685ca61c061bc0e68c147c00ac030f2a9bd6b58b9d06008e8c22181e633f0d44900629a56cf2ae0cc3005a16f1458319eb3a)).1
private def s137 : State := .scan 1700034075 3301258324 43 3
private def z137 : Certificate := (decode 4096 (inflate 119 0x6dd0c0c0db00df0b3c07aaaf0a73787837403021ac3b4f099e555ec3e105631e158e877c6c519b740a334b76d27b21f042bb268e30cff26ecc0601bcab082f21eb11c0018f65b9e7ed2417f83ab1cef78748f991d86e2f2549a9c065eb09ac877d348e44747222c41b71c706185d5618b5177d346f50d57200c01b7e56c1db2445d0faec3f0f)).1
private def s138 : State := .scan 23915580075 47805162496 2029 1
private def z138 : Certificate := (decode 4096 (inflate 106 0x23e0c9600ef1639742e5325acccc011c0c454610a618038b0698832410b8b4827b16aa20c18009e8c0310ca8800310d01c6c07398d4b4c7068ccfa460c184f8015188862b709600180d189981a4a3089df2710c064a60d30004780030006fa6320c480031509ec575e18884e1810b9600060f58449f5bad)).1
private def s139 : State := .scan 158381325 314507648 293 2
private def z139 : Certificate := (decode 4096 (inflate 98 0x2bfd6d64c4f56b59800cebc78078781edba1d1f76f14f25768a1c1d61378546a667aa92cc32e0bae651e0f0f4d7eb2a8930ed9082c0024d1ce6d0d660031b05df753c0c21d899c4c4195cfa0303db743a0eede20c19d55f703af1e2e0e652807eca0162ed4a6ac08ad359daf4ab22)).1
private def s140 : State := .scan 158381325 314507648 263 2
private def z140 : Certificate := (decode 4096 (inflate 109 0x144e4dda95699115ca34760302bfd6d65bc603780fdd11723187806cf3cb82eb994783c3c3c78b83eb2aebca7b9159cb7a48bf07e71bc0f00b9d78f00f0f03db743f10f129f14f25618867a98c078a4be0eac61d3c61a88578254bd80488b28c0f00d9e79705d7328f0787878f0307d655d794f700eaa97df40f6c)).1
private def s141 : State := .scan 158381325 314507648 223 2
private def z141 : Certificate := (decode 4096 (inflate 109 0x18dba1d3c1e01d2e2d9aa556e1b20a4c2ba706b1db6230ef7a1ec32455972e548c7f8e2d106f4bdb7d94dc4fa1f560a3e445774d1d8157e87d59e55911614f850c3c3081e0f0f35cc367ddfc356306d68b7c935774f2c8899e872455a92e525857831f3e91ff2445738d1e3c0ceb6b2df7167c02445c63e143f3a)).1
private def s142 : State := .scan 158381325 314507648 181 2
private def z142 : Certificate := (decode 4096 (inflate 123 0x457111a834d254806047cc131964a5812301f57279dc74a626008701a595b8f78d81108b032900031d5100c14f41730e30fe71e70cd4cb25b26aec5eefd3acccc0d3ee54a76a008f8623d60cd513bfef4341a3768b0c1e48ac7dd3c61dcbfaac9d72378023be1ab1836b45be49abba79662235069a4a900c08f982632c94b0031538a4be48b717e70fb3a)).1
private def s143 : State := .scan 158381325 314507648 157 2
private def z143 : Certificate := (decode 4096 (inflate 168 0xd4c363b19a2c2401499e8c0317401c2e681895cd26718848c2940087432a33d84f17a2188f982260084e2d812901ce587783049a170d9cb02d4c093486730a0c5e406188ac66a880060026a6086b01800ca0a0e210d9cb1a6b0631cc2913006418c6d5e36b75a6563d1e9c609a7a21511a88022ffb89802717b94cd58d4592d5e131c03428011899ce461108b443fd67ff060312c856d7bf0d8ec8c00308b800195aad44e7a308b80e4a60304f6d57360a3e750893eb4ba3ba3f6dbf0f)).1
private def s144 : State := .scan 189035775 373477832 157 2
private def z144 : Certificate := (decode 4096 (inflate 112 0xa7b678d780f01f99479e2ebcb0f1ed82e01e5361094a3865c6c7f3e6c0e8173af39607e20f5c6cf3c0f5d514fbc83ab62de796cb224c4e375a1d81ebef71dd6865a37b5ab18c0fc800d819b3c7a58e8fdfc10b110e3c2c66d5a119866de03a05cebce581d3d52560600da11ed00ccf00603f329e8a30066de7a965df86)).1
private def s145 : State := .scan 189035775 373477832 113 2
private def z145 : Certificate := (decode 4096 (inflate 113 0x18aff5b596fffcc28c06884f22306065a248ae51ec5018dd9f6d8ebcc801d019b3c03c3c0fd730d8e8fba9e5c2e0c6c160eb86fb7501bcf2ea215e0c78f68508332fd76300368761eeb686066d581420ae4bc29e00063d96e79fb4f6402105a67fccde78ccaf01e0367eb9bc0f0f7e32ef03c03f3283b4c20ac337dac5eb3a)).1
private def s146 : State := .scan 189035775 373477832 97 2
private def z146 : Certificate := (decode 4096 (inflate 128 0x1b1a2b398fc76f72e884d2ab0b9e47cc0308530c0710860300d1586e7f340cb8c324c30899ead707923bd7edd894abaf29ee456731f8edee5d109a556173c8f980610a6180e213b8249cacb5a3b783c783c6cdee8fbae4078038dcd7532c96c9abb17bbf4eb333034fb95cd97c91a0bf6ea1b596fffcc28c06884f22306834ba930aa84fa191d07c124efac88dd3f00)).1
private def s147 : State := .scan 219690225 432448016 103 2
private def z147 : Certificate := (decode 4096 (inflate 103 0xf36e8f3c665780f01b3f5cde0787bf19778596445771d622da78ae23c913b44065eb30fb7536c301ebe71bad081ac92f56a1fba0367879e07b63a3eebe96f1ed80f1755855938bf6e18037b0aceef0989c8cc28d755496678cac77fab30c3c5cfc479db0b03173a3f7e606787954c36b18dab04)).1
private def s148 : State := .scan 219690225 432448016 73 2
private def z148 : Certificate := (decode 4096 (inflate 103 0xf2e3c1e6340e874f4c217188c42e3f1d84e2ebd638b4fbde8388426953918706ff07923197edd47c1ad5a8857831fe38b66a941e97df581723030379e5d442bc18f3d54a0ef5ca185cfe7cd81d02e75e72c0fc41eb8d9e781e01d3cf360baa03077d6534f15c4792bb2101b5610791faec6f6c)).1
private def s149 : State := .scan 11285946675 22182617548 67 2
private def z149 : Certificate := (decode 4096 (inflate 133 0xc94f8a792b0c433d5c58542aa32d89c2e470e86cd4c171849857b22939602f856342f87abe45dfc356301851e5591421c1910f030c28d752b5cfdd8c42eb85709e1406075e1e1e713ead8b781e554bd741f6ea0518068530c3d035681fba3363f9fb6cf037068b53b5aadf79c8752f47022b9dddccd707c22b3b811afe4c00cb8dbc0f3c3c21c3da02018cf52b18dbc0f0db6f1904)).1
private def s150 : State := .scan 14351391675 28138606132 61 2
private def z150 : Certificate := (decode 4096 (inflate 123 0x1e0c725a37ebe335a24ce532631dfe5f075a83f398bc968387ab1ec0a105a17bb981218c83e1e5769e1432e747ce375a1d8030c76c911f87ebb0f01a172e9818cf54c5fafcec60adc7a583037d08e7f26033cf2e01e72c0ebc3c0c1829e82aad979c95fc22a7aa62b18d8400b9d1e781eb8f47422c0c1810c90cee749b60440628f81260063c7a965df86)).1
private def s151 : State := .power 5109075 9828364 61 1 2
private def z151 : Certificate := (decode 4096 (inflate 129 0x138bf6e18fda70650315985cba606300a37450558afced350c4ac18336ac090c0ca0baa02c39dce8b28ffc305de1e1e76dbc0fc800d80f797bfa9e60dbf9de2e08b42e35cdb0b5b62bc78078f1e96f0f35cc7f3f69566b7b98d863cc6bcd81ae6f00c303782b73628307e6578f00f1e1ee8fa12632199403ced85837e6500f78a2b1bd8401e310cf361da536c33d8de98ab)).1
private def s152 : State := .scan 5109075 9828364 67 3
private def z152 : Certificate := (decode 4096 (inflate 131 0x3c186fcca036fe778181863d82170bebb1ba7b0879700f396075e1edab42377c8f06361b3f203c03a78f54c66063219940baa28ab1866f09004366dea56378f5de554f700ad8367e4078074f6cdef525633dba8faa44a38033d50d66008bc6b3ccc06635eeaa55879986f37c08ccf170a3c1f995e3c3faac60a1d3d9bae1983c7b6f2ac7aea8a31d0c006f2a99aea59878df0f)).1
private def s153 : State := .scan 5109075 9828364 47 3
private def z153 : Certificate := (decode 4096 (inflate 139 0x1d3cf1460c3bfef43418074885432dc188f4f460c6b4586faed3fb7506fa55b5dba9878bddd4b3036e38fd4d503e01082b8ceb0617787878f0304877d348e4459f00912c28e18c0f323a1ea92c03edd4c65f66f7e269e2b1137c3e0867f91e28d5b8f4b066d5a11592ff3884afe1159dd08ddf26033f203c03a787aef9d1628d1b9dc0930cf3cb8078f3b61818600fe158de01752b1bd4c558cde35c)).1
private def s154 : State := .scan 5109075 9828364 41 3
private def z154 : Certificate := (decode 4096 (inflate 202 0x6de78b9d1fe5d442bc18ff1c5a640f87f18ae7bc2b1bc95dcff26ecc7a941d765f6ea79e6c00c65c78188f6cb73cff343e445731d60f4f4ca18030de55b8763e718b8e2dc10646ff9044187b4f15c41eaa4ab904e3747aa645a8b19bfb05d50197ad07e763787860188649861138c566172e8a81a1574034b4015a8fca9010e0342a460031c1ad4c097000014e3000e4a30af0c18d458ac6a8a00604d21d8918442350b8fc8216008b81a2a06968c2410bb44065f24cc351bef7a0a0c0d0aa84fa191dadc8c1806ca981871b92b03711fcecaeb33e0f4be48e10ff74fcaa6ebdcced5)).1
private def s155 : State := .scan 4296732075 8265992644 43 3
private def z155 : Certificate := (decode 4096 (inflate 133 0x18cd8f1e060dc71fa9aab25f4334f3045b83cebdca2656c9117d1eee9580e717edc3039b61564a2a883830c53d039a3051f002b00c3caa6f4bd5adf3b035c6cf2a9657cec600dd54cc3c4c6172e987e7113b87c10fff278a1bbf38bf4bad30436fc8f0606059d81688a2b2500c0f40566d59d20c7863065122111a89eaa4ab79e722d1518a7954ab064ed7b022cb8e615367c3cb1c0)).1
private def s156 : State := .scan 4296732075 8265992644 31 3
private def z156 : Certificate := (decode 4096 (inflate 105 0x1e019e1e2e141819e01ba80780f1260af259688a4bdd1941eb8d86c33c18c19396379750336ac88d2bf5dc19811786e2f25a0bcd646eaa83b1b28039c6eb43b0b0019eb082b14eb1a78ae23c95d9087afb480645ec5bce51eac2ac036cb7368a9540015fae158006f2b5361062f906d9e5643bb99b4d)).1
private def s157 : State := .scan 6968025 13721344 113 2
private def z157 : Certificate := (decode 4096 (inflate 111 0xc30f173f11e1843c0780e9edbf9eeb5c911a87ebb1807b96075e1e36e8f3c665780f01b3cf76ce900eb0c7f3f6d9e1ed9e35e03c079ead6b3033c0f6c747dd7d2de3db01e7698226d806f0f0f3b6de079e5d54359c634e0146baa06ab18b8d9e1ed9e35eb3a2c3c5cfc478baa2997fc31e28c30f0f4aa6606bb19f04)).1
private def s158 : State := .scan 6968025 13721344 83 2
private def z158 : Certificate := (decode 4096 (inflate 145 0x74066cf00f0f03f5cc363a0e0df19ad1267299358e12f593a93223173f9eeaf747ecde01ec2005c6c177dd75f899c68f0d083aafd76307baf1ee8170643f0c171b1d1e78cd83c02e75e3c03c3c0f3ced9082db3ddccf0db05dfb33c07b081e781e3b6de1e7a581901e07a030758a7dba9b67879e1843c0780e9edbf9eeaf747ecde01eb241d95940c33c3db3c6bc0780fcca3cf175e5878f6c177c20b04f77335cf6c)).1
private def s159 : State := .scan 6968025 13721344 71 2
private def z159 : Certificate := (decode 4096 (inflate 124 0x780e210c0601a2b0dcfe6819718649861138c566172e8a81a1574034b4015a8fca9010e0342a460031c1ad4c097000014e3000e4a30af0c18cf5e36b4f2cfc29e1bc0078b83b6de1e07bf0c747eccf199e23c078f170b81e0f03c1e1e2e743a3c783c780781e036f03f20074066cf00fcca003c783c0f079db606b98e874780d9e55914224e5e01d1cf34d)).1
private def s160 : State := .power 188325 361088 37 1 2
private def z160 : Certificate := (decode 4096 (inflate 175 0x18f731e75ee503da01755eee61c379d7be6c1558177bd1000c6e64761b8bc903cab227851e515441c1b70c01bd4956008b42e35cda1ac34f15f340b84c14f37a032f706c532e1400c2bc30635162b1aa280181348762461108d42e3f20858022e068a81a5a309042e4603b10c259670c4b401c5b1cb20c630641ac0068c456b5110c5a8317c600022d3d31ccc011c84cdec60685c58016af544c01ea604c4016291fc27b450c5510d251860e313f99cba2a068800c029eb5c93319856bd1fedd4f95ddebb)).1
private def s161 : State := .scan 316574325 622154624 89 2
private def z161 : Certificate := (decode 4096 (inflate 108 0x34323b0dc5e4b4150cf7dde3b143f9fb6cf0f6cf1af01e03f328f3cbaa5eac43bde1d4b98c1a3db2991ea5eb80fb7536c63c7a5bc3cd731fcf9b03a05df2237fc862e141d2e63068f42ed161558efbaf09a7a3010b8d0dec2ae37b753003fc305de1e1e72e8080b71853d0355dc6279e66b8036d6318f4df04)).1
private def s162 : State := .scan 316574325 622154624 61 2
private def z162 : Certificate := (decode 4096 (inflate 167 0xd8d1586e7f340cb8c324c3089c62b30b974540d0aba01a5a00ad47e54808701a15230018e0d6a604b80000a718007251857860c6a2c56354500302690ecf4be0f987617dee6367878f0f079b0d82ef03af35cc3679e0c018867ab8b0a855465b1385c8e1d0d9a9806037b0c915873a798289c9bb78a792b0c433d5c585429bcaa922b947b15eb8d8ebcc801d019b3c03c3c0fd730d8e8fba9e5c2e0f4b7878f170512a76b83afdbedd47cce2f62de797503037c3e107b1faec6365)).1
private def s163 : State := .scan 8097975 15887872 83 2
private def z163 : Certificate := (decode 4096 (inflate 113 0x1703df8878e581d78f740b8321f860b9e032f5d07dba98c6ecdefc43c72c0ebc7ba05c07bb6410b6df5d8c1ee80dbf9fb6cf0f6cf1b5c821f7e58d01b3c3cf03db1d1f75c6f6974bf3b1bf3280dbf9fb6cf0f0f70c615e3c03c78f4b7879ae6ad08b2bc18078f1e96f0f0f2eaa63300e9ed9d70c28f3db54b2833db58df42)).1
private def s164 : State := .scan 8097975 15887872 61 2
private def z164 : Certificate := (decode 4096 (inflate 150 0x2138ff1c5b354aadc3641498574e0d63b6c461def47c0209272d39f0a0fd730d8e8fba9e5c2e0f4b7878f170b9d78f01e0f1e1b740bbc0078781e3961e078787ae3cbbc0781e79b3e81272b8a68f840f3c0f1db6f0f3d2c0c80f00e8f03af1e2e171e5c783c783c309c62e1bddccf0c0780e9edbf9eeaf747ecde01ec2005c6c177dd4f6d581420b42f77335c678ccaf01e0367eb9bc0f0f7e32ef03c03f3283b4c20ac337dac5cf8c)).1
private def s165 : State := .scan 416009925 814975616 67 2
private def z165 : Certificate := (decode 4096 (inflate 123 0x6dfcf9b03a05cebce581f883d71b3cf03c03a7955075927dba86e64761b8bc948258678a4bd7a1f6ea6d82ef0f0f3b6de07e4006c0cd9e3d2cf80488e83f5d878301e3c607991d86b1ab90466e140d8d01b0e717ef3618cbf261b3f203c03a7b66f7e23d60886cd9e2b71e1ed00b2bcc680d9e1e781edbd4c619e5c1f00f40d58de0c46e77002ca01eb42)).1
private def s166 : State := .power 188325 361088 47 2 2
private def z166 : Certificate := (decode 4096 (inflate 118 0xd75633d837580c6e2683da01947ebba2ebe71ba7ac10ba0f774c68b5facc2e5c1e82b0e1ac086484f5435646807698219878308bddfa7599981a7dca94ed4011f0c47ac19aa277c1f42939d91f8586e7f9376f14f25618867a9bd0197c1d5c43d8af31bb3edb1d799003a033678078781fae61b1d1f753cb85c0f782c1d5ed77b98f44ab)).1
private def s167 : State := .scan 529004925 1033794944 59 2
private def z167 : Certificate := (decode 4096 (inflate 123 0x4c3f388f2576421e83ab84fdd849853d015a87dba987bf10f1cb03af1ee8170643f0c171b7a032f7c650783ce581d7878dba3cf1995e03cf56b7b53cce80dba300d8085d36085b2faec6e9e79b035cde079e1e2e7478f608574bbb98e860f610f2e01e4a3d942337c982874f66cf11b9dce8b2874f66cf01e8a2c1bd8407c00b2bcc6d9160de3d2cf2142)).1
private def s168 : State := .power 188325 361088 59 2 2
private def z168 : Certificate := (decode 4096 (inflate 117 0xc08648431cda1abd5edd40c4a395b8f0f684f9ac4aa251cadb1ea4b51f9da6b3b4f50d9959858c51f3a66e14300ffc305de1e1e76dbc0f3ce8a0aab75bdcc6c6c21e5c03ce581d787879b5608f9ac65f367807c1a3c7aa93b362bc7866f080173a3cf07aa93529ef063a1d3d9b3c0f604563030d9f90df958c2e75eba960de66baa06ab)).1
private def s169 : State := .power 188325 361088 61 1 2
private def z169 : Certificate := (decode 4096 (inflate 123 0x4a19f901e01d3d0bf3508edf299d9d801833d31a9b14618d86cfc80f00e9e3d531894f78062be614f40d99366f40566033dff567dfaf8053d035733dba9943a7b367807fe182ef1ed08ac677733c3c1ec21e5c03ce59ea98ae27b753060a5467b0584faec6775c8665019ba62f87e768c01ab8994c54d661e0f610f2ea8a330f190b22b186cf3d2de06ab)).1
private def s170 : State := .scan 188325 361088 67 3
private def z170 : Certificate := (decode 4096 (inflate 87 0x6278c3afbd67483065fd663367dd7219940baa86ba1f9d8c10e8d9851aea81b332e3c1e63737438fb1e02cc660f4cc3c1e534ac63679657b002b1ef2e3c1e635ef035587830f1752ac62e6ae262d0ac6601aa6ab198c5d8c7558c5df0031b319f00)).1
private def s171 : State := .scan 188325 361088 43 3
private def z171 : Certificate := (decode 4096 (inflate 141 0x317787a18188845866d59d28a8f3c88607991d86b183d615596defea8752e630660e8a0ab65f9db06000c606b8560c537a4af5d8ccf0f094f722b398fc76f72e884d2ab0b9e47cc0308530c0710860300d1586e7f340c1bd4a0f247aafdba9a7f2ad2edd53bce590b98c1982eaa1be329df9c5fbcd422f37d7706618021d4b98831eb042f17d773006512feab8330c7a552db567456303f958cb798fc3f0f)).1
private def s172 : State := .scan 6696272025 13199932928 97 2
private def z172 : Certificate := (decode 4096 (inflate 105 0x150834a3a39dfb60221deb24160eebca1e24d92d070f572cb450e0eb62fb7506187a9705eee66b82433b2a98c7ebb1801862e36787b6767e75ef9b0197b5328068530c3d1462650c0068530f3ce8ca1bc00c755330c7971e0623db20f41556061e3c5c121df33e84606781b82f59d27a0c1e5533e1f04)).1
private def s173 : State := .scan 7782153975 15284132864 73 2
private def z173 : Certificate := (decode 4096 (inflate 114 0x6192d070f57c80f54a0eb32fb751f18e083236615ec10b84ff981b01c10603f0c5847fcc1ae7479e07ae3cbfe23db20f5ad567bce0c3d18085c686fda558efba30d73781e7878b9f88f00c542b90435fc8010ea5cc60cc175415561beebc2b30b974c0c67a82acc0067479e07ae363af6045885cbb3ccc060186f0166b829b04)).1
private def s174 : State := .scan 180980325 347366656 61 3
private def z174 : Certificate := (decode 4096 (inflate 112 0xb819f901e01d3db37bf10f6d582216b15f9b8c3d0336ad09b385c1b3f203c03a787ae1755315e4f6ea3ea9128e07a86cc9b31a77002ca053cf75531d67fd55cb6bf371833e80584faec628c78b85cebcc681e86ab31bdcc71f8bf9a1e66efd91661e8a2c26b178d07a86ab880de02ac630f00c06a69650eb3b22ac3d5c)).1
private def s175 : State := .scan 180980325 347366656 47 3
private def z175 : Certificate := (decode 4096 (inflate 160 0x33a3c3003a9aa95a23a7c2bc95d9081e5ed9ca1e22dc1e75ee511060baa292f5c27dba83830326e30f4600186fc3164bebb8330c010ea5cc4f50595c629abdc31617cec60a3e1921df4d2391189c34c28dd14bd58a7ce3186018bf6e38e0c3795644781faee8b068f4b215218c87ac2ad37b75070686c72373b8170a3803bfaac1867a92b23b288ac2627d5b137ad6ab7de72395b8f4b3a76482baa9e6189472b71e033d6847ef94f23433b4c38f4b7a1aac6f69)).1
private def s176 : State := .scan 180980325 347366656 41 3
private def z176 : Certificate := (decode 4096 (inflate 121 0x1bcbbc3d516e0f3af728995b2445f47bba2d80e0f3a4768554bd58477bd12414b98c1a3c0c37e1a1d238319e02ac019e9587b6ac88ed853c3dd0106834ba930aa84fa191dadc8c1806ca981871b92b03711fcecaeb33e01d226060304d34655914224e57203fd761eab42bc18ff1c5b354aadc3641203d4915628b9032d0ac7bf74fd016abdcced5)).1
private def s177 : State := .scan 377846775 738808616 59 2
private def z177 : Certificate := (decode 4096 (inflate 132 0xbbe23c95dcf87a03075aa7dba9885486770f6251f2ff860bbf66780f6103cf03c76dbc3cc6c53ee71a7edfcfdb6787b678d780f01e7ab5abddedd4303ff0c171cb215218c83e1f0456e14f2e01e72c0ebc3c6dd1e781ee18acd77731d0d90cca036ebc869be08b9c28183d843cb8078f03187a98ab1866f080173c0d60dec2000df0f2caf31a0780aac1ae743aa95637433d8df42)).1
private def s178 : State := .scan 9665325 18866848 61 2
private def z178 : Certificate := (decode 4096 (inflate 126 0x7f88f4b21521df4d1bd2f5fafcec674f6cdefc43c72c0ebc7ba05c78c8215ceeeea50021d3b879d7e4cd778f00e9ed9bdf887878baa0ab25f9db2199406dfcfdb678f7a417f9c66af8c2b39fe6cfccaf1e01e3c7a5bc3da116d3ebbaa449bd015693dba994c032a6aa598783d843cb8078f1755319878c866502ea8a2ac619bc2591560d73af29a9b67965df40)).1
private def s179 : State := .power 224775 428792 43 1 2
private def z179 : Certificate := (decode 4096 (inflate 144 0x31e3b70b974c3f3888cd4ed6ab20d3c315b8f4b215219de18be5f5dc1a57f08a8606f05582fced350c540cf01564a0f4ad7554998cf0c1e1e2e74783c783c0f3c0f7971e0f1ee86aa21a610b8c462171f8ec27175eb1c59eb04939a53ff30c4718eaa559e7628d73af01e0367eb9bc0f0f7e32ef03c03f328078b831b0383b7b2860304ba21652b10f0a181eb8f2ff860bbf66780f6103cf0b24bd5887eebe954ab)).1
private def s180 : State := .power 224775 428792 47 2 2
private def z180 : Certificate := (decode 4096 (inflate 141 0xc3c3c0c60cacc2e5d10e6c155e2f6ea028cc30043a466fa1158ceee61c1abf371833e80584faee607b3d531987b6f0f2191d86e2f2549ae4899147936dfcef03045a171a1bd85561beec33e11584e8e08d5c2e6501b7f3f6d9e1e1ee19cafb58b85cebcc680d9e1e786120899ac33c1f995e3c03c787baf6805a4faec6ebc3c6433280dbd3156137b98d861e0f61321024c0c3367bb4958c2e756baa86ab)).1
private def s181 : State := .scan 224775 428792 59 3
private def z181 : Certificate := (decode 4096 (inflate 129 0x11884d199f3a70d6031310654e28b0a507954abb22b22d09a330ffaab61f75e2e74783f32bce01783ebb0f1ef2e3c1e594ac1bcb8f2b86678b9d1f00478f1bd14661819e78dba3e1e58181851f00330c5ce9e552b2c8ab18062620cae158cc7bcb8f5d50159b7878f3b49980d3b2b19878f1d12c5cc66bfac032ed752cc66de1eba958cf3318daa9e5533cf2eb3d335df00)).1
private def s182 : State := .scan 224775 428792 41 3
private def z182 : Certificate := (decode 4096 (inflate 133 0x7970a0501dc065660d09f803e1f2268affe678cff26ede29e4ac310cf53183d1497c1de9d94c0fd54ab53b753af87e4d2531c61800c29ea63929f30a330c7b3a48d63b9106f4515606cf2cc0c1ec21e5c03ce583e8499c280e3744880de98ab49f74783cc6bcd81ae6ace8ae277731d1f75c86653d436453cde1e3c3c3367b6f40d563747dd7219e561e0c6cf2a9987aea81b30fb00)).1
private def s183 : State := .scan 439119225 855462608 47 2
private def z183 : Certificate := (decode 4096 (inflate 123 0x1d0da1d87badb0930a7a99077ce50c6de079e1e2e741ce375a17afd08785030cd81ae6f03cf0f08701863a282bab6286c18021d4b988f6085a2faec6ebcc680d9e1e781ed8e8f1e1ea0aae17b751e3c1e635e6c0d73783d525a8fcec1863a1d3d9b3c03c78f5a02270a78678783d843cb8078f5a02c5f6b170a3c1f995ebaa02ab18185cebd2a9651f40)).1
private def s184 : State := .scan 10212075 19442332 47 3
private def z184 : Certificate := (decode 4096 (inflate 160 0x3c0c22181e64761adeb0ac57e763051986008748ccf5256b3dba986783f32bc78078f0f747d08d5f20cb9d1e0fccaf1e03d9d15c8eee6043a37171bd0d91b1466b986cfc80f604561e0180d4d2ca3c6f435631d0116884adeb3a3a7c98cf173a3c1f995e700bc1f5d818f7971e0f2ca56e633e005631878f14d2c66e28ab94078f7971e67956063de5eff133d2ac628f3d2b744b30031aa6aa618f57a552ca3c7ae367d91560d73aac6e9e5baa9561e3caf4b78c)).1
private def s185 : State := .scan 261225 496496 53 3
private def z185 : Certificate := (decode 4096 (inflate 115 0x418c7301bc0d7e7d6c42d8764558307a5bc6260629e78b9d1e0f1ebbe045603fce33301bc0d7e7d6ca78f7971e0f380fb7765de2e747c00ac1bcbaa9667879b54b78c4c00e16c3bfab00c375533caa5940c48c2bd80158c6cf3c3cd9f0f31b3cf14d433dd58dea69651819779e958f7552b1806f2b198f6de558f5d8de552c5dffc)).1
private def s186 : State := .scan 6075 11284 47 4
private def z186 : Certificate := (decode 4096 (inflate 52 0x18b818eadd12cc0d2c97032770f330c5cebc3cb9e28b033af0f769419e99ba255ca03d848023caa987aa61ebfc4c07958c146bb5d6375e955314d)).1
private def s187 : State := .scan 6075 11284 41 4
private def z187 : Certificate := (decode 4096 (inflate 114 0x1e7943bd55ed54c33c3d453d2dd54cf80158cc18781822d1095bd67474f9786366f81158310c63c0557d82ca3f2199406dfcef031b56845f4faec60674783f32bc78078f54355b8fbb358bc681f3a2b91fe7b743a7b36780f50d56a37b98d9e78dba1d3cf781aac1ae3678783d9e599e36e8f8015878336b19e86cc1f954ced5)).1
private def s188 : State := .scan 6075 11284 29 4
private def z188 : Certificate := (decode 4096 (inflate 178 0xf27f599e0c0c15e019e0c603a05c28c181bfd9008215c278503a327b6ab9c4c01a985802e00ca0a0c02e77d54a0eb64ddc84efa552b90ef731b7878477d2a9623f3b03e9a9bcb8c22a0603462675b18a3fe8d83fbbb2e3c37baa02ab41bdccafd2aa647e9e3c3f97a7d6cb7d54ac0c0cdaccf5d8c53d75630c0317edc71c186f2ac88f03f5dcf58738bf60677862b0dddcc30651221818319e0aab45e722d158d07a02ab8333caa6fa1158f3c418062620ca9c51614a0f2a9576458062766f2aaf61e56330fcb34d)).1
private def s189 : State := .scan 6075 11284 19 4
private def z189 : Certificate := (decode 4096 (inflate 165 0xf19b1d1ae15e4f98678305d47b042e21eb06301b01e11c1ba02260678b85793e619e0c03c3ce8a0ed1ca1e18e860606d806f859e03d5578539bc3c1ba018106067f0b227ac47e3d7f55a12e57c33aa960f67ad0210b8a3eb9812b1e4a2b20cd2dd980deed2ac497237baa86ab65bdcce838600daaa5c8c19806b7d50d591a023fbb4b13eb65329e33a787eaa60f7721753c3c5c283005898d399b980190d6044eae0385c787b3a843009f4794875f5da7af651ed541fccfa55)).1
private def s190 : State := .scan 43891875 87275188 277 3
private def z190 : Certificate := (decode 4096 (inflate 161 0x7837d141f337ace8ae0da38c22c1e0db0fbec307d08b4d7ac5f1e0c0601bc02bc8630d867830060f76c821682f588b078301806b806e83831e0df450f4bd5af3a79800c1e1e43186c3018057806784381e0d70a00df0f911a53eee8fb0d8e83831e0c0601ba01bc0c18185c2bc1867a5eb727e730e0741c18f060300dd00de060c0c2e15ebaad6acad9e0c0601ba01bc0c18185c2bd87c110706034f8f00d704587b42434f800de060c0df0f2b00c07535581b8108)).1
private def s191 : State := .scan 4900854375 9746961224 373 2
private def z191 : Certificate := (decode 4096 (inflate 97 0x30c7f8e2d9aa556e1b20a4c2ba706b1c78193b8049cb030ff1830335a24ce5326b1c274e068c42e6365e3629812e834668b1b9aea6592d9337a077daa21a671aaa21a610b8c728ceaabecc01937306d68b7c60a1e5eb0ff6d68b7cd1c0209c20c01a600c30baa06ab99ca2d308)).1
private def s192 : State := .scan 4900854375 9746961224 313 2
private def z192 : Certificate := (decode 4096 (inflate 112 0x85cba0d19a2c6e6ba9964b64d5d8bddfa7599981a7dca94ed400c037c224eb9c883273f59575e53dc8ace63f1dbdcba2134aac2e791f300c214c33d4be48b017e721d899c5be3554434c217188c42e3f1d84e2ebd638b4fbdebd87c124e5973d62aa00b7ffe61460344279118341a5d49855427d0c60a35d503922c5eb42)).1
private def s193 : State := .scan 4900854375 9746961224 271 2
private def z193 : Certificate := (decode 4096 (inflate 125 0x1c58542aa32d89c2e470e86cd4c17184d050733184f80121d500cf52f922f00f4f8343641498574e0d63b6c461def40302260ce64dc60189c5e66cc3b4c8a4e5c7bd62955b86c82930ae9c1ac76d88c3bde806044c19cc9b8c03138bccd9bd1497c91583ba7830012e834668b1b9aea6592d935762f77e9d6666069f72a53b50047f06d58449cca5f7730cfb3a)).1
private def s194 : State := .scan 5382905625 10690215536 283 2
private def z194 : Certificate := (decode 4096 (inflate 77 0x60cefdb0110ef41a33458dcd7539e97c1d617c8e7ebe335a24cc66d5a0420ad09e4ddbc53c95860f54383ac18177d65bfff76633d61060d2ddbc53c6f4525f6d8c42461a4f6411010ec4c35eb402c0c3fc6f2a95ab922)).1
private def s195 : State := .scan 5382905625 10690215536 223 2
private def z195 : Certificate := (decode 4096 (inflate 89 0x129f14f25618867ab8b0a855465b1385c8e1d0d9a982e30930a7a5f245702e9e63837831fe38b66a955b86c82930ae9c1ac71e065a299245e93f390a9351bf5f19ad1267299358e12181baaa48af11d3c1966d5f22efe1ab1836b45be68e4e84c8835eb42)).1
private def s196 : State := .scan 5864956875 11633469848 223 2
private def z196 : Certificate := (decode 4096 (inflate 75 0x45755faf8cd68933e6cbe0ebc07bde2f0ae7ed3adacb7ffe21cdb0c1e3f1301fbbdb1b7ac20c1b4eb6b2620ca9c065eac18032cdabcab3cabf4b160e736d9dd090c0ceb0c0cf4c58300060146e8956007a95ab922)).1
private def s197 : State := .scan 5864956875 11633469848 163 2
private def z197 : Certificate := (decode 4096 (inflate 104 0xb1d2ab70d9052615d38358edb11877bd00c08983399371806271c38cd15ab3a8449cac2da3bc5c113bb78a792b0c433d5c58542aa32d89c2e470e86cd4c3a282c91d7d94047fdb899c5be3554434c217188c42e3f1d84b7a07245704e9e639c8c377edc4ce2df1aaa21a610bcf4be0ecceca05eb42)).1
private def s198 : State := .scan 7793161875 15406487096 127 2
private def z198 : Certificate := (decode 4096 (inflate 90 0x6151da75b596fffcc28c06884ee45082c81f0ac7f38c39d7b947473bf61bd0e0ef1ca030c7b2dcf3f692000a35d51483add3edd41c5711e4aee7c0d5c841ac7ebba40322f62de796d0aafbc803006d0ec0f5615871665381bd3181570c5fd560c30a3e0122)).1
private def s199 : State := .scan 80341875 157209052 107 3
private def z199 : Certificate := (decode 4096 (inflate 82 0x236074342c6e8f3d5319ae007c19806f1ece93003fc305c61e9ac877d348e0ded6b09ac877d346f41557209c6e80f52567ee35cd80ac032ed75549560146ba958c7f38022d0bf3408b10618a3e1e86a9c0561cafe160c769303d57b42)).1
private def s200 : State := .scan 80341875 157209052 101 3
private def z200 : Certificate := (decode 4096 (inflate 88 0x3c18c18074342c6e8f1ed08cc336f1e2b71faee7f9376d203f8c564de158fe718a321b8bc9682f33661da6105867bba63c1e75ee51d1065361094a3cb63db2dcf3e22cf8415a9c18dd6865968b0c7f179200a7aa4ac88cd99f0f30019ea6f87c88ced5)).1
private def s201 : State := .scan 80341875 157209052 73 3
private def z201 : Certificate := (decode 4096 (inflate 151 0x185ce8f3c0f21d0b91c3a1b35305c6134141ccc613e0048755568848e6ac0865c000de80c1e48ae68dc819398fc76f72e884d2ab0b9e47cc0308530c0710860300d1586e7f340cb8c324c308980f7fc69397407475fce8f7f23c3c2380f83300de1e1e7360ad2d8a0d8678318300e86858df8818a6c10ddf26033c31a9964b64d5d8bddfa7599981a7dca94ed4011f0c47ac19aa277fde868300e91cdb5c1e48ac00dcb08007ec3cb365)).1
private def s202 : State := .scan 80341875 157209052 67 3
private def z202 : Certificate := (decode 4096 (inflate 123 0x1d0ebc3c6dd060685cf23e601842986038843018068ac373f9a065c619261831e0b2455888fedd40302150aa8cb6270b91c3a1b35305c6134141ccc613e0048755568848e6ade81c1e48ae20dcb5218b7c6aa8869842e311885c7e3b09c5d7ac7169f7bd071084d2a723085c686f0183c91b4bf6ea01fb862b30eb0c6858df89093783e84601faec6ed5)).1
private def s203 : State := .scan 4725894375 9409231832 507 2
private def z203 : Certificate := (decode 4096 (inflate 99 0x1a4b2c96c9abb17bbf4eb333030f681082b0000d1885c7e3b09c5d7ac7160307a290756002bba79662235069a4a90f1483c7e5480aec5eefd3acd4d552f56002bb17bbf4eb23d2ac89011301c426955859ea0aac01c2e470e0373698ab8addfa6f59d15b531519da4ac031eaf4ab08)).1
private def s204 : State := .scan 4725894375 9409231832 421 2
private def z204 : Certificate := (decode 4096 (inflate 127 0x1aa8869842e311885c7e3b09c5d7ac7169f7bd071084b7a07245585ae403ab1836b45be49abba79662235069a4a900c08f98262063d50e48b837e722d15184ce5326b1c274e068c42ed40c86c4c31760c48e0c378a491590a0c433d5c58542aa32d89c2e470e86cd4c1710c0ced327e10600d3085c62310b8fc76138baf58e2d3e018051e5591420ac180c19f1904)).1
private def s205 : State := .scan 4725894375 9409231832 313 2
private def z205 : Certificate := (decode 4096 (inflate 128 0x8843018068ac36421eb0aad3c7f6ea18013c8f980610a6180e210c0601a2b0d635961057323fd772086cd4c17184d050733184f801219dcea1057023fd77158541a4d5d8bddfa7599981a7dca94ed400c033c065f075b21e9e0c96c9abb17bbf4eb333034fb9529daf7f19228417d07479e42b532c96c9abb17bbf4eb333034fb9529da87a032455a7ae4180c0369b22)).1
private def s206 : State := .scan 5492255625 10894900016 223 2
private def z206 : Certificate := (decode 4096 (inflate 81 0x12ef77b71338b7c6aa886035a1552f83ba3b312b801a17c3d5f22efe101d4ec3075ab7dba808981ba39dfb6022018a6c20b1eef6c6ecb22e16a215e060a1e032f585f239bd63c1561268561ea74c58302ee378a300186f2a95ab922)).1
private def s207 : State := .scan 5492255625 10894900016 163 2
private def z207 : Certificate := (decode 4096 (inflate 103 0x181875b86c82930ae9c1ac76d88c3bde806044c19cc9b8c03138e1d7c003060300cf0583c9160ef7b99d1f30c7f8e2d9aa556e1b20a4c2ba706b1db6230ef7a3e01049395c7347985579177f0d58c1b5a2df24d5dd3cb062817540e48ab125cb5393db743eb2aebca7b9150019e48fceca05eb42)).1
private def s208 : State := .scan 7791339375 15351904568 73 2
private def z208 : Certificate := (decode 4096 (inflate 124 0xc52a7230e0ea28c00c5770195983427e115ef0023348fdc540c06cf41e48bd73d3f6e81406f3cba8857818287a65f4ab4f7f0bfe663df4d2391189faf2706061be05085e51c303d2ab328ede83798aa5649e1672f7e21e1e1f9c44660cc0fe489a147a5e8e1e90a3e903d01599e07863cbc1a3d0b3d549828f1e06370dea1ac21d386f451570619b6ed322)).1
private def s209 : State := .scan 8557700625 16837572752 73 2
private def z209 : Certificate := (decode 4096 (inflate 122 0x22776f14f25618867ab8b0a855465b1385c8e1d0d9a9bf0d2732a7ddd9786d4d54b82fb75301971b1d790dc5e4b4150a9c525eae13e7263068f7f5761f6ea618ddb6787b6767e75ec678c913228e03d781866d58116c1eee66b83f30960a7a86d0ca18019cb03af0f1b741f56c905580623c1e8a33018061bc059ae078f10315c3031d0d64583dacb04)).1
private def s210 : State := .scan 127726875 247611364 83 3
private def z210 : Certificate := (decode 4096 (inflate 111 0x30010cb743a70deed2ac36f730f5e196e870186fda562bdbbd79618744ab1ece8ac6001c33e11584b053d0555b2def0e867c22a181bd49560c9b831ea5b6ac08cd2c8d77e70dea62cc32ef1e01d3c3d70baa06ab8856dbd0366b82375c3300ed8808e56dbd035646b7e9898f7fb066787b0aa5633aa956063d2cf2102)).1
private def s211 : State := .scan 127726875 247611364 71 3
private def z211 : Certificate := (decode 4096 (inflate 140 0xf4d65d30fcc44c2ea82b9329198ac2627d5018f70c5e07bba56039c5f8628fa170a42030f2a962ef87c1130c74059c199e559676280874e2a07aa1ab58fdd030dd06de1e6b98ebc86e2f247afbb069f288ac2626187ad00b00ff99bff0c17787878f1704877cc0b2c10b6df5dd66172e8873698b35f9d8de00865b8c29ea9330029ed9bdf88781bd323c0146baa02cc060f4aa9b60b8cf76482ab0f34d)).1
private def s212 : State := .scan 127726875 247611364 47 3
private def z212 : Certificate := (decode 4096 (inflate 155 0x35c28c1807831116f5d4c0c15e4b3cc556d51e2207552b03d0197ab45edd4c4b81e0d70a30600386d34bc6f7730e1b0cb3832366fa01cc7ebb01ce375597ad00ba4f7730227d5b137aa4d2ca53831ba1ec08c1280037a02b06307a292f588fcec60633c21c0f9f830c2ea80b0f2983004323b0dc59857b043f0fd777a3045b8353a94d227d5019ea98ac96c7818617540d5748061851ba2558053cde8a4bd683f3b1bcf2f7753029e3367b553f0f)).1
private def s213 : State := .power 151875 284284 29 2 3
private def z213 : Certificate := (decode 4096 (inflate 148 0x31b3cf06060a7836c7552b01edd40378f4ab061e9bd437db7530f789305792d1ba3c1ae01800181b88f8f6847a17d61df8c8216d5eee61dd4c0c15e019e0c603a05c2bdc32628ede1e72c0e8c18556173c8f980610a6180e210c0601a2b0dcfe6819718649861138c56617e6804224e5c71d1e13a703462176a064362618bb0624748604c6200392fe76966c481a60609ab024d0e3d5ae0f245b81e9e7e81aac76f733da5eebb)).1
private def s214 : State := .scan 174200625 345689344 277 2
private def z214 : Certificate := (decode 4096 (inflate 112 0x67a581901e01d1e075e3c5c2e3b7ffc0dfd83ac0c030dddb612615efd0c6074066cf00f0f03f5cc363a0e0df1ae420b000aff5a1463b4c10cc00679e5c175cca3c1f2c851851f222c0c18109c18f67459463c03c3c0f6dd0e83bb37ad6c096435bd035630030f0c207a5a6fa0158181edba0506067ace906de3c0cf1904)).1
private def s215 : State := .scan 174200625 345689344 239 2
private def z215 : Certificate := (decode 4096 (inflate 102 0x22f93db74315219dc3e10c8c88c51fb37807b080171b05df753c3c5ce8fc4ce2df1aaa21a2033b4c8a107c0fbb98128e8e77ed8088062ff7d205c8c018977bbdb1ba9c060eac604bbdded8dd361066966d3adac98833b1f431878f6c1700f31a0363a0dbc787876e2d10ef032d14c83b1dab02)).1
private def s216 : State := .scan 174200625 345689344 193 2
private def z216 : Certificate := (decode 4096 (inflate 126 0xdb743a783c03a5c5b354aadc3641498574e0d63b6c461def4031ed72459b3f397ef8cd68933e6c525ead59ec57803078781fae61b1d1f753cb80c1819ad1267299358e13a7034621731e049ce09f774d3203c03a3c0ebc78b85c7971e0f3ff30a301a213c88c181968922ac51720051bf58e88d44606f87c20b447c29e2c544e4ddbc53b80420ae61a3b1dab3a)).1
private def s217 : State := .scan 174200625 345689344 163 2
private def z217 : Certificate := (decode 4096 (inflate 109 0x11885da8190d89862ec1891d2181318800e4bf9da59b1206981826ac09343a971e8adf257709ebd675ad3a23eb13b720ffe7308580c7b3a2bb768f348e01a213c18a1fb4ab435c8c730a301a213c88c1a0d2ea4c2aa13e86476b7230601b2a6061c6e4ac0dc30ed30893961af58acf8e2d9aa546eb92250e446f6c)).1
private def s218 : State := .scan 174200625 345689344 151 2
private def z218 : Certificate := (decode 4096 (inflate 111 0xc33f9a065c619261844e315985cba2a06855d00d2d0056a3f2a404380d0a91800c706b53025c0000538c003928c2bc30635162b1aa280181348762461108d5fe499857996e50b305c6134141ccc613e0048755568848e6ac0865c3bf38935ba6d13e5000311f307ee695d064f6350b95861828f2ac235a6527bed634d)).1
private def s219 : State := .scan 7914358125 15674282624 163 2
private def z219 : Certificate := (decode 4096 (inflate 85 0x12ef77b71338b7c6aa886880ced3228416c0f5889deabb9fe4ddb480146baa0b07578df3830f25773fc9980de997d6ad3ec774bdca3a39d93470678c841821b1dd87b9878c91160c706d8582643dc315b0519f6400ac030c59160c36aaf61f22)).1
private def s220 : State := .scan 202449375 400271872 173 2
private def z220 : Certificate := (decode 4096 (inflate 100 0xfce23c95db9c5c6769841f47ebbb8eeb43b0b001acbf43181d78f740b8321f860b8d8e8f3c66c1e03c67d26dcebdca220c797acc32ef01b033678f4b1f88f173af2cb043071fa818fe748de006066cf1e963a3c7b402b0053db7f38f6048383300df0f333c3076933019ea986796dab04)).1
private def s221 : State := .scan 202449375 400271872 137 2
private def z221 : Certificate := (decode 4096 (inflate 110 0x19b0f77b7133898d4fb50757adfbaf0e75ee51d1cefdb00f5a04211547630780e9edbf9eeaf747ecde01ec2005c6c177dd4f0f36ac0a105725d60cebc0780d9fae6f03c3df8cbbc0f00fcca01e2e0c6e7afa05a78c5dfb33c07b081e781e3b6de1e7a581901e01d1fd8842728f15c4792bb9f03572106b1faec63c0)).1
private def s222 : State := .scan 202449375 400271872 103 2
private def z222 : Certificate := (decode 4096 (inflate 140 0x1e182155196c4e1723874366a60b8c268283998c27c0090eaaad1091cd5810cb877e7126909eb30c20fbde1d1b9aea6592d935762f77e9d6666069f6fe45082b1b68ede848c3c53c9586219eae2c2a155196c4e1723874366a617553248af79ec500f3679e078074f3cd8078786103c1e1e6b986cf0781fcef173a0eac60da8303d0197c1d620fce182a3b4eb6b2dfff985180c069dc8a10700ffccfb02)).1
private def s223 : State := .scan 10400248125 20532127616 97 2
private def z223 : Certificate := (decode 4096 (inflate 108 0xc5fbe335a24ce5326b1c274e068c42ed40c86c4c3176b241648b667bdcce8ccefdb0110ef41a33458dcd7532c96b79552455aa2e5840045ec5bcf2ea2151acf5f40bb171b781e1898c1a3db2dcf3c6f14fbac69f30fce23c8c147c02448089f56c5bc8c59609c29318f65321ed00ac0386d173cac88bdab922)).1
private def s224 : State := .scan 13225123125 26044962944 73 2
private def z224 : Certificate := (decode 4096 (inflate 102 0x1830d381a310bb50321b130c5d83123a4302631001c97f3b4b36240d30300306067a641e48af60dc878f17018f65b9e7ed3ac3781c1d7e9f6ea7a5dd5b16f3ca188d9bcab082b94f0ade1ea60061e781eefdb89a033cd226051de61e780621313919be74589818c1f024044e76552b061eb22)).1
private def s225 : State := .scan 16388983125 32212788608 67 2
private def z225 : Certificate := (decode 4096 (inflate 111 0x43461e29e4ac310cf5716150aa8cb6270b91c3a1b35305c612615ec8a4e702fbb99e18977bbdb899c5be3554430f645082ba068e7970be13edd4c0607ae398c1a3db2dcd3644d0a3c2c6f0168650c7f860bbe590a90efa68de97afd7e76880c51f002eb7d7637400c3470035fc9801971b7807af1ed013db319b6f1904)).1
private def s226 : State := .scan 287195625 564019456 83 2
private def z226 : Certificate := (decode 4096 (inflate 108 0x8b7079d7b94441806783ab84fdd835fb71c7858c7452f5f07dba98c2079e07b63a3eebe96f1ed80f0b2c117b5861b3e717edc3006f6b579bdba9b606dfcfdb6787b678d7857208571bbbaa00f1e0623d2c8548677862f97d76374300d8738bf79a0859400cd8fe7edb7a06ac9c31e28b3018051ba2599e07b04)).1
private def s227 : State := .scan 315444375 618601984 71 2
private def z227 : Certificate := (decode 4096 (inflate 121 0xc86e2f25a0e1cee01085651dbc78e581d78f740b8321f860b8d8e8f3c66c1e1e83ab84ef731b0c3cf00c5fb71c77ac88e03f5dc2b6ebc03603835c82169bebb183dd78f00f1e3d2de1e6b98ebca6c10cbf218a79e6c03cb82dd0e3d41556374f3cd81ae6f03cf0f173a3fa41b67805c283a5e8e849b618021d2333d0d660033a3cf76943ab19f04)).1
private def s228 : State := .scan 4708125 9097088 73 3
private def z228 : Certificate := (decode 4096 (inflate 133 0xf0f0601ff88f4b215210c7f208586faec60675e3c03c7878a018dcc67e19cb8507e6578f00f1e3d2de1ed08c2bcc680d87386f53167901e01d3c3d70baa06ab06b9d00308eff5667830030678c4c03e80561e0c2212bfeb30198d79b00f2e781aae20cf2a965198d03c05561e66bbe1e594180f32bc785fd56067aa619e7973aa957bf4c1e0de3d77954ccf759b54b06f3d335df02)).1
private def s229 : State := .scan 4708125 9097088 61 3
private def z229 : Certificate := (decode 4096 (inflate 183 0x1d0cf08748297318337a98b00fb750d5b8f4b06067a93da9e63064e6dc6f81158303143d855631700f31a0363a0dbc787876d9e1e0f1e0f1b37ba3eeb901e00e3735d4cb07b273487ddcc3834a3a39dfb60221de83063f9c62baef0a78c87e182e363a3cf19b07805cebc78078781edba1f8878783cd9f42841795eee63abf188f0fab0628d704c60d1ed96e6126780fdd234f78432433b87a770b25184773cab35f740d8d79b035cde01c24c2bd821c7e55ff643ccc336f1e01ff88f07a98ac86534b2bc1e99800de6f5499b4d)).1
private def s230 : State := .scan 4708125 9097088 41 3
private def z230 : Certificate := (decode 4096 (inflate 189 0x75e63400c088c1a0d2ea4c2aa13e86476b7230601b2a6061c6e4ac0dc47f3b2baccf807481ef1a4e5b7be158fe78d003ed808877a0d19a2c6e6ba9964b64cc78a491edd941e4f6dd0facabaf29ee45672de922fc1ef7313faa4b45f9d8de3c1e7e76966c481a60609ab024d0ea5c7a2b7c95dc27b0b94d38c10c8e8627c00c1c36890b600025b7c8fcfe672e0047aae00604a7994a01d4e49985e25e9e608ed6e460c03654de55913847eee671fe00a9c2b3eea1fb495c8ff33cb9dbeaa7ef747ae30600060c08fc3a7adeb0ab0eb720faa99b5c)).1
private def s231 : State := .scan 4524508125 8751398656 61 3
private def z231 : Certificate := (decode 4096 (inflate 130 0x61e3c31861a819b5680e8c887a1206c07079d23b24bd5e877bd051806c0704191b30af6445c07bba56039c5fbcd402b06222c36aa7ad6ac0cb8c3006d0ec2c13207c3fe88bac7aa196e874e2a07ab0ab4dedd43062b71e9674c1f862bb5ddd2b01ce1bd146187a0aac78a0e0d0d60432dd0e1ec10ae977730e1ac0865b8df422b60c01685bd4a634586b3caa567a96dab02)).1
private def s232 : State := .scan 9446169375 18613210616 73 2
private def z232 : Certificate := (decode 4096 (inflate 111 0x41a8bd5c9e771d29898021c069656e3de3604c87b429396c1747d730181bcf2ea215e0c7bd681082baaf0ac6b3f3af728e8e764cc6b2c20b6cf7733cf0336b24f0a0030bbc3c3c7818243be9a47222cf804896147919bcaa5621e14061e558dd06c61e4323b0d6301ea4ac84c4faa7aa1ab25b1ea9c51570619b6ed322)).1
private def s233 : State := .scan 241633125 475322848 97 2
private def z233 : Certificate := (decode 4096 (inflate 119 0x7879db6f03f20036066cf1e963f11e2e75e596445b47bb987af9c6eb432d1bc525ed4ca1bc3ddb6787b678d780f01f99479e0796497abd0ef78b81b01c1e7062c92f5907dba9b619e303cc8ec3716615ec89014760065c6de079e1e2e7e23c3087b6ac10b10b974c0c60146baaa4b3bbc262768a1accf12d33c055631e21e2b860cbaa99f04)).1
private def s234 : State := .scan 241633125 475322848 67 2
private def z234 : Certificate := (decode 4096 (inflate 140 0x78a32f72e884d2ab0b9e47cc0308530c0710860300d1586e7f340cb8c324c3089c62b30b974540d0aba5ff30af30dc8316e9575e53dc8ace63f1dbdcba2134aac2e791f300c214c301c42180c0307a0f24612fdba9b6303f5cc363a3eea7970b83d2de1e3c5c2e75e3c0780c94c9ac709d381a310bb50300c37a64915e93a7bc379e5d442bc18f0307aa57d7aec50618dd68761ee60baa037d3cec50f6c)).1
private def s235 : State := .scan 12413199375 24381901544 67 2
private def z235 : Certificate := (decode 4096 (inflate 115 0x677ed808877a0d19a2c6e6ba9964b5828780c915c63d8b8eaf7b947473bf6c0440307aa941d5ed77b98e3f219dc00bc4ff9c2e630667c08b88ff983396075e1e1e713ead89bd6b55bef3830f4429867aa1acd7e763181d3db37bf134f1518a1ed6d6a7f7e71a39d18fe4de000c3d037a1b30029ed9bdd1e06e0185d6317783e0104)).1
private def s236 : State := .scan 15784824375 30928393496 61 2
private def z236 : Certificate := (decode 4096 (inflate 113 0x1eea6abf5f11ee1a10655faec0dc1e75ee51d19fd92fa69a7cd64319feaace3b1461ed8e8f1e06371c7858c7452f5f07dba8f0043a9731063d680565bfcc1830886060c6fa1174bebb180cdbd8400b9d1e781eb8f4704304afe00146baa86ab18a79e6c0d73781e7b6ace8b030604318c3d811657800875fd5630033d9eb04)).1
private def s237 : State := .power 5619375 10802792 61 1 2
private def z237 : Certificate := (decode 4096 (inflate 125 0x10ea5cc60d1e3d41558ef6ea1b06008752e63066f76964bf3b4d4312bcf30e1ac3b496dab022b18d82e7479e07ae3cbfe182ef1eb85d5615aafcec19700f396075e4262618a6c116b853c33cf2e01e72c0ebc3c6dd7bd24bbb98f12cde1002e7479e0f54c55b4fba0c1e635e6c03cb9e86ab1866f0803c615836cf3cb8744ab1ba7b36aa58378f4b33cbaa86ab)).1
private def s238 : State := .scan 5619375 10802792 67 3
private def z238 : Certificate := (decode 4096 (inflate 110 0x6c31e635e6c0d73781e187ad08ddf26f07b0879700f396075ebaaa4cca7bc18e874f66cf00f3d50d66060f610f2e78a2b186cfc859160de66bbcdf022b0618e874f66cf00ffc35680c97dac5c1298e30c1f022b1827e3780aac60336f3d4b2ef8126d8e861e0f31af3b6260619ba69650f1463a181e595e958c78c)).1
private def s239 : State := .scan 5619375 10802792 47 3
private def z239 : Certificate := (decode 4096 (inflate 149 0x1f88b42e3f1d84e2ebd638b4fbde838842695391870751460062bb80cacc1a13f08ad2fcd0f914224e5921d1c3ed52b2bd763171bbdaa660619d3d068f6cb73cf18a1e0ebf0fb750618f4b7aea608ec3716615ec890147adc7a59d33d5495e6f6ea6242cf0f3c0f6c741c1b034d8215daeee63a0c194488446a27aa92ade7ddefd7eb20c30baa98ac6033f203c03a7bfab0a201aca98679e5c17f5843ad26678bb1bd4c558cde35c)).1
private def s240 : State := .scan 10977980625 21552138608 67 2
private def z240 : Certificate := (decode 4096 (inflate 124 0x8cf473bf6c0443bd068cd17134d914212191033dc378591dd2f728e8e77edcd81c1d58977b98d81318347818636ace8b28ff98300d8085f9a805621e14060ffc305de1e1e3c5c1218c80f19042f37d7600187a300f5a015c6ff337805ce8f3c0f5c7978347ac90555baf38c30043a97317ad08ccf0acc2e5c1ea6330029ed9e3628b00c31d54ab183d8df86)).1
private def s241 : State := .scan 255301875 489821332 61 3
private def z241 : Certificate := (decode 4096 (inflate 106 0x1829ec21e5c03ce581d787b6ad08ddf28dd1221116f549663f3b18c783cc6bcd81ae6f3d6806af91e2676760baa06b30045fcd002ca053cf75533ffaab034b01967604ee747cf931b5cc367e40780fa0345f6b1704a58d5c33001bcaa66baa02b09ac5c629e81aac0d68552cc30f00c53530f3b22ac3d5c)).1
private def s242 : State := .scan 255301875 489821332 47 3
private def z242 : Certificate := (decode 4096 (inflate 144 0x33a3c311da6a832206b3f3af637ed2dd3edd437323b0dc5e48028ffa18eb10eb3432dc6147f492eee61c35810c908639b4c558326e0c7a96ed30445fcc30f14369e2b888cc19806f87c10be8f77303d180e0d16a76b5601dee614377e717ec0d3608576bbba6345af8053d0361c35815c33d31572888607991d86b1bd90f82276b1830043a9731a9c15e54f3045e35df9c37aa4bb1f9da6b839d9550cf7a1aac6f69)).1
private def s243 : State := .scan 14426150625 28231675472 51 2
private def z243 : Certificate := (decode 4096 (inflate 116 0x781828c378a2d4bedd4dc7b65b9e7ed3d900841699eee60a3cf0f173a3e71bad08187a559115d87580c47a590a90c641f86380fd763147fe182ef0f0f1e2e090ef99f0f82165bebb0f435810cb74387b042ba5fe60cb3b0219210c0dea4ab79f740d843cb8079cb0f50d579a877f56619778f00e9ecf2b2180cae16578036a958df04)).1
private def s244 : State := .scan 6530625 12508496 61 3
private def z244 : Certificate := (decode 4096 (inflate 111 0x62bf371868e805c4faef994aaf87a86ae47b75060cb4451661e78b85cebcc680d9e1ea62b09edd436dd0e9ecd9e03d4356a3dba9bcb8f0798d79b05d543561e0c6c3679ef1898183cdaa5637c3cac3c1ba3eeb90ccd0d6678dba1d3cf781b1d0c3d752cc3d5c2c18c3c78783cf18561e0f4cd4d333c5c29e59d919f00)).1
private def s245 : State := .scan 6530625 12508496 53 3
private def z245 : Certificate := (decode 4096 (inflate 162 0x1f3ed7ce3743dc31d07ebb18af396075e1e1e713ea80c076c821bfe4186f1e01ff860bbc3c3c781818d4d82256b063064dc61e88530c7b042e17d76314f610f2e01e72c0ebc3d5496e3f3b0f00d109583066d59d158c00cb3b05d514563019f901e954ac0cf315530cf3db54cf4c55ca036cf3cb8079cb03af0f03067c10ae1777305783cc6bcd81ae6f0f6805753bba3f178d77c7b4064e1432e361b3f203c03af6745763bb98e80a54673cccacd34cc1e81ab1be55)).1
private def s246 : State := .scan 335491875 641628988 53 3
private def z246 : Certificate := (decode 4096 (inflate 116 0x63a30c60cacc2e5d3031d920acaa7c4257f000a35d54c55acdee61434cecec00c19e98ac27b7507061eaf674594052abf590618dab403d7ca6b178d01e86ab31bdf6b338d0de06ab035a202ab970636e874f66cf6d5811783ebb9642a2fe681158c61e3c3c337652c3c27666ec182fd5c2ca335cde80e5e9a56acd916eac630f4b78c)).1
private def s247 : State := .scan 151875 284284 53 4
private def z247 : Certificate := (decode 4096 (inflate 75 0x5c0308746e2fc02f07d77159e37a28ab998c744b780b30c0cf3c3cf2f14898329a59461e5ceaa5587a0313033d4ac631e9bcaa8f3d33744ab94018f797552ac0cf54c33cb769418f5d4de553307a59479e9594d)).1
private def s248 : State := .scan 151875 284284 37 4
private def z248 : Certificate := (decode 4096 (inflate 140 0x33ac1829e80acc66de3e1fd5603eebdd018f9e8322f620031a911d8d80e970d8c0003154897166796865461a0c9c46213fba2c339860187ee4123ac8300063928c2e78af841a68c0b101a2b0aa8802b90493eb53c2fa383dea767dad9fcaa679e3d3068cd163735d4cb25b26aec5eefd3acccc0d3ee54a76a008f8623c0c30e8a0f24561ae9ebf552b4be764fb5532ec663c1fcb317b54b2e17d2cc3f00)).1
private def s249 : State := .scan 151875 284284 23 4
private def z249 : Certificate := (decode 4096 (inflate 166 0x3cf030378783741832d1436cf75e2e06f1e98b943786d806f859e2c40cb8cee74565d3fd775792b023e6098cb252c09180fab93ce860df2284174a747968f5fb0f8218c7ebb0bd7167f34fb35c6c6edc581ae01bc48780fab9e5d56b5c87dba9e1ba19e11c07dea3b1907c3cae01a3e82a0f59d33a8e06ea464f54c5a37dba868301b432df3410b22f7747f1792a49ea0aab85803240147ce8ac0031c19806781cad8eadd141d5ecf6ea7aeafe8a2b32fb37dd70fff23f2a98f69)).1
private def s250 : State := .scan 2008546875 3931434052 103 3
private def z250 : Certificate := (decode 4096 (inflate 139 0x326fb0b00f684aea3ca241be9a4722313869851aeab5aed3edd40a0239c7ea060df222b8ceb1288ae23c9130c0dd552f5d27dba86834371792a49eac2b00c623c8cf82162c7740c7f560038637a02c39dc3e45449048f991d86e2f240f91182191d86e2f247ab0ac34f15c4464f5058b5177cde8a2ae4018a6af6090e91d660d1e061be745883606cbc260a79bd1455803a61e8a45aff1e6a96dab42)).1
private def s251 : State := .scan 2008546875 3931434052 67 3
private def z251 : Certificate := (decode 4096 (inflate 126 0x28d71b1d0c0c0db00df0b3c07aaaf00c0ced322390fd763c37c19806f0f0f214de019e0c603603c2bcc146ba95a03a7c19eb082db7d761e3c0c01ae1460c000c0b4405f9d94358373cf18a1fb4ab4ad3e4b92d0542b904322fd7603d96e79fe687c10fe3f5dd201917b16f304deb5ac03188f23053ddaa800233068f3567480c1c36d1145847062ebb25f41bc0)).1
private def s252 : State := .scan 3193171875 6192186364 67 3
private def z252 : Certificate := (decode 4096 (inflate 116 0x31ef2e0c037079d7b9474418375541d5ca77b9850d3590efa691c88c4e1a615ec3e445d47bba56039c5fb70c01bd85577a3045bb0608637a02c033aa9bd2f67861e1260c5fb71c7858ced322360fd77f08ac2627d5b130e770fe900eb11c007a3000c37d090d0b18baf7f0447c1a5937187a06f4c584701f0f2b062340f8016dab02)).1
private def s253 : State := .scan 3193171875 6192186364 37 3
private def z253 : Certificate := (decode 4096 (inflate 106 0xf0dee56796cdf6ea786e86858df890937805783140b80f063834bac8c8eca02261e5541d5aef6ea7aeacf3c3cffcc6f2ea06061d14bd5a377bcdcc1e4aee7c0c7a83b272983004ba61f9c47934700911c87ebbbd1822dc1060f60860864761ac6f6500ad1885c6b9b035642982ea59da6445703bb98f6c)).1
private def s254 : State := .scan 4355015625 8644889344 271 2
private def z254 : Certificate := (decode 4096 (inflate 81 0x136d442bc18ff1c5b354a3d5ae0eb00c47f3bf6c0443bd068cd16c90583b0c00c0aff5b596fffdd98d68a65f64a0c9bc2bc18f9f48cc76cfa4279376d27b201f40c4e7c18f036fe0860d2dd980deed5b63168552ac00cf2a9bcab22)).1
private def s255 : State := .scan 4355015625 8644889344 193 2
private def z255 : Certificate := (decode 4096 (inflate 101 0x1159e4ac310cf5716150aa8cb6270b91c3a1b35305c6134141ccc613e0048677089395cab4788f22efe1ab1836b45be49abba79662235069a3050fda922f19f9cdb743eb2aebca7b9159cc7e3b7b974c9ab02939913eee95b02bfd6d65bfff30a301a213c88c18193b9395d2347968ded304)).1
private def s256 : State := .scan 5061234375 10009871872 127 2
private def z256 : Certificate := (decode 4096 (inflate 100 0x92caf6dd0facabaf29ee456731f679564e5923e158fe71864b41c3d5f207b428426a8f099ff5355bd898f675082b32eb0630c01b43b0f7478196881c1dc3943c3c5c018dd6876160990f4ab08304a001348e44627eb0303cabf4d48037982d1c10c10d8ecb2d10355d5c00cf2a95ab922)).1
private def s257 : State := .scan 7179890625 14104819456 73 2
private def z257 : Certificate := (decode 4096 (inflate 122 0x22a188fd773fc9bb690028d754160eaf1bbdcc713ead8b78f5821d47ebb186038345a9f69a9943018c3cf03db1d1f75f4b783134060de5eb00fb7507068f4b215218c83e01045ee1431ae6f03cf0f173f11e018dd59608edac56e3d2c8548431fc821cfe4de000c3d18006185d505558c00c78f4b7879909d18223519dc3cb2814031b7e66781eed304)).1
private def s258 : State := .scan 117703125 227497088 73 3
private def z258 : Certificate := (decode 4096 (inflate 111 0xc5c1f08ac2627d53d5856abf3b1826e30f46001867ed2b95edd4c065df99406dfcfdb6f4156144886047b402b18f3280dbf9de6d59d1581830880c50f4366b82373b8016500f5a018e3e1895830606f9d43a195380ab0629e8a2b1810d8e00f3cac940337ebd2a958c06061cecb28cc6aa98eb3b230db6d6318f4df02)).1
private def s259 : State := .scan 117703125 227497088 67 3
private def z259 : Certificate := (decode 4096 (inflate 154 0xe83d94ca70336ad08aef3c2863d2de3df1fa9781831a7655841b47ebb0f0300d80e0832366f87c10b20ff9c4303cc8ec358c0147c3e085d6faec6033606b9bc0f3c3c5cfc478536086df960c010ea5cc60cdeed2c97e7631e6501b7f3f6d9e1e7ac10b03060432dc614f5495637407c22b3b9d26007f861da4ac033d2b18ebde94b21521df4d2391167c88ec3f5dcc2bf5985cba20f5821a7e52806566172e033d6854400a79567aa62ac6ed5)).1
private def s260 : State := .scan 117703125 227497088 53 3
private def z260 : Certificate := (decode 4096 (inflate 135 0x1bf67169cf92bac6a6c10ba2f7730c011ce3f52770f821ac7ebb064dc311e9642a43be9a473cc55913828f28aa20e0db863d3156008b42e35c02b462176543032c92f5603dba981ba3c78675b83f39168ac2627d5b16f23164fb8469e60b743a71ba9b33fe883ac47001e8c0030cf52587a00cf52c597a46f0f7ebe335a24ce5326b1c274e068c42f4702939813eee63ba3b2997d2a98f69)).1
private def s261 : State := .scan 117703125 227497088 43 3
private def z261 : Certificate := (decode 4096 (inflate 132 0xf4a67f06a70024203a481ab30667c3e1057181fddccfdf45a7def41c42134a9c8c383a8a300315dc065660d09f8457bc008cd23f7150301a31330f50f30f84fbdccebc7803dab0274d62bcf06f60c01cebdca00cf58216c5eee61c369d21df4d2391160a7ad6ab44d3e61f9c4791bd2f564b63db2dcda2c2aba40322f62de1eaa4ac036ca65fd55c2c02ea558f6105663fccfa55)).1
private def s262 : State := .scan 117703125 227497088 37 3
private def z262 : Certificate := (decode 4096 (inflate 147 0x7b66f146062c8b621dc81966c481a60609ab024d0ea5c7a2b7c61c66d322843e97eee8ed2181318800e4bf9da59b1206981826ac09343a971e8adf1bd0197c91b29f7b99f88309358e13a703462176a064362618bb0624748604c6200392fe76966c481a6060a9f6a0f2455a7ae4031fd08b80f7730c1937787a3b7169ae8e00675faee410d849be04695faee1600c90053d435800e1921cf2c238336db56105e2faec6ed5)).1
private def s263 : State := .scan 6040828125 11886722848 85 2
private def z263 : Certificate := (decode 4096 (inflate 104 0xb16f3805745e140678e581d78f740183c95d9081d550769652b7b89a0f6845671e1430c747dd7d2de3df1e170ad1c03e8a3ac062fdb8600de0aaf43f75e1f984c4faa7a82bc328600672c0ebc3c6dd1e780645ec905580623d2ce9bd68098a5cc6a70366b8213fc4c31d1ff8c61832f64581bff904)).1
private def s264 : State := .scan 140484375 270152792 61 3
private def z264 : Certificate := (decode 4096 (inflate 169 0x1e1e6b9bc0f3c3c5cfc478610f006ae748eeee930c3d18085f9a01047ae1436de3c03ff0c17787879db6f53608957dac5c146618021d2337d08ba9f5d8c2212b060c0df403301b08797067ad4c17540598675e3c2ff317a96578f7a62ae596760432dc6f8217d3ebb18a3f32bc78078f1e96f1eaa4bb1f9d87806884ac18f59d16501466181e06b301e65794d2c0c1bcabf327a06abaa44a395b63d496a3f3b4d6769e8a2b18c3c034c8306781acc01171bc0558c06796f1858781e967d8)).1
private def s265 : State := .scan 140484375 270152792 53 3
private def z265 : Certificate := (decode 4096 (inflate 118 0x61ed35e060c67ad08eebf5d81a1b8bc9682f21e80cbd5e677b99d186098c1a3db2dcd39bd01fb9469e309347186008752e627a82ae17e760c46bbf38d1d00ad83001e9bdda5981a1521df4d2391189fafb1227251c316e874e3753660a35d52f5781def37187a3010b8d736c2b95f9da6a1895830606f9d43a195380ab0629ea62b1be55)).1
private def s266 : State := .scan 140484375 270152792 43 3
private def z266 : Certificate := (decode 4096 (inflate 135 0x1d7878305c6134141ccc613e0048755568848e6ac0865c3bf38935ba6d13e5000311f307ee695d064f6350b95dfe5f985f29f62e39afd655d794f722b398fc76f72e884d2ab0b9e47cc033c64124e5e73bed62e08f5a4fabf5d8ceb85d5f3b066de1e3c519b0b04c87b862bb6eb1eafcc2627d5b1540df222b80eb14a9c5fb70c019e33a477774ac073889831eb3a4342ecb0475fccfa55)).1
private def s267 : State := .scan 6382546875 12249296332 43 3
private def z267 : Certificate := (decode 4096 (inflate 111 0x51e7818302bf2003d4985d94f0c3c95dcf81aff2f5695dee638b566172e987e62261755addd4f307c22b0989c8cc28dd1415569b7bd12414b63c0d5928dff495ebb8c3d4ac2f5d8c1ec63a8d9d810cb71be0861f93c5180cb3b0218c61ed00aea7774c68b3b33d0d829e9e30ebe0f9d1598eee988333cc38dd34df02)).1
private def s268 : State := .scan 163265625 312808496 59 3
private def z268 : Certificate := (decode 4096 (inflate 113 0x16760432dd0e1ec10ae97774aa251cadb00df422ca7d77358bc6800cfa0226b10e03ade86cd7031d0e9ecd9e01ff86f5315693ce182955ff64e8aec7f999d3c3c1e635e6c07ace8ba1f5d878071bfe158c1535633e04839642a2e314f50d9863678783d843db56048f00a7954cc3de30c13c61e79606f2a99862e36caf4abfc)).1
private def s269 : State := .scan 3796875 7109284 43 4
private def z269 : Certificate := (decode 4096 (inflate 172 0x3a1aeb1ce3f53547a83bfb290b98c1a3db2dcd39bd01fb94762e38347a590a90ef98165821ffe53cb3b0218c60f531870d60431bd035831ad10566061e28c0c47a590a90efa68c67ac890147867c22b0989862c9055b2fcec788bc6bbf38899ea0afca78c24c63061857b0043030de555ed00cc3e552ac187878a0e61466183e745623bb9875b8ce79596880cc62033b4959ea5bc626062e38ac318f14564a59e552b534c0307a9bcaabd2a958c1210c0dd54ab063da9a607aaf4aa98d1af4ad5c)).1
private def s270 : State := .scan 3796875 7109284 17 4
private def z270 : Certificate := (decode 4096 (inflate 128 0x1b00df0b3cbaa28b54fb7536cf3c76c1ae14603c072b6f72a9b043b8fd7617ae2cfe6791fabd7ad94664290f06f6fd00de3d2ac1aef9d16506fa58b853cf170a0c011dd858265d88229a8e30e75ee51d1060dd55f712d3cc60c0031b991d86e2f2549ae4899147945510706dc4d1eb044043a71ba7ad00b106dc31e86b08981d54cf80488b81f5d8edea614faccfb0f)).1
private def s271 : State := .scan 2942578125 5687497088 61 3
private def z271 : Certificate := (decode 4096 (inflate 135 0x5c22bacb78ced3043827ddccf0c47761eef6f6210574dbed62e741c8297318347b65106f4bd601f6ea1ab71e9642a43be6f5ad7abf3b60c0018c0c18df3a87060f5615819d18188f6cb73cfad466a6aa83ad93edd478f0313d61ce2fc3143f69566b7bc3a19f08ac2747d2c1800303147c00df422b1e32f45afd66172e033d60886064dc61e81bd31611c07d00ac3c85063cc567a96dab02)).1
private def s272 : State := .scan 2942578125 5687497088 43 3
private def z272 : Certificate := (decode 4096 (inflate 104 0xc1b0cf06306002bfd61819ea4ab545c8315ade797503033c525eb32fb750060f25773e06a9c53ee65a78600da1d8583346f8415917588980239c7ea5e060c6b45f64018036876160b24bd61c5dcd398d53a92ac011a85c299f3a2c18e0c06b22de29075e8fcec3e63fcc78375580fba1e3d2ccfb00)).1
private def s273 : State := .scan 3512109375 6753902792 43 3
private def z273 : Certificate := (decode 4096 (inflate 134 0x19ae9e30c060f81158f347d747e3b0dc5e4b41790f5f4934f301822dc1e706291fc9115d47588e003d180e0d3609c29080e20378a4d19e552b079bd2f56b7cec0678b85795c75fcc067879da4b28759ebe97318347a173b80410b2df5d8f0c70cf845613139df48aeeecbd16be0f87f0a3964559ea86c14f0c22f1aefce1bd525d8fcec3c8560e7655433de06ab1e18e2c0f37c3cdf02)).1
private def s274 : State := .scan 94921875 177734284 41 4
private def z274 : Certificate := (decode 4096 (inflate 97 0xd71b0cf15c2d2f9d90a61b3caa6019bb0fced752de28ac63461e2e15e594cdec752b186cf2b18e580cb3b0218dea62b89edd4f0cd9e06884adeb3a3a7c8f06067c09063c31b3c0d32fee5d54ab1e19d5aea8a2c2127c47b753caa60baefeb3efb553caa5981d6eac630f4b78c)).1
private def s275 : State := .scan 2373046875 4443359284 31 4
private def z275 : Certificate := (decode 4096 (inflate 95 0x61e6c60f1e956337bc380c1e0dcc7b0601ba0e0d654344067692b0306f4c55818f0c7433c21c1e8a2aceedd43418f067584383d038f9857a556cd621d7f564a59e552b700ce83965510d4d2b89ddd16848de02ab51e7187d840772fec14f2a9560c3d37a28aba43d4df02)).1
private def s276 : State := .power 243 364 5 2 4
private def z276 : Certificate := (decode 4096 (inflate 151 0x1d3cf36a9ad76336f1e1f0ff802b9d8cfc80181ae3619e060c7a1ad8fad941878f7160606e636455a0f383741d4d54ac180dd54c7a1aadde763787a1637e2424de015e0c502e03c18e0c3d2c91eb14ea5062ff1e0f2a960c36aaf601082b80f0ac37e954c6c06f54d56837b99d7eab17baa02ad3b9993edaf9bc5067806b85180f01cadbd8203078301837c08d4df77305fb222b94f0a7860a1d0d5c44e14665f5535cec63799f4d6bb)).1
private def s277 : State := .scan 1755675 3464188 193 4
private def z277 : Certificate := (decode 4096 (inflate 113 0x1a93c1be4af3b61710f58901e1e0de0180dab3a40646ae0089819e2e15e0187b424044c0c1e0db1e02b00db1d54ac183d4df0f82162c60060af25a3747835c1cda92ac9b4f31c1a5a3747835c2eaa1ab25a307837ac8ac033d4c2bde9000c706968dd1e0d71b567460853050e9e55305d67aa62b30fca0cbb5d51458424df86)).1
private def s278 : State := .scan 1755675 3464188 151 4
private def z278 : Certificate := (decode 4096 (inflate 153 0x175303057806783180e8170a30606f904b0f698b900d9e553a87ddcc3003ced2690fbb98061754060ec07844cf00d70a301e0395b7b040c03a7a02ab385c80cf00c07a02ab685c8300603c0556014795610568c035c037890f01f571e0dd5618b9608f06faa3aa28ac033c0301e8a2c18031d12c2770ffa538375003a19eeaa5f23f383c9f33e1e5943d62bc3037878371f3d50d600fce4298287433c27700300dd076987354c6d5fa00cfb3a)).1
private def s279 : State := .scan 29601160425 58806250048 271 2
private def z279 : Certificate := (decode 4096 (inflate 83 0x6dba1f5c78cdab083227ddcc0db743eb8fa6c210591837ebe33530af601083387ddd1f01c336dd0fab3cab08e130357c8bbc34cf0758302efacb7ffcf52f56002bd808852fcd224057a590ac537a98acadc30c2ea81aae600c3d2ac7b08)).1
private def s280 : State := .scan 30777365475 61127549392 271 2
private def z280 : Certificate := (decode 4096 (inflate 88 0xa2726ede29e30f3d075f23f39bbf6e2671310654e29075923defeaa2726ede28633e05083087ddd1f01c336dd0c54843037bec1bf5f1ec48b8525af602212330baad6ac0057b011091985d56155c5615cca500c3d43558022d109dc090706033d4df08)).1
private def s281 : State := .scan 31953570525 63448848736 271 2
private def z281 : Certificate := (decode 4096 (inflate 82 0x24b46fd63a23519435605082ea1eb0188fe77ed8088778193b9d4210d25a37eb1d11a88ced9082b58b0739f6e2670de8a7de0dfac7445bd01fb8300030aaf20060146baac2ab007831f3e3d586db18848c18f439a63f3cac8630ed922)).1
private def s282 : State := .scan 35482185675 70412746768 241 2
private def z282 : Certificate := (decode 4096 (inflate 70 0x26da8857831fe38b019eb408415d834796ca73fc9bb78bfb07564e2ad0af063e7d2337c3e10560c64f6dd0c5486ff07585f239fa8cdb3a509e4dd9bd6b6180019a5035a298b001cf2267aa1db6cb22)).1
private def s283 : State := .scan 37834595775 75055345456 223 2
private def z283 : Certificate := (decode 4096 (inflate 81 0xcda75b596fffcc06f5283af81ef7a24380d0be1eaf9177869853d0583acdbedd4044c0dd1cefdb01100c592fb15c9edba1415ec2385a8857831f5c91160180031833adac67f4a132c86ca91f42e149638378a2ac011aa695ab922)).1
private def s284 : State := .scan 196034175 386883224 223 3
private def z284 : Certificate := (decode 4096 (inflate 80 0x1cf34daafd5721056c16ab2c1833d855715c9c18186fc34dcc19d60a1ea4ab92d5ed25684d357b0f8245e154ea548ecd3ba12033e7aa1aae8a00a2700ad627b3d608808981a2a0607c3e6e67552ac7a552b00c06d52db54df42)).1
private def s285 : State := .scan 196034175 386883224 193 3
private def z285 : Certificate := (decode 4096 (inflate 79 0x715815feb6b2dfffbb31ad14383ab8474f07db22400d070f57c8bbc34c2bdc34211d47c3f97510af063e7c7aa641e3f1301fbada1819b564458f75b67700e906327b61ee18ad62c1ce586d5812181920bfaac180f807d00f6c)).1
private def s286 : State := .scan 196034175 386883224 157 3
private def z286 : Certificate := (decode 4096 (inflate 143 0x1e0c0c15e019e0c69cd12663019b56806f2fbb98177f0d58c0614f5ad622f7bc5f5860b7ffe61460359644614fbba3f130fda64458830dd00c0876fceadf77540011e8acf256188ce32085712d1e4176f14f25618bfcbd5ab3a798e0dabe45dfc31b30a1e03075684e9f483bbabef48060c31fe38b66a95bf9119d3eeea84e7db899c5be35ec87c20e09f77302ad0af063fc716990f675086a646ae3fa11601bc0)).1
private def s287 : State := .scan 196034175 386883224 103 3
private def z287 : Certificate := (decode 4096 (inflate 150 0x63c1ba018078378300e8f8a8c0c2e39883079290db00de1e81c1d620f7b99d78f09f1e0c603603c238374044c0cf170af27b3f0f4055606b90621d1b30a1e06ad35d3cc1e38b01a774074e46a880b74a97b423617ddd6d8c42461e20c19ec334c7f8d9fd29a86297e681708c03175d925f075699def0e91dd4c0c15e019e1c519b54f6df77302671aaa2180cf5a01bcbeee95b0f1338b7c68028797ae05f9c853053f1497b1dab40)).1
private def s288 : State := .scan 27345160575 54313412608 277 2
private def z288 : Certificate := (decode 4096 (inflate 88 0xb36af9177f0dd1ab3a842d3220c004af6dd0facaa24c36acea105648d1e7b1a007db0110ef41a77008443a73edc4ce2620ca9aaa0eac18003db899c4c6ff2f6055fa1f56f2aa5eb0aa802df71601be08609e30eee3da015a6a180c54e02b06033cab08)).1
private def s289 : State := .scan 32512749975 64497177472 223 2
private def z289 : Certificate := (decode 4096 (inflate 85 0x308be4f6dd0facabafcdb0c1db1d98944e5b6ad442bc18ff1c5a20cf87f18f6bf5dc82580cda75b596f180c74507580623f9dfb6022165fa06327b6e81857b00fa58b0739b686066d58221819d68518dab402b062731abfaac011aa695ab922)).1
private def s290 : State := .scan 33804647325 67043118688 211 2
private def z290 : Certificate := (decode 4096 (inflate 79 0xfddedc4ce2df1a00a1ec37d705ca731dd57ebe335a21ead7075bb7dbb12ff5773fc9bb788f50583ac29d4a91d9b579567c3e4460da75b5931a6c890d25a36f6267ab5aae4a0c9bc2a347aa1aae0d969dc090c009d98ed922)).1
private def s291 : State := .scan 35096544675 69589059904 193 2
private def z291 : Certificate := (decode 4096 (inflate 84 0xc9edba1f59575e52c7b0c1df9d98946217c3d5f22efe1ab1be450837afd7739d36abf58e88d4461fce31f57ebbab80227ebc9edba14147cea1056c16ab7ac7fbc5727b60f585574500512590dd1e18b00c0018c1920cf2b2140cae439ab08)).1
private def s292 : State := .scan 215316225 424323536 193 3
private def z292 : Certificate := (decode 4096 (inflate 87 0xef9e4aee7f9206e0420ac0031deabb9f9643746558444bfd5dcf818f56b5853a9523f6408b160bfaae8a1e552afb1042c58c011c88c4fd7931e95645178573eb53ba115b0519b22c1ec7a82ac0073cd3467d9402c520de7aa1aaeae00d1c017b40)).1
private def s293 : State := .scan 215316225 424323536 163 3
private def z293 : Certificate := (decode 4096 (inflate 86 0x29dc9bb78a792b0c430c29ea941d6e8fce0cecb0e0349627ebc9edba1f5952f601c62e3bddd50d0ec3dded8dd4ea50776e500063bd5773fc9035a2297dab80227ebc9edaff2f564b6539f3d53159388d9850f4c61801815fe018061d8911806f6c)).1
private def s294 : State := .scan 215316225 424323536 151 3
private def z294 : Certificate := (decode 4096 (inflate 105 0xf01d6e1beca0195beee8b030618ff1c5b354aad8795507563ce9fb6e87d655d794d283d4383ab5274f31ce73bf6c0443bd068cd1636f5e315c23470bbaa0ab0adc668b1b9aea6cb042b8d68fa6d65bfff30a301a210c63d0e0ebd27e72500ceb6b2dfff985180d10b454a0eae31d3cc6017d531634d)).1
private def s295 : State := .scan 215316225 424323536 103 3
private def z295 : Certificate := (decode 4096 (inflate 136 0xc3180e8170a30606fa4835c6c33c0300e86783003cfd5fb75015355a5ae4038647e5d068c9ea86e25fb7501819a9857b406ce4661339c4c6a74c6180e4a63035fd60183d2dd552fbea1762ef1e0006fc4849bc02bc88d180d109e79a08786fbb98115f0d58c1b5061ea5eac65d3cc706a463fc716cd528076483bcfb28089cb26f0af063fc716cd37a87075ca3dee617d41df1940c445bf40)).1
private def s296 : State := .scan 22756032675 45252857104 217 2
private def z296 : Certificate := (decode 4096 (inflate 102 0x1e11c1ba0226068dda154ab575caa88688594ac6da3ca28b891bd0d5626b958bbd068cd140753b0b517edd437c66b440676208d1c883273168877a0d5f0f2aa5ec7eca02fdf19ad129b223aa7ddd6d8c42461e29e30cf56b5656fe335fe74a6a18ef031eb3a2b06246030c534ac031eaf61fc6)).1
private def s297 : State := .scan 24163622325 48023440192 283 2
private def z297 : Certificate := (decode 4096 (inflate 80 0x305bfff30a30180d6883bcfb280607ebe335a254e03075684e9e60db743eb2a89305d501bebe2e4189cf831fe38b4419e5584202abc8bbf86366f84202bd2c857d747008218278c3bbf86c905587abc5fd55ccc0c0f2aa3e0108)).1
private def s298 : State := .scan 29793980925 59105772544 223 2
private def z298 : Certificate := (decode 4096 (inflate 77 0x1c3d5f22efe1ab180c28797c1d89d9894c60d2ef77b71338b7c68f56b83b3f2982d57eb1c3780df62b93db74282bd8470b510af063efff7928326f0ac3c186fda5849a151a999eaa4c3000321ba3879622a3780acf1922)).1
private def s299 : State := .scan 35424339525 70188104896 181 2
private def z299 : Certificate := (decode 4096 (inflate 76 0x342f87abe45dfc35630baad77d005c807d4d57eb1d11a88dfb57d36d3ec73fea6abf53ba0421d547004722313f5e4f6d18bfdf6ae0089faf2706061bcabf4c15e060c6b450d59388d9be04560c4f59f0f2c032b922)).1
private def s300 : State := .scan 36831929175 72958687984 163 2
private def z300 : Certificate := (decode 4096 (inflate 84 0x659b57c8bbf86ac60da8303caa97c1dd9d94341b61eef6e267131061eac30763e50070d8eec3ddedc48f685082bbaeb1c5dcf3f69d6d633e05082b000c77aaee7e590d67c20ad55d070e7700e960a3354754515938ec218029e552b2cb22)).1
private def s301 : State := .scan 234598275 461763848 163 3
private def z301 : Certificate := (decode 4096 (inflate 148 0x8544ef728e8e77ed808848cc2ea82c1da794b164b41c3d5e558f4cbea569f63ba5ee51d1cec9a383780df4011aea6aa317f97ac2bd06947467f6482ab25b296303e0056018629a863ddffef488371fa9aa8c03e1f088b8027fd4bc0c18d3bfa000c77aaec840f6195b034d193d50e3ec14f58558068580325a0bcd72086086c77600c37d08ad55a4f60c0f5a015b52008d42e14dea1cad8037552b5d5145800e18cffe16dab42)).1
private def s302 : State := .scan 234598275 461763848 127 3
private def z302 : Certificate := (decode 4096 (inflate 105 0x38686d80de6307f39eae2c286f52561ee9e60b7ffe6146034427911ae420acf9a381a2bacb7ffe61460344279e6a14211591858028dfaf8cd6893394b1ec37d245c802fd87f4831118ffb71338b7c6aa8869842ec90583b27b2808e7ebe335a24ce5326319eac3075718e9e6060b7e28ab00be963c0)).1
private def s303 : State := .scan 32107826925 63598609984 163 2
private def z303 : Certificate := (decode 4096 (inflate 87 0x47f3bf6c0443bd068cd163735d4d9645084c646911faee7f9376f1431bd6183bef291b8d75355fa8618dab42841b97ebb8580325a0e1eac0d538a5f4011aea6ab2c1837c20b063836c2c13200baac2ac96ca6420781c78028f801583006a6af61f22)).1
private def s304 : State := .scan 311726475 611525096 151 3
private def z304 : Certificate := (decode 4096 (inflate 83 0x45b83cebdca220de8a7de4138dd6865a37554bd59fbb3f38307a82c7f17171bd0d61c53d2b1eb422c48271bad0cb2cbd2a7063753667d09011db137a28ab858f57b402b4628bbe9a37a86ab900600dbf2b60dab022b53831e62b534df02)).1
private def s305 : State := .scan 311726475 611525096 103 3
private def z305 : Certificate := (decode 4096 (inflate 126 0x19e797052615cd81af10f4f30487f5f19ad1267299358e133b91420d09f774d239faf8cd6893394c9ac61819e3245083687ddcc37ad093cf36001ac018dcf3f69d6d668e75082b92eb018e3f5355968637a07075605f3818dd68761ee67c3e10671faee900c8bd8b79e50c76244808ed8b7982988ded6ac88e86593ba0203070db4451611c19b6ed3f40c445bf40)).1
private def s306 : State := .scan 331008525 648965408 127 3
private def z306 : Certificate := (decode 4096 (inflate 127 0x182e71ce3f535403dfc20acb3ac7079d7b947467f64be9a69e06e0f3af728e89ea0eaf13bde1c068ae23c9139dc03a40386f3a473ba1162c7749dc3cc0061baa9bd2f61ce2b7b8e3c2c676c821620db8e3830c2eab0c5a8bbe600de86ac0342ed10161da286ab0042a43be9a31ad105567eece0cfec7d8c1e552b38058a40322e0f8795a30375537a28aba43d4df42)).1
private def s307 : State := .scan 3213675 6240052 73 4
private def z307 : Certificate := (decode 4096 (inflate 126 0x32e3c0606d806f859e47f435b27dba9e18b8506067806ea01e03c4a6218034427837a92b5374f8342b1fe38b66a9403ec489bd919041be335a24cc616591161cf5863d9644b8a3e340afaa62c5c0307837ab86601b3caa5940a78fcac3d8c53cf3601f60056c2000315a864761adea1c7e3a1e8a2c1828f879629233c62187a552b00c7a56e043a460f2db57f904)).1
private def s308 : State := .scan 3213675 6240052 43 4
private def z308 : Certificate := (decode 4096 (inflate 172 0xf5d4c0c15e019e0c603a05c28c181be412d8b07bb07a4fbb982e0c38f380b2c8832eb57078f674684fbba3e033c182eb573d531612678b82347aa1b0c003c030de02ac0031a9a636ad0a10e8a38cd861e552ed7e763033c1ae1460c03dfd6e6c507063c1bc19417540d56e3eebc5ce8f01878790d60a1d1f3078301806f00af031fcfa2268efbb2a46b0675e6b980deaabc29cde1e0dd00c03c1bc180747c54606171cc4183c9486d806f035738c5675e159f6c2b0f218c3619e0c75381aac6f6c)).1
private def s309 : State := .scan 34215475275 67972965424 241 2
private def z309 : Certificate := (decode 4096 (inflate 84 0xa55dfc203a9c155c0ba7d221d15d65bffe06b24bd5893a7803ed808877aff2f57b8e9e60606af91770373603f71c5cac5839cfb7120619e3244860675b596f94cefe8189cf831e06dfc10c1a5bb301bddab6c621365304318f0155c42b908)).1
private def s310 : State := .scan 36483904575 72454699408 241 2
private def z310 : Certificate := (decode 4096 (inflate 80 0xaf60221de065a1552f6af650113c9edba18a90cee105e23d63510af063e7c18a9aaa0ec2eca1a4b46fd638628780c1d617c8e7ea18636afd213c9bb301bd2f6180019a5bb33f0c60d2dd9bd05b680e20378a4d19e552b0f4ab08)).1
private def s311 : State := .scan 39886548525 79177300384 223 2
private def z311 : Certificate := (decode 4096 (inflate 84 0xfb60221de064ee01223227ddd2b9a473f5f11e95610650fbba3f1301fbbdb89035721060da75b596f94d36108692d1bf50c31db3e962c1ce7da03a9dad61268578254bd804138525af600f5525800e7913064ee8080af018f4ab079be1f08)).1
private def s312 : State := .scan 189035775 373477832 241 3
private def z312 : Certificate := (decode 4096 (inflate 122 0x2152a896a215e0c7bd61080cff26615c9170b510af03051f0091201810d606ae596882aae0dbd60a7aa4ab060006155cf2b0011c1bc518ff7904b00723b36ac0dd8e906327b6019eac2b0be472300f9d218192007c090c036f549580692d1b2d0c6f769593d8d001829e81c5801a387a181f409b980070c065950c0c03c0560c7a1c7c063d5e959eb04)).1
private def s313 : State := .scan 189035775 373477832 193 3
private def z313 : Certificate := (decode 4096 (inflate 109 0x30c456795030baa86ea5fb750018f8cd4c28dd141580bf6ec4982dfa6540003f2a9622a3030c4b510af063e7c18bfc1d5c43a7c1a1517c9edba1415e9561060da75b596f180defb4500513937667c3e44601845461c9880cf190443033adac988329b04e1496bd0a67d00b115d668e7460c3879bd0183cadbf40)).1
private def s314 : State := .scan 189035775 373477832 163 3
private def z314 : Certificate := (decode 4096 (inflate 113 0x10a6f00cf06301b01e11c1ba0227e38b01a773a2ea5eb018ef41a77402b3168f0afab053d05602fdba80604b2918ff1b7ad6ddeca1b4b76f11ead6ad29d3cc125af602212330baad6ac0057b011091985d56155c5615cca500c3d43558022d109dc090706033d4de5591423852637c2cf1548930f18567ad1f0efda11806f6c)).1
private def s315 : State := .scan 189035775 373477832 151 3
private def z315 : Certificate := (decode 4096 (inflate 164 0x6b806f121e03eae78a41bc3c1b8f800c71019db14b91a2d2e2dc02ca5eb0c001e2671a3a015df347bb788f5525eb3f39879041b1c314f54a698f9f4ee7458187f8c7692c18ed9c62b0ceb0181ba01bda9780f2340d7042a621867954f0df7747e957f5eabdef41464f1bd14558aae562848c3c41833c1576cf7b9850d35c548430336ac119d91064e5817ef8d7208bac8802bd808852c6f6b5a93f39879041b1c37a62ac011688060f54398d143caa67c8a105629bed634d)).1
private def s316 : State := .scan 21309951825 42379905568 271 2
private def z316 : Certificate := (decode 4096 (inflate 107 0x51676553bb7ddd1f8700ed8796fbb98754434c0f5435e9bf383001d2e2d9aa500f7f043097ddd1601d2e2d9aa503e1f042d25eb0c096033ff30a30180d4d9137b2318848c3c53c958629b222e39eb155005bfff76635a25eb09afd6551267c88c116aa202dd2a5ed0b84601842e2d65304a5bcaa59b560508)).1
private def s317 : State := .scan 22628093175 44974593664 283 2
private def z317 : Certificate := (decode 4096 (inflate 92 0x9041be335a24ce52cf2ac20fa9f7747eefacb7ffe61460301a770f842cb2348aaf22efe1ab180df028438b220c000c2abc8bbf86adfc841580063836bf1338b7c683caa83db631091878a78c33d5ad595bf8cd7f9d29a863bc0c9dd010d3e0031b7e80679be1f08)).1
private def s318 : State := .scan 27900658575 55353346048 223 2
private def z318 : Certificate := (decode 4096 (inflate 91 0xe4766d5f22efe1ab1836a0c7ac8a105650d1e3506947473bf6c0443bd068cd14f56bbe9f69f068545f27b6e86298d7fbec5727b6e85050eaa83ab0600cb36af9003cf4bd593d8d003ed0a61d920ab09342b0f061bc155830005b6ca560018c193b80182cb22)).1
private def s319 : State := .scan 33173223975 65732098432 181 2
private def z319 : Certificate := (decode 4096 (inflate 77 0x10be1eaf9177f0d58c0614f4be0eaf01d3c19e5d442bc18ff1c5ac905be8769f63f25773fc9bb33e8508332fd76008d75355bd89f621056aae838709c1d93ef2096033683da0162c1321ecea6e600679a1e560183e1f22)).1
private def s320 : State := .scan 34491365325 68326786528 163 2
private def z320 : Certificate := (decode 4096 (inflate 95 0x6a215e0c7f8e2d9aa556e1b4d91420b047ac44fcba8857831fe38b01a7700e31ad7ebbac8622313f5e4f6dd0c5318f50583b8f29a9006f3cba88561e0c336ac0a10560018ef55dcfcb21ac14f2aa0eb0af41a51d1cee8e44808981ba35381c7aa8ea80aae8a0780ab2cb22)).1
private def s321 : State := .scan 219690225 432448016 181 3
private def z321 : Certificate := (decode 4096 (inflate 87 0xe1bcebdca3a39d9331acb088b8027fd4bc0c18d68554bd8157bdca3a353b0cad81a68c87a86aba4effa403868028d1189fac0c0f87c10b11594682a0f5a115aab49a9c523cd5a145c00038631b94f59d44a4c67552af3cac0047066dbb4959eb3a)).1
private def s322 : State := .scan 219690225 432448016 151 3
private def z322 : Certificate := (decode 4096 (inflate 104 0x8aeb2dfff985180d109e444194de31893eee8fedba1f59575e53dc8a81ed77d1c5ca127775451807e564b4311faee7f9376f15920b0765e5007a1d87bbda03a9d320eaf2bbde2e009ff5355968633e1f084060e1bcfda4801f0f9145e15cfda6fe0860854aa256880ab21b4d30a1d577ffbc186f6c)).1
private def s323 : State := .scan 219690225 432448016 103 3
private def z323 : Certificate := (decode 4096 (inflate 122 0x18f0899e01ae14603c072bc7cc2167aa62ad6d72c1033ff30a301a210c63c525ead05d3e78c3bbf86ac60da831eb0833a7ddcc35fc3e447e1faef328083300de1e0071615d37ad00ac007faee0d29f14f25618867ab8a3033c52fac2b95d3a1f59575e53dc8a805d55283ab1a74fb1e77ed808877a0d19a2c6e6a7ab5c1dd5d9403f61fd20c445bf40)).1
private def s324 : State := .scan 20880789525 41436382624 241 2
private def z324 : Certificate := (decode 4096 (inflate 79 0x70f57c8bbf86ac60da8329b228417c0f58a752a4766d5f22efe11ed021058f77b7133860a7a0707560c01966d5f22ee061bc520f1f01c336dd030a3e45c2606af907ab0aac1800185565a6fa0158006383424df3a2c55fb122)).1
private def s325 : State := .scan 22750710975 45092534032 181 2
private def z325 : Certificate := (decode 4096 (inflate 90 0x1815feb6b2dfff985180d109e446cb2284363235441c273fc9bb78a792b0c1ea5f07607662406ea6abf5f17af18ae9bac00e18c6f2ea215e0c78f681082b55741c3d5cb1eb082c41a1517c9c18f50555c57260c9dd090d25a300cf54355c94186f2aa19eb08)).1
private def s326 : State := .scan 30230396775 59717139664 103 2
private def z326 : Certificate := (decode 4096 (inflate 92 0xa463fc716cd52ab70d9052615d38358e3c0c9dc3e4ef6c8e65013fea6abf50c37d0a105735d623b10dc71fa9781831a9b083a8fd7718e0f3af728e8bd6105a27bba3f1d86e2f25a0a8596450e0345711e46f7695806d94422c336ace8ada9efcecaa5603af61f22)).1
private def s327 : State := .scan 311653575 609358568 103 3
private def z327 : Certificate := (decode 4096 (inflate 107 0xcdbc780062f25a0e1eaf8108302fd77066043a0db8e3f52339e97ab98f9c864761b8bc9526a6aa97ab25b1ed94ca7033b6413852631eca643da0158070da2e7959117b53644675e3c24123e64761ac6f6508b130fc8c51f404044e466146baa0716061e9bd4c55de81830fe18066d537954ac036db54df42)).1
private def s328 : State := .scan 311653575 609358568 67 3
private def z328 : Certificate := (decode 4096 (inflate 189 0x14f42c6e8f0047612c6f64e8e88fac5f8c0c09586219eae2c2a155196e8e75082bb568f2c857d655d794f722b398fc764768b0df5b972d4febe335a24ce5326b1c274e06b2c8a10704fbb98166d5f22efe1ab1836b45be499829e55491648f7be49f4aa97abddedd40ba9adb1463c03c7888c7a2b3c9586219eae2c2a155196c4e173b80718ae65a3f329577f0d58c1b5a2df24d5dd3cb3cd0091420ae39a3e96ede29e4ac310cf5716150aa8cb62764922f49ef78701cfd0556abdba8f07835c28ca6959cff303a19e0c6ae1980c797d2cd9bc0)).1
private def s329 : State := .scan 24988485825 49456327648 151 2
private def z329 : Certificate := (decode 4096 (inflate 90 0x312ef77b71338b7c68028f91420c01f773020d28e8e77ed80887781968ed41d5877ce4a341c3d5f22ee3de3168deee8b51401bcf2ea2151a99ff6fa25a7c1b8fd4d54603d01bec2c0192d05e66cde554bd60038631bca181ee18ad55d030e77022b72ab922)).1
private def s330 : State := .scan 342308025 668328752 97 3
private def z330 : Certificate := (decode 4096 (inflate 131 0x18f0c6f2ea215e0c7f8e2d4de315db7856f1e24138dd68761603d41d5a277bc3a47cc8ec371792ec410b130fce22bf4d821620db89a0306f055844c011c60594c1283d2b5d56b563cc32ef1e000610e9c6eb432df3402445751d63d12c854877cc01bf69613590ef98f52564b63d0b3d50d59fbf3154b15c82279e6c00342e530eec200c29e552b00cf537c08ac1888b3cdf42)).1
private def s331 : State := .scan 372962475 727298936 95 3
private def z331 : Certificate := (decode 4096 (inflate 93 0xcf0c59f9d7b947473ac14f4520ececa61000300c5fb71c706187452f64650315a98c1a3c0c31b568080874e1873b8115a310bf343cad09fe410b2e3cca020d1e9642a43be600de5eb0f44b3a60f9d2021c0619e30ad181e954ad68a92af328083300ceb78a2c19f3a)).1
private def s332 : State := .scan 5109075 9828364 67 4
private def z332 : Certificate := (decode 4096 (inflate 121 0x1203c18c180f87b170a1973af31a008b443bd068cd163735d4cb25b26aec5eee37554915cf3a798242bfa12e5f6b1700c1e0de0c37a28b300b857ba25981dd514601e0de0c30a1e28ab19e722c015e0dd54ac19b6ed859461e0183c1ba1ab856300f06eaa558c6b8638f9e9bcaa558c07a5940a7866debe7a2b85837c3cad848027866c67a96dab02)).1
private def s333 : State := .scan 5109075 9828364 37 4
private def z333 : Certificate := (decode 4096 (inflate 172 0xbbc3c1e3c30d860300af00cf033d315a0bd8bbc7915181be920d71b0cf00c03a19e0c03c3c2aa1e1e43186c301fb285082b86eb11d038fe0aac27b750c3741c18f06f064dde1a3821a3e4de1e3c507063c1bfb0561ad1f5d4a3c035c28c0780e56dec13fad6af53bdccedfa1b75ee614f3c5c2bc86305f41f6ea18193b2fb7d760c9b8f4df8675fcc30f747835c1168a8c03d7f55b2def0e860f2cb1260baa0accba985c28f2a958eeee98d14f0630603e1fc28e591560c33d31563143ba98f6c)).1
private def s334 : State := .scan 508665825 1015379456 997 2
private def z334 : Certificate := (decode 4096 (inflate 115 0x46a0d4e00484074903564f5077f03e9f30934fe0d4e0048407490303e01082d105febb9b0624d3f83538012101d240c1e8a5f5a03fce47c31269fc1a9c009080e921e80c1d58069e8c18d4e304980723064b2770ffa0300155065200063aa2034722e144f94000c47cc033c674a9d06005699f42305f2b4dea649ac4de552c38108)).1
private def s335 : State := .scan 675898425 1344691712 397 2
private def z335 : Certificate := (decode 4096 (inflate 114 0xde38b66a955b86c82930ae9c1ac76d88c38063d9d49d0d3e0031a6b4499ca64d6384e9c0d1885da8190d60a3cab2284158075b8cd163735d4cb25b26aec5c060146e8a0b7d980326e60dad16f926aee9e583781c1d61fedad16f926aee9c0dbf8470830069842e311885b00ceaa97b0eb73d848606f43580039aab079be1f08)).1
private def s336 : State := .scan 675898425 1344691712 331 2
private def z336 : Certificate := (decode 4096 (inflate 130 0x2531c0344279118341a5d49855427d0c8ed6e460c03654c0c38dc9581b88f8306f1483c9156bab94b2154499ca64d6384e9c0d1885da8190d89862ec1891d2181318800e4bf918a3e0108939f4beeeb6e26716f8d5510d3085c62310b8fc76138baf58e2d3ef7a0e213b9149cf05f7747feb2aebca7b9159cc7e3b7b97442695585cf23e6018429bd2f923017edd41c18fb04)).1
private def s337 : State := .scan 675898425 1344691712 283 2
private def z337 : Certificate := (decode 4096 (inflate 112 0x8fc76138baf58e2d3ef7a0e2109a54e461c1d4518018aee032b30684fc22bde004669165d69bc1f58be45a2b398fc76f72e884d2ab0b9e47cc0308530c0710860300d1586e7f340cb8c31828fc34224e576ed1c610cf5716150aa8cb6270b91c3a1b35305c6134141ccc613e004875556880607b428449caeeda38c03f40)).1
private def s338 : State := .scan 675898425 1344691712 241 2
private def z338 : Certificate := (decode 4096 (inflate 157 0x115000c1811f874f62c0c8344223519c49a7f06a70024203a481ab306ff0c22b28cd5440139952001993a5424190daf516c56f94b02191c9749659119b062715c8249f5aae5fbb982e363a3c190d89862ec1891d2181318800e4bf9da59b1206981826ac09343a971e8adf257709ec2e534e304334700826b4acb87faef95888d41a692a403023e6098cb252c09180fab93cee3a5313004380d2cadc7bc6c08845819480018c028fa16b5d43f7730cfb3a)).1
private def s339 : State := .scan 717706575 1427019776 337 2
private def z339 : Certificate := (decode 4096 (inflate 116 0x8aeb2dfff985180d109e4460d069752615509f4319f4293bab2315857329577f0d58c1b5a2df24d5dd38f4ab2284162ede29e4ac310cf5716150aa8cb2cbc62c0c3fc60c0cd6893394c9ac7090c0de87076180e4a63985180d109e446a70197ab00d30a301a213c18a1e5eb0f54700d108633e8486a2e279b436180180336a9be1f08)).1
private def s340 : State := .scan 717706575 1427019776 283 2
private def z340 : Certificate := (decode 4096 (inflate 115 0x31a6b4499ca64d6384e9c0d1885da8190d89862ec1891d2181318800e4a6300a35d507922ad5572b142beb2aebca7b9159cc7e3b7b97442695585cf23e60949be45275f646670afacabaf29ee456731f8edee5d109a556173c8f985d5619235fb286006b2dfff985180d109e4460d069752615509f4323a0f8249cdc9f7731dab40)).1
private def s341 : State := .scan 717706575 1427019776 241 2
private def z341 : Certificate := (decode 4096 (inflate 115 0xc3a706b1db6230ef7a018113067326e300c4e3875f000c1811f874f62c0c8344223519c49a7f060c736299855a10fedd41b1d1f2c9b9836b45be49abba79662235069a4a900c08f982632c94b024603eae4c19e69d4224e93c8c63354aadc3641498574e0d63b6c461def40302260ce64dc60189c5e7d90f8449cce5f7730cfb3a)).1
private def s342 : State := .scan 717706575 1427019776 211 2
private def z342 : Certificate := (decode 4096 (inflate 119 0x623800c5770195983427e115ef0023348fdc540c068c4ceb72e0047c070c634fe2b7c0044ec5239b63e15d5850600c069041a193718476513e0041ac603b0030c3a282c9330af5adca2b48604c6200392fe76966c481a60609ab024d0ea5c7a2b7c95dc27b0b94d38c10c8e8627c00c1c36890b600025b7c61b567508d69b19f856f1e1ef6c)).1
private def s343 : State := .scan 884939175 1756332032 241 2
private def z343 : Certificate := (decode 4096 (inflate 86 0x22b93db743eb2aebca7b91507c3e45082ca1eb0788552a4766d5f22efe18d9853d05bec5727b6e87d654bda042385a8857831fe38b702105806000c60ceb6b2df299d95645c2606af90030f4bd5830007b41f043069620336ad00c18703aac7b08)).1
private def s344 : State := .scan 884939175 1756332032 181 2
private def z344 : Certificate := (decode 4096 (inflate 116 0x618e8b1b9aea6592d935762f77e9d6666069f72a53b50047c311eb066a2e336acea112769e440e8cffcc28c06884f22306834ba930aa84fa191dadc8c1806ca981876497c91b0bf6ea79e00cd2ddbc53c9586219eae2c2a155196c4e172337d024e624fbb9811a007db0110ef41a33458dcd7532c96c999f009395d6347c68f5eb42)).1
private def s345 : State := .scan 884939175 1756332032 157 2
private def z345 : Certificate := (decode 4096 (inflate 102 0x2a3296048c07d5c9e771d29898021c069656e3de3604422c0ca4000c7544044ec51685cd2f91c970326e639e803f6c09f0022f0a8b862c90583e61b69fce4ae3b5b918300d953030e3725606e23f9d95d667c03a44c0c0609a7a21511a88022ffb89802717b94cd6a3d8826b4b6e3a3f6dbf0f)).1
private def s346 : State := .scan 1052171775 2085644288 193 2
private def z346 : Certificate := (decode 4096 (inflate 99 0x467a39dfb60221de834668b1ba9cbe0eac41d3dec6f00379e07878182a3b4eb6b2dfff034ef0d085b51c0799479e079a7e8e77ed8088060f552be819ea9b6787861cfda75b5931b25f6412c066d2400146e8a0ab00c47f3ac143c155830065983037a947c061833aa9560c9daf61f22)).1
private def s347 : State := .scan 1093979925 2167972352 193 2
private def z347 : Certificate := (decode 4096 (inflate 87 0xcd8e83f5e4f6dd0fae3c678ce3179deee600cdaa5c77bb99ae00cbbff0c1705773fc9bb301806fe317d5eee600cdbc78f4c4fd793db7286067a1c1d62ec6f1e1e28089faf27b60f4525eb0a752a47669dd09019f3d50d5745005138056b13dab922)).1
private def s348 : State := .scan 1135788075 2250300416 181 2
private def z348 : Certificate := (decode 4096 (inflate 99 0xdd1febc9edba1f59575c6f2f83bff292563c05f79431ecde2e08eeabf5f11ee1a10d6a3c1981fc2b26f0a780303f328f3c0f34fd1cefdb003da0420d4bf5d8019fae6f797510a8d4ceff0759b78f0f14044fd79383030de55fa60af030634ee7460ad060df02e1060077f55fb20122)).1
private def s349 : State := .scan 6968025 13721344 191 3
private def z349 : Certificate := (decode 4096 (inflate 101 0x18e3830df3a2b82eb1c5995fd58006f2b5d5145631a8a00a81be045637801819b3c3dd0113f5cf6a061d14bd5803cca3ef728e8d4ec2cf3cb8181a68c83e80608568f0c581800060de80b01ef145637a4a675e3c0c7a061cee849e787f9828f879607b022b0053c309318ed3fc2c18c7b3a)).1
private def s350 : State := .scan 6968025 13721344 179 3
private def z350 : Certificate := (decode 4096 (inflate 99 0x55e473b879857ebbace840c7aa1b1729a9006f33cab0046aa6aa56468f54c55e22330661b56048aa3b18780fcca3cf03cd3f473bf68537a870756a5f39ce9dc08c8bf5d8dd0060c87e23f5dcfcb03d7d0033f5cdef2ea29b224f3cffd5db99be085883428c28dd1300de563d4bd834d)).1
private def s351 : State := .scan 6968025 13721344 157 3
private def z351 : Certificate := (decode 4096 (inflate 128 0x3044e2bacb7ffe61460344279118341a5d498530e770293a8b237578a0fddedc4ce2df1aaa21a2033b4c8a107c0fbb981686fe50eeea8a2ac0c780db710f85018795a03d8a7e02b0a744e77003dafd772086c24cf03568ddef17004fe17cda1b02af23b2960c7067aaf70c66905ec6f14572df39298e44747022b1aeb1c5dccee04588aca37e583183036de82ab18f8c)).1
private def s352 : State := .scan 6968025 13721344 149 3
private def z352 : Certificate := (decode 4096 (inflate 117 0xf0f0f214de8d8c50eaa55a42e5a9d854e28ab2ed3c070da731bfaab66d3cc706965a202ac030f4ab22334a31338b7c6aa8869842e311885c7e3b09c5d7ac7169f7bd06069dc3e09272b8168f8eb7ffe61460344279118341a5d49855427d0c8ec6deb0493b1b237578a32cdabe45dfc356306d68b7c60a3e4e5c23d60f2fa81aac3e55)).1
private def s353 : State := .scan 6968025 13721344 127 3
private def z353 : Certificate := (decode 4096 (inflate 153 0xd71b781f091844c010e034b2b71ef1b022116065200063aa20227628b42e697c8e4b8193731cf401fb604f801178545c313e8cc180d54401822d10867c20d266000e20c0005e407238342807109a5a2032f926615ccdb907e28b00fb7501213c3c5c283033c037500f0007a5648d1f0f2e85d70ba07ac53a956461b65d50183b301806edc581ae01bc48028f2a9f83eee60062d57f5720e9e638373fcd022d3bddd1f898f57b082b1bc0f8c)).1
private def s354 : State := .scan 6968025 13721344 97 3
private def z354 : Certificate := (decode 4096 (inflate 187 0x1edbc7b604446117f340958dfac03061159466aa2009cca9000cc9d2a120c86d7a8b62b7ca5810c8e4ba4b2c88cd83138a73025988184cc00deed66156ce1fbdccebc78bddd54356b9dee6146b806f121e03eae78a41bc3c1b8f8f1eb084651d8c78f4c72320692c722d2530182138f8856e2d0a18002d400185ce4382005a81806aa20030039948c076482c1e48ab598fdee675e01dd5035927dba8f830dd00ded4bc0791a06b8214c15e1e0df54d141d85943787aea6060af00cf06301d02e1460c0df4906b8d8678066fe105a47fcc0f6c)).1
private def s355 : State := .scan 30707709525 60971153152 271 2
private def z355 : Certificate := (decode 4096 (inflate 80 0x8ae4f6dd0fae3deb40841e83eee8f4968dfaf8cd4df40841583193db743eac147cea105806000c60ceb6b2dfff033d6110e9cfb7133863c53ee0c000c2abc8bb8f64480aaf22efd8821830f2083430df3a2c5d99f0241c1acb22)).1
private def s356 : State := .scan 32607155475 64704080896 241 2
private def z356 : Certificate := (decode 4096 (inflate 73 0x1ebc9edba1f5954499f86841d03eee8fc4c07eef6e2671313d50e0eac9c55a15e0c7cfa4663b642385a8857831f3e0c54e03078f80e19b6e81853d2f8b003ed800f58560c0bbeb347404055659c02c55fb122)).1
private def s357 : State := .scan 40204939275 79635791872 163 2
private def z357 : Certificate := (decode 4096 (inflate 86 0x22b93db743eb2aebca580cf87f18aea1a3c2987a0e1eaf9177f0d920b7d76d3c194688c4fd793db742828fe32ea8f11d0ec3dd6d0c59610560018ef55dcfcb21ade83ac2bd06947467e03c6410b1068545c0c0f81202421e80ab0603d2aaf61f22)).1
private def s358 : State := .scan 316574325 622154624 157 3
private def z358 : Certificate := (decode 4096 (inflate 120 0x349725a0e1eac7b02841685eee8b5177d348e44627eb9ed40c3a283ac03188f25764207557de1600c9681bd055800e18c6e53d675129319d54ab3d585614e0c6eb43b0b001acb222c41b8fd48c87ad6ab8580325491ed0901839c594ad551eff208868301b65329c0cdab422b6a401bcb29622a37552b5d50355c82f919bfb01ef03a803cdf42)).1
private def s359 : State := .scan 316574325 622154624 127 3
private def z359 : Certificate := (decode 4096 (inflate 105 0x6090f5b596fffcc28c06884318f52bea12e40095edba1f59575e534a0f76afaa8b907e06ac944968d1189faf27b6e81851f42841655eee8ff92bb9fe481a773a841f17ebba406375a1d87b9bd1483bdb280386f3af728e8cfecb228b8027fd48c83e01044060e1b4e6354e98b0af4186f1463cbd8f6c)).1
private def s360 : State := .scan 316574325 622154624 97 3
private def z360 : Certificate := (decode 4096 (inflate 132 0x909e1e2e141819e10cda8301f3a3737ddd50acf8e2d9aa500ea6aa97b217edd400c30110ef41a33458dbd6105a33d62bdc9bb78a792b9dc3e107f0fbba3f135fc20b20f7733c36c38686d8e8fa44ba0d19a2c6e6a7ab5ac95f9c185bfff30a301a21196ac20e69f7754001abe45dfc356301853d4383abdc74f0057fadacb7ffe6146031ea997d645caaa7e80cbdbdb1778f00f6c)).1
private def s361 : State := .scan 493976475 985048064 823 2
private def z361 : Certificate := (decode 4096 (inflate 118 0x311fcecaeb33e01d226060304d3d10a88d440117fde8e75272c18e4a0c9bd18018aee032b30684fc22bde004677f22845122a30effbd0d0601d22150cb70623c060f416fb060062bb80cacc1a13f08af78f55283b0c0003f7a1a0c03a442a196e0c37a03076180e4a60930c22718acc2fcd224341801138c565eb3ae149b9aab079be8108)).1
private def s362 : State := .scan 493976475 985048064 751 2
private def z362 : Certificate := (decode 4096 (inflate 115 0x566200392fe76966c481a60609ab024d0ea5c7a2b7c95dc27b0b94d38c2ea82c1e48ac034400725fced2cd89034c0c1356049a1d4b8f456f92bb84f6172984985d54c83c9157331800061c1d4518018aee032b30684fc22bde0046691fb8a81ab9229395ac4c0b3ea28c00c5770195983427e115ef00233488530dab0493a01bf86)).1
private def s363 : State := .scan 493976475 985048064 691 2
private def z363 : Certificate := (decode 4096 (inflate 129 0x15440302260ce64dc60189c70ebe00183023f0e9ec58190688446a338934fe0d4e004840749035660dfe1845650069dc3e09ad2b00c0725185050733184f80121d555a21239ab021970efce24d6e9b44f94000c47cc1fb9a44c31cd8a4be0f2455f7c0710860300d1586e7f340cb8c324c3089c62b30b974540d0aba01a5a00ad47e5480870186f0197c1e48ac0c185eb42)).1
private def s364 : State := .scan 493976475 985048064 661 2
private def z364 : Certificate := (decode 4096 (inflate 102 0x1811f304c659296048c07d5c9e771d29898021c069656e3de3604422c0ca4000c7544044ec51685cd2f91c970326e639e800678c846b4b2d3a3800601891d2181318800e4bf9da59b1206981826ac09343a971e8adf257709ec2e534e304323a189f003070da242d814d846b4ea4fac3050f6c)).1
private def s365 : State := .scan 493976475 985048064 631 2
private def z365 : Certificate := (decode 4096 (inflate 113 0xc301c42180c034561b9fcd032e30c930c22718acc2e5d150342ae80696802b51f952021c068548c0063835a9812e000029c6001c9460c6b454a0f986ea7f38306044c19cc9b8c03138e1d7c00306047e1d3d8b0320d1088d4671269fc1a9c009080e9206acc1bfc308aca33551004e65480060f67508d695998ff5dc186f6c)).1
private def s366 : State := .scan 493976475 985048064 607 2
private def z366 : Certificate := (decode 4096 (inflate 110 0x24a300c4e3875f000c1811f874f62c0c8344223519c49a7f06a70024203a481ab306ff0c22b28cd5440139952001993a50606f4c83e616017a7862180c034561b9fcd032e30c930c22718acc2e5d150342ae80696802b51f952021c068548c0063835a9812e000029c6001c94615e183187b42846b5de3f775403f0f)).1
private def s367 : State := .scan 493976475 985048064 577 2
private def z367 : Certificate := (decode 4096 (inflate 109 0x391d9abe00183023f0e9ec58190688446a338934fe0d4e004840749035660dfe18456519aa8802732a40033274a848300c33c64235aec5fbba3f268f8623d60cd513bfef43418074885432dc188f4f460c6a71824c03918325a189818c0d25604363b19a2c2401499e8c0317401c2d86d59d4235ad05fbb98f6c)).1
private def s368 : State := .scan 493976475 985048064 541 2
private def z368 : Certificate := (decode 4096 (inflate 148 0xaa203b80cacc1a13f08af780119a47ee2a0603462675b970023e038631a7f15be002276291cdb1f0aeac28303d916b562bf773031206981826ac09343a971e8adf257709ec2e534e304323a189f003070da242d800096df23f3f99cb8011eab8019e55916b4b6eba3cb4619aa277fde868300e910a865b8311e9e8c18d4e304980723064b431303181a4ac086c76334584802933d18062e80385cd03150fe4235a7057bed63c0)).1
private def s369 : State := .scan 493976475 985048064 463 2
private def z369 : Certificate := (decode 4096 (inflate 120 0x8aca33551004e654800664e950906436bd45b15be52c00c1bf0d272d3c5febba2ce581150301a3133adcb8011f01c318d3f8adf00113b148e6d8f8575614180301a41060c19fb507923741f4f3043bbf4885432dc188f4f460c6a71824c03918325a189818c0d25604363b19a2c2401499e8c0317401c2e681895cd2663da16b4d0efac01ed304)).1
private def s370 : State := .scan 542564325 1080375296 541 2
private def z370 : Certificate := (decode 4096 (inflate 104 0x92d774f2cc446a0d3495201811f304c40c7ab0c1d611885c7e3b09c5d7ac7169f7bd07107af18ad1899cb6270b91c3a1b35305c6b9082b4e63b09c5d7ac7169f00c029e80c1e3f7085c8e1d0d9a981eb224045eefd3acccfb1043062235069a4a97b862b6a62bd3ac9ea86abd067961131eaf61f22)).1
private def s371 : State := .scan 542564325 1080375296 457 2
private def z371 : Certificate := (decode 4096 (inflate 120 0x8d5510d3085c62310b8fc76138baf58e2d3ef7a0e2109a54e461c10c46e82ea8a41e48ac8506219eae2c2a155196c4e1723874366a60b8c268283998c27c0090de060c69d9561127e10600d3085c62310b8fc76138baf58e2d3ef7a0e2109a54e4610bf34020927434c018008542aa32d89c2e470e86cd4c17184d0507331bc525f0756006b904)).1
private def s372 : State := .scan 542564325 1080375296 397 2
private def z372 : Certificate := (decode 4096 (inflate 117 0x120a4c2ba706b1db6230ef7a018113067326e300c4e3875f000c1811f874f62c0c83443035c914224ea81fbb986039041a1b20a4c2ba706b1db6230ef7a018113067326e300c4e3875f000c1811f870187b868449cbe77ac48e5326b1c274e068c42ed40c86c4c31760c48e90c098c400725fced2cd890f54a0f2455bdae40c18185eb42)).1
private def s373 : State := .scan 542564325 1080375296 337 2
private def z373 : Certificate := (decode 4096 (inflate 139 0x5c6134141ccc613e0048755568848e6ac0865c3bf38935ba6d13e5000311f307ee695d064f6350b958624c00065a22907cc3b93f9cc381a15509f4323b5b918300d953030e3725606e23f9d95d667c03a44c0c0609a7a21511a88022ffb898021b68a66616a47a7c1a5d109a556173c8f980610a6180e210c0601a2b0dcfe6819718649861138c566172e8a81a1574034b7fb9857846e40c18185eb42)).1
private def s374 : State := .scan 542564325 1080375296 313 2
private def z374 : Certificate := (decode 4096 (inflate 112 0x659abe00183023f0e9ec58190688446a338934fe0d4e004840749035660dfe18456519aa8802732a40033274a848321b5ea2d8adf2960432392e07c0a4fad3f8beb0c001c42134a9c8c383a8a300315dc065660d09f8457bc008cd23f7150301a3133adcb8011f01c318d3f8adf00113b148fd940846b4aeac7faec3f0f)).1
private def s375 : State := .scan 542564325 1080375296 283 2
private def z375 : Certificate := (decode 4096 (inflate 121 0x13396862606303495810d8ec668b09005267a300c5d0070b9a062573499c621230a50021d0ca8cf613c5e88623e6089802138b9a0ced908d6959087f7747c070caccf8074898180c134f442a23510045ff713004e2f7299ab1a8b25abc2638068500231339c8c22116887facffe0c062590adaf7e1b1d91800611700032b5e6c349f5a5b35d1c6f6c)).1
private def s376 : State := .scan 591152175 1175702528 373 2
private def z376 : Certificate := (decode 4096 (inflate 99 0x43b1338b7c6aa8869842e311885c7e3b09c5c706f14922c3d5e29e4ac310cf5716150aa8cb62753b5c1d86039298e61460344279118341a5c014f50e0f1f87558c1b5a2df24d13b42aa0f31a2c30310cf57146061755ad590a0c433d5c5187f3a418035510d450c07a86ab99ca2d308)).1
private def s377 : State := .scan 591152175 1175702528 313 2
private def z377 : Certificate := (decode 4096 (inflate 113 0x1f99e4ac310cf5716150aa8cb6270b91c3a1b35305c6134141ccc613e1ec224eb9c883273f59575e53dc8ace63f1dbdcba2134aac2e791f300c214c33d4be48b017e721d899c5be3554434c217188c42e3f1d84e2ebd638b4fbdebd87c124e5973d62aa00b7ffe61460344279118341a5d49855427d0c60a35d503922c5eb42)).1
private def s378 : State := .scan 591152175 1175702528 277 2
private def z378 : Certificate := (decode 4096 (inflate 104 0xf5716150aa8cb6270b91c3a1b35305c6134141ccc613e0048755568848e6ac0b45860f2473afdba86884f22306834ba930aa84fa191dadc8c1806ca981871b92b03711fcecaeb33e1ef1a4e87c8c97c356306d68b7c935774f2cc446a0d3495201811f304c659296048c06181e95611274ae441bc0)).1
private def s379 : State := .scan 591152175 1175702528 223 2
private def z379 : Certificate := (decode 4096 (inflate 161 0x30effbd0d0601d22150cb70623d3d1831a9c609300e460c96862606303495810d8ec668b09005267a300c5d0070b9a062573499c621230a50021d0ca8cf613c5e88623e67b5c9330f72fbdccebcedcfbde838842695391870751460062bb80cacc1a13f08af780119a47ee2a0603462675b970023e038631a7f150c0795507cc2d94f4fbaf6ef926aee9e59888d41a692a403023e6098cb252c09180fab93cee3a5313004380d2c018f4ab228449d203f7731dab40)).1
private def s380 : State := .scan 785503575 1557011456 205 2
private def z380 : Certificate := (decode 4096 (inflate 90 0x19e78baf2c3c188fe77ed80887787b8684174deee600cdbc78f4b1f88f08be4f6dd0a0a3f8c83bd37a28ab1ba0243bf2ca050eaa59862eaf031f473bf68530ec9075607879091867e58061bd863d25a34603d05584d376dea62ae4a0c30a7954ac19b6ed322)).1
private def s381 : State := .scan 785503575 1557011456 157 2
private def z381 : Certificate := (decode 4096 (inflate 117 0x60a55dfc356306d68b7c935774f2cc446a0d3495201811f3033e45277f6440dacb7ffe61460344279118341a5d49855427d0c8e80cf552922ade9723c06dbac7c28006eaa5923fba306057fadacb7ffe6146034427911065a2292fbe822e520858de28d8eca618ebcc84968dfaf8cd68933e6cbe0ebc07e72511063c515600b91bc3f40)).1
private def s382 : State := .scan 82607442975 163692745216 151 2
private def z382 : Certificate := (decode 4096 (inflate 90 0x278de80abce74fabf286067a63d7b280e4c406fda6f7650d06977bada187afd0834703797510ac3dfe5eae3bbde2e00de797510a8d3d610765faec011aea6aa300f87c88b063836c3dcde97c7e2603b04c81f402b00e473667ceb84188d9857b02300c3b108)).1
private def s383 : State := .scan 834091425 1652338688 191 2
private def z383 : Certificate := (decode 4096 (inflate 103 0x4a341507ad00bc6ff998ff0c171b1d1e787867f9376d20f78c715faec070c6360a62f5a015dd7853c0180e9edbf9eebe9f75b61267a1c1d5803cca3cf175edf473b268e0cdab082b7c0029e8a2ccf00c30e8966033d330c1db8eeaa3165e903c3d06bc0de06ab8a8180f14560c0181e80ac1eb22)).1
private def s384 : State := .scan 834091425 1652338688 151 2
private def z384 : Certificate := (decode 4096 (inflate 101 0x30f063fc716cd52ab70d9052615d38358e3d53a1c915694b90326f0af063fc716cd52ab70d90526143037c3e4e7b0fbba3b66d5f22efe1ab1836b45be3051f272e11eb060184cbfacceca621779f64e921911869fa2f59d16ddff333f107ae3679e01966d5f22efe18d9be1fc67751c3f3a)).1
private def s385 : State := .scan 92713715775 183616136704 151 2
private def z385 : Certificate := (decode 4096 (inflate 87 0x45461c9031ea0aad31d3f27b68c1eac2af61d3e139f96436548ffa3068f0a61c379fb4eb0c0df087351c0da1d87ba3c7a83ab4aef78b8027fd4d5462cb222c45651a0e1cecab22897fabb738b8ced3043042a55129dc00c03143aa9560c1e96dab08)).1
private def s386 : State := .scan 103403042775 204683454976 127 2
private def z386 : Certificate := (decode 4096 (inflate 90 0x79289b45f27b6019ea5ee8eca00c11dd565a18cf2ac88ae7bac44627ebc9c1818614f4065ead5bbde1d2cba5ee51d1ceb050eaa83be7280386f3af728e8e77470084448014688c4fd73da8187452f56002391189fae7acf87c1225feaeb181f402c523f908)).1
private def s387 : State := .scan 1028442825 2033647616 167 2
private def z387 : Certificate := (decode 4096 (inflate 103 0x6375a1d842c6eaa97ab1cfdd9f6fa691c88c4fd76497b9b28603059f9d7b94019eb224c305dfb33c07b081e781e3b751ad5a2292f5600f65b98499fb4ac631ed80f01e63767db8ec641f223071ec06782b35c0180f6103cf03c3c0c6d5a01600d840f3c0f03781ab0306f2aa6d9e1e19b5a9b04)).1
private def s388 : State := .scan 8097975 15887872 163 3
private def z388 : Certificate := (decode 4096 (inflate 117 0x17b8f6cb733b804113138dd4d9828d75415980c86e2e2e37a9330c18d780f01f995ed00b1109a760ac63d99e03d14560600c1e80ab1bc0f9d15a3115c4060df4040474061e80aac18617540d66006059c180f9d18250006f40560c6cf2cc0018dd67957200c5353d0166182321e552b18c7b61da5067a66e8958006f2b5d6314f3d4df02)).1
private def s389 : State := .scan 8097975 15887872 151 3
private def z389 : Certificate := (decode 4096 (inflate 174 0x231ae63f9f360740b9d79cb03f121750b2c88be8f773053df860bbf66780f6103cf03c3c5c0c6a9aabef20ead8b79ca9dc88cd1586e2f2549b2c1131d5b14ae423dc319861843c0780e9edbf9deb042c4438e0c37d00b28c7ba05c1901e3d67483004d18d3b8126e683d2a98dab422c0c0cfc478610f01e03a7b6fe71e4ee44808ec371792907620859407e7111983303f9044c756c5bc3d549572e6f1ed80f01e6347aefa115a6c0c8d9be7498679e03c074f70106009a37a28ab1ba00cead75531634d)).1
private def s390 : State := .scan 8097975 15887872 137 3
private def z390 : Certificate := (decode 4096 (inflate 123 0x18251b2dcf3f68f5843728e0c86e2f25a0bcd646f7d4cd3e71bad0ec2c0063d41d5aa77bc380d15c4792bac67ac88b106e3c2e14cfc345c013f06185d5036055ec8ab061be1fd2378025115c4792bb2103c1d58a7ce43a71bad0ec2163783ab04f9c854877d348e446270d30a35d50197ab3f767e748debd201c379d3b9d162c603a9aa9581e82aac6f69)).1
private def s391 : State := .scan 8097975 15887872 127 3
private def z391 : Certificate := (decode 4096 (inflate 159 0x42b87090c37bb4ab305c8c1a6d5460f56b7be50de00f2576e71719b56447a5faec62bc07e651e78baf2c3c788fe77ed807ad02108aa3ea5e03cc6ecfb6c75e1e0c725a36f5bd4383b47280c37eccf01ec2079e078edb7819b4900051aea8a41d6e9f6ea3dab02304478fd4d503e1092a383311e4aee7deb087e51e2b88f2576e71719b56107b1faee900c8bd8b79e50c76244808ed8b7982988ded6ac88e8658f59d158006383300df0f2b555ef0197b30fa55)).1
private def s392 : State := .scan 8097975 15887872 97 3
private def z392 : Certificate := (decode 4096 (inflate 180 0x7ba0060c3f7a1a0c03a442a196e0c47a7a3063538c12601c8c192d0c4c0c60692b021b1d8cd161200a4cf46018ba00e17340c4ae69338c424614a0043a19519ec278bd10c47cc113001ea5f24cc2bc1b723c7a58d0b8b66a955b86c82930ae9c1ac76d88c3bde806044c19cc9b8c0310d3d41e48ab155c85eea81aadd79c61805c2830c038ff3a3afc98d849cc76138baf58e2d3ef7a0e2109a54e461c1d4518018aee032b30684fc22bde0046691fb1eceb5a7447e158fe71fd32620361c343afaa1b35c007d13300f6c)).1
private def s393 : State := .scan 8097975 15887872 83 3
private def z393 : Certificate := (decode 4096 (inflate 159 0xc02bc3c3c2267806b85180f9cb01bcaa559f2e55501cf2260c9dce8b8a7ac539819dfb0c74505697650030dddb677862da1eb134dddb6770082201810d60427067aa1ab21506061857b3a43000303d2a95806d537f18ae43c2819e1e8edc581ae0854c419538a2b9674fb18c39206b4415668fce64f6d18a9d855823a798e0d2ef75b6772248646412c066d3ac37b0ab271568579b0c8692d1b2d3ba115ac5839cb7a28ab8300f7fc21ee8a0b076f6c50f69)).1
private def s394 : State := .scan 8097975 15887872 67 3
private def z394 : Certificate := (decode 4096 (inflate 190 0x31bb3edb1d19108b443fd67ff060312c856d7bf0d8ec8c00308b800195aad44e7a308b80e4a60304f5bd5283c9156431fe723b28cd5440139952001993a5424190daf516c56f94b02191c9749659119b062714e604b31030998019f04d69ed8f477dbd680715faee16780f555e14e6f0f06e80601e0de0c03a3e2a3033c0e0ead0bf75e3e7cdcd8317b94cd58d4592d5e131c03428011899ce461108b443fd67ff060312c856d7bf0d8ec8c00308b800195aad44e7a308b80e4a60304f6d57389803530b03d32499855af07f9c1fce8b0cf7731d3f00)).1
private def s395 : State := .scan 30368724525 60308195584 271 2
private def z395 : Certificate := (decode 4096 (inflate 87 0x4968dfaf8cd4c2bd9d42189919ce77ed808877a0d3b81420ace1a38c01966d5f22efe10f50e0eb0be473f58e88d45eb08e130357c8bb81b9b1497b0c000cd2ddb49ec911622bacb7dc5878ce900e7909c78187b3a2b5666630e6c0d593c19b54df08)).1
private def s396 : State := .scan 40352962725 79867610368 157 2
private def z396 : Certificate := (decode 4096 (inflate 78 0x227ebc9edba1f5952f601c62e3bddd1f63797510af063e7c18a9c160ead1bbde1c0692e4b41c3d581aa703be8969f06e3f53551807c3e1117004ffa9781831ad0aa97b02af7b947469b042c18e0db0061be7458830ced322)).1
private def s397 : State := .scan 42849022275 84757464064 131 2
private def z397 : Certificate := (decode 4096 (inflate 76 0x905ed870de7ed3adacb7ca677428415dd758d0ec3dded0f5320eae2be700da1d87bada181bd0e0eac4bbde1c068ae23c95dcf87a03075601b65b9e7d6a7655fa6a401bcc14c46fda5800e18c6c137a992b9a7f3f922)).1
private def s398 : State := .scan 416009925 814975616 127 3
private def z398 : Certificate := (decode 4096 (inflate 94 0xd60874e375a1d8030c76c911f87ebb0045b83cebdca37f222c41b71c785c29bd2f567eecfce9dd09011db130ffb5003ab5d56161ce2b7b89a0306fda8fc761ac600a1ea516a2c66fec033ade86ac0044faa033d50d5748061bcaa560f4515749079553d01560c0df40)).1
private def s399 : State := .scan 416009925 814975616 73 3
private def z399 : Certificate := (decode 4096 (inflate 124 0x601bb71606b8060de7807def1700062df1aaa2180d68ed2ac95720063fc716cd5283d0197b7fb3129318e0dafc4ce2df1a00a79557d0a5cb04fe83ba3283c78b80cebcc680031f19ad1267299358c303781c1d5ef3a79818d1885f0f57c8bbf86ac6037c8a105c03bed64fda119d198d004de15e0c7f8e2d9aa556e1a1eb5df5b1721fc3cb2ef0601dab40)).1
private def s400 : State := .scan 416009925 814975616 61 3
private def z400 : Certificate := (decode 4096 (inflate 129 0x1108b3c29cde1e0dd00c03c1bc180747c54606171cc4183c18736a5077ee50183037805783140b80f0630606e3f139901e02ab235ca6146feb597edd4300e132a8933e74574ad1e7b0afaca97b862eb9eb17ec7446a23033d8562cf7bcde797ec7446a23797bb7b28031c1b5f899c68e44aac8c5615cca55dc7b422c5db483da01822d5443c055830a6c8a10651faec7b4d)).1
private def s401 : State := .scan 32269300425 64095286528 271 2
private def z401 : Certificate := (decode 4096 (inflate 80 0x1830357c8bbf847a55841ec3eee605139376f1431bd0183bebb286004af6dd0fab3e01082ba468f3d8d003ed808852fcd0ffa4279376d27b201f40c4e7c18f9f1eac2ab007831f3e3d586db18848c18f439a63f3cac8630ed922)).1
private def s402 : State := .scan 35443329975 70298056192 211 2
private def z402 : Certificate := (decode 4096 (inflate 83 0xfddedc4ce2df1af661a10720fbb9800685f0f57c8bbf8636614f5860eb007bde2f0ae7ed3adacb7ffc0d3be315b05aafd4ee1f22306d3adac98832b922434968dbd89d4e5f1f01c336c7aa62c24d0a8d1ea86c3000307a552c0f4df08)).1
private def s403 : State := .scan 38617359525 76500825856 163 2
private def z403 : Certificate := (decode 4096 (inflate 88 0xc9edba1f59575e534a0f5ae0ec2eca1a0da6d57ebe33530af601c62f3bddcc030a1ba9aafd638629e82c1d70df6ec48014688c4fd793db729eb3a84203070de7ed3ac3033aaa0eacc3f97503037c88c10a954483003feac0311fcf30c00c1d12ac1f08)).1
private def s404 : State := .scan 529004925 1033794944 97 3
private def z404 : Certificate := (decode 4096 (inflate 173 0x63c4af6dd0facabaf29ee454006f2ac8a10730fbb99e783001a4b92d070f563d81420b42f7730e710c8ec371792d0542cbf471d626b21df4d23911898186f0197ab25b1ed96e6126ffa53831ba9b68e84609400268de81ac242dbb4fd0f0cf3c18007d5b16f3ca188d9850f0183abd4ef78748f991d86e2f2520b24be6913ead8b781eb5ac34f15c457e77864341a1ac600a1e06ab900603d0161cee1f042cb8c193990c634f15f3501010e86e795749e6c0561a39d158315a9d98dbcaa561edab42)).1
private def s405 : State := .scan 529004925 1033794944 61 3
private def z405 : Certificate := (decode 4096 (inflate 149 0x181bf12126f00af22230604a59f0259e44010b9741a33450f41556b2b95579177f0c6cc28780cbd97d94044c0c3f8a7ddc34f183c3d0f08560f18565ed1ecd29ee0051aea82ab0374f304a90283bb78a792b0c430c2bd80420b067ac4279376f14f256180c19e99075638e9e6302beac2ab6dbdcce8cc680d8738d2ddbc53c9586219ea6f532fa14b9443f5f19ad12672989da78cecc883dab402f17d761e079653ebb183d8c3c0)).1
private def s406 : State := .scan 39989118825 79273981696 193 2
private def z406 : Certificate := (decode 4096 (inflate 82 0x619fe4ddbc53ca8185d50583abd074fb1ec3ddedc4ce2620c3d5860ec7ca77e1bcfda75b596fb8b0dabc638afd77570044fd793db72860678a41e3f1301fba3d53ed2ae2b9383030df869b9833ac143d495725abda4ad09a6af61f22)).1
private def s407 : State := .scan 43922474775 86945657344 157 2
private def z407 : Certificate := (decode 4096 (inflate 79 0x483d793db743eb2a89305d56b83b7f2806f2ea215e0c7f8d863dc3420be6f7745a0db9e7ed3adac989ea877d72d3e0dc7ea6ab2d0c6f40efb0b0064b41c3bfcbd58008e44627eb9eb0cf56155d5c0113f587a98b0a737ab922)).1
private def s408 : State := .scan 47855830725 94617332992 127 2
private def z408 : Certificate := (decode 4096 (inflate 92 0x1867f9376f14f25618864383caa97df421720c4463fe4aee7f923d9d420e8bf5dc56c5bcf2ea2151acf5f40b4f86e2f25a0e1860678c841659eee8b5177d348e44627eb0303e1f22304a001348e446270d30a35d56155c2c0192a4bd6806086fa33cacc3bdab922)).1
private def s409 : State := .scan 655559325 1278612608 97 3
private def z409 : Certificate := (decode 4096 (inflate 94 0x63c31ecb73cfda7586f0383afd3edd4f0c1811584c4fab6295c847a55fa30eb1e89642a43be6f549595bdc31e991f8ec35bd035844c7abd80410b2e3064de717edc4d019e6913028f28aa20e0d817ace9010e86d94b106f3400c28fe960c001888b0daa9e8a2c3473a)).1
private def s410 : State := .scan 655559325 1278612608 61 3
private def z410 : Certificate := (decode 4096 (inflate 125 0x10d0f062232aebca7b80fc32f72203bbf86ac60da8f4ab223e17ddcc0bf7c66b44998c066d5841b53eee8b03377edc4ce2df1a00a3e85086a644028fd14157cbf3b035cebcc6ce70335a24ce53263183e1f223d17ddcc386c3387abe45dfc356301850f2f83ab507b13f5497e3f3b03c7a5733fccce874f0c186d52fa0e8f8d00bea06ad27b751e07558c5c3c0)).1
private def s411 : State := .scan 769684275 1522347008 179 2
private def z411 : Certificate := (decode 4096 (inflate 104 0x8f6cb73cfad5a229f797378f6c0780f31bb3edb1d799092d1ac9075600f65b9e7c459e559119866de03a05cebce581f883d71b3cf00c07c024483004d2391189facf56b66b80301ec2079e078edb787837ed30066de3c7a58fc4a1ab218c68c6795637404877e5940a01bcaa563181e3d2a961eb04)).1
private def s412 : State := .scan 769684275 1522347008 137 2
private def z412 : Certificate := (decode 4096 (inflate 108 0x31f473bf68537a032f5e03fbaf0f86838709c1e7a5eb86fb7530cfcca3cf175e5878f6c170677ed80884ee85086d51c36c0cd9e3d2c7e23c5cfe7004af6dca19b567508312fd760603a05cebce581f883d71b3cf03cb36ac0dc0841785eee8ed8b79e50c5d2d9222e0bfe70dc5e4b41799b33e105d67fccfb3a)).1
private def s413 : State := .scan 769684275 1522347008 97 2
private def z413 : Certificate := (decode 4096 (inflate 172 0x3c4a69c6086474313e0060e1b4485b00012dbe47e7f33970023d570030253cca546eb357848627350005e0c75441cb273509f00180c0064801917034827b11d4c800732cb48e4b2631d8217eb034f46000184a90183b14680c3d916b75a56421fddccf848624748604c6200392fe76966c481a60609ab024d0ea5c7a2b7c95dc27b0b94d38c10c8e8627c00c1c36890b605920f985b29f62ef1e0053d849cfb71338b7c6aa8869842e311885b7a03247d76500c0aff5b5931063d6445f43e143f3a)).1
private def s414 : State := .scan 57910125825 114467062528 121 2
private def z414 : Certificate := (decode 4096 (inflate 76 0xaee7f9376f14f2573b87f18febf5ddeb1792d070e13831ec0a1082a3c5711e4aee7c0d5380c1d5e67ce6e38fd4d55fe0efaca53831bad0ec018636afd0070de75ee516482ab223a1031ea86c0abcecaa560c33e0122)).1
private def s415 : State := .scan 838611225 1656671744 157 2
private def z415 : Certificate := (decode 4096 (inflate 111 0x30c6c7f3e6c0e8173af39607e20f5c6cf3c0f03d7d24d3c66c7479e332bc0780d9fae6f03c3df8cbbc2cb222c41a3db2dcf3fcd009116501f9c4792276897b30190dc5e4a935c8219861843c0780e9edbf9c794d8216221c7858dea4ab18a79e03c07e651e781ed0906009a470629ea1aac6e8030642fec01bacdab04)).1
private def s416 : State := .scan 838611225 1656671744 107 2
private def z416 : Certificate := (decode 4096 (inflate 98 0x2abc8bb81b9b6b5714f62bc0659b57c801fb21084c88c00c336f1e3d2c7e23c5cfe701caf6dd0a0a3f8cbaa3e8761eeb6c24df028415957850006373cfda75a146f9d421c5476f4561b8bc9682f33661da6105867fccc6de07e4006c0cd9e3d2c7e23c5cfe700543f9085a51cfb40)).1
private def s417 : State := .scan 1114319025 2193970688 103 2
private def z417 : Certificate := (decode 4096 (inflate 110 0x1bdf860bbf66780f6103cf03c76dbc3cf4b05d5075a27dba808b7079d7b944418f075b87dba9b6031b991d86e2f2549ae488c43f5d8c00c78f4b7879ae63f9f360740bbe4460c0f323b0d630050f6b660300d80e0bd6086678522272337ce8ac630f0f3b6de0f40d5818dba3cf2ea80aac0c7879da500de558c5df86)).1
private def s418 : State := .scan 11487825 22387456 103 3
private def z418 : Certificate := (decode 4096 (inflate 129 0x14b98c1a3db2994e06f0197af83edd4db02dd0e9c6ea6da32ac89414760065c6de079e1e2e7e23c30878b24155938bf6e1bd0556692590a90cee80595e72a516c4c31d1ff8c61832e3d2a95818f54f3d68456060c2414b98c1a3c0c37e1a1d238319e02ac019e9587b6ad00b2bc0006303cc8ebd680560c569bcab0f50d673988d473cacd26fd36c1754063c7a558c5cdc0)).1
private def s419 : State := .scan 11487825 22387456 89 3
private def z419 : Certificate := (decode 4096 (inflate 120 0x3018ef55dcff26eda41ef18e2bf5d8324b92d070f56061ecea10785faec193785cc60d1ed96e613fcfa08eb1e89642a43be63c15613590c6406d5a020227d5feaae90f537c3fa460306e38fd4bc0c18d3b2ac20da3f5d8cdea60864761b8bc9681873b87c8971478d002511584c4faa03dff48315a98c19bd14558022d7f6019d54dea92ac6f69)).1
private def s420 : State := .scan 11487825 22387456 73 3
private def z420 : Certificate := (decode 4096 (inflate 156 0xd730e633085c62310b8fc76138baf58e2d3ef7a0e2109a54e461c1d4518018a67f1a4e616fbb9874b8b01b80712ffccc1168877a0d19a2c6e6ba9964b64d5d8bddfa759998180c0f87c124eaec887e28be1f9d878317018e4766d5f22efe18d9850f0583af41ef733a1bcba8857831fe38b5378c576dd6239209c6eb43b0b01ea0ead13bde1d23e64761b8bc97620858987e7115fa6c10b106dc4d0183782ac226008e302ca60941e95ba297acc3f00)).1
private def s421 : State := .scan 63606203775 125544520192 97 2
private def z421 : Certificate := (decode 4096 (inflate 87 0x62abc8bbf86ac60da831eb3a8432b223c31c968dfaf8cd68933180cf19c62b1868ef14300031bad0ec3dcc3b64213947945510706dc71e170ad1c03e9598347b65329c0cdab223042a43be9a47222deb5c5a8bbe9a37a86ab900600dbf2b60ed322)).1
private def s422 : State := .scan 921097575 1816994816 131 2
private def z422 : Certificate := (decode 4096 (inflate 111 0x1823b0dc5e4b4150a9c525eae13f7631a78ae23c9130c0de292f5631fbaf0a444fab6295c847a55912618e8fbafa5bc7b603c0798dd9bd644830f1e396075e3dd02e0c80f29b042c0cd8e8f3c665780f01b3cf6d5a11580738dd7b284989c6e83d4356692173b87965181ecd81d3d039a3187a552ca331aaad1999eb04)).1
private def s423 : State := .scan 921097575 1816994816 97 2
private def z423 : Certificate := (decode 4096 (inflate 101 0x1703c03d849cfb71338b7c6aa8869842fb122841d83eee6047755faf8d4e877d405c8c607e20f5c6cf3c0f00e9e79b0357c8bbf843d6183ac5bedd41deabb9fe4ddb487aa95f51bb15e58b79e5d442a3533b440efaa5d8a0062e36f03f20036066cf1e963f11e2e7f381d550779650fb02)).1
private def s424 : State := .scan 12617775 24553984 101 3
private def z424 : Certificate := (decode 4096 (inflate 101 0x1e8c07068a7ab5abddeddeb81a172e880cdab3ae14847abda019861f08ac2627d507c3e087bf93780030f460217e6804113003fc305de1e1e3c5d5438f45612de81ab34806ec26d803756319ecf59d15818309052f4702e13183d03558dd00039c31e28ab8337a28b39c8dd54cc3db54ad65)).1
private def s425 : State := .scan 12617775 24553984 89 3
private def z425 : Certificate := (decode 4096 (inflate 139 0x321721df4d2391189fae7acf2ac20ea3f5d830610e9c6eb43b0a9c525eecca60c0018c0f323b0d637b20104e14840710e6c0556008b534ac031e95a9b044c424317edc71c1861d14bd919431ecdefc43c72c0ebc7ba05c1901e3d644681faec0738bf6e2680c1bcbd5eef6ea6e69e8c0706a76155b6fba0067879e07b63a3eeb8da947a2b0960a3e8098a5cc47b02333c20d4d330c5de5547d08b34d)).1
private def s426 : State := .scan 949346325 1846242944 73 3
private def z426 : Certificate := (decode 4096 (inflate 116 0xcb8f3a9aafd63a2351187f38c7d5faec7963de797510af068e8108312fd760c9bcb21521df4d23911898186f1497bd32818ad4c60d1ed9019ebd2acc1a3db27ad090113ea83e8086830186eaa5587a032fcb8f018308752e63068f42ed161573bdbbd70342e5c06b440d570660baa86ab8330c0018c0d4e28b060a35d50361c65ab3a)).1
private def s427 : State := .scan 13747725 26720512 97 3
private def z427 : Certificate := (decode 4096 (inflate 136 0x6566172e987e46287b5b5b628c03a7b66f7e21e396075e636c2ab0de71810cb743a70deb0beb62bc0043a97318337a0aac60065c6de079e1ef038f456b85940a018d4d2caf0f543564f58738bf4bad30436fca3400940051aea80ab39b1455cb8195985cba21cd82accf1df9c44ea74c59800ce8f3c0f5df0f300c50f0166035d63781ab2191818e89595c2caf000181baa95ba259805df02)).1
private def s428 : State := .scan 188325 361088 73 4
private def z428 : Certificate := (decode 4096 (inflate 169 0x363a18780c1844fab62de796cb222bb8eb11d84c4fab62de462a70197b1329830006303cc8ec358cf5e9062b531bfcd1bcaa58bbe01043303000c6e64761b8bc90053caafb9869f0ea5cc60d1ed9441bd2f5807dbbd70342e5d30319ea98ac940051e597554958c37540562e1478023a3088446a33ba175c0c7a56baa28b08e8c01e6f87ff0ac6001c35810c90cee7458318300f1455c19861e552aec8acd2030029e8a2c18d6466181860780b35c2eb1baa958f3b2305d67a661bcdf02)).1
private def s429 : State := .scan 188325 361088 61 4
private def z429 : Certificate := (decode 4096 (inflate 136 0x7d4d5ccf6ea1a12f06f405623f3b030606781b30f00f7a99be43170b9d1860da8303d03559dae47b6186df503726c55eea5587832e74784df501746c578797049add2aeb8ced30464e44603f8a31d0c3ca280379e5d442b0f5381c1d785f6ea18311ed96e79fb4dfc2119478d00303cc8ec3717443795644681faeef4608b42e3437a62c26b219dc0901130c57384deb5acc5f8c431f99b4d)).1
private def s430 : State := .scan 188325 361088 37 4
private def z430 : Certificate := (decode 4096 (inflate 272 0x1b3c7ae33c00d8e80899e1e10937878783140b806e860606d80f060a1d00c060185c7310f0f252c03c514f00d70a327d2b0f30c0eab4f0fdef37904241806feaad0c3f7be2a3ffb9a5747b862c245febba44940723064b43130318f4ab2234a1e8f0a8fdc27b0b94d38c10c6f453eec41fbdcc87fb5c1e48af00dc878300f06d860171b05d54355922e460619e2906f0f06e3e3c1ba1806deb5aad5bb1403fe04fb7733f66cf983c180c03780578f5a1158734778a30303747835c0300f06d860171db4f0f08703e66067bc0efafda7edd1afd8115d5ebb1baf0f6c0af3c5c1160f060300d7042a6e308eca27c3d8215dc27f774c418068500231339c8c22116887facffe0c062590ada8022d6593959247f7730cbf8c911714efb591fcaa5717aeeeaf17e954b2830f9f9563033bb1bf0f)).1
private def s431 : State := .scan 180980325 347366656 61 4
private def z431 : Certificate := (decode 4096 (inflate 162 0x27c78318300e86858dd1e7aa930a9e6143a19e11c07c19806f0f3d6087af94f06fd703429bd01626503111679be8486064de172ebfab40ef7870607b3a2c18c180031b54b6d5a115a363030b85791a01b0e706f308fd76036aa7ac2d8a78c24d0e06534ec3f5d8326f068f07a28ac9403e810e8600e70de8a30e1af59d75c0cf537d08ac18864d3d10a6f40d8194c18003181ae15830314f50d5928064e58c1e80ac1828d7540e56f59d15a6a188d0f4aa567a96dab02)).1
private def s432 : State := .scan 23048653275 45806134192 283 2
private def z432 : Certificate := (decode 4096 (inflate 91 0xfa1f59575e52c067c0210714fbba3e00fb60221de834668a03fec1dc3d9434e7db899c5be340147c0a105678d1c6000f6e26716f8d079557d007831fe38b4c81e55841830f20837c66a6f87c10b176f14318f61587abc41837d010d3e0031b7e80679be1f08)).1
private def s433 : State := .scan 25315733925 50238985888 241 2
private def z433 : Certificate := (decode 4096 (inflate 68 0x1867f9376f14f25618864383caa97df42172c16abf5f19a9be85082c7bbdb899c4c7fb7da280289c9bb78b3d078f80e19b6e85057bf484f26eccf87c138525af601eb42405565968a1db6cb22)).1
private def s434 : State := .scan 27582814575 54671837584 193 2
private def z434 : Certificate := (decode 4096 (inflate 76 0x904273fc9bb78a792b0c060df2284159034788f5355faf88f70d0832afd76008d75355fa861be85082c18e0db0f75b6126f2ac20b1068545f27063d4155715c98327742434968c031ed00c0308a8dd54ac1baf61f22)).1
private def s435 : State := .scan 36651137175 72403244368 103 2
private def z435 : Certificate := (decode 4096 (inflate 93 0xc69afd655d794f722b398fc76f72eb24be0ee7eca79e6c09ff5355fa8618dab42841b97ebbbd7e711e4aedce2e3780c1db59496c7b65b9e7c4582ea83ad13edd4044fab62de60a63cd8a4be2d45df4d2391160a7bb4ab900600da11ed00ada9efcecaa5603af61f22)).1
private def s436 : State := .scan 377846775 738808616 103 3
private def z436 : Certificate := (decode 4096 (inflate 104 0x19b78f115b16f3cba88546aa714bea169e6090d6f71c7ea4673d2f5b87dba80874e375a196f9a01223042a43be9a47222c14f4be2d45df4d18d68a62c031889dc3e2e075baabef99405e8c116e0d4ea53489f547b404044e466146baa0716061e9bd4c55de81830fe18066d537954ac036db54df42)).1
private def s437 : State := .scan 377846775 738808616 67 3
private def z437 : Certificate := (decode 4096 (inflate 176 0x870601ae363a1a0d0aa24ce5326b1c26126f841ecbeee6043b1338b7c6aa8869842f2c7aa1c1d5af3a7d8f57c8bbf86ac60dad143003c671945910057fadacb7ffe614603442783147c8a106d0fbba56c7a6c88bedf5d8799867403c23b108f4c28c06884f22306834b8029ea1c1d60afce43b1338b7c6aa8869842e311885b3f0d0833a7ddddce45dfc356306d68b7c9344e770fe31d93eee8b03327b6e87d655d794f722a0037c9d719100b7ec2b65f9d8783c1ba1a9a6ef9300f06f2a958c0674faac7bc0)).1
private def s438 : State := .scan 33644996325 66807508768 271 2
private def z438 : Certificate := (decode 4096 (inflate 82 0x1966d5f22ef0d30a7a070776765019fe4ddbc56881c1d86006057fadacb7ffc3d1483ac2f91cfd63862878a4bd6126857831f3e9d95644860048e1dd0a0a3e01042c457596f180c74505b6c6212306f40d600c18185d5015843bb122)).1
private def s439 : State := .scan 589584825 1169744576 241 2
private def z439 : Certificate := (decode 4096 (inflate 79 0x30c6c75e6424b46fd7c66b44065978c577dd623164563006eaa661e1e28ff77b7130db2c20c1c3d5f2007ec2ac20ac18c9edba14147c20b00c0018c19d6d64c6c9055642b6dca7ac126f3e9e37a06ac00470678c2c0f4ab22)).1
private def s440 : State := .scan 589584825 1169744576 181 2
private def z440 : Certificate := (decode 4096 (inflate 117 0xcffcc28c06884f22306834ba930aa84fa191dadc8c1806ca981876497c91b0bf6ea0ebd808877a0d19a2c6e6ba9964b64d5d8bddfa61ea94915ad3d8bbc016a606af9177f0d58c1b5a2df24d13b42aa48b647e7036c170677ed808877a0d19a2c6e6b83c648a10660fbba63cd55a42e46f869851ba25d03fba0386ff0e01f77335eb42)).1
private def s441 : State := .scan 589584825 1169744576 151 2
private def z441 : Certificate := (decode 4096 (inflate 126 0x2e309a0a0e66309f00243aaab442473560432e1df9c49add3689f2800188f983f734ae8327b1a85cac31260041acb08d69bc9f588bc27175eb1c5a7def41c42134a9c8c383a8a300315dc065660d09f8457bc008cd23f7151ed035a7247d60c1188c42e3f1d84e2ebd638b4fbde838842695391870751460062bb80cacc1a120c19b5645089395c80ff5ddd5ef6c)).1
private def s442 : State := .scan 647576775 1282945664 193 2
private def z442 : Certificate := (decode 4096 (inflate 108 0x19e3d2c7e23c5cfe7004af6dd0c548677c62f1bddd31ea5e06f6171e50de006066cf1e963f11e2e75e64f6dca1819e997d0033f5cde0787bf197786a21587a9aaa0eac8631b05a3a0199e0188fc4e77023301b95654c305c6c7479e1e79f960f7e8003795531dba8d6a327aa1c7a4a3781b0c00c0ae181eb22)).1
private def s443 : State := .scan 647576775 1282945664 151 2
private def z443 : Certificate := (decode 4096 (inflate 122 0x34b76f14f25618867ab8b0a855465b1385c8e1c0619b5681272b9a68e18e4ddbc53c9586219eae2c2a155196e8e1f272bbc68e181e46801f6c0443bd068cd163735d4cb00d53922b1474f0659a12186f5495ec3d8a022f93064ee845f03e14011dd503f0c80c88c7883d71b3cf03cb36af9177f0c6cc287b5df57b4f01dee51d19fd3608572de14fb3a)).1
private def s444 : State := .scan 48722903325 96466193824 157 2
private def z444 : Certificate := (decode 4096 (inflate 92 0x85f0f57c8bbf86366143d860ec8eca05060685f0f57c8bbf8636614f5ae0eb36fb750d06f25773fc9bb33e8508332fd772530792bb9f96436548f9d420c8bf5dc2c0192d070c3033b6488b11594682f33661b564512ff5764207a92ae412c060dd54ac1eaf61f22)).1
private def s445 : State := .scan 705568725 1396146752 181 2
private def z445 : Certificate := (decode 4096 (inflate 105 0x619b780e8173af39607e20f5c6cf3c0f2cd09c1e7afaf9a7c438fd4bc0de03f718a79e03c07e651e78baf2c3c7b8fcfc06d58416061cebdca2211e6ac8937341e63767db63af32154755ad80336f1e3d2c7e23c5ce8c1ec10c0c386e9dab022caf21b0937c0931239d954ac6303f133303581e29b04)).1
private def s446 : State := .scan 705568725 1396146752 149 2
private def z446 : Certificate := (decode 4096 (inflate 102 0x2310be1eac0d5c9137a8ec60f5d5ee8fd9bc03d839cfb7133898832a76183b9f280ce581f883d71b3cf03c03f5f57c8bb819ebc62b26eb06367eb9bc0f0f7e32ef03c55a15e0c78f68508332fd7600c968386181bc525ead2bf7401348e44627ebc9f62445d17fcf65b9e7ed2cb226151dbf02)).1
private def s447 : State := .scan 705568725 1396146752 103 2
private def z447 : Certificate := (decode 4096 (inflate 124 0xf0c2150cb70623d3d1831a9c609300e460c96862606303495810d8ec668b09005267a300c5d0070b9a062573499c621230a50021d0ca8cf613c5e88623e6089802138b604a4073961de0c126a9d320f24cc355bef733af1e006d65bfff30a301a213c88c1a0d2ea4c2aa13e864741f0493beb23c9bb33f0c644ffcc012bdb7286067b5aac51723781dab3a)).1
private def s448 : State := .scan 66584423925 131558531104 97 2
private def z448 : Certificate := (decode 4096 (inflate 84 0x78f3eb2aebca59f2258e441937bd5773fc9bb693d9868429a8f28ac80f7d348e44627ebc9d36105719d625115c4792bb7330af4ab083a8fd77209c6eb43b085f360eb08980239c785c298f6b8fe2f24014f54959119b33e1e60033d4df08)).1
private def s449 : State := .scan 937536525 1848951104 127 2
private def z449 : Certificate := (decode 4096 (inflate 122 0xdb7479e332bc0780d9fae6f03c3df8cbbc2cb222c13ddd7edc71fa919cf4bd5cc7ee81b01c1e75ec678c913228ede904c3f3888cc19bd6b5631879ae63f9f360740b9d78f3c6411061e3c72c0ebc7ba05c1903d41556063c72c0ebc7ba05c07b6ad09011d86b18028fa019a2b0d637b204563018235cd80ab18c0fc803e1e600c1bcaa9867965df86)).1
private def s450 : State := .scan 995528475 1962152192 113 2
private def z450 : Certificate := (decode 4096 (inflate 108 0xdc71fa9781831a7655841b47ebb18018f6c747dd7d2de3db01e03cc6ecfb6cf87c8911470360383ce91d36447c1faeee37edc71c186f2ac88ccf0a444faa0301b560859461e36e8f3c665780f0f415828fbafa5bc7b603cdab402c0cd8e8f3c665783d9d1825115f340931386f40558c060ba95631479587b86)).1
private def s451 : State := .scan 9665325 18866848 113 3
private def z451 : Certificate := (decode 4096 (inflate 92 0xb743a71ba9b37a5eae03bde1d23e67a06f435656c628781c7d828dd12ac187aa93324b6e874e1867a82b301806c0030c6d59d16579ca181be1e6618b8d9e1e80ab030f367954ac0c7aa7a06ab8a81a5833b495bd856cf2cfde8f2a961ef01558dd00f67aa6dab02)).1
private def s452 : State := .scan 9665325 18866848 101 3
private def z452 : Certificate := (decode 4096 (inflate 111 0x5d2f728e8e77ed800f5320ead2bbde8920836e38fd49dc03e863ac7a2590a90efa68deed2b2b7b89a3d68460854877cdea645a8b3b2aa1ed6cc304738fd4d565a770f841bc7ebb1ba3daa58183022b0989f56c52b908f4abf461d63d12c8548632036ad00ad598347818636ace8c10a90860df02e13053cdeed2ccf34d)).1
private def s453 : State := .scan 9665325 18866848 89 3
private def z453 : Certificate := (decode 4096 (inflate 152 0x301b0110ef41a3345b27dcd9723c30257b6e87d6551267cea10750fbba56030c01b43b0f747819658415817588ecc227d5b16f30531b2c88ec3f5d8022dc1e75ec63a297ac34f15c4791bd6b55d201917b1540df402b00e1b45cf2b222f6b2c893078d87bbdb899c31e0b075cb7dba98631e3d2c7e23c5cfe701b3cf2e0db74314c60f416fa8da7ee79fb4eb6b2620ca9d320ef5ca1bc06180368761ee8f032cb082b02f0a007ec3cb34d)).1
private def s454 : State := .scan 9665325 18866848 59 3
private def z454 : Certificate := (decode 4096 (inflate 181 0x1a937878790a6f00c029e553ad7edd89496dd2a894d29b042b8968f20bb78a792b9d956445b33d62bd0af063fc71688379550768f65011303afe0eac43f75e6cf0f3c0f4fe8a3ba9ef75e3c22134aac2e791f300c214c301c42180c034561b9fcd032e30c930c22718acc2e5d150342ae80696802b51f60a7a0b98568c6e4787ba0214de552ad597239bea86caa799d798d9cb025618864387b042cb5eb1e892d1bf5f19ad12a752beac2e40f75531582f6ea6d9f2085c5bd9404e23e8efb7a96d3ebb0f061e07e552b18f6c)).1
private def s455 : State := .scan 30288206475 60002579728 163 2
private def z455 : Certificate := (decode 4096 (inflate 88 0xddfb71338b7c6aa8869842e301e922d11ef7874b651d1cefdb0110ef41a33d8e33ba8f2d8fd773fc9bb6901fc62b26eb1c5dcf3f69d6d64c4f54383ab0011c88c4fd793db07955075661fcba81819e5eac96ca6e667a1c7a4a3781b0c00c1d12ac1f08)).1
private def s456 : State := .scan 33267374325 65809280992 151 2
private def z456 : Certificate := (decode 4096 (inflate 80 0xadc7ebb9fe4ddb480fc34218d47d0ec3dded01d4e99075795f3818dcf3f69d6d668e75082d8bddd16a2efa691c88c4fd79306572105601c379d7b9474418378a4bea000f25758c3dc31622b28d037a98abab801829e80aced904)).1
private def s457 : State := .scan 36246542175 71615982256 103 2
private def z457 : Certificate := (decode 4096 (inflate 93 0x1f19ad1267299358e13a70346217a380718acc5a3e340128d070f57c8bb819ebc62b26eb11d8847b65b9e7ed03d0183ac53edd40a0fab62de79430031e95610d4a3cb63db2dcf3e22c75541e2d45df4d239118987ac2ab900600da1031eaa4b0e2ccbb0809daf61f22)).1
private def s458 : State := .scan 496527975 967783544 73 3
private def z458 : Certificate := (decode 4096 (inflate 110 0x1ae360716150aa8cb6260c31b5644901fbb99e7d8018be478060f29a56303d5301971c1a3db2dcf3eb53b841649eee679e5c00685cba61f9c4060df22300fd777a3045a17e69d182191dcf2c34f7f6187bb4b3631ed86000c607991d86b1bd9008270a42038873602abef87954ab00a79567aa92cdbd7c8eefcdf42)).1
private def s459 : State := .scan 38514971475 76113152752 103 2
private def z459 : Certificate := (decode 4096 (inflate 89 0x1e1ab1836b45be49aba18e6c0e0efa5fb753cf36000227ebc9edba1f560a7ac30763e50315a8e71fa9aa8c5fefa39a78623db2dcf3f69bf842328e06e0f3af728e8d4e0eac53bde1c068ae23c9130c0de5eb00c623c9a3e96a401bccf2ac011aa6af61f22)).1
private def s460 : State := .scan 42303329325 83478941728 97 2
private def z460 : Certificate := (decode 4096 (inflate 90 0x217b6e87d655d794f722b398fc76477f923bbb29e1854769d6d65bfff30a301a213b91420b207c2b78f11586e2f25a0bccd983a2be8669e6090c634f15c47919e55fa5660d1ed96e6770f821821521df4d239e6c315a9c18dd01e86b00c447f858318f4ab22)).1
private def s461 : State := .scan 631392975 1227631496 73 3
private def z461 : Certificate := (decode 4096 (inflate 119 0x65c7957bdca3a39dfb602212330baa0b075c37dba9e1873af728e8e77edcd81df58bb1778f000639642a43be9a4722313bfcbd621f6ea1a1729874e3743d822021d38dd3d68058836e18f435844c1e56a6c88c6c175330f01971d6e3d2c854863203c6410bcdf5d8f26f068f01aa70361c35eb3a2b1e19f0c01ce19f0f2c18ed85831831eb3a)).1
private def s462 : State := .scan 782441775 1518352472 67 3
private def z462 : Certificate := (decode 4096 (inflate 152 0x33a325d49e6c0d6a87a7edd028c3006373cfda758606f81420b82f7733c31b8e3f52f030635a1550756a9dee675e0c0016e874e375366f4bd5c077bc3a47cc8ec35bd43558022d0bb295b946780aac187afb878183033c05563147dd61313ead8b7982988de29f738ec5c606c07079d23b24bd5e877b99d78309052e63068f54e0ab0f44b067692b7b0ac7ab0ab0f0f631b019f5facc2e5c067ad0a88014f2af3cac7818e8adbc616dab02)).1
private def s463 : State := .scan 918655425 1807787072 101 2
private def z463 : Certificate := (decode 4096 (inflate 111 0xc227d5b16f30531e6c525ebf0fb7530c747dd7d2de3db01e03cc6ecfb6c75e572445751d625d30fce23c9a380488b08f77335c16e874e3753660a35d52f5781fba0067879e07b63a3eebe96f1ed87698218303cc8ec358c3dc3262973183478f54c558dd0060988333cb30c3c5ce8fec20c3c78a696066cf2aa79eb04)).1
private def s464 : State := .scan 1000923075 1967297696 89 2
private def z464 : Certificate := (decode 4096 (inflate 112 0x874e375a1d842c6f075c27dba983c0f5c797fc305dfb33c07b081e785925eba0fb75028c03603820c8d9853d2f5681fba3363f9fb6cf0f6cf1af01e03c7aef9115deeeea54e2fdb860736c2ab5df75e15b8f4b215218c87ac2ab4df7400cf0f3c0f6c7478f0f2eaa1ab27113067f5577189d4e28b33c018f4b30cbac7b04)).1
private def s465 : State := .scan 13711275 26585104 83 3
private def z465 : Certificate := (decode 4096 (inflate 116 0xc3c061f08ac26272330a37450555a6dee6143062b71e9674ec9057553cc60c9cc86feac1bd31673e867c22b0960a3f0c95ac4746110c0c18df04a2482c8de81aae534488605eb404c33cf2e01e72c0ebd7550d590cf807a06ac6f00061a387a601f0f2b00e19f00f50e575c330c26e3067c3cb2bc007f1314d2c0c1bcab1ba78df02)).1
private def s466 : State := .scan 13711275 26585104 67 3
private def z466 : Certificate := (decode 4096 (inflate 178 0x6c39aea6592c7ac10fadf77335c2814378e2d9aa556e1b20a4c2ba706b1db6230ef7a0181133d5ae48ab015c87830d36abf5f19aff38c571de140c06d0ec3dd6d0c0cdab028415c97850787b678d780f01f99479e2ebcb0f1ed82e03d41d5e277b9aeca560c31860c0d5f22efe1ab1836b45be3053caa97df4b1721e3c5c06098c1a3db2dcd398d5c911791eee678623d2c854877d348e0c50eaafb8869e63064e6dd0e869eaa4ac945510764583dab9042caf0f117c4792bb9f9607a29075739fba1f80b1d3f00)).1
private def s467 : State := .scan 15059925 29157856 73 3
private def z467 : Certificate := (decode 4096 (inflate 176 0xf0f0628c84c4fab62de462a6aafba4762839c5fb71c77ac88e03f5dca479cb03af0f1b7479e332bcae410e7f20c56e3d2c8548677862f97d7631463c03c78f4b7879ae63af2c9055d2fcec0c1844303cc63f699ae0adc7a58336ad00b28019b1fcef3c61580618b22b180de599eaa4ab0f061e146618021d4b98bd609c28e56e3c3da05101e6f9d158c0c0b3b0219219dd021d0cf807a872bb2958c06095832ca6619b78f00fec1818603b4965780f2aa6ed25806505d50167958c606b42b1bc795e954df02)).1
private def s468 : State := .scan 224775 428792 71 4
private def z468 : Certificate := (decode 4096 (inflate 117 0x18cb8f01937187a3000c33f695caf6ea781937187a214c30f415591a004a2c8b7a965c780386b0744ab3d2b5d501558dd1e0c3c436395b63d31870d60431bd035831ad11456498c60c9b8c19f022b062340780aac19fc2b180c15033c0598675e3d4ac0d758dd3caa558051aea5bab18c7b6aaf61e561e0c5c07a6f2a956300f2ac678c)).1
private def s469 : State := .scan 224775 428792 59 4
private def z469 : Certificate := (decode 4096 (inflate 158 0x30de1e3c5c060e1eaf9177f0d58c1b50653645082f81f0ac6ea6abf5f11ee1a10655faef3280836e38fd48c8053d075c27dba8685ca61d38dd4d9828d7558556008b704191b30af70c58836e26953a945a8b1907c3cc0303795ab9222ba1ddcc17e958c01b9883079652b06218c780aae61c04c9f9587831e8761eef683e81082b2adf6b173a3e37288ac2627d50187ad6bb5f9d8f134f4602171a1bd855c6f6ef5c0d0b9707a06b060a35d505663f4b34d)).1
private def s470 : State := .scan 224775 428792 47 4
private def z470 : Certificate := (decode 4096 (inflate 144 0x3a3c007a5586fba336f1e000c63d2b8a3720c56abd808877a0d19a2c6e6ba9964b5bd2f83ab4a74f0c7ebe335a24ce5326b1c2430378a4be0eeeeca6df54c55b2f38c367e407800e4ddbc53c9586219eae2c2a1551035364efcc8c19806b7d549994f0c1e0df5380b5362cf7540559267837830cf80158cff331b0226068537a28ab221fdba9e1fc05723f3b0335cc57d405643f3b0f218c367c3cac67d12ac634d)).1
private def s471 : State := .scan 224775 428792 41 4
private def z471 : Certificate := (decode 4096 (inflate 141 0x1b747861e1133c035c28c078003037552bc8372aacfea8869842ec9055686e9f06c0443bd068cd17123033aaa0ef7eca050776f14f25618861853caa83ad99ef730a3dd501fb9c7627e80ab93e76378f0c2e39883079290db00df8634a7fe6786f6a5e03c8d035c10a60af0f06f92bc1bc18f63f72203a9b597edd4057be3c03a17ddcc0c70c50f035590ae5350c062a701583019f0fe3159e78507da4ced5)).1
private def s472 : State := .scan 26786272725 53038681696 157 2
private def z472 : Certificate := (decode 4096 (inflate 95 0xfddedc4ce2df1aaa21a2031d14be0eaf41d3f4fd1cefdb0110ef41a33453d5ae0eaf7bbde1d1031deabb9fe4dd980c782c1dbb9401d8b79e5d442b0f061bd0efa65a7d8ee97b947473b136ac20c10d8eec2c13200babef570044fd73d6f415614ea54ecaa806f2b2cb22)).1
private def s473 : State := .scan 29420988075 58171457344 127 2
private def z473 : Certificate := (decode 4096 (inflate 87 0xfddedc4ce2df1aaa21a61bf91420e41f7730e7018dcf3f69d6d668e75082d8bddcc0c5e4b41c3d5f0210c2a380f7d348e44627ebc9c1b3d0759a7dba86834371792d05e41f0f911620dc7ea4643d6b55c2c0192a4bd6806086fa33cacc3bdab922)).1
private def s474 : State := .scan 32055703425 63304232992 103 2
private def z474 : Certificate := (decode 4096 (inflate 84 0xeb6b2dfff985180d109e4460d069752615ba7acea4ed2c8e650006d0ec3dd6d8499e99076ce50311189ce375a1d842f9b0771652b3068f6cb73cff343fe918e0f3af728b24bd6113004738e0c30baaa4ab900600d366f50ea000b233e0122)).1
private def s475 : State := .scan 439119225 855462608 73 3
private def z475 : Certificate := (decode 4096 (inflate 109 0xc63c3c251159e4ac310cf5716150aa8cb6270b91c3ac92f83ab597b177c51b14f78060f1fc2ca01e6d52b180ce8c3045b83cebdca220de8a7dd63b1778f2736e874e3755c8243a47cc60a35d5145803061fc300cdaa6f82165c7994041a3d2c85484306fc321a172930a7a02b0a9acdab402cbbc193963534df42)).1
private def s476 : State := .scan 622936575 1205424584 67 3
private def z476 : Certificate := (decode 4096 (inflate 120 0xcb8f73cfda75b596f19b5681082cabddd971e55e97318347b641eb5aacf6f733a32b71e9642a43190f585569b7b99d78f09052d8f03564a07b8631cc4181f4dbdcc2863d3a9fadbb616519ae60318f15b8f4b3a63dc3174bebb1e19d78f0886060c636ac113cf3604b0de552b3d68058780600cf533c056601752cc063c33af0617f6f2ac7b02)).1
private def s477 : State := .scan 10212075 19442332 67 4
private def z477 : Certificate := (decode 4096 (inflate 82 0x61e9ac686eaa5c2fcec18f315aca5631878f2875980f32bc78443023da119d198defc35eb3a4f3c180f5a023e40dbb49981e5940a7866de56ba96f039a498c75355831ed652c0c182878a2cc30f00c535307b183de28b171b657b00)).1
private def s478 : State := .scan 10212075 19442332 47 4
private def z478 : Certificate := (decode 4096 (inflate 146 0xc71307835c28c18078f5436a53c183030b85791a01b3e805723bb9875b3c1bc193779b56805818498c29e5bafced8301e30ac188d0f4aa567ad00ac600cb822c1e0dcacf54c7853c1ae08b078372b1ebaaa4c3ad9e0de0ca0baa86ab98419860f8045e9bc2633d4b6d59d158c03c1ba0e0c783783282eaa92c03731060f066d831830f54c61d6fd8575bbb9860c0f2a9f54f31d4e06ac9e4a0f4ad752de86cc30be9635c)).1
private def s479 : State := .scan 35199807525 69476671264 97 2
private def z479 : Certificate := (decode 4096 (inflate 96 0xaa233596fffcc28c06884f22306834ba930add7024ecac88f0c725a37ebe335a24ce53263180f192284158c347c680031bad0ec3dcc3b64213947945510706dc71e170ad1c03e9598347b65329c0cdab223042a43be9a47222deb5c5a8bbe9a37a86ab900600dbf2b60ed322)).1
private def s480 : State := .scan 577046025 1120591472 71 3
private def z480 : Certificate := (decode 4096 (inflate 102 0xf03060a1d0cf3b6158c61e3c3c0628c86e2f25a0bccd98769841619eee67d5783cebdca2656c911847ebbcca020d1e9642a43be61e33a418ad4c60ccf8118218c780aac028f2a9be1f042c3c2d0ac63a6032e3cca0061e8c00f70c675e0c24018a695b3cab1e19d183000a79577f55830df3a)).1
private def s481 : State := .scan 733781025 1421468048 67 3
private def z481 : Certificate := (decode 4096 (inflate 127 0x33c31a8857831fe38b66a955b86fb21f2284159c347d752b5f38dd686594dfa08f0b1c8f4b21521df4d18d6897b4329840006303cc8ebd680560c569bcab0f5ad8e8383570b28cd752a0d1e9642a43be63dad5cef6ea7861f08ac26272330a37450555a6dee675e0c2414b6f45157066f41562e019b54b2875980c7867460c00d688a2c18d3b2a965c0c67a96dab02)).1
private def s482 : State := .scan 909324225 1758092336 61 3
private def z482 : Certificate := (decode 4096 (inflate 173 0x1818a050776f14f25618867ab8b0a855465b13cf4be0ead19ec5c7cfda75b596fffdd98d68b0df47b4fdba051860974c3f3888cc19bcaa97bc328788e607991d86b1aa8eab5add7e763db0c0018c0c18c6d59d21a16336de33a40c78a051988f25773e06bfc1d7a9f6ea3eea18adc7a590a90cef0c63f93c51ae1400c3d180061bf0c592faec79378330ed2563d5495878183050e9e8a2b18c3c78b80df9006566172e035a20ae2d8b8c7937187a39b4c95879bd4c558783cb30f443cc567a96dab02)).1
private def s483 : State := .scan 1067626575 2093227136 71 2
private def z483 : Certificate := (decode 4096 (inflate 111 0x5e62f62de794311b30a79557d74ec579ae63f9f360740b9d79cb03f107ae3679e0f5076e6507830f46038345a9dad56fbeed160d1e9642a43193d585cdb143a79e6c0d73781e7878b9d1e3d8215d2eeeb5302196e30a7a0aac6361002e7479e07ae3cbd495710adc780cf5a026d8110c0f00b28019b1d54b07aa6dab42)).1
private def s484 : State := .scan 15934725 30782752 73 3
private def z484 : Certificate := (decode 4096 (inflate 100 0xf0f22230f4602174d821f7e51d8d77e7113061ea0ab45f9d8c0675e63406cf0f3c30942304afe1eca02619e79700f3960f9d16060c08637a28ab1ba001833c62603d4c58b851e008e30c006781ac23a30bfb3e1e9818032897f55c1987646f2a9572930af4ac633d8f4aa8f3d335df02)).1
private def s485 : State := .scan 17502075 33761728 71 3
private def z485 : Certificate := (decode 4096 (inflate 103 0xc310cb743a71503d5857abf3b0f1e2e033a3234008b700ac188d0019f0f2c18c7b3a4db1d0cf38e30c010ea5b1e0abf1f9d8c0c361d7eb20c30baa98ac6033f203c03a7a076a604ee005631e6502ea80cc41f004db1d67fd5587830f00645e9bc26f2b5d501660600c375530cf76933019ed65)).1
private def s486 : State := .scan 261225 496496 61 4
private def z486 : Certificate := (decode 4096 (inflate 96 0xdcc4181e619edab02434c2a6cf8796061a3879651e5f564bb5f38dd6840d53554bd5e877b98d9e1e031ee57f08a8606f05563c0c60cacc2fcd40eb8f57b424cbe954c74f960c61e3c3c28cc303c51611d19da57b0f2b0f397002caf0f063600dd57bf4c03caa9bb4961e78c)).1
private def s487 : State := .scan 261225 496496 47 4
private def z487 : Certificate := (decode 4096 (inflate 197 0x170378372bcf3f3628060a1d0cf0634ee1e5f0faec629e3c3c47f015723dba831eb8d9e1e86c7761eef6e240c336ad0a10570de171792d070f56061ecea10785faef328085cc60d1ed96e613fcfa08eb1e89642a43be63c15613590c6406d5a020227d5feaae90f5fe488b07f87a6060f06f030606170af06f43580fcec631e3c50d3085c62310b8fc7612c69063210796fbbb2e3c99c5ec5bcf2ea0606f87c20f63f5d8f0c606e0f3af728e8bd6105a27bb99e797000e717edc4d2a76b564a2a883830c50f03558022c0c37c3cc128b499feef76ea5f44cc0cbec6f69)).1
private def s488 : State := .scan 13419675 25467988 61 4
private def z488 : Certificate := (decode 4096 (inflate 128 0x1819d19288ac2627d5b130cf52f7f53de6cc1f05fe60cc6bcd810c909ea98b363610010efeb3cf0636ace8ac1e98d14f4b06f594ac630f0306eab79f740eab180cdbd840019e06b3631ed860780ab2ca561e019ea59e240f1e336a968bebb981efb059461e01953552cc0eac6033f203d2a958f0cf3d2de06c741b5533a2558022c1e80aac0d646618d86d637954b769)).1
private def s489 : State := .scan 17064675 32306092 61 4
private def z489 : Certificate := (decode 4096 (inflate 89 0x12c061bcae97f999d798defce2267aa92ac16f731c79aa5631b30198d7837a02cf0cb8cf4ad7540e68c6a6b66b10e0f405563147fb0ac636033cf4b3c615878f3bfab2f618fe15d8eee98d4d54ab18a3c1e5947efcc6cfb22afbe3d2a96dac630f3d4b769)).1
private def s490 : State := .scan 6075 11284 59 5
private def z490 : Certificate := (decode 4096 (inflate 105 0x1150c062765653fccde1e0f610f060060cdab3a2b09ddcc743ab18e815eaf61e56880c744b61f9d81833b499862e36ca3ec8ab0f57106008b534ac0ca6a632f4d5e9581e5b6b1bcaa5630061eabd2b3d4b28f0618d9e1e0f1eed88f3d2ac6e8f06bb1bcaa5baa9861b6db58de552c3c1bcf54db557a55)).1
private def s491 : State := .scan 6075 11284 47 5
private def z491 : Certificate := (decode 4096 (inflate 144 0x78030783741c18f06fabb5684806f4d40cf52f37d760c180f4aa7df9469eb3ae17aa39bf72d623a30a695830cf9d20e0c06a9b79567aa1acc02e15e4323ef52bb5ddcc3061850eaa558adee6146baa86ac033c3d51c61efe1d6856baa06c3adc358d64564a0f4ad75451610e01b5b80596faa9570a1e0dd070686b1a9b0e3d2de86ac9903caa562bbba63459d9857aea81b0eb6067a99e28ac0c1be1e663f2ac634d)).1
private def s492 : State := .scan 6075 11284 31 5
private def z492 : Certificate := (decode 4096 (inflate 168 0x78185790c61b0cf063a2b3cb48f7730e1b4d821c3e4f1479e1e0de9abc3d0f175451bd4f301e0c1213cbaa28ab2dbde89200c534ac18f3402085a5f3b3b6e37ec3cb2817f2b00cf5331b5fa675e3c0de668803f7e5d2faefcce75e3c00d1aaa21a610b8c462171f8ec258dec9d420e8df7730e1b0ccefdb0110ef41a33458dcd7532c1ec9cb8477dac4ff4262d60ce874f4b80d0ae9c1ac76d7ac88ea0fc2b78f0137d40d5a4f6ea0c0c1e0db0ed114626c51eea8a35dd4cd71bd53f00)).1
private def s493 : State := .scan 6075 11284 17 5
private def z493 : Certificate := (decode 4096 (inflate 181 0x1e1e993e5971e035c2bc18534ac31a3bc5060678b85793e619e0cf5255802e5840006d806f859e03d5578539bc3c1ba0181659117c9eee61ce1fdda590fcec6f0606f2f01589f5b2994f6420c374f451581f3b19d0c3755b52e47d7d2b03e763037878374357136c037878790a6f00cf06301b007aaec8d5c1f1518185cf0355a92e5820c03c1ae1403c5c11a3d415f9d943a018078378300e8f8a8dfb4cceca1a4af06f0601e1e01860df86403000cf0601e1e1fd5642aea3d812180079752b03cb782df5434f3f2ac6f69)).1
private def s494 : State := .scan 202449375 400271872 271 3
private def z494 : Certificate := (decode 4096 (inflate 102 0x723b36ac0dd8e906327b6019eac2b0be4732c1833d3161268546b80560c4e7cd00300f4acf58220269bbb6d37a562c1ce63d53a1ac24d0a8d700ad7c30e89807a56baaa4c3003021ac084e0cf5435642a0c0c37c08ad7c30e8982eb3d531593d850327700e1079bd148b00dbd015830dab40)).1
private def s495 : State := .scan 202449375 400271872 223 3
private def z495 : Certificate := (decode 4096 (inflate 132 0xabd5fa18a6f7699bd94044c0d56857831ef5911d43eee60302bfd6d64c4195397ab8474f300c377ed0f2aa5eb707e706115187240d6482c5801f68537a0ab0605de14636ac08b1158518ed85601c319e5584160c70696ca73fc9880cf19222c7badb0930a79552f560c01966d5cb4dff4b160e736d0c3d6845684cb21b2a47d0b85258e0ced86086e8e005601da1552f58539bf40)).1
private def s496 : State := .scan 202449375 400271872 193 3
private def z496 : Certificate := (decode 4096 (inflate 155 0x6a5e03c8d035c10a98c2461a43d50d9fd940a0eecc0601be80566cd1f596f94bd684c6c8c97f41833d85c3d9434e7da03a9f695678b906273e060a7aa4ac0057b007aa62b21b26181bcaa560796dab4084448003d66e46af2c065c586d59d1dd3eee8fc4fadacb78c06f6155a12e53dfb602215c8215ce34794033adacb78ced9043987ddd1f01c336dca1819ec2ab836f6260c9de190c0091c3a3153a1ab0015e8537a86b0aa83cdf0f841580f6c)).1
private def s497 : State := .scan 202449375 400271872 157 3
private def z497 : Certificate := (decode 4096 (inflate 143 0xc502e03c18c181b8fc4cf0f06f00c02e15e0c03c3c86c4db03d64e4660f7ed41d5817ce06ea01e03c4982bc968dd1e0d700c03c1b61805c2f717e72354583060cf14579ce9f766f451590c63d860ececa53837500f01e24c15e4b466e32fbba94d53897ddd1601862feb517e7061d0a0a3e80b6c88306180884ee74564cd1c6177d65bc66d5a115d93470057b00069dd08b1579cc5ab858034ecac3de31601bc0)).1
private def s498 : State := .scan 27857975625 55273906688 223 2
private def z498 : Certificate := (decode 4096 (inflate 89 0x1a8857831fe38b66a951bb45ae0ead61d3cc706947473bf6c0443bd068cd14075397c1d700fce42a5512d442bc18f9f48cdf0284163ddedc4c36b908e16a215e0c7cf8f57d928326f0af03053d615642b6dca19b5609c292d7b9b0356002bc3781c787b08)).1
private def s499 : State := .scan 29581149375 58658023424 211 2
private def z499 : Certificate := (decode 4096 (inflate 83 0x182a3b4eb6b2dfff985180c069dc8a10700fbb981e5d442bc18ff1c580d5ce31cd7ebbab80227ebc9edba18a6f5320eb0a752a4766d5cb27655912033f2c86ca91f22434968d968631ec2b0be472301e81ab2140cb4405560c03af61f22)).1
private def s500 : State := .scan 36473844375 72194490368 157 2
private def z500 : Certificate := (decode 4096 (inflate 84 0xd36abf5f19a9851aeab0c1d7adf6ea00c7a0e1eaf9177037360b7d16d3cc1269a4722313f5e4f6d18a9d0e0eba2fb75011db16f3cba88546acb082b6a401bcf2862366143c065eb001c318de50c00cf5615857a0d288831e991f60a3e0122)).1
private def s501 : State := .scan 287195625 564019456 157 3
private def z501 : Certificate := (decode 4096 (inflate 96 0x9c6eb43b0b0441bcaa83ad93edd4341a1b8bc9681873b9118250009a47223131ee1a2400a30c50f03558023553552b3cd864044c011ce3c2e15a387c11011db14ae421ea92ae1600a21be1e560018cf4ad7554a2d458683236615ecea24036a99e06b00c0c502ef8016dab02)).1
private def s502 : State := .scan 287195625 564019456 103 3
private def z502 : Certificate := (decode 4096 (inflate 164 0x603ef50b8c728cf056fafdba80a24ce5326b1c243033b4c88b837ac0c0311e985180d109e4460d5380c1de8bf6ea1a0d0af063fc716cd52ab70d03d860eaf09d3c180095edba1f59575e53dc8a9ea5f7d245c830c13f5ad5c6f6ea79e6c0035825deef6e26716f8d5510c3d91420ae81a38fe1e560c4463db2dcf3f692003c520ead73e721b8bc9683877f83b5b294e0c6eb43b0858de032f5806311e4898606f6155c2c0192901ea86ac0047062878a2c18d68b0b1dab40)).1
private def s503 : State := .scan 287195625 564019456 67 3
private def z503 : Certificate := (decode 4096 (inflate 127 0x300e8678300f0f0aa878790c61b0c06015e019e06780c1d5a23d8b8c1f573c520de1e0dc7c78374300d8e80af3c5c1160f062461b6b3d68e06035a155a387f18aeab7dac5ce8f019e0c1213c3c215d3b297507478549add2aebca7b9159cb3e010854e4641d0facabaf29ee45402eaa641d70cf7bc5c011cfd7c66b4499ca655a282df5317201d96085b6faec7bc0)).1
private def s504 : State := .scan 23027439375 45776546816 283 2
private def z504 : Certificate := (decode 4096 (inflate 86 0x19ff985180d10b47dc4572b10635f899c5be35545ec20e29f7730e6a60b7ffe6146030f6105734d1c6000f6e26716f8d079557d007831fe38b4c81e55841830f20837c66a6f87c10b176f14318f61587abc41837d010d3e0031b7e80679be1f08)).1
private def s505 : State := .scan 30598104375 60622994432 181 2
private def z505 : Certificate := (decode 4096 (inflate 76 0x834bbddedc4ce2df1af643f8c577dd60311189faf27b6e862a42187af18ae5bac7167fd4d57e9eb40842aa8e008e44627ebc9ed8061e80c1d5987f2ea214f5fa60af030634ee7460ad060df02e1060077f55fb20122)).1
private def s506 : State := .scan 32490770625 64334606336 157 2
private def z506 : Certificate := (decode 4096 (inflate 91 0x6abf5f19ad12672960a3e0122841f03eee605773fc9bb78a792bb45ae0eaf7bbde1d1031deabb9fe4dd980c782c1dbb9401d8b79e5d442b0f061bd0efa65a7d8ee97b947473b136ac20c10d8eec2c13200babef570044fd73d6f415614ea54ecaa806f2b2cb22)).1
private def s507 : State := .scan 315444375 618601984 127 3
private def z507 : Certificate := (decode 4096 (inflate 141 0x12091d9f9d7b947473b2663596105b67bb9800c8bd8b79e5d40de037d2cd3e71bad0ec2c132dfc216947fdd9f9d7b94441bdf7900600da196d3609120051a22dea1b02af3b2a95830defbdea6b21df4d23911898f4ab222c41b71c785f36d716a2efa68c69dd01011d0180ed9121ebaaa4c0836e38e0c30baac316a2ef98037a1ab00d0b9d954ac1867ce8ad18a2ef98f03564b0c3a267c0a1c06f6154df42)).1
private def s508 : State := .scan 315444375 618601984 97 3
private def z508 : Certificate := (decode 4096 (inflate 104 0x379e5c03c94483a1f59575e53dc8ace63fa380718b867ac6dba1f59575e53dc8ace58067554be0eb427e728dfaf8cd6893394c9ac618e6c065f075f23def0e039fbb4cad8b9866de3c566a8869842e311885b00cf076cafdba86b055a15e0c7f8e2d9aa556e1b2007c9cb447ac3f68059778f00f6c)).1
private def s509 : State := .scan 33338233125 65972082176 151 2
private def z509 : Certificate := (decode 4096 (inflate 90 0xc15dcff26ede29e30ed16183abcef9c0c47ebb9fe4ddbc56482c1d9794dcf3f69d6d65bc61cda941d6e5f6ea1a0d639a4722313f5e4f6dfd83b87280386f3af728e8e759e558415b5200de79430033d5ad56008d752320782aaeae0089c34df022b4629b22)).1
private def s510 : State := .scan 35400391875 70011189248 127 2
private def z510 : Certificate := (decode 4096 (inflate 100 0xa2726ede29e4ac310cf571614336ac9cf21f7730e1b238d75355fa0c1be85083d2fd76009a4722313f5e4f6d18a9d0e0ed9ca4379d7b947473b268e0de07075705def0e0345711e4aedce2e336ac20ac0386f3af72888479ab222c58ee97b94019eb044060e1b0937cea2f0a9d95ab922)).1
private def s511 : State := .scan 343693125 673184512 127 3
private def z511 : Certificate := (decode 4096 (inflate 82 0xd0bc07079d7b9401acb224c51eb7b8e3c2e14cf2afd231c1e748cf56b5844c011ce3bd680609400181658b83cf561584767b16e08301f043042a43be6f5322d450c7f0c1c02c48271503d50e2c0c07954cf14564b5eabd801857b3a)).1
private def s512 : State := .scan 4708125 9097088 83 4
private def z512 : Certificate := (decode 4096 (inflate 89 0x6f6163f859403d4b2814f0cdbc788ac2627d5b16f3955c911c87ebbbd1822dc1060f60860864761ac6f6500ad1885c6b9b035642982ea59da6085977832732101c42b8600c1bcaa583dff5611d0f53166c63db0c0018ad31d54ac3ddb21d6881ace39c0)).1
private def s513 : State := .scan 4708125 9097088 59 4
private def z513 : Certificate := (decode 4096 (inflate 131 0x3c3c1b9883078378933e8466199fcac0c78a18181b601be16780f60e20c0a69e01f58a730e2b3c95862190eec410e25f7747f0335a24ce52cf911692f586bd7244711faec3c78788fe28ab0f4d46e861baa970bf3b063cc56b2958c61e3ca1de5b140a7b36780060221de834668b1b9aea6592d60a1e5f0779f650d0b18bf68059730cdbc780bbaa02b36f1e00eeaa631d3f0f)).1
private def s514 : State := .scan 4708125 9097088 37 4
private def z514 : Certificate := (decode 4096 (inflate 207 0x3e0cc037878790a6f00c1aec79d3ec775ab83c3d4355a12e4001e0dd0c0363a02bcf36ac10ca1f774ad86c33c0300e8678300f0f0aad72085f03d629cc3619e01807433c1807878061bdda55805793e619e0c1751ec13841807835c28078b81eb422c030006f0601d1e3d8121818074f40558300f5378cfdac37b060173c515a2f6ea6d9e0fccaf1e0063c1be4af06f0601e1e01c3186c741c18f060379561088c8de9e03c8d035c10a60af0f06f92bc1bc1807878070c61b1d07063d54a0eae4bbdcc2fa82ad47e760c4381e0d70a30603d9d15c8ff30cb85790c61b0cf0630603e845f5f3b18f8c)).1
private def s515 : State := .scan 23438413125 46581639104 283 2
private def z515 : Certificate := (decode 4096 (inflate 91 0x5510776f14f256180c185d57d265cac5b6e87d655d7e6c520ed1eca1801f6c0443bd068cd147b02843f3220c000c2abc8bbf86366143c060ec0abf43eb2a8933e105601cf2138ff1c5b7fd2acccfff1019da608608b55101210c0cdab3a434f800c6a6982b908)).1
private def s516 : State := .scan 24888211875 49433576192 283 2
private def z516 : Certificate := (decode 4096 (inflate 76 0xddfb71338b7c6aa8bde32932325064de15e0c7f8e2d3207cea10860675b596fffcc28d9ebe8300030aaf22efe101d4e29f7007831fe38b01ab9f401cf2138ff1b0ec905584d715210c0de0aac9e5c5bd146180c7b08)).1
private def s517 : State := .scan 30687406875 60841324544 193 2
private def z517 : Certificate := (decode 4096 (inflate 82 0x3ddedc4ce2df1aaa21a603d2ac8a105750d1e23a6d57ebe3358b8cf19c62b1eeb115d87bbdb899c31fb507562ddef178573f69d6d65bc676c8415b05aacb4318f6b55c5727b63d58586006057fac37ed47c070ca9c05590adfa187b08)).1
private def s518 : State := .scan 36486601875 72249072896 157 2
private def z518 : Certificate := (decode 4096 (inflate 97 0x1d1cefdb0110ef41a33458dcd6ff2f83b93b2803054769d6d65bfff30a30183d2f83ac01ef7874b21d7b947473bf6c0440307aa941d5ed7ce42bc95dcff240d3b9d420f8bf5dc2c0192d070e12186f2aa0eb001c318de5d40dd55f7ab80227eb9eb3fa5828c87a031e3d2b2cb22)).1
private def s519 : State := .scan 241633125 475322848 163 3
private def z519 : Certificate := (decode 4096 (inflate 115 0x53831b9e7ed3ad0a31b5605082c8bddd1fc5e4b41c384dfefb0b0064b41799b379552f5800e18c6f28607b862b55740c39dc08adca7ac8b85fec5e4b4179f64024517004ffa9193d41556008d42e14c146baa86ac8d5143caa559eaa4b00c447432d7ad00ac0031c1a3d6c2c18c181976baa86ac88800c60c9d954b063bfb01eb42)).1
private def s520 : State := .scan 241633125 475322848 127 3
private def z520 : Certificate := (decode 4096 (inflate 136 0x305ce955b86c8241d8e92b68e0cf0d58c1b5a2df24cde5541dc4bf6ea0507899c5be3554434c217181ecea10bec8c1a8dfaf8cd6893394c98c603b6718d61f77300eeeaa92b251207a9800113f5e4f6dd0fab051f00e3161deee8b03343b0f77b47b40841c97ebbacc9725a0e1eac7b02841685eeea8003c95dcf81ab9f40018ef55db9c5c6f2f95b034d1900a7a98ab904b0f4de80cbd63c0)).1
private def s521 : State := .scan 241633125 475322848 97 3
private def z521 : Certificate := (decode 4096 (inflate 142 0x18e860606d806f859e01eb81fbba572b0c433d4c61ec10e8df7747e272c067fe61460344030678a7dd79729041be335a24cc60336ac21ed91073f61f22370fd763c3037aea6060af00cf0e298e8b1b9aea40d5c8224f22009c5be3554434c2179e97b317edd8949afdf19ad12672989db210e6c8c82591a007db0110ef41a33458d9ea997d2c5cacdabe45dfc356301853d52be9a2e4197d5f5c3b1778f00f6c)).1
private def s522 : State := .scan 22966385625 45544571072 211 2
private def z522 : Certificate := (decode 4096 (inflate 86 0xc7d1cefdb0110ef41a33458dd4e5f075620e9fa0e1eaf9177f0c6ccf6b83af5bedd897fabb9fe4ddb480fa1420b1068545f27b6e50de032f580623f9dfb429bdf7a2802892c86ca91f0f821806115184b00c37a1ab215061ec090c007aaf61f22)).1
private def s523 : State := .scan 25023076875 49563209696 163 2
private def z523 : Certificate := (decode 4096 (inflate 89 0x6392d1bf5f19ad1267299318c3d1497c1da9d943418c7a0e1eaf9177869853ddabe9b69f0631deabb9fe4dd980dea941d5cd77bc5c013fea6ab7ac781c1d60038631bcba88579a1ff4aae83867ab0aae412c0644582ea8a2c3526780ab0603d2aaf61f22)).1
private def s524 : State := .scan 342781875 669773104 97 3
private def z524 : Certificate := (decode 4096 (inflate 166 0x66c6b36af9177f0d58c1b5a2df24cde922bc47b1778f001bad0ec3dd1ea9c520eaf73bde1c18a444fab62de60b470f911987ebb0045b83cebd8ced3224044fab6295c843d6b567eece0c8d9857b402c41a69d82c18c06de80cbd66cc33af1e0039c6eb43b0b001a77082b94eb1e89642a43be9a47222cf2ac89010e9c6ea6cc146baac31f8ec3717171bf6a2d45df33e04609407954b3b64113cf36001a1729874e1bd43584d58c1e8a2ae923780ab39b4361ce01e567a961eb42)).1
private def s525 : State := .scan 342781875 669773104 67 3
private def z525 : Certificate := (decode 4096 (inflate 176 0x303ce3b3d935774f2c18a05d56b55840fedd404ce5326b1c274e068c42e635c841c9beee6042e2d9aa556e1b20a4c2a15513d54a0eb457bde1d10abf43eb2aebca7b9159cc7e3b23b2c8a107c4fbba3f46fd7c66b4499ca64d6384e9ec9245728e9e6302bead6d6a78603caa56abdba986f610010ea4c2ba706b1c7aa6aa97b303ef78748ff5f19ad1267299358e13a70346216de8a4915813a7d9b57c8bbf86ac60dad16f926d19564e94c883dab402b25ddcc74183c1ae146baa02f4d8a01e0dea69650f6c)).1
private def s526 : State := .scan 27484363125 54359649344 127 2
private def z526 : Certificate := (decode 4096 (inflate 96 0x1eefdb899c5be3554434c21718e519e03246d7650d60c968387abe400cf55283aecbedd404d2391189faf27b6e50de99077ce500d25c968387ab03702105645d6226008e71fa9aab241d5806d96e79f1160e8a5f5000792bade82aac011a85c298f4355d5c00cf2a95ab922)).1
private def s527 : State := .scan 376498125 734589856 97 3
private def z527 : Certificate := (decode 4096 (inflate 101 0xcf84cffa9aadec4c7b3a8415997856f1e24130fce23c8c147c03e8a3ac7a2590a90ef980f58216261f98899ea4b0d3c546287a1ab3f6f52b1eac2ac78a79e6c00601b01c1e75a25eac43bde1d23e64761ac61ed00b130fc8de86b0d381e28ac94357a58400062b5a32a961ef038b0cdab3a)).1
private def s528 : State := .scan 5619375 10802792 73 4
private def z528 : Certificate := (decode 4096 (inflate 112 0x1878060fa9aa956300f591980c78a3031b8e3f52320147c20b44f7733cf2e001ce2fdb89a763a418ad4c60cc36ac09010e030de28b00c0ced29e82ab1e29e79b000d0b974c3f23147e18ac18ad4c6a70158030676943adea4abcca020cc3b4959eb402c3c031645983ccc063c33cf0608c5357b0f4f0dd54ab1e1bcdf02)).1
private def s529 : State := .scan 5619375 10802792 43 4
private def z529 : Certificate := (decode 4096 (inflate 157 0x177878f0de01c3186c741c18f060300dd00def863244f2c8878f0f11fc0d5cdf3b061ee8f06b822d203d2adf6f7a0b851f0035fca34036ac10d585030f5c6c33c0c24c6f064dde76ce14703d0156468f5525630d80c7558069f3779da4be5f5dcc01ae1460c2b9c2634ecac1867d00ac6303bd4c0c3619e0c60cec2e70a18d71ef32813f40d663f3b0f00c1e0db0efeab1807a76554c0fe1e5600a1d0cf0634ee1ec9ac7a9bc7a55c19bcabcf2ac6f6c)).1
private def s530 : State := .scan 255301875 489821332 61 4
private def z530 : Certificate := (decode 4096 (inflate 118 0x7837eb9e0c0c61ed01735860a1d0cf08e03c193b9d1594eee98d14f06306001bcc8ca4ee1e560c468003037954b2ea80aac186147d08c0308703c1ae1460c03c1818a1e0aab51e722c014f8469e6306000ceaa67c0a1d0c018f4ad5c2b60cf543564a7fd1618e8956bb7bd100ead75451611d1803cdf0f8bf00b030ff31a76567a96dab02)).1
private def s531 : State := .scan 26690664375 52735819136 103 2
private def z531 : Certificate := (decode 4096 (inflate 98 0x18777f0d58c1b5a2df24d5dd3cb3111a834d19f0f939b0beee679e5c1f0d070f57c8bb819ebc62b26eb11d880322f62de7943174b4c20b8cf773023b0dc5e4b4179acd3610d4a3cb63db2dcf3e22c75541e2d45df4d239118987ac2ab900600da1031eaa4b0e2ccbb0809daf61f22)).1
private def s532 : State := .scan 29080873125 57388979648 97 2
private def z532 : Certificate := (decode 4096 (inflate 92 0x375b596fffcc28c06884f22306834ba410d37c0a4efcc88f0c709cff26ede29e4ac310c30a79552f83ab907b1778f0011ed96e79fb403c06fa99a79824318d3c5711e4d1c024480874e375a1031ead6ab904e375a1a6f4a9c18dd01e86b00c447f858318f4ab22)).1
private def s533 : State := .scan 437551875 850577728 73 3
private def z533 : Certificate := (decode 4096 (inflate 117 0xcd7302d51dd87bbdb1b3d54a0ecdca1e375a1d87ba3c0cb2c20ac0bc2b78f000974c3f3888cc19806780cbdb1940c56a63068f42e77424043a71507ace8b106dc37a06ac8533cde55fa0f00c1e0db3e1e98078f4aa66031e1810ea5cc60d1e0618f190456e15bc78007a214de81ab2503d9d165c7994041a3d7f558333cab1eb857b3a)).1
private def s534 : State := .scan 6530625 12508496 61 4
private def z534 : Certificate := (decode 4096 (inflate 199 0x181ae360302592d935762f77e9d6667c08415c80ff5d8f9fb00317ca18c3619e0c7538a2acc7dd18b9d1e077540562e0183c1bd5c3300d867bb49980c786031b991d86e2f25ec2ac88b60f7733cf2e001ce2fd817ac110d0b949857b0040ba9bd52563c53cf36001a172e8873686ab83479ac7aa633cf2e00796dab422b030f03060a1d0cf0637f556376aa021c0f06b8519cda1cc4191b7ab55f6b75530c7abd812618e8061b0cf78c4c03cf4ab180cd8d840043a9731a9c1566de3c001828dd137a28ab1e19d78f000a79577f558f6048faa3aec8ac601e958c06796dab02)).1
private def s535 : State := .scan 9264375 17625608 67 4
private def z535 : Certificate := (decode 4096 (inflate 89 0x18787aa38c3dfc3ad0ad7545158c61e60cf4ac57b75300c30a35d4ab05f740d843cb83e01ea1aac78675e3c2203781ab31a7aa1b1d00c01baaf7e9807955301975e79595b86b1ac8ac941e95aea8a2c21c0fcf330c71f7b534b28175332feb171b657b00)).1
private def s536 : State := .scan 151875 284284 59 5
private def z536 : Certificate := (decode 4096 (inflate 110 0x1bd350c0dd54bf5f9d83006b42a96abf3b60c06d5a070bd4c0b42a9566b7bc3a195380ab2343d9d16061fe631e9567a560de86b00c4f2cec09dc3e1d0cae449bd439883230f5379557b0f2b06278f55ec3d7a552b18c3e56a2c1a1ade552c19e6f8120c1964558c51e0147954b28759d91561e552c018f52b3d53769)).1
private def s537 : State := .scan 151875 284284 47 5
private def z537 : Certificate := (decode 4096 (inflate 192 0xa3c0c0f983c1bd8300b85073ba115d0eee61d6cf06f064dcf753a62ae600cacd4e02e6a798c18078a2ae0cc301e310c37a62c0310c61b0c7ca3ac47001a32a99ea4b0f54746006b4451611c0f451611d185fdbd03564a7fd1c01dfd560c30a3e00560c46a9abd87958183033d0d5630a29e060c143a19e11c0033caabda170a1c036d83ddcc3064ecc03f5d8326e7b3d531593c940301f002b60ec8ab8333caa6f9d162670aacd4e02e6a7981801833c51b54f318301f402c0c3fd1cb22ac186780b0c7abd8170bd51d1baa95aea5bc5160678a2ac634d)).1
private def s538 : State := .scan 151875 284284 41 5
private def z538 : Certificate := (decode 4096 (inflate 153 0x1153db1d0cf0f53c1828dd12adb6f730a180716ae15daeee9583cb6d5821697cecedbbed25637830f0f743be328183c1818dbf2cb7d773006b8518300f679570661805cf14564681f862ca0c0c783037954b75f9da1ac03c18ed895ac31d0cf08e03c7b02377ca7837ebd950c0c30a1e02b0631eaa4cc033c2380fec170bebb0183c1ae1460c03dfd55b4def0e03078372b3d50df14f18498de0ca0baa02ab8330c3caa559ea86b31fc00ced5)).1
private def s539 : State := .scan 151875 284284 23 5
private def z539 : Certificate := (decode 4096 (inflate 156 0x3af0f1e91eac28e303c1818d5c76d63d4dec1805c28f9d218193779e30ad83004ed7b00822cfe67879b1879280f40558ef6ea7aeade0dcc4183c1bf5c1e5d07bba2c37ed2c07e76019e060c143a1836cf2b88eb11c003051ba28b3d609c2874540d4d3c0fd760c784777e6ff9468003037954b06fa116061fe8e03c199e558326e3d37c090c0c9bbde28b0635920aaf5eb65187837d4d54ac65bd4c6c33c1be60f06f60c02e15ec1103851f958fb00)).1
private def s540 : State := .scan 117703125 227497088 61 4
private def z540 : Certificate := (decode 4096 (inflate 117 0x147835c11601c3436c747c090147181e0c1213c3de06ab6dbde89200c54e02b08ed37a4033c0c3fc3c94005787aa1ad97e760c46806c38686d9f402c18c1939636fd0d0ba6f48313c1bf5cf060909e5d54c564a018074342c6f4c9580e1b7f58475eb043045a410c0fac69e606307a86b08e0018eaa5bc0d870d60019ea6f87c5deb40)).1
private def s541 : State := .scan 140484375 270152792 67 4
private def z541 : Certificate := (decode 4096 (inflate 116 0x30b85791a01b0e1a1b63a3ea70555acf391600af234008cda57147945511e552c1ecf55258474600063418cf145f07dba86b03d4c6d5a075e5861d12ac193b826d68a039d9b47ebb064de7113a9c515681a7982421e59b5681c28e003d10a6f40d592800a79bd4c95c606eaa559ea98ac9e4a01939636fd7b0f430ced2614796dab02)).1
private def s542 : State := .scan 163265625 312808496 67 4
private def z542 : Certificate := (decode 4096 (inflate 95 0x5510c0c1e0dfaf4889cee1e6a1faeef46061efcc01837954b07b3d5ae6345adc7a583033d31563b7bd12414bd1c0b84c607d03851c007a39b148b0de06ab061853d4c61d6f350ea5cc4f552562bdbbd79618744ab1ec090c0c9b8327656ae15830de81ab278336db54df02)).1
private def s543 : State := .scan 3796875 7109284 43 5
private def z543 : Certificate := (decode 4096 (inflate 137 0x33661e1e28030b85791a01b0e1a1b63a0db64f7730c3d6155a4def0e831e0de0c9b9eef53106570cc3f5df7c3caa558053cabec411a3588777f5e061bc0d721f6ef5c0d0b9701ad10355c1980617531ea4ac94032736e37c08ac1888b3ccf4c5646801cd56baaa4ab0fc3d3c3c0c01a600ca244302f5a070a395b6f40d591a1ece8b030931bcf4ad7545161dc0f4055764580623369379557b0f)).1
private def s544 : State := .scan 3796875 7109284 37 5
private def z544 : Certificate := (decode 4096 (inflate 108 0xcb8cf19b9a8cdac93ac33c3c3c1bc056a1f6ef5c0d0b1ba3e1e560c445bd658236ddccf0f0f0c07830484f0f170a7a86ab1dbdcc3d73c182427878b857b422c97d773006b8518300f06222c3a9b0b29ec2b079bd0558474601e0c56b46552c07958f5a015b06000c4459e6f87c3ad1da560fe1e561ebac6ed5)).1
private def s545 : State := .power 243 364 5 2 5
private def z545 : Certificate := (decode 4096 (inflate 78 0x3205af9e347863619e0c0cf87981867831da61c061e954ad9e569dccd840c0dd54d9ee830f06f065fdf6dd4db1d061806b9e02ab40ec5c6183c1bc1937784747b4274e158e8f0fdb12eea80b5cec675e1f9565d6ca7cd6bb)).1
private def s546 : State := .scan 8097975 15887872 151 4
private def z546 : Certificate := (decode 4096 (inflate 114 0x790a6f00cf06301b01e0c69dc10be8f7747d82bc033c18c0740b851837ed45a8a783180d80f7a1ab00d0b3c07a28ac888f4b0f5a115a72c15e019e0c603a05c28d75549574806b85180f01b56045883301e15c2b6a47a636ad00ad18a29e0c60360700ac03868f2feac889e9bd4c8b5161a3cae45c06d6b29620cc0a6959eb3a)).1
private def s547 : State := .scan 8097975 15887872 97 4
private def z547 : Certificate := (decode 4096 (inflate 134 0x22a074342c6fc4849bc02bc8886d9e556b51c011c1ba7a02ac8d762445f2faee0cc300b85061806b8d8e86830dd5e77ce0c22cf0bfae1bedd89001e11c1ba7a06c0061853caa56468f5075847001e83c07aaaf0feab0af9c301e03d55781ea98d1ca019e0c603a05c28c181bc7b402db3ddd16a29e0c603603c18d68a62c0303140b80f063a9c0d591103a1a9a5603af64486858ddab40)).1
private def s548 : State := .scan 1114319025 2193970688 157 3
private def z548 : Certificate := (decode 4096 (inflate 126 0x1e17e988de02ab205ca37b0feaf9bedd8900379ca3d531eb940018ef5a39d44a4c67552af7fd2e541a5006b2969deee601850d0b853051aea81aad1b4fb1dd2f637a62ac011ab01be045831c180d4d5ee18ad4e0c58b7918a9d49785f6ec48014688b3e74588aca01f0fa219d6f5255c82f9198330dab02405546f0156468f543a80021ade552c18d5c403d9eb04)).1
private def s549 : State := .scan 1183245975 2328295424 157 3
private def z549 : Certificate := (decode 4096 (inflate 129 0x11d8c87a28d0eca1a0c63bd44c3037a62b06f9c184d2391189819eb424551e23a1964ee8080c1ce2ca56aa83caabd80410b1489fc2e14c146baa98ad2be706006d0cb2d1525785def17004fec06fa0203070db4451611c18baec905567ee50009a47222c782d4001198330dab02405546f01564687b4240474013f061be0480c18f4aa58318f60456d48006eabb22c07b04)).1
private def s550 : State := .scan 1458953775 2865594368 151 3
private def z550 : Certificate := (decode 4096 (inflate 135 0x638fd4a6c10b02f77302cfce0c523f9042cb3ddd16a2efa691c88b053dda55c803006d0818f55258716211619db0b115945fea067b0aac01f9c4791829eb0aac334f30498c7b2994e29b0440476c52b909eaa550004660cde8a2ac011ab22c18d6482c7e4c63d96e6d1055601b65b97ad00b163ba67960030c1bcaa5b6ad090d06036ca643d9d45c003d2a98ed85601c343cde80acdab3a)).1
private def s551 : State := .scan 11487825 22387456 103 4
private def z551 : Certificate := (decode 4096 (inflate 173 0x63064e6427878b8506067806ea0038837954ad41d3c01130c0de28bb6fb7625fe60a3e1e58065a20ec39c1e030c1752ada17284cde270d30af674f6a3c40c77a89da286ab3ad3ec774bd8de98ab0046ac06781aaeae0067954ac7ab5ac1fb402c18c1939909f600560c56a5b1ed96e677008270a4c63d94c87b402b00e1b45cf2b222f67ad00b1480645ec4c33d50d5806d9570b06307ceb85fe633d4b7695ec3cad399318f65fd580606281d12b3cd02e1498ceb7552aefeaba483caabd801857b04)).1
private def s552 : State := .scan 11487825 22387456 73 4
private def z552 : Certificate := (decode 4096 (inflate 189 0x1971b0d867831d1656dee506f2f526ee50315a6f00cf06301b01e11c1ba02267ab0aacd34f849bc02bc18a05c07831830371f67c3fa493ac424de015e0c502e03c18c181b8fb7ad6aba4035c28c0780e56de019ea0aac0342cf01eaabc0f54c55c2c02e1460c0de3d81203063d2a960c7bf8415d8eeecb8f2b6374037b52f01e4681ae08568dd52f5689def44900601ae363a18181b601be16780f60e203755363b280898f4ab088748eea6098f357a0fce0c2bade8a3ff29a9bd44ffaad1be721b1d965a206abab803470041db3a41fa92b06f6c)).1
private def s553 : State := .scan 921097575 1816994816 127 3
private def z553 : Certificate := (decode 4096 (inflate 116 0x606d806f859e03d5578539bd2f5789def0e91dd4c0c15e019e0c603a05c28c181be937f97b01e1133c035c28c0780e56dee553644608537806783180d80f08e0dd00c14f4be2d453c18c06c0d9e46ae00d1c0106d5822023a0033aa981d940462c8ab0ed3cc7060359166d59d15b52008d42c676cc935aca588a8c0ceb780ab1eb22)).1
private def s554 : State := .scan 1223924175 2406290432 157 3
private def z554 : Certificate := (decode 4096 (inflate 116 0xba5ee51106f4155a577bc3a6418036865a314f5856e9f6ea023b62de729ebd2d480379187ace8b115940053d1455d5c0eaa6f585592d86e2f2549a9d855806d96e6126fc3448014688b3e74588aca01f0fa219d6f618b5161bce91bd68517004fc186781ac0070c6357224cfa12023a009fd4e28c0061857a5533c0d61c50f534df42)).1
private def s555 : State := .scan 1223924175 2406290432 103 3
private def z555 : Certificate := (decode 4096 (inflate 122 0x61806b8d8e860606d806f859e03d55785398eaca6c2141478d00250015e1e1e11301c2643d82ba068e06d0541eb3a31afd770bdcf3c6f5255ad69f15944825867a62b30fcaae158061e83b0e1b23d842deb407b51eaf7b944418f52558369e6098c9725a06f7695645a7c1b8f0b8568f0c58b1dd2f637a62ac011a85f3628acc3879567ab5b1dab40)).1
private def s556 : State := .scan 1299630825 2553614336 157 3
private def z556 : Certificate := (decode 4096 (inflate 101 0x18dd687607ab0ab5cef78701a2b88f23053d615601b65329c0cdab422b6a4012b908f6746086c77b11260a79bd61564b61b8bc9526b90440476c52b9087aa4ab85803240f8115800638333e0056c187bb4b0898023b62de07a98ab858022e378a302a6dea1ac03111f6154b17f55c2deb40)).1
private def s557 : State := .scan 1299630825 2553614336 127 3
private def z557 : Certificate := (decode 4096 (inflate 121 0x17a6795da34700302b8d8c8c563320b615883478530ef55d630f684715faee4b4688c4e1a6146baa0ab92fb762400a344626061bd4956008d42e14c7a1aaeae0060a7a02b0cf4bd870d91dd2f7288831fb4ab0ad3c01348e446270d30a37450555b169e609318f65b9a737ad71fc5e4a92f582162c774919ea86b001c32439e5847062eb3d5ad8f6c)).1
private def s558 : State := .scan 12617775 24553984 127 4
private def z558 : Certificate := (decode 4096 (inflate 108 0x305ce1d38dd686593bfa46383ce91da2d6acfdd9c191b30a7a98ab900600dec8795b527b3d5496118e0f383153b0ab3f767a2d4e86b00c444c78c8b8f680808980239341ece9011d01dfd876881ac22600679bcaa567ad038573d3c5462817550d61130031a9a63b6202260f2b5710dbf2c524f77f6f2ac7b02)).1
private def s559 : State := .scan 1333529325 2618610176 151 3
private def z559 : Certificate := (decode 4096 (inflate 127 0x45711e4aeb1acbd239d6371c7ea4ee1fd219d6226008e71e170a63dae3f8bc9525eb042c58ee9237ace9015519e310c33b4c10b120ead8b7982679564494a3feecfcebd8dec2ac036ca65381bc1561c588458676c2c4546eaa56baaa4aba4c5711e467c0208808ed8a57211ed08b1638d9857b002b000de567ad0a1c06900600d59e04481e5bb6182500f2a959eb3a)).1
private def s560 : State := .scan 1333529325 2618610176 103 3
private def z560 : Certificate := (decode 4096 (inflate 114 0x2e1418601ae363a18181b8f8637ed8c8c2e5b6afeaddbedd4044627eb3d50d566da798e0db0feac34f8c84161bebb064de0cc0877ae7adea62fdbedd4073e22c175531561da7c318de50c3d608715faee9006d0ec01863c6410f0bf5dc803006d0ec2a76156447432d1bd4958008e44627fd55d5c01a38020f19f40c445bf40)).1
private def s561 : State := .scan 1416015675 2778933248 151 3
private def z561 : Certificate := (decode 4096 (inflate 103 0x4b63db2dcd398d53554bd689f6ea0227d5b16f304de554bd59fbb3f3a4768ed2c031888cc1986d5a045c000cf3400c07b6ac10b1209c6eb432d7afd29c18dd6840cf5821620dc7a9d0d61c50f2a962eaa62ae9315c44660cdea92b00db28837a06ac889e9bd4c8b5161b53552ac186780aafd93a)).1
private def s562 : State := .scan 13747725 26720512 103 4
private def z562 : Certificate := (decode 4096 (inflate 125 0x11c004762063bd5764207b0b772806d0ec21633c641115479cf92bac60f5ade394a706375a1d854e5f1fc5e4a412c33d8561c5dcc24df402b000c77a6f40d615e06537f922e1484fb3a2b60c0018ad4323b0dc59be0858836e181cda645a8b19bfb00df3a304b63d0b9dceb852631d9162ea8a47d828755dfd861ea1ab2512583534b2ea560f57a552c0f4df42)).1
private def s563 : State := .scan 188325 361088 67 5
private def z563 : Certificate := (decode 4096 (inflate 128 0x61f91edd4c65c780c1e9750f586042982bc3c1bc3d43561ddef440bbd680636787802cf7530e1ac00fe32882f6ad00ac0f2db58c61e3c3c018fd2c1be28ab0f1e0610661800315a98c1a3db20f41556008b70418f5a015a31c11ece8ad4e0c37954ac3d5498738adf9a1e8060a7954aca6960028f2a9bcaa9ea94ac070d9dc00df02430326f0667c017b0f430cdab3a)).1
private def s564 : State := .scan 188325 361088 43 5
private def z564 : Certificate := (decode 4096 (inflate 140 0x7ba3cf11a06b82b8715faec78633c035c28c0780e56de3d5495619a7edd16f59d32ddcc30f035c6c33c0c19f3a4c019e2e15e5a228ccba9bc3d0159c27378300b8507233c18c181b8fc4cf54355ad69e780f555e1a76ad00b0af773003c0789305792c9dd08f0bf5dd201ae14603c072b6f00c3dda580606281701e0c60c0dc79ab428b800791a06b8380588a8c0dfbf2c18c197f83b3362e7752ac3f0f)).1
private def s565 : State := .scan 188325 361088 37 5
private def z565 : Certificate := (decode 4096 (inflate 120 0x1e66c78f17018cf06301b01e0c6b450dbd943c0c0de015e0c502e03c18ea7525927dbbd783300de1e1e429bc033c18c06c0b2c110147940050e8f830dd00ded4bc07aea82ab01f061ba01bda93d81e0b1f60af00cf0e28f4acabac3d681c293185c2ea559969f637aa3e0458833007bfc2c18c3caa83afcfad830af0f06f034ee005757aec6ed5)).1
private def s566 : State := .scan 937536525 1848951104 151 3
private def z566 : Certificate := (decode 4096 (inflate 109 0x175303057806783180e8170a30606fa4dfe5ec07844cf00d70a301e0395b7a303d2ac8901133c035c28c0780e56c36ba068e06a9dad61130037b52067a9e03eee604b276552d3bddd2b600c744b03d415601888c62a70163e53bf381bc51568da798e0c06a6af681120055c31538a4ad9e6f81202aaf780ab29b04)).1
private def s567 : State := .scan 995528475 1962152192 157 3
private def z567 : Certificate := (decode 4096 (inflate 110 0x3d0937805783140b820cde55343b312ff68e00560187a5eb0849bc02bc88830ceaa5e03f392d1bc0556dda798e0d2c9dc00c033c674a9c18d3efcbaef77542b71fd1c08e2bf5d802356037c08b0638301ac8b7a92ae417cf237a86ab0046a1633b645e14f52db567458b180238314f405591aec1821acf2a959eb04)).1
private def s568 : State := .scan 1227496275 2414956544 157 3
private def z568 : Certificate := (decode 4096 (inflate 124 0xd8030df0233afd770694c722313030de98ab1ad3e8a00de729eb422c8bddd5000791bd4355802350b19db324d6ae410c10a9364a923da11f17ebb900600da1964ee0917004fe16336ac08ac0031c19878c2c18c181976e8a0ab0898023b6295c847b422c58ee9688a2b0011c1bc0560c6b4531601888cdb470f2c4546eaa5679a0458b1801bcadd130dab42)).1
private def s569 : State := .scan 1459464075 2867760896 157 3
private def z569 : Certificate := (decode 4096 (inflate 92 0xdd686596882abdcef78701a2b888cc1a3cd5e900e1bce0c54e98ab85803259e560018d685530ed10555d262b888cc198067ed2c031888cc1986d5a045c013fa9c51800c30af4aa6146baaa4aba441b8e7aa1d400018fe1807abd9d182500007954b17f55c2deb40)).1
private def s570 : State := .scan 9665325 18866848 127 4
private def z570 : Certificate := (decode 4096 (inflate 125 0x39c01d5670b97aefee8eca1a0d28d037a86ab26d3f9c18a41be84aaa3c47432c9dd0101839c594ad55079557b0f82185f514587a03e569cc98c7b2dcbd608808ed8b78f59d15b5200a81be1e800c379567aa92c226008ed8aa06f9d45c000c1bc0561fd5601a160f2b5710c336ace9011300476c4c39dc0a2400a6a7a071f90b6ed256b2f0a4c636b534df42)).1
private def s571 : State := .scan 9665325 18866848 73 4
private def z571 : Certificate := (decode 4096 (inflate 169 0x1973af2340361ce2906f0f7f5cf948c3c29cde3d50da79403c4982bc968de98ac6bbde1c063c18c06c0784706e80899ea0aaf73e725003603c238374068e0912003c238374031e86ab004681ae0b2c49828f2dda6105673bbb2e3c8d8c0df4906b8d8679755315c377bd101f061ba01bda9780f2340d704298eaa97ac13edd4342c76f5a043a18033c3c5c283033c037500f01e24c15e4b27700912228f2800a1d1f061ba01bda9780f235333d2ac01728c5925eb07ed00b0630601dab40)).1
private def s572 : State := .scan 918655425 1807787072 163 3
private def z572 : Certificate := (decode 4096 (inflate 108 0x8c4ce35d48cc82d3d235d603006d0ec2175ce912eb1c5dcf3fcd864060e1b4e6354e98b0af520df0f2b460f56b55d220dc7ea464f56ba8003c9139dd09018386c24cf435661e314d2b03fa403868028d11898f680560018ef4cf8115aaa014f2a95aeaa1ab2220031c19806781cad9e6f81203063d2a96dab42)).1
private def s573 : State := .scan 918655425 1807787072 151 3
private def z573 : Certificate := (decode 4096 (inflate 106 0xc60c1e954ae31a3c9460c6b44515ac3a79824d13f5cf5bd5255a769f3fea46640d5e906eb1c5dcf3e5d69821622b28d0541eb422b55740de81ab25b5c9118217799b37a98e8eca1a0d28d05e41f8634afd7725c9682f34de92aeb1c5dcf3c628fc31580063bd5758cf5a145e154e636795749b24bd634d)).1
private def s574 : State := .scan 1000923075 1967297696 157 3
private def z574 : Certificate := (decode 4096 (inflate 126 0x2c5bcf2860067afb8969e609318f65b9e7c45bd0197c7f1792d0542cb042c58ee97b94019eb044060e1b4e633d67456aa8051f005ec020858a40322f62de7969b22304a001348e446270d30a35d56155c2c0192904b0df422b000c77a67c08ad55079557b862b5383188f268fa5a9006f03d03560018d685530e773a2c4198000a81be1e809daf61e56d48f4df42)).1
private def s575 : State := .scan 1000923075 1967297696 127 3
private def z575 : Certificate := (decode 4096 (inflate 130 0x2412319b5d9347064dc606f879698f58d4700b047ac44fca188d9853dda6be52e97b94744195c8221a8f11d0ec2c07ab5b02af7b94441806fc344bfd5d630f67456c13d53d0183ac3d11594682f3591bdad7e5f6ea027fd4bc0ced9042e2bddd16836eb43b0858c7452f77650070de75ee511060baad6ab8580325a061cee08588aca340dea62aeae008987a28b03d4bd8f6c)).1
private def s576 : State := .scan 1329993675 2605340192 127 3
private def z576 : Certificate := (decode 4096 (inflate 91 0x5ea1d38dd687600c37c3fe8e3ac4d643be9a4722313030de032f564b63db2dcc24dff4a70637536d1d08c128004d1bd0358485b78c8221ac130fce2277422b463820c3d531611300471bd01584ee0458904e2a01ea1aae900c37954add82c521ebfc2c18dab3a)).1
private def s577 : State := .scan 13711275 26585104 103 4
private def z577 : Certificate := (decode 4096 (inflate 84 0x8d002515441c1b71c785f365eacadee38e0c30baac2ab904e37536d1e1b852631ecbfab00c0c503a25679b0c86b04c3f23143d3161a78af9a05c260a3cb76c304b63d9e56429bd0155c807a552db5685d7035800cf52cba9587bb643a7702)).1
private def s578 : State := .scan 13711275 26585104 73 4
private def z578 : Certificate := (decode 4096 (inflate 177 0x3173a3c06015e1e1e1133c035c28c0780e56dec10607a552fa1eb0300c6fccc1f7730c00c780b05d50183ae83edd43419806f0f0f214de019e0c6036057e9a630fbba56c3b001b3cab485cb051900a7a291ef64010c07552ced9087ed623817755332e3c01c35819d9331a773a3187ddcc39c64b41c3b24bdbb940368761609901e032f5615f3962de794311b30a1e292f5785def0e0345711e4aedcccf075806311e4aec840eaafbc2c0192d030e77042c4565149a9d0d615e065915aeabe8326e7e8a2b06f6c)).1
private def s579 : State := .scan 1099374525 2157681344 151 3
private def z579 : Certificate := (decode 4096 (inflate 102 0x25115c4792bb2101b5610791faee4138dd687610b1bc1d59fbb3f3af637b0ab00db2dccee8056d4802a06f87a01ecf5e94e63b0dc5e4b40c3bfcbd59fbb3f3a46f5e900e1bce9dce8b16301d9160f5a1183f767e75a2a4b00c622335381ab2221e558f6810e034803006ae218678c40379eb3a)).1
private def s580 : State := .scan 1099374525 2157681344 103 3
private def z580 : Certificate := (decode 4096 (inflate 150 0x2b20361c3436c36c4601f002b8268f0aa548ecd3ba015d834796ca3a33f0f7697adf6ec48070c63794311b37c3e087e5faec011aea5e06f6155d5c0113f58187b424044c0d1063c0560186f2ac18f67acea105d2faec19378330325a0e19ea5eac1be7373cfda0f4ab222d2bddcc00c6e79fb4ae489a547fdd9f9d7b94746a71497ac03188f25764207557de1600c9682a14d821821b1d968c53d4c58578193b2a96ed3f40c445bf40)).1
private def s581 : State := .scan 1460812725 2857469888 103 3
private def z581 : Certificate := (decode 4096 (inflate 115 0x326e00de797503033c1dcb940c56a3b0dc5e4b41790795610e4a3cc3f388f25758c1e83bf32918e0f3af72803572448683437179200a7bb51fc5d10df40890006eaa5583e01222c18c193990c634f15c4060df862b5660d1ed91eaa4b0d3c56226fa04380c0146e8986d5a121ac13031f60c128b49853d015800c3caa6f2ac7b42)).1
private def s582 : State := .scan 15059925 29157856 73 4
private def z582 : Certificate := (decode 4096 (inflate 123 0xc3c787800d870d0db1d1f480c0ced2704fbb98137a300ffaae11d3ec61897582643da11600f589cd76e66146baa0ab16fb7625feaedccdf042c41a15170f405590da69850eabfec1d5c6f6ea18fd14566b980376aa181937bd1822dc17ad00b130fcf9a746085486770f87018f67aa62b251251833caa56019e96eaa55805daea5bd4a571819da4df42)).1
private def s583 : State := .scan 16408575 31730608 97 4
private def z583 : Certificate := (decode 4096 (inflate 107 0x41986008347b65b9e7d6a77082ba4eb1e89642a43be9a470628797ac26b21df4d23837b0ab25b1ed9441bd055844c011c600de071f633d4b78ce960c0018ad4c60cc17540d61356367a3ec146e89560c7ace90d603d9e9587aa930e1ac00342e530eec200c28f80201bcad7540d870d0cbb5d54356468076c)).1
private def s584 : State := .scan 224775 428792 61 5
private def z584 : Certificate := (decode 4096 (inflate 130 0x181977878f0f08537806783180d80f08e0dd0113033c5c2bcec489c947183c5c283033c037500f01e24c15e4b46e8f06b806eaabeb469e63064e6427878b8506067806066d54e646160cad5a228ae21d3c011d8cd51d5436076625feaec847b402b60a3364584ed3d1483b0e70feb0ac5ceab1dd35061e663f4b0f631878f0f07d405587970302500c03c51bcab063d9eb3a)).1
private def s585 : State := .scan 224775 428792 43 5
private def z585 : Certificate := (decode 4096 (inflate 126 0x1f7578a7831116f5d4c0c15e019e0c603a05c28c1819dff9401e7a5eae77b75078300b85061806b8d8e8683427f8775faeeb20d70429bd1455b369f6307d5cf00c9dce8c10d60af00c3d8144a54ea56baa0eb25f9d8f2fa8a2c18e833c1f19edd43065d613ce33e04594018db89f5df7cf4ab11bdf6b4d47c3ccc0f033d4bc1f5d805793b2aa183cadd12ccfb00)).1
private def s586 : State := .scan 1067626575 2093227136 127 3
private def z586 : Certificate := (decode 4096 (inflate 130 0xc1218ae23c95dcf81ab9087651e71bad0ec2c1321e956105769d620d1ed96e79f5a9dc20ae93ac44c011ce3f52cb04304a001348e4474704890028de6879580063a9aacf56b55dea6b21df4d2391163cbd592d8f6cb735c824380d15c44ee045601c34195c8b8f680569cc761b8ba21bf0c56a7063743d81182500f2a95bfaac96c358dec8795a30375537a28aba43d4df42)).1
private def s587 : State := .scan 1067626575 2093227136 97 3
private def z587 : Certificate := (decode 4096 (inflate 183 0x18c180743583ec3781aac4972ddc781968a62c51f9cc9c1818614f41556b0b953b9fb49003fe83bac06235d4d54629b222bbaeb1c5dcf3f69bf91203070de7ed2cbd2aae82f3ec82182152a895a202ac86cecabc23d2ac7b4084178bebb8330c02e141c8c619f964374700821c83eee604a3a39d9331a770f821803eee6073f692000a35d52f571ddef0ec9b1bcba8181be1f222b8aeb10c0c6e79fb403c1d5a177bc5c013fea5e060c6b42aa5ec0abdee51d106572085831c1b610b19b568060853051e5b6ac0a1058318300f6c)).1
private def s588 : State := .power 1163234925 2277923648 97 1 2
private def z588 : Certificate := (decode 4096 (inflate 88 0x6f60c012387462a7436cf650d0b946838709c1efe44572dd628d1189faf2706061be10baa380325a0e1c24f5075c97dba868359f9d7b947473ade555f5734f8371fa9781831ad11497ac38bb9e7c459f00e9000c77aaeb19eb428bc2a12678a2c2ff7d)).1
private def s589 : State := .scan 1163234925 2277923648 103 3
private def z589 : Certificate := (decode 4096 (inflate 166 0x23400da75a1463b64115191bd183c95dcfcb00c3780c1db39486f3af728e8e75828780c1d5c17ce59f9d7b947473ba380420bacf7745a8bbe9a4722313f5cf5bd14fbc803006d0ec01863b64122e009fc2e14cfa12030738b295aaa7bb241e56039c42627d5b16f3957f97ac26b21df4d23911d1c88b106dc71c1861755862d45df4d1bd4355c803006df95b07698243a47598347a1768a62b25b1e06185d50355d207a554f40d8106dc37a06ac8531d5aea80ab2593b2a96dab42)).1
private def s590 : State := .scan 15934725 30782752 67 4
private def z590 : Certificate := (decode 4096 (inflate 113 0x63c31d0c0c0db00df0b3c07aaaf0a7378783740300f2ea80c1d6e1f6ea3eeabf87958787a5631878f1703f06f6c47dd659370360383ce91d925eaf43bde1d23e64761ac6f6508b130fc8c51f404044e466146baa0716061e9bdda558326f7a3030f7e609d99e06b08e87a98b08e8c241231e965d50155832770f2b60c7b40)).1
private def s591 : State := .scan 1277651475 2498367872 103 3
private def z591 : Certificate := (decode 4096 (inflate 107 0x46a7218dcf3f69d6181be0508342fd777a874e375a1d8030c76c9116d1eee9a44fab62de6099f00fa46383cebd8dfef480645ec5bc7ad08c128004d1bd035831802ebb24bd611c007a2590a90ef99f044043a71500f531592d8f030df022b424c2ea6f531577a060c0cf01560187a555e954b1ec2db54df42)).1
private def s592 : State := .scan 17502075 33761728 73 4
private def z592 : Certificate := (decode 4096 (inflate 125 0x1971e56e9abec88326f8386f3f69d6851bcab082b06eb1e8e0f3af728e8cfec90757a9f3818dc71fa919aa3aa0ebc4fb750113ead8b79e5cf7de900c8bd8b7918a9f6957200c01b423da015b5200a81be1e807b596445837c51561e3c0c20cc30006303cc8ec358c1eed2aef4608b5fd57df1e954b1536f549591a004a01f002ddb21d0c0187954de8a30e7702)).1
private def s593 : State := .scan 6075 11284 53 6
private def z593 : Certificate := (decode 4096 (inflate 87 0xc01ae06f2a958307a9bcaa56018f57a56a6965000c7b3d4b06f2a961eeaa5986062ec630f1e060afd66172e9818ec9056553cc60c9cb183d0159db3851c0068caa6f879851aea81e5e8a3d5e95aca597187831cd80b7954ac0cb8c3c18a696dabfc)).1
private def s594 : State := .scan 6075 11284 43 6
private def z594 : Certificate := (decode 4096 (inflate 121 0x7435218eaa5723dba806f03067692b060306f2a96060de81ab1803170af031fc2faf9d806781bcaa560c4ecc78c2ca01e0dedfa01bc0ca6f08ceaa5bc0598657d2c0c6de598fcac3d4c65e8b0d6001a172e880cdab3ae14847abda075c3cb781b0e1ac1d12af3cac3cb8186dea62ae900d7030f7f414f2a9bcaa560180c7a559e95aea80b30fa55)).1
private def s595 : State := .scan 6075 11284 29 6
private def z595 : Certificate := (decode 4096 (inflate 108 0x3dc743079d12b09edd4f0c5c2bc8633e1e5677aeeea307837be16c2c030f2ea6e53c60c14f451871bb22b0306fa126d98bf2b0f066c7419e1e0de0673606ab53b7532fa58318f0f0378053cad27b750d0c6f2a96c3f3b03066d581158f10a0dcc69a560c466d26061dfd580688534b033b49850eabcf2ac6f69)).1
private def s596 : State := .scan 151875 284284 37 6
private def z596 : Certificate := (decode 4096 (inflate 85 0xc78af0f06f880de28ab5bb753c3c0c1e0ceb087760ac03079653ebb885736b645819e86ab1e19d1e068c0f4aa62f94a5829e80ac0c28f879626630fe18187bfdad4d54acfeb3e58038dcecaa581837a02c3018f4aabd2a960183d2db54df02)).1
private def s597 : State := .power 243 364 5 2 6
private def z597 : Certificate := (decode 4096 (inflate 89 0x3d7633f5cc61e0dd54ac3de30d6bb19b78f0336f9ed667879c71ea5a4faeeea30783781833c61601ae08b5fd5733187f0c0c33d53160fd8016be6f087591588f6ea6d9e3cc6dd618c780ab11edd40378183033c5161dca695be0d5a01581ebb18d34d6bb)).1
private def s598 : State := .power 243 364 5 2 7
private def z598 : Certificate := (decode 4096 (inflate 54 0x798db235cec675e76c0c79753f5ee6746181bc3ca695c5ebb1e425eeaa63af6045819b18f03037dfd9f2c1e962ca67463c0c0c7565721c067ace8d6bb)).1
private def s599 : State := .power 243 364 5 2 8
private def z599 : Certificate := (decode 4096 (inflate 6 0xe9e79b54d6bb)).1
private def s600 : State := .power 243 364 5 2 9
private def z600 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s601 : State := .power 243 364 5 2 10
private def z601 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s602 : State := .power 243 364 5 2 11
private def z602 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s603 : State := .power 243 364 5 2 12
private def z603 : Certificate := (decode 4096 (inflate 0 0x0)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s48.Closed ∧ s276.Closed ∧ s545.Closed ∧ s597.Closed ∧ s598.Closed ∧ s599.Closed ∧ s600.Closed ∧ s601.Closed ∧ s602.Closed ∧ s603.Closed := by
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
    checkCertificate_sound z5 s5 [s4] ⟨h4,True.intro⟩ (by decide +kernel)
  have h6 : s6.Closed :=
    checkCertificate_sound z6 s6 [] True.intro (by decide +kernel)
  have h7 : s7.Closed :=
    checkCertificate_sound z7 s7 [s6] ⟨h6,True.intro⟩ (by decide +kernel)
  have h8 : s8.Closed :=
    checkCertificate_sound z8 s8 [] True.intro (by decide +kernel)
  have h9 : s9.Closed :=
    checkCertificate_sound z9 s9 [s8] ⟨h8,True.intro⟩ (by decide +kernel)
  have h10 : s10.Closed :=
    checkCertificate_sound z10 s10 [] True.intro (by decide +kernel)
  have h11 : s11.Closed :=
    checkCertificate_sound z11 s11 [] True.intro (by decide +kernel)
  have h12 : s12.Closed :=
    checkCertificate_sound z12 s12 [] True.intro (by decide +kernel)
  have h13 : s13.Closed :=
    checkCertificate_sound z13 s13 [] True.intro (by decide +kernel)
  have h14 : s14.Closed :=
    checkCertificate_sound z14 s14 [s13,s12,s11,s9,s10] ⟨h13,⟨h12,⟨h11,⟨h9,⟨h10,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h15 : s15.Closed :=
    checkCertificate_sound z15 s15 [] True.intro (by decide +kernel)
  have h16 : s16.Closed :=
    checkCertificate_sound z16 s16 [] True.intro (by decide +kernel)
  have h17 : s17.Closed :=
    checkCertificate_sound z17 s17 [] True.intro (by decide +kernel)
  have h18 : s18.Closed :=
    checkCertificate_sound z18 s18 [s17] ⟨h17,True.intro⟩ (by decide +kernel)
  have h19 : s19.Closed :=
    checkCertificate_sound z19 s19 [s18] ⟨h18,True.intro⟩ (by decide +kernel)
  have h20 : s20.Closed :=
    checkCertificate_sound z20 s20 [s19] ⟨h19,True.intro⟩ (by decide +kernel)
  have h21 : s21.Closed :=
    checkCertificate_sound z21 s21 [s20] ⟨h20,True.intro⟩ (by decide +kernel)
  have h22 : s22.Closed :=
    checkCertificate_sound z22 s22 [s21] ⟨h21,True.intro⟩ (by decide +kernel)
  have h23 : s23.Closed :=
    checkCertificate_sound z23 s23 [s22] ⟨h22,True.intro⟩ (by decide +kernel)
  have h24 : s24.Closed :=
    checkCertificate_sound z24 s24 [] True.intro (by decide +kernel)
  have h25 : s25.Closed :=
    checkCertificate_sound z25 s25 [s23,s16,s15,s24] ⟨h23,⟨h16,⟨h15,⟨h24,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h26 : s26.Closed :=
    checkCertificate_sound z26 s26 [] True.intro (by decide +kernel)
  have h27 : s27.Closed :=
    checkCertificate_sound z27 s27 [] True.intro (by decide +kernel)
  have h28 : s28.Closed :=
    checkCertificate_sound z28 s28 [s27] ⟨h27,True.intro⟩ (by decide +kernel)
  have h29 : s29.Closed :=
    checkCertificate_sound z29 s29 [] True.intro (by decide +kernel)
  have h30 : s30.Closed :=
    checkCertificate_sound z30 s30 [] True.intro (by decide +kernel)
  have h31 : s31.Closed :=
    checkCertificate_sound z31 s31 [s30] ⟨h30,True.intro⟩ (by decide +kernel)
  have h32 : s32.Closed :=
    checkCertificate_sound z32 s32 [] True.intro (by decide +kernel)
  have h33 : s33.Closed :=
    checkCertificate_sound z33 s33 [s32,s31,s29,s28,s26] ⟨h32,⟨h31,⟨h29,⟨h28,⟨h26,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h34 : s34.Closed :=
    checkCertificate_sound z34 s34 [] True.intro (by decide +kernel)
  have h35 : s35.Closed :=
    checkCertificate_sound z35 s35 [s34] ⟨h34,True.intro⟩ (by decide +kernel)
  have h36 : s36.Closed :=
    checkCertificate_sound z36 s36 [s35] ⟨h35,True.intro⟩ (by decide +kernel)
  have h37 : s37.Closed :=
    checkCertificate_sound z37 s37 [s36] ⟨h36,True.intro⟩ (by decide +kernel)
  have h38 : s38.Closed :=
    checkCertificate_sound z38 s38 [] True.intro (by decide +kernel)
  have h39 : s39.Closed :=
    checkCertificate_sound z39 s39 [] True.intro (by decide +kernel)
  have h40 : s40.Closed :=
    checkCertificate_sound z40 s40 [] True.intro (by decide +kernel)
  have h41 : s41.Closed :=
    checkCertificate_sound z41 s41 [] True.intro (by decide +kernel)
  have h42 : s42.Closed :=
    checkCertificate_sound z42 s42 [s41,s40,s39,s38] ⟨h41,⟨h40,⟨h39,⟨h38,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h43 : s43.Closed :=
    checkCertificate_sound z43 s43 [] True.intro (by decide +kernel)
  have h44 : s44.Closed :=
    checkCertificate_sound z44 s44 [s43] ⟨h43,True.intro⟩ (by decide +kernel)
  have h45 : s45.Closed :=
    checkCertificate_sound z45 s45 [s44] ⟨h44,True.intro⟩ (by decide +kernel)
  have h46 : s46.Closed :=
    checkCertificate_sound z46 s46 [] True.intro (by decide +kernel)
  have h47 : s47.Closed :=
    checkCertificate_sound z47 s47 [s46] ⟨h46,True.intro⟩ (by decide +kernel)
  have h48 : s48.Closed :=
    checkCertificate_sound z48 s48 [s14,s7,s2,s5,s33,s25,s42,s37,s45,s47] ⟨h14,⟨h7,⟨h2,⟨h5,⟨h33,⟨h25,⟨h42,⟨h37,⟨h45,⟨h47,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h49 : s49.Closed :=
    checkCertificate_sound z49 s49 [] True.intro (by decide +kernel)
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
    checkCertificate_sound z55 s55 [s54] ⟨h54,True.intro⟩ (by decide +kernel)
  have h56 : s56.Closed :=
    checkCertificate_sound z56 s56 [s55] ⟨h55,True.intro⟩ (by decide +kernel)
  have h57 : s57.Closed :=
    checkCertificate_sound z57 s57 [s56] ⟨h56,True.intro⟩ (by decide +kernel)
  have h58 : s58.Closed :=
    checkCertificate_sound z58 s58 [s57] ⟨h57,True.intro⟩ (by decide +kernel)
  have h59 : s59.Closed :=
    checkCertificate_sound z59 s59 [] True.intro (by decide +kernel)
  have h60 : s60.Closed :=
    checkCertificate_sound z60 s60 [s59] ⟨h59,True.intro⟩ (by decide +kernel)
  have h61 : s61.Closed :=
    checkCertificate_sound z61 s61 [s60] ⟨h60,True.intro⟩ (by decide +kernel)
  have h62 : s62.Closed :=
    checkCertificate_sound z62 s62 [s61] ⟨h61,True.intro⟩ (by decide +kernel)
  have h63 : s63.Closed :=
    checkCertificate_sound z63 s63 [s62] ⟨h62,True.intro⟩ (by decide +kernel)
  have h64 : s64.Closed :=
    checkCertificate_sound z64 s64 [s63] ⟨h63,True.intro⟩ (by decide +kernel)
  have h65 : s65.Closed :=
    checkCertificate_sound z65 s65 [s64] ⟨h64,True.intro⟩ (by decide +kernel)
  have h66 : s66.Closed :=
    checkCertificate_sound z66 s66 [s65] ⟨h65,True.intro⟩ (by decide +kernel)
  have h67 : s67.Closed :=
    checkCertificate_sound z67 s67 [] True.intro (by decide +kernel)
  have h68 : s68.Closed :=
    checkCertificate_sound z68 s68 [s67] ⟨h67,True.intro⟩ (by decide +kernel)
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
    checkCertificate_sound z74 s74 [s73] ⟨h73,True.intro⟩ (by decide +kernel)
  have h75 : s75.Closed :=
    checkCertificate_sound z75 s75 [s74] ⟨h74,True.intro⟩ (by decide +kernel)
  have h76 : s76.Closed :=
    checkCertificate_sound z76 s76 [] True.intro (by decide +kernel)
  have h77 : s77.Closed :=
    checkCertificate_sound z77 s77 [s76] ⟨h76,True.intro⟩ (by decide +kernel)
  have h78 : s78.Closed :=
    checkCertificate_sound z78 s78 [s77] ⟨h77,True.intro⟩ (by decide +kernel)
  have h79 : s79.Closed :=
    checkCertificate_sound z79 s79 [s78] ⟨h78,True.intro⟩ (by decide +kernel)
  have h80 : s80.Closed :=
    checkCertificate_sound z80 s80 [] True.intro (by decide +kernel)
  have h81 : s81.Closed :=
    checkCertificate_sound z81 s81 [s80] ⟨h80,True.intro⟩ (by decide +kernel)
  have h82 : s82.Closed :=
    checkCertificate_sound z82 s82 [s81] ⟨h81,True.intro⟩ (by decide +kernel)
  have h83 : s83.Closed :=
    checkCertificate_sound z83 s83 [] True.intro (by decide +kernel)
  have h84 : s84.Closed :=
    checkCertificate_sound z84 s84 [] True.intro (by decide +kernel)
  have h85 : s85.Closed :=
    checkCertificate_sound z85 s85 [s84] ⟨h84,True.intro⟩ (by decide +kernel)
  have h86 : s86.Closed :=
    checkCertificate_sound z86 s86 [] True.intro (by decide +kernel)
  have h87 : s87.Closed :=
    checkCertificate_sound z87 s87 [] True.intro (by decide +kernel)
  have h88 : s88.Closed :=
    checkCertificate_sound z88 s88 [] True.intro (by decide +kernel)
  have h89 : s89.Closed :=
    checkCertificate_sound z89 s89 [] True.intro (by decide +kernel)
  have h90 : s90.Closed :=
    checkCertificate_sound z90 s90 [s89,s88,s87] ⟨h89,⟨h88,⟨h87,True.intro⟩⟩⟩ (by decide +kernel)
  have h91 : s91.Closed :=
    checkCertificate_sound z91 s91 [s90,s86] ⟨h90,⟨h86,True.intro⟩⟩ (by decide +kernel)
  have h92 : s92.Closed :=
    checkCertificate_sound z92 s92 [s91,s85] ⟨h91,⟨h85,True.intro⟩⟩ (by decide +kernel)
  have h93 : s93.Closed :=
    checkCertificate_sound z93 s93 [s92] ⟨h92,True.intro⟩ (by decide +kernel)
  have h94 : s94.Closed :=
    checkCertificate_sound z94 s94 [s93,s83,s82,s79,s75] ⟨h93,⟨h83,⟨h82,⟨h79,⟨h75,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h95 : s95.Closed :=
    checkCertificate_sound z95 s95 [s94] ⟨h94,True.intro⟩ (by decide +kernel)
  have h96 : s96.Closed :=
    checkCertificate_sound z96 s96 [] True.intro (by decide +kernel)
  have h97 : s97.Closed :=
    checkCertificate_sound z97 s97 [s96] ⟨h96,True.intro⟩ (by decide +kernel)
  have h98 : s98.Closed :=
    checkCertificate_sound z98 s98 [s95,s71,s66,s58,s97] ⟨h95,⟨h71,⟨h66,⟨h58,⟨h97,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h99 : s99.Closed :=
    checkCertificate_sound z99 s99 [] True.intro (by decide +kernel)
  have h100 : s100.Closed :=
    checkCertificate_sound z100 s100 [] True.intro (by decide +kernel)
  have h101 : s101.Closed :=
    checkCertificate_sound z101 s101 [] True.intro (by decide +kernel)
  have h102 : s102.Closed :=
    checkCertificate_sound z102 s102 [] True.intro (by decide +kernel)
  have h103 : s103.Closed :=
    checkCertificate_sound z103 s103 [s102] ⟨h102,True.intro⟩ (by decide +kernel)
  have h104 : s104.Closed :=
    checkCertificate_sound z104 s104 [s103] ⟨h103,True.intro⟩ (by decide +kernel)
  have h105 : s105.Closed :=
    checkCertificate_sound z105 s105 [s104] ⟨h104,True.intro⟩ (by decide +kernel)
  have h106 : s106.Closed :=
    checkCertificate_sound z106 s106 [s105] ⟨h105,True.intro⟩ (by decide +kernel)
  have h107 : s107.Closed :=
    checkCertificate_sound z107 s107 [s106] ⟨h106,True.intro⟩ (by decide +kernel)
  have h108 : s108.Closed :=
    checkCertificate_sound z108 s108 [s107] ⟨h107,True.intro⟩ (by decide +kernel)
  have h109 : s109.Closed :=
    checkCertificate_sound z109 s109 [s108] ⟨h108,True.intro⟩ (by decide +kernel)
  have h110 : s110.Closed :=
    checkCertificate_sound z110 s110 [s109] ⟨h109,True.intro⟩ (by decide +kernel)
  have h111 : s111.Closed :=
    checkCertificate_sound z111 s111 [s110] ⟨h110,True.intro⟩ (by decide +kernel)
  have h112 : s112.Closed :=
    checkCertificate_sound z112 s112 [s111] ⟨h111,True.intro⟩ (by decide +kernel)
  have h113 : s113.Closed :=
    checkCertificate_sound z113 s113 [s112] ⟨h112,True.intro⟩ (by decide +kernel)
  have h114 : s114.Closed :=
    checkCertificate_sound z114 s114 [] True.intro (by decide +kernel)
  have h115 : s115.Closed :=
    checkCertificate_sound z115 s115 [s114] ⟨h114,True.intro⟩ (by decide +kernel)
  have h116 : s116.Closed :=
    checkCertificate_sound z116 s116 [s115] ⟨h115,True.intro⟩ (by decide +kernel)
  have h117 : s117.Closed :=
    checkCertificate_sound z117 s117 [] True.intro (by decide +kernel)
  have h118 : s118.Closed :=
    checkCertificate_sound z118 s118 [s117] ⟨h117,True.intro⟩ (by decide +kernel)
  have h119 : s119.Closed :=
    checkCertificate_sound z119 s119 [s118] ⟨h118,True.intro⟩ (by decide +kernel)
  have h120 : s120.Closed :=
    checkCertificate_sound z120 s120 [s119] ⟨h119,True.intro⟩ (by decide +kernel)
  have h121 : s121.Closed :=
    checkCertificate_sound z121 s121 [s120] ⟨h120,True.intro⟩ (by decide +kernel)
  have h122 : s122.Closed :=
    checkCertificate_sound z122 s122 [] True.intro (by decide +kernel)
  have h123 : s123.Closed :=
    checkCertificate_sound z123 s123 [s122] ⟨h122,True.intro⟩ (by decide +kernel)
  have h124 : s124.Closed :=
    checkCertificate_sound z124 s124 [] True.intro (by decide +kernel)
  have h125 : s125.Closed :=
    checkCertificate_sound z125 s125 [] True.intro (by decide +kernel)
  have h126 : s126.Closed :=
    checkCertificate_sound z126 s126 [] True.intro (by decide +kernel)
  have h127 : s127.Closed :=
    checkCertificate_sound z127 s127 [s126] ⟨h126,True.intro⟩ (by decide +kernel)
  have h128 : s128.Closed :=
    checkCertificate_sound z128 s128 [] True.intro (by decide +kernel)
  have h129 : s129.Closed :=
    checkCertificate_sound z129 s129 [s128] ⟨h128,True.intro⟩ (by decide +kernel)
  have h130 : s130.Closed :=
    checkCertificate_sound z130 s130 [] True.intro (by decide +kernel)
  have h131 : s131.Closed :=
    checkCertificate_sound z131 s131 [] True.intro (by decide +kernel)
  have h132 : s132.Closed :=
    checkCertificate_sound z132 s132 [s131,s130] ⟨h131,⟨h130,True.intro⟩⟩ (by decide +kernel)
  have h133 : s133.Closed :=
    checkCertificate_sound z133 s133 [s132,s129] ⟨h132,⟨h129,True.intro⟩⟩ (by decide +kernel)
  have h134 : s134.Closed :=
    checkCertificate_sound z134 s134 [s133,s127,s125] ⟨h133,⟨h127,⟨h125,True.intro⟩⟩⟩ (by decide +kernel)
  have h135 : s135.Closed :=
    checkCertificate_sound z135 s135 [s134,s124,s123,s121,s116] ⟨h134,⟨h124,⟨h123,⟨h121,⟨h116,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h136 : s136.Closed :=
    checkCertificate_sound z136 s136 [] True.intro (by decide +kernel)
  have h137 : s137.Closed :=
    checkCertificate_sound z137 s137 [s136] ⟨h136,True.intro⟩ (by decide +kernel)
  have h138 : s138.Closed :=
    checkCertificate_sound z138 s138 [] True.intro (by decide +kernel)
  have h139 : s139.Closed :=
    checkCertificate_sound z139 s139 [] True.intro (by decide +kernel)
  have h140 : s140.Closed :=
    checkCertificate_sound z140 s140 [s139] ⟨h139,True.intro⟩ (by decide +kernel)
  have h141 : s141.Closed :=
    checkCertificate_sound z141 s141 [s140] ⟨h140,True.intro⟩ (by decide +kernel)
  have h142 : s142.Closed :=
    checkCertificate_sound z142 s142 [s141] ⟨h141,True.intro⟩ (by decide +kernel)
  have h143 : s143.Closed :=
    checkCertificate_sound z143 s143 [s142] ⟨h142,True.intro⟩ (by decide +kernel)
  have h144 : s144.Closed :=
    checkCertificate_sound z144 s144 [] True.intro (by decide +kernel)
  have h145 : s145.Closed :=
    checkCertificate_sound z145 s145 [s144] ⟨h144,True.intro⟩ (by decide +kernel)
  have h146 : s146.Closed :=
    checkCertificate_sound z146 s146 [s145] ⟨h145,True.intro⟩ (by decide +kernel)
  have h147 : s147.Closed :=
    checkCertificate_sound z147 s147 [] True.intro (by decide +kernel)
  have h148 : s148.Closed :=
    checkCertificate_sound z148 s148 [s147] ⟨h147,True.intro⟩ (by decide +kernel)
  have h149 : s149.Closed :=
    checkCertificate_sound z149 s149 [] True.intro (by decide +kernel)
  have h150 : s150.Closed :=
    checkCertificate_sound z150 s150 [] True.intro (by decide +kernel)
  have h151 : s151.Closed :=
    checkCertificate_sound z151 s151 [] True.intro (by decide +kernel)
  have h152 : s152.Closed :=
    checkCertificate_sound z152 s152 [] True.intro (by decide +kernel)
  have h153 : s153.Closed :=
    checkCertificate_sound z153 s153 [s152,s151,s150,s149] ⟨h152,⟨h151,⟨h150,⟨h149,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h154 : s154.Closed :=
    checkCertificate_sound z154 s154 [s153,s148] ⟨h153,⟨h148,True.intro⟩⟩ (by decide +kernel)
  have h155 : s155.Closed :=
    checkCertificate_sound z155 s155 [] True.intro (by decide +kernel)
  have h156 : s156.Closed :=
    checkCertificate_sound z156 s156 [s155] ⟨h155,True.intro⟩ (by decide +kernel)
  have h157 : s157.Closed :=
    checkCertificate_sound z157 s157 [] True.intro (by decide +kernel)
  have h158 : s158.Closed :=
    checkCertificate_sound z158 s158 [s157] ⟨h157,True.intro⟩ (by decide +kernel)
  have h159 : s159.Closed :=
    checkCertificate_sound z159 s159 [s158] ⟨h158,True.intro⟩ (by decide +kernel)
  have h160 : s160.Closed :=
    checkCertificate_sound z160 s160 [s159] ⟨h159,True.intro⟩ (by decide +kernel)
  have h161 : s161.Closed :=
    checkCertificate_sound z161 s161 [] True.intro (by decide +kernel)
  have h162 : s162.Closed :=
    checkCertificate_sound z162 s162 [s161] ⟨h161,True.intro⟩ (by decide +kernel)
  have h163 : s163.Closed :=
    checkCertificate_sound z163 s163 [] True.intro (by decide +kernel)
  have h164 : s164.Closed :=
    checkCertificate_sound z164 s164 [s163] ⟨h163,True.intro⟩ (by decide +kernel)
  have h165 : s165.Closed :=
    checkCertificate_sound z165 s165 [] True.intro (by decide +kernel)
  have h166 : s166.Closed :=
    checkCertificate_sound z166 s166 [s165] ⟨h165,True.intro⟩ (by decide +kernel)
  have h167 : s167.Closed :=
    checkCertificate_sound z167 s167 [] True.intro (by decide +kernel)
  have h168 : s168.Closed :=
    checkCertificate_sound z168 s168 [] True.intro (by decide +kernel)
  have h169 : s169.Closed :=
    checkCertificate_sound z169 s169 [] True.intro (by decide +kernel)
  have h170 : s170.Closed :=
    checkCertificate_sound z170 s170 [] True.intro (by decide +kernel)
  have h171 : s171.Closed :=
    checkCertificate_sound z171 s171 [s170,s169,s168,s167,s166,s164] ⟨h170,⟨h169,⟨h168,⟨h167,⟨h166,⟨h164,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h172 : s172.Closed :=
    checkCertificate_sound z172 s172 [] True.intro (by decide +kernel)
  have h173 : s173.Closed :=
    checkCertificate_sound z173 s173 [] True.intro (by decide +kernel)
  have h174 : s174.Closed :=
    checkCertificate_sound z174 s174 [] True.intro (by decide +kernel)
  have h175 : s175.Closed :=
    checkCertificate_sound z175 s175 [s174] ⟨h174,True.intro⟩ (by decide +kernel)
  have h176 : s176.Closed :=
    checkCertificate_sound z176 s176 [s175,s173] ⟨h175,⟨h173,True.intro⟩⟩ (by decide +kernel)
  have h177 : s177.Closed :=
    checkCertificate_sound z177 s177 [] True.intro (by decide +kernel)
  have h178 : s178.Closed :=
    checkCertificate_sound z178 s178 [] True.intro (by decide +kernel)
  have h179 : s179.Closed :=
    checkCertificate_sound z179 s179 [s178] ⟨h178,True.intro⟩ (by decide +kernel)
  have h180 : s180.Closed :=
    checkCertificate_sound z180 s180 [] True.intro (by decide +kernel)
  have h181 : s181.Closed :=
    checkCertificate_sound z181 s181 [] True.intro (by decide +kernel)
  have h182 : s182.Closed :=
    checkCertificate_sound z182 s182 [s181,s180,s179,s177] ⟨h181,⟨h180,⟨h179,⟨h177,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h183 : s183.Closed :=
    checkCertificate_sound z183 s183 [] True.intro (by decide +kernel)
  have h184 : s184.Closed :=
    checkCertificate_sound z184 s184 [] True.intro (by decide +kernel)
  have h185 : s185.Closed :=
    checkCertificate_sound z185 s185 [] True.intro (by decide +kernel)
  have h186 : s186.Closed :=
    checkCertificate_sound z186 s186 [] True.intro (by decide +kernel)
  have h187 : s187.Closed :=
    checkCertificate_sound z187 s187 [s186,s185,s184,s183] ⟨h186,⟨h185,⟨h184,⟨h183,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h188 : s188.Closed :=
    checkCertificate_sound z188 s188 [s187,s182,s171,s162,s160,s176,s172,s154,s146,s143,s138,s156] ⟨h187,⟨h182,⟨h171,⟨h162,⟨h160,⟨h176,⟨h172,⟨h154,⟨h146,⟨h143,⟨h138,⟨h156,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h189 : s189.Closed :=
    checkCertificate_sound z189 s189 [s188,s135,s113,s137,s101,s100,s99] ⟨h188,⟨h135,⟨h113,⟨h137,⟨h101,⟨h100,⟨h99,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h190 : s190.Closed :=
    checkCertificate_sound z190 s190 [] True.intro (by decide +kernel)
  have h191 : s191.Closed :=
    checkCertificate_sound z191 s191 [] True.intro (by decide +kernel)
  have h192 : s192.Closed :=
    checkCertificate_sound z192 s192 [s191] ⟨h191,True.intro⟩ (by decide +kernel)
  have h193 : s193.Closed :=
    checkCertificate_sound z193 s193 [s192] ⟨h192,True.intro⟩ (by decide +kernel)
  have h194 : s194.Closed :=
    checkCertificate_sound z194 s194 [] True.intro (by decide +kernel)
  have h195 : s195.Closed :=
    checkCertificate_sound z195 s195 [s194] ⟨h194,True.intro⟩ (by decide +kernel)
  have h196 : s196.Closed :=
    checkCertificate_sound z196 s196 [] True.intro (by decide +kernel)
  have h197 : s197.Closed :=
    checkCertificate_sound z197 s197 [s196] ⟨h196,True.intro⟩ (by decide +kernel)
  have h198 : s198.Closed :=
    checkCertificate_sound z198 s198 [] True.intro (by decide +kernel)
  have h199 : s199.Closed :=
    checkCertificate_sound z199 s199 [] True.intro (by decide +kernel)
  have h200 : s200.Closed :=
    checkCertificate_sound z200 s200 [s199] ⟨h199,True.intro⟩ (by decide +kernel)
  have h201 : s201.Closed :=
    checkCertificate_sound z201 s201 [s200,s198,s197] ⟨h200,⟨h198,⟨h197,True.intro⟩⟩⟩ (by decide +kernel)
  have h202 : s202.Closed :=
    checkCertificate_sound z202 s202 [s201,s195] ⟨h201,⟨h195,True.intro⟩⟩ (by decide +kernel)
  have h203 : s203.Closed :=
    checkCertificate_sound z203 s203 [] True.intro (by decide +kernel)
  have h204 : s204.Closed :=
    checkCertificate_sound z204 s204 [s203] ⟨h203,True.intro⟩ (by decide +kernel)
  have h205 : s205.Closed :=
    checkCertificate_sound z205 s205 [s204] ⟨h204,True.intro⟩ (by decide +kernel)
  have h206 : s206.Closed :=
    checkCertificate_sound z206 s206 [] True.intro (by decide +kernel)
  have h207 : s207.Closed :=
    checkCertificate_sound z207 s207 [s206] ⟨h206,True.intro⟩ (by decide +kernel)
  have h208 : s208.Closed :=
    checkCertificate_sound z208 s208 [] True.intro (by decide +kernel)
  have h209 : s209.Closed :=
    checkCertificate_sound z209 s209 [] True.intro (by decide +kernel)
  have h210 : s210.Closed :=
    checkCertificate_sound z210 s210 [] True.intro (by decide +kernel)
  have h211 : s211.Closed :=
    checkCertificate_sound z211 s211 [s210] ⟨h210,True.intro⟩ (by decide +kernel)
  have h212 : s212.Closed :=
    checkCertificate_sound z212 s212 [s211,s209,s208] ⟨h211,⟨h209,⟨h208,True.intro⟩⟩⟩ (by decide +kernel)
  have h213 : s213.Closed :=
    checkCertificate_sound z213 s213 [s212,s207,s205] ⟨h212,⟨h207,⟨h205,True.intro⟩⟩⟩ (by decide +kernel)
  have h214 : s214.Closed :=
    checkCertificate_sound z214 s214 [] True.intro (by decide +kernel)
  have h215 : s215.Closed :=
    checkCertificate_sound z215 s215 [s214] ⟨h214,True.intro⟩ (by decide +kernel)
  have h216 : s216.Closed :=
    checkCertificate_sound z216 s216 [s215] ⟨h215,True.intro⟩ (by decide +kernel)
  have h217 : s217.Closed :=
    checkCertificate_sound z217 s217 [s216] ⟨h216,True.intro⟩ (by decide +kernel)
  have h218 : s218.Closed :=
    checkCertificate_sound z218 s218 [s217] ⟨h217,True.intro⟩ (by decide +kernel)
  have h219 : s219.Closed :=
    checkCertificate_sound z219 s219 [] True.intro (by decide +kernel)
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
    checkCertificate_sound z225 s225 [] True.intro (by decide +kernel)
  have h226 : s226.Closed :=
    checkCertificate_sound z226 s226 [] True.intro (by decide +kernel)
  have h227 : s227.Closed :=
    checkCertificate_sound z227 s227 [] True.intro (by decide +kernel)
  have h228 : s228.Closed :=
    checkCertificate_sound z228 s228 [] True.intro (by decide +kernel)
  have h229 : s229.Closed :=
    checkCertificate_sound z229 s229 [s228,s227,s226] ⟨h228,⟨h227,⟨h226,True.intro⟩⟩⟩ (by decide +kernel)
  have h230 : s230.Closed :=
    checkCertificate_sound z230 s230 [s229,s225,s224,s223,s222,s219] ⟨h229,⟨h225,⟨h224,⟨h223,⟨h222,⟨h219,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h231 : s231.Closed :=
    checkCertificate_sound z231 s231 [] True.intro (by decide +kernel)
  have h232 : s232.Closed :=
    checkCertificate_sound z232 s232 [] True.intro (by decide +kernel)
  have h233 : s233.Closed :=
    checkCertificate_sound z233 s233 [] True.intro (by decide +kernel)
  have h234 : s234.Closed :=
    checkCertificate_sound z234 s234 [s233] ⟨h233,True.intro⟩ (by decide +kernel)
  have h235 : s235.Closed :=
    checkCertificate_sound z235 s235 [] True.intro (by decide +kernel)
  have h236 : s236.Closed :=
    checkCertificate_sound z236 s236 [] True.intro (by decide +kernel)
  have h237 : s237.Closed :=
    checkCertificate_sound z237 s237 [] True.intro (by decide +kernel)
  have h238 : s238.Closed :=
    checkCertificate_sound z238 s238 [] True.intro (by decide +kernel)
  have h239 : s239.Closed :=
    checkCertificate_sound z239 s239 [s238,s237,s236,s235] ⟨h238,⟨h237,⟨h236,⟨h235,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h240 : s240.Closed :=
    checkCertificate_sound z240 s240 [] True.intro (by decide +kernel)
  have h241 : s241.Closed :=
    checkCertificate_sound z241 s241 [] True.intro (by decide +kernel)
  have h242 : s242.Closed :=
    checkCertificate_sound z242 s242 [s241] ⟨h241,True.intro⟩ (by decide +kernel)
  have h243 : s243.Closed :=
    checkCertificate_sound z243 s243 [] True.intro (by decide +kernel)
  have h244 : s244.Closed :=
    checkCertificate_sound z244 s244 [] True.intro (by decide +kernel)
  have h245 : s245.Closed :=
    checkCertificate_sound z245 s245 [s244] ⟨h244,True.intro⟩ (by decide +kernel)
  have h246 : s246.Closed :=
    checkCertificate_sound z246 s246 [] True.intro (by decide +kernel)
  have h247 : s247.Closed :=
    checkCertificate_sound z247 s247 [] True.intro (by decide +kernel)
  have h248 : s248.Closed :=
    checkCertificate_sound z248 s248 [s247,s246,s245,s243,s242,s240,s239,s234,s232] ⟨h247,⟨h246,⟨h245,⟨h243,⟨h242,⟨h240,⟨h239,⟨h234,⟨h232,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h249 : s249.Closed :=
    checkCertificate_sound z249 s249 [s248,s230,s218,s231,s213,s202,s193] ⟨h248,⟨h230,⟨h218,⟨h231,⟨h213,⟨h202,⟨h193,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h250 : s250.Closed :=
    checkCertificate_sound z250 s250 [] True.intro (by decide +kernel)
  have h251 : s251.Closed :=
    checkCertificate_sound z251 s251 [s250] ⟨h250,True.intro⟩ (by decide +kernel)
  have h252 : s252.Closed :=
    checkCertificate_sound z252 s252 [] True.intro (by decide +kernel)
  have h253 : s253.Closed :=
    checkCertificate_sound z253 s253 [s252] ⟨h252,True.intro⟩ (by decide +kernel)
  have h254 : s254.Closed :=
    checkCertificate_sound z254 s254 [] True.intro (by decide +kernel)
  have h255 : s255.Closed :=
    checkCertificate_sound z255 s255 [s254] ⟨h254,True.intro⟩ (by decide +kernel)
  have h256 : s256.Closed :=
    checkCertificate_sound z256 s256 [] True.intro (by decide +kernel)
  have h257 : s257.Closed :=
    checkCertificate_sound z257 s257 [] True.intro (by decide +kernel)
  have h258 : s258.Closed :=
    checkCertificate_sound z258 s258 [] True.intro (by decide +kernel)
  have h259 : s259.Closed :=
    checkCertificate_sound z259 s259 [s258] ⟨h258,True.intro⟩ (by decide +kernel)
  have h260 : s260.Closed :=
    checkCertificate_sound z260 s260 [s259,s257] ⟨h259,⟨h257,True.intro⟩⟩ (by decide +kernel)
  have h261 : s261.Closed :=
    checkCertificate_sound z261 s261 [s260,s256] ⟨h260,⟨h256,True.intro⟩⟩ (by decide +kernel)
  have h262 : s262.Closed :=
    checkCertificate_sound z262 s262 [s261,s255] ⟨h261,⟨h255,True.intro⟩⟩ (by decide +kernel)
  have h263 : s263.Closed :=
    checkCertificate_sound z263 s263 [] True.intro (by decide +kernel)
  have h264 : s264.Closed :=
    checkCertificate_sound z264 s264 [] True.intro (by decide +kernel)
  have h265 : s265.Closed :=
    checkCertificate_sound z265 s265 [s264] ⟨h264,True.intro⟩ (by decide +kernel)
  have h266 : s266.Closed :=
    checkCertificate_sound z266 s266 [s265,s263] ⟨h265,⟨h263,True.intro⟩⟩ (by decide +kernel)
  have h267 : s267.Closed :=
    checkCertificate_sound z267 s267 [] True.intro (by decide +kernel)
  have h268 : s268.Closed :=
    checkCertificate_sound z268 s268 [] True.intro (by decide +kernel)
  have h269 : s269.Closed :=
    checkCertificate_sound z269 s269 [s268] ⟨h268,True.intro⟩ (by decide +kernel)
  have h270 : s270.Closed :=
    checkCertificate_sound z270 s270 [s269,s267,s266,s262,s253,s251] ⟨h269,⟨h267,⟨h266,⟨h262,⟨h253,⟨h251,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h271 : s271.Closed :=
    checkCertificate_sound z271 s271 [] True.intro (by decide +kernel)
  have h272 : s272.Closed :=
    checkCertificate_sound z272 s272 [s271] ⟨h271,True.intro⟩ (by decide +kernel)
  have h273 : s273.Closed :=
    checkCertificate_sound z273 s273 [] True.intro (by decide +kernel)
  have h274 : s274.Closed :=
    checkCertificate_sound z274 s274 [] True.intro (by decide +kernel)
  have h275 : s275.Closed :=
    checkCertificate_sound z275 s275 [] True.intro (by decide +kernel)
  have h276 : s276.Closed :=
    checkCertificate_sound z276 s276 [s189,s98,s249,s190,s270,s274,s273,s272,s275] ⟨h189,⟨h98,⟨h249,⟨h190,⟨h270,⟨h274,⟨h273,⟨h272,⟨h275,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h277 : s277.Closed :=
    checkCertificate_sound z277 s277 [] True.intro (by decide +kernel)
  have h278 : s278.Closed :=
    checkCertificate_sound z278 s278 [s277] ⟨h277,True.intro⟩ (by decide +kernel)
  have h279 : s279.Closed :=
    checkCertificate_sound z279 s279 [] True.intro (by decide +kernel)
  have h280 : s280.Closed :=
    checkCertificate_sound z280 s280 [] True.intro (by decide +kernel)
  have h281 : s281.Closed :=
    checkCertificate_sound z281 s281 [] True.intro (by decide +kernel)
  have h282 : s282.Closed :=
    checkCertificate_sound z282 s282 [] True.intro (by decide +kernel)
  have h283 : s283.Closed :=
    checkCertificate_sound z283 s283 [] True.intro (by decide +kernel)
  have h284 : s284.Closed :=
    checkCertificate_sound z284 s284 [] True.intro (by decide +kernel)
  have h285 : s285.Closed :=
    checkCertificate_sound z285 s285 [s284,s283] ⟨h284,⟨h283,True.intro⟩⟩ (by decide +kernel)
  have h286 : s286.Closed :=
    checkCertificate_sound z286 s286 [s285,s282,s281,s280] ⟨h285,⟨h282,⟨h281,⟨h280,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h287 : s287.Closed :=
    checkCertificate_sound z287 s287 [s286,s279] ⟨h286,⟨h279,True.intro⟩⟩ (by decide +kernel)
  have h288 : s288.Closed :=
    checkCertificate_sound z288 s288 [] True.intro (by decide +kernel)
  have h289 : s289.Closed :=
    checkCertificate_sound z289 s289 [] True.intro (by decide +kernel)
  have h290 : s290.Closed :=
    checkCertificate_sound z290 s290 [] True.intro (by decide +kernel)
  have h291 : s291.Closed :=
    checkCertificate_sound z291 s291 [] True.intro (by decide +kernel)
  have h292 : s292.Closed :=
    checkCertificate_sound z292 s292 [] True.intro (by decide +kernel)
  have h293 : s293.Closed :=
    checkCertificate_sound z293 s293 [s292,s291] ⟨h292,⟨h291,True.intro⟩⟩ (by decide +kernel)
  have h294 : s294.Closed :=
    checkCertificate_sound z294 s294 [s293,s290,s289] ⟨h293,⟨h290,⟨h289,True.intro⟩⟩⟩ (by decide +kernel)
  have h295 : s295.Closed :=
    checkCertificate_sound z295 s295 [s294,s288] ⟨h294,⟨h288,True.intro⟩⟩ (by decide +kernel)
  have h296 : s296.Closed :=
    checkCertificate_sound z296 s296 [] True.intro (by decide +kernel)
  have h297 : s297.Closed :=
    checkCertificate_sound z297 s297 [] True.intro (by decide +kernel)
  have h298 : s298.Closed :=
    checkCertificate_sound z298 s298 [] True.intro (by decide +kernel)
  have h299 : s299.Closed :=
    checkCertificate_sound z299 s299 [] True.intro (by decide +kernel)
  have h300 : s300.Closed :=
    checkCertificate_sound z300 s300 [] True.intro (by decide +kernel)
  have h301 : s301.Closed :=
    checkCertificate_sound z301 s301 [] True.intro (by decide +kernel)
  have h302 : s302.Closed :=
    checkCertificate_sound z302 s302 [s301,s300,s299,s298] ⟨h301,⟨h300,⟨h299,⟨h298,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h303 : s303.Closed :=
    checkCertificate_sound z303 s303 [] True.intro (by decide +kernel)
  have h304 : s304.Closed :=
    checkCertificate_sound z304 s304 [] True.intro (by decide +kernel)
  have h305 : s305.Closed :=
    checkCertificate_sound z305 s305 [s304,s303] ⟨h304,⟨h303,True.intro⟩⟩ (by decide +kernel)
  have h306 : s306.Closed :=
    checkCertificate_sound z306 s306 [] True.intro (by decide +kernel)
  have h307 : s307.Closed :=
    checkCertificate_sound z307 s307 [s306,s305,s302,s297,s296] ⟨h306,⟨h305,⟨h302,⟨h297,⟨h296,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h308 : s308.Closed :=
    checkCertificate_sound z308 s308 [s307,s295,s287] ⟨h307,⟨h295,⟨h287,True.intro⟩⟩⟩ (by decide +kernel)
  have h309 : s309.Closed :=
    checkCertificate_sound z309 s309 [] True.intro (by decide +kernel)
  have h310 : s310.Closed :=
    checkCertificate_sound z310 s310 [] True.intro (by decide +kernel)
  have h311 : s311.Closed :=
    checkCertificate_sound z311 s311 [] True.intro (by decide +kernel)
  have h312 : s312.Closed :=
    checkCertificate_sound z312 s312 [] True.intro (by decide +kernel)
  have h313 : s313.Closed :=
    checkCertificate_sound z313 s313 [s312,s311,s310] ⟨h312,⟨h311,⟨h310,True.intro⟩⟩⟩ (by decide +kernel)
  have h314 : s314.Closed :=
    checkCertificate_sound z314 s314 [s313,s309] ⟨h313,⟨h309,True.intro⟩⟩ (by decide +kernel)
  have h315 : s315.Closed :=
    checkCertificate_sound z315 s315 [s314] ⟨h314,True.intro⟩ (by decide +kernel)
  have h316 : s316.Closed :=
    checkCertificate_sound z316 s316 [] True.intro (by decide +kernel)
  have h317 : s317.Closed :=
    checkCertificate_sound z317 s317 [] True.intro (by decide +kernel)
  have h318 : s318.Closed :=
    checkCertificate_sound z318 s318 [] True.intro (by decide +kernel)
  have h319 : s319.Closed :=
    checkCertificate_sound z319 s319 [] True.intro (by decide +kernel)
  have h320 : s320.Closed :=
    checkCertificate_sound z320 s320 [] True.intro (by decide +kernel)
  have h321 : s321.Closed :=
    checkCertificate_sound z321 s321 [] True.intro (by decide +kernel)
  have h322 : s322.Closed :=
    checkCertificate_sound z322 s322 [s321,s320,s319] ⟨h321,⟨h320,⟨h319,True.intro⟩⟩⟩ (by decide +kernel)
  have h323 : s323.Closed :=
    checkCertificate_sound z323 s323 [s322,s318,s317] ⟨h322,⟨h318,⟨h317,True.intro⟩⟩⟩ (by decide +kernel)
  have h324 : s324.Closed :=
    checkCertificate_sound z324 s324 [] True.intro (by decide +kernel)
  have h325 : s325.Closed :=
    checkCertificate_sound z325 s325 [] True.intro (by decide +kernel)
  have h326 : s326.Closed :=
    checkCertificate_sound z326 s326 [] True.intro (by decide +kernel)
  have h327 : s327.Closed :=
    checkCertificate_sound z327 s327 [] True.intro (by decide +kernel)
  have h328 : s328.Closed :=
    checkCertificate_sound z328 s328 [s327,s326,s325,s324] ⟨h327,⟨h326,⟨h325,⟨h324,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h329 : s329.Closed :=
    checkCertificate_sound z329 s329 [] True.intro (by decide +kernel)
  have h330 : s330.Closed :=
    checkCertificate_sound z330 s330 [] True.intro (by decide +kernel)
  have h331 : s331.Closed :=
    checkCertificate_sound z331 s331 [] True.intro (by decide +kernel)
  have h332 : s332.Closed :=
    checkCertificate_sound z332 s332 [s331,s330,s329] ⟨h331,⟨h330,⟨h329,True.intro⟩⟩⟩ (by decide +kernel)
  have h333 : s333.Closed :=
    checkCertificate_sound z333 s333 [s332,s328,s323,s316,s315] ⟨h332,⟨h328,⟨h323,⟨h316,⟨h315,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h334 : s334.Closed :=
    checkCertificate_sound z334 s334 [] True.intro (by decide +kernel)
  have h335 : s335.Closed :=
    checkCertificate_sound z335 s335 [] True.intro (by decide +kernel)
  have h336 : s336.Closed :=
    checkCertificate_sound z336 s336 [s335] ⟨h335,True.intro⟩ (by decide +kernel)
  have h337 : s337.Closed :=
    checkCertificate_sound z337 s337 [s336] ⟨h336,True.intro⟩ (by decide +kernel)
  have h338 : s338.Closed :=
    checkCertificate_sound z338 s338 [s337] ⟨h337,True.intro⟩ (by decide +kernel)
  have h339 : s339.Closed :=
    checkCertificate_sound z339 s339 [] True.intro (by decide +kernel)
  have h340 : s340.Closed :=
    checkCertificate_sound z340 s340 [s339] ⟨h339,True.intro⟩ (by decide +kernel)
  have h341 : s341.Closed :=
    checkCertificate_sound z341 s341 [s340] ⟨h340,True.intro⟩ (by decide +kernel)
  have h342 : s342.Closed :=
    checkCertificate_sound z342 s342 [s341] ⟨h341,True.intro⟩ (by decide +kernel)
  have h343 : s343.Closed :=
    checkCertificate_sound z343 s343 [] True.intro (by decide +kernel)
  have h344 : s344.Closed :=
    checkCertificate_sound z344 s344 [s343] ⟨h343,True.intro⟩ (by decide +kernel)
  have h345 : s345.Closed :=
    checkCertificate_sound z345 s345 [s344] ⟨h344,True.intro⟩ (by decide +kernel)
  have h346 : s346.Closed :=
    checkCertificate_sound z346 s346 [] True.intro (by decide +kernel)
  have h347 : s347.Closed :=
    checkCertificate_sound z347 s347 [] True.intro (by decide +kernel)
  have h348 : s348.Closed :=
    checkCertificate_sound z348 s348 [] True.intro (by decide +kernel)
  have h349 : s349.Closed :=
    checkCertificate_sound z349 s349 [] True.intro (by decide +kernel)
  have h350 : s350.Closed :=
    checkCertificate_sound z350 s350 [s349] ⟨h349,True.intro⟩ (by decide +kernel)
  have h351 : s351.Closed :=
    checkCertificate_sound z351 s351 [s350,s348,s347] ⟨h350,⟨h348,⟨h347,True.intro⟩⟩⟩ (by decide +kernel)
  have h352 : s352.Closed :=
    checkCertificate_sound z352 s352 [s351,s346] ⟨h351,⟨h346,True.intro⟩⟩ (by decide +kernel)
  have h353 : s353.Closed :=
    checkCertificate_sound z353 s353 [s352,s345] ⟨h352,⟨h345,True.intro⟩⟩ (by decide +kernel)
  have h354 : s354.Closed :=
    checkCertificate_sound z354 s354 [s353,s342,s338] ⟨h353,⟨h342,⟨h338,True.intro⟩⟩⟩ (by decide +kernel)
  have h355 : s355.Closed :=
    checkCertificate_sound z355 s355 [] True.intro (by decide +kernel)
  have h356 : s356.Closed :=
    checkCertificate_sound z356 s356 [] True.intro (by decide +kernel)
  have h357 : s357.Closed :=
    checkCertificate_sound z357 s357 [] True.intro (by decide +kernel)
  have h358 : s358.Closed :=
    checkCertificate_sound z358 s358 [] True.intro (by decide +kernel)
  have h359 : s359.Closed :=
    checkCertificate_sound z359 s359 [s358,s357] ⟨h358,⟨h357,True.intro⟩⟩ (by decide +kernel)
  have h360 : s360.Closed :=
    checkCertificate_sound z360 s360 [s359,s356,s355] ⟨h359,⟨h356,⟨h355,True.intro⟩⟩⟩ (by decide +kernel)
  have h361 : s361.Closed :=
    checkCertificate_sound z361 s361 [] True.intro (by decide +kernel)
  have h362 : s362.Closed :=
    checkCertificate_sound z362 s362 [s361] ⟨h361,True.intro⟩ (by decide +kernel)
  have h363 : s363.Closed :=
    checkCertificate_sound z363 s363 [s362] ⟨h362,True.intro⟩ (by decide +kernel)
  have h364 : s364.Closed :=
    checkCertificate_sound z364 s364 [s363] ⟨h363,True.intro⟩ (by decide +kernel)
  have h365 : s365.Closed :=
    checkCertificate_sound z365 s365 [s364] ⟨h364,True.intro⟩ (by decide +kernel)
  have h366 : s366.Closed :=
    checkCertificate_sound z366 s366 [s365] ⟨h365,True.intro⟩ (by decide +kernel)
  have h367 : s367.Closed :=
    checkCertificate_sound z367 s367 [s366] ⟨h366,True.intro⟩ (by decide +kernel)
  have h368 : s368.Closed :=
    checkCertificate_sound z368 s368 [s367] ⟨h367,True.intro⟩ (by decide +kernel)
  have h369 : s369.Closed :=
    checkCertificate_sound z369 s369 [s368] ⟨h368,True.intro⟩ (by decide +kernel)
  have h370 : s370.Closed :=
    checkCertificate_sound z370 s370 [] True.intro (by decide +kernel)
  have h371 : s371.Closed :=
    checkCertificate_sound z371 s371 [s370] ⟨h370,True.intro⟩ (by decide +kernel)
  have h372 : s372.Closed :=
    checkCertificate_sound z372 s372 [s371] ⟨h371,True.intro⟩ (by decide +kernel)
  have h373 : s373.Closed :=
    checkCertificate_sound z373 s373 [s372] ⟨h372,True.intro⟩ (by decide +kernel)
  have h374 : s374.Closed :=
    checkCertificate_sound z374 s374 [s373] ⟨h373,True.intro⟩ (by decide +kernel)
  have h375 : s375.Closed :=
    checkCertificate_sound z375 s375 [s374] ⟨h374,True.intro⟩ (by decide +kernel)
  have h376 : s376.Closed :=
    checkCertificate_sound z376 s376 [] True.intro (by decide +kernel)
  have h377 : s377.Closed :=
    checkCertificate_sound z377 s377 [s376] ⟨h376,True.intro⟩ (by decide +kernel)
  have h378 : s378.Closed :=
    checkCertificate_sound z378 s378 [s377] ⟨h377,True.intro⟩ (by decide +kernel)
  have h379 : s379.Closed :=
    checkCertificate_sound z379 s379 [s378] ⟨h378,True.intro⟩ (by decide +kernel)
  have h380 : s380.Closed :=
    checkCertificate_sound z380 s380 [] True.intro (by decide +kernel)
  have h381 : s381.Closed :=
    checkCertificate_sound z381 s381 [s380] ⟨h380,True.intro⟩ (by decide +kernel)
  have h382 : s382.Closed :=
    checkCertificate_sound z382 s382 [] True.intro (by decide +kernel)
  have h383 : s383.Closed :=
    checkCertificate_sound z383 s383 [] True.intro (by decide +kernel)
  have h384 : s384.Closed :=
    checkCertificate_sound z384 s384 [s383] ⟨h383,True.intro⟩ (by decide +kernel)
  have h385 : s385.Closed :=
    checkCertificate_sound z385 s385 [] True.intro (by decide +kernel)
  have h386 : s386.Closed :=
    checkCertificate_sound z386 s386 [] True.intro (by decide +kernel)
  have h387 : s387.Closed :=
    checkCertificate_sound z387 s387 [] True.intro (by decide +kernel)
  have h388 : s388.Closed :=
    checkCertificate_sound z388 s388 [] True.intro (by decide +kernel)
  have h389 : s389.Closed :=
    checkCertificate_sound z389 s389 [s388] ⟨h388,True.intro⟩ (by decide +kernel)
  have h390 : s390.Closed :=
    checkCertificate_sound z390 s390 [s389] ⟨h389,True.intro⟩ (by decide +kernel)
  have h391 : s391.Closed :=
    checkCertificate_sound z391 s391 [s390,s387] ⟨h390,⟨h387,True.intro⟩⟩ (by decide +kernel)
  have h392 : s392.Closed :=
    checkCertificate_sound z392 s392 [s391,s386,s385,s384,s382,s381] ⟨h391,⟨h386,⟨h385,⟨h384,⟨h382,⟨h381,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h393 : s393.Closed :=
    checkCertificate_sound z393 s393 [s392] ⟨h392,True.intro⟩ (by decide +kernel)
  have h394 : s394.Closed :=
    checkCertificate_sound z394 s394 [s393,s379,s375] ⟨h393,⟨h379,⟨h375,True.intro⟩⟩⟩ (by decide +kernel)
  have h395 : s395.Closed :=
    checkCertificate_sound z395 s395 [] True.intro (by decide +kernel)
  have h396 : s396.Closed :=
    checkCertificate_sound z396 s396 [] True.intro (by decide +kernel)
  have h397 : s397.Closed :=
    checkCertificate_sound z397 s397 [] True.intro (by decide +kernel)
  have h398 : s398.Closed :=
    checkCertificate_sound z398 s398 [] True.intro (by decide +kernel)
  have h399 : s399.Closed :=
    checkCertificate_sound z399 s399 [s398,s397,s396,s395] ⟨h398,⟨h397,⟨h396,⟨h395,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h400 : s400.Closed :=
    checkCertificate_sound z400 s400 [s399] ⟨h399,True.intro⟩ (by decide +kernel)
  have h401 : s401.Closed :=
    checkCertificate_sound z401 s401 [] True.intro (by decide +kernel)
  have h402 : s402.Closed :=
    checkCertificate_sound z402 s402 [] True.intro (by decide +kernel)
  have h403 : s403.Closed :=
    checkCertificate_sound z403 s403 [] True.intro (by decide +kernel)
  have h404 : s404.Closed :=
    checkCertificate_sound z404 s404 [] True.intro (by decide +kernel)
  have h405 : s405.Closed :=
    checkCertificate_sound z405 s405 [s404,s403,s402,s401] ⟨h404,⟨h403,⟨h402,⟨h401,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h406 : s406.Closed :=
    checkCertificate_sound z406 s406 [] True.intro (by decide +kernel)
  have h407 : s407.Closed :=
    checkCertificate_sound z407 s407 [] True.intro (by decide +kernel)
  have h408 : s408.Closed :=
    checkCertificate_sound z408 s408 [] True.intro (by decide +kernel)
  have h409 : s409.Closed :=
    checkCertificate_sound z409 s409 [] True.intro (by decide +kernel)
  have h410 : s410.Closed :=
    checkCertificate_sound z410 s410 [s409,s408,s407,s406] ⟨h409,⟨h408,⟨h407,⟨h406,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h411 : s411.Closed :=
    checkCertificate_sound z411 s411 [] True.intro (by decide +kernel)
  have h412 : s412.Closed :=
    checkCertificate_sound z412 s412 [s411] ⟨h411,True.intro⟩ (by decide +kernel)
  have h413 : s413.Closed :=
    checkCertificate_sound z413 s413 [s412] ⟨h412,True.intro⟩ (by decide +kernel)
  have h414 : s414.Closed :=
    checkCertificate_sound z414 s414 [] True.intro (by decide +kernel)
  have h415 : s415.Closed :=
    checkCertificate_sound z415 s415 [] True.intro (by decide +kernel)
  have h416 : s416.Closed :=
    checkCertificate_sound z416 s416 [s415] ⟨h415,True.intro⟩ (by decide +kernel)
  have h417 : s417.Closed :=
    checkCertificate_sound z417 s417 [] True.intro (by decide +kernel)
  have h418 : s418.Closed :=
    checkCertificate_sound z418 s418 [] True.intro (by decide +kernel)
  have h419 : s419.Closed :=
    checkCertificate_sound z419 s419 [s418,s417] ⟨h418,⟨h417,True.intro⟩⟩ (by decide +kernel)
  have h420 : s420.Closed :=
    checkCertificate_sound z420 s420 [s419,s416] ⟨h419,⟨h416,True.intro⟩⟩ (by decide +kernel)
  have h421 : s421.Closed :=
    checkCertificate_sound z421 s421 [] True.intro (by decide +kernel)
  have h422 : s422.Closed :=
    checkCertificate_sound z422 s422 [] True.intro (by decide +kernel)
  have h423 : s423.Closed :=
    checkCertificate_sound z423 s423 [s422] ⟨h422,True.intro⟩ (by decide +kernel)
  have h424 : s424.Closed :=
    checkCertificate_sound z424 s424 [] True.intro (by decide +kernel)
  have h425 : s425.Closed :=
    checkCertificate_sound z425 s425 [s424] ⟨h424,True.intro⟩ (by decide +kernel)
  have h426 : s426.Closed :=
    checkCertificate_sound z426 s426 [] True.intro (by decide +kernel)
  have h427 : s427.Closed :=
    checkCertificate_sound z427 s427 [] True.intro (by decide +kernel)
  have h428 : s428.Closed :=
    checkCertificate_sound z428 s428 [s427] ⟨h427,True.intro⟩ (by decide +kernel)
  have h429 : s429.Closed :=
    checkCertificate_sound z429 s429 [s428,s426,s425,s423,s421,s420,s414,s413] ⟨h428,⟨h426,⟨h425,⟨h423,⟨h421,⟨h420,⟨h414,⟨h413,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h430 : s430.Closed :=
    checkCertificate_sound z430 s430 [s429,s410,s405,s400,s394,s369,s360,s354,s334] ⟨h429,⟨h410,⟨h405,⟨h400,⟨h394,⟨h369,⟨h360,⟨h354,⟨h334,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h431 : s431.Closed :=
    checkCertificate_sound z431 s431 [] True.intro (by decide +kernel)
  have h432 : s432.Closed :=
    checkCertificate_sound z432 s432 [] True.intro (by decide +kernel)
  have h433 : s433.Closed :=
    checkCertificate_sound z433 s433 [] True.intro (by decide +kernel)
  have h434 : s434.Closed :=
    checkCertificate_sound z434 s434 [] True.intro (by decide +kernel)
  have h435 : s435.Closed :=
    checkCertificate_sound z435 s435 [] True.intro (by decide +kernel)
  have h436 : s436.Closed :=
    checkCertificate_sound z436 s436 [] True.intro (by decide +kernel)
  have h437 : s437.Closed :=
    checkCertificate_sound z437 s437 [s436,s435,s434,s433] ⟨h436,⟨h435,⟨h434,⟨h433,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h438 : s438.Closed :=
    checkCertificate_sound z438 s438 [] True.intro (by decide +kernel)
  have h439 : s439.Closed :=
    checkCertificate_sound z439 s439 [] True.intro (by decide +kernel)
  have h440 : s440.Closed :=
    checkCertificate_sound z440 s440 [s439] ⟨h439,True.intro⟩ (by decide +kernel)
  have h441 : s441.Closed :=
    checkCertificate_sound z441 s441 [s440] ⟨h440,True.intro⟩ (by decide +kernel)
  have h442 : s442.Closed :=
    checkCertificate_sound z442 s442 [] True.intro (by decide +kernel)
  have h443 : s443.Closed :=
    checkCertificate_sound z443 s443 [s442] ⟨h442,True.intro⟩ (by decide +kernel)
  have h444 : s444.Closed :=
    checkCertificate_sound z444 s444 [] True.intro (by decide +kernel)
  have h445 : s445.Closed :=
    checkCertificate_sound z445 s445 [] True.intro (by decide +kernel)
  have h446 : s446.Closed :=
    checkCertificate_sound z446 s446 [s445] ⟨h445,True.intro⟩ (by decide +kernel)
  have h447 : s447.Closed :=
    checkCertificate_sound z447 s447 [s446] ⟨h446,True.intro⟩ (by decide +kernel)
  have h448 : s448.Closed :=
    checkCertificate_sound z448 s448 [] True.intro (by decide +kernel)
  have h449 : s449.Closed :=
    checkCertificate_sound z449 s449 [] True.intro (by decide +kernel)
  have h450 : s450.Closed :=
    checkCertificate_sound z450 s450 [] True.intro (by decide +kernel)
  have h451 : s451.Closed :=
    checkCertificate_sound z451 s451 [] True.intro (by decide +kernel)
  have h452 : s452.Closed :=
    checkCertificate_sound z452 s452 [s451,s450] ⟨h451,⟨h450,True.intro⟩⟩ (by decide +kernel)
  have h453 : s453.Closed :=
    checkCertificate_sound z453 s453 [s452,s449] ⟨h452,⟨h449,True.intro⟩⟩ (by decide +kernel)
  have h454 : s454.Closed :=
    checkCertificate_sound z454 s454 [s453,s448,s447,s444,s443,s441,s438] ⟨h453,⟨h448,⟨h447,⟨h444,⟨h443,⟨h441,⟨h438,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h455 : s455.Closed :=
    checkCertificate_sound z455 s455 [] True.intro (by decide +kernel)
  have h456 : s456.Closed :=
    checkCertificate_sound z456 s456 [] True.intro (by decide +kernel)
  have h457 : s457.Closed :=
    checkCertificate_sound z457 s457 [] True.intro (by decide +kernel)
  have h458 : s458.Closed :=
    checkCertificate_sound z458 s458 [s457] ⟨h457,True.intro⟩ (by decide +kernel)
  have h459 : s459.Closed :=
    checkCertificate_sound z459 s459 [] True.intro (by decide +kernel)
  have h460 : s460.Closed :=
    checkCertificate_sound z460 s460 [] True.intro (by decide +kernel)
  have h461 : s461.Closed :=
    checkCertificate_sound z461 s461 [] True.intro (by decide +kernel)
  have h462 : s462.Closed :=
    checkCertificate_sound z462 s462 [] True.intro (by decide +kernel)
  have h463 : s463.Closed :=
    checkCertificate_sound z463 s463 [] True.intro (by decide +kernel)
  have h464 : s464.Closed :=
    checkCertificate_sound z464 s464 [] True.intro (by decide +kernel)
  have h465 : s465.Closed :=
    checkCertificate_sound z465 s465 [] True.intro (by decide +kernel)
  have h466 : s466.Closed :=
    checkCertificate_sound z466 s466 [s465,s464,s463] ⟨h465,⟨h464,⟨h463,True.intro⟩⟩⟩ (by decide +kernel)
  have h467 : s467.Closed :=
    checkCertificate_sound z467 s467 [] True.intro (by decide +kernel)
  have h468 : s468.Closed :=
    checkCertificate_sound z468 s468 [] True.intro (by decide +kernel)
  have h469 : s469.Closed :=
    checkCertificate_sound z469 s469 [s468,s467,s466,s462] ⟨h468,⟨h467,⟨h466,⟨h462,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h470 : s470.Closed :=
    checkCertificate_sound z470 s470 [s469,s461,s460,s459,s458,s456,s455] ⟨h469,⟨h461,⟨h460,⟨h459,⟨h458,⟨h456,⟨h455,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h471 : s471.Closed :=
    checkCertificate_sound z471 s471 [s470,s454,s437,s432] ⟨h470,⟨h454,⟨h437,⟨h432,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h472 : s472.Closed :=
    checkCertificate_sound z472 s472 [] True.intro (by decide +kernel)
  have h473 : s473.Closed :=
    checkCertificate_sound z473 s473 [] True.intro (by decide +kernel)
  have h474 : s474.Closed :=
    checkCertificate_sound z474 s474 [] True.intro (by decide +kernel)
  have h475 : s475.Closed :=
    checkCertificate_sound z475 s475 [s474] ⟨h474,True.intro⟩ (by decide +kernel)
  have h476 : s476.Closed :=
    checkCertificate_sound z476 s476 [] True.intro (by decide +kernel)
  have h477 : s477.Closed :=
    checkCertificate_sound z477 s477 [] True.intro (by decide +kernel)
  have h478 : s478.Closed :=
    checkCertificate_sound z478 s478 [s477,s476] ⟨h477,⟨h476,True.intro⟩⟩ (by decide +kernel)
  have h479 : s479.Closed :=
    checkCertificate_sound z479 s479 [] True.intro (by decide +kernel)
  have h480 : s480.Closed :=
    checkCertificate_sound z480 s480 [] True.intro (by decide +kernel)
  have h481 : s481.Closed :=
    checkCertificate_sound z481 s481 [] True.intro (by decide +kernel)
  have h482 : s482.Closed :=
    checkCertificate_sound z482 s482 [] True.intro (by decide +kernel)
  have h483 : s483.Closed :=
    checkCertificate_sound z483 s483 [] True.intro (by decide +kernel)
  have h484 : s484.Closed :=
    checkCertificate_sound z484 s484 [] True.intro (by decide +kernel)
  have h485 : s485.Closed :=
    checkCertificate_sound z485 s485 [] True.intro (by decide +kernel)
  have h486 : s486.Closed :=
    checkCertificate_sound z486 s486 [s485,s484,s483] ⟨h485,⟨h484,⟨h483,True.intro⟩⟩⟩ (by decide +kernel)
  have h487 : s487.Closed :=
    checkCertificate_sound z487 s487 [s486,s482,s481,s480,s479] ⟨h486,⟨h482,⟨h481,⟨h480,⟨h479,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h488 : s488.Closed :=
    checkCertificate_sound z488 s488 [] True.intro (by decide +kernel)
  have h489 : s489.Closed :=
    checkCertificate_sound z489 s489 [] True.intro (by decide +kernel)
  have h490 : s490.Closed :=
    checkCertificate_sound z490 s490 [] True.intro (by decide +kernel)
  have h491 : s491.Closed :=
    checkCertificate_sound z491 s491 [s490,s489,s488] ⟨h490,⟨h489,⟨h488,True.intro⟩⟩⟩ (by decide +kernel)
  have h492 : s492.Closed :=
    checkCertificate_sound z492 s492 [s491,s487,s478,s475,s473,s472,s471,s430,s431] ⟨h491,⟨h487,⟨h478,⟨h475,⟨h473,⟨h472,⟨h471,⟨h430,⟨h431,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h493 : s493.Closed :=
    checkCertificate_sound z493 s493 [s492,s333,s308,s278] ⟨h492,⟨h333,⟨h308,⟨h278,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h494 : s494.Closed :=
    checkCertificate_sound z494 s494 [] True.intro (by decide +kernel)
  have h495 : s495.Closed :=
    checkCertificate_sound z495 s495 [s494] ⟨h494,True.intro⟩ (by decide +kernel)
  have h496 : s496.Closed :=
    checkCertificate_sound z496 s496 [s495] ⟨h495,True.intro⟩ (by decide +kernel)
  have h497 : s497.Closed :=
    checkCertificate_sound z497 s497 [s496] ⟨h496,True.intro⟩ (by decide +kernel)
  have h498 : s498.Closed :=
    checkCertificate_sound z498 s498 [] True.intro (by decide +kernel)
  have h499 : s499.Closed :=
    checkCertificate_sound z499 s499 [] True.intro (by decide +kernel)
  have h500 : s500.Closed :=
    checkCertificate_sound z500 s500 [] True.intro (by decide +kernel)
  have h501 : s501.Closed :=
    checkCertificate_sound z501 s501 [] True.intro (by decide +kernel)
  have h502 : s502.Closed :=
    checkCertificate_sound z502 s502 [s501,s500,s499] ⟨h501,⟨h500,⟨h499,True.intro⟩⟩⟩ (by decide +kernel)
  have h503 : s503.Closed :=
    checkCertificate_sound z503 s503 [s502,s498] ⟨h502,⟨h498,True.intro⟩⟩ (by decide +kernel)
  have h504 : s504.Closed :=
    checkCertificate_sound z504 s504 [] True.intro (by decide +kernel)
  have h505 : s505.Closed :=
    checkCertificate_sound z505 s505 [] True.intro (by decide +kernel)
  have h506 : s506.Closed :=
    checkCertificate_sound z506 s506 [] True.intro (by decide +kernel)
  have h507 : s507.Closed :=
    checkCertificate_sound z507 s507 [] True.intro (by decide +kernel)
  have h508 : s508.Closed :=
    checkCertificate_sound z508 s508 [s507,s506,s505] ⟨h507,⟨h506,⟨h505,True.intro⟩⟩⟩ (by decide +kernel)
  have h509 : s509.Closed :=
    checkCertificate_sound z509 s509 [] True.intro (by decide +kernel)
  have h510 : s510.Closed :=
    checkCertificate_sound z510 s510 [] True.intro (by decide +kernel)
  have h511 : s511.Closed :=
    checkCertificate_sound z511 s511 [] True.intro (by decide +kernel)
  have h512 : s512.Closed :=
    checkCertificate_sound z512 s512 [] True.intro (by decide +kernel)
  have h513 : s513.Closed :=
    checkCertificate_sound z513 s513 [s512,s511,s510,s509,s508,s504,s503] ⟨h512,⟨h511,⟨h510,⟨h509,⟨h508,⟨h504,⟨h503,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h514 : s514.Closed :=
    checkCertificate_sound z514 s514 [s513,s497] ⟨h513,⟨h497,True.intro⟩⟩ (by decide +kernel)
  have h515 : s515.Closed :=
    checkCertificate_sound z515 s515 [] True.intro (by decide +kernel)
  have h516 : s516.Closed :=
    checkCertificate_sound z516 s516 [] True.intro (by decide +kernel)
  have h517 : s517.Closed :=
    checkCertificate_sound z517 s517 [] True.intro (by decide +kernel)
  have h518 : s518.Closed :=
    checkCertificate_sound z518 s518 [] True.intro (by decide +kernel)
  have h519 : s519.Closed :=
    checkCertificate_sound z519 s519 [] True.intro (by decide +kernel)
  have h520 : s520.Closed :=
    checkCertificate_sound z520 s520 [s519,s518,s517] ⟨h519,⟨h518,⟨h517,True.intro⟩⟩⟩ (by decide +kernel)
  have h521 : s521.Closed :=
    checkCertificate_sound z521 s521 [s520,s516,s515] ⟨h520,⟨h516,⟨h515,True.intro⟩⟩⟩ (by decide +kernel)
  have h522 : s522.Closed :=
    checkCertificate_sound z522 s522 [] True.intro (by decide +kernel)
  have h523 : s523.Closed :=
    checkCertificate_sound z523 s523 [] True.intro (by decide +kernel)
  have h524 : s524.Closed :=
    checkCertificate_sound z524 s524 [] True.intro (by decide +kernel)
  have h525 : s525.Closed :=
    checkCertificate_sound z525 s525 [s524,s523,s522] ⟨h524,⟨h523,⟨h522,True.intro⟩⟩⟩ (by decide +kernel)
  have h526 : s526.Closed :=
    checkCertificate_sound z526 s526 [] True.intro (by decide +kernel)
  have h527 : s527.Closed :=
    checkCertificate_sound z527 s527 [] True.intro (by decide +kernel)
  have h528 : s528.Closed :=
    checkCertificate_sound z528 s528 [] True.intro (by decide +kernel)
  have h529 : s529.Closed :=
    checkCertificate_sound z529 s529 [s528,s527,s526,s525,s521] ⟨h528,⟨h527,⟨h526,⟨h525,⟨h521,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h530 : s530.Closed :=
    checkCertificate_sound z530 s530 [] True.intro (by decide +kernel)
  have h531 : s531.Closed :=
    checkCertificate_sound z531 s531 [] True.intro (by decide +kernel)
  have h532 : s532.Closed :=
    checkCertificate_sound z532 s532 [] True.intro (by decide +kernel)
  have h533 : s533.Closed :=
    checkCertificate_sound z533 s533 [] True.intro (by decide +kernel)
  have h534 : s534.Closed :=
    checkCertificate_sound z534 s534 [s533,s532,s531] ⟨h533,⟨h532,⟨h531,True.intro⟩⟩⟩ (by decide +kernel)
  have h535 : s535.Closed :=
    checkCertificate_sound z535 s535 [] True.intro (by decide +kernel)
  have h536 : s536.Closed :=
    checkCertificate_sound z536 s536 [s535] ⟨h535,True.intro⟩ (by decide +kernel)
  have h537 : s537.Closed :=
    checkCertificate_sound z537 s537 [s536] ⟨h536,True.intro⟩ (by decide +kernel)
  have h538 : s538.Closed :=
    checkCertificate_sound z538 s538 [s537,s534,s530] ⟨h537,⟨h534,⟨h530,True.intro⟩⟩⟩ (by decide +kernel)
  have h539 : s539.Closed :=
    checkCertificate_sound z539 s539 [s538,s529,s514] ⟨h538,⟨h529,⟨h514,True.intro⟩⟩⟩ (by decide +kernel)
  have h540 : s540.Closed :=
    checkCertificate_sound z540 s540 [] True.intro (by decide +kernel)
  have h541 : s541.Closed :=
    checkCertificate_sound z541 s541 [] True.intro (by decide +kernel)
  have h542 : s542.Closed :=
    checkCertificate_sound z542 s542 [] True.intro (by decide +kernel)
  have h543 : s543.Closed :=
    checkCertificate_sound z543 s543 [s542] ⟨h542,True.intro⟩ (by decide +kernel)
  have h544 : s544.Closed :=
    checkCertificate_sound z544 s544 [s543,s541] ⟨h543,⟨h541,True.intro⟩⟩ (by decide +kernel)
  have h545 : s545.Closed :=
    checkCertificate_sound z545 s545 [s493,s539,s544,s540] ⟨h493,⟨h539,⟨h544,⟨h540,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h546 : s546.Closed :=
    checkCertificate_sound z546 s546 [] True.intro (by decide +kernel)
  have h547 : s547.Closed :=
    checkCertificate_sound z547 s547 [s546] ⟨h546,True.intro⟩ (by decide +kernel)
  have h548 : s548.Closed :=
    checkCertificate_sound z548 s548 [] True.intro (by decide +kernel)
  have h549 : s549.Closed :=
    checkCertificate_sound z549 s549 [] True.intro (by decide +kernel)
  have h550 : s550.Closed :=
    checkCertificate_sound z550 s550 [] True.intro (by decide +kernel)
  have h551 : s551.Closed :=
    checkCertificate_sound z551 s551 [s550,s549] ⟨h550,⟨h549,True.intro⟩⟩ (by decide +kernel)
  have h552 : s552.Closed :=
    checkCertificate_sound z552 s552 [s551,s548] ⟨h551,⟨h548,True.intro⟩⟩ (by decide +kernel)
  have h553 : s553.Closed :=
    checkCertificate_sound z553 s553 [] True.intro (by decide +kernel)
  have h554 : s554.Closed :=
    checkCertificate_sound z554 s554 [] True.intro (by decide +kernel)
  have h555 : s555.Closed :=
    checkCertificate_sound z555 s555 [s554] ⟨h554,True.intro⟩ (by decide +kernel)
  have h556 : s556.Closed :=
    checkCertificate_sound z556 s556 [] True.intro (by decide +kernel)
  have h557 : s557.Closed :=
    checkCertificate_sound z557 s557 [s556] ⟨h556,True.intro⟩ (by decide +kernel)
  have h558 : s558.Closed :=
    checkCertificate_sound z558 s558 [] True.intro (by decide +kernel)
  have h559 : s559.Closed :=
    checkCertificate_sound z559 s559 [] True.intro (by decide +kernel)
  have h560 : s560.Closed :=
    checkCertificate_sound z560 s560 [s559] ⟨h559,True.intro⟩ (by decide +kernel)
  have h561 : s561.Closed :=
    checkCertificate_sound z561 s561 [] True.intro (by decide +kernel)
  have h562 : s562.Closed :=
    checkCertificate_sound z562 s562 [s561] ⟨h561,True.intro⟩ (by decide +kernel)
  have h563 : s563.Closed :=
    checkCertificate_sound z563 s563 [s562,s560,s558,s557,s555,s553] ⟨h562,⟨h560,⟨h558,⟨h557,⟨h555,⟨h553,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h564 : s564.Closed :=
    checkCertificate_sound z564 s564 [s563,s552,s547] ⟨h563,⟨h552,⟨h547,True.intro⟩⟩⟩ (by decide +kernel)
  have h565 : s565.Closed :=
    checkCertificate_sound z565 s565 [s564] ⟨h564,True.intro⟩ (by decide +kernel)
  have h566 : s566.Closed :=
    checkCertificate_sound z566 s566 [] True.intro (by decide +kernel)
  have h567 : s567.Closed :=
    checkCertificate_sound z567 s567 [] True.intro (by decide +kernel)
  have h568 : s568.Closed :=
    checkCertificate_sound z568 s568 [] True.intro (by decide +kernel)
  have h569 : s569.Closed :=
    checkCertificate_sound z569 s569 [] True.intro (by decide +kernel)
  have h570 : s570.Closed :=
    checkCertificate_sound z570 s570 [s569,s568] ⟨h569,⟨h568,True.intro⟩⟩ (by decide +kernel)
  have h571 : s571.Closed :=
    checkCertificate_sound z571 s571 [s570,s567,s566] ⟨h570,⟨h567,⟨h566,True.intro⟩⟩⟩ (by decide +kernel)
  have h572 : s572.Closed :=
    checkCertificate_sound z572 s572 [] True.intro (by decide +kernel)
  have h573 : s573.Closed :=
    checkCertificate_sound z573 s573 [s572] ⟨h572,True.intro⟩ (by decide +kernel)
  have h574 : s574.Closed :=
    checkCertificate_sound z574 s574 [] True.intro (by decide +kernel)
  have h575 : s575.Closed :=
    checkCertificate_sound z575 s575 [s574] ⟨h574,True.intro⟩ (by decide +kernel)
  have h576 : s576.Closed :=
    checkCertificate_sound z576 s576 [] True.intro (by decide +kernel)
  have h577 : s577.Closed :=
    checkCertificate_sound z577 s577 [] True.intro (by decide +kernel)
  have h578 : s578.Closed :=
    checkCertificate_sound z578 s578 [s577,s576,s575] ⟨h577,⟨h576,⟨h575,True.intro⟩⟩⟩ (by decide +kernel)
  have h579 : s579.Closed :=
    checkCertificate_sound z579 s579 [] True.intro (by decide +kernel)
  have h580 : s580.Closed :=
    checkCertificate_sound z580 s580 [s579] ⟨h579,True.intro⟩ (by decide +kernel)
  have h581 : s581.Closed :=
    checkCertificate_sound z581 s581 [] True.intro (by decide +kernel)
  have h582 : s582.Closed :=
    checkCertificate_sound z582 s582 [s581,s580] ⟨h581,⟨h580,True.intro⟩⟩ (by decide +kernel)
  have h583 : s583.Closed :=
    checkCertificate_sound z583 s583 [] True.intro (by decide +kernel)
  have h584 : s584.Closed :=
    checkCertificate_sound z584 s584 [s583,s582,s578,s573] ⟨h583,⟨h582,⟨h578,⟨h573,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h585 : s585.Closed :=
    checkCertificate_sound z585 s585 [s584,s571] ⟨h584,⟨h571,True.intro⟩⟩ (by decide +kernel)
  have h586 : s586.Closed :=
    checkCertificate_sound z586 s586 [] True.intro (by decide +kernel)
  have h587 : s587.Closed :=
    checkCertificate_sound z587 s587 [s586] ⟨h586,True.intro⟩ (by decide +kernel)
  have h588 : s588.Closed :=
    checkCertificate_sound z588 s588 [] True.intro (by decide +kernel)
  have h589 : s589.Closed :=
    checkCertificate_sound z589 s589 [] True.intro (by decide +kernel)
  have h590 : s590.Closed :=
    checkCertificate_sound z590 s590 [s589,s588,s587] ⟨h589,⟨h588,⟨h587,True.intro⟩⟩⟩ (by decide +kernel)
  have h591 : s591.Closed :=
    checkCertificate_sound z591 s591 [] True.intro (by decide +kernel)
  have h592 : s592.Closed :=
    checkCertificate_sound z592 s592 [s591] ⟨h591,True.intro⟩ (by decide +kernel)
  have h593 : s593.Closed :=
    checkCertificate_sound z593 s593 [] True.intro (by decide +kernel)
  have h594 : s594.Closed :=
    checkCertificate_sound z594 s594 [s593,s592,s590] ⟨h593,⟨h592,⟨h590,True.intro⟩⟩⟩ (by decide +kernel)
  have h595 : s595.Closed :=
    checkCertificate_sound z595 s595 [s594,s585,s565] ⟨h594,⟨h585,⟨h565,True.intro⟩⟩⟩ (by decide +kernel)
  have h596 : s596.Closed :=
    checkCertificate_sound z596 s596 [] True.intro (by decide +kernel)
  have h597 : s597.Closed :=
    checkCertificate_sound z597 s597 [s595,s596] ⟨h595,⟨h596,True.intro⟩⟩ (by decide +kernel)
  have h598 : s598.Closed :=
    checkCertificate_sound z598 s598 [] True.intro (by decide +kernel)
  have h599 : s599.Closed :=
    checkCertificate_sound z599 s599 [] True.intro (by decide +kernel)
  have h600 : s600.Closed :=
    checkCertificate_sound z600 s600 [] True.intro (by decide +kernel)
  have h601 : s601.Closed :=
    checkCertificate_sound z601 s601 [] True.intro (by decide +kernel)
  have h602 : s602.Closed :=
    checkCertificate_sound z602 s602 [] True.intro (by decide +kernel)
  have h603 : s603.Closed :=
    checkCertificate_sound z603 s603 [] True.intro (by decide +kernel)
  exact ⟨h48, h276, h545, h597, h598, h599, h600, h601, h602, h603⟩

private theorem close0 : (State.power 243 364 5 2 3).Closed := allRoots.1
private theorem close1 : (State.power 243 364 5 2 4).Closed := allRoots.2.1
private theorem close2 : (State.power 243 364 5 2 5).Closed := allRoots.2.2.1
private theorem close3 : (State.power 243 364 5 2 6).Closed := allRoots.2.2.2.1
private theorem close4 : (State.power 243 364 5 2 7).Closed := allRoots.2.2.2.2.1
private theorem close5 : (State.power 243 364 5 2 8).Closed := allRoots.2.2.2.2.2.1
private theorem close6 : (State.power 243 364 5 2 9).Closed := allRoots.2.2.2.2.2.2.1
private theorem close7 : (State.power 243 364 5 2 10).Closed := allRoots.2.2.2.2.2.2.2.1
private theorem close8 : (State.power 243 364 5 2 11).Closed := allRoots.2.2.2.2.2.2.2.2.1
private theorem close9 : (State.power 243 364 5 2 12).Closed := allRoots.2.2.2.2.2.2.2.2.2


private theorem allBranches (v r : ℕ) (vLo : 5 ≤ v) (vHi : v < 6) (rLo : 3 ≤ r) (rHi : r ≤ 12) :
    Power (3^v) (powerSum 3 v) 5 2 r := by
  have this : v = 5 := by omega
  subst v
  interval_cases r <;> first | exact close0 | exact close1 | exact close2 | exact close3 | exact close4 | exact close5 | exact close6 | exact close7 | exact close8 | exact close9

end OddWeirdTinySearch

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro b q j value twoFive evenFive base prime coprime largest
  dsimp only
  intro bound odd abundant primitive many deficiency remainder primeEq before after divides positive cases
  exact OddWeirdTinySearch.tinyImpossible OddWeirdTinySearch.allBranches (by omega) (by omega) twoFive base prime
    coprime largest (by omega) odd many deficiency primeEq bound positive cases
