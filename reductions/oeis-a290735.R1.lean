import OMAStatements.S_oeis_a290735

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private lemma finset_sum_range_eq_list (k : ℕ) (g : ℕ → ℤ) :
    ∑ x ∈ Finset.range k, g x = ((List.range k).map g).sum := by
  induction k with
  | zero => simp
  | succ k ih => simp [Finset.sum_range_succ, List.range_succ, ih]

private noncomputable def toPS (f : ℕ → ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (f n : ℚ)

private def divOneSubPow (s : ℕ) (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  ((List.range (n / s + 1)).map fun q => f (n - q * s)).sum

private lemma divOneSubPow_eq_finset_sum (s : ℕ) (f : ℕ → ℤ) (n : ℕ) :
    divOneSubPow s f n = ∑ q ∈ Finset.range (n / s + 1), f (n - q * s) :=
  (finset_sum_range_eq_list (n / s + 1) fun q => f (n - q * s)).symm

private lemma divOneSubPow_lt {s : ℕ} (f : ℕ → ℤ) {n : ℕ} (hns : n < s) :
    divOneSubPow s f n = f n := by
  rw [divOneSubPow_eq_finset_sum, Nat.div_eq_of_lt hns]
  simp

private lemma divOneSubPow_ge {s : ℕ} (hs : 0 < s) (f : ℕ → ℤ) {n : ℕ} (hsn : s ≤ n) :
    divOneSubPow s f n = f n + divOneSubPow s f (n - s) := by
  rw [divOneSubPow_eq_finset_sum, divOneSubPow_eq_finset_sum]
  have hdiv : n / s = (n - s) / s + 1 := Nat.div_eq_sub_div hs hsn
  rw [hdiv, Finset.sum_range_succ']
  simp only [zero_mul, Nat.sub_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  have heq : n - (q + 1) * s = n - s - q * s := by
    have : (q + 1) * s = s + q * s := by ring
    omega
  rw [heq]

private lemma one_sub_X_pow_mul_toPS {s : ℕ} (hs : 0 < s) (f : ℕ → ℤ) :
    (1 - PowerSeries.X ^ s) * toPS (divOneSubPow s f) = toPS f := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  unfold toPS
  simp only [PowerSeries.coeff_mk]
  split_ifs with hsn
  · rw [divOneSubPow_ge hs f hsn]
    push_cast
    ring
  · rw [divOneSubPow_lt f (by omega)]
    ring

private def deltaZero (n : ℕ) : ℤ :=
  if n = 0 then 1 else 0

private lemma toPS_deltaZero : toPS deltaZero = 1 := by
  ext n
  unfold toPS deltaZero
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
  split_ifs <;> simp

private def prodInvCoeff : ℕ → ℕ → ℤ
  | 0 => divOneSubPow 1 deltaZero
  | m + 1 => divOneSubPow (2 * (m + 1) + 1) (prodInvCoeff m)

private def invDenCoeff (m : ℕ) : ℕ → ℤ :=
  divOneSubPow (2 * m + 1) (prodInvCoeff m)

private lemma prod_mul_toPS_prodInvCoeff (m : ℕ) :
    (∏ j ∈ Finset.range (m + 1), (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * j + 1))) *
      toPS (prodInvCoeff m) = 1 := by
  induction m with
  | zero =>
    rw [Finset.prod_range_one]
    simp only [mul_zero, zero_add, pow_one, prodInvCoeff]
    have h := one_sub_X_pow_mul_toPS (s := 1) (by omega) deltaZero
    simpa [pow_one, toPS_deltaZero] using h
  | succ m ih =>
    rw [Finset.prod_range_succ, mul_assoc]
    change (∏ j ∈ Finset.range (m + 1), (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * j + 1))) *
      ((1 - PowerSeries.X ^ (2 * (m + 1) + 1)) *
        toPS (divOneSubPow (2 * (m + 1) + 1) (prodInvCoeff m))) = 1
    rw [one_sub_X_pow_mul_toPS (by omega), ih]

private lemma den_mul_toPS_invDenCoeff (m : ℕ) :
    OMA.S_oeis_a290735.den m * toPS (invDenCoeff m) = 1 := by
  unfold OMA.S_oeis_a290735.den invDenCoeff
  rw [mul_assoc, one_sub_X_pow_mul_toPS (by omega), prod_mul_toPS_prodInvCoeff]

private lemma constantCoeff_den_eq_one (m : ℕ) :
    PowerSeries.constantCoeff (OMA.S_oeis_a290735.den m) = 1 := by
  unfold OMA.S_oeis_a290735.den
  rw [map_mul, map_prod]
  have h1 : ∀ k : ℕ, PowerSeries.constantCoeff ((1 : PowerSeries ℚ) - PowerSeries.X ^ (2 * k + 1)) = 1 := by
    intro k
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]
  rw [h1 m, mul_one]
  refine Finset.prod_eq_one fun j _ => h1 j

private lemma inv_den_eq_of_mul_eq_one {m : ℕ} {g : PowerSeries ℚ}
    (hg : OMA.S_oeis_a290735.den m * g = 1) :
    (OMA.S_oeis_a290735.den m)⁻¹ = g := by
  have hne : PowerSeries.constantCoeff (OMA.S_oeis_a290735.den m) ≠ 0 := by
    rw [constantCoeff_den_eq_one]
    norm_num
  calc
    (OMA.S_oeis_a290735.den m)⁻¹ = (OMA.S_oeis_a290735.den m)⁻¹ * (OMA.S_oeis_a290735.den m * g) := by
      rw [hg, mul_one]
    _ = ((OMA.S_oeis_a290735.den m)⁻¹ * OMA.S_oeis_a290735.den m) * g := by ring
    _ = (OMA.S_oeis_a290735.den m * (OMA.S_oeis_a290735.den m)⁻¹) * g := by
      rw [mul_comm (OMA.S_oeis_a290735.den m)⁻¹]
    _ = 1 * g := by rw [PowerSeries.mul_inv_cancel _ hne]
    _ = g := one_mul g

private lemma inv_den_eq_toPS_invDenCoeff (m : ℕ) :
    (OMA.S_oeis_a290735.den m)⁻¹ = toPS (invDenCoeff m) :=
  inv_den_eq_of_mul_eq_one (den_mul_toPS_invDenCoeff m)

private def termCoeffInt (m n : ℕ) : ℤ :=
  if m * (m + 1) ≤ n then (-1) ^ m * invDenCoeff m (n - m * (m + 1)) else 0

private lemma coeff_term_eq_termCoeffInt (m n : ℕ) :
    PowerSeries.coeff n (OMA.S_oeis_a290735.term m) = (termCoeffInt m n : ℚ) := by
  unfold OMA.S_oeis_a290735.term termCoeffInt
  rw [inv_den_eq_toPS_invDenCoeff, mul_assoc]
  have hsign : ((-1 : PowerSeries ℚ) ^ m) = PowerSeries.C ((-1 : ℚ) ^ m) := by
    simp
  rw [hsign, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  unfold toPS
  simp only [PowerSeries.coeff_mk]
  split_ifs
  · push_cast
    ring
  · simp

private lemma coeff_term_eq_zero_of_lt {m n : ℕ} (hmn : n < m * (m + 1)) :
    PowerSeries.coeff n (OMA.S_oeis_a290735.term m) = 0 := by
  rw [coeff_term_eq_termCoeffInt]
  unfold termCoeffInt
  rw [if_neg (by omega), Int.cast_zero]

private lemma a_eq_sum_range_sqrt_succ (n : ℕ) :
    OMA.S_oeis_a290735.a n =
      ∑ m ∈ Finset.range (Nat.sqrt n + 1), PowerSeries.coeff n (OMA.S_oeis_a290735.term m) := by
  unfold OMA.S_oeis_a290735.a
  rw [map_sum]
  have hle : Nat.sqrt n + 1 ≤ n + 1 := Nat.add_le_add_right (Nat.sqrt_le_self n) 1
  symm
  refine Finset.sum_subset (Finset.range_mono hle) ?_
  intro m _ hm_not
  rw [Finset.mem_range] at hm_not
  have hlt_sq : n < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have hm_ge : Nat.sqrt n + 1 ≤ m := by omega
  have hsq_le : (Nat.sqrt n + 1) ^ 2 ≤ m * (m + 1) := by nlinarith
  exact coeff_term_eq_zero_of_lt (by omega)

private def aInt (n : ℕ) : ℤ :=
  ((List.range (n + 1)).map fun m => termCoeffInt m n).sum

private lemma a_eq_aInt (n : ℕ) :
    OMA.S_oeis_a290735.a n = (aInt n : ℚ) := by
  unfold OMA.S_oeis_a290735.a aInt
  rw [map_sum, ← finset_sum_range_eq_list]
  push_cast
  refine Finset.sum_congr rfl fun m _ => coeff_term_eq_termCoeffInt m n

private lemma pos_a_iff_one_le_a (n : ℕ) :
    0 < OMA.S_oeis_a290735.a n ↔ (1 : ℚ) ≤ OMA.S_oeis_a290735.a n := by
  rw [a_eq_aInt]
  constructor
  · intro h
    have hz : (0 : ℤ) < aInt n := by exact_mod_cast h
    have hz1 : (1 : ℤ) ≤ aInt n := by omega
    exact_mod_cast hz1
  · intro h
    linarith

private lemma coeff_term_zero (n : ℕ) :
    PowerSeries.coeff n (OMA.S_oeis_a290735.term 0) = (n : ℚ) + 1 := by
  have hmul1 :
      (1 - (PowerSeries.X : PowerSeries ℚ)) * PowerSeries.mk (fun k => (k : ℚ) + 1) =
        PowerSeries.mk (fun _ => (1 : ℚ)) := by
    ext k
    have hX : (PowerSeries.X : PowerSeries ℚ) = PowerSeries.X ^ 1 := (pow_one _).symm
    rw [hX, sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
    simp only [PowerSeries.coeff_mk]
    split_ifs with hk
    · have hk1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := Nat.cast_sub hk
      rw [hk1]
      ring
    · have hk0 : k = 0 := by omega
      subst hk0
      ring
  have hmul2 :
      (1 - (PowerSeries.X : PowerSeries ℚ)) * PowerSeries.mk (fun _ => (1 : ℚ)) = 1 := by
    ext k
    have hX : (PowerSeries.X : PowerSeries ℚ) = PowerSeries.X ^ 1 := (pow_one _).symm
    rw [hX, sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
    simp only [PowerSeries.coeff_mk]
    split_ifs with hk1 hk2
    · exfalso
      omega
    · norm_num
    · norm_num
    · exfalso
      omega
  have hden0 :
      OMA.S_oeis_a290735.den 0 * PowerSeries.mk (fun k => (k : ℚ) + 1) = 1 := by
    unfold OMA.S_oeis_a290735.den
    rw [Finset.prod_range_one]
    simp only [mul_zero, zero_add, pow_one]
    rw [mul_assoc, hmul1, hmul2]
  have hinv := inv_den_eq_of_mul_eq_one hden0
  unfold OMA.S_oeis_a290735.term
  simp [hinv]

private lemma coeff_term_one (n : ℕ) :
    PowerSeries.coeff n (OMA.S_oeis_a290735.term 1) =
      - (((((n + 1) / 3) * ((n + 1) / 3 + 1)) / 2 : ℕ) : ℚ) := by
  let g : ℕ → ℚ := fun k => ((((k / 3 + 1) * (k / 3 + 2)) / 2 : ℕ) : ℚ)
  let h : ℕ → ℚ := fun k => if k % 3 = 0 then ((k / 3 : ℕ) : ℚ) + 1 else 0
  let u : ℕ → ℚ := fun k => if k % 3 = 0 then 1 else 0
  have hg_val : ∀ r : ℕ, ((((r + 1) * (r + 2)) / 2 : ℕ) : ℚ) = ((r : ℚ) + 1) * ((r : ℚ) + 2) / 2 := by
    intro r
    have hdvd : 2 ∣ (r + 1) * (r + 2) := by
      rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
      · exact ⟨(t + 1) * (2 * t + 3), by ring⟩
    rcases hdvd with ⟨q, hq⟩
    rw [hq, Nat.mul_div_cancel_left q (by omega)]
    have hqz : (2 : ℚ) * (q : ℚ) = ((r : ℚ) + 1) * ((r : ℚ) + 2) := by exact_mod_cast hq.symm
    linarith
  have hm1 : (1 - (PowerSeries.X : PowerSeries ℚ)) * PowerSeries.mk g = PowerSeries.mk h := by
    ext k
    have hX : (PowerSeries.X : PowerSeries ℚ) = PowerSeries.X ^ 1 := (pow_one _).symm
    rw [hX, sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
    simp only [PowerSeries.coeff_mk, g, h]
    split_ifs with hk1 hk3
    · have hkr : 1 ≤ k / 3 := by omega
      have hkm1 : (k - 1) / 3 = k / 3 - 1 := by omega
      rw [hkm1]
      have hsub1 : k / 3 - 1 + 1 = k / 3 := by omega
      have hsub2 : k / 3 - 1 + 2 = k / 3 + 1 := by omega
      rw [hsub1, hsub2, hg_val (k / 3)]
      have hprev := hg_val (k / 3 - 1)
      rw [hsub1, hsub2] at hprev
      rw [hprev]
      have hcast : ((k / 3 - 1 : ℕ) : ℚ) = ((k / 3 : ℕ) : ℚ) - 1 := by
        simpa using Nat.cast_sub (R := ℚ) hkr
      rw [hcast]
      ring
    · have hsame : (k - 1) / 3 = k / 3 := by omega
      rw [hsame]
      ring
    · have hk0 : k = 0 := by omega
      subst hk0
      norm_num
    · omega
  have hm2 : (1 - (PowerSeries.X : PowerSeries ℚ) ^ 3) * PowerSeries.mk h = PowerSeries.mk u := by
    ext k
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
    simp only [PowerSeries.coeff_mk, h, u]
    by_cases hk3 : 3 ≤ k
    · rw [if_pos hk3]
      have hmod : (k - 3) % 3 = k % 3 := by omega
      rw [hmod]
      split_ifs with hm
      · have hdiv : (k - 3) / 3 = k / 3 - 1 := by omega
        have hkr : 1 ≤ k / 3 := by omega
        rw [hdiv, Nat.cast_sub hkr]
        push_cast
        ring
      · ring
    · rw [if_neg hk3]
      by_cases hk0 : k = 0
      · subst hk0
        norm_num
      · have hm : k % 3 ≠ 0 := by omega
        simp [hm]
  have hm3 : (1 - (PowerSeries.X : PowerSeries ℚ) ^ 3) * PowerSeries.mk u = 1 := by
    ext k
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
    simp only [PowerSeries.coeff_mk, u]
    by_cases hk3 : 3 ≤ k
    · rw [if_pos hk3, if_neg (by omega : k ≠ 0)]
      have hmod : (k - 3) % 3 = k % 3 := by omega
      rw [hmod]
      ring
    · rw [if_neg hk3]
      by_cases hk0 : k = 0
      · subst hk0
        norm_num
      · have hm : k % 3 ≠ 0 := by omega
        simp [hk0, hm]
  have hden1 : OMA.S_oeis_a290735.den 1 * PowerSeries.mk g = 1 := by
    unfold OMA.S_oeis_a290735.den
    rw [Finset.prod_range_succ, Finset.prod_range_one]
    simp only [mul_zero, zero_add, pow_one]
    calc
      ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 3)) * PowerSeries.mk g
          = (1 - PowerSeries.X ^ 3) * ((1 - PowerSeries.X ^ 3) * ((1 - PowerSeries.X) * PowerSeries.mk g)) := by
            ring
      _ = (1 - PowerSeries.X ^ 3) * ((1 - PowerSeries.X ^ 3) * PowerSeries.mk h) := by rw [hm1]
      _ = (1 - PowerSeries.X ^ 3) * PowerSeries.mk u := by rw [hm2]
      _ = 1 := hm3
  have hinv := inv_den_eq_of_mul_eq_one hden1
  unfold OMA.S_oeis_a290735.term
  rw [hinv]
  have h1 : ((-1 : PowerSeries ℚ) ^ 1 * PowerSeries.X ^ (1 * (1 + 1)) * PowerSeries.mk g) =
      -(PowerSeries.X ^ 2 * PowerSeries.mk g) := by ring
  rw [h1, map_neg, PowerSeries.coeff_X_pow_mul']
  simp only [PowerSeries.coeff_mk, g]
  split_ifs with hn2
  · have hdiv : (n - 2) / 3 + 1 = (n + 1) / 3 := by omega
    have hdiv2 : (n - 2) / 3 + 2 = (n + 1) / 3 + 1 := by omega
    rw [hdiv, hdiv2]
  · have hdiv0 : (n + 1) / 3 = 0 := by omega
    rw [hdiv0]
    norm_num

private lemma aInt_pos_small :
    ∀ n ∈ List.range 20, 0 < aInt n := by
  decide

private lemma pos_a_lt_twenty {n : ℕ} (hn : n < 20) :
    0 < OMA.S_oeis_a290735.a n := by
  rw [a_eq_aInt]
  have hz : 0 < aInt n := aInt_pos_small n (List.mem_range.mpr hn)
  exact_mod_cast hz

private lemma main_from_hyps
    (h1 : ∀ k : ℕ, 7 ≤ k →
      (1 : ℚ) ≤ ∑ m ∈ Finset.range (Nat.sqrt (3 * k) + 1),
        PowerSeries.coeff (3 * k) (OMA.S_oeis_a290735.term m))
    (h2 : ∀ k : ℕ, 7 ≤ k →
      (1 : ℚ) ≤ ∑ m ∈ Finset.range (Nat.sqrt (3 * k + 1) + 1),
        PowerSeries.coeff (3 * k + 1) (OMA.S_oeis_a290735.term m))
    (h3 : ∀ k : ℕ, 6 ≤ k →
      (1 : ℚ) ≤ ∑ m ∈ Finset.range (Nat.sqrt (3 * k + 2) + 1),
        PowerSeries.coeff (3 * k + 2) (OMA.S_oeis_a290735.term m)) :
    type_of% @OMA.S_oeis_a290735.main := by
  intro n
  by_cases hn20 : n < 20
  · exact pos_a_lt_twenty hn20
  · rw [pos_a_iff_one_le_a, a_eq_sum_range_sqrt_succ]
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with hm0 | hm1 | hm2
    · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
      exact h1 k (by omega)
    · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
      exact h2 k (by omega)
    · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
      exact h3 k (by omega)

namespace OMA.R_oeis_a290735_R1

/-- Integrality-strengthened quadratic-truncation bound for n = 3k ≥ 21 (where 4n + 1 ≡ 1 mod 3). -/
def H1 : Prop :=
  ∀ k : ℕ, 7 ≤ k →
    (1 : ℚ) ≤ ∑ m ∈ Finset.range (Nat.sqrt (3 * k) + 1),
      PowerSeries.coeff (3 * k) (OMA.S_oeis_a290735.term m)

/-- Integrality-strengthened quadratic-truncation bound for n = 3k + 1 ≥ 22 (where 4n + 1 ≡ 2 mod 3). -/
def H2 : Prop :=
  ∀ k : ℕ, 7 ≤ k →
    (1 : ℚ) ≤ ∑ m ∈ Finset.range (Nat.sqrt (3 * k + 1) + 1),
      PowerSeries.coeff (3 * k + 1) (OMA.S_oeis_a290735.term m)

/-- Integrality-strengthened quadratic-truncation bound for the 3-divisible progression n = 3k + 2 ≥ 20 (where 3 ∣ 4n + 1). -/
def H3 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    (1 : ℚ) ≤ ∑ m ∈ Finset.range (Nat.sqrt (3 * k + 2) + 1),
      PowerSeries.coeff (3 * k + 2) (OMA.S_oeis_a290735.term m)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a290735.main :=
  main_from_hyps

private lemma necessity_of_hyps
    (hmain : type_of% @OMA.S_oeis_a290735.main) :
    H1 ∧ H2 ∧ H3 := by
  have _ht0 := @coeff_term_zero
  have _ht1 := @coeff_term_one
  refine ⟨?_, ?_, ?_⟩
  · intro k _
    rw [← a_eq_sum_range_sqrt_succ]
    exact (pos_a_iff_one_le_a (3 * k)).mp (hmain (3 * k))
  · intro k _
    rw [← a_eq_sum_range_sqrt_succ]
    exact (pos_a_iff_one_le_a (3 * k + 1)).mp (hmain (3 * k + 1))
  · intro k _
    rw [← a_eq_sum_range_sqrt_succ]
    exact (pos_a_iff_one_le_a (3 * k + 2)).mp (hmain (3 * k + 2))

end OMA.R_oeis_a290735_R1
