import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R1_H1_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/PartitionParity.bellaiche_nicolas.odd_explicit.R1.H2.R1.H2.R1.H2.R1.H2.lean (via LTS Wiki)
-- This step has word for word the same statement as step PartitionParity.bellaiche_nicolas.odd_explicit.R1.H2.R1.H2.R1.H2.R1.H2,
-- which is already proved on main. The proof below is that proof, with only the target name changed.

-- Step PartitionParity.bellaiche_nicolas.odd_explicit.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction PartitionParity.bellaiche_nicolas.odd_explicit.R1.H2.R1.H2.R1.H2.R1

/-! Explicit zero-free regions modulo 8 and explicit Prime Number Theorem lower bound
`π(X; 8, 5) ≥ 0.85 X / (4 log X)` for `X ≥ exp(10^9)`. -/

namespace ZFRMod8

open Complex Real Filter Finset Topology MeasureTheory Metric Set
open scoped BigOperators ArithmeticFunction

noncomputable section

/- ### 1. Dirichlet characters modulo 4 and 8 -/

def χm4 : DirichletCharacter ℂ 4 where
  toFun a := (ZMod.χ₄ a : ℂ)
  map_one' := by simp
  map_mul' a b := by simp [map_mul]
  map_nonunit' a ha := by simp [ZMod.χ₄.map_nonunit ha]

private def χ8Int (a : ZMod 8) : ℤ :=
  match a.val with
  | 1 => 1
  | 3 => -1
  | 5 => -1
  | 7 => 1
  | _ => 0

private def χm8Int (a : ZMod 8) : ℤ :=
  match a.val with
  | 1 => 1
  | 3 => 1
  | 5 => -1
  | 7 => -1
  | _ => 0

private lemma χ8Int_mul (a b : ZMod 8) : χ8Int (a * b) = χ8Int a * χ8Int b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma χm8Int_mul (a b : ZMod 8) : χm8Int (a * b) = χm8Int a * χm8Int b := by
  fin_cases a <;> fin_cases b <;> decide

def χ8 : DirichletCharacter ℂ 8 where
  toFun a := (χ8Int a : ℂ)
  map_one' := by rw [show χ8Int 1 = 1 by decide]; norm_cast
  map_mul' a b := by rw [χ8Int_mul, Int.cast_mul]
  map_nonunit' a ha := by
    have hnotcop : ¬ Nat.Coprime a.val 8 := fun hc =>
      ha (by rw [← ZMod.natCast_zmod_val a]; exact (ZMod.isUnit_iff_coprime a.val 8).mpr hc)
    have h0 : χ8Int a = 0 := by
      fin_cases a <;> first | decide | (exfalso; apply hnotcop; decide)
    simp [h0]

def χm8 : DirichletCharacter ℂ 8 where
  toFun a := (χm8Int a : ℂ)
  map_one' := by rw [show χm8Int 1 = 1 by decide]; norm_cast
  map_mul' a b := by rw [χm8Int_mul, Int.cast_mul]
  map_nonunit' a ha := by
    have hnotcop : ¬ Nat.Coprime a.val 8 := fun hc =>
      ha (by rw [← ZMod.natCast_zmod_val a]; exact (ZMod.isUnit_iff_coprime a.val 8).mpr hc)
    have h0 : χm8Int a = 0 := by
      fin_cases a <;> first | decide | (exfalso; apply hnotcop; decide)
    simp [h0]

lemma χm4_ne_one : χm4 ≠ 1 := by
  intro h
  have h3 := congrArg (fun f : DirichletCharacter ℂ 4 => f (3 : ZMod 4)) h
  have hu : IsUnit (3 : ZMod 4) := isUnit_iff_exists_inv.mpr ⟨3, by decide⟩
  rw [MulChar.one_apply hu] at h3
  change (ZMod.χ₄ (3 : ZMod 4) : ℂ) = 1 at h3
  rw [show ZMod.χ₄ (3 : ZMod 4) = -1 by decide] at h3
  norm_num at h3

lemma χ8_ne_one : χ8 ≠ 1 := by
  intro h
  have h3 := congrArg (fun f : DirichletCharacter ℂ 8 => f (3 : ZMod 8)) h
  have hu : IsUnit (3 : ZMod 8) := isUnit_iff_exists_inv.mpr ⟨3, by decide⟩
  rw [MulChar.one_apply hu] at h3
  change ((χ8Int (3 : ZMod 8) : ℤ) : ℂ) = 1 at h3
  rw [show χ8Int (3 : ZMod 8) = -1 by decide] at h3
  norm_num at h3

lemma χm8_ne_one : χm8 ≠ 1 := by
  intro h
  have h5 := congrArg (fun f : DirichletCharacter ℂ 8 => f (5 : ZMod 8)) h
  have hu : IsUnit (5 : ZMod 8) := isUnit_iff_exists_inv.mpr ⟨5, by decide⟩
  rw [MulChar.one_apply hu] at h5
  change ((χm8Int (5 : ZMod 8) : ℤ) : ℂ) = 1 at h5
  rw [show χm8Int (5 : ZMod 8) = -1 by decide] at h5
  norm_num at h5

lemma χm4_nat_apply (n : ℕ) :
    χm4 (n : ZMod 4) = match n % 4 with | 1 => 1 | 3 => -1 | _ => 0 := by
  change (ZMod.χ₄ (n : ZMod 4) : ℂ) = _
  have h2 : n % 2 = (n % 4) % 2 := by omega
  rw [ZMod.χ₄_nat_eq_if_mod_four, h2]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  interval_cases (n % 4) <;> norm_num

lemma χ8_nat_apply (n : ℕ) :
    χ8 (n : ZMod 8) = match n % 8 with | 1 => 1 | 3 => -1 | 5 => -1 | 7 => 1 | _ => 0 := by
  change (χ8Int (n : ZMod 8) : ℂ) = _
  unfold χ8Int
  rw [ZMod.val_natCast]
  have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
  interval_cases (n % 8) <;> norm_num

lemma χm8_nat_apply (n : ℕ) :
    χm8 (n : ZMod 8) = match n % 8 with | 1 => 1 | 3 => 1 | 5 => -1 | 7 => -1 | _ => 0 := by
  change (χm8Int (n : ZMod 8) : ℂ) = _
  unfold χm8Int
  rw [ZMod.val_natCast]
  have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
  interval_cases (n % 8) <;> norm_num

lemma χm4_sq : χm4 ^ 2 = 1 := by
  ext a
  rw [sq, MulChar.mul_apply, MulChar.one_apply a.isUnit]
  change ((ZMod.χ₄ (a : ZMod 4) : ℤ) : ℂ) * ((ZMod.χ₄ (a : ZMod 4) : ℤ) : ℂ) = 1
  have hu : Nat.Coprime (a : ZMod 4).val 4 :=
    (ZMod.isUnit_iff_coprime (a : ZMod 4).val 4).mp (by simp)
  have hint : ∀ b : ZMod 4, Nat.Coprime b.val 4 → ZMod.χ₄ b * ZMod.χ₄ b = 1 := by
    intro b hb; fin_cases b <;> first | decide | (exfalso; revert hb; decide)
  rw [← Int.cast_mul, hint _ hu, Int.cast_one]

lemma χ8_sq : χ8 ^ 2 = 1 := by
  ext a
  rw [sq, MulChar.mul_apply, MulChar.one_apply a.isUnit]
  change ((χ8Int (a : ZMod 8) : ℤ) : ℂ) * ((χ8Int (a : ZMod 8) : ℤ) : ℂ) = 1
  have hu : Nat.Coprime (a : ZMod 8).val 8 :=
    (ZMod.isUnit_iff_coprime (a : ZMod 8).val 8).mp (by simp)
  have hint : ∀ b : ZMod 8, Nat.Coprime b.val 8 → χ8Int b * χ8Int b = 1 := by
    intro b hb; fin_cases b <;> first | decide | (exfalso; revert hb; decide)
  rw [← Int.cast_mul, hint _ hu, Int.cast_one]

lemma χm8_sq : χm8 ^ 2 = 1 := by
  ext a
  rw [sq, MulChar.mul_apply, MulChar.one_apply a.isUnit]
  change ((χm8Int (a : ZMod 8) : ℤ) : ℂ) * ((χm8Int (a : ZMod 8) : ℤ) : ℂ) = 1
  have hu : Nat.Coprime (a : ZMod 8).val 8 :=
    (ZMod.isUnit_iff_coprime (a : ZMod 8).val 8).mp (by simp)
  have hint : ∀ b : ZMod 8, Nat.Coprime b.val 8 → χm8Int b * χm8Int b = 1 := by
    intro b hb; fin_cases b <;> first | decide | (exfalso; revert hb; decide)
  rw [← Int.cast_mul, hint _ hu, Int.cast_one]

lemma indicator_mod8_five (n : ℕ) :
    (if n % 8 = 5 then (1 : ℂ) else 0) =
      (1 / 4 : ℂ) * ((if n % 2 = 1 then (1 : ℂ) else 0) +
        χm4 (n : ZMod 4) - χ8 (n : ZMod 8) - χm8 (n : ZMod 8)) := by
  rw [χm4_nat_apply, χ8_nat_apply, χm8_nat_apply]
  have h4 : n % 4 = (n % 8) % 4 := by omega
  have h2 : n % 2 = (n % 8) % 2 := by omega
  rw [h4, h2]
  have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
  interval_cases (n % 8) <;> norm_num

/- ### 2. Partial sum bounds for `χm4`, `χ8`, `χm8` -/

def charPartialSum {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, χ ((k + 1 : ℕ) : ZMod N)

lemma charPartialSum_χm4_re (n : ℕ) :
    charPartialSum χm4 n = match n % 4 with | 1 => 1 | 2 => 1 | _ => 0 := by
  induction n with
  | zero => simp [charPartialSum]
  | succ n ih =>
    rw [charPartialSum, Finset.sum_range_succ, ← charPartialSum, ih, χm4_nat_apply]
    have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
    have h1 : (n + 1) % 4 = (n % 4 + 1) % 4 := by omega
    rw [h1]
    interval_cases (n % 4) <;> norm_num

lemma charPartialSum_χ8_re (n : ℕ) :
    charPartialSum χ8 n = match n % 8 with | 1 => 1 | 2 => 1 | 5 => -1 | 6 => -1 | _ => 0 := by
  induction n with
  | zero => simp [charPartialSum]
  | succ n ih =>
    rw [charPartialSum, Finset.sum_range_succ, ← charPartialSum, ih, χ8_nat_apply]
    have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
    have h1 : (n + 1) % 8 = (n % 8 + 1) % 8 := by omega
    rw [h1]
    interval_cases (n % 8) <;> norm_num

lemma charPartialSum_χm8_re (n : ℕ) :
    charPartialSum χm8 n =
      match n % 8 with | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 1 | 6 => 1 | _ => 0 := by
  induction n with
  | zero => simp [charPartialSum]
  | succ n ih =>
    rw [charPartialSum, Finset.sum_range_succ, ← charPartialSum, ih, χm8_nat_apply]
    have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
    have h1 : (n + 1) % 8 = (n % 8 + 1) % 8 := by omega
    rw [h1]
    interval_cases (n % 8) <;> norm_num

lemma norm_charPartialSum_χm4_le (n : ℕ) : ‖charPartialSum χm4 n‖ ≤ 2 := by
  rw [charPartialSum_χm4_re]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  interval_cases (n % 4) <;> norm_num

lemma norm_charPartialSum_χ8_le (n : ℕ) : ‖charPartialSum χ8 n‖ ≤ 2 := by
  rw [charPartialSum_χ8_re]
  have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
  interval_cases (n % 8) <;> norm_num

lemma norm_charPartialSum_χm8_le (n : ℕ) : ‖charPartialSum χm8 n‖ ≤ 2 := by
  rw [charPartialSum_χm8_re]
  have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
  interval_cases (n % 8) <;> norm_num

/- ### 3. Elementary `cpow` difference and `n^(-3/2)` sum bounds -/

lemma norm_ofReal_cpow_eq_rpow {u : ℝ} (hu : 0 < u) (z : ℂ) :
    ‖(u : ℂ) ^ z‖ = u ^ z.re := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]

lemma norm_cpow_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {s : ℂ} (hs : 0 < s.re) :
    ‖(a : ℂ) ^ (-s) - (b : ℂ) ^ (-s)‖ ≤ ‖s‖ * (b - a) * a ^ (-s.re - 1) := by
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) ((-s) * (u : ℂ) ^ (-s - 1)) u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
    have h1 : HasDerivAt (fun z : ℂ => z ^ (-s)) ((-s) * (u : ℂ) ^ (-s - 1)) (u : ℂ) :=
      (Complex.hasStrictDerivAt_cpow_const (Or.inl (by simp [hu_pos]))).hasDerivAt
    simpa [Function.comp_def] using h1.comp_ofReal
  have hcont : ContinuousOn (fun u : ℝ => (-s) * (u : ℂ) ^ (-s - 1)) (Set.uIcc a b) := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
    refine ContinuousAt.continuousWithinAt ?_
    exact continuousAt_const.mul
      ((Complex.continuousAt_ofReal_cpow_const u (-s - 1) (Or.inr (by linarith [hu_pos]))))
  have hint : IntervalIntegrable (fun u : ℝ => (-s) * (u : ℂ) ^ (-s - 1)) volume a b :=
    hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hsub : (a : ℂ) ^ (-s) - (b : ℂ) ^ (-s) = -(∫ u in a..b, (-s) * (u : ℂ) ^ (-s - 1)) := by
    rw [hftc]; ring
  rw [hsub, norm_neg]
  have hbd : ∀ u ∈ Set.uIoc a b, ‖(-s) * (u : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
    intro u hu
    rw [Set.uIoc_of_le hab] at hu
    have hu_pos : 0 < u := lt_trans ha hu.1
    rw [norm_mul, norm_neg, norm_ofReal_cpow_eq_rpow hu_pos]
    simp only [sub_re, neg_re, one_re]
    have hpow : u ^ (-s.re - 1) ≤ a ^ (-s.re - 1) :=
      Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith [hs])
    exact mul_le_mul_of_nonneg_left hpow (norm_nonneg s)
  calc ‖∫ u in a..b, (-s) * (u : ℂ) ^ (-s - 1)‖
      ≤ (‖s‖ * a ^ (-s.re - 1)) * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ = ‖s‖ * (b - a) * a ^ (-s.re - 1) := by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring

lemma summable_nat_add_one_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
  have h := Real.summable_nat_rpow.mpr (show -σ < -1 by linarith)
  exact h.comp_injective Nat.succ_injective

lemma tsum_rpow_neg_three_halves_le :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
  have hsum : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    summable_nat_add_one_rpow (by norm_num)
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 * (1 / Real.sqrt k - 1 / Real.sqrt (k + 1)) := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < k + 1 := by linarith
    have hs1 : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
    have hs2 : 0 < Real.sqrt (k + 1) := Real.sqrt_pos.mpr hk1_pos
    have hlt : Real.sqrt k < Real.sqrt (k + 1) := Real.sqrt_lt_sqrt hk_pos.le (by linarith)
    have hpow : ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / ((k + 1 : ℝ) * Real.sqrt (k + 1)) := by
      push_cast
      rw [Real.rpow_neg hk1_pos.le, one_div]
      congr 1
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk1_pos,
          Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hpow]
    have hdiff : 1 / Real.sqrt k - 1 / Real.sqrt (k + 1) =
        1 / (Real.sqrt k * Real.sqrt (k + 1) * (Real.sqrt (k + 1) + Real.sqrt k)) := by
      have hsq : Real.sqrt (k + 1) ^ 2 - Real.sqrt k ^ 2 = 1 := by
        rw [Real.sq_sqrt hk1_pos.le, Real.sq_sqrt hk_pos.le]; ring
      have hsum_pos : 0 < Real.sqrt (k + 1) + Real.sqrt k := by positivity
      field_simp [hs1.ne', hs2.ne', hsum_pos.ne']
      nlinarith only [hsq]
    rw [hdiff]
    rw [show 2 * (1 / (Real.sqrt k * Real.sqrt (k + 1) * (Real.sqrt (k + 1) + Real.sqrt k))) =
        2 / (Real.sqrt k * Real.sqrt (k + 1) * (Real.sqrt (k + 1) + Real.sqrt k)) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : Real.sqrt k * Real.sqrt (k + 1) ≤ (k + 1 : ℝ) := by
      have : Real.sqrt k * Real.sqrt (k + 1) ≤ Real.sqrt (k + 1) * Real.sqrt (k + 1) := by gcongr
      rwa [Real.mul_self_sqrt hk1_pos.le] at this
    nlinarith only [hmul, hlt, hs1, hs2, hk1_pos]
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
    intro N
    induction N with
    | zero => simp
    | succ N _ =>
      have hsplit : ∑ n ∈ Finset.range (N + 2), ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) =
          1 + ∑ k ∈ Finset.Ico 1 (N + 2), ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ N + 2)]
        simp
      rw [hsplit]
      have htele : ∑ k ∈ Finset.Ico 1 (N + 2), 2 * (1 / Real.sqrt k - 1 / Real.sqrt (k + 1)) =
          2 * (1 / Real.sqrt 1 - 1 / Real.sqrt (N + 2)) := by
        rw [← Finset.mul_sum]
        congr 1
        have hsum_tele : ∀ M : ℕ, 1 ≤ M →
            ∑ k ∈ Finset.Ico 1 M, (1 / Real.sqrt k - 1 / Real.sqrt (k + 1)) =
              1 / Real.sqrt 1 - 1 / Real.sqrt M := by
          intro M hM
          induction M with
          | zero => omega
          | succ M ih =>
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (by omega : 0 < M + 1)) with rfl | hM1
            · simp
            · rw [Finset.sum_Ico_succ_top hM1, ih hM1]; push_cast; ring
        simpa using hsum_tele (N + 2) (by omega)
      have hle : ∑ k ∈ Finset.Ico 1 (N + 2), ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
          2 * (1 / Real.sqrt 1 - 1 / Real.sqrt (N + 2)) := by
        rw [← htele]
        refine Finset.sum_le_sum fun k hk => hstep k (Finset.mem_Ico.mp hk).1
      have hnn : 0 ≤ 1 / Real.sqrt (N + 2) := by positivity
      simp only [Real.sqrt_one, div_one] at hle
      linarith
  exact le_of_tendsto (hsum.hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)) (Eventually.of_forall hpart)

/- ### 4. Abel continuation and bounds for `DirichletCharacter.LFunction χ` -/

def LAbel {N : ℕ} (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  ∑' n : ℕ, charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))

lemma norm_LAbel_term_le {N : ℕ} (χ : DirichletCharacter ℂ N) {B : ℝ}
    (hB : ∀ n, ‖charPartialSum χ n‖ ≤ B) (hB0 : 0 ≤ B) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖ ≤
      B * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by
  rw [norm_mul]
  have h1 := hB (n + 1)
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
  have h2 := norm_cpow_sub_le hpos hle hs
  have hdiff : ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
  rw [hdiff, mul_one] at h2
  have hc1 : ((((n + 1 : ℕ) : ℝ) : ℂ)) = ((n + 1 : ℕ) : ℂ) := by simp
  have hc2 : ((((n + 2 : ℕ) : ℝ) : ℂ)) = ((n + 2 : ℕ) : ℂ) := by simp
  rw [hc1, hc2] at h2
  calc ‖charPartialSum χ (n + 1)‖ * ‖((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)‖
      ≤ B * (‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by gcongr
    _ = B * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by ring

lemma LAbel_summable {N : ℕ} (χ : DirichletCharacter ℂ N) {B : ℝ}
    (hB : ∀ n, ‖charPartialSum χ n‖ ≤ B) (hB0 : 0 ≤ B) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n : ℕ => charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => (B * ‖s‖) * ((n + 1 : ℕ) : ℝ) ^ (-(s.re + 1))) ?_ ?_
  · exact (summable_nat_add_one_rpow (by linarith)).mul_left _
  · intro n
    have h := norm_LAbel_term_le χ hB hB0 hs n
    rwa [show -s.re - 1 = -(s.re + 1) by ring] at h

lemma LAbel_differentiableOn {N : ℕ} (χ : DirichletCharacter ℂ N) {B : ℝ}
    (hB : ∀ n, ‖charPartialSum χ n‖ ≤ B) (hB0 : 0 ≤ B) :
    DifferentiableOn ℂ (LAbel χ) {s : ℂ | 0 < s.re} := by
  intro s0 hs0
  set r := s0.re / 2 with hr_def
  have hr_pos : 0 < r := by simp only [Set.mem_ofPred_eq] at hs0; linarith
  have hsub : ball s0 r ⊆ {s : ℂ | 0 < s.re} := by
    intro s hs
    rw [mem_ball_iff_norm] at hs
    have hre : |s.re - s0.re| ≤ ‖s - s0‖ := by simpa using Complex.abs_re_le_norm (s - s0)
    have h1 : s0.re - s.re ≤ |s.re - s0.re| := by linarith [neg_le_abs (s.re - s0.re)]
    simp only [Set.mem_ofPred_eq]; linarith
  have hdiff_on_ball : DifferentiableOn ℂ (LAbel χ) (ball s0 r) := by
    have hM : Summable (fun n : ℕ => (B * (‖s0‖ + r)) * ((n + 1 : ℕ) : ℝ) ^ (-(r + 1))) :=
      (summable_nat_add_one_rpow (by linarith)).mul_left _
    refine differentiableOn_tsum_of_summable_norm hM (fun n => ?_) isOpen_ball (fun n s hs => ?_)
    · refine (differentiableOn_const _).mul (DifferentiableOn.sub ?_ ?_)
      · exact (Differentiable.const_cpow differentiable_neg (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))).differentiableOn
      · exact (Differentiable.const_cpow differentiable_neg (Or.inl (Nat.cast_ne_zero.mpr (by omega)))).differentiableOn
    · have hs_re : r < s.re := by
        rw [mem_ball_iff_norm] at hs
        have hre : |s.re - s0.re| ≤ ‖s - s0‖ := by simpa using Complex.abs_re_le_norm (s - s0)
        linarith [neg_le_abs (s.re - s0.re)]
      have hs_norm : ‖s‖ ≤ ‖s0‖ + r := by
        rw [mem_ball_iff_norm] at hs
        calc ‖s‖ = ‖(s - s0) + s0‖ := by ring_nf
          _ ≤ ‖s - s0‖ + ‖s0‖ := norm_add_le _ _
          _ ≤ r + ‖s0‖ := by linarith
          _ = ‖s0‖ + r := by ring
      have hterm := norm_LAbel_term_le χ hB hB0 (lt_trans hr_pos hs_re) n
      have h1n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
      have hpow : ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(r + 1)) :=
        Real.rpow_le_rpow_of_exponent_le h1n (by linarith)
      calc ‖charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖
          ≤ B * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := hterm
        _ ≤ B * (‖s0‖ + r) * ((n + 1 : ℕ) : ℝ) ^ (-(r + 1)) := by gcongr
  exact (hdiff_on_ball.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr_pos))).differentiableWithinAt

lemma LAbel_eq_LFunction_of_one_lt_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {B : ℝ}
    (hB : ∀ n, ‖charPartialSum χ n‖ ≤ B) (hB0 : 0 ≤ B) {s : ℂ} (hs : 1 < s.re) :
    LAbel χ s = DirichletCharacter.LFunction χ s := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hsumL : Summable (fun n : ℕ => LSeries.term (fun n : ℕ => χ (n : ZMod N)) s n) :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hsumA := LAbel_summable χ hB hB0 (by linarith)
  have hpart : ∀ M : ℕ,
      ∑ n ∈ Finset.range M, charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)) =
        (∑ k ∈ Finset.range (M + 1), LSeries.term (fun n : ℕ => χ (n : ZMod N)) s k) -
          charPartialSum χ M * ((M + 1 : ℕ) : ℂ) ^ (-s) := by
    intro M
    induction M with
    | zero => simp [charPartialSum, LSeries.term]
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hterm : LSeries.term (fun n : ℕ => χ (n : ZMod N)) s (M + 1) =
          χ ((M + 1 : ℕ) : ZMod N) * ((M + 1 : ℕ) : ℂ) ^ (-s) := by
        simp [LSeries.term, div_eq_mul_inv, Complex.cpow_neg]
      have hps : charPartialSum χ (M + 1) = charPartialSum χ M + χ ((M + 1 : ℕ) : ZMod N) := by
        simp [charPartialSum, Finset.sum_range_succ]
      rw [hterm, hps]
      ring
  have htail : Tendsto (fun M : ℕ => charPartialSum χ M * ((M + 1 : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow : Tendsto (fun M : ℕ => B * ((M + 1 : ℕ) : ℝ) ^ (-s.re)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) ^ (-s.re)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < s.re)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa using h0.const_mul B
    refine squeeze_zero (fun M => norm_nonneg _) (fun M => ?_) hpow
    rw [norm_mul, show ((M + 1 : ℕ) : ℂ) = (((M + 1 : ℕ) : ℝ) : ℂ) by simp,
        norm_ofReal_cpow_eq_rpow (Nat.cast_pos.mpr (Nat.succ_pos M))]
    simp only [neg_re]
    gcongr
    exact hB M
  have ht1 := hsumA.hasSum.tendsto_sum_nat
  have ht2 : Tendsto (fun M : ℕ =>
      (∑ k ∈ Finset.range (M + 1), LSeries.term (fun n : ℕ => χ (n : ZMod N)) s k) -
        charPartialSum χ M * ((M + 1 : ℕ) : ℂ) ^ (-s)) atTop
      (𝓝 (LSeries (fun n : ℕ => χ (n : ZMod N)) s - 0)) :=
    (hsumL.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub htail
  rw [sub_zero] at ht2
  exact tendsto_nhds_unique ht1 (by simpa only [hpart] using ht2)

lemma LAbel_eq_LFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {B : ℝ}
    (hB : ∀ n, ‖charPartialSum χ n‖ ≤ B) (hB0 : 0 ≤ B) {s : ℂ} (hs : 0 < s.re) :
    LAbel χ s = DirichletCharacter.LFunction χ s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {z : ℂ | 0 < z.re} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith
  have han1 : AnalyticOnNhd ℂ (LAbel χ) {z : ℂ | 0 < z.re} :=
    (LAbel_differentiableOn χ hB hB0).analyticOnNhd hopen
  have han2 : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) {z : ℂ | 0 < z.re} :=
    ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn).analyticOnNhd hopen
  have hev : LAbel χ =ᶠ[𝓝 (2 : ℂ)] DirichletCharacter.LFunction χ := by
    have hnbd : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hnbd] with z hz
    exact LAbel_eq_LFunction_of_one_lt_re χ hB hB0 hz
  exact han1.eqOn_of_preconnected_of_eventuallyEq han2 hconv.isPreconnected
    (by simp : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) hev hs

lemma norm_LFunction_le_of_half_le_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {B : ℝ} (hB : ∀ n, ‖charPartialSum χ n‖ ≤ B) (hB0 : 0 ≤ B)
    {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 3 * B * ‖s‖ := by
  rw [← LAbel_eq_LFunction χ hχ hB hB0 (by linarith)]
  unfold LAbel
  have hsum := LAbel_summable χ hB hB0 (by linarith)
  have hsum_bd : Summable (fun n : ℕ => (B * ‖s‖) * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (summable_nat_add_one_rpow (by norm_num)).mul_left _
  calc ‖∑' n : ℕ, charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖
      ≤ ∑' n : ℕ, ‖charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖ :=
        norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, (B * ‖s‖) * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
        refine hsum.norm.tsum_le_tsum (fun n => ?_) hsum_bd
        have h1n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
        have hpow : ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le h1n (by linarith)
        calc ‖charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖
            ≤ B * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := norm_LAbel_term_le χ hB hB0 (by linarith) n
          _ ≤ B * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hpow (mul_nonneg hB0 (norm_nonneg s))
    _ = (B * ‖s‖) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := tsum_mul_left
    _ ≤ (B * ‖s‖) * 3 := by gcongr; exact tsum_rpow_neg_three_halves_le
    _ = 3 * B * ‖s‖ := by ring

/- ### 5. Explicit lower bounds at `s = 1` and on `ball 1 (1 / 60)` -/

private lemma re_natCast_inv (k : ℕ) : (((k : ℂ)⁻¹).re) = (k : ℝ)⁻¹ := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]

lemma LFunction_one_re_ge_χm4 : (3 / 5 : ℝ) ≤ (DirichletCharacter.LFunction χm4 1).re := by
  rw [← LAbel_eq_LFunction χm4 χm4_ne_one norm_charPartialSum_χm4_le (by norm_num) (by norm_num : (0 : ℝ) < (1 : ℂ).re)]
  unfold LAbel
  have hsum := LAbel_summable χm4 norm_charPartialSum_χm4_le (by norm_num) (by norm_num : (0 : ℝ) < (1 : ℂ).re)
  rw [Complex.re_tsum hsum]
  have hre_term : ∀ n : ℕ,
      (charPartialSum χm4 (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ)))).re =
        (charPartialSum χm4 (n + 1)).re * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) := by
    intro n
    have him : (charPartialSum χm4 (n + 1)).im = 0 := by
      rw [charPartialSum_χm4_re]
      have hlt : (n + 1) % 4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases ((n + 1) % 4) <;> simp
    rw [Complex.cpow_neg_one, Complex.cpow_neg_one, Complex.mul_re, him, zero_mul, sub_zero,
        sub_re, re_natCast_inv, re_natCast_inv, one_div, one_div]
  simp_rw [hre_term]
  have hnn : ∀ n : ℕ, 0 ≤ (charPartialSum χm4 (n + 1)).re * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) := by
    intro n
    apply mul_nonneg
    · rw [charPartialSum_χm4_re]
      have hlt : (n + 1) % 4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases ((n + 1) % 4) <;> norm_num
    · have h1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have h2 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
      linarith [one_div_le_one_div_of_le h1 h2]
  have hsumR : Summable (fun n : ℕ =>
      (charPartialSum χm4 (n + 1)).re * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ))) :=
    (Complex.reCLM.summable hsum).congr hre_term
  have hge := hsumR.sum_le_tsum (Finset.range 2) (fun n _ => hnn n)
  have hval : ∑ n ∈ Finset.range 2,
      (charPartialSum χm4 (n + 1)).re * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) = 2 / 3 := by
    simp [Finset.sum_range_succ, charPartialSum_χm4_re]; norm_num
  linarith

lemma LFunction_one_re_ge_χm8 : (3 / 5 : ℝ) ≤ (DirichletCharacter.LFunction χm8 1).re := by
  rw [← LAbel_eq_LFunction χm8 χm8_ne_one norm_charPartialSum_χm8_le (by norm_num) (by norm_num : (0 : ℝ) < (1 : ℂ).re)]
  unfold LAbel
  have hsum := LAbel_summable χm8 norm_charPartialSum_χm8_le (by norm_num) (by norm_num : (0 : ℝ) < (1 : ℂ).re)
  rw [Complex.re_tsum hsum]
  have hre_term : ∀ n : ℕ,
      (charPartialSum χm8 (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ)))).re =
        (charPartialSum χm8 (n + 1)).re * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) := by
    intro n
    have him : (charPartialSum χm8 (n + 1)).im = 0 := by
      rw [charPartialSum_χm8_re]
      have hlt : (n + 1) % 8 < 8 := Nat.mod_lt _ (by decide)
      interval_cases ((n + 1) % 8) <;> simp
    rw [Complex.cpow_neg_one, Complex.cpow_neg_one, Complex.mul_re, him, zero_mul, sub_zero,
        sub_re, re_natCast_inv, re_natCast_inv, one_div, one_div]
  simp_rw [hre_term]
  have hnn : ∀ n : ℕ, 0 ≤ (charPartialSum χm8 (n + 1)).re * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) := by
    intro n
    apply mul_nonneg
    · rw [charPartialSum_χm8_re]
      have hlt : (n + 1) % 8 < 8 := Nat.mod_lt _ (by decide)
      interval_cases ((n + 1) % 8) <;> norm_num
    · have h1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have h2 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
      linarith [one_div_le_one_div_of_le h1 h2]
  have hsumR : Summable (fun n : ℕ =>
      (charPartialSum χm8 (n + 1)).re * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ))) :=
    (Complex.reCLM.summable hsum).congr hre_term
  have hge := hsumR.sum_le_tsum (Finset.range 2) (fun n _ => hnn n)
  have hval : ∑ n ∈ Finset.range 2,
      (charPartialSum χm8 (n + 1)).re * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) = 2 / 3 := by
    simp [Finset.sum_range_succ, charPartialSum_χm8_re]; norm_num
  linarith

lemma LFunction_one_re_ge_χ8 : (3 / 5 : ℝ) ≤ (DirichletCharacter.LFunction χ8 1).re := by
  rw [← LAbel_eq_LFunction χ8 χ8_ne_one norm_charPartialSum_χ8_le (by norm_num) (by norm_num : (0 : ℝ) < (1 : ℂ).re)]
  unfold LAbel
  have hsum := LAbel_summable χ8 norm_charPartialSum_χ8_le (by norm_num) (by norm_num : (0 : ℝ) < (1 : ℂ).re)
  rw [Complex.re_tsum hsum]
  set f : ℕ → ℝ := fun n =>
    (charPartialSum χ8 (n + 1)).re * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) with hf_def
  have hre_term : ∀ n : ℕ,
      (charPartialSum χ8 (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ)))).re = f n := by
    intro n
    have him : (charPartialSum χ8 (n + 1)).im = 0 := by
      rw [charPartialSum_χ8_re]
      have hlt : (n + 1) % 8 < 8 := Nat.mod_lt _ (by decide)
      interval_cases ((n + 1) % 8) <;> simp
    rw [Complex.cpow_neg_one, Complex.cpow_neg_one, Complex.mul_re, him, zero_mul, sub_zero,
        sub_re, re_natCast_inv, re_natCast_inv, hf_def]
    dsimp only; rw [one_div, one_div]
  simp_rw [hre_term]
  have hsumR : Summable f := (Complex.reCLM.summable hsum).congr hre_term
  have hblock : ∀ k : ℕ,
      0 ≤ ∑ j ∈ Finset.range 8, f (8 * k + j) := by
    intro k
    have hval : ∑ j ∈ Finset.range 8, f (8 * k + j) =
        (1 / ((8 * k + 1 : ℕ) : ℝ) - 1 / ((8 * k + 3 : ℕ) : ℝ)) -
        (1 / ((8 * k + 5 : ℕ) : ℝ) - 1 / ((8 * k + 7 : ℕ) : ℝ)) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hf_def]
      have hmod : ∀ j ∈ ({0, 1, 2, 3, 4, 5, 6, 7} : Finset ℕ), (8 * k + j + 1) % 8 = (j + 1) % 8 := by
        intro j _; omega
      rw [charPartialSum_χ8_re, charPartialSum_χ8_re, charPartialSum_χ8_re, charPartialSum_χ8_re,
          charPartialSum_χ8_re, charPartialSum_χ8_re, charPartialSum_χ8_re, charPartialSum_χ8_re]
      have m0 : (8 * k + 0 + 1) % 8 = 1 := by omega
      have m1 : (8 * k + 1 + 1) % 8 = 2 := by omega
      have m2 : (8 * k + 2 + 1) % 8 = 3 := by omega
      have m3 : (8 * k + 3 + 1) % 8 = 4 := by omega
      have m4 : (8 * k + 4 + 1) % 8 = 5 := by omega
      have m5 : (8 * k + 5 + 1) % 8 = 6 := by omega
      have m6 : (8 * k + 6 + 1) % 8 = 7 := by omega
      have m7 : (8 * k + 7 + 1) % 8 = 0 := by omega
      rw [m0, m1, m2, m3, m4, m5, m6, m7]
      norm_num
      ring
    rw [hval]
    set m : ℝ := 8 * (k : ℝ)
    have hm : 0 ≤ m := by positivity
    push_cast
    rw [show (1 / (m + 1) - 1 / (m + 3)) - (1 / (m + 5) - 1 / (m + 7)) =
        2 / ((m + 1) * (m + 3)) - 2 / ((m + 5) * (m + 7)) by field_simp; ring]
    have h1 : 0 < (m + 1) * (m + 3) := by positivity
    have h2 : (m + 1) * (m + 3) ≤ (m + 5) * (m + 7) := by nlinarith
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) h1 h2
    linarith
  have hpart : ∀ M : ℕ, (3 / 5 : ℝ) ≤ ∑ n ∈ Finset.range (8 * (M + 1)), f n := by
    intro M
    induction M with
    | zero =>
      have h0 : ∑ n ∈ Finset.range 8, f n = 64 / 105 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hf_def,
          charPartialSum_χ8_re]
        norm_num
      linarith
    | succ M ih =>
      have hsplit : ∑ n ∈ Finset.range (8 * (M + 2)), f n =
          (∑ n ∈ Finset.range (8 * (M + 1)), f n) + ∑ j ∈ Finset.range 8, f (8 * (M + 1) + j) := by
        rw [show 8 * (M + 2) = 8 * (M + 1) + 8 by omega, Finset.sum_range_add]
      rw [hsplit]
      linarith [hblock (M + 1)]
  have htend : Tendsto (fun M : ℕ => 8 * (M + 1)) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega) (fun b => ⟨b, by omega⟩)
  exact ge_of_tendsto (hsumR.hasSum.tendsto_sum_nat.comp htend) (Eventually.of_forall hpart)

lemma norm_LFunction_near_one_ge {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hB : ∀ n, ‖charPartialSum χ n‖ ≤ 2) (h1 : (3 / 5 : ℝ) ≤ (DirichletCharacter.LFunction χ 1).re)
    {s : ℂ} (hs : ‖s - 1‖ ≤ 1 / 120) :
    (1 / 10 : ℝ) ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  have hdiff : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hχ
  have hderiv_bd : ∀ z ∈ closedBall (1 : ℂ) (1 / 4),
      ‖deriv (DirichletCharacter.LFunction χ) z‖ ≤ 48 := by
    intro z hz
    have hbd_sph : ∀ w ∈ sphere z (1 / 4), ‖DirichletCharacter.LFunction χ w‖ ≤ 12 := by
      intro w hw
      rw [mem_sphere_iff_norm] at hw
      rw [mem_closedBall_iff_norm] at hz
      have hw_dist : ‖w - 1‖ ≤ 1 / 2 := by
        calc ‖w - 1‖ = ‖(w - z) + (z - 1)‖ := by ring_nf
          _ ≤ ‖w - z‖ + ‖z - 1‖ := norm_add_le _ _
          _ ≤ 1 / 4 + 1 / 4 := by linarith
          _ = 1 / 2 := by norm_num
      have hw_re : 1 / 2 ≤ w.re := by
        have hre : |(w - 1).re| ≤ ‖w - 1‖ := Complex.abs_re_le_norm _
        simp only [sub_re, one_re] at hre
        linarith [neg_le_abs (w.re - 1)]
      have hw_norm : ‖w‖ ≤ 3 / 2 := by
        calc ‖w‖ = ‖(w - 1) + 1‖ := by ring_nf
          _ ≤ ‖w - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ 1 / 2 + 1 := by simp; linarith
          _ = 3 / 2 := by norm_num
      have hl := norm_LFunction_le_of_half_le_re χ hχ hB (by norm_num) hw_re
      nlinarith
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 4)
      hdiff.diffContOnCl hbd_sph
    linarith
  have hs_mem : s ∈ closedBall (1 : ℂ) (1 / 4) := by
    rw [mem_closedBall_iff_norm]; linarith [hs]
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hdiff.differentiableAt) hderiv_bd (convex_closedBall (1 : ℂ) (1 / 4))
    (mem_closedBall_self (by norm_num)) hs_mem
  have h1_norm : (3 / 5 : ℝ) ≤ ‖DirichletCharacter.LFunction χ 1‖ :=
    h1.trans (Complex.re_le_norm _)
  have hsub := norm_sub_norm_le (DirichletCharacter.LFunction χ 1) (DirichletCharacter.LFunction χ s)
  rw [norm_sub_rev] at hsub
  linarith [hs, hmvt, h1_norm, hsub]

/- ### 6. Elementary continuation and bounds for `Z(s) = (s - 1) * ζ(s)` -/

def ZTerm (n : ℕ) (s : ℂ) : ℂ :=
  (s - 1) * ((n + 2 : ℕ) : ℂ) ^ (-s) + ((n + 2 : ℕ) : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)

def ZFn (s : ℂ) : ℂ := s + ∑' n : ℕ, ZTerm n s

lemma norm_ZTerm_le (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖ZTerm n s‖ ≤ ‖s - 1‖ * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by
  by_cases hs1 : s = 1
  · subst hs1
    simp [ZTerm]
  · have ha : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hab : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
    have h1s_ne : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    have hint_cpow : ∫ u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), (u : ℂ) ^ (-s) =
        (((n + 2 : ℕ) : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)) / (1 - s) := by
      have hderiv : ∀ u ∈ Set.uIcc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
          HasDerivAt (fun x : ℝ => (x : ℂ) ^ (1 - s) / (1 - s)) ((u : ℂ) ^ (-s)) u := by
        intro u hu
        rw [Set.uIcc_of_le hab] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
        have hd1 : HasDerivAt (fun z : ℂ => z ^ (1 - s)) ((1 - s) * (u : ℂ) ^ (1 - s - 1)) (u : ℂ) :=
          (Complex.hasStrictDerivAt_cpow_const (Or.inl (by simp [hu_pos]))).hasDerivAt
        have hd2 := (hd1.comp_ofReal).div_const (1 - s)
        simpa [mul_div_cancel_left₀ _ h1s_ne, show (1 : ℂ) - s - 1 = -s by ring] using hd2
      have hcont : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (-s))
          (Set.uIcc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ)) := by
        intro u hu
        rw [Set.uIcc_of_le hab] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
        exact (Complex.continuousAt_ofReal_cpow_const u (-s) (Or.inr (by linarith [hu_pos]))).continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
      rw [hftc, ← sub_div]
      simp
    have hZ_eq : ZTerm n s = (s - 1) *
        ∫ u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), (((n + 2 : ℕ) : ℂ) ^ (-s) - (u : ℂ) ^ (-s)) := by
      have hconst : ∫ _u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), ((n + 2 : ℕ) : ℂ) ^ (-s) =
          ((n + 2 : ℕ) : ℂ) ^ (-s) := by
        rw [intervalIntegral.integral_const]
        have : ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
        rw [this, one_smul]
      have hcont : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (-s))
          (Set.uIcc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ)) := by
        intro u hu
        rw [Set.uIcc_of_le hab] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
        exact (Complex.continuousAt_ofReal_cpow_const u (-s) (Or.inr (by linarith [hu_pos]))).continuousWithinAt
      rw [intervalIntegral.integral_sub intervalIntegrable_const hcont.intervalIntegrable,
          hconst, hint_cpow, mul_sub]
      unfold ZTerm
      have hneg : s - 1 = -(1 - s) := by ring
      rw [hneg]
      field_simp [h1s_ne]
      ring
    rw [hZ_eq, norm_mul]
    have hbd : ∀ u ∈ Set.uIoc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
        ‖((n + 2 : ℕ) : ℂ) ^ (-s) - (u : ℂ) ^ (-s)‖ ≤ ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by
      intro u hu
      rw [Set.uIoc_of_le hab] at hu
      have hu_pos : 0 < u := lt_trans ha hu.1
      rw [norm_sub_rev]
      have hcp := norm_cpow_sub_le hu_pos hu.2 hs
      have hdiff : ((n + 2 : ℕ) : ℝ) - u ≤ 1 := by push_cast at hu ⊢; linarith [hu.1]
      have hpow : u ^ (-s.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) :=
        Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith)
      have hc2 : ((((n + 2 : ℕ) : ℝ) : ℂ)) = ((n + 2 : ℕ) : ℂ) := by simp
      rw [hc2] at hcp
      calc ‖(u : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)‖
          ≤ ‖s‖ * (((n + 2 : ℕ) : ℝ) - u) * u ^ (-s.re - 1) := hcp
        _ ≤ ‖s‖ * 1 * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by gcongr
        _ = ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by ring
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hlen : |((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)| = 1 := by push_cast; norm_num
    rw [hlen, mul_one] at hint_bd
    calc ‖s - 1‖ * ‖∫ u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ),
            (((n + 2 : ℕ) : ℂ) ^ (-s) - (u : ℂ) ^ (-s))‖
        ≤ ‖s - 1‖ * (‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by gcongr
      _ = ‖s - 1‖ * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by ring

lemma ZTerm_summable {s : ℂ} (hs : 0 < s.re) : Summable (fun n : ℕ => ZTerm n s) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => (‖s - 1‖ * ‖s‖) * ((n + 1 : ℕ) : ℝ) ^ (-(s.re + 1))) ?_ ?_
  · exact (summable_nat_add_one_rpow (by linarith)).mul_left _
  · intro n
    have h := norm_ZTerm_le n hs
    rwa [show -s.re - 1 = -(s.re + 1) by ring] at h

lemma ZFn_one : ZFn 1 = 1 := by
  simp [ZFn, ZTerm]

lemma ZFn_differentiableOn : DifferentiableOn ℂ ZFn {s : ℂ | 0 < s.re} := by
  intro s0 hs0
  set r := s0.re / 2 with hr_def
  have hr_pos : 0 < r := by simp only [Set.mem_ofPred_eq] at hs0; dsimp only [r]; linarith
  have hdiff_ball : DifferentiableOn ℂ (fun s => ∑' n : ℕ, ZTerm n s) (ball s0 r) := by
    have hM : Summable (fun n : ℕ =>
        ((‖s0 - 1‖ + r) * (‖s0‖ + r)) * ((n + 1 : ℕ) : ℝ) ^ (-(r + 1))) :=
      (summable_nat_add_one_rpow (by linarith)).mul_left _
    refine differentiableOn_tsum_of_summable_norm hM (fun n => ?_) isOpen_ball (fun n s hs => ?_)
    · unfold ZTerm
      have h1 : Differentiable ℂ (fun s : ℂ => ((n + 2 : ℕ) : ℂ) ^ (-s)) :=
        Differentiable.const_cpow differentiable_neg (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
      have h2 : Differentiable ℂ (fun s : ℂ => ((n + 2 : ℕ) : ℂ) ^ (1 - s)) :=
        Differentiable.const_cpow (differentiable_const 1 |>.sub differentiable_id)
          (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
      have h3 : Differentiable ℂ (fun s : ℂ => ((n + 1 : ℕ) : ℂ) ^ (1 - s)) :=
        Differentiable.const_cpow (differentiable_const 1 |>.sub differentiable_id)
          (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
      exact ((((differentiable_id.sub (differentiable_const 1)).mul h1).add h2).sub h3).differentiableOn
    · rw [mem_ball_iff_norm] at hs
      have hs_re : r < s.re := by
        have hre : |s.re - s0.re| ≤ ‖s - s0‖ := by simpa [sub_re] using Complex.abs_re_le_norm (s - s0)
        dsimp only [r] at hs ⊢
        linarith [neg_le_abs (s.re - s0.re), hs]
      have hs_norm : ‖s‖ ≤ ‖s0‖ + r := by
        calc ‖s‖ = ‖(s - s0) + s0‖ := by ring_nf
          _ ≤ ‖s - s0‖ + ‖s0‖ := norm_add_le _ _
          _ ≤ r + ‖s0‖ := by linarith
          _ = ‖s0‖ + r := by ring
      have hs1_norm : ‖s - 1‖ ≤ ‖s0 - 1‖ + r := by
        calc ‖s - 1‖ = ‖(s - s0) + (s0 - 1)‖ := by ring_nf
          _ ≤ ‖s - s0‖ + ‖s0 - 1‖ := norm_add_le _ _
          _ ≤ r + ‖s0 - 1‖ := by linarith
          _ = ‖s0 - 1‖ + r := by ring
      have hterm := norm_ZTerm_le n (lt_trans hr_pos hs_re)
      have h1n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
      have hpow : ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(r + 1)) :=
        Real.rpow_le_rpow_of_exponent_le h1n (by linarith)
      calc ‖ZTerm n s‖ ≤ ‖s - 1‖ * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := hterm
        _ ≤ (‖s0 - 1‖ + r) * (‖s0‖ + r) * ((n + 1 : ℕ) : ℝ) ^ (-(r + 1)) := by gcongr
  have h1 : DifferentiableAt ℂ (fun s => ∑' n : ℕ, ZTerm n s) s0 :=
    hdiff_ball.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr_pos))
  exact (differentiableAt_id.add h1).differentiableWithinAt

lemma ZFn_eq_mul_riemannZeta {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ZFn s = (s - 1) * riemannZeta s := by
  have hgt : ∀ z : ℂ, 1 < z.re → ZFn z = (z - 1) * riemannZeta z := by
    intro z hz
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz]
    have hsumZ : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℂ) ^ z) := by
      have h := (LSeriesSummable_one_iff (s := z)).mpr hz
      have h1 := h.comp_injective Nat.succ_injective
      refine h1.congr fun n => ?_
      simp [LSeries.term]
    have hpart : ∀ M : ℕ,
        z + ∑ n ∈ Finset.range M, ZTerm n z =
          (z - 1) * (∑ n ∈ Finset.range (M + 1), 1 / ((n + 1 : ℕ) : ℂ) ^ z) +
            ((M + 1 : ℕ) : ℂ) ^ (1 - z) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ih]
        rw [Finset.sum_range_succ (n := M + 1), mul_add]
        simp only [ZTerm, one_div, Complex.cpow_neg]
        ring
    have htail : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℂ) ^ (1 - z)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h0 : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) ^ (-(z.re - 1))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < z.re - 1)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      refine h0.congr fun M => ?_
      rw [show ((M + 1 : ℕ) : ℂ) = (((M + 1 : ℕ) : ℝ) : ℂ) by simp,
          norm_ofReal_cpow_eq_rpow (Nat.cast_pos.mpr (Nat.succ_pos M))]
      simp only [sub_re, one_re, neg_sub]
    have ht1 : Tendsto (fun M : ℕ => z + ∑ n ∈ Finset.range M, ZTerm n z) atTop (𝓝 (ZFn z)) :=
      ((ZTerm_summable (by linarith)).hasSum.tendsto_sum_nat).const_add z
    have ht2 : Tendsto (fun M : ℕ =>
        (z - 1) * (∑ n ∈ Finset.range (M + 1), 1 / ((n + 1 : ℕ) : ℂ) ^ z) +
          ((M + 1 : ℕ) : ℂ) ^ (1 - z)) atTop
        (𝓝 ((z - 1) * (∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℂ) ^ z) + 0)) :=
      ((hsumZ.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul (z - 1)).add htail
    rw [add_zero] at ht2
    simp only [← hpart] at ht2
    simp only [Nat.cast_add, Nat.cast_one] at ht2
    exact tendsto_nhds_unique ht1 ht2
  let U : Set ℂ := {z : ℂ | 0 < z.re} \ {1}
  have hopen : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hconn : IsPreconnected U := by
    have hseg : ∀ (x y : ℂ) (f : ℝ → ℂ), Continuous f → f 0 = x → f 1 = y →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ U) → JoinedIn U x y := by
      intro x y f hf h0 h1 hmem
      exact ⟨⟨⟨fun t : unitInterval => f t, hf.comp continuous_subtype_val⟩, h0, h1⟩,
        fun t => hmem t t.2⟩
    have hpath : ∀ z ∈ U, JoinedIn U z 2 := by
      intro z hz
      by_cases him : z.im = 0
      · have h1 : JoinedIn U z (z + I) := by
          refine hseg z (z + I) (fun t : ℝ => z + (t : ℂ) * I) (by fun_prop) (by simp) (by simp) ?_
          intro t ht
          refine ⟨?_, ?_⟩
          · simp only [Set.mem_ofPred_eq, add_re, mul_re, ofReal_re, I_re, mul_zero,
              ofReal_im, I_im, mul_one, sub_zero, add_zero]
            exact hz.1
          · intro heq
            have him' := congrArg Complex.im heq
            simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
              add_zero, one_im, him] at him'
            have ht0 : t = 0 := by linarith
            rw [ht0, ofReal_zero, zero_mul, add_zero] at heq
            exact hz.2 heq
        have h2 : JoinedIn U (z + I) (2 + I) := by
          refine hseg (z + I) (2 + I) (fun t : ℝ => (1 - t : ℝ) • (z + I) + t • (2 + I))
            (by fun_prop) (by simp) (by simp) ?_
          intro t ht
          refine ⟨?_, ?_⟩
          · simp only [Set.mem_ofPred_eq, add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im,
              zero_mul, sub_zero, I_re, add_zero, re_ofNat]
            have hzre : 0 < z.re := hz.1
            have h1t : 0 ≤ (1 - t) * z.re := mul_nonneg (by linarith [ht.2]) hzre.le
            by_cases ht0 : t = 0
            · subst ht0; linarith
            · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0); linarith
          · intro heq
            have him' := congrArg Complex.im heq
            simp only [add_im, Complex.real_smul, mul_im, ofReal_re, ofReal_im, zero_mul,
              add_zero, I_im, im_ofNat, one_im, him] at him'
            linarith
        have h3 : JoinedIn U (2 + I) 2 := by
          refine hseg (2 + I) 2 (fun t : ℝ => (2 : ℂ) + ((1 - t : ℝ) : ℂ) * I)
            (by fun_prop) (by simp) (by simp) ?_
          intro t _
          refine ⟨?_, ?_⟩
          · simp
          · intro heq
            have hre := congrArg Complex.re heq
            simp at hre
        exact (h1.trans h2).trans h3
      · have h1 : JoinedIn U z (2 + (z.im : ℂ) * I) := by
          refine hseg z (2 + (z.im : ℂ) * I)
            (fun t : ℝ => (1 - t : ℝ) • z + t • (2 + (z.im : ℂ) * I))
            (by fun_prop) (by simp) (by simp) ?_
          intro t ht
          refine ⟨?_, ?_⟩
          · simp only [Set.mem_ofPred_eq, add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im,
              zero_mul, sub_zero, I_re, mul_zero, I_im, mul_one, add_zero, re_ofNat]
            have hzre : 0 < z.re := hz.1
            have h1t : 0 ≤ (1 - t) * z.re := mul_nonneg (by linarith [ht.2]) hzre.le
            by_cases ht0 : t = 0
            · subst ht0; linarith
            · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0); linarith
          · intro heq
            have him' := congrArg Complex.im heq
            simp only [add_im, Complex.real_smul, mul_im, ofReal_re, ofReal_im, zero_mul,
              add_zero, I_re, I_im, mul_one, mul_zero, im_ofNat, zero_add, one_im] at him'
            have : z.im = 0 := by linarith
            exact him this
        have h2 : JoinedIn U (2 + (z.im : ℂ) * I) 2 := by
          refine hseg (2 + (z.im : ℂ) * I) 2
            (fun t : ℝ => (2 : ℂ) + (((1 - t) * z.im : ℝ) : ℂ) * I)
            (by fun_prop) (by simp) (by simp) ?_
          intro t _
          refine ⟨?_, ?_⟩
          · simp
          · intro heq
            have hre := congrArg Complex.re heq
            simp at hre
        exact h1.trans h2
    have hpc : IsPathConnected U := ⟨2, ⟨by simp, by norm_num⟩, fun z hz => (hpath z hz).symm⟩
    exact hpc.isConnected.isPreconnected
  have han1 : AnalyticOnNhd ℂ ZFn U :=
    (ZFn_differentiableOn.mono Set.sdiff_subset).analyticOnNhd hopen
  have han2 : AnalyticOnNhd ℂ (fun z => (z - 1) * riemannZeta z) U := by
    refine DifferentiableOn.analyticOnNhd ?_ hopen
    intro z hz
    exact ((differentiableAt_id.sub (differentiableAt_const 1)).mul
      (differentiableAt_riemannZeta hz.2)).differentiableWithinAt
  have hev : ZFn =ᶠ[𝓝 (2 : ℂ)] (fun z => (z - 1) * riemannZeta z) := by
    have hnbd : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hnbd] with z hz
    exact hgt z hz
  exact han1.eqOn_of_preconnected_of_eventuallyEq han2 hconn ⟨by simp, by norm_num⟩ hev ⟨hs, hs1⟩

lemma norm_ZFn_sub_one_le {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖ZFn s - 1‖ ≤ ‖s - 1‖ * (1 + 3 * ‖s‖) := by
  have heq : ZFn s - 1 = (s - 1) + ∑' n : ℕ, ZTerm n s := by unfold ZFn; ring
  rw [heq]
  have hsum := ZTerm_summable (by linarith : 0 < s.re)
  have hsum_bd : Summable (fun n : ℕ => (‖s - 1‖ * ‖s‖) * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (summable_nat_add_one_rpow (by norm_num)).mul_left _
  have hts : ‖∑' n : ℕ, ZTerm n s‖ ≤ 3 * ‖s - 1‖ * ‖s‖ := by
    calc ‖∑' n : ℕ, ZTerm n s‖ ≤ ∑' n : ℕ, ‖ZTerm n s‖ := norm_tsum_le_tsum_norm hsum.norm
      _ ≤ ∑' n : ℕ, (‖s - 1‖ * ‖s‖) * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
          refine hsum.norm.tsum_le_tsum (fun n => ?_) hsum_bd
          have h1n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
          have hpow : ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le h1n (by linarith)
          calc ‖ZTerm n s‖ ≤ ‖s - 1‖ * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) :=
                norm_ZTerm_le n (by linarith)
            _ ≤ ‖s - 1‖ * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hpow (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (‖s - 1‖ * ‖s‖) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := tsum_mul_left
      _ ≤ (‖s - 1‖ * ‖s‖) * 3 := by gcongr; exact tsum_rpow_neg_three_halves_le
      _ = 3 * ‖s - 1‖ * ‖s‖ := by ring
  calc ‖(s - 1) + ∑' n : ℕ, ZTerm n s‖ ≤ ‖s - 1‖ + ‖∑' n : ℕ, ZTerm n s‖ := norm_add_le _ _
    _ ≤ ‖s - 1‖ + 3 * ‖s - 1‖ * ‖s‖ := by linarith
    _ = ‖s - 1‖ * (1 + 3 * ‖s‖) := by ring

lemma norm_ZFn_le {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖ZFn s‖ ≤ 4 * (‖s‖ + 1) ^ 2 := by
  have h1 := norm_ZFn_sub_one_le hs
  have h2 : ‖s - 1‖ ≤ ‖s‖ + 1 := by
    calc ‖s - 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖s‖ + 1 := by simp
  have h3 : ‖ZFn s‖ ≤ 1 + ‖ZFn s - 1‖ := by
    calc ‖ZFn s‖ = ‖(1 : ℂ) + (ZFn s - 1)‖ := by ring_nf
      _ ≤ ‖(1 : ℂ)‖ + ‖ZFn s - 1‖ := norm_add_le _ _
      _ = 1 + ‖ZFn s - 1‖ := by simp
  nlinarith [norm_nonneg s, norm_nonneg (s - 1)]

lemma norm_ZFn_near_one_ge {s : ℂ} (hs : ‖s - 1‖ ≤ 1 / 10) :
    (1 / 2 : ℝ) ≤ ‖ZFn s‖ := by
  have hre : 1 / 2 ≤ s.re := by
    have h1 : |(s - 1).re| ≤ ‖s - 1‖ := Complex.abs_re_le_norm _
    simp only [sub_re, one_re] at h1
    linarith [neg_le_abs (s.re - 1)]
  have hsn : ‖s‖ ≤ 11 / 10 := by
    calc ‖s‖ = ‖(s - 1) + 1‖ := by ring_nf
      _ ≤ ‖s - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 / 10 + 1 := by simp; linarith
      _ = 11 / 10 := by norm_num
  have hsub := norm_ZFn_sub_one_le hre
  have hlt : ‖ZFn s - 1‖ ≤ 1 / 2 := by nlinarith [norm_nonneg (s - 1), norm_nonneg s]
  have htri := norm_sub_norm_le (1 : ℂ) (ZFn s)
  rw [norm_one, norm_sub_rev] at htri
  linarith

end

end ZFRMod8


/- Part 2b: Borel-Caratheodory log-derivative bound for nonvanishing functions and
Landau's log-derivative real-part bound via Blaschke canonical decomposition. -/

namespace LandauBC

open Complex Real Filter Finset Topology Metric Set MeromorphicOn
open scoped ComplexConjugate

noncomputable section

/- ### 1. Borel-Caratheodory log-derivative bound for nonvanishing holomorphic functions -/

lemma borel_logDeriv_ball_bound {f : ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 1 < M)
    (hf : DifferentiableOn ℂ f (ball c R))
    (hne : ∀ z ∈ ball c R, f z ≠ 0)
    (hbd : ∀ z ∈ ball c R, ‖f z / f c‖ ≤ M) :
    ∀ z ∈ ball c (R / 4), ‖deriv f z / f z‖ ≤ 8 * Real.log M / R := by
  let g : ℂ → ℂ := fun w => f (c + w) / f c
  have hfc : f c ≠ 0 := hne c (mem_ball_self hR)
  have hg_diff : DifferentiableOn ℂ g (ball 0 R) := by
    intro w hw
    have hcw : c + w ∈ ball c R := by simpa [mem_ball_iff_norm] using hw
    have h1 : DifferentiableAt ℂ (fun z => c + z) w :=
      (differentiableAt_const c).add differentiableAt_id
    have h2 : DifferentiableAt ℂ f (c + w) := hf.differentiableAt (isOpen_ball.mem_nhds hcw)
    exact ((h2.comp w h1).div_const (f c)).differentiableWithinAt
  have hg_ne : ∀ w ∈ ball 0 R, g w ≠ 0 := fun w hw => by
    have hcw : c + w ∈ ball c R := by simpa [mem_ball_iff_norm] using hw
    exact div_ne_zero (hne (c + w) hcw) hfc
  have hg0 : g 0 = 1 := by simp [g, div_self hfc]
  have hlogderiv_diff : DifferentiableOn ℂ (fun w => deriv g w / g w) (ball 0 R) := by
    intro w hw
    have hgd : DifferentiableAt ℂ g w := hg_diff.differentiableAt (isOpen_ball.mem_nhds hw)
    have hgd' : DifferentiableAt ℂ (deriv g) w :=
      (hg_diff.analyticOnNhd isOpen_ball w hw).deriv.differentiableAt
    exact (hgd'.div hgd (hg_ne w hw)).differentiableWithinAt
  obtain ⟨L0, hL0⟩ := hlogderiv_diff.isExactOn_ball
  let L : ℂ → ℂ := fun w => L0 w - L0 0
  have hL_deriv : ∀ w ∈ ball 0 R, HasDerivAt L (deriv g w / g w) w := fun w hw =>
    (hL0 w hw).sub_const (L0 0)
  have hL0_zero : L 0 = 0 := by simp [L]
  have hL_diff : DifferentiableOn ℂ L (ball 0 R) := fun w hw =>
    (hL_deriv w hw).differentiableAt.differentiableWithinAt
  have hprod_deriv : ∀ w ∈ ball 0 R, HasDerivAt (fun z => g z * Complex.exp (-L z)) 0 w := by
    intro w hw
    have hgd : HasDerivAt g (deriv g w) w :=
      (hg_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hexp : HasDerivAt (fun z => Complex.exp (-L z))
        (Complex.exp (-L w) * (-(deriv g w / g w))) w :=
      ((hL_deriv w hw).neg).cexp
    have hmul := hgd.mul hexp
    have hzero : deriv g w * Complex.exp (-L w) +
        g w * (Complex.exp (-L w) * -(deriv g w / g w)) = 0 := by
      have hgne := hg_ne w hw
      field_simp [hgne]
      ring
    rwa [hzero] at hmul
  have hconst : ∀ w ∈ ball 0 R, g w * Complex.exp (-L w) = 1 := by
    intro w hw
    have hdiff_on : DifferentiableOn ℂ (fun z => g z * Complex.exp (-L z)) (ball 0 R) :=
      fun z hz => (hprod_deriv z hz).differentiableAt.differentiableWithinAt
    have hderiv_zero : ∀ z ∈ ball 0 R, deriv (fun z => g z * Complex.exp (-L z)) z = 0 :=
      fun z hz => (hprod_deriv z hz).deriv
    have heq := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) R).isPreconnected
      hdiff_on hderiv_zero hw (mem_ball_self hR)
    simpa [hg0, hL0_zero] using heq
  have hL_re : ∀ w ∈ ball 0 R, (L w).re ≤ Real.log M := by
    intro w hw
    have hexp_eq : g w = Complex.exp (L w) := by
      have hc := hconst w hw
      calc g w = (g w * Complex.exp (-L w)) * Complex.exp (L w) := by
            rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
        _ = 1 * Complex.exp (L w) := by rw [hc]
        _ = Complex.exp (L w) := one_mul _
    have hnorm_eq : ‖g w‖ = Real.exp (L w).re := by rw [hexp_eq, Complex.norm_exp]
    have hcw : c + w ∈ ball c R := by simpa [mem_ball_iff_norm] using hw
    have hgw_le : ‖g w‖ ≤ M := hbd (c + w) hcw
    rw [hnorm_eq] at hgw_le
    exact (Real.le_log_iff_exp_le (by linarith)).mpr hgw_le
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM
  have hBC : ∀ w ∈ ball 0 R, ‖L w‖ ≤ 2 * Real.log M * ‖w‖ / (R - ‖w‖) := fun w hw =>
    Complex.borelCaratheodory_zero hlogM_pos hL_diff (fun z hz => hL_re z hz) hR hw hL0_zero
  intro z hz
  set w := z - c with hw_def
  have hw_ball : w ∈ ball 0 (R / 4) := by
    rw [mem_ball_zero_iff, hw_def]
    exact mem_ball_iff_norm.mp hz
  have hsub_cl : closedBall w (R / 4) ⊆ ball 0 R := by
    intro u hu
    rw [mem_closedBall_iff_norm] at hu
    rw [mem_ball_zero_iff] at hw_ball ⊢
    calc ‖u‖ = ‖(u - w) + w‖ := by ring_nf
      _ ≤ ‖u - w‖ + ‖w‖ := norm_add_le _ _
      _ < R / 4 + R / 4 := by linarith
      _ < R := by linarith
  have hL_dc : DiffContOnCl ℂ L (ball w (R / 4)) := by
    have hcl : closure (ball w (R / 4)) ⊆ ball 0 R :=
      closure_ball_subset_closedBall.trans hsub_cl
    exact (hL_diff.mono hcl).diffContOnCl
  have hL_sph : ∀ u ∈ sphere w (R / 4), ‖L u‖ ≤ 2 * Real.log M := by
    intro u hu
    have hu_in : u ∈ ball 0 R := hsub_cl (sphere_subset_closedBall hu)
    rw [mem_sphere_iff_norm] at hu
    rw [mem_ball_zero_iff] at hw_ball
    have hu_norm : ‖u‖ ≤ R / 2 := by
      calc ‖u‖ = ‖(u - w) + w‖ := by ring_nf
        _ ≤ ‖u - w‖ + ‖w‖ := norm_add_le _ _
        _ ≤ R / 4 + R / 4 := by linarith
        _ = R / 2 := by ring
    have h1 := hBC u hu_in
    have hden_pos : 0 < R - ‖u‖ := by linarith
    have h2 : 2 * Real.log M * ‖u‖ / (R - ‖u‖) ≤ 2 * Real.log M * (R / 2) / (R - R / 2) := by
      rw [div_le_div_iff₀ hden_pos (by linarith)]
      have hdiff_nn : 0 ≤ (2 * Real.log M * R) * (R / 2 - ‖u‖) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    have h3 : 2 * Real.log M * (R / 2) / (R - R / 2) = 2 * Real.log M := by
      field_simp [hR.ne']; ring
    linarith
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by linarith : (0 : ℝ) < R / 4) hL_dc hL_sph
  have hw_in : w ∈ ball 0 R := by
    rw [mem_ball_zero_iff] at hw_ball ⊢; linarith
  have hderiv_L : deriv L w = deriv g w / g w := (hL_deriv w hw_in).deriv
  have hderiv_g : deriv g w / g w = deriv f z / f z := by
    have hz_in : z ∈ ball c R := by rw [mem_ball_iff_norm] at hz ⊢; linarith
    have hcw : c + w = z := by dsimp only [w]; ring
    have hfd : HasDerivAt f (deriv f z) z :=
      (hf.differentiableAt (isOpen_ball.mem_nhds hz_in)).hasDerivAt
    have hadd : HasDerivAt (fun u : ℂ => c + u) 1 w := (hasDerivAt_id w).const_add c
    have hcomp : HasDerivAt (fun u : ℂ => f (c + u)) (deriv f z * 1) w := by
      have hfd' : HasDerivAt f (deriv f z) (c + w) := by rwa [hcw]
      exact hfd'.comp w hadd
    have hgd : HasDerivAt g (deriv f z / f c) w := by
      simpa [g, mul_one] using hcomp.div_const (f c)
    rw [hgd.deriv]
    dsimp only [g]
    rw [hcw]
    field_simp [hfc, hne z hz_in]
  rw [hderiv_L, hderiv_g] at hcauchy
  have hrhs : 2 * Real.log M / (R / 4) = 8 * Real.log M / R := by field_simp [hR.ne']; ring
  linarith

/- ### 2. Landau's log-derivative real-part bound at center via Blaschke canonical decomposition -/

private lemma hasDerivAt_inv_canonicalFactor {R : ℝ} (hR : 0 < R) {u : ℂ}
    (hu0 : u ≠ 0) :
    HasDerivAt (fun z => (Complex.canonicalFactor R u z)⁻¹)
      ((Complex.canonicalFactor R u 0)⁻¹ * (-1 / u + conj u / (R : ℂ) ^ 2)) 0 := by
  have heq : (fun z => (Complex.canonicalFactor R u z)⁻¹) =ᶠ[𝓝 (0 : ℂ)]
      (fun z => (R : ℂ) * (z - u) / ((R : ℂ) ^ 2 - conj u * z)) := by
    filter_upwards with z
    rw [Complex.canonicalFactor_apply, inv_div]
  have hden0 : (R : ℂ) ^ 2 - conj u * 0 ≠ 0 := by simp [hR.ne']
  have hnum : HasDerivAt (fun z : ℂ => (R : ℂ) * (z - u)) (R : ℂ) 0 := by
    have h1 : HasDerivAt (fun z : ℂ => z - u) 1 0 := (hasDerivAt_id 0).sub_const u
    simpa using h1.const_mul (R : ℂ)
  have hden : HasDerivAt (fun z : ℂ => (R : ℂ) ^ 2 - conj u * z) (-conj u) 0 := by
    have h1 : HasDerivAt (fun z : ℂ => conj u * z) (conj u) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (conj u)
    exact h1.const_sub ((R : ℂ) ^ 2)
  have hdiv := hnum.div hden hden0
  have hval : ((R : ℂ) * ((R : ℂ) ^ 2 - conj u * 0) - (R : ℂ) * (0 - u) * -conj u) /
      ((R : ℂ) ^ 2 - conj u * 0) ^ 2 =
      (Complex.canonicalFactor R u 0)⁻¹ * (-1 / u + conj u / (R : ℂ) ^ 2) := by
    rw [Complex.canonicalFactor_apply, inv_div]
    have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    field_simp [hR0, hu0]
    ring
  rw [hval] at hdiv
  exact hdiv.congr_of_eventuallyEq heq

private lemma re_blaschke_logDeriv_zero (R : ℝ) (u : ℂ) :
    (-1 / u + conj u / (R : ℂ) ^ 2).re = (-u.re) * (1 / ‖u‖ ^ 2 - 1 / R ^ 2) := by
  have h1 : (-1 / u).re = (-u.re) / ‖u‖ ^ 2 := by
    rw [neg_div, neg_re, one_div, Complex.inv_re, Complex.normSq_eq_norm_sq, neg_div]
  have h2 : (conj u / (R : ℂ) ^ 2).re = u.re / R ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.conj_re]
  rw [add_re, h1, h2]
  ring

private lemma hasDerivAt_finset_prod_logDeriv {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (φ : ι → ℂ → ℂ) (d : ι → ℂ) (z : ℂ)
    (hφ : ∀ i ∈ s, HasDerivAt (φ i) (φ i z * d i) z) :
    HasDerivAt (fun w => ∏ i ∈ s, φ i w) ((∏ i ∈ s, φ i z) * ∑ i ∈ s, d i) z := by
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | @insert a s has ih =>
    have ha := hφ a (Finset.mem_insert_self a s)
    have hs := ih (fun i hi => hφ i (Finset.mem_insert_of_mem hi))
    have hmul := ha.mul hs
    have heq : (fun w => ∏ i ∈ insert a s, φ i w) = (fun w => φ a w * ∏ i ∈ s, φ i w) := by
      ext w; exact Finset.prod_insert has
    rw [heq, Finset.prod_insert has, Finset.sum_insert has]
    have hring : φ a z * d a * (∏ i ∈ s, φ i z) + φ a z * ((∏ i ∈ s, φ i z) * ∑ i ∈ s, d i) =
        φ a z * (∏ i ∈ s, φ i z) * (d a + ∑ i ∈ s, d i) := by ring
    rwa [hring] at hmul

lemma landau_logDeriv_re_bound {f : ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 1 < M)
    (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hfc : f c ≠ 0)
    (hbd : ∀ z ∈ closedBall c R, ‖f z / f c‖ ≤ M)
    (hzeros_left : ∀ z ∈ ball c R, f z = 0 → z.re ≤ c.re) :
    (-(deriv f c / f c).re ≤ 4 * Real.log M / R) ∧
    (∀ ρ ∈ ball c R, f ρ = 0 → ρ.im = c.im → ρ.re < c.re →
      -(deriv f c / f c).re ≤ -(1 / (c.re - ρ.re) - (c.re - ρ.re) / R ^ 2) + 4 * Real.log M / R) := by
  let h : ℂ → ℂ := fun w => f (c + w) / f c
  have hh_an : AnalyticOnNhd ℂ h (closedBall 0 R) := by
    intro w hw
    have hcw : c + w ∈ closedBall c R := by simpa [mem_closedBall_iff_norm] using hw
    exact ((hf (c + w) hcw).comp (analyticAt_const.add analyticAt_id)).div analyticAt_const hfc
  have hh0 : h 0 = 1 := by simp [h, div_self hfc]
  have hh_mer : MeromorphicOn h (closedBall 0 R) := hh_an.meromorphicOn
  have hh_ord_ne_top : ∀ u : closedBall (0 : ℂ) R, meromorphicOrderAt h u ≠ ⊤ := by
    intro ⟨u, hu⟩ htop
    have hconn : IsPreconnected (closedBall (0 : ℂ) R) := (convex_closedBall (0 : ℂ) R).isPreconnected
    have hev_ne : h =ᶠ[𝓝[≠] u] 0 := (meromorphicOrderAt_eq_top_iff.mp htop)
    have hhu0 : h u = 0 := by
      have ht1 : Tendsto h (𝓝[≠] u) (𝓝 (h u)) := (hh_an u hu).continuousAt.continuousWithinAt.tendsto
      have ht2 : Tendsto (0 : ℂ → ℂ) (𝓝[≠] u) (𝓝 (0 : ℂ)) := tendsto_const_nhds
      exact tendsto_nhds_unique ht1 (ht2.congr' hev_ne.symm)
    have hev0 : h =ᶠ[𝓝 u] 0 := by
      have hev' : ∀ᶠ x in 𝓝[≠] u, h x = 0 := hev_ne
      rw [eventually_nhdsWithin_iff] at hev'
      filter_upwards [hev'] with x hx
      by_cases hxu : x = u
      · subst hxu; exact hhu0
      · exact hx hxu
    have hzero_on := hh_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hu hev0
    have h0_eq : h 0 = 0 := hzero_on (mem_closedBall_self hR.le)
    rw [hh0] at h0_eq
    exact one_ne_zero h0_eq
  obtain ⟨g, D⟩ := hh_mer.exists_canonicalDecomp hh_ord_ne_top
  -- g is analytic on closedBall 0 R
  have hdiv_g_nn : 0 ≤ divisor g (closedBall 0 R) := by
    intro x
    rw [D.divisor_eq_divisor hR]
    exact (hh_an.mono sphere_subset_closedBall).divisor_nonneg x
  have hg_an : AnalyticOnNhd ℂ g (closedBall 0 R) :=
    D.meromorphicNFOn.divisor_nonneg_iff_analyticOnNhd.mp hdiv_g_nn
  -- Finite set S of zeros of h in ball 0 R
  have hfin : (divisor h (ball 0 R)).support.Finite := hh_mer.divisor_ball_support_finite
  set S : Finset ℂ := hfin.toFinset with hS_def
  have hS_mem : ∀ u ∈ S, u ∈ ball 0 R ∧ 0 < divisor h (ball 0 R) u := by
    intro u hu
    have hsupp : u ∈ (divisor h (ball 0 R)).support := hfin.mem_toFinset.mp hu
    have hne0 : divisor h (ball 0 R) u ≠ 0 := Function.mem_support.mp hsupp
    have hu_ball : u ∈ ball 0 R := by
      by_contra hnot
      exact hne0 ((divisor h (ball 0 R)).apply_eq_zero_of_notMem hnot)
    have hnn : 0 ≤ divisor h (ball 0 R) u :=
      (hh_an.mono ball_subset_closedBall).divisor_nonneg u
    exact ⟨hu_ball, lt_of_le_of_ne hnn (Ne.symm hne0)⟩
  have h0_not_mem_S : (0 : ℂ) ∉ S := by
    intro hmem
    have hpos := (hS_mem 0 hmem).2
    have hord0 : meromorphicOrderAt h 0 = 0 := by
      rw [(hh_an 0 (mem_closedBall_self hR.le)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff]
      simp [hh0]
    have hdiv0 : divisor h (ball 0 R) 0 = 0 := by
      rw [divisor_apply (hh_mer.mono_set ball_subset_closedBall) (mem_ball_self hR), hord0]
      simp
    omega
  -- Express finite product cleanly
  let P : ℂ → ℂ := fun z => ∏ u ∈ S, (Complex.canonicalFactor R u z)⁻¹ ^ (divisor h (ball 0 R) u).toNat
  have hP_eq_finprod : ∀ z : ℂ,
      (∏ᶠ u, (Complex.canonicalFactor R u z) ^ (-divisor h (ball 0 R) u)) = P z := by
    intro z
    have hsub : (Function.mulSupport fun u =>
        (Complex.canonicalFactor R u z) ^ (-divisor h (ball 0 R) u)) ⊆ (S : Set ℂ) := by
      intro u hu
      by_contra huS
      have hzero : divisor h (ball 0 R) u = 0 := by
        by_contra hne
        exact huS (hfin.mem_toFinset.mpr (Function.mem_support.mpr hne))
      simp [Function.mem_mulSupport, hzero] at hu
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
    refine Finset.prod_congr rfl fun u hu => ?_
    have hpos := (hS_mem u hu).2
    have hnat : ((divisor h (ball 0 R) u).toNat : ℤ) = divisor h (ball 0 R) u :=
      Int.toNat_of_nonneg hpos.le
    conv_lhs => rw [← hnat, zpow_neg, zpow_natCast, ← inv_pow]
  have hP_an : ∀ z ∈ closedBall 0 R, z ∉ S → AnalyticAt ℂ P z := by
    intro z hz hzS
    have hprod_an : ∀ (T : Finset ℂ), (∀ u ∈ T, u ∈ ball 0 R ∧ z ≠ u) →
        AnalyticAt ℂ (fun w => ∏ u ∈ T, (Complex.canonicalFactor R u w)⁻¹ ^ (divisor h (ball 0 R) u).toNat) z := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simpa using analyticAt_const
      | @insert a T haT ih =>
        intro hT
        have ha_info := hT a (Finset.mem_insert_self a T)
        have hcf_an : AnalyticAt ℂ (Complex.canonicalFactor R a) z :=
          Complex.analyticOnNhd_canonicalFactor R a z ha_info.2
        have hcf_ne : Complex.canonicalFactor R a z ≠ 0 :=
          Complex.canonicalFactor_ne_zero ha_info.1 hz ha_info.2
        have h1 : AnalyticAt ℂ (fun w => (Complex.canonicalFactor R a w)⁻¹ ^ (divisor h (ball 0 R) a).toNat) z :=
          (hcf_an.inv hcf_ne).pow _
        have h2 := ih (fun u hu => hT u (Finset.mem_insert_of_mem hu))
        have heq : (fun w => ∏ u ∈ insert a T, (Complex.canonicalFactor R u w)⁻¹ ^ (divisor h (ball 0 R) u).toNat) =
            (fun w => ((Complex.canonicalFactor R a w)⁻¹ ^ (divisor h (ball 0 R) a).toNat) *
              ∏ u ∈ T, (Complex.canonicalFactor R u w)⁻¹ ^ (divisor h (ball 0 R) u).toNat) := by
          ext w; exact Finset.prod_insert haT
        rw [heq]
        exact h1.mul h2
    exact hprod_an S fun u hu => ⟨(hS_mem u hu).1, fun heq => hzS (heq ▸ hu)⟩
  -- Pointwise equality h z = P z * g z for all z ∈ closedBall 0 R \ S
  have heq_pt : ∀ z ∈ closedBall 0 R, z ∉ S → h z = P z * g z := by
    intro z hz hzS
    have hEv : h =ᶠ[𝓝[≠] z] (fun w => P w * g w) := by
      have h1 : h =ᶠ[codiscreteWithin (closedBall 0 R)] (fun w => P w * g w) := by
        have hfp : (∏ᶠ u, (Complex.canonicalFactor R u) ^ (-divisor h (ball 0 R) u)) = P := by
          have hsub_fn : (Function.mulSupport fun u =>
              (Complex.canonicalFactor R u) ^ (-divisor h (ball 0 R) u)) ⊆ (S : Set ℂ) := by
            intro u hu
            by_contra huS
            have hzero : divisor h (ball 0 R) u = 0 := by
              by_contra hne
              exact huS (hfin.mem_toFinset.mpr (Function.mem_support.mpr hne))
            simp [Function.mem_mulSupport, hzero] at hu
          ext w
          rw [finprod_eq_prod_of_mulSupport_subset _ hsub_fn, Finset.prod_apply]
          refine Finset.prod_congr rfl fun u hu => ?_
          have hpos := (hS_mem u hu).2
          have hnat : ((divisor h (ball 0 R) u).toNat : ℤ) = divisor h (ball 0 R) u :=
            Int.toNat_of_nonneg hpos.le
          conv_lhs => rw [← hnat, zpow_neg, zpow_natCast]
          simp only [Pi.inv_apply, Pi.pow_apply, ← inv_pow]
        filter_upwards [D.eventuallyEq] with w hw
        rw [Pi.smul_apply', smul_eq_mul, hfp] at hw
        exact hw
      refine MeromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
        (U := closedBall 0 R) (hh_mer z hz)
        ((hP_an z hz hzS).meromorphicAt.mul (hg_an z hz).meromorphicAt) hz ?_ h1
      rw [← closure_ball 0 hR.ne']
      exact isOpen_ball.perfect_closure.2
    have ht1 : Tendsto h (𝓝[≠] z) (𝓝 (h z)) :=
      (hh_an z hz).continuousAt.continuousWithinAt.tendsto
    have ht2 : Tendsto (fun w => P w * g w) (𝓝[≠] z) (𝓝 (P z * g z)) :=
      ((hP_an z hz hzS).continuousAt.mul (hg_an z hz).continuousAt).continuousWithinAt.tendsto
    exact tendsto_nhds_unique ht1 (ht2.congr' hEv.symm)
  -- On sphere 0 R: ‖g z‖ ≤ M
  have hg_sph : ∀ z ∈ sphere (0 : ℂ) R, ‖g z‖ ≤ M := by
    intro z hz
    have hzS : z ∉ S := fun hm => by
      have h1 := (hS_mem z hm).1
      rw [mem_ball_zero_iff] at h1
      rw [mem_sphere_zero_iff_norm] at hz
      linarith
    have heq := heq_pt z (sphere_subset_closedBall hz) hzS
    have hP_norm : ‖P z‖ = 1 := by
      simp only [P, norm_prod, norm_pow, norm_inv]
      refine Finset.prod_eq_one fun u hu => ?_
      rw [Complex.norm_canonicalFactor_eval_circle_eq_one (hS_mem u hu).1 hz]
      simp
    have hhz : ‖h z‖ ≤ M := by
      have hcz : c + z ∈ closedBall c R := by
        simpa [mem_closedBall_iff_norm] using sphere_subset_closedBall hz
      exact hbd (c + z) hcz
    rw [heq, norm_mul, hP_norm, one_mul] at hhz
    exact hhz
  -- Max modulus principle: ‖g z‖ ≤ M on closedBall 0 R
  have hg_cl_le : ∀ z ∈ closedBall (0 : ℂ) R, ‖g z‖ ≤ M := by
    have hdc : DiffContOnCl ℂ g (ball 0 R) := by
      have hcl : closure (ball (0 : ℂ) R) ⊆ closedBall 0 R := closure_ball_subset_closedBall
      exact ((hg_an.differentiableOn).mono hcl).diffContOnCl
    have hfr : ∀ z ∈ frontier (ball (0 : ℂ) R), ‖g z‖ ≤ M := fun z hz =>
      hg_sph z (frontier_ball_subset_sphere hz)
    intro z hz
    have hmem : z ∈ closure (ball (0 : ℂ) R) := by rwa [closure_ball 0 hR.ne']
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc hfr hmem
  -- 1 ≤ ‖g 0‖
  have hg0_ge : 1 ≤ ‖g 0‖ := by
    have heq0 := heq_pt 0 (mem_closedBall_self hR.le) h0_not_mem_S
    rw [hh0] at heq0
    have hP0_le : ‖P 0‖ ≤ 1 := by
      simp only [P, norm_prod, norm_pow, norm_inv]
      refine Finset.prod_le_one (fun u _ => by positivity) fun u hu => ?_
      have hu_ball := (hS_mem u hu).1
      rw [mem_ball_zero_iff] at hu_ball
      have hval : ‖Complex.canonicalFactor R u 0‖⁻¹ = ‖u‖ / R := by
        rw [Complex.canonicalFactor_apply, mul_zero, sub_zero, zero_sub, norm_div, norm_pow,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, norm_mul, norm_neg,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, inv_div]
        have hR0 : R ≠ 0 := hR.ne'
        field_simp [hR0]
      rw [hval]
      exact pow_le_one₀ (by positivity) ((div_le_one hR).mpr hu_ball.le)
    have h1 : (1 : ℝ) = ‖P 0‖ * ‖g 0‖ := by
      have := congrArg norm heq0
      simpa [norm_mul] using this
    nlinarith [norm_nonneg (g 0), norm_nonneg (P 0)]
  -- Bound ‖deriv g 0 / g 0‖ ≤ 4 * log M / R via Borel-Caratheodory on ball 0 R
  have hg_logDeriv_bd : ‖deriv g 0 / g 0‖ ≤ 4 * Real.log M / R := by
    have hg0_ne : g 0 ≠ 0 := D.ne_zero 0 (mem_ball_self hR)
    have hratio : ∀ z ∈ ball (0 : ℂ) R, ‖g z / g 0‖ ≤ M := fun z hz => by
      rw [norm_div]
      calc ‖g z‖ / ‖g 0‖ ≤ ‖g z‖ / 1 := by
            exact div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hg0_ge
        _ = ‖g z‖ := div_one _
        _ ≤ M := hg_cl_le z (ball_subset_closedBall hz)
    -- Apply Borel-Caratheodory at radius R (for w ∈ sphere 0 (R/2), ‖L w‖ ≤ 2 log M -> ‖L' 0‖ ≤ 4 log M / R)
    let G : ℂ → ℂ := fun w => g w / g 0
    have hG_diff : DifferentiableOn ℂ G (ball 0 R) :=
      ((hg_an.mono ball_subset_closedBall).differentiableOn).div_const (g 0)
    have hG_ne : ∀ w ∈ ball 0 R, G w ≠ 0 := fun w hw => div_ne_zero (D.ne_zero w hw) hg0_ne
    have hG0 : G 0 = 1 := div_self hg0_ne
    have hld_diff : DifferentiableOn ℂ (fun w => deriv G w / G w) (ball 0 R) := fun w hw =>
      (((hG_diff.analyticOnNhd isOpen_ball w hw).deriv.differentiableAt).div
        (hG_diff.differentiableAt (isOpen_ball.mem_nhds hw)) (hG_ne w hw)).differentiableWithinAt
    obtain ⟨L0, hL0⟩ := hld_diff.isExactOn_ball
    let L : ℂ → ℂ := fun w => L0 w - L0 0
    have hL_deriv : ∀ w ∈ ball 0 R, HasDerivAt L (deriv G w / G w) w := fun w hw =>
      (hL0 w hw).sub_const (L0 0)
    have hL0_zero : L 0 = 0 := by simp [L]
    have hL_diff : DifferentiableOn ℂ L (ball 0 R) := fun w hw =>
      (hL_deriv w hw).differentiableAt.differentiableWithinAt
    have hprod_d : ∀ w ∈ ball 0 R, HasDerivAt (fun z => G z * Complex.exp (-L z)) 0 w := by
      intro w hw
      have hGd : HasDerivAt G (deriv G w) w :=
        (hG_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      have hmul : HasDerivAt (fun z => G z * Complex.exp (-L z))
          (deriv G w * Complex.exp (-L w) + G w * (Complex.exp (-L w) * -(deriv G w / G w))) w :=
        hGd.mul (((hL_deriv w hw).neg).cexp)
      have h0 : deriv G w * Complex.exp (-L w) + G w * (Complex.exp (-L w) * -(deriv G w / G w)) = 0 := by
        have := hG_ne w hw; field_simp [this]; ring
      rwa [h0] at hmul
    have hL_re : ∀ w ∈ ball 0 R, (L w).re ≤ Real.log M := by
      intro w hw
      have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) R).isPreconnected
        (fun z hz => (hprod_d z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => (hprod_d z hz).deriv) hw (mem_ball_self hR)
      simp only [hG0, hL0_zero, neg_zero, Complex.exp_zero, mul_one] at hconst
      have hGeq : G w = Complex.exp (L w) := by
        calc G w = (G w * Complex.exp (-L w)) * Complex.exp (L w) := by
              rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
          _ = Complex.exp (L w) := by rw [hconst, one_mul]
      have hle : Real.exp (L w).re ≤ M := by rw [← Complex.norm_exp, ← hGeq]; exact hratio w hw
      exact (Real.le_log_iff_exp_le (by linarith)).mpr hle
    have hBC : ∀ w ∈ sphere (0 : ℂ) (R / 2), ‖L w‖ ≤ 2 * Real.log M := by
      intro w hw
      rw [mem_sphere_zero_iff_norm] at hw
      have hw_in : w ∈ ball 0 R := by rw [mem_ball_zero_iff]; linarith
      have h1 := Complex.borelCaratheodory_zero (Real.log_pos hM) hL_diff
        (fun z hz => hL_re z hz) hR hw_in hL0_zero
      rw [hw] at h1
      have h2 : 2 * Real.log M * (R / 2) / (R - R / 2) = 2 * Real.log M := by
        field_simp [hR.ne']; ring
      linarith
    have hL_dc : DiffContOnCl ℂ L (ball 0 (R / 2)) := by
      have hsub : closure (ball (0 : ℂ) (R / 2)) ⊆ ball 0 R :=
        closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
      exact (hL_diff.mono hsub).diffContOnCl
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by linarith : (0 : ℝ) < R / 2) hL_dc hBC
    have hd0 : deriv L 0 = deriv g 0 / g 0 := by
      rw [(hL_deriv 0 (mem_ball_self hR)).deriv, hG0, div_one]
      have hgd : HasDerivAt g (deriv g 0) 0 :=
        ((hg_an 0 (mem_closedBall_self hR.le)).differentiableAt).hasDerivAt
      exact (hgd.div_const (g 0)).deriv
    rw [hd0] at hcauchy
    have hrhs : 2 * Real.log M / (R / 2) = 4 * Real.log M / R := by field_simp [hR.ne']; ring
    linarith
  -- Differentiate h = P * g at 0
  have hlogDeriv_eq : deriv f c / f c =
      deriv g 0 / g 0 + ∑ u ∈ S, ((divisor h (ball 0 R) u).toNat : ℂ) * (-1 / u + conj u / (R : ℂ) ^ 2) := by
    have hEv0 : h =ᶠ[𝓝 (0 : ℂ)] (fun w => P w * g w) := by
      have hopen_compl : IsOpen (ball (0 : ℂ) R \ (S : Set ℂ)) :=
        isOpen_ball.sdiff S.finite_toSet.isClosed
      have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) R \ (S : Set ℂ) := ⟨mem_ball_self hR, h0_not_mem_S⟩
      filter_upwards [hopen_compl.mem_nhds h0_mem] with w hw
      exact heq_pt w (ball_subset_closedBall hw.1) hw.2
    have hP_deriv : HasDerivAt P
        (P 0 * ∑ u ∈ S, ((divisor h (ball 0 R) u).toNat : ℂ) * (-1 / u + conj u / (R : ℂ) ^ 2)) 0 := by
      refine hasDerivAt_finset_prod_logDeriv S
        (fun u z => (Complex.canonicalFactor R u z)⁻¹ ^ (divisor h (ball 0 R) u).toNat)
        (fun u => ((divisor h (ball 0 R) u).toNat : ℂ) * (-1 / u + conj u / (R : ℂ) ^ 2)) 0 ?_
      intro u hu
      have hu0 : u ≠ 0 := fun h0 => h0_not_mem_S (h0 ▸ hu)
      have hd1 := hasDerivAt_inv_canonicalFactor hR hu0
      have hpow := hd1.pow (divisor h (ball 0 R) u).toNat
      have hm_pos : 1 ≤ (divisor h (ball 0 R) u).toNat := by
        have := (hS_mem u hu).2; omega
      have hring : ((divisor h (ball 0 R) u).toNat : ℂ) *
          (Complex.canonicalFactor R u 0)⁻¹ ^ ((divisor h (ball 0 R) u).toNat - 1) *
          ((Complex.canonicalFactor R u 0)⁻¹ * (-1 / u + conj u / (R : ℂ) ^ 2)) =
          (Complex.canonicalFactor R u 0)⁻¹ ^ (divisor h (ball 0 R) u).toNat *
            (((divisor h (ball 0 R) u).toNat : ℂ) * (-1 / u + conj u / (R : ℂ) ^ 2)) := by
        cases hm : (divisor h (ball 0 R) u).toNat with
        | zero => omega
        | succ k => simp [pow_succ]; ring
      rwa [hring] at hpow
    have hg_deriv : HasDerivAt g (deriv g 0) 0 :=
      (hg_an 0 (mem_closedBall_self hR.le)).differentiableAt.hasDerivAt
    have hPg_deriv : HasDerivAt (fun w => P w * g w)
        ((P 0 * ∑ u ∈ S, ((divisor h (ball 0 R) u).toNat : ℂ) * (-1 / u + conj u / (R : ℂ) ^ 2)) * g 0 +
          P 0 * deriv g 0) 0 := hP_deriv.mul hg_deriv
    have hh_deriv_val : deriv h 0 =
        P 0 * (∑ u ∈ S, ((divisor h (ball 0 R) u).toNat : ℂ) * (-1 / u + conj u / (R : ℂ) ^ 2)) * g 0 +
          P 0 * deriv g 0 := by
      rw [hEv0.deriv_eq, hPg_deriv.deriv]
    have hPg0 : P 0 * g 0 = 1 := by rw [← heq_pt 0 (mem_closedBall_self hR.le) h0_not_mem_S, hh0]
    have hdh_eq : deriv h 0 = deriv f c / f c := by
      have hfd : HasDerivAt f (deriv f c) (c + 0) := by
        rw [add_zero]
        exact (hf c (mem_closedBall_self hR.le)).differentiableAt.hasDerivAt
      have hadd : HasDerivAt (fun w : ℂ => c + w) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add c
      have hcomp : HasDerivAt (fun w : ℂ => f (c + w)) (deriv f c) 0 := by
        simpa [Function.comp_def, mul_one] using hfd.comp 0 hadd
      exact (hcomp.div_const (f c)).deriv
    rw [← hdh_eq, hh_deriv_val]
    have hdiv : P 0 * deriv g 0 = deriv g 0 / g 0 := by
      have hP0_inv : P 0 = (g 0)⁻¹ := eq_inv_of_mul_eq_one_left hPg0
      rw [hP0_inv, div_eq_inv_mul]
    rw [hdiv]
    calc P 0 * (∑ u ∈ S, ((divisor h (ball 0 R) u).toNat : ℂ) * (-1 / u + conj u / (R : ℂ) ^ 2)) * g 0 +
            deriv g 0 / g 0
        = deriv g 0 / g 0 + (P 0 * g 0) * ∑ u ∈ S, ((divisor h (ball 0 R) u).toNat : ℂ) * (-1 / u + conj u / (R : ℂ) ^ 2) := by ring
      _ = deriv g 0 / g 0 + ∑ u ∈ S, ((divisor h (ball 0 R) u).toNat : ℂ) * (-1 / u + conj u / (R : ℂ) ^ 2) := by
          rw [hPg0, one_mul]
  -- Take real parts: every term in S is nonneg!
  have hre_sum : (deriv f c / f c).re =
      (deriv g 0 / g 0).re +
        ∑ u ∈ S, ((divisor h (ball 0 R) u).toNat : ℝ) * ((-u.re) * (1 / ‖u‖ ^ 2 - 1 / R ^ 2)) := by
    rw [hlogDeriv_eq, add_re, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, re_blaschke_logDeriv_zero R u]
  have hterm_nn : ∀ u ∈ S,
      0 ≤ ((divisor h (ball 0 R) u).toNat : ℝ) * ((-u.re) * (1 / ‖u‖ ^ 2 - 1 / R ^ 2)) := by
    intro u hu
    have hu_ball := (hS_mem u hu).1
    have hu_pos := (hS_mem u hu).2
    have hu0 : u ≠ 0 := fun h0 => h0_not_mem_S (h0 ▸ hu)
    have hhu_zero : h u = 0 := by
      have hord_pos : 0 < meromorphicOrderAt h u := by
        rw [divisor_apply (hh_mer.mono_set ball_subset_closedBall) hu_ball] at hu_pos
        have hnt := hh_ord_ne_top ⟨u, ball_subset_closedBall hu_ball⟩
        lift meromorphicOrderAt h u to ℤ using hnt with m
        simp at hu_pos ⊢; exact hu_pos
      have ht0 : Tendsto h (𝓝[≠] u) (𝓝 0) := tendsto_zero_of_meromorphicOrderAt_pos hord_pos
      have ht1 : Tendsto h (𝓝[≠] u) (𝓝 (h u)) :=
        (hh_an u (ball_subset_closedBall hu_ball)).continuousAt.continuousWithinAt.tendsto
      exact tendsto_nhds_unique ht1 ht0
    have hf_zero : f (c + u) = 0 := by
      dsimp only [h] at hhu_zero
      exact (div_eq_zero_iff.mp hhu_zero).resolve_right hfc
    have hcu_ball : c + u ∈ ball c R := by simpa [mem_ball_iff_norm] using hu_ball
    have hre_le : u.re ≤ 0 := by
      have := hzeros_left (c + u) hcu_ball hf_zero
      simp only [add_re] at this; linarith
    have hunorm : ‖u‖ < R := mem_ball_zero_iff.mp hu_ball
    have hu_sq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
    have hinv_diff : 0 ≤ 1 / ‖u‖ ^ 2 - 1 / R ^ 2 := by
      have hsq_le : ‖u‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg u]
      linarith [one_div_le_one_div_of_le hu_sq_pos hsq_le]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) hinv_diff)
  have hg_re_bd : -(deriv g 0 / g 0).re ≤ 4 * Real.log M / R := by
    have h1 : -(deriv g 0 / g 0).re ≤ ‖deriv g 0 / g 0‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    linarith
  refine ⟨?_, ?_⟩
  · have hsum_nn : 0 ≤ ∑ u ∈ S, ((divisor h (ball 0 R) u).toNat : ℝ) *
        ((-u.re) * (1 / ‖u‖ ^ 2 - 1 / R ^ 2)) := Finset.sum_nonneg hterm_nn
    linarith
  · intro ρ hρ hfρ hρ_im hρ_re
    set u0 : ℂ := ρ - c with hu0_def
    have hu0_ball : u0 ∈ ball 0 R := by
      rw [mem_ball_zero_iff, hu0_def]
      exact mem_ball_iff_norm.mp hρ
    have hhu0 : h u0 = 0 := by simp [h, hu0_def, hfρ]
    have hu0_mem : u0 ∈ S := by
      rw [hS_def, hfin.mem_toFinset, Function.mem_support,
          divisor_apply (hh_mer.mono_set ball_subset_closedBall) hu0_ball]
      have ht0 : Tendsto h (𝓝[≠] u0) (𝓝 0) := by
        rw [← hhu0]
        exact (hh_an u0 (ball_subset_closedBall hu0_ball)).continuousAt.continuousWithinAt.tendsto
      have hpos_ord : 0 < meromorphicOrderAt h u0 :=
        (tendsto_zero_iff_meromorphicOrderAt_pos (hh_mer u0 (ball_subset_closedBall hu0_ball))).mp ht0
      have hnt := hh_ord_ne_top ⟨u0, ball_subset_closedBall hu0_ball⟩
      lift meromorphicOrderAt h u0 to ℤ using hnt with m
      simp at hpos_ord ⊢
      omega
    have hsingle : ((divisor h (ball 0 R) u0).toNat : ℝ) *
        ((-u0.re) * (1 / ‖u0‖ ^ 2 - 1 / R ^ 2)) ≤
        ∑ u ∈ S, ((divisor h (ball 0 R) u).toNat : ℝ) *
          ((-u.re) * (1 / ‖u‖ ^ 2 - 1 / R ^ 2)) :=
      Finset.single_le_sum hterm_nn hu0_mem
    have hm1 : (1 : ℝ) ≤ ((divisor h (ball 0 R) u0).toNat : ℝ) := by
      have := (hS_mem u0 hu0_mem).2
      exact_mod_cast (by omega : 1 ≤ (divisor h (ball 0 R) u0).toNat)
    have hu0_re_eq : -u0.re = c.re - ρ.re := by simp [hu0_def]
    have hu0_im_eq : u0.im = 0 := by simp [hu0_def, hρ_im]
    have hu0_norm : ‖u0‖ = c.re - ρ.re := by
      rw [Complex.norm_def, Complex.normSq_apply, hu0_im_eq, mul_zero, add_zero, ← sq,
          Real.sqrt_sq_eq_abs, ← abs_neg, hu0_re_eq, abs_of_pos (by linarith)]
    have ha_pos : 0 < c.re - ρ.re := by linarith
    have ha_lt : c.re - ρ.re < R := by rw [← hu0_norm]; exact mem_ball_zero_iff.mp hu0_ball
    have hval0 : (-u0.re) * (1 / ‖u0‖ ^ 2 - 1 / R ^ 2) = 1 / (c.re - ρ.re) - (c.re - ρ.re) / R ^ 2 := by
      rw [hu0_re_eq, hu0_norm]
      field_simp [ha_pos.ne', hR.ne']
    have hval0_nn : 0 ≤ 1 / (c.re - ρ.re) - (c.re - ρ.re) / R ^ 2 := by
      rw [← hval0]
      have := hterm_nn u0 hu0_mem
      have hpos : (0 : ℝ) < ((divisor h (ball 0 R) u0).toNat : ℝ) := by linarith
      exact nonneg_of_mul_nonneg_right this hpos
    have hge1 : 1 / (c.re - ρ.re) - (c.re - ρ.re) / R ^ 2 ≤
        ((divisor h (ball 0 R) u0).toNat : ℝ) * ((-u0.re) * (1 / ‖u0‖ ^ 2 - 1 / R ^ 2)) := by
      rw [hval0]
      nlinarith
    linarith

end

end LandauBC



namespace ZFRMod8

open Complex Real Filter Finset Topology Metric Set
open scoped BigOperators ArithmeticFunction

noncomputable section

/- ### 7. Lower bounds on `|L(s, χ)|` and `|ζ(s)|` for `Re(s) > 1`, and `-ζ'/ζ(1+η) ≤ 1/η + 20` -/

lemma tsum_rpow_neg_le_one_add_inv {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ 1 + 1 / (σ - 1) := by
  have hsum : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) :=
    summable_nat_add_one_rpow hσ
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ((k + 1 : ℕ) : ℝ) ^ (-σ) ≤ ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ k + 1)
    have hderiv : ∀ u ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
        HasDerivAt (fun x : ℝ => x ^ (1 - σ) / (1 - σ)) (u ^ (-σ)) u := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le hk_pos hu.1
      have h1 : HasDerivAt (fun x : ℝ => x ^ (1 - σ)) ((1 - σ) * u ^ (1 - σ - 1)) u :=
        Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')
      have h2 := h1.div_const (1 - σ)
      have hne : (1 : ℝ) - σ ≠ 0 := by linarith
      simpa [mul_div_cancel_left₀ _ hne, show 1 - σ - 1 = -σ by ring] using h2
    have hcont : ContinuousOn (fun u : ℝ => u ^ (-σ)) (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le hk_pos hu.1
      exact (Real.continuousAt_rpow_const u (-σ) (Or.inl hu_pos.ne')).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    have hlow : ((k + 1 : ℕ) : ℝ) ^ (-σ) ≤ ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), u ^ (-σ) := by
      have hconst : ∫ _u in (k : ℝ)..((k + 1 : ℕ) : ℝ), ((k + 1 : ℕ) : ℝ) ^ (-σ) =
          ((k + 1 : ℕ) : ℝ) ^ (-σ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
        rw [this, one_mul]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hle intervalIntegrable_const hcont.intervalIntegrable ?_
      intro u hu
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hk_pos hu.1) hu.2 (by linarith)
    rw [hftc] at hlow
    have heq : (((k + 1 : ℕ) : ℝ) ^ (1 - σ) / (1 - σ) - (k : ℝ) ^ (1 - σ) / (1 - σ)) =
        ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
      have hne1 : (1 : ℝ) - σ ≠ 0 := by linarith
      have hne2 : σ - 1 ≠ 0 := by linarith
      field_simp [hne1, hne2]
      ring
    linarith
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ 1 + 1 / (σ - 1) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.sum_range_one, zero_add, Nat.cast_one, Real.one_rpow,
        le_add_iff_nonneg_right]
      exact div_nonneg zero_le_one (by linarith)
    | succ N _ =>
      have hsplit : ∑ n ∈ Finset.range (N + 2), ((n + 1 : ℕ) : ℝ) ^ (-σ) =
          1 + ∑ k ∈ Finset.Ico 1 (N + 2), ((k + 1 : ℕ) : ℝ) ^ (-σ) := by
        rw [Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ N + 2)]; simp
      rw [hsplit]
      have htele : ∀ M : ℕ, 1 ≤ M →
          ∑ k ∈ Finset.Ico 1 M, ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ)) =
            (1 : ℝ) ^ (1 - σ) - (M : ℝ) ^ (1 - σ) := by
        intro M hM
        induction M with
        | zero => omega
        | succ M ih =>
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (by omega : 0 < M + 1)) with rfl | hM1
          · simp
          · rw [Finset.sum_Ico_succ_top hM1, ih hM1]; ring
      have hle : ∑ k ∈ Finset.Ico 1 (N + 2), ((k + 1 : ℕ) : ℝ) ^ (-σ) ≤
          ((1 : ℝ) ^ (1 - σ) - ((N + 2 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
        calc ∑ k ∈ Finset.Ico 1 (N + 2), ((k + 1 : ℕ) : ℝ) ^ (-σ)
            ≤ ∑ k ∈ Finset.Ico 1 (N + 2), ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) :=
              Finset.sum_le_sum fun k hk => hstep k (Finset.mem_Ico.mp hk).1
          _ = (∑ k ∈ Finset.Ico 1 (N + 2), ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ))) / (σ - 1) := by
              rw [Finset.sum_div]
          _ = ((1 : ℝ) ^ (1 - σ) - ((N + 2 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
              rw [htele (N + 2) (by omega)]
      have hnn : 0 ≤ ((N + 2 : ℕ) : ℝ) ^ (1 - σ) := Real.rpow_nonneg (by positivity) _
      rw [Real.one_rpow] at hle
      have hdiv : (1 - ((N + 2 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) ≤ 1 / (σ - 1) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      linarith
  exact le_of_tendsto (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    (Eventually.of_forall hpart)

lemma norm_LFunction_inv_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) (hs2 : s.re ≤ 2) :
    (s.re - 1) / 2 ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  let g : ℕ → ℂ := fun n => χ (n : ZMod N) * ((ArithmeticFunction.moebius n : ℤ) : ℂ)
  have hg_bd : ∀ n : ℕ, ‖g n‖ ≤ 1 := fun n => by
    simp only [g, norm_mul]
    have h1 : ‖(χ (n : ZMod N) : ℂ)‖ ≤ 1 := by simpa using χ.norm_le_one (n : ZMod N)
    have h2 : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
      by_cases hsq : Squarefree n
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
    calc ‖(χ (n : ZMod N) : ℂ)‖ * ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖
        ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hsum1 : LSeriesSummable (fun n : ℕ => χ (n : ZMod N)) s :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hsum2 : LSeriesSummable g s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => hg_bd n) hs
  have hmul : DirichletCharacter.LFunction χ s * LSeries g s = 1 := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    have hconv := DirichletCharacter.convolution_mul_moebius χ
    have hfun : ((fun n : ℕ => χ (n : ZMod N)) * (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ))) = g :=
      rfl
    rw [← LSeries_convolution' hsum1 hsum2, ← hfun]
    have h1 := congrFun (congrArg LSeries hconv) s
    rw [LSeries_delta] at h1
    exact h1
  have hnorm_mu : ‖LSeries g s‖ ≤ 2 / (s.re - 1) := by
    have hsum_r := summable_nat_add_one_rpow hs
    have hts : ‖LSeries g s‖ ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s.re) := by
      unfold LSeries
      rw [hsum2.tsum_eq_zero_add]
      simp only [LSeries.term_zero, zero_add]
      calc ‖∑' n : ℕ, LSeries.term g s (n + 1)‖
          ≤ ∑' n : ℕ, ‖LSeries.term g s (n + 1)‖ :=
            norm_tsum_le_tsum_norm (hsum2.comp_injective Nat.succ_injective).norm
        _ ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s.re) := by
            refine (hsum2.comp_injective Nat.succ_injective).norm.tsum_le_tsum (fun n => ?_) hsum_r
            simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, norm_div]
            have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
            have hden : ‖((n + 1 : ℕ) : ℂ) ^ s‖ = ((n + 1 : ℕ) : ℝ) ^ s.re := by
              rw [show ((n + 1 : ℕ) : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) by simp,
                  norm_ofReal_cpow_eq_rpow hpos]
            rw [hden, Real.rpow_neg hpos.le, ← one_div]
            exact div_le_div_of_nonneg_right (hg_bd (n + 1)) (Real.rpow_nonneg hpos.le _)
    have hle := tsum_rpow_neg_le_one_add_inv hs
    have h12 : 1 + 1 / (s.re - 1) ≤ 2 / (s.re - 1) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have hpos : 0 < s.re - 1 := by linarith
      have : 1 ≤ (s.re - 1)⁻¹ := (one_le_inv₀ hpos).mpr (by linarith)
      linarith
    linarith
  have h1 : (1 : ℝ) = ‖DirichletCharacter.LFunction χ s‖ * ‖LSeries g s‖ := by
    have := congrArg norm hmul
    simpa [norm_mul] using this.symm
  have hpos : 0 < s.re - 1 := by linarith
  have hmul_le : (1 : ℝ) ≤ ‖DirichletCharacter.LFunction χ s‖ * (2 / (s.re - 1)) :=
    h1.le.trans (mul_le_mul_of_nonneg_left hnorm_mu (norm_nonneg _))
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  nlinarith [show ‖DirichletCharacter.LFunction χ s‖ * (2 / (s.re - 1)) * (s.re - 1) =
                 2 * ‖DirichletCharacter.LFunction χ s‖ by field_simp [hpos.ne'],
             mul_le_mul_of_nonneg_right hmul_le hpos.le]

lemma norm_riemannZeta_ge {s : ℂ} (hs : 1 < s.re) (hs2 : s.re ≤ 2) :
    (s.re - 1) / 2 ≤ ‖riemannZeta s‖ := by
  have h1 := norm_LFunction_inv_le (1 : DirichletCharacter ℂ 1) hs hs2
  simpa [DirichletCharacter.LFunction_modOne_eq] using h1

lemma neg_logDeriv_zeta_real_le {η : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 20) :
    (-(deriv riemannZeta ((1 + η : ℝ) : ℂ) / riemannZeta ((1 + η : ℝ) : ℂ))).re ≤ 1 / η + 20 := by
  set s : ℂ := ((1 + η : ℝ) : ℂ) with hs_def
  have hs_re : 1 < s.re := by simp [hs_def]; linarith
  have hs1 : s ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp [hs_def] at this; linarith
  have hZ_diff : DifferentiableOn ℂ ZFn {z : ℂ | 0 < z.re} := ZFn_differentiableOn
  have hZ_deriv_bd : ‖deriv ZFn s‖ ≤ 10 := by
    have hsub : closedBall s (1 / 20) ⊆ {z : ℂ | 0 < z.re} := by
      intro z hz
      rw [mem_closedBall_iff_norm] at hz
      have hre : |(z - s).re| ≤ ‖z - s‖ := Complex.abs_re_le_norm _
      rw [hs_def] at hz
      simp only [sub_re, hs_def, ofReal_re, Set.mem_ofPred_eq] at hre ⊢
      linarith [neg_le_abs (z.re - (1 + η))]
    have hdc : DiffContOnCl ℂ (fun z => ZFn z - 1) (ball s (1 / 20)) := by
      have hcl : closure (ball s (1 / 20)) ⊆ {z : ℂ | 0 < z.re} :=
        closure_ball_subset_closedBall.trans hsub
      exact ((hZ_diff.mono hcl).sub (differentiableOn_const 1)).diffContOnCl
    have hsph : ∀ w ∈ sphere s (1 / 20), ‖ZFn w - 1‖ ≤ 1 / 2 := by
      intro w hw
      rw [mem_sphere_iff_norm] at hw
      have hw1 : ‖w - 1‖ ≤ 1 / 10 := by
        have hs1_n : ‖s - 1‖ = η := by
          rw [hs_def, show ((1 + η : ℝ) : ℂ) - 1 = (η : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
        calc ‖w - 1‖ = ‖(w - s) + (s - 1)‖ := by ring_nf
          _ ≤ ‖w - s‖ + ‖s - 1‖ := norm_add_le _ _
          _ ≤ 1 / 20 + η := by linarith
          _ ≤ 1 / 10 := by linarith
      have hw_re : 1 / 2 ≤ w.re := by
        have hre : |(w - 1).re| ≤ ‖w - 1‖ := Complex.abs_re_le_norm _
        simp only [sub_re, one_re] at hre
        linarith [neg_le_abs (w.re - 1)]
      have hwn : ‖w‖ ≤ 11 / 10 := by
        calc ‖w‖ = ‖(w - 1) + 1‖ := by ring_nf
          _ ≤ ‖w - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ 1 / 10 + 1 := by simp; linarith
          _ = 11 / 10 := by norm_num
      have hbd := norm_ZFn_sub_one_le hw_re
      nlinarith [norm_nonneg (w - 1), norm_nonneg w]
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by norm_num : (0 : ℝ) < 1 / 20) hdc hsph
    have hdeq : deriv (fun z => ZFn z - 1) s = deriv ZFn s := by
      have h1 : HasDerivAt ZFn (deriv ZFn s) s :=
        (hZ_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show (0 : ℝ) < s.re by linarith))).hasDerivAt
      exact (h1.sub_const 1).deriv
    rw [hdeq] at hc
    linarith
  have hZ_lo : (1 / 2 : ℝ) ≤ ‖ZFn s‖ := by
    apply norm_ZFn_near_one_ge
    rw [hs_def, show ((1 + η : ℝ) : ℂ) - 1 = (η : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
    linarith
  -- Relate deriv ZFn / ZFn = 1 / (s - 1) + deriv riemannZeta / riemannZeta
  have hrel : deriv ZFn s / ZFn s = 1 / (s - 1) + deriv riemannZeta s / riemannZeta s := by
    have hEv : ZFn =ᶠ[𝓝 s] (fun z => (z - 1) * riemannZeta z) := by
      have hopen : IsOpen ({z : ℂ | 0 < z.re} \ {1}) :=
        (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
      filter_upwards [hopen.mem_nhds ⟨show (0 : ℝ) < s.re by linarith, hs1⟩] with z hz
      exact ZFn_eq_mul_riemannZeta hz.1 hz.2
    have hd_prod : HasDerivAt (fun z => (z - 1) * riemannZeta z)
        (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) s :=
      ((hasDerivAt_id s).sub_const 1).mul (differentiableAt_riemannZeta hs1).hasDerivAt
    have hdZ : deriv ZFn s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
      rw [hEv.deriv_eq, hd_prod.deriv, one_mul]
    have hZ_eq : ZFn s = (s - 1) * riemannZeta s := ZFn_eq_mul_riemannZeta (by linarith) hs1
    have hzeta_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs_re
    have hs1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    rw [hdZ, hZ_eq]
    field_simp [hs1_ne, hzeta_ne]
  have hld_eq : -(deriv riemannZeta s / riemannZeta s) = 1 / (s - 1) - deriv ZFn s / ZFn s := by
    linear_combination hrel
  have hre1 : (1 / (s - 1)).re = 1 / η := by
    rw [hs_def, show ((1 + η : ℝ) : ℂ) - 1 = (η : ℂ) by push_cast; ring,
        ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  have hre2 : -(deriv ZFn s / ZFn s).re ≤ 20 := by
    have h1 : -(deriv ZFn s / ZFn s).re ≤ ‖deriv ZFn s / ZFn s‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    rw [norm_div] at h1
    have h2 : ‖deriv ZFn s‖ / ‖ZFn s‖ ≤ 10 / (1 / 2) :=
      div_le_div₀ (by norm_num) hZ_deriv_bd (by norm_num) hZ_lo
    linarith
  rw [hld_eq, sub_re, hre1]
  linarith

/- ### 8. Classical 3-4-1 trigonometric inequality for `L(s, χ)` and `ζ(s)` -/

private lemma trig_three_four_one (c θ : ℝ) (hc : c = 0 ∨ c = 1 ∨ c = -1) :
    0 ≤ 3 + 4 * c * Real.cos θ + Real.cos (2 * θ) := by
  have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  rw [hcos2]
  rcases hc with rfl | rfl | rfl
  · nlinarith [sq_nonneg (Real.cos θ)]
  · nlinarith [sq_nonneg (1 + Real.cos θ)]
  · nlinarith [sq_nonneg (1 - Real.cos θ)]

lemma neg_logDeriv_LFunction_eq_LSeries {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    -(deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) =
      LSeries ((fun n : ℕ => (χ (n : ZMod N) : ℂ)) * (fun n : ℕ => ((Λ n : ℝ) : ℂ))) s := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs,
      DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
      ← neg_div, ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs]

lemma neg_logDeriv_zeta_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    -(deriv riemannZeta s / riemannZeta s) = LSeries (fun n : ℕ => ((Λ n : ℝ) : ℂ)) s := by
  rw [← neg_div, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]

lemma three_four_one_LFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ_real : ∀ n : ℕ, (χ (n : ZMod N)).im = 0 ∧
      ((χ (n : ZMod N)).re = 0 ∨ (χ (n : ZMod N)).re = 1 ∨ (χ (n : ZMod N)).re = -1))
    {η t : ℝ} (hη : 0 < η) :
    0 ≤ 3 * (-(deriv riemannZeta ((1 + η : ℝ) : ℂ) / riemannZeta ((1 + η : ℝ) : ℂ))).re +
        4 * (-(deriv (DirichletCharacter.LFunction χ) (⟨1 + η, t⟩ : ℂ) /
          DirichletCharacter.LFunction χ (⟨1 + η, t⟩ : ℂ))).re +
        (-(deriv riemannZeta (⟨1 + η, 2 * t⟩ : ℂ) / riemannZeta (⟨1 + η, 2 * t⟩ : ℂ))).re := by
  have hre1 : 1 < (((1 + η : ℝ) : ℂ)).re := by simp; linarith
  have hre2 : 1 < (⟨1 + η, t⟩ : ℂ).re := by simp; linarith
  have hre3 : 1 < (⟨1 + η, 2 * t⟩ : ℂ).re := by simp; linarith
  rw [neg_logDeriv_zeta_eq_LSeries hre1, neg_logDeriv_LFunction_eq_LSeries χ hre2,
      neg_logDeriv_zeta_eq_LSeries hre3]
  have hs1 : LSeriesSummable (fun n : ℕ => ((Λ n : ℝ) : ℂ)) ((1 + η : ℝ) : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hre1
  have hs2 : LSeriesSummable ((fun n : ℕ => (χ (n : ZMod N) : ℂ)) * (fun n : ℕ => ((Λ n : ℝ) : ℂ))) (⟨1 + η, t⟩ : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hre2
  have hs3 : LSeriesSummable (fun n : ℕ => ((Λ n : ℝ) : ℂ)) (⟨1 + η, 2 * t⟩ : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hre3
  have hr1 : Summable (fun n => (LSeries.term (fun n : ℕ => ((Λ n : ℝ) : ℂ)) ((1 + η : ℝ) : ℂ) n).re) :=
    Complex.reCLM.summable hs1
  have hr2 : Summable (fun n => (LSeries.term ((fun n : ℕ => (χ (n : ZMod N) : ℂ)) * (fun n : ℕ => ((Λ n : ℝ) : ℂ))) (⟨1 + η, t⟩ : ℂ) n).re) :=
    Complex.reCLM.summable hs2
  have hr3 : Summable (fun n => (LSeries.term (fun n : ℕ => ((Λ n : ℝ) : ℂ)) (⟨1 + η, 2 * t⟩ : ℂ) n).re) :=
    Complex.reCLM.summable hs3
  unfold LSeries
  rw [Complex.re_tsum hs1, Complex.re_tsum hs2, Complex.re_tsum hs3,
      ← tsum_mul_left, ← tsum_mul_left,
      ← (hr1.mul_left 3).tsum_add (hr2.mul_left 4),
      ← ((hr1.mul_left 3).add (hr2.mul_left 4)).tsum_add hr3]
  refine tsum_nonneg fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hcpow_re : ∀ y : ℝ, (((n : ℂ) ^ (⟨1 + η, y⟩ : ℂ))⁻¹).re =
        (n : ℝ) ^ (-(1 + η)) * Real.cos (y * Real.log n) := by
      intro y
      rw [← Complex.cpow_neg, show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
          ← Complex.ofReal_log hn_pos.le, Complex.exp_re]
      simp only [mul_re, ofReal_re, ofReal_im, neg_re, neg_im, mul_im, zero_mul, sub_zero, add_zero]
      rw [Real.rpow_def_of_pos hn_pos, show Real.log n * -y = -(y * Real.log n) by ring,
          Real.cos_neg, mul_comm (Real.log n) (-(1 + η))]
    have hlam_re : ((Λ n : ℝ) : ℂ).re = Λ n := Complex.ofReal_re _
    have hlam_im : ((Λ n : ℝ) : ℂ).im = 0 := Complex.ofReal_im _
    have ht1 : (LSeries.term (fun n : ℕ => ((Λ n : ℝ) : ℂ)) ((1 + η : ℝ) : ℂ) n).re =
        Λ n * (n : ℝ) ^ (-(1 + η)) := by
      simp only [LSeries.term, if_neg hn, div_eq_mul_inv]
      have harg : ((1 + η : ℝ) : ℂ) = (⟨1 + η, 0⟩ : ℂ) := rfl
      rw [harg]
      change (((Λ n : ℝ) : ℂ) * ((n : ℂ) ^ (⟨1 + η, 0⟩ : ℂ))⁻¹).re = _
      rw [Complex.mul_re, hlam_re, hlam_im, zero_mul, sub_zero, hcpow_re 0, zero_mul, Real.cos_zero, mul_one]
    have ht3 : (LSeries.term (fun n : ℕ => ((Λ n : ℝ) : ℂ)) (⟨1 + η, 2 * t⟩ : ℂ) n).re =
        Λ n * (n : ℝ) ^ (-(1 + η)) * Real.cos (2 * t * Real.log n) := by
      simp only [LSeries.term, if_neg hn, div_eq_mul_inv]
      change (((Λ n : ℝ) : ℂ) * ((n : ℂ) ^ (⟨1 + η, 2 * t⟩ : ℂ))⁻¹).re = _
      rw [Complex.mul_re, hlam_re, hlam_im, zero_mul, sub_zero, hcpow_re (2 * t)]
      ring
    have ht2 : (LSeries.term ((fun n : ℕ => (χ (n : ZMod N) : ℂ)) * (fun n : ℕ => ((Λ n : ℝ) : ℂ))) (⟨1 + η, t⟩ : ℂ) n).re =
        (χ (n : ZMod N)).re * Λ n * (n : ℝ) ^ (-(1 + η)) * Real.cos (t * Real.log n) := by
      simp only [LSeries.term, if_neg hn, div_eq_mul_inv, Pi.mul_apply]
      change ((χ (n : ZMod N) * ((Λ n : ℝ) : ℂ)) * ((n : ℂ) ^ (⟨1 + η, t⟩ : ℂ))⁻¹).re = _
      have him_mul : (χ (n : ZMod N) * ((Λ n : ℝ) : ℂ)).im = 0 := by
        rw [Complex.mul_im, (hχ_real n).1, hlam_im]; ring
      have hre_mul : (χ (n : ZMod N) * ((Λ n : ℝ) : ℂ)).re = (χ (n : ZMod N)).re * Λ n := by
        rw [Complex.mul_re, (hχ_real n).1, hlam_re, hlam_im]; ring
      rw [Complex.mul_re, hre_mul, him_mul, zero_mul, sub_zero, hcpow_re t]
      ring
    rw [ht1, ht2, ht3]
    have hfactor : 3 * (Λ n * (n : ℝ) ^ (-(1 + η))) +
        4 * ((χ (n : ZMod N)).re * Λ n * (n : ℝ) ^ (-(1 + η)) * Real.cos (t * Real.log n)) +
        Λ n * (n : ℝ) ^ (-(1 + η)) * Real.cos (2 * t * Real.log n) =
        (Λ n * (n : ℝ) ^ (-(1 + η))) *
          (3 + 4 * (χ (n : ZMod N)).re * Real.cos (t * Real.log n) +
            Real.cos (2 * (t * Real.log n))) := by
      rw [show 2 * (t * Real.log n) = 2 * t * Real.log n by ring]; ring
    rw [hfactor]
    exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hn_pos.le _))
      (trig_three_four_one _ _ (hχ_real n).2)

lemma three_four_one_zeta {η t : ℝ} (hη : 0 < η) :
    0 ≤ 3 * (-(deriv riemannZeta ((1 + η : ℝ) : ℂ) / riemannZeta ((1 + η : ℝ) : ℂ))).re +
        4 * (-(deriv riemannZeta (⟨1 + η, t⟩ : ℂ) / riemannZeta (⟨1 + η, t⟩ : ℂ))).re +
        (-(deriv riemannZeta (⟨1 + η, 2 * t⟩ : ℂ) / riemannZeta (⟨1 + η, 2 * t⟩ : ℂ))).re := by
  have h1 := three_four_one_LFunction (1 : DirichletCharacter ℂ 1)
    (fun n => by
      have hu : IsUnit (n : ZMod 1) := isUnit_of_subsingleton _
      rw [MulChar.one_apply hu]; exact ⟨by simp, Or.inr (Or.inl (by simp))⟩) (t := t) hη
  simpa [DirichletCharacter.LFunction_modOne_eq] using h1

/- ### 9. Explicit zero-free region and `|L'/L|` bounds -/

private lemma log_hundred_ge : (4.6 : ℝ) ≤ Real.log 100 := by
  have h1 : Real.exp (4.6 : ℝ) ≤ 100 := by
    have he : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
    have h46 : Real.exp (4.6 : ℝ) = Real.exp 1 ^ 4 * Real.exp (3 / 5 : ℝ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
    have h35 : Real.exp (3 / 5 : ℝ) ≤ 1.83 := by
      have h5 : (Real.exp (3 / 5 : ℝ)) ^ 5 = Real.exp 3 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      have he3 : Real.exp 3 ≤ 2.7182818286 ^ 3 := by
        rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le he 3
      nlinarith [pow_nonneg (Real.exp_pos (3 / 5 : ℝ)).le 2,
                 pow_nonneg (Real.exp_pos (3 / 5 : ℝ)).le 3,
                 pow_nonneg (Real.exp_pos (3 / 5 : ℝ)).le 4,
                 Real.exp_pos (3 / 5 : ℝ)]
    have he4 : Real.exp 1 ^ 4 ≤ 2.7182818286 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he 4
    rw [h46]
    nlinarith [Real.exp_pos (3 / 5 : ℝ), pow_nonneg (Real.exp_pos 1).le 4]
  exact (Real.le_log_iff_exp_le (by norm_num)).mpr h1

private lemma log_const_mul_le (t : ℝ) :
    Real.log (12 * (|t| + 2) * (400 * Real.log (|t| + 100))) ≤ 4 * Real.log (|t| + 100) ∧
    Real.log (4000 * (|t| + 2) ^ 2 * (400 * Real.log (|t| + 100))) ≤ 6.5 * Real.log (|t| + 100) := by
  set L := Real.log (|t| + 100) with hL_def
  have h100 : (100 : ℝ) ≤ |t| + 100 := by linarith [abs_nonneg t]
  have hL : (4.6 : ℝ) ≤ L := log_hundred_ge.trans (Real.log_le_log (by norm_num) h100)
  have hL_pos : 0 < L := by linarith
  have ht2_pos : 0 < |t| + 2 := by linarith [abs_nonneg t]
  have hlog_t2 : Real.log (|t| + 2) ≤ L := Real.log_le_log ht2_pos (by linarith)
  have hlog_L : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hL_pos]
  have h4800 : Real.log 4800 ≤ 2 * L := by
    have h1 : (4800 : ℝ) ≤ (100 : ℝ) ^ 2 := by norm_num
    have h2 : Real.log 4800 ≤ Real.log ((100 : ℝ) ^ 2) := Real.log_le_log (by norm_num) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 100) h100]
  have h160 : Real.log 1600000 ≤ 3.5 * L := by
    have h2 : (1600000 : ℝ) ≤ (100 : ℝ) ^ (7 / 2 : ℝ) := by
      have : ((100 : ℝ) ^ (7 / 2 : ℝ)) = 100 ^ 3 * 10 := by
        rw [show (7 / 2 : ℝ) = (3 : ℕ) + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
            Real.rpow_natCast, ← Real.sqrt_eq_rpow]
        have : Real.sqrt 100 = 10 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [this]
      rw [this]; norm_num
    have h3 : Real.log 1600000 ≤ Real.log ((100 : ℝ) ^ (7 / 2 : ℝ)) := Real.log_le_log (by norm_num) h2
    rw [Real.log_rpow (by norm_num)] at h3
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 100) h100]
  constructor
  · rw [show 12 * (|t| + 2) * (400 * L) = 4800 * ((|t| + 2) * L) by ring,
        Real.log_mul (by norm_num) (mul_pos ht2_pos hL_pos).ne',
        Real.log_mul ht2_pos.ne' hL_pos.ne']
    linarith
  · rw [show 4000 * (|t| + 2) ^ 2 * (400 * L) = 1600000 * ((|t| + 2) ^ 2 * L) by ring,
        Real.log_mul (by norm_num) (mul_pos (sq_pos_of_pos ht2_pos) hL_pos).ne',
        Real.log_mul (sq_pos_of_pos ht2_pos).ne' hL_pos.ne', Real.log_pow]
    push_cast
    linarith

lemma ZFn_ne_zero_of_one_le_re {z : ℂ} (hz : 1 ≤ z.re) : ZFn z ≠ 0 := by
  by_cases hz1 : z = 1
  · subst hz1; rw [ZFn_one]; exact one_ne_zero
  · rw [ZFn_eq_mul_riemannZeta (by linarith) hz1]
    exact mul_ne_zero (sub_ne_zero.mpr hz1) (riemannZeta_ne_zero_of_one_le_re hz)

lemma ZFn_logDeriv_re_at_2t {η t : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 20) (ht : 1 / 250 ≤ |t|) :
    (-(deriv riemannZeta (⟨1 + η, 2 * t⟩ : ℂ) / riemannZeta (⟨1 + η, 2 * t⟩ : ℂ))).re ≤
      65 + 8 * Real.log (4000 * (|t| + 2) ^ 2 / η) := by
  set c' : ℂ := ⟨1 + η, 2 * t⟩ with hc'_def
  have hc'_re : 1 < c'.re := by simp [hc'_def]; linarith
  have hc'_ne1 : c' ≠ 1 := fun h => by have := congrArg Complex.re h; simp [hc'_def] at this; linarith
  have hrel : -(deriv riemannZeta c' / riemannZeta c') =
      1 / (c' - 1) - deriv ZFn c' / ZFn c' := by
    have hEv : ZFn =ᶠ[𝓝 c'] (fun z => (z - 1) * riemannZeta z) := by
      have hopen : IsOpen ({z : ℂ | 0 < z.re} \ {1}) :=
        (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
      filter_upwards [hopen.mem_nhds ⟨show (0 : ℝ) < c'.re by linarith, hc'_ne1⟩] with z hz
      exact ZFn_eq_mul_riemannZeta hz.1 hz.2
    have hd_prod : HasDerivAt (fun z => (z - 1) * riemannZeta z)
        (1 * riemannZeta c' + (c' - 1) * deriv riemannZeta c') c' :=
      ((hasDerivAt_id c').sub_const 1).mul (differentiableAt_riemannZeta hc'_ne1).hasDerivAt
    have hdZ : deriv ZFn c' = riemannZeta c' + (c' - 1) * deriv riemannZeta c' := by
      rw [hEv.deriv_eq, hd_prod.deriv, one_mul]
    have hZ_eq : ZFn c' = (c' - 1) * riemannZeta c' := ZFn_eq_mul_riemannZeta (by linarith) hc'_ne1
    have hze : riemannZeta c' ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hc'_re
    have hc1 : c' - 1 ≠ 0 := sub_ne_zero.mpr hc'_ne1
    rw [hdZ, hZ_eq]
    field_simp [hc1, hze]
    ring
  have hpole : (1 / (c' - 1)).re ≤ 65 := by
    have hre : (c' - 1).re = η := by simp [hc'_def]
    have him : (c' - 1).im = 2 * t := by simp [hc'_def]
    rw [one_div, Complex.inv_re, Complex.normSq_apply, hre, him]
    have hden : 4 * η * |t| ≤ η * η + 2 * t * (2 * t) := by
      have : 0 ≤ (η - 2 * |t|) ^ 2 := sq_nonneg _
      have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith
    have hden_pos : 0 < η * η + 2 * t * (2 * t) := by nlinarith [sq_nonneg t, hη]
    rw [div_le_iff₀ hden_pos]
    nlinarith [ht, hη, hden]
  have hZc'_norm : η / 250 ≤ ‖ZFn c'‖ := by
    rw [ZFn_eq_mul_riemannZeta (by linarith) hc'_ne1, norm_mul]
    have h1 : 1 / 125 ≤ ‖c' - 1‖ := by
      have h2 : |2 * t| ≤ ‖c' - 1‖ := by
        simpa [hc'_def] using Complex.abs_im_le_norm (c' - 1)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
      linarith
    have h2 : η / 2 ≤ ‖riemannZeta c'‖ := by
      have := norm_riemannZeta_ge hc'_re (by simp [hc'_def]; linarith)
      simpa [hc'_def] using this
    nlinarith
  have hZc'_ne : ZFn c' ≠ 0 := norm_pos_iff.mp (by linarith [show 0 < η / 250 by positivity])
  have hZ_an : AnalyticOnNhd ℂ ZFn (closedBall c' (1 / 2)) := by
    have hsub : closedBall c' (1 / 2) ⊆ {z : ℂ | 0 < z.re} := by
      intro z hz
      rw [mem_closedBall_iff_norm] at hz
      have hre : |(z - c').re| ≤ ‖z - c'‖ := Complex.abs_re_le_norm _
      simp only [sub_re, hc'_def, Set.mem_ofPred_eq] at hre ⊢
      linarith [neg_le_abs (z.re - (1 + η))]
    exact (ZFn_differentiableOn.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)).mono hsub
  have hM_gt : 1 < 4000 * (|t| + 2) ^ 2 / η := by
    rw [one_lt_div hη]
    nlinarith [abs_nonneg t]
  have hZ_bd : ∀ z ∈ closedBall c' (1 / 2), ‖ZFn z / ZFn c'‖ ≤ 4000 * (|t| + 2) ^ 2 / η := by
    intro z hz
    rw [mem_closedBall_iff_norm] at hz
    have hz_re : 1 / 2 ≤ z.re := by
      have hre : |(z - c').re| ≤ ‖z - c'‖ := Complex.abs_re_le_norm _
      simp only [sub_re, hc'_def] at hre
      linarith [neg_le_abs (z.re - (1 + η))]
    have hc'_norm : ‖c'‖ ≤ 1 + η + 2 * |t| := by
      have h1 : ‖c'‖ ≤ |c'.re| + |c'.im| := Complex.norm_le_abs_re_add_abs_im c'
      simp only [hc'_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      rw [abs_of_pos (by linarith)] at h1
      exact h1
    have hz_norm : ‖z‖ ≤ 2 * |t| + 2 := by
      calc ‖z‖ = ‖(z - c') + c'‖ := by ring_nf
        _ ≤ ‖z - c'‖ + ‖c'‖ := norm_add_le _ _
        _ ≤ 1 / 2 + (1 + η + 2 * |t|) := by linarith
        _ ≤ 2 * |t| + 2 := by linarith
    have hZ_up : ‖ZFn z‖ ≤ 16 * (|t| + 2) ^ 2 := by
      have h1 := norm_ZFn_le hz_re
      have : ‖z‖ + 1 ≤ 2 * (|t| + 2) := by linarith
      nlinarith [norm_nonneg z, abs_nonneg t]
    rw [norm_div]
    calc ‖ZFn z‖ / ‖ZFn c'‖ ≤ (16 * (|t| + 2) ^ 2) / (η / 250) :=
          div_le_div₀ (by positivity) hZ_up (by positivity) hZc'_norm
      _ = 4000 * (|t| + 2) ^ 2 / η := by field_simp [hη.ne']; ring
  have hZ_zeros : ∀ z ∈ ball c' (1 / 2), ZFn z = 0 → z.re ≤ c'.re := by
    intro z _ hz0
    by_contra hgt
    push Not at hgt
    exact ZFn_ne_zero_of_one_le_re (by linarith) hz0
  have hlandau := (LandauBC.landau_logDeriv_re_bound (by norm_num : (0 : ℝ) < 1 / 2) hM_gt
    hZ_an hZc'_ne hZ_bd hZ_zeros).1
  rw [hrel, sub_re]
  have h8 : 4 * Real.log (4000 * (|t| + 2) ^ 2 / η) / (1 / 2) =
      8 * Real.log (4000 * (|t| + 2) ^ 2 / η) := by ring
  linarith

lemma LFunction_zfr {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hB : ∀ n, ‖charPartialSum χ n‖ ≤ 2)
    (h1_re : (3 / 5 : ℝ) ≤ (DirichletCharacter.LFunction χ 1).re)
    (hχ_real : ∀ n : ℕ, (χ (n : ZMod N)).im = 0 ∧
      ((χ (n : ZMod N)).re = 0 ∨ (χ (n : ZMod N)).re = 1 ∨ (χ (n : ZMod N)).re = -1))
    {ρ : ℂ} (hρ_re : 1 - 1 / (3600 * Real.log (|ρ.im| + 100)) ≤ ρ.re) :
    DirichletCharacter.LFunction χ ρ ≠ 0 := by
  intro hzero
  have hβ_lt : ρ.re < 1 := by
    by_contra hge
    push Not at hge
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hge hzero
  set t := ρ.im with ht_def
  set L := Real.log (|t| + 100) with hL_def
  have hL_ge : (4.6 : ℝ) ≤ L := log_hundred_ge.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))
  have hL_pos : 0 < L := by linarith
  by_cases ht_small : |t| < 1 / 250
  · have hdist : ‖ρ - 1‖ ≤ 1 / 120 := by
      have h1 : ‖ρ - 1‖ ≤ |(ρ - 1).re| + |(ρ - 1).im| := Complex.norm_le_abs_re_add_abs_im _
      simp only [sub_re, one_re, sub_im, one_im, sub_zero] at h1
      have hre_abs : |ρ.re - 1| = 1 - ρ.re := by rw [abs_of_neg (by linarith)]; ring
      have hre_le : 1 - ρ.re ≤ 1 / (3600 * 4.6) := by
        have h2 : 1 / (3600 * L) ≤ 1 / (3600 * 4.6) :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      linarith
    have hge := norm_LFunction_near_one_ge χ hχ hB h1_re hdist
    rw [hzero, norm_zero] at hge
    linarith
  · push Not at ht_small
    set η : ℝ := 1 / (400 * L) with hη_def
    have hη_pos : 0 < η := by positivity
    have hη_le : η ≤ 1 / 20 := by
      rw [hη_def, one_div_le_one_div (by positivity) (by norm_num)]
      linarith
    set c : ℂ := ⟨1 + η, t⟩ with hc_def
    have hc_re : 1 < c.re := by simp [hc_def]; linarith
    have hc_norm : η / 2 ≤ ‖DirichletCharacter.LFunction χ c‖ := by
      have := norm_LFunction_inv_le χ hc_re (by simp [hc_def]; linarith)
      simpa [hc_def] using this
    have hfc : DirichletCharacter.LFunction χ c ≠ 0 :=
      norm_pos_iff.mp (by linarith [show 0 < η / 2 by positivity])
    have hM_gt : 1 < 12 * (|t| + 2) / η := by
      rw [one_lt_div hη_pos]; nlinarith [abs_nonneg t]
    have hf_an : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) (closedBall c (1 / 2)) :=
      ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)
    have hf_bd : ∀ z ∈ closedBall c (1 / 2),
        ‖DirichletCharacter.LFunction χ z / DirichletCharacter.LFunction χ c‖ ≤ 12 * (|t| + 2) / η := by
      intro z hz
      rw [mem_closedBall_iff_norm] at hz
      have hz_re : 1 / 2 ≤ z.re := by
        have hre : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
        simp only [sub_re, hc_def] at hre
        linarith [neg_le_abs (z.re - (1 + η))]
      have hc_n : ‖c‖ ≤ 1 + η + |t| := by
        have h1 : ‖c‖ ≤ |c.re| + |c.im| := Complex.norm_le_abs_re_add_abs_im c
        simp only [hc_def] at h1
        rw [abs_of_pos (by linarith)] at h1
        exact h1
      have hz_n : ‖z‖ ≤ |t| + 2 := by
        calc ‖z‖ = ‖(z - c) + c‖ := by ring_nf
          _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
          _ ≤ 1 / 2 + (1 + η + |t|) := by linarith
          _ ≤ |t| + 2 := by linarith
      have hup : ‖DirichletCharacter.LFunction χ z‖ ≤ 6 * (|t| + 2) := by
        have h1 := norm_LFunction_le_of_half_le_re χ hχ hB (by norm_num) hz_re
        nlinarith
      rw [norm_div]
      calc ‖DirichletCharacter.LFunction χ z‖ / ‖DirichletCharacter.LFunction χ c‖
          ≤ (6 * (|t| + 2)) / (η / 2) := div_le_div₀ (by positivity) hup (by positivity) hc_norm
        _ = 12 * (|t| + 2) / η := by field_simp [hη_pos.ne']; ring
    have hf_zeros : ∀ z ∈ ball c (1 / 2), DirichletCharacter.LFunction χ z = 0 → z.re ≤ c.re := by
      intro z _ hz0
      by_contra hgt; push Not at hgt
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by linarith) hz0
    have hρ_in : ρ ∈ ball c (1 / 2) := by
      rw [mem_ball_iff_norm]
      have h1 : ‖ρ - c‖ ≤ |(ρ - c).re| + |(ρ - c).im| := Complex.norm_le_abs_re_add_abs_im _
      simp only [sub_re, sub_im, hc_def, ht_def, sub_self, abs_zero, add_zero] at h1
      have hre_abs : |ρ.re - (1 + η)| = 1 + η - ρ.re := by rw [abs_of_neg (by linarith)]; ring
      have h2 : 1 - ρ.re ≤ 1 / (3600 * 4.6) := by
        have : 1 / (3600 * L) ≤ 1 / (3600 * 4.6) := one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      linarith
    have hlandau := (LandauBC.landau_logDeriv_re_bound (by norm_num : (0 : ℝ) < 1 / 2) hM_gt
      hf_an hfc hf_bd hf_zeros).2 ρ hρ_in hzero (by simp [hc_def, ht_def]) (by simp [hc_def]; linarith)
    simp only [hc_def] at hlandau
    have h341 := three_four_one_LFunction χ hχ_real (t := t) hη_pos
    have hzeta1 := neg_logDeriv_zeta_real_le hη_pos hη_le
    have hzeta2 := ZFn_logDeriv_re_at_2t hη_pos hη_le ht_small
    have hlogs := log_const_mul_le t
    have hdiv1 : 12 * (|t| + 2) / η = 12 * (|t| + 2) * (400 * L) := by
      rw [hη_def]; field_simp [hL_pos.ne']
    have hdiv2 : 4000 * (|t| + 2) ^ 2 / η = 4000 * (|t| + 2) ^ 2 * (400 * L) := by
      rw [hη_def]; field_simp [hL_pos.ne']
    rw [hdiv1] at hlandau
    rw [hdiv2] at hzeta2
    have hquad_le : (1 + η - ρ.re) / (1 / 2 : ℝ) ^ 2 ≤ 2 := by
      have h2 : 1 - ρ.re ≤ 1 / (3600 * 4.6) := by
        have : 1 / (3600 * L) ≤ 1 / (3600 * 4.6) := one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
      linarith
    have h8 : 4 * Real.log (12 * (|t| + 2) * (400 * L)) / (1 / 2) =
        8 * Real.log (12 * (|t| + 2) * (400 * L)) := by ring
    have hinv_eta : 1 / η = 400 * L := by rw [hη_def, one_div_one_div]
    have hpos_den : 0 < 1 + η - ρ.re := by linarith
    have hη9_eq : η / 9 = 1 / (3600 * L) := by rw [hη_def]; field_simp [hL_pos.ne']; ring
    have hstrict : 4 / (1 + η - ρ.re) < 3.6 / η := by
      have hL1 := hlogs.1
      have hL2 := hlogs.2
      rw [h8] at hlandau
      simp only [Complex.neg_re] at h341 hzeta1 hzeta2
      have hcomb : 0 ≤ 3 * (1 / η + 20) + 4 * (-(1 / (1 + η - ρ.re)) + 2 + 8 * (4 * L)) +
          (65 + 8 * (6.5 * L)) := by linarith
      have h133 : (133 : ℝ) < 30 * L := by linarith
      have h36 : 3.6 / η = 3.6 * (1 / η) := by ring
      have h4d : 4 / (1 + η - ρ.re) = 4 * (1 / (1 + η - ρ.re)) := by ring
      linarith [hinv_eta, h36, h4d]
    have hcross_lt : 4 * η < 3.6 * (1 + η - ρ.re) := by
      have := (div_lt_div_iff₀ hpos_den hη_pos).mp hstrict
      linarith
    linarith

private lemma log_const_mul_800_le (t : ℝ) :
    Real.log (4000 * (|t| + 2) ^ 2 * (800 * Real.log (|t| + 100))) ≤ 6.5 * Real.log (|t| + 100) := by
  set L := Real.log (|t| + 100) with hL_def
  have h100 : (100 : ℝ) ≤ |t| + 100 := by linarith [abs_nonneg t]
  have hL : (4.6 : ℝ) ≤ L := log_hundred_ge.trans (Real.log_le_log (by norm_num) h100)
  have hL_pos : 0 < L := by linarith
  have ht2_pos : 0 < |t| + 2 := by linarith [abs_nonneg t]
  have hlog_t2 : Real.log (|t| + 2) ≤ L := Real.log_le_log ht2_pos (by linarith)
  have hlog_L : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hL_pos]
  have h320 : Real.log 3200000 ≤ 3.5 * L := by
    have h2 : (3200000 : ℝ) ≤ (100 : ℝ) ^ (7 / 2 : ℝ) := by
      have : ((100 : ℝ) ^ (7 / 2 : ℝ)) = 100 ^ 3 * 10 := by
        rw [show (7 / 2 : ℝ) = (3 : ℕ) + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
            Real.rpow_natCast, ← Real.sqrt_eq_rpow]
        have : Real.sqrt 100 = 10 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [this]
      rw [this]; norm_num
    have h3 : Real.log 3200000 ≤ Real.log ((100 : ℝ) ^ (7 / 2 : ℝ)) := Real.log_le_log (by norm_num) h2
    rw [Real.log_rpow (by norm_num)] at h3
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 100) h100]
  rw [show 4000 * (|t| + 2) ^ 2 * (800 * L) = 3200000 * ((|t| + 2) ^ 2 * L) by ring,
      Real.log_mul (by norm_num) (mul_pos (sq_pos_of_pos ht2_pos) hL_pos).ne',
      Real.log_mul (sq_pos_of_pos ht2_pos).ne' hL_pos.ne', Real.log_pow]
  push_cast
  linarith

lemma ZFn_zfr {ρ : ℂ} (hρ_re : 1 - 1 / (7200 * Real.log (|ρ.im| + 100)) ≤ ρ.re) :
    ZFn ρ ≠ 0 := by
  intro hzero
  have hβ_lt : ρ.re < 1 := by
    by_contra hge; push Not at hge
    exact ZFn_ne_zero_of_one_le_re hge hzero
  set t := ρ.im with ht_def
  set L := Real.log (|t| + 100) with hL_def
  have hL_ge : (4.6 : ℝ) ≤ L := log_hundred_ge.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))
  have hL_pos : 0 < L := by linarith
  by_cases ht_small : |t| < 1 / 250
  · have hdist : ‖ρ - 1‖ ≤ 1 / 10 := by
      have h1 : ‖ρ - 1‖ ≤ |(ρ - 1).re| + |(ρ - 1).im| := Complex.norm_le_abs_re_add_abs_im _
      simp only [sub_re, one_re, sub_im, one_im, sub_zero] at h1
      have hre_abs : |ρ.re - 1| = 1 - ρ.re := by rw [abs_of_neg (by linarith)]; ring
      have hre_le : 1 - ρ.re ≤ 1 / (7200 * 4.6) := by
        have h2 : 1 / (7200 * L) ≤ 1 / (7200 * 4.6) := one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      linarith
    have hge := norm_ZFn_near_one_ge hdist
    rw [hzero, norm_zero] at hge
    linarith
  · push Not at ht_small
    set η : ℝ := 1 / (800 * L) with hη_def
    have hη_pos : 0 < η := by positivity
    have hη_le : η ≤ 1 / 20 := by
      rw [hη_def, one_div_le_one_div (by positivity) (by norm_num)]; linarith
    set c : ℂ := ⟨1 + η, t⟩ with hc_def
    have hc_re : 1 < c.re := by simp [hc_def]; linarith
    have hc_ne1 : c ≠ 1 := fun h => by have := congrArg Complex.re h; simp [hc_def] at this; linarith
    have hZc_norm : η / 500 ≤ ‖ZFn c‖ := by
      rw [ZFn_eq_mul_riemannZeta (by linarith) hc_ne1, norm_mul]
      have h1 : 1 / 250 ≤ ‖c - 1‖ := by
        have h2 : |t| ≤ ‖c - 1‖ := by simpa [hc_def] using Complex.abs_im_le_norm (c - 1)
        linarith
      have h2 : η / 2 ≤ ‖riemannZeta c‖ := by
        have := norm_riemannZeta_ge hc_re (by simp [hc_def]; linarith)
        simpa [hc_def] using this
      nlinarith
    have hZc_ne : ZFn c ≠ 0 := norm_pos_iff.mp (by linarith [show 0 < η / 500 by positivity])
    have hZ_an : AnalyticOnNhd ℂ ZFn (closedBall c (1 / 2)) := by
      have hsub : closedBall c (1 / 2) ⊆ {z : ℂ | 0 < z.re} := by
        intro z hz
        rw [mem_closedBall_iff_norm] at hz
        have hre : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
        simp only [sub_re, hc_def, Set.mem_ofPred_eq] at hre ⊢
        linarith [neg_le_abs (z.re - (1 + η))]
      exact (ZFn_differentiableOn.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)).mono hsub
    have hM_gt : 1 < 4000 * (|t| + 2) ^ 2 / η := by
      rw [one_lt_div hη_pos]; nlinarith [abs_nonneg t]
    have hZ_bd : ∀ z ∈ closedBall c (1 / 2), ‖ZFn z / ZFn c‖ ≤ 4000 * (|t| + 2) ^ 2 / η := by
      intro z hz
      rw [mem_closedBall_iff_norm] at hz
      have hz_re : 1 / 2 ≤ z.re := by
        have hre : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
        simp only [sub_re, hc_def] at hre
        linarith [neg_le_abs (z.re - (1 + η))]
      have hc_n : ‖c‖ ≤ 1 + η + |t| := by
        have h1 : ‖c‖ ≤ |c.re| + |c.im| := Complex.norm_le_abs_re_add_abs_im c
        simp only [hc_def] at h1; rw [abs_of_pos (by linarith)] at h1; exact h1
      have hz_n : ‖z‖ ≤ |t| + 1.6 := by
        calc ‖z‖ = ‖(z - c) + c‖ := by ring_nf
          _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
          _ ≤ 1 / 2 + (1 + η + |t|) := by linarith
          _ ≤ |t| + 1.6 := by linarith
      have hZ_up : ‖ZFn z‖ ≤ 8 * (|t| + 2) ^ 2 := by
        have h1 := norm_ZFn_le hz_re
        have : ‖z‖ + 1 ≤ |t| + 2.6 := by linarith
        have : (|t| + 2.6) ^ 2 ≤ 2 * (|t| + 2) ^ 2 := by nlinarith [abs_nonneg t]
        nlinarith [norm_nonneg z]
      rw [norm_div]
      calc ‖ZFn z‖ / ‖ZFn c‖ ≤ (8 * (|t| + 2) ^ 2) / (η / 500) :=
            div_le_div₀ (by positivity) hZ_up (by positivity) hZc_norm
        _ = 4000 * (|t| + 2) ^ 2 / η := by field_simp [hη_pos.ne']; ring
    have hZ_zeros : ∀ z ∈ ball c (1 / 2), ZFn z = 0 → z.re ≤ c.re := by
      intro z _ hz0; by_contra hgt; push Not at hgt; exact ZFn_ne_zero_of_one_le_re (by linarith) hz0
    have hρ_in : ρ ∈ ball c (1 / 2) := by
      rw [mem_ball_iff_norm]
      have h1 : ‖ρ - c‖ ≤ |(ρ - c).re| + |(ρ - c).im| := Complex.norm_le_abs_re_add_abs_im _
      simp only [sub_re, sub_im, hc_def, ht_def, sub_self, abs_zero, add_zero] at h1
      have hre_abs : |ρ.re - (1 + η)| = 1 + η - ρ.re := by rw [abs_of_neg (by linarith)]; ring
      have h2 : 1 - ρ.re ≤ 1 / (7200 * 4.6) := by
        have : 1 / (7200 * L) ≤ 1 / (7200 * 4.6) := one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      linarith
    have hlandau := (LandauBC.landau_logDeriv_re_bound (by norm_num : (0 : ℝ) < 1 / 2) hM_gt
      hZ_an hZc_ne hZ_bd hZ_zeros).2 ρ hρ_in hzero (by simp [hc_def, ht_def]) (by simp [hc_def]; linarith)
    simp only [hc_def] at hlandau
    have hrel_c : -(deriv riemannZeta c / riemannZeta c) = 1 / (c - 1) - deriv ZFn c / ZFn c := by
      have hEv : ZFn =ᶠ[𝓝 c] (fun z => (z - 1) * riemannZeta z) := by
        have hopen : IsOpen ({z : ℂ | 0 < z.re} \ {1}) :=
          (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
        filter_upwards [hopen.mem_nhds ⟨show (0 : ℝ) < c.re by linarith, hc_ne1⟩] with z hz
        exact ZFn_eq_mul_riemannZeta hz.1 hz.2
      have hd_prod : HasDerivAt (fun z => (z - 1) * riemannZeta z)
          (1 * riemannZeta c + (c - 1) * deriv riemannZeta c) c :=
        ((hasDerivAt_id c).sub_const 1).mul (differentiableAt_riemannZeta hc_ne1).hasDerivAt
      have hdZ : deriv ZFn c = riemannZeta c + (c - 1) * deriv riemannZeta c := by
        rw [hEv.deriv_eq, hd_prod.deriv, one_mul]
      have hZ_eq : ZFn c = (c - 1) * riemannZeta c := ZFn_eq_mul_riemannZeta (by linarith) hc_ne1
      have hze : riemannZeta c ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hc_re
      have hc1 : c - 1 ≠ 0 := sub_ne_zero.mpr hc_ne1
      rw [hdZ, hZ_eq]; field_simp [hc1, hze]; ring
    have hpole_c : (1 / (c - 1)).re ≤ 20 := by
      have hre : (c - 1).re = η := by simp [hc_def]
      have him : (c - 1).im = t := by simp [hc_def]
      rw [one_div, Complex.inv_re, Complex.normSq_apply, hre, him]
      have hden_pos : 0 < η * η + t * t := by nlinarith [sq_nonneg t, hη_pos]
      have ht_sq : (1 / 250 : ℝ) ^ 2 ≤ t * t := by have := sq_abs t; nlinarith [ht_small]
      have hη_bd : η ≤ 1 / (800 * 4.6) := by
        rw [hη_def]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      rw [div_le_iff₀ hden_pos]
      nlinarith [ht_sq, hη_bd, sq_nonneg η]
    have h341 := three_four_one_zeta (t := t) hη_pos
    have hzeta1 := neg_logDeriv_zeta_real_le hη_pos hη_le
    have hzeta2 := ZFn_logDeriv_re_at_2t hη_pos hη_le ht_small
    have hlog_bd := log_const_mul_800_le t
    have hdiv_eq : 4000 * (|t| + 2) ^ 2 / η = 4000 * (|t| + 2) ^ 2 * (800 * L) := by
      rw [hη_def]; field_simp [hL_pos.ne']
    rw [hdiv_eq] at hlandau hzeta2
    have hquad_le : (1 + η - ρ.re) / (1 / 2 : ℝ) ^ 2 ≤ 2 := by
      have h2 : 1 - ρ.re ≤ 1 / (7200 * 4.6) := by
        have : 1 / (7200 * L) ≤ 1 / (7200 * 4.6) := one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
      linarith
    have h8 : 4 * Real.log (4000 * (|t| + 2) ^ 2 * (800 * L)) / (1 / 2) =
        8 * Real.log (4000 * (|t| + 2) ^ 2 * (800 * L)) := by ring
    rw [h8] at hlandau
    have hmid : (-(deriv riemannZeta (⟨1 + η, t⟩ : ℂ) / riemannZeta (⟨1 + η, t⟩ : ℂ))).re ≤
        20 - 1 / (1 + η - ρ.re) + 2 + 8 * (6.5 * L) := by
      have hre_rel : (-(deriv riemannZeta c / riemannZeta c)).re =
          (1 / (c - 1)).re - (deriv ZFn c / ZFn c).re := by rw [hrel_c, sub_re]
      change (-(deriv riemannZeta c / riemannZeta c)).re ≤ _
      rw [hre_rel]
      linarith
    have hinv_eta : 1 / η = 800 * L := by rw [hη_def, one_div_one_div]
    have hstrict : 4 / (1 + η - ρ.re) < 3.6 / η := by
      have hcomb : 0 ≤ 3 * (1 / η + 20) + 4 * (20 - 1 / (1 + η - ρ.re) + 2 + 8 * (6.5 * L)) +
          (65 + 8 * (6.5 * L)) := by linarith
      have h213 : (213 : ℝ) < 50 * L := by linarith
      have h36 : 3.6 / η = 3.6 * (1 / η) := by ring
      have h4d : 4 / (1 + η - ρ.re) = 4 * (1 / (1 + η - ρ.re)) := by ring
      linarith [hinv_eta, h36, h4d]
    have hpos_den : 0 < 1 + η - ρ.re := by linarith
    have hcross_lt : 4 * η < 3.6 * (1 + η - ρ.re) := by
      have := (div_lt_div_iff₀ hpos_den hη_pos).mp hstrict
      linarith
    have hη9_eq : η / 9 = 1 / (7200 * L) := by rw [hη_def]; field_simp [hL_pos.ne']; ring
    linarith

/- ### 10. Explicit `|L'/L|` and `|Z'/Z|` bounds on `1 - 1 / (240000 * log(|t| + 100)) ≤ σ ≤ 2` -/

lemma norm_neg_logDeriv_zeta_le_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    ‖deriv riemannZeta s / riemannZeta s‖ ≤ 1 / (s.re - 1) + 40 := by
  rw [← norm_neg, neg_logDeriv_zeta_eq_LSeries hs]
  have hsum_s : LSeriesSummable (fun n : ℕ => ((Λ n : ℝ) : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hσ_gt : 1 < ((s.re : ℝ) : ℂ).re := by simpa using hs
  have hsum_r : LSeriesSummable (fun n : ℕ => ((Λ n : ℝ) : ℂ)) ((s.re : ℝ) : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hσ_gt
  have hle_real : ‖LSeries (fun n : ℕ => ((Λ n : ℝ) : ℂ)) s‖ ≤
      (LSeries (fun n : ℕ => ((Λ n : ℝ) : ℂ)) ((s.re : ℝ) : ℂ)).re := by
    unfold LSeries
    rw [Complex.re_tsum hsum_r]
    calc ‖∑' n : ℕ, LSeries.term (fun n : ℕ => ((Λ n : ℝ) : ℂ)) s n‖
        ≤ ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => ((Λ n : ℝ) : ℂ)) s n‖ := norm_tsum_le_tsum_norm hsum_s.norm
      _ ≤ ∑' n : ℕ, (LSeries.term (fun n : ℕ => ((Λ n : ℝ) : ℂ)) ((s.re : ℝ) : ℂ) n).re := by
          refine hsum_s.norm.tsum_le_tsum (fun n => ?_) (Complex.reCLM.summable hsum_r)
          by_cases hn : n = 0
          · subst hn; simp [LSeries.term]
          · simp only [LSeries.term, if_neg hn, norm_div]
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
            have hnum : ‖((Λ n : ℝ) : ℂ)‖ = Λ n := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            have hden : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
              rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, norm_ofReal_cpow_eq_rpow hn_pos]
            have hr_eq : (((Λ n : ℝ) : ℂ) / (n : ℂ) ^ ((s.re : ℝ) : ℂ)).re =
                Λ n / (n : ℝ) ^ s.re := by
              change (((Λ n : ℝ) : ℂ) / ((n : ℝ) : ℂ) ^ ((s.re : ℝ) : ℂ)).re = _
              rw [← Complex.ofReal_cpow hn_pos.le, ← Complex.ofReal_div, Complex.ofReal_re]
            rw [hnum, hden, hr_eq]
  rw [← neg_logDeriv_zeta_eq_LSeries hσ_gt] at hle_real
  by_cases hsmall : s.re - 1 ≤ 1 / 20
  · have h1 := neg_logDeriv_zeta_real_le (η := s.re - 1) (by linarith) hsmall
    rw [show 1 + (s.re - 1) = s.re by ring] at h1
    linarith
  · push Not at hsmall
    have hmono : (-(deriv riemannZeta ((s.re : ℝ) : ℂ) / riemannZeta ((s.re : ℝ) : ℂ))).re ≤
        (-(deriv riemannZeta (((1 + 1 / 20 : ℝ) : ℂ)) / riemannZeta (((1 + 1 / 20 : ℝ) : ℂ)))).re := by
      have hgt2 : 1 < (((1 + 1 / 20 : ℝ) : ℂ)).re := by norm_num
      rw [neg_logDeriv_zeta_eq_LSeries hσ_gt, neg_logDeriv_zeta_eq_LSeries hgt2]
      unfold LSeries
      have hsum2 := ArithmeticFunction.LSeriesSummable_vonMangoldt hgt2
      rw [Complex.re_tsum hsum_r, Complex.re_tsum hsum2]
      refine (Complex.reCLM.summable hsum_r).tsum_le_tsum (fun n => ?_) (Complex.reCLM.summable hsum2)
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · simp only [LSeries.term, if_neg hn]
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have h1n : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
        have hre : ∀ σ : ℝ, (((Λ n : ℝ) : ℂ) / ((n : ℝ) : ℂ) ^ (σ : ℂ)).re = Λ n / (n : ℝ) ^ σ := fun σ => by
          rw [← Complex.ofReal_cpow hn_pos.le, ← Complex.ofReal_div, Complex.ofReal_re]
        change (((Λ n : ℝ) : ℂ) / ((n : ℝ) : ℂ) ^ ((s.re : ℝ) : ℂ)).re ≤
          (((Λ n : ℝ) : ℂ) / ((n : ℝ) : ℂ) ^ ((1 + 1 / 20 : ℝ) : ℂ)).re
        rw [hre, hre]
        exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
          (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_le_rpow_of_exponent_le h1n (by linarith))
    have h40 := neg_logDeriv_zeta_real_le (by norm_num : (0 : ℝ) < 1 / 20) le_rfl
    have hpos : 0 ≤ 1 / (s.re - 1) := by positivity
    linarith

lemma norm_neg_logDeriv_LFunction_le_of_one_lt {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
      1 / (s.re - 1) + 40 := by
  rw [← norm_neg, neg_logDeriv_LFunction_eq_LSeries χ hs]
  have hsum_s : LSeriesSummable ((fun n : ℕ => (χ (n : ZMod N) : ℂ)) * (fun n : ℕ => ((Λ n : ℝ) : ℂ))) s :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  have hσ_gt : 1 < ((s.re : ℝ) : ℂ).re := by simpa using hs
  have hsum_r : LSeriesSummable (fun n : ℕ => ((Λ n : ℝ) : ℂ)) ((s.re : ℝ) : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hσ_gt
  have hle : ‖LSeries ((fun n : ℕ => (χ (n : ZMod N) : ℂ)) * (fun n : ℕ => ((Λ n : ℝ) : ℂ))) s‖ ≤
      ‖LSeries (fun n : ℕ => ((Λ n : ℝ) : ℂ)) ((s.re : ℝ) : ℂ)‖ := by
    refine (?_ : ‖LSeries ((fun n : ℕ => (χ (n : ZMod N) : ℂ)) * (fun n : ℕ => ((Λ n : ℝ) : ℂ))) s‖ ≤
        (LSeries (fun n : ℕ => ((Λ n : ℝ) : ℂ)) ((s.re : ℝ) : ℂ)).re).trans (Complex.re_le_norm _)
    unfold LSeries
    rw [Complex.re_tsum hsum_r]
    calc ‖∑' n : ℕ, LSeries.term ((fun n : ℕ => (χ (n : ZMod N) : ℂ)) * (fun n : ℕ => ((Λ n : ℝ) : ℂ))) s n‖
        ≤ ∑' n : ℕ, ‖LSeries.term ((fun n : ℕ => (χ (n : ZMod N) : ℂ)) * (fun n : ℕ => ((Λ n : ℝ) : ℂ))) s n‖ :=
          norm_tsum_le_tsum_norm hsum_s.norm
      _ ≤ ∑' n : ℕ, (LSeries.term (fun n : ℕ => ((Λ n : ℝ) : ℂ)) ((s.re : ℝ) : ℂ) n).re := by
          refine hsum_s.norm.tsum_le_tsum (fun n => ?_) (Complex.reCLM.summable hsum_r)
          by_cases hn : n = 0
          · subst hn; simp [LSeries.term]
          · simp only [LSeries.term, if_neg hn, norm_div, Pi.mul_apply, norm_mul]
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
            have h1 : ‖(χ (n : ZMod N) : ℂ)‖ ≤ 1 := by simpa [hn] using χ.norm_le_one (n : ZMod N)
            have hnum : ‖((Λ n : ℝ) : ℂ)‖ = Λ n := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            have hden : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
              rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, norm_ofReal_cpow_eq_rpow hn_pos]
            have hr_eq : (((Λ n : ℝ) : ℂ) / (n : ℂ) ^ ((s.re : ℝ) : ℂ)).re =
                Λ n / (n : ℝ) ^ s.re := by
              change (((Λ n : ℝ) : ℂ) / ((n : ℝ) : ℂ) ^ ((s.re : ℝ) : ℂ)).re = _
              rw [← Complex.ofReal_cpow hn_pos.le, ← Complex.ofReal_div, Complex.ofReal_re]
            rw [hnum, hden, hr_eq]
            exact div_le_div_of_nonneg_right
              (by nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]) (Real.rpow_nonneg hn_pos.le _)
  rw [← neg_logDeriv_zeta_eq_LSeries hσ_gt, norm_neg] at hle
  have hbd := norm_neg_logDeriv_zeta_le_of_one_lt hσ_gt
  simpa using hle.trans hbd

private lemma log_shift_one_le (t : ℝ) :
    Real.log (|t| + 101) ≤ 1.1 * Real.log (|t| + 100) := by
  have h100 : (100 : ℝ) ≤ |t| + 100 := by linarith [abs_nonneg t]
  have hL : (4.6 : ℝ) ≤ Real.log (|t| + 100) := log_hundred_ge.trans (Real.log_le_log (by norm_num) h100)
  have hle : |t| + 101 ≤ (|t| + 100) * 1.01 := by linarith
  have h1 : Real.log (|t| + 101) ≤ Real.log ((|t| + 100) * 1.01) :=
    Real.log_le_log (by linarith) hle
  rw [Real.log_mul (by linarith) (by norm_num)] at h1
  have h2 : Real.log (1.01 : ℝ) ≤ 0.01 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.01)]
  linarith

lemma LFunction_logDeriv_bound {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hB : ∀ n, ‖charPartialSum χ n‖ ≤ 2)
    (h1_re : (3 / 5 : ℝ) ≤ (DirichletCharacter.LFunction χ 1).re)
    (hχ_real : ∀ n : ℕ, (χ (n : ZMod N)).im = 0 ∧
      ((χ (n : ZMod N)).re = 0 ∨ (χ (n : ZMod N)).re = 1 ∨ (χ (n : ZMod N)).re = -1))
    {s : ℂ} (hs_lo : 1 - 1 / (240000 * Real.log (|s.im| + 100)) ≤ s.re) (hs_hi : s.re ≤ 2) :
    DirichletCharacter.LFunction χ s ≠ 0 ∧
    ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
      10 ^ 6 * (Real.log (|s.im| + 100)) ^ 2 := by
  set t := s.im with ht_def
  set L := Real.log (|t| + 100) with hL_def
  have hL_ge : (4.6 : ℝ) ≤ L := log_hundred_ge.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))
  have hL_pos : 0 < L := by linarith
  have hne : DirichletCharacter.LFunction χ s ≠ 0 := by
    apply LFunction_zfr χ hχ hB h1_re hχ_real
    have h1 : 1 / (240000 * L) ≤ 1 / (3600 * L) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  refine ⟨hne, ?_⟩
  set δ : ℝ := 1 / (60000 * L) with hδ_def
  have hδ_pos : 0 < δ := by positivity
  by_cases hright : 1 + 2 * δ ≤ s.re
  · have hbd := norm_neg_logDeriv_LFunction_le_of_one_lt χ (by linarith : 1 < s.re)
    have hinv : 1 / (s.re - 1) ≤ 1 / (2 * δ) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2δ : 1 / (2 * δ) = 30000 * L := by rw [hδ_def]; field_simp [hL_pos.ne']; ring
    nlinarith
  · push Not at hright
    set c : ℂ := ⟨1 + δ, t⟩ with hc_def
    set R : ℝ := 6 * δ with hR_def
    have hR_pos : 0 < R := by positivity
    have hR_lt1 : R < 1 / 2 := by
      rw [hR_def, hδ_def]
      have : 6 * (1 / (60000 * L)) = 1 / (10000 * L) := by field_simp [hL_pos.ne']; ring
      rw [this, div_lt_iff₀ (by positivity)]
      linarith
    have hball_ne : ∀ z ∈ ball c R, DirichletCharacter.LFunction χ z ≠ 0 := by
      intro z hz
      rw [mem_ball_iff_norm] at hz
      have hre : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
      have him : |(z - c).im| ≤ ‖z - c‖ := Complex.abs_im_le_norm _
      simp only [sub_re, sub_im, hc_def] at hre him
      have hz_re : 1 - 5 * δ < z.re := by linarith [neg_le_abs (z.re - (1 + δ))]
      have hz_im : |z.im| ≤ |t| + 1 := by
        have : |z.im| - |t| ≤ |z.im - t| := abs_sub_abs_le_abs_sub z.im t
        linarith
      have hLz : Real.log (|z.im| + 100) ≤ 1.1 * L := by
        exact (Real.log_le_log (by linarith [abs_nonneg z.im]) (by linarith)).trans (log_shift_one_le t)
      have h5δ : 5 * δ = 1 / (12000 * L) := by rw [hδ_def]; field_simp [hL_pos.ne']; ring
      have hcmp : 1 / (12000 * L) ≤ 1 / (3600 * Real.log (|z.im| + 100)) := by
        have hLz_pos : 0 < Real.log (|z.im| + 100) := by
          linarith [log_hundred_ge.trans (Real.log_le_log (by norm_num : (0 : ℝ) < 100)
            (show (100 : ℝ) ≤ |z.im| + 100 by linarith [abs_nonneg z.im]))]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      exact LFunction_zfr χ hχ hB h1_re hχ_real (by linarith)
    set M : ℝ := (|t| + 100) ^ 5 with hM_def
    have hM_gt : 1 < M := by
      have : (1 : ℝ) < |t| + 100 := by linarith [abs_nonneg t]
      exact one_lt_pow₀ this (by decide)
    have hball_bd : ∀ z ∈ ball c R,
        ‖DirichletCharacter.LFunction χ z / DirichletCharacter.LFunction χ c‖ ≤ M := by
      intro z hz
      rw [mem_ball_iff_norm] at hz
      have hre : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
      simp only [sub_re, hc_def] at hre
      have hz_re : 1 / 2 ≤ z.re := by linarith [neg_le_abs (z.re - (1 + δ))]
      have hc_n : ‖c‖ ≤ |t| + 2 := by
        have h1 : ‖c‖ ≤ |c.re| + |c.im| := Complex.norm_le_abs_re_add_abs_im c
        simp only [hc_def] at h1; rw [abs_of_pos (by linarith)] at h1; linarith
      have hz_n : ‖z‖ ≤ |t| + 3 := by
        calc ‖z‖ = ‖(z - c) + c‖ := by ring_nf
          _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
          _ ≤ R + (|t| + 2) := by linarith
          _ ≤ |t| + 3 := by linarith
      have hup : ‖DirichletCharacter.LFunction χ z‖ ≤ 6 * (|t| + 3) := by
        have h1 := norm_LFunction_le_of_half_le_re χ hχ hB (by norm_num) hz_re
        nlinarith
      have hlo : δ / 2 ≤ ‖DirichletCharacter.LFunction χ c‖ := by
        have h1 := norm_LFunction_inv_le χ (s := c) (by simp [hc_def]; linarith) (by simp [hc_def]; linarith)
        simpa [hc_def] using h1
      rw [norm_div]
      calc ‖DirichletCharacter.LFunction χ z‖ / ‖DirichletCharacter.LFunction χ c‖
          ≤ (6 * (|t| + 3)) / (δ / 2) := div_le_div₀ (by positivity) hup (by positivity) hlo
        _ = 720000 * (|t| + 3) * L := by rw [hδ_def]; field_simp [hL_pos.ne']; ring
        _ ≤ (|t| + 100) ^ 3 * (|t| + 100) * (|t| + 100) := by
            have h1 : (720000 : ℝ) ≤ (|t| + 100) ^ 3 := by
              have : (100 : ℝ) ^ 3 ≤ (|t| + 100) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith [abs_nonneg t]) 3
              linarith [show (720000 : ℝ) ≤ 100 ^ 3 by norm_num]
            have h2 : |t| + 3 ≤ |t| + 100 := by linarith
            have h3 : L ≤ |t| + 100 := by linarith [Real.log_le_sub_one_of_pos (show 0 < |t| + 100 by linarith [abs_nonneg t])]
            have hnn1 : 0 ≤ |t| + 3 := by linarith [abs_nonneg t]
            have hnn2 : 0 ≤ (|t| + 100) ^ 3 := by positivity
            exact mul_le_mul (mul_le_mul h1 h2 hnn1 hnn2) h3 hL_pos.le (by positivity)
        _ = M := by rw [hM_def]; ring
    have hs_in : s ∈ ball c (R / 4) := by
      rw [mem_ball_iff_norm]
      have h1 : ‖s - c‖ ≤ |(s - c).re| + |(s - c).im| := Complex.norm_le_abs_re_add_abs_im _
      simp only [sub_re, sub_im, hc_def, ht_def, sub_self, abs_zero, add_zero] at h1
      have hδ4 : 1 / (240000 * L) = δ / 4 := by rw [hδ_def]; field_simp [hL_pos.ne']; ring
      have habs : |s.re - (1 + δ)| ≤ 5 / 4 * δ := by
        rw [abs_le]; constructor <;> linarith
      linarith
    have hbc := LandauBC.borel_logDeriv_ball_bound hR_pos hM_gt
      (DirichletCharacter.differentiable_LFunction hχ).differentiableOn hball_ne hball_bd s hs_in
    have hlogM : Real.log M = 5 * L := by rw [hM_def, Real.log_pow]; push_cast; rfl
    rw [hlogM, hR_def, hδ_def] at hbc
    have hval : 8 * (5 * L) / (6 * (1 / (60000 * L))) = 400000 * L ^ 2 := by
      field_simp [hL_pos.ne']; ring
    rw [hval] at hbc
    nlinarith

lemma ZFn_logDeriv_bound {s : ℂ}
    (hs_lo : 1 - 1 / (240000 * Real.log (|s.im| + 100)) ≤ s.re) (hs_hi : s.re ≤ 2) :
    ZFn s ≠ 0 ∧ ‖deriv ZFn s / ZFn s‖ ≤ 10 ^ 6 * (Real.log (|s.im| + 100)) ^ 2 := by
  set t := s.im with ht_def
  set L := Real.log (|t| + 100) with hL_def
  have hL_ge : (4.6 : ℝ) ≤ L := log_hundred_ge.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))
  have hL_pos : 0 < L := by linarith
  have hne : ZFn s ≠ 0 := by
    apply ZFn_zfr
    have h1 : 1 / (240000 * L) ≤ 1 / (7200 * L) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  refine ⟨hne, ?_⟩
  set δ : ℝ := 1 / (60000 * L) with hδ_def
  have hδ_pos : 0 < δ := by positivity
  by_cases hright : 1 + 2 * δ ≤ s.re
  · have hs_re : 1 < s.re := by linarith
    have hs1 : s ≠ 1 := fun h => by subst h; simp at hs_re
    have hrel : deriv ZFn s / ZFn s = 1 / (s - 1) + deriv riemannZeta s / riemannZeta s := by
      have hEv : ZFn =ᶠ[𝓝 s] (fun z => (z - 1) * riemannZeta z) := by
        have hopen : IsOpen ({z : ℂ | 0 < z.re} \ {1}) :=
          (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
        filter_upwards [hopen.mem_nhds ⟨show (0 : ℝ) < s.re by linarith, hs1⟩] with z hz
        exact ZFn_eq_mul_riemannZeta hz.1 hz.2
      have hd_prod : HasDerivAt (fun z => (z - 1) * riemannZeta z)
          (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) s :=
        ((hasDerivAt_id s).sub_const 1).mul (differentiableAt_riemannZeta hs1).hasDerivAt
      have hdZ : deriv ZFn s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
        rw [hEv.deriv_eq, hd_prod.deriv, one_mul]
      have hZ_eq : ZFn s = (s - 1) * riemannZeta s := ZFn_eq_mul_riemannZeta (by linarith) hs1
      have hze : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs_re
      have hs1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      rw [hdZ, hZ_eq]; field_simp [hs1_ne, hze]
    rw [hrel]
    have h1 : ‖1 / (s - 1)‖ ≤ 1 / (s.re - 1) := by
      rw [one_div, norm_inv, one_div]
      have hre : s.re - 1 ≤ ‖s - 1‖ := by
        have := Complex.re_le_norm (s - 1); simpa using this
      exact inv_anti₀ (by linarith) hre
    have h2 := norm_neg_logDeriv_zeta_le_of_one_lt hs_re
    have hinv : 1 / (s.re - 1) ≤ 1 / (2 * δ) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2δ : 1 / (2 * δ) = 30000 * L := by rw [hδ_def]; field_simp [hL_pos.ne']; ring
    have htri := norm_add_le (1 / (s - 1)) (deriv riemannZeta s / riemannZeta s)
    nlinarith
  · push Not at hright
    set c : ℂ := ⟨1 + δ, t⟩ with hc_def
    set R : ℝ := 6 * δ with hR_def
    have hR_pos : 0 < R := by positivity
    have hR_lt1 : R < 1 / 2 := by
      rw [hR_def, hδ_def]
      have : 6 * (1 / (60000 * L)) = 1 / (10000 * L) := by field_simp [hL_pos.ne']; ring
      rw [this, div_lt_iff₀ (by positivity)]; linarith
    have hball_sub : ball c R ⊆ {z : ℂ | 0 < z.re} := by
      intro z hz
      rw [mem_ball_iff_norm] at hz
      have hre : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
      simp only [sub_re, hc_def, Set.mem_ofPred_eq] at hre ⊢
      linarith [neg_le_abs (z.re - (1 + δ))]
    have hball_ne : ∀ z ∈ ball c R, ZFn z ≠ 0 := by
      intro z hz
      rw [mem_ball_iff_norm] at hz
      have hre : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
      have him : |(z - c).im| ≤ ‖z - c‖ := Complex.abs_im_le_norm _
      simp only [sub_re, sub_im, hc_def] at hre him
      have hz_re : 1 - 5 * δ < z.re := by linarith [neg_le_abs (z.re - (1 + δ))]
      have hz_im : |z.im| ≤ |t| + 1 := by
        have : |z.im| - |t| ≤ |z.im - t| := abs_sub_abs_le_abs_sub z.im t
        linarith
      have hLz : Real.log (|z.im| + 100) ≤ 1.1 * L :=
        (Real.log_le_log (by linarith [abs_nonneg z.im]) (by linarith)).trans (log_shift_one_le t)
      have h5δ : 5 * δ = 1 / (12000 * L) := by rw [hδ_def]; field_simp [hL_pos.ne']; ring
      have hcmp : 1 / (12000 * L) ≤ 1 / (7200 * Real.log (|z.im| + 100)) := by
        have hLz_pos : 0 < Real.log (|z.im| + 100) := by
          linarith [log_hundred_ge.trans (Real.log_le_log (by norm_num : (0 : ℝ) < 100)
            (show (100 : ℝ) ≤ |z.im| + 100 by linarith [abs_nonneg z.im]))]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      exact ZFn_zfr (by linarith)
    set M : ℝ := (|t| + 100) ^ 8 with hM_def
    have hM_gt : 1 < M := one_lt_pow₀ (by linarith [abs_nonneg t]) (by decide)
    have hball_bd : ∀ z ∈ ball c R, ‖ZFn z / ZFn c‖ ≤ M := by
      intro z hz
      rw [mem_ball_iff_norm] at hz
      have hre : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
      simp only [sub_re, hc_def] at hre
      have hz_re : 1 / 2 ≤ z.re := by linarith [neg_le_abs (z.re - (1 + δ))]
      have hc_n : ‖c‖ ≤ |t| + 2 := by
        have h1 : ‖c‖ ≤ |c.re| + |c.im| := Complex.norm_le_abs_re_add_abs_im c
        simp only [hc_def] at h1; rw [abs_of_pos (by linarith)] at h1; linarith
      have hz_n : ‖z‖ ≤ |t| + 3 := by
        calc ‖z‖ = ‖(z - c) + c‖ := by ring_nf
          _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
          _ ≤ R + (|t| + 2) := by linarith
          _ ≤ |t| + 3 := by linarith
      have hZ_up : ‖ZFn z‖ ≤ 4 * (|t| + 4) ^ 2 := by
        have h1 := norm_ZFn_le hz_re
        have : ‖z‖ + 1 ≤ |t| + 4 := by linarith
        nlinarith [norm_nonneg z]
      have hZ_lo : δ / 500 ≤ ‖ZFn c‖ := by
        by_cases hts : |t| < 1 / 250
        · have hdist : ‖c - 1‖ ≤ 1 / 10 := by
            have h1 : ‖c - 1‖ ≤ |(c - 1).re| + |(c - 1).im| := Complex.norm_le_abs_re_add_abs_im _
            simp only [sub_re, one_re, sub_im, one_im, hc_def, add_sub_cancel_left, sub_zero] at h1
            rw [abs_of_pos hδ_pos] at h1
            have : δ ≤ 1 / 1000 := by
              rw [hδ_def]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
            linarith
          have hlo := norm_ZFn_near_one_ge hdist
          have : δ / 500 ≤ 1 / 2 := by linarith
          linarith
        · push Not at hts
          have hc_re : 1 < c.re := by simp [hc_def]; linarith
          have hc_ne1 : c ≠ 1 := fun h => by have := congrArg Complex.re h; simp [hc_def] at this; linarith
          rw [ZFn_eq_mul_riemannZeta (by linarith) hc_ne1, norm_mul]
          have h1 : 1 / 250 ≤ ‖c - 1‖ := by
            have h2 : |t| ≤ ‖c - 1‖ := by simpa [hc_def] using Complex.abs_im_le_norm (c - 1)
            linarith
          have h2 : δ / 2 ≤ ‖riemannZeta c‖ := by
            have := norm_riemannZeta_ge hc_re (by simp [hc_def]; linarith)
            simpa [hc_def] using this
          nlinarith
      rw [norm_div]
      calc ‖ZFn z‖ / ‖ZFn c‖ ≤ (4 * (|t| + 4) ^ 2) / (δ / 500) :=
            div_le_div₀ (by positivity) hZ_up (by positivity) hZ_lo
        _ = 120000000 * (|t| + 4) ^ 2 * L := by rw [hδ_def]; field_simp [hL_pos.ne']; ring
        _ ≤ (|t| + 100) ^ 5 * (|t| + 100) ^ 2 * (|t| + 100) := by
            have h1 : (120000000 : ℝ) ≤ (|t| + 100) ^ 5 := by
              have : (100 : ℝ) ^ 5 ≤ (|t| + 100) ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith [abs_nonneg t]) 5
              linarith [show (120000000 : ℝ) ≤ 100 ^ 5 by norm_num]
            have h2 : (|t| + 4) ^ 2 ≤ (|t| + 100) ^ 2 := by nlinarith [abs_nonneg t]
            have h3 : L ≤ |t| + 100 := by linarith [Real.log_le_sub_one_of_pos (show 0 < |t| + 100 by linarith [abs_nonneg t])]
            exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 hL_pos.le (by positivity)
        _ = M := by rw [hM_def]; ring
    have hs_in : s ∈ ball c (R / 4) := by
      rw [mem_ball_iff_norm]
      have h1 : ‖s - c‖ ≤ |(s - c).re| + |(s - c).im| := Complex.norm_le_abs_re_add_abs_im _
      simp only [sub_re, sub_im, hc_def, ht_def, sub_self, abs_zero, add_zero] at h1
      have hδ4 : 1 / (240000 * L) = δ / 4 := by rw [hδ_def]; field_simp [hL_pos.ne']; ring
      have habs : |s.re - (1 + δ)| ≤ 5 / 4 * δ := by
        rw [abs_le]; constructor <;> linarith
      linarith
    have hbc := LandauBC.borel_logDeriv_ball_bound hR_pos hM_gt
      (ZFn_differentiableOn.mono hball_sub) hball_ne hball_bd s hs_in
    have hlogM : Real.log M = 8 * L := by rw [hM_def, Real.log_pow]; push_cast; rfl
    rw [hlogM, hR_def, hδ_def] at hbc
    have hval : 8 * (8 * L) / (6 * (1 / (60000 * L))) = 640000 * L ^ 2 := by
      field_simp [hL_pos.ne']; ring
    rw [hval] at hbc
    nlinarith

/- ### 11. Concrete instances for `χm4`, `χ8`, `χm8` -/

lemma χm4_real_vals (n : ℕ) :
    (χm4 (n : ZMod 4)).im = 0 ∧
    ((χm4 (n : ZMod 4)).re = 0 ∨ (χm4 (n : ZMod 4)).re = 1 ∨ (χm4 (n : ZMod 4)).re = -1) := by
  rw [χm4_nat_apply]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  interval_cases (n % 4) <;> simp

lemma χ8_real_vals (n : ℕ) :
    (χ8 (n : ZMod 8)).im = 0 ∧
    ((χ8 (n : ZMod 8)).re = 0 ∨ (χ8 (n : ZMod 8)).re = 1 ∨ (χ8 (n : ZMod 8)).re = -1) := by
  rw [χ8_nat_apply]
  have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
  interval_cases (n % 8) <;> simp

lemma χm8_real_vals (n : ℕ) :
    (χm8 (n : ZMod 8)).im = 0 ∧
    ((χm8 (n : ZMod 8)).re = 0 ∨ (χm8 (n : ZMod 8)).re = 1 ∨ (χm8 (n : ZMod 8)).re = -1) := by
  rw [χm8_nat_apply]
  have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
  interval_cases (n % 8) <;> simp

lemma LFunction_χm4_bound {s : ℂ}
    (hs_lo : 1 - 1 / (240000 * Real.log (|s.im| + 100)) ≤ s.re) (hs_hi : s.re ≤ 2) :
    DirichletCharacter.LFunction χm4 s ≠ 0 ∧
    ‖deriv (DirichletCharacter.LFunction χm4) s / DirichletCharacter.LFunction χm4 s‖ ≤
      10 ^ 6 * (Real.log (|s.im| + 100)) ^ 2 :=
  LFunction_logDeriv_bound χm4 χm4_ne_one norm_charPartialSum_χm4_le LFunction_one_re_ge_χm4
    χm4_real_vals hs_lo hs_hi

lemma LFunction_χ8_bound {s : ℂ}
    (hs_lo : 1 - 1 / (240000 * Real.log (|s.im| + 100)) ≤ s.re) (hs_hi : s.re ≤ 2) :
    DirichletCharacter.LFunction χ8 s ≠ 0 ∧
    ‖deriv (DirichletCharacter.LFunction χ8) s / DirichletCharacter.LFunction χ8 s‖ ≤
      10 ^ 6 * (Real.log (|s.im| + 100)) ^ 2 :=
  LFunction_logDeriv_bound χ8 χ8_ne_one norm_charPartialSum_χ8_le LFunction_one_re_ge_χ8
    χ8_real_vals hs_lo hs_hi

lemma LFunction_χm8_bound {s : ℂ}
    (hs_lo : 1 - 1 / (240000 * Real.log (|s.im| + 100)) ≤ s.re) (hs_hi : s.re ≤ 2) :
    DirichletCharacter.LFunction χm8 s ≠ 0 ∧
    ‖deriv (DirichletCharacter.LFunction χm8) s / DirichletCharacter.LFunction χm8 s‖ ≤
      10 ^ 6 * (Real.log (|s.im| + 100)) ^ 2 :=
  LFunction_logDeriv_bound χm8 χm8_ne_one norm_charPartialSum_χm8_le LFunction_one_re_ge_χm8
    χm8_real_vals hs_lo hs_hi

end

end ZFRMod8



/- Part 3a: Smoothed Mellin inversion for `w₂(u) = (1 - u)_+^2 / 2`, pole integral,
rectangular contour shift bound, and smoothed Perron formula for Dirichlet series. -/

namespace PNTMod8

open Complex Real Filter Finset Topology Metric Set MeasureTheory
open scoped BigOperators ArithmeticFunction FourierTransform RealInnerProductSpace

noncomputable section

/- ### 1. Exponential Laplace integral on `(0, ∞)` -/

lemma integrableOn_cexp_neg_mul_Ioi {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun u : ℝ => Complex.exp (-(z * (u : ℂ)))) (Ioi (0 : ℝ)) := by
  have hreal : IntegrableOn (fun u : ℝ => Real.exp (-z.re * u)) (Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  refine hreal.mono' ?_ ?_
  · exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal).neg).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [Complex.norm_exp]
    simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_mul]
    exact le_rfl

lemma integral_Ioi_cexp_neg_mul {z : ℂ} (hz : 0 < z.re) :
    ∫ u in Ioi (0 : ℝ), Complex.exp (-(z * (u : ℂ))) = 1 / z := by
  have hz_ne : z ≠ 0 := fun h => by subst h; simp at hz
  let F : ℝ → ℂ := fun u => -(Complex.exp (-(z * (u : ℂ))) / z)
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F (Complex.exp (-(z * (u : ℂ)))) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) u := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => -(z * (x : ℂ))) (-z) u := by
      simpa using (h1.const_mul z).fun_neg
    have h3 : HasDerivAt (fun x : ℝ => Complex.exp (-(z * (x : ℂ))))
        (Complex.exp (-(z * (u : ℂ))) * (-z)) u :=
      (Complex.hasDerivAt_exp _).comp u h2
    have h4 : HasDerivAt F (-(Complex.exp (-(z * (u : ℂ))) * (-z) / z)) u :=
      (h3.div_const z).neg
    have heq : -(Complex.exp (-(z * (u : ℂ))) * (-z) / z) = Complex.exp (-(z * (u : ℂ))) := by
      field_simp [hz_ne]
    rwa [heq] at h4
  have htend : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ u : ℝ, ‖F u‖ = Real.exp (-z.re * u) / ‖z‖ := fun u => by
      simp only [F, norm_neg, norm_div, Complex.norm_exp, neg_re, mul_re, ofReal_re, ofReal_im,
        mul_zero, sub_zero, neg_mul]
    simp_rw [hnorm]
    have h1 : Tendsto (fun u : ℝ => -z.re * u) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    have h2 : Tendsto (fun u : ℝ => Real.exp (-z.re * u)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using h2.div_const ‖z‖
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_cexp_neg_mul_Ioi hz) htend
  rw [hI]
  simp only [F, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, zero_sub, neg_neg]

/- ### 2. Smoothed Mellin kernel inversion via Fourier inversion -/

lemma norm_cubic_denom_ge {c t : ℝ} (hc : 0 < c) :
    c * (1 + t ^ 2) ≤ ‖(⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2)‖ := by
  set s : ℂ := ⟨c, t⟩
  have h1 : c ≤ ‖s‖ := by
    have := Complex.re_le_norm s
    simpa [s] using this
  have h2sq : 1 + t ^ 2 ≤ ‖s + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [s, add_re, add_im, one_re, one_im, add_zero]
    nlinarith
  have h3sq : 1 + t ^ 2 ≤ ‖s + 2‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [s, add_re, add_im, add_zero,
      show (2 : ℂ).re = 2 from rfl, show (2 : ℂ).im = 0 from rfl]
    nlinarith
  have h2 : Real.sqrt (1 + t ^ 2) ≤ ‖s + 1‖ :=
    (Real.sqrt_le_iff).mpr ⟨norm_nonneg _, h2sq⟩
  have h3 : Real.sqrt (1 + t ^ 2) ≤ ‖s + 2‖ :=
    (Real.sqrt_le_iff).mpr ⟨norm_nonneg _, h3sq⟩
  have h23 : 1 + t ^ 2 ≤ ‖s + 1‖ * ‖s + 2‖ := by
    have hsq : Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) = 1 + t ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    calc 1 + t ^ 2 = Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) := hsq.symm
      _ ≤ ‖s + 1‖ * ‖s + 2‖ := mul_le_mul h2 h3 (Real.sqrt_nonneg _) (norm_nonneg _)
  rw [norm_mul, norm_mul, mul_assoc]
  exact mul_le_mul h1 h23 (by positivity) (norm_nonneg _)

lemma integrable_mellin_kernel {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    Integrable (fun t : ℝ =>
      (y : ℂ) ^ (⟨c, t⟩ : ℂ) / ((⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2))) := by
  have hdom : Integrable (fun t : ℝ => (y ^ c / c) * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul (y ^ c / c)
  refine hdom.mono' ?_ ?_
  · have hcont : Continuous (fun t : ℝ =>
        (y : ℂ) ^ (⟨c, t⟩ : ℂ) / ((⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2))) := by
      have hs : Continuous (fun t : ℝ => (⟨c, t⟩ : ℂ)) :=
        Continuous.congr ((continuous_const (y := (c : ℂ))).add
          (Complex.continuous_ofReal.mul (continuous_const (y := I))))
          (fun t => by apply Complex.ext <;> simp)
      refine Continuous.div ?_ ?_ ?_
      · exact Continuous.const_cpow hs (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
      · exact (hs.mul (hs.add continuous_const)).mul (hs.add continuous_const)
      · intro t
        have hpos : 0 < c * (1 + t ^ 2) := by positivity
        exact norm_pos_iff.mp (lt_of_lt_of_le hpos (norm_cubic_denom_ge hc))
    exact hcont.aestronglyMeasurable
  · filter_upwards with t
    rw [norm_div]
    have hnum : ‖(y : ℂ) ^ (⟨c, t⟩ : ℂ)‖ = y ^ c := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
    have hden := norm_cubic_denom_ge (c := c) (t := t) hc
    rw [hnum]
    calc y ^ c / ‖(⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2)‖
        ≤ y ^ c / (c * (1 + t ^ 2)) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le c) (by positivity) hden
      _ = (y ^ c / c) * (1 + t ^ 2)⁻¹ := by rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring

lemma mellin_kernel_inversion {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    (1 / (2 * Real.pi : ℂ)) *
      ∫ t : ℝ, (y : ℂ) ^ (⟨c, t⟩ : ℂ) / ((⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2)) =
    if 1 ≤ y then (((1 / 2 : ℝ) * (1 - 1 / y) ^ 2 : ℝ) : ℂ) else 0 := by
  let g : ℝ → ℂ := fun u =>
    if 0 ≤ u then (((1 / 2 : ℝ) * (1 - Real.exp (-u)) ^ 2 * Real.exp (-c * u) : ℝ) : ℂ) else 0
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun u : ℝ =>
        (((1 / 2 : ℝ) * (1 - Real.exp (-u)) ^ 2 * Real.exp (-c * u) : ℝ) : ℂ)) := by
      fun_prop
    refine Continuous.if_le h1 continuous_const continuous_const continuous_id fun u hu => ?_
    have hu0 : u = 0 := hu.symm
    subst hu0
    simp
  have hg_int : Integrable g := by
    have hdom_Ioi : IntegrableOn (fun u : ℝ => Real.exp (-c * u)) (Ioi (0 : ℝ)) :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    have hdom : Integrable ((Ioi (0 : ℝ)).indicator (fun u : ℝ => Real.exp (-c * u))) :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hdom_Ioi
    refine hdom.mono' hg_cont.aestronglyMeasurable ?_
    have hne0 : ∀ᵐ u : ℝ, u ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [hne0] with u hu0
    by_cases hu : 0 ≤ u
    · have hu_pos : 0 < u := lt_of_le_of_ne hu hu0.symm
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hu_pos)]
      simp only [g, if_pos hu, Complex.norm_real, Real.norm_eq_abs]
      have h1 : 0 ≤ (1 / 2 : ℝ) * (1 - Real.exp (-u)) ^ 2 * Real.exp (-c * u) := by positivity
      rw [abs_of_nonneg h1]
      have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have he0 : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
      have hsq : (1 - Real.exp (-u)) ^ 2 ≤ 1 := by nlinarith
      nlinarith [Real.exp_pos (-c * u)]
    · have hnot : u ∉ Ioi (0 : ℝ) := fun h => hu (le_of_lt h)
      rw [Set.indicator_of_notMem hnot]
      simp [g, if_neg hu]
  have hFg : ∀ ξ : ℝ, 𝓕 g ξ =
      1 / ((⟨c, 2 * Real.pi * ξ⟩ : ℂ) * ((⟨c, 2 * Real.pi * ξ⟩ : ℂ) + 1) *
        ((⟨c, 2 * Real.pi * ξ⟩ : ℂ) + 2)) := by
    intro ξ
    set s : ℂ := ⟨c, 2 * Real.pi * ξ⟩ with hs_def
    have hs_re : 0 < s.re := by simp [hs_def]; exact hc
    have hs1_re : 0 < (s + 1).re := by simp [hs_def]; linarith
    have hs2_re : 0 < (s + 2).re := by simp [hs_def]; linarith
    have hs_ne : s ≠ 0 := fun h => by rw [h] at hs_re; simp at hs_re
    have hs1_ne : s + 1 ≠ 0 := fun h => by rw [h] at hs1_re; simp at hs1_re
    have hs2_ne : s + 2 ≠ 0 := fun h => by rw [h] at hs2_re; simp at hs2_re
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hsplit : (∫ u : ℝ, Complex.exp (↑(-2 * Real.pi * u * ξ) * I) • g u) =
        ∫ u in Ioi (0 : ℝ), Complex.exp (↑(-2 * Real.pi * u * ξ) * I) • g u := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae ?_
      have hne0 : ∀ᵐ u : ℝ, u ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne0] with u hu0
      by_cases hu : 0 < u
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hu)]
      · rw [Set.indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from hu)]
        have hle : ¬ (0 ≤ u) := fun h => hu (lt_of_le_of_ne h hu0.symm)
        simp [g, if_neg hle]
    rw [hsplit]
    have hpt : ∀ u ∈ Ioi (0 : ℝ),
        Complex.exp (↑(-2 * Real.pi * u * ξ) * I) • g u =
          ((1 / 2 : ℂ) * Complex.exp (-(s * (u : ℂ))) -
            Complex.exp (-((s + 1) * (u : ℂ)))) +
            (1 / 2 : ℂ) * Complex.exp (-((s + 2) * (u : ℂ))) := by
      intro u hu
      have hu0 : 0 ≤ u := le_of_lt hu
      simp only [g, if_pos hu0, smul_eq_mul]
      have hexp_s : Complex.exp (-(s * (u : ℂ))) =
          Complex.exp (↑(-2 * Real.pi * u * ξ) * I) * ((Real.exp (-c * u) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        apply Complex.ext <;> simp [hs_def]
        ring
      have hexp_s1 : Complex.exp (-((s + 1) * (u : ℂ))) =
          Complex.exp (-(s * (u : ℂ))) * ((Real.exp (-u) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      have hexp_s2 : Complex.exp (-((s + 2) * (u : ℂ))) =
          Complex.exp (-(s * (u : ℂ))) * (((Real.exp (-u) : ℝ) : ℂ) ^ 2) := by
        rw [Complex.ofReal_exp, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp_s2, hexp_s1, hexp_s]
      push_cast
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    have hi0 : IntegrableOn (fun u : ℝ => (1 / 2 : ℂ) * Complex.exp (-(s * (u : ℂ)))) (Ioi 0) :=
      (integrableOn_cexp_neg_mul_Ioi hs_re).const_mul (1 / 2 : ℂ)
    have hi1 : IntegrableOn (fun u : ℝ => Complex.exp (-((s + 1) * (u : ℂ)))) (Ioi 0) :=
      integrableOn_cexp_neg_mul_Ioi hs1_re
    have hi2 : IntegrableOn (fun u : ℝ => (1 / 2 : ℂ) * Complex.exp (-((s + 2) * (u : ℂ)))) (Ioi 0) :=
      (integrableOn_cexp_neg_mul_Ioi hs2_re).const_mul (1 / 2 : ℂ)
    have hi01 : IntegrableOn (fun u : ℝ =>
        (1 / 2 : ℂ) * Complex.exp (-(s * (u : ℂ))) - Complex.exp (-((s + 1) * (u : ℂ)))) (Ioi 0) :=
      hi0.sub hi1
    rw [integral_add hi01 hi2, integral_sub hi0 hi1,
        integral_const_mul, integral_const_mul,
        integral_Ioi_cexp_neg_mul hs_re, integral_Ioi_cexp_neg_mul hs1_re,
        integral_Ioi_cexp_neg_mul hs2_re]
    field_simp [hs_ne, hs1_ne, hs2_ne]
    ring
  have hFg_int : Integrable (𝓕 g) := by
    have hdom : Integrable (fun ξ : ℝ => (1 / c) * (1 + ξ ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul (1 / c)
    have hFg_cont : Continuous (𝓕 g) := by
      have hs : Continuous (fun ξ : ℝ => (⟨c, 2 * Real.pi * ξ⟩ : ℂ)) :=
        Continuous.congr ((continuous_const (y := (c : ℂ))).add
          ((Complex.continuous_ofReal.comp ((continuous_const (y := (2 * Real.pi : ℝ))).mul continuous_id)).mul
            (continuous_const (y := I))))
          (fun ξ => by apply Complex.ext <;> simp)
      refine Continuous.congr ?_ (fun ξ => (hFg ξ).symm)
      refine Continuous.div continuous_const ((hs.mul (hs.add continuous_const)).mul (hs.add continuous_const)) ?_
      intro ξ
      exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity : 0 < c * (1 + (2 * Real.pi * ξ) ^ 2))
        (norm_cubic_denom_ge hc))
    refine hdom.mono' hFg_cont.aestronglyMeasurable ?_
    filter_upwards with ξ
    rw [hFg ξ, norm_div, norm_one]
    have hden := norm_cubic_denom_ge (c := c) (t := 2 * Real.pi * ξ) hc
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hsq : 1 + ξ ^ 2 ≤ 1 + (2 * Real.pi * ξ) ^ 2 := by
      have h2pi_sq : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith
      have : ξ ^ 2 ≤ (2 * Real.pi) ^ 2 * ξ ^ 2 := by nlinarith [sq_nonneg ξ]
      nlinarith
    have hden' : c * (1 + ξ ^ 2) ≤ ‖(⟨c, 2 * Real.pi * ξ⟩ : ℂ) *
        ((⟨c, 2 * Real.pi * ξ⟩ : ℂ) + 1) * ((⟨c, 2 * Real.pi * ξ⟩ : ℂ) + 2)‖ := by
      nlinarith
    calc 1 / ‖(⟨c, 2 * Real.pi * ξ⟩ : ℂ) * ((⟨c, 2 * Real.pi * ξ⟩ : ℂ) + 1) *
            ((⟨c, 2 * Real.pi * ξ⟩ : ℂ) + 2)‖
        ≤ 1 / (c * (1 + ξ ^ 2)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hden'
      _ = (1 / c) * (1 + ξ ^ 2)⁻¹ := by rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
  have hinv := congrFun (hg_cont.fourierInv_fourier_eq hg_int hFg_int) (Real.log y)
  rw [Real.fourierInv_eq'] at hinv
  have hsubst : (∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * ⟪ξ, Real.log y⟫) * I) • 𝓕 g ξ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, Complex.exp (↑(t * Real.log y) * I) *
          (1 / ((⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2))) := by
    have hpt : ∀ ξ : ℝ,
        Complex.exp (↑(2 * Real.pi * ⟪ξ, Real.log y⟫) * I) • 𝓕 g ξ =
          (fun t : ℝ => Complex.exp (↑(t * Real.log y) * I) *
            (1 / ((⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2)))) (2 * Real.pi * ξ) := by
      intro ξ
      rw [hFg ξ, smul_eq_mul, RCLike.inner_apply]
      simp only [conj_trivial]
      congr 2
      push_cast
      ring
    simp_rw [hpt]
    rw [Measure.integral_comp_mul_left (fun t : ℝ => Complex.exp (↑(t * Real.log y) * I) *
        (1 / ((⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2)))) (2 * Real.pi)]
    rw [abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹), Complex.real_smul, one_div]
  rw [hsubst] at hinv
  have hmul := congrArg (fun z : ℂ => ((y ^ c : ℝ) : ℂ) * z) hinv
  have hlhs : ((y ^ c : ℝ) : ℂ) * (((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, Complex.exp (↑(t * Real.log y) * I) *
        (1 / ((⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2)))) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, (y : ℂ) ^ (⟨c, t⟩ : ℂ) / ((⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2)) := by
    rw [← mul_assoc, mul_comm ((y ^ c : ℝ) : ℂ), mul_assoc, ← integral_const_mul]
    congr 1
    · push_cast; rfl
    · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      have hcp : (y : ℂ) ^ (⟨c, t⟩ : ℂ) =
          ((y ^ c : ℝ) : ℂ) * Complex.exp (↑(t * Real.log y) * I) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
            ← Complex.ofReal_log hy.le, Real.rpow_def_of_pos hy, Complex.ofReal_exp,
            ← Complex.exp_add]
        congr 1
        apply Complex.ext <;> simp
        ring
      rw [hcp]; ring
  rw [hlhs] at hmul
  rw [hmul]
  by_cases hy1 : 1 ≤ y
  · have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
    simp only [g, if_pos hlog_nn, if_pos hy1]
    rw [← Complex.ofReal_mul]
    congr 1
    rw [Real.exp_neg, Real.exp_log hy, show -c * Real.log y = -(Real.log y * c) by ring,
        Real.exp_neg, ← Real.rpow_def_of_pos hy]
    have hpos : y ^ c ≠ 0 := (Real.rpow_pos_of_pos hy c).ne'
    field_simp [hpos]
  · have hlog_neg : ¬ (0 ≤ Real.log y) := by
      push Not at hy1 ⊢
      exact Real.log_neg hy hy1
    simp only [g, if_neg hlog_neg, if_neg hy1, mul_zero]

/- ### 3. Pole integral `1 / ((s - 1) s (s + 1) (s + 2))` via Mellin inversion twice -/

lemma mellin_pole_integral {c X : ℝ} (hc : 1 < c) (hX : 1 ≤ X) :
    (1 / (2 * Real.pi : ℂ)) *
      ∫ t : ℝ, (X : ℂ) ^ (⟨c, t⟩ : ℂ) /
        (((⟨c, t⟩ : ℂ) - 1) * (⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2)) =
    (((X - 1) / 6 * (1 - 1 / X) ^ 2 : ℝ) : ℂ) := by
  have hX_pos : 0 < X := by linarith
  have hc0 : 0 < c := by linarith
  have hc1 : 0 < c - 1 := by linarith
  have h1 := mellin_kernel_inversion hc1 hX_pos
  have h2 := mellin_kernel_inversion hc0 hX_pos
  simp only [if_pos hX] at h1 h2
  have hi1 := (integrable_mellin_kernel hc1 hX_pos).const_mul (X : ℂ)
  have hi2 := integrable_mellin_kernel hc0 hX_pos
  have hpt : ∀ t : ℝ,
      (X : ℂ) ^ (⟨c, t⟩ : ℂ) /
        (((⟨c, t⟩ : ℂ) - 1) * (⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2)) =
      (1 / 3 : ℂ) * ((X : ℂ) * ((X : ℂ) ^ (⟨c - 1, t⟩ : ℂ) /
          ((⟨c - 1, t⟩ : ℂ) * ((⟨c - 1, t⟩ : ℂ) + 1) * ((⟨c - 1, t⟩ : ℂ) + 2))) -
        (X : ℂ) ^ (⟨c, t⟩ : ℂ) /
          ((⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2))) := by
    intro t
    have hshift : (⟨c - 1, t⟩ : ℂ) = (⟨c, t⟩ : ℂ) - 1 := by apply Complex.ext <;> simp
    have hXshift : (X : ℂ) * (X : ℂ) ^ (⟨c - 1, t⟩ : ℂ) = (X : ℂ) ^ (⟨c, t⟩ : ℂ) := by
      have hne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX_pos.ne'
      conv_lhs => arg 1; rw [← Complex.cpow_one (X : ℂ)]
      rw [← Complex.cpow_add _ _ hne]
      congr 1
      apply Complex.ext <;> simp
    set s : ℂ := ⟨c, t⟩
    have hs1 : s - 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp [s] at this; linarith
    have hs0 : s ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp [s] at this; linarith
    have hsp1 : s + 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp [s] at this; linarith
    have hsp2 : s + 2 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp [s] at this; linarith
    rw [mul_div_assoc', hXshift, hshift]
    have hsimp1 : s - 1 + 1 = s := by ring
    have hsimp2 : s - 1 + 2 = s + 1 := by ring
    rw [hsimp1, hsimp2]
    field_simp [hs1, hs0, hsp1, hsp2]
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_sub hi1 hi2, integral_const_mul]
  calc (1 / (2 * Real.pi : ℂ)) * ((1 / 3 : ℂ) *
          (((X : ℂ) * ∫ t : ℝ, (X : ℂ) ^ (⟨c - 1, t⟩ : ℂ) /
            ((⟨c - 1, t⟩ : ℂ) * ((⟨c - 1, t⟩ : ℂ) + 1) * ((⟨c - 1, t⟩ : ℂ) + 2))) -
          ∫ t : ℝ, (X : ℂ) ^ (⟨c, t⟩ : ℂ) /
            ((⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2))))
      = (1 / 3 : ℂ) * ((X : ℂ) * ((1 / (2 * Real.pi : ℂ)) *
          ∫ t : ℝ, (X : ℂ) ^ (⟨c - 1, t⟩ : ℂ) /
            ((⟨c - 1, t⟩ : ℂ) * ((⟨c - 1, t⟩ : ℂ) + 1) * ((⟨c - 1, t⟩ : ℂ) + 2))) -
          (1 / (2 * Real.pi : ℂ)) *
          ∫ t : ℝ, (X : ℂ) ^ (⟨c, t⟩ : ℂ) /
            ((⟨c, t⟩ : ℂ) * ((⟨c, t⟩ : ℂ) + 1) * ((⟨c, t⟩ : ℂ) + 2))) := by ring
    _ = (1 / 3 : ℂ) * ((X : ℂ) * (((1 / 2 : ℝ) * (1 - 1 / X) ^ 2 : ℝ) : ℂ) -
          (((1 / 2 : ℝ) * (1 - 1 / X) ^ 2 : ℝ) : ℂ)) := by rw [h1, h2]
    _ = (((X - 1) / 6 * (1 - 1 / X) ^ 2 : ℝ) : ℂ) := by push_cast; ring

/- ### 4. Tail integral bound and rectangular contour shift bound -/

lemma integrableOn_inv_cube_Ioi {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => (t ^ 3)⁻¹) (Ioi T) := by
  refine integrableOn_Ioi_deriv_of_nonneg' (g := fun t => -(1 / (2 * t ^ 2))) (l := 0) ?_
    (fun t ht => by have : 0 < t := lt_trans hT ht; positivity) ?_
  · intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hT ht
    have h1 : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (2 * (2 * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul 2
    have h2 : HasDerivAt (fun x : ℝ => (2 * x ^ 2)⁻¹)
        (-(2 * (2 * t ^ (2 - 1))) / (2 * t ^ 2) ^ 2) t := h1.inv (by positivity)
    have h3 : HasDerivAt (fun x : ℝ => -(1 / (2 * x ^ 2)))
        (-(-(2 * (2 * t ^ (2 - 1))) / (2 * t ^ 2) ^ 2)) t := by
      simpa [one_div] using h2.fun_neg
    have heq : -(-(2 * (2 * t ^ (2 - 1))) / (2 * t ^ 2) ^ 2) = (t ^ 3)⁻¹ := by
      field_simp [ht_pos.ne']; ring
    rwa [heq] at h3
  · have h1 : Tendsto (fun t : ℝ => 2 * t ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop (by decide))
    simpa [one_div] using (tendsto_inv_atTop_zero.comp h1).neg

lemma integral_Ioi_inv_cube {T : ℝ} (hT : 0 < T) :
    ∫ t in Ioi T, (t ^ 3)⁻¹ = 1 / (2 * T ^ 2) := by
  let F : ℝ → ℝ := fun t => -(1 / (2 * t ^ 2))
  have hderiv : ∀ t ∈ Ici T, HasDerivAt F ((t ^ 3)⁻¹) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hT ht
    have h1 : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (2 * (2 * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul 2
    have h2 : HasDerivAt (fun x : ℝ => (2 * x ^ 2)⁻¹)
        (-(2 * (2 * t ^ (2 - 1))) / (2 * t ^ 2) ^ 2) t :=
      h1.inv (by positivity)
    have h3 : HasDerivAt F (-(-(2 * (2 * t ^ (2 - 1))) / (2 * t ^ 2) ^ 2)) t := by
      simpa [F, one_div] using h2.fun_neg
    have heq : -(-(2 * (2 * t ^ (2 - 1))) / (2 * t ^ 2) ^ 2) = (t ^ 3)⁻¹ := by
      field_simp [ht_pos.ne']
      ring
    rwa [heq] at h3
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => 2 * t ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop (by decide))
    have h2 : Tendsto (fun t : ℝ => (2 * t ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp h1
    simpa [F, one_div] using h2.neg
  have hI := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun t ht => by have : 0 < t := lt_trans hT ht; positivity) htend
  rw [hI]
  simp only [F, zero_sub, neg_neg]

lemma rect_contour_shift_bound {f : ℂ → ℂ} {X σ₀ c₀ T B Btail : ℝ}
    (hX : 1 ≤ X) (hσ₀ : 0 < σ₀) (hσc : σ₀ < c₀) (hT : 1 ≤ T) (hB : 0 ≤ B) (hBt : 0 ≤ Btail)
    (hdiff : DifferentiableOn ℂ f (uIcc σ₀ c₀ ×ℂ uIcc (-T) T))
    (hrect_bd : ∀ s ∈ uIcc σ₀ c₀ ×ℂ uIcc (-T) T, ‖f s‖ ≤ B)
    (hcont_line : Continuous (fun t : ℝ => f ⟨c₀, t⟩))
    (hline_bd : ∀ t : ℝ, ‖f ⟨c₀, t⟩‖ ≤ Btail) :
    ‖(1 / (2 * Real.pi : ℂ)) *
      ∫ t : ℝ, f ⟨c₀, t⟩ * (X : ℂ) ^ (⟨c₀, t⟩ : ℂ) /
        ((⟨c₀, t⟩ : ℂ) * ((⟨c₀, t⟩ : ℂ) + 1) * ((⟨c₀, t⟩ : ℂ) + 2))‖ ≤
      B * X ^ σ₀ / (2 * σ₀) + (c₀ - σ₀) * B * X ^ c₀ / (Real.pi * T ^ 3) +
        Btail * X ^ c₀ / (2 * Real.pi * T ^ 2) := by
  have hX_pos : 0 < X := by linarith
  have hc₀ : 0 < c₀ := lt_trans hσ₀ hσc
  let F : ℂ → ℂ := fun s => f s * (X : ℂ) ^ s / (s * (s + 1) * (s + 2))
  -- 1. Differentiability of F on the closed rectangle
  have hF_diff : DifferentiableOn ℂ F (uIcc σ₀ c₀ ×ℂ uIcc (-T) T) := by
    intro s hs
    have hs_re : σ₀ ≤ s.re := by
      have h1 := hs.1; rw [uIcc_of_le hσc.le] at h1; exact h1.1
    have hs_pos : 0 < s.re := lt_of_lt_of_le hσ₀ hs_re
    have hden_ne : s * (s + 1) * (s + 2) ≠ 0 := by
      have h0 : s ≠ 0 := fun h => by rw [h] at hs_pos; simp at hs_pos
      have h1 : s + 1 ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      have h2 : s + 2 ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      exact mul_ne_zero (mul_ne_zero h0 h1) h2
    have hcp : DifferentiableAt ℂ (fun z : ℂ => (X : ℂ) ^ z) s :=
      DifferentiableAt.const_cpow differentiableAt_id (Or.inl (Complex.ofReal_ne_zero.mpr hX_pos.ne'))
    have hden : DifferentiableAt ℂ (fun z : ℂ => z * (z + 1) * (z + 2)) s := by fun_prop
    exact ((hdiff s hs).mul hcp.differentiableWithinAt).div hden.differentiableWithinAt hden_ne
  -- 2. Cauchy's theorem on the rectangle [σ₀, c₀] × [-T, T]
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨σ₀, -T⟩ ⟨c₀, T⟩
    (by simpa using hF_diff)
  have hrect_eq : (∫ t in (-T)..T, F ⟨c₀, t⟩) =
      (∫ t in (-T)..T, F ⟨σ₀, t⟩) +
        I * ((∫ σ in σ₀..c₀, F ⟨σ, -T⟩) - (∫ σ in σ₀..c₀, F ⟨σ, T⟩)) := by
    have hrew1 : ∀ σ : ℝ, (σ : ℂ) + (-T : ℝ) * I = ⟨σ, -T⟩ := fun σ => by apply Complex.ext <;> simp
    have hrew2 : ∀ σ : ℝ, (σ : ℂ) + (T : ℝ) * I = ⟨σ, T⟩ := fun σ => by apply Complex.ext <;> simp
    have hrew3 : ∀ t : ℝ, (c₀ : ℂ) + (t : ℂ) * I = ⟨c₀, t⟩ := fun t => by apply Complex.ext <;> simp
    have hrew4 : ∀ t : ℝ, (σ₀ : ℂ) + (t : ℂ) * I = ⟨σ₀, t⟩ := fun t => by apply Complex.ext <;> simp
    simp only [smul_eq_mul, hrew1, hrew2, hrew3, hrew4] at hcauchy
    have h1 := congrArg (fun z => (-I) * z) hcauchy
    simp only [mul_zero, mul_add, mul_sub, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] at h1
    linear_combination h1
  -- 3. Bound the left vertical segment ∫_{-T}^T F(σ₀ + i t) dt
  have hleft_bd : ‖∫ t in (-T)..T, F ⟨σ₀, t⟩‖ ≤ Real.pi * B * X ^ σ₀ / σ₀ := by
    have hle_T : -T ≤ T := by linarith
    have hpt : ∀ t ∈ Ioc (-T) T, ‖F ⟨σ₀, t⟩‖ ≤ (B * X ^ σ₀ / σ₀) * (1 + t ^ 2)⁻¹ := by
      intro t ht
      have hmem : (⟨σ₀, t⟩ : ℂ) ∈ uIcc σ₀ c₀ ×ℂ uIcc (-T) T := by
        rw [uIcc_of_le hσc.le, uIcc_of_le hle_T]
        exact ⟨⟨le_rfl, hσc.le⟩, ⟨ht.1.le, ht.2⟩⟩
      simp only [F]
      rw [norm_div, norm_mul]
      have hf_le := hrect_bd ⟨σ₀, t⟩ hmem
      have hX_n : ‖(X : ℂ) ^ (⟨σ₀, t⟩ : ℂ)‖ = X ^ σ₀ := by
        simpa using Complex.norm_cpow_eq_rpow_re_of_pos hX_pos (⟨σ₀, t⟩ : ℂ)
      have hden := norm_cubic_denom_ge (c := σ₀) (t := t) hσ₀
      rw [hX_n]
      calc ‖f ⟨σ₀, t⟩‖ * X ^ σ₀ / ‖(⟨σ₀, t⟩ : ℂ) * ((⟨σ₀, t⟩ : ℂ) + 1) * ((⟨σ₀, t⟩ : ℂ) + 2)‖
          ≤ (B * X ^ σ₀) / (σ₀ * (1 + t ^ 2)) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hf_le (Real.rpow_nonneg hX_pos.le _))
              (by positivity) hden
        _ = (B * X ^ σ₀ / σ₀) * (1 + t ^ 2)⁻¹ := by rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
    have hint_dom : IntervalIntegrable (fun t : ℝ => (B * X ^ σ₀ / σ₀) * (1 + t ^ 2)⁻¹) volume (-T) T :=
      (integrable_inv_one_add_sq.const_mul (B * X ^ σ₀ / σ₀)).intervalIntegrable
    calc ‖∫ t in (-T)..T, F ⟨σ₀, t⟩‖
        ≤ ∫ t in (-T)..T, (B * X ^ σ₀ / σ₀) * (1 + t ^ 2)⁻¹ :=
          intervalIntegral.norm_integral_le_of_norm_le hle_T (ae_of_all _ hpt) hint_dom
      _ = (B * X ^ σ₀ / σ₀) * ∫ t in (-T)..T, (1 + t ^ 2)⁻¹ := intervalIntegral.integral_const_mul _ _
      _ ≤ (B * X ^ σ₀ / σ₀) * ∫ t : ℝ, (1 + t ^ 2)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [intervalIntegral.integral_of_le hle_T]
          exact setIntegral_le_integral integrable_inv_one_add_sq
            (Eventually.of_forall fun t => by positivity)
      _ = Real.pi * B * X ^ σ₀ / σ₀ := by rw [integral_univ_inv_one_add_sq]; ring
  -- 4. Bound horizontal segments ∫_{σ₀}^{c₀} F(σ ± i T) dσ
  have hhoriz_bd : ∀ sgn : ℝ, |sgn| = T →
      ‖∫ σ in σ₀..c₀, F ⟨σ, sgn⟩‖ ≤ (c₀ - σ₀) * B * X ^ c₀ / T ^ 3 := by
    intro sgn hsgn
    have hpt : ∀ σ ∈ Ioc σ₀ c₀, ‖F ⟨σ, sgn⟩‖ ≤ B * X ^ c₀ / T ^ 3 := by
      intro σ hσ
      have hmem : (⟨σ, sgn⟩ : ℂ) ∈ uIcc σ₀ c₀ ×ℂ uIcc (-T) T := by
        rw [uIcc_of_le hσc.le, uIcc_of_le (by linarith : -T ≤ T)]
        exact ⟨⟨hσ.1.le, hσ.2⟩, abs_le.mp hsgn.le⟩
      simp only [F]
      rw [norm_div, norm_mul]
      have hf_le := hrect_bd ⟨σ, sgn⟩ hmem
      have hX_n : ‖(X : ℂ) ^ (⟨σ, sgn⟩ : ℂ)‖ = X ^ σ := by
        simpa using Complex.norm_cpow_eq_rpow_re_of_pos hX_pos (⟨σ, sgn⟩ : ℂ)
      have hX_le : X ^ σ ≤ X ^ c₀ := Real.rpow_le_rpow_of_exponent_le hX hσ.2
      have h1 : T ≤ ‖(⟨σ, sgn⟩ : ℂ)‖ := by
        have := Complex.abs_im_le_norm (⟨σ, sgn⟩ : ℂ); simpa [hsgn] using this
      have h2 : T ≤ ‖(⟨σ, sgn⟩ : ℂ) + 1‖ := by
        have := Complex.abs_im_le_norm ((⟨σ, sgn⟩ : ℂ) + 1); simpa [hsgn] using this
      have h3 : T ≤ ‖(⟨σ, sgn⟩ : ℂ) + 2‖ := by
        have := Complex.abs_im_le_norm ((⟨σ, sgn⟩ : ℂ) + 2)
        simpa [show ((⟨σ, sgn⟩ : ℂ) + 2).im = sgn by simp, hsgn] using this
      have hden : T ^ 3 ≤ ‖(⟨σ, sgn⟩ : ℂ) * ((⟨σ, sgn⟩ : ℂ) + 1) * ((⟨σ, sgn⟩ : ℂ) + 2)‖ := by
        rw [norm_mul, norm_mul, show T ^ 3 = T * T * T by ring]
        exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (norm_nonneg _)) h3
          (by positivity) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      rw [hX_n]
      exact div_le_div₀ (by positivity)
        (mul_le_mul hf_le hX_le (Real.rpow_nonneg hX_pos.le _) hB) (by positivity) hden
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const (fun σ hσ =>
      hpt σ (by rw [uIoc_of_le hσc.le] at hσ; exact hσ))
    rw [abs_of_pos (sub_pos.mpr hσc)] at hI
    calc ‖∫ σ in σ₀..c₀, F ⟨σ, sgn⟩‖ ≤ B * X ^ c₀ / T ^ 3 * (c₀ - σ₀) := hI
      _ = (c₀ - σ₀) * B * X ^ c₀ / T ^ 3 := by ring
  have hmid_bd : ‖∫ t in (-T)..T, F ⟨c₀, t⟩‖ ≤
      Real.pi * B * X ^ σ₀ / σ₀ + 2 * (c₀ - σ₀) * B * X ^ c₀ / T ^ 3 := by
    rw [hrect_eq]
    have hbot := hhoriz_bd (-T) (by rw [abs_neg, abs_of_pos (by linarith)])
    have htop := hhoriz_bd T (abs_of_pos (by linarith))
    have h2eq : 2 * ((c₀ - σ₀) * B * X ^ c₀ / T ^ 3) = 2 * (c₀ - σ₀) * B * X ^ c₀ / T ^ 3 := by ring
    calc ‖(∫ t in (-T)..T, F ⟨σ₀, t⟩) + I * ((∫ σ in σ₀..c₀, F ⟨σ, -T⟩) - (∫ σ in σ₀..c₀, F ⟨σ, T⟩))‖
        ≤ ‖∫ t in (-T)..T, F ⟨σ₀, t⟩‖ + ‖I‖ * ‖(∫ σ in σ₀..c₀, F ⟨σ, -T⟩) - (∫ σ in σ₀..c₀, F ⟨σ, T⟩)‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ Real.pi * B * X ^ σ₀ / σ₀ + 1 * (‖∫ σ in σ₀..c₀, F ⟨σ, -T⟩‖ + ‖∫ σ in σ₀..c₀, F ⟨σ, T⟩‖) := by
          rw [Complex.norm_I]; gcongr; exact norm_sub_le _ _
      _ ≤ Real.pi * B * X ^ σ₀ / σ₀ + 2 * (c₀ - σ₀) * B * X ^ c₀ / T ^ 3 := by linarith
  -- 5. Integrability of F(c₀ + i t) on ℝ and tail bound on |t| > T
  have hFc_int : Integrable (fun t : ℝ => F ⟨c₀, t⟩) := by
    have hdom : Integrable (fun t : ℝ => (Btail * X ^ c₀ / c₀) * (1 + t ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul (Btail * X ^ c₀ / c₀)
    refine hdom.mono' ?_ ?_
    · have hcont : Continuous (fun t : ℝ => F ⟨c₀, t⟩) := by
        have hs : Continuous (fun t : ℝ => (⟨c₀, t⟩ : ℂ)) :=
          Continuous.congr ((continuous_const (y := (c₀ : ℂ))).add
            (Complex.continuous_ofReal.mul (continuous_const (y := I))))
            (fun t => by apply Complex.ext <;> simp)
        refine Continuous.div (hcont_line.mul (Continuous.const_cpow hs (Or.inl (Complex.ofReal_ne_zero.mpr hX_pos.ne'))))
          ((hs.mul (hs.add continuous_const)).mul (hs.add continuous_const)) fun t => ?_
        exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity : 0 < c₀ * (1 + t ^ 2)) (norm_cubic_denom_ge hc₀))
      exact hcont.aestronglyMeasurable
    · filter_upwards with t
      simp only [F]
      rw [norm_div, norm_mul]
      have hX_n : ‖(X : ℂ) ^ (⟨c₀, t⟩ : ℂ)‖ = X ^ c₀ := by
        simpa using Complex.norm_cpow_eq_rpow_re_of_pos hX_pos (⟨c₀, t⟩ : ℂ)
      rw [hX_n]
      calc ‖f ⟨c₀, t⟩‖ * X ^ c₀ / ‖(⟨c₀, t⟩ : ℂ) * ((⟨c₀, t⟩ : ℂ) + 1) * ((⟨c₀, t⟩ : ℂ) + 2)‖
          ≤ (Btail * X ^ c₀) / (c₀ * (1 + t ^ 2)) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (hline_bd t) (Real.rpow_nonneg hX_pos.le _))
              (by positivity) (norm_cubic_denom_ge hc₀)
        _ = (Btail * X ^ c₀ / c₀) * (1 + t ^ 2)⁻¹ := by rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
  have htail_pt : ∀ t : ℝ, T < |t| → ‖F ⟨c₀, t⟩‖ ≤ Btail * X ^ c₀ * (|t| ^ 3)⁻¹ := by
    intro t ht
    simp only [F]
    rw [norm_div, norm_mul]
    have hX_n : ‖(X : ℂ) ^ (⟨c₀, t⟩ : ℂ)‖ = X ^ c₀ := by
      simpa using Complex.norm_cpow_eq_rpow_re_of_pos hX_pos (⟨c₀, t⟩ : ℂ)
    have h1 : |t| ≤ ‖(⟨c₀, t⟩ : ℂ)‖ := by simpa using Complex.abs_im_le_norm (⟨c₀, t⟩ : ℂ)
    have h2 : |t| ≤ ‖(⟨c₀, t⟩ : ℂ) + 1‖ := by simpa using Complex.abs_im_le_norm ((⟨c₀, t⟩ : ℂ) + 1)
    have h3 : |t| ≤ ‖(⟨c₀, t⟩ : ℂ) + 2‖ := by
      have := Complex.abs_im_le_norm ((⟨c₀, t⟩ : ℂ) + 2)
      simpa [show ((⟨c₀, t⟩ : ℂ) + 2).im = t by simp] using this
    have hden : |t| ^ 3 ≤ ‖(⟨c₀, t⟩ : ℂ) * ((⟨c₀, t⟩ : ℂ) + 1) * ((⟨c₀, t⟩ : ℂ) + 2)‖ := by
      rw [norm_mul, norm_mul, show |t| ^ 3 = |t| * |t| * |t| by ring]
      exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg t) (norm_nonneg _)) h3
        (abs_nonneg t) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [hX_n, ← div_eq_mul_inv]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (hline_bd t) (Real.rpow_nonneg hX_pos.le _))
      (by have : 0 < |t| := lt_trans (by linarith) ht; positivity) hden
  -- Split ℝ = Iic (-T) ∪ Ioc (-T) T ∪ Ioi T
  have hsplit_all : (∫ t : ℝ, F ⟨c₀, t⟩) =
      (∫ t in Ioc (-T) T, F ⟨c₀, t⟩) + (∫ t in Ioi T, F ⟨c₀, t⟩) + (∫ t in Iic (-T), F ⟨c₀, t⟩) := by
    have hu1 : Iic (-T) ∪ Ioc (-T) T = Iic T := Set.Iic_union_Ioc_eq_Iic (by linarith)
    have hd1 : Disjoint (Iic (-T)) (Ioc (-T) T) := Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1 h2.1
    have hu2 : Set.Iic T ∪ Set.Ioi T = Set.univ := Set.Iic_union_Ioi
    have hd2 : Disjoint (Iic T) (Ioi T) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge (Set.mem_Iic.mp h1) (Set.mem_Ioi.mp h2)
    rw [← setIntegral_univ, ← hu2, setIntegral_union hd2 measurableSet_Ioi hFc_int.integrableOn hFc_int.integrableOn,
        ← hu1, setIntegral_union hd1 measurableSet_Ioc hFc_int.integrableOn hFc_int.integrableOn]
    ring
  have hi_inv : IntegrableOn (fun t : ℝ => (t ^ 3)⁻¹) (Ioi T) :=
    integrableOn_inv_cube_Ioi (by linarith)
  have hpos_tail : ‖∫ t in Ioi T, F ⟨c₀, t⟩‖ ≤ Btail * X ^ c₀ / (2 * T ^ 2) := by
    calc ‖∫ t in Ioi T, F ⟨c₀, t⟩‖
        ≤ ∫ t in Ioi T, ‖F ⟨c₀, t⟩‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi T, Btail * X ^ c₀ * (t ^ 3)⁻¹ := by
          refine setIntegral_mono_on hFc_int.norm.integrableOn (hi_inv.const_mul _) measurableSet_Ioi fun t ht => ?_
          have ht_pos : 0 < t := lt_trans (by linarith) ht
          have := htail_pt t (by rw [abs_of_pos ht_pos]; exact ht)
          rwa [abs_of_pos ht_pos] at this
      _ = Btail * X ^ c₀ * ∫ t in Ioi T, (t ^ 3)⁻¹ := integral_const_mul _ _
      _ = Btail * X ^ c₀ / (2 * T ^ 2) := by rw [integral_Ioi_inv_cube (by linarith)]; ring
  have hneg_tail : ‖∫ t in Iic (-T), F ⟨c₀, t⟩‖ ≤ Btail * X ^ c₀ / (2 * T ^ 2) := by
    have hcomp : ∫ t in Iic (-T), ‖F ⟨c₀, t⟩‖ = ∫ t in Ioi T, ‖F ⟨c₀, -t⟩‖ := by
      have h1 := integral_comp_neg_Ioi (c := T) (f := fun t : ℝ => ‖F ⟨c₀, t⟩‖)
      simpa using h1.symm
    have hneg_int : IntegrableOn (fun t : ℝ => ‖F ⟨c₀, -t⟩‖) (Ioi T) :=
      (hFc_int.norm.comp_neg).integrableOn
    calc ‖∫ t in Iic (-T), F ⟨c₀, t⟩‖
        ≤ ∫ t in Iic (-T), ‖F ⟨c₀, t⟩‖ := norm_integral_le_integral_norm _
      _ = ∫ t in Ioi T, ‖F ⟨c₀, -t⟩‖ := hcomp
      _ ≤ ∫ t in Ioi T, Btail * X ^ c₀ * (t ^ 3)⁻¹ := by
          refine setIntegral_mono_on hneg_int (hi_inv.const_mul _) measurableSet_Ioi fun t ht => ?_
          have ht_pos : 0 < t := lt_trans (by linarith) ht
          have := htail_pt (-t) (by rw [abs_neg, abs_of_pos ht_pos]; exact ht)
          rwa [abs_neg, abs_of_pos ht_pos] at this
      _ = Btail * X ^ c₀ * ∫ t in Ioi T, (t ^ 3)⁻¹ := integral_const_mul _ _
      _ = Btail * X ^ c₀ / (2 * T ^ 2) := by rw [integral_Ioi_inv_cube (by linarith)]; ring
  -- 6. Combine everything and divide by 2π
  have htot : ‖∫ t : ℝ, F ⟨c₀, t⟩‖ ≤
      Real.pi * B * X ^ σ₀ / σ₀ + 2 * (c₀ - σ₀) * B * X ^ c₀ / T ^ 3 + Btail * X ^ c₀ / T ^ 2 := by
    rw [hsplit_all]
    have hmid' : ‖∫ t in Ioc (-T) T, F ⟨c₀, t⟩‖ ≤
        Real.pi * B * X ^ σ₀ / σ₀ + 2 * (c₀ - σ₀) * B * X ^ c₀ / T ^ 3 := by
      rwa [← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    have htail_sum : Btail * X ^ c₀ / (2 * T ^ 2) + Btail * X ^ c₀ / (2 * T ^ 2) =
        Btail * X ^ c₀ / T ^ 2 := by ring
    calc ‖(∫ t in Ioc (-T) T, F ⟨c₀, t⟩) + (∫ t in Ioi T, F ⟨c₀, t⟩) + (∫ t in Iic (-T), F ⟨c₀, t⟩)‖
        ≤ ‖(∫ t in Ioc (-T) T, F ⟨c₀, t⟩) + (∫ t in Ioi T, F ⟨c₀, t⟩)‖ + ‖∫ t in Iic (-T), F ⟨c₀, t⟩‖ :=
          norm_add_le _ _
      _ ≤ ‖∫ t in Ioc (-T) T, F ⟨c₀, t⟩‖ + ‖∫ t in Ioi T, F ⟨c₀, t⟩‖ + ‖∫ t in Iic (-T), F ⟨c₀, t⟩‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ Real.pi * B * X ^ σ₀ / σ₀ + 2 * (c₀ - σ₀) * B * X ^ c₀ / T ^ 3 + Btail * X ^ c₀ / T ^ 2 := by
          linarith
  change ‖(1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, F ⟨c₀, t⟩‖ ≤ _
  rw [norm_mul, norm_div, norm_one, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  calc 1 / (2 * Real.pi) * ‖∫ t : ℝ, F ⟨c₀, t⟩‖
      ≤ 1 / (2 * Real.pi) *
          (Real.pi * B * X ^ σ₀ / σ₀ + 2 * (c₀ - σ₀) * B * X ^ c₀ / T ^ 3 + Btail * X ^ c₀ / T ^ 2) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ = B * X ^ σ₀ / (2 * σ₀) + (c₀ - σ₀) * B * X ^ c₀ / (Real.pi * T ^ 3) +
          Btail * X ^ c₀ / (2 * Real.pi * T ^ 2) := by
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp [hpi]

/- ### 5. Smoothed Perron formula for Dirichlet series bounded by `Λ` -/

lemma smoothed_perron_LSeries {a : ℕ → ℂ} {c₀ X : ℝ} (hc₀ : 1 < c₀) (hX : 1 ≤ X)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ Λ n) :
    (1 / (2 * Real.pi : ℂ)) *
      ∫ t : ℝ, LSeries a ⟨c₀, t⟩ * (X : ℂ) ^ (⟨c₀, t⟩ : ℂ) /
        ((⟨c₀, t⟩ : ℂ) * ((⟨c₀, t⟩ : ℂ) + 1) * ((⟨c₀, t⟩ : ℂ) + 2)) =
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n * (((1 / 2 : ℝ) * (1 - (n : ℝ) / X) ^ 2 : ℝ) : ℂ) := by
  have hX_pos : 0 < X := by linarith
  have hc₀_pos : 0 < c₀ := by linarith
  let K : ℝ → ℂ := fun t => (X : ℂ) ^ (⟨c₀, t⟩ : ℂ) /
    ((⟨c₀, t⟩ : ℂ) * ((⟨c₀, t⟩ : ℂ) + 1) * ((⟨c₀, t⟩ : ℂ) + 2))
  let G : ℕ → ℝ → ℂ := fun n t => LSeries.term a ⟨c₀, t⟩ n * K t
  have hsum_t : ∀ t : ℝ, LSeries a ⟨c₀, t⟩ * K t = ∑' n : ℕ, G n t := fun t => by
    unfold LSeries
    rw [← tsum_mul_right]
  have hG_eq : ∀ n : ℕ, n ≠ 0 → ∀ t : ℝ,
      G n t = a n * (((X / (n : ℝ)) : ℂ) ^ (⟨c₀, t⟩ : ℂ) /
        ((⟨c₀, t⟩ : ℂ) * ((⟨c₀, t⟩ : ℂ) + 1) * ((⟨c₀, t⟩ : ℂ) + 2))) := by
    intro n hn t
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp only [G, K, LSeries.term, if_neg hn]
    have hdiv : (X : ℂ) ^ (⟨c₀, t⟩ : ℂ) / (n : ℂ) ^ (⟨c₀, t⟩ : ℂ) =
        ((X / (n : ℝ) : ℝ) : ℂ) ^ (⟨c₀, t⟩ : ℂ) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX_pos.ne'),
          show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hX_pos hn_pos).ne'),
          ← Complex.ofReal_log hX_pos.le, ← Complex.ofReal_log hn_pos.le,
          ← Complex.ofReal_log (div_pos hX_pos hn_pos).le, Real.log_div hX_pos.ne' hn_pos.ne',
          ← Complex.exp_sub]
      congr 1
      push_cast
      ring
    rw [show ((X / (n : ℝ)) : ℂ) = ((X / (n : ℝ) : ℝ) : ℂ) by push_cast; rfl, ← hdiv]
    ring
  have hG_int : ∀ n : ℕ, Integrable (G n) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [G, LSeries.term]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have heq : G n = fun t => a n * (((X / (n : ℝ) : ℝ) : ℂ) ^ (⟨c₀, t⟩ : ℂ) /
          ((⟨c₀, t⟩ : ℂ) * ((⟨c₀, t⟩ : ℂ) + 1) * ((⟨c₀, t⟩ : ℂ) + 2))) := by
        ext t; simpa [Complex.ofReal_div] using hG_eq n hn t
      rw [heq]
      exact (integrable_mellin_kernel hc₀_pos (div_pos hX_pos hn_pos)).const_mul (a n)
  have hG_sum : Summable (fun n : ℕ => ∫ t : ℝ, ‖G n t‖) := by
    have hΛ_sum : Summable (fun n : ℕ => (Λ n * (n : ℝ) ^ (-c₀)) * (X ^ c₀ * Real.pi / c₀)) := by
      have h1 : LSeriesSummable (fun n : ℕ => ((Λ n : ℝ) : ℂ)) ((c₀ : ℝ) : ℂ) := by
        have := ArithmeticFunction.LSeriesSummable_vonMangoldt (show 1 < ((c₀ : ℝ) : ℂ).re by simpa using hc₀)
        exact this
      have h2 : Summable (fun n : ℕ => ‖LSeries.term (fun k : ℕ => ((Λ k : ℝ) : ℂ)) ((c₀ : ℝ) : ℂ) n‖) :=
        h1.norm
      refine (h2.mul_right (X ^ c₀ * Real.pi / c₀)).congr fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        congr 1
        simp only [LSeries.term, if_neg hn, norm_div]
        have hnum : ‖((Λ n : ℝ) : ℂ)‖ = Λ n := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hden : ‖(n : ℂ) ^ ((c₀ : ℝ) : ℂ)‖ = (n : ℝ) ^ c₀ := by
          rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
              Complex.ofReal_re]
        rw [hnum, hden, Real.rpow_neg hn_pos.le, div_eq_mul_inv]
    refine hΛ_sum.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [G, LSeries.term]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      calc ∫ t : ℝ, ‖G n t‖
          ≤ ∫ t : ℝ, (Λ n * (n : ℝ) ^ (-c₀) * X ^ c₀ / c₀) * (1 + t ^ 2)⁻¹ := by
            refine integral_mono (hG_int n).norm (integrable_inv_one_add_sq.const_mul _) fun t => ?_
            rw [hG_eq n hn t, norm_mul, norm_div,
                show ((X / (n : ℝ)) : ℂ) = ((X / (n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
                Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hX_pos hn_pos),
                Real.div_rpow hX_pos.le hn_pos.le]
            have hden := norm_cubic_denom_ge (c := c₀) (t := t) hc₀_pos
            calc ‖a n‖ * (X ^ c₀ / (n : ℝ) ^ c₀ / ‖(⟨c₀, t⟩ : ℂ) * ((⟨c₀, t⟩ : ℂ) + 1) * ((⟨c₀, t⟩ : ℂ) + 2)‖)
                ≤ Λ n * (X ^ c₀ / (n : ℝ) ^ c₀ / (c₀ * (1 + t ^ 2))) := by
                  refine mul_le_mul (ha n)
                    (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
                    (by positivity) ArithmeticFunction.vonMangoldt_nonneg
              _ = (Λ n * (n : ℝ) ^ (-c₀) * X ^ c₀ / c₀) * (1 + t ^ 2)⁻¹ := by
                  rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
        _ = (Λ n * (n : ℝ) ^ (-c₀)) * (X ^ c₀ * Real.pi / c₀) := by
            rw [integral_const_mul, integral_univ_inv_one_add_sq]; ring
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum
  simp_rw [mul_div_assoc]
  change (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, LSeries a ⟨c₀, t⟩ * K t = _
  simp_rw [hsum_t]
  rw [← hswap, ← tsum_mul_left]
  have hterm : ∀ n : ℕ, (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, G n t =
      if n ∈ Finset.Icc 1 ⌊X⌋₊ then a n * (((1 / 2 : ℝ) * (1 - (n : ℝ) / X) ^ 2 : ℝ) : ℂ) else 0 := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [G, LSeries.term]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have heq : G n = fun t => a n * (((X / (n : ℝ) : ℝ) : ℂ) ^ (⟨c₀, t⟩ : ℂ) /
          ((⟨c₀, t⟩ : ℂ) * ((⟨c₀, t⟩ : ℂ) + 1) * ((⟨c₀, t⟩ : ℂ) + 2))) := by
        ext t; simpa [Complex.ofReal_div] using hG_eq n hn t
      rw [heq, integral_const_mul, ← mul_assoc, mul_comm (1 / (2 * Real.pi : ℂ)), mul_assoc,
          mellin_kernel_inversion hc₀_pos (div_pos hX_pos hn_pos)]
      have hiff : 1 ≤ X / (n : ℝ) ↔ n ∈ Finset.Icc 1 ⌊X⌋₊ := by
        rw [Finset.mem_Icc, one_le_div hn_pos, Nat.le_floor_iff hX_pos.le]
        exact ⟨fun h => ⟨Nat.pos_of_ne_zero hn, h⟩, fun h => h.2⟩
      by_cases hmem : n ∈ Finset.Icc 1 ⌊X⌋₊
      · rw [if_pos (hiff.mpr hmem), if_pos hmem]
        congr 2
        rw [one_div_div]
      · rw [if_neg (mt hiff.mp hmem), if_neg hmem, mul_zero]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊X⌋₊) (fun n hn => if_neg hn)]
  exact Finset.sum_congr rfl fun n hn => if_pos hn

end

end PNTMod8



namespace PNTMod8

open Complex Real Filter Finset Topology Metric Set MeasureTheory ZFRMod8
open scoped BigOperators ArithmeticFunction

noncomputable section

/- ### 6. Numerical decay estimates for `X ≥ exp(9 * 10^8)` -/

private lemma exp_twenty_gt : (4.85e8 : ℝ) < Real.exp 20 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpow : (2.7182818283 : ℝ) ^ 20 < (Real.exp 1) ^ 20 :=
    pow_lt_pow_left₀ he (by norm_num) (by decide)
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow ⊢
  linarith

private lemma exp_twenty_lt : Real.exp 20 < (4.86e8 : ℝ) := by
  have he : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hpow : (Real.exp 1) ^ 20 < (2.7182818286 : ℝ) ^ 20 :=
    pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow ⊢
  linarith

private lemma log_sq_bound_large {u : ℝ} (hu : (9e8 : ℝ) ≤ u) :
    1.21e6 * (Real.log (u + 100)) ^ 2 ≤ u := by
  set v := Real.log (u + 100) with hv_def
  have hu100_pos : 0 < u + 100 := by linarith
  have hv20 : (20 : ℝ) ≤ v := by
    rw [hv_def, Real.le_log_iff_exp_le hu100_pos]
    linarith [exp_twenty_lt]
  set w := v - 20 with hw_def
  have hw_nn : 0 ≤ w := by linarith
  have hexp_w : (v / 20) ^ 2 ≤ Real.exp w := by
    have h1 : 1 + w / 20 ≤ Real.exp (w / 20) := by linarith [Real.add_one_le_exp (w / 20)]
    have hv_eq : v / 20 = 1 + w / 20 := by rw [hw_def]; ring
    have hsq : (v / 20) ^ 2 ≤ (Real.exp (w / 20)) ^ 2 := by
      rw [hv_eq]
      exact pow_le_pow_left₀ (by linarith) h1 2
    have h2 : (Real.exp (w / 20)) ^ 2 = Real.exp (w / 10) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have h3 : Real.exp (w / 10) ≤ Real.exp w := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hexp_v : u + 100 = Real.exp 20 * Real.exp w := by
    rw [← Real.exp_add, show (20 : ℝ) + w = v by rw [hw_def]; ring, hv_def, Real.exp_log hu100_pos]
  have hmul : (4.85e8 : ℝ) * (v / 20) ^ 2 ≤ u + 100 := by
    rw [hexp_v]
    have h1 := mul_le_mul exp_twenty_gt.le hexp_w (sq_nonneg _) (Real.exp_pos 20).le
    exact h1
  have h12125 : (4.85e8 : ℝ) * (v / 20) ^ 2 = 1.2125e6 * v ^ 2 := by ring
  rw [h12125] at hmul
  have hv_sq_ge : (400 : ℝ) ≤ v ^ 2 := by nlinarith
  linarith

private lemma contour_error_le_micro {X : ℝ} (hX : Real.exp (9e8 : ℝ) ≤ X) :
    let T := Real.log X
    let c₀ := 1 + 1 / T
    let σ₀ := 1 - 1 / (240000 * Real.log (T + 100))
    let B := (10 ^ 6 : ℝ) * (Real.log (T + 100)) ^ 2
    let Btail := 3 * T
    B * X ^ σ₀ / (2 * σ₀) + (c₀ - σ₀) * B * X ^ c₀ / (Real.pi * T ^ 3) +
      Btail * X ^ c₀ / (2 * Real.pi * T ^ 2) ≤ (1e-6 : ℝ) * X := by
  intro T c₀ σ₀ B Btail
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hT_ge : (9e8 : ℝ) ≤ T := by
    have := Real.log_le_log (Real.exp_pos _) hX
    rwa [Real.log_exp] at this
  have hT_pos : 0 < T := by linarith
  set v := Real.log (T + 100) with hv_def
  have hv_ge : (20 : ℝ) ≤ v := by
    rw [hv_def, Real.le_log_iff_exp_le (by linarith)]
    linarith [exp_twenty_lt]
  have hv_pos : 0 < v := by linarith
  have hlog_sq : 1.21e6 * v ^ 2 ≤ T := log_sq_bound_large hT_ge
  have hσ₀_ge : (1 / 2 : ℝ) ≤ σ₀ := by
    show 1 / 2 ≤ 1 - 1 / (240000 * v)
    have : 1 / (240000 * v) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hcσ_le : c₀ - σ₀ ≤ 1 := by
    show (1 + 1 / T) - (1 - 1 / (240000 * v)) ≤ 1
    have h1 : 1 / T ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : 1 / (240000 * v) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hXc₀ : X ^ c₀ ≤ 3 * X := by
    have heq : X ^ c₀ = X * Real.exp 1 := by
      rw [show c₀ = 1 + 1 / T from rfl, Real.rpow_add hX_pos, Real.rpow_one,
          Real.rpow_def_of_pos hX_pos, show Real.log X * (1 / T) = 1 by
            change T * (1 / T) = 1; field_simp [hT_pos.ne']]
    rw [heq]
    have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    nlinarith
  -- Term 1: B * X^σ₀ / (2 * σ₀) ≤ 1e-10 * X
  have hterm1 : B * X ^ σ₀ / (2 * σ₀) ≤ (1e-10 : ℝ) * X := by
    have hXσ : X ^ σ₀ ≤ X / (T + 100) ^ 5 := by
      have heq : X ^ σ₀ = X * Real.exp (-(T / (240000 * v))) := by
        rw [show σ₀ = 1 + (-(1 / (240000 * v))) by show 1 - 1 / (240000 * v) = _; ring,
            Real.rpow_add hX_pos, Real.rpow_one, Real.rpow_def_of_pos hX_pos]
        congr 2; change T * _ = _; ring
      rw [heq]
      have h5v : 5 * v ≤ T / (240000 * v) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [hlog_sq]
      have hexp : Real.exp (-(T / (240000 * v))) ≤ Real.exp (-(5 * v)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hexp5 : Real.exp (-(5 * v)) = ((T + 100) ^ 5)⁻¹ := by
        rw [Real.exp_neg, show (5 : ℝ) * v = (5 : ℕ) * Real.log (T + 100) by norm_num [hv_def],
            Real.exp_nat_mul, Real.exp_log (by linarith)]
      rw [hexp5] at hexp
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hexp hX_pos.le
    have hB_le : B ≤ T + 100 := by
      show (10 ^ 6 : ℝ) * v ^ 2 ≤ T + 100
      linarith [hlog_sq]
    have h2σ : (1 : ℝ) ≤ 2 * σ₀ := by linarith
    have hT4 : (1e10 : ℝ) ≤ (T + 100) ^ 4 := by
      have h1 : (9e8 : ℝ) ≤ T + 100 := by linarith
      have h2 : (9e8 : ℝ) ^ 4 ≤ (T + 100) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
      linarith [show (1e10 : ℝ) ≤ (9e8 : ℝ) ^ 4 by norm_num]
    calc B * X ^ σ₀ / (2 * σ₀)
        ≤ B * X ^ σ₀ / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one h2σ
      _ = B * X ^ σ₀ := div_one _
      _ ≤ (T + 100) * (X / (T + 100) ^ 5) :=
          mul_le_mul hB_le hXσ (Real.rpow_nonneg hX_pos.le _) (by positivity)
      _ = X / (T + 100) ^ 4 := by field_simp [show T + 100 ≠ 0 by linarith]
      _ ≤ X / (1e10 : ℝ) := div_le_div_of_nonneg_left hX_pos.le (by norm_num) hT4
      _ = (1e-10 : ℝ) * X := by ring
  -- Term 2: (c₀ - σ₀) * B * X^c₀ / (π * T^3) ≤ 1e-10 * X
  have hterm2 : (c₀ - σ₀) * B * X ^ c₀ / (Real.pi * T ^ 3) ≤ (1e-10 : ℝ) * X := by
    have hB_le : B ≤ T := by show (10 ^ 6 : ℝ) * v ^ 2 ≤ T; linarith [hlog_sq]
    have hpi3 : (3 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hT2 : (1e10 : ℝ) ≤ T ^ 2 := by nlinarith
    have hnum : (c₀ - σ₀) * B * X ^ c₀ ≤ 3 * T * X := by
      have h1 : (c₀ - σ₀) * B ≤ 1 * T :=
        mul_le_mul hcσ_le hB_le (by positivity) zero_le_one
      have h2 : (c₀ - σ₀) * B * X ^ c₀ ≤ (1 * T) * (3 * X) :=
        mul_le_mul h1 hXc₀ (Real.rpow_nonneg hX_pos.le _) (by positivity)
      linarith
    calc (c₀ - σ₀) * B * X ^ c₀ / (Real.pi * T ^ 3)
        ≤ (3 * T * X) / (3 * T ^ 3) :=
          div_le_div₀ (by positivity) hnum (by positivity)
            (mul_le_mul_of_nonneg_right hpi3 (by positivity))
      _ = X / T ^ 2 := by field_simp [hT_pos.ne']
      _ ≤ X / (1e10 : ℝ) := div_le_div_of_nonneg_left hX_pos.le (by norm_num) hT2
      _ = (1e-10 : ℝ) * X := by ring
  -- Term 3: Btail * X^c₀ / (2 * π * T^2) ≤ 2e-8 * X
  have hterm3 : Btail * X ^ c₀ / (2 * Real.pi * T ^ 2) ≤ (2e-8 : ℝ) * X := by
    have hpi3 : (3 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hnum : Btail * X ^ c₀ ≤ 9 * T * X := by
      show 3 * T * X ^ c₀ ≤ 9 * T * X
      nlinarith [hXc₀]
    calc Btail * X ^ c₀ / (2 * Real.pi * T ^ 2)
        ≤ (9 * T * X) / (6 * T ^ 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) (by nlinarith [sq_nonneg T])
      _ = (3 / 2) * X / T := by field_simp [hT_pos.ne']; ring
      _ ≤ (3 / 2) * X / (9e8 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hT_ge
      _ ≤ (2e-8 : ℝ) * X := by linarith
  linarith

/- ### 7. Smoothed Chebyshev sums `ψ₂` for `χm4`, `χ8`, `χm8`, and `ζ` -/

def psi2Char {N : ℕ} (χ : DirichletCharacter ℂ N) (X : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (χ (n : ZMod N)).re * Λ n * ((1 / 2 : ℝ) * (1 - (n : ℝ) / X) ^ 2)

def psi2Zeta (X : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, Λ n * ((1 / 2 : ℝ) * (1 - (n : ℝ) / X) ^ 2)

def psi2Mod8Five (X : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
    if n % 8 = 5 then Λ n * ((1 / 2 : ℝ) * (1 - (n : ℝ) / X) ^ 2) else 0

lemma abs_psi2Char_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hχ_real : ∀ n : ℕ, (χ (n : ZMod N)).im = 0)
    (hbd : ∀ s : ℂ, 1 - 1 / (240000 * Real.log (|s.im| + 100)) ≤ s.re → s.re ≤ 2 →
      DirichletCharacter.LFunction χ s ≠ 0 ∧
      ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
        10 ^ 6 * (Real.log (|s.im| + 100)) ^ 2)
    {X : ℝ} (hX : Real.exp (9e8 : ℝ) ≤ X) :
    |psi2Char χ X| ≤ (1e-6 : ℝ) * X := by
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hX1 : 1 ≤ X := le_trans (by linarith [Real.add_one_le_exp (9e8 : ℝ)]) hX
  set T := Real.log X with hT_def
  have hT_ge : (9e8 : ℝ) ≤ T := by
    have := Real.log_le_log (Real.exp_pos _) hX; rwa [Real.log_exp] at this
  have hT_pos : 0 < T := by linarith
  set c₀ := 1 + 1 / T with hc₀_def
  set σ₀ := 1 - 1 / (240000 * Real.log (T + 100)) with hσ₀_def
  set B := (10 ^ 6 : ℝ) * (Real.log (T + 100)) ^ 2 with hB_def
  set Btail := 3 * T with hBt_def
  have hc₀_gt : 1 < c₀ := by rw [hc₀_def]; linarith [one_div_pos.mpr hT_pos]
  have hc₀_le2 : c₀ ≤ 2 := by
    rw [hc₀_def]; have : 1 / T ≤ 1 := by rw [div_le_one hT_pos]; linarith
    linarith
  have hv_ge : (20 : ℝ) ≤ Real.log (T + 100) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [exp_twenty_lt]
  have hσ₀_pos : 0 < σ₀ := by
    rw [hσ₀_def]
    have : 1 / (240000 * Real.log (T + 100)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hσc : σ₀ < c₀ := by
    rw [hσ₀_def, hc₀_def]
    have : 0 < 1 / (240000 * Real.log (T + 100)) := by positivity
    have : 0 < 1 / T := by positivity
    linarith
  -- Smoothed Perron connects psi2Char to the vertical integral of -L'/L
  let a : ℕ → ℂ := fun n => χ (n : ZMod N) * ((Λ n : ℝ) : ℂ)
  have ha_bd : ∀ n : ℕ, ‖a n‖ ≤ Λ n := fun n => by
    simp only [a, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h1 : ‖(χ (n : ZMod N) : ℂ)‖ ≤ 1 := by simpa using χ.norm_le_one (n : ZMod N)
    nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
  have hperron := smoothed_perron_LSeries hc₀_gt hX1 ha_bd
  have hsum_cast : (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n * (((1 / 2 : ℝ) * (1 - (n : ℝ) / X) ^ 2 : ℝ) : ℂ)) =
      ((psi2Char χ X : ℝ) : ℂ) := by
    unfold psi2Char
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hχ_eq : χ (n : ZMod N) = ((χ (n : ZMod N)).re : ℂ) := by
      apply Complex.ext
      · simp
      · simp [hχ_real n]
    simp only [a]
    conv_lhs => rw [hχ_eq]
    push_cast
    ring
  rw [hsum_cast] at hperron
  have hL_eq : ∀ t : ℝ, LSeries a ⟨c₀, t⟩ =
      -(deriv (DirichletCharacter.LFunction χ) ⟨c₀, t⟩ / DirichletCharacter.LFunction χ ⟨c₀, t⟩) := by
    intro t
    have hre : 1 < (⟨c₀, t⟩ : ℂ).re := by simpa using hc₀_gt
    rw [neg_logDeriv_LFunction_eq_LSeries χ hre]
    unfold LSeries
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp [LSeries.term, if_neg hn, a]
  simp_rw [hL_eq] at hperron
  -- Apply rect_contour_shift_bound to f s = -(L'/L)(s)
  let f : ℂ → ℂ := fun s => -(deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s)
  have hrect_mem : ∀ s ∈ uIcc σ₀ c₀ ×ℂ uIcc (-T) T,
      1 - 1 / (240000 * Real.log (|s.im| + 100)) ≤ s.re ∧ s.re ≤ 2 ∧
      Real.log (|s.im| + 100) ≤ Real.log (T + 100) := by
    intro s hs
    have h1 := hs.1; rw [uIcc_of_le hσc.le] at h1
    have h2 := hs.2; rw [uIcc_of_le (by linarith : -T ≤ T)] at h2
    have him : |s.im| ≤ T := abs_le.mpr h2
    have hlog : Real.log (|s.im| + 100) ≤ Real.log (T + 100) :=
      Real.log_le_log (by linarith [abs_nonneg s.im]) (by linarith)
    have hlog_pos : 0 < Real.log (|s.im| + 100) := by
      have : (1 : ℝ) < |s.im| + 100 := by linarith [abs_nonneg s.im]
      exact Real.log_pos this
    have hinv : 1 / (240000 * Real.log (T + 100)) ≤ 1 / (240000 * Real.log (|s.im| + 100)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact ⟨by linarith [h1.1], by linarith [h1.2], hlog⟩
  have hdiff : DifferentiableOn ℂ f (uIcc σ₀ c₀ ×ℂ uIcc (-T) T) := by
    intro s hs
    have hm := hrect_mem s hs
    have hne := (hbd s hm.1 hm.2.1).1
    have hL_diff : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
      DirichletCharacter.differentiable_LFunction hχ
    have hLd_diff : Differentiable ℂ (deriv (DirichletCharacter.LFunction χ)) :=
      differentiableOn_univ.mp (hL_diff.differentiableOn.deriv isOpen_univ)
    exact ((hLd_diff s).div (hL_diff s) hne).neg.differentiableWithinAt
  have hrect_bd : ∀ s ∈ uIcc σ₀ c₀ ×ℂ uIcc (-T) T, ‖f s‖ ≤ B := by
    intro s hs
    have hm := hrect_mem s hs
    have hle := (hbd s hm.1 hm.2.1).2
    simp only [f, norm_neg]
    have hlog_nn : 0 ≤ Real.log (|s.im| + 100) :=
      Real.log_nonneg (by linarith [abs_nonneg s.im])
    have hsq : (Real.log (|s.im| + 100)) ^ 2 ≤ (Real.log (T + 100)) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hm.2.2 2
    nlinarith [hle, hsq]
  have hcont_line : Continuous (fun t : ℝ => f ⟨c₀, t⟩) := by
    have hL_diff : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
      DirichletCharacter.differentiable_LFunction hχ
    have hLd_diff : Differentiable ℂ (deriv (DirichletCharacter.LFunction χ)) :=
      differentiableOn_univ.mp (hL_diff.differentiableOn.deriv isOpen_univ)
    have hs : Continuous (fun t : ℝ => (⟨c₀, t⟩ : ℂ)) :=
      Continuous.congr ((continuous_const (y := (c₀ : ℂ))).add
        (Complex.continuous_ofReal.mul (continuous_const (y := I))))
        (fun t => by apply Complex.ext <;> simp)
    refine ((hLd_diff.continuous.comp hs).div (hL_diff.continuous.comp hs) fun t => ?_).neg
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp; linarith)
  have hline_bd : ∀ t : ℝ, ‖f ⟨c₀, t⟩‖ ≤ Btail := fun t => by
    simp only [f, norm_neg]
    have h1 := norm_neg_logDeriv_LFunction_le_of_one_lt χ (s := ⟨c₀, t⟩) (by simpa using hc₀_gt)
    have h2 : 1 / ((⟨c₀, t⟩ : ℂ).re - 1) = T := by
      simp [hc₀_def]
    rw [h2] at h1
    linarith
  have hshift := rect_contour_shift_bound (f := f) hX1 hσ₀_pos hσc (by linarith) (by positivity)
    (by positivity) hdiff hrect_bd hcont_line hline_bd
  have hnorm_eq : |psi2Char χ X| = ‖((psi2Char χ X : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, ← hperron]
  exact hshift.trans (contour_error_le_micro hX)

lemma abs_psi2Zeta_sub_le {X : ℝ} (hX : Real.exp (9e8 : ℝ) ≤ X) :
    |psi2Zeta X - X / 6| ≤ (2e-6 : ℝ) * X := by
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hX1 : 1 ≤ X := le_trans (by linarith [Real.add_one_le_exp (9e8 : ℝ)]) hX
  set T := Real.log X with hT_def
  have hT_ge : (9e8 : ℝ) ≤ T := by
    have := Real.log_le_log (Real.exp_pos _) hX; rwa [Real.log_exp] at this
  have hT_pos : 0 < T := by linarith
  set c₀ := 1 + 1 / T with hc₀_def
  set σ₀ := 1 - 1 / (240000 * Real.log (T + 100)) with hσ₀_def
  set B := (10 ^ 6 : ℝ) * (Real.log (T + 100)) ^ 2 with hB_def
  set Btail := 3 * T with hBt_def
  have hc₀_gt : 1 < c₀ := by rw [hc₀_def]; linarith [one_div_pos.mpr hT_pos]
  have hc₀_le2 : c₀ ≤ 2 := by
    rw [hc₀_def]; have : 1 / T ≤ 1 := by rw [div_le_one hT_pos]; linarith
    linarith
  have hv_ge : (20 : ℝ) ≤ Real.log (T + 100) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [exp_twenty_lt]
  have hσ₀_pos : 0 < σ₀ := by
    rw [hσ₀_def]
    have : 1 / (240000 * Real.log (T + 100)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hσc : σ₀ < c₀ := by
    rw [hσ₀_def, hc₀_def]
    have : 0 < 1 / (240000 * Real.log (T + 100)) := by positivity
    have : 0 < 1 / T := by positivity
    linarith
  let a : ℕ → ℂ := fun n => ((Λ n : ℝ) : ℂ)
  have ha_bd : ∀ n : ℕ, ‖a n‖ ≤ Λ n := fun n => by
    simp only [a, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, le_rfl]
  have hperron := smoothed_perron_LSeries hc₀_gt hX1 ha_bd
  have hsum_cast : (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n * (((1 / 2 : ℝ) * (1 - (n : ℝ) / X) ^ 2 : ℝ) : ℂ)) =
      ((psi2Zeta X : ℝ) : ℂ) := by
    unfold psi2Zeta; rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ => by simp only [a]; push_cast; ring
  rw [hsum_cast] at hperron
  -- Split LSeries a (c₀ + it) = 1 / (s - 1) - (ZFn' / ZFn)(s)
  let f : ℂ → ℂ := fun s => deriv ZFn s / ZFn s
  have hsplit_pt : ∀ t : ℝ,
      LSeries a ⟨c₀, t⟩ = 1 / ((⟨c₀, t⟩ : ℂ) - 1) - f ⟨c₀, t⟩ := by
    intro t
    set s : ℂ := ⟨c₀, t⟩
    have hs_re : 1 < s.re := by simpa [s] using hc₀_gt
    have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
    have hL : LSeries a s = -(deriv riemannZeta s / riemannZeta s) := by
      rw [neg_logDeriv_zeta_eq_LSeries hs_re]
    rw [hL]
    have hEv : ZFn =ᶠ[𝓝 s] (fun z => (z - 1) * riemannZeta z) := by
      have hopen : IsOpen ({z : ℂ | 0 < z.re} \ {1}) :=
        (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
      filter_upwards [hopen.mem_nhds ⟨show (0 : ℝ) < s.re by linarith, hs1⟩] with z hz
      exact ZFn_eq_mul_riemannZeta hz.1 hz.2
    have hd_prod : HasDerivAt (fun z => (z - 1) * riemannZeta z)
        (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) s :=
      ((hasDerivAt_id s).sub_const 1).mul (differentiableAt_riemannZeta hs1).hasDerivAt
    have hdZ : deriv ZFn s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
      rw [hEv.deriv_eq, hd_prod.deriv, one_mul]
    have hZ_eq : ZFn s = (s - 1) * riemannZeta s := ZFn_eq_mul_riemannZeta (by linarith) hs1
    have hze : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs_re
    have hs1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    simp only [f]
    rw [hdZ, hZ_eq]
    field_simp [hs1_ne, hze]
    ring
  -- Check bounds and continuity of f on line and rectangle
  have hrect_mem : ∀ s ∈ uIcc σ₀ c₀ ×ℂ uIcc (-T) T,
      1 - 1 / (240000 * Real.log (|s.im| + 100)) ≤ s.re ∧ s.re ≤ 2 ∧
      Real.log (|s.im| + 100) ≤ Real.log (T + 100) := by
    intro s hs
    have h1 := hs.1; rw [uIcc_of_le hσc.le] at h1
    have h2 := hs.2; rw [uIcc_of_le (by linarith : -T ≤ T)] at h2
    have him : |s.im| ≤ T := abs_le.mpr h2
    have hlog : Real.log (|s.im| + 100) ≤ Real.log (T + 100) :=
      Real.log_le_log (by linarith [abs_nonneg s.im]) (by linarith)
    have hlog_pos : 0 < Real.log (|s.im| + 100) :=
      Real.log_pos (by linarith [abs_nonneg s.im])
    have hinv : 1 / (240000 * Real.log (T + 100)) ≤ 1 / (240000 * Real.log (|s.im| + 100)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact ⟨by linarith [h1.1], by linarith [h1.2], hlog⟩
  have hopen_rhp : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hZd_diff : DifferentiableOn ℂ (deriv ZFn) {z : ℂ | 0 < z.re} :=
    ZFn_differentiableOn.deriv hopen_rhp
  have hdiff : DifferentiableOn ℂ f (uIcc σ₀ c₀ ×ℂ uIcc (-T) T) := by
    intro s hs
    have hm := hrect_mem s hs
    have hne := (ZFn_logDeriv_bound hm.1 hm.2.1).1
    have hs_pos : 0 < s.re := by
      have h1 := hs.1; rw [uIcc_of_le hσc.le] at h1; linarith [h1.1]
    have hd1 : DifferentiableAt ℂ (deriv ZFn) s := hZd_diff.differentiableAt (hopen_rhp.mem_nhds hs_pos)
    have hd2 : DifferentiableAt ℂ ZFn s := ZFn_differentiableOn.differentiableAt (hopen_rhp.mem_nhds hs_pos)
    exact (hd1.div hd2 hne).differentiableWithinAt
  have hrect_bd : ∀ s ∈ uIcc σ₀ c₀ ×ℂ uIcc (-T) T, ‖f s‖ ≤ B := by
    intro s hs
    have hm := hrect_mem s hs
    have hle := (ZFn_logDeriv_bound hm.1 hm.2.1).2
    have hlog_nn : 0 ≤ Real.log (|s.im| + 100) := Real.log_nonneg (by linarith [abs_nonneg s.im])
    have hsq : (Real.log (|s.im| + 100)) ^ 2 ≤ (Real.log (T + 100)) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hm.2.2 2
    nlinarith [hle, hsq]
  have hcont_line : Continuous (fun t : ℝ => f ⟨c₀, t⟩) := by
    have hs : Continuous (fun t : ℝ => (⟨c₀, t⟩ : ℂ)) :=
      Continuous.congr ((continuous_const (y := (c₀ : ℂ))).add
        (Complex.continuous_ofReal.mul (continuous_const (y := I))))
        (fun t => by apply Complex.ext <;> simp)
    have hsub : ∀ t : ℝ, (⟨c₀, t⟩ : ℂ) ∈ {z : ℂ | 0 < z.re} := fun t => by simp; linarith
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hd1 : ContinuousAt (deriv ZFn) ⟨c₀, t⟩ :=
      (hZd_diff.differentiableAt (hopen_rhp.mem_nhds (hsub t))).continuousAt
    have hd2 : ContinuousAt ZFn ⟨c₀, t⟩ :=
      (ZFn_differentiableOn.differentiableAt (hopen_rhp.mem_nhds (hsub t))).continuousAt
    exact (hd1.comp hs.continuousAt).div (hd2.comp hs.continuousAt)
      (ZFn_ne_zero_of_one_le_re (by simp; linarith))
  have hline_bd : ∀ t : ℝ, ‖f ⟨c₀, t⟩‖ ≤ Btail := fun t => by
    set s : ℂ := ⟨c₀, t⟩
    have hs_re : 1 < s.re := by simpa [s] using hc₀_gt
    have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
    have hrel : f s = 1 / (s - 1) + deriv riemannZeta s / riemannZeta s := by
      have h1 := hsplit_pt t
      have hL : LSeries a s = -(deriv riemannZeta s / riemannZeta s) := by
        rw [neg_logDeriv_zeta_eq_LSeries hs_re]
      rw [hL] at h1
      linear_combination h1
    rw [hrel]
    have h1 : ‖1 / (s - 1)‖ ≤ T := by
      rw [one_div, norm_inv]
      have hre : s.re - 1 ≤ ‖s - 1‖ := by have := Complex.re_le_norm (s - 1); simpa using this
      have h1T : 1 / T = s.re - 1 := by simp [s, hc₀_def]
      calc ‖s - 1‖⁻¹ ≤ (s.re - 1)⁻¹ := inv_anti₀ (by linarith) hre
        _ = T := by rw [← h1T, one_div, inv_inv]
    have h2 := norm_neg_logDeriv_zeta_le_of_one_lt hs_re
    have h2T : 1 / (s.re - 1) = T := by simp [s, hc₀_def]
    rw [h2T] at h2
    have htri := norm_add_le (1 / (s - 1)) (deriv riemannZeta s / riemannZeta s)
    linarith
  -- Split the Perron integral into pole piece minus holomorphic Z'/Z piece
  have hpole_int : Integrable (fun t : ℝ =>
      (X : ℂ) ^ (⟨c₀, t⟩ : ℂ) /
        (((⟨c₀, t⟩ : ℂ) - 1) * (⟨c₀, t⟩ : ℂ) * ((⟨c₀, t⟩ : ℂ) + 1) * ((⟨c₀, t⟩ : ℂ) + 2))) := by
    have hc1 : 0 < c₀ - 1 := by linarith
    have hi1 := (integrable_mellin_kernel hc1 hX_pos).const_mul (X : ℂ)
    have hi2 := integrable_mellin_kernel (by linarith : 0 < c₀) hX_pos
    refine ((hi1.sub hi2).const_mul (1 / 3 : ℂ)).congr (Eventually.of_forall fun t => ?_)
    have hshift : (⟨c₀ - 1, t⟩ : ℂ) = (⟨c₀, t⟩ : ℂ) - 1 := by apply Complex.ext <;> simp
    have hXshift : (X : ℂ) * (X : ℂ) ^ (⟨c₀ - 1, t⟩ : ℂ) = (X : ℂ) ^ (⟨c₀, t⟩ : ℂ) := by
      have hne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX_pos.ne'
      conv_lhs => arg 1; rw [← Complex.cpow_one (X : ℂ)]
      rw [← Complex.cpow_add _ _ hne]; congr 1; apply Complex.ext <;> simp
    set s : ℂ := ⟨c₀, t⟩
    have hs1 : s - 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
    have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
    have hsp1 : s + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
    have hsp2 : s + 2 ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
    change (1 / 3 : ℂ) * ((X : ℂ) * ((X : ℂ) ^ (⟨c₀ - 1, t⟩ : ℂ) /
        ((⟨c₀ - 1, t⟩ : ℂ) * ((⟨c₀ - 1, t⟩ : ℂ) + 1) * ((⟨c₀ - 1, t⟩ : ℂ) + 2))) -
      (X : ℂ) ^ s / (s * (s + 1) * (s + 2))) =
      (X : ℂ) ^ s / ((s - 1) * s * (s + 1) * (s + 2))
    rw [mul_div_assoc', hXshift, hshift, show s - 1 + 1 = s by ring, show s - 1 + 2 = s + 1 by ring]
    field_simp [hs1, hs0, hsp1, hsp2]
    ring
  have hf_int : Integrable (fun t : ℝ =>
      f ⟨c₀, t⟩ * (X : ℂ) ^ (⟨c₀, t⟩ : ℂ) /
        ((⟨c₀, t⟩ : ℂ) * ((⟨c₀, t⟩ : ℂ) + 1) * ((⟨c₀, t⟩ : ℂ) + 2))) := by
    have hdom : Integrable (fun t : ℝ => (Btail * X ^ c₀ / c₀) * (1 + t ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul (Btail * X ^ c₀ / c₀)
    refine hdom.mono' ?_ ?_
    · have hs : Continuous (fun t : ℝ => (⟨c₀, t⟩ : ℂ)) :=
        Continuous.congr ((continuous_const (y := (c₀ : ℂ))).add
          (Complex.continuous_ofReal.mul (continuous_const (y := I))))
          (fun t => by apply Complex.ext <;> simp)
      refine (Continuous.div (hcont_line.mul (Continuous.const_cpow hs (Or.inl (Complex.ofReal_ne_zero.mpr hX_pos.ne'))))
        ((hs.mul (hs.add continuous_const)).mul (hs.add continuous_const)) fun t => ?_).aestronglyMeasurable
      exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity : 0 < c₀ * (1 + t ^ 2)) (norm_cubic_denom_ge (by linarith)))
    · filter_upwards with t
      rw [norm_div, norm_mul]
      have hX_n : ‖(X : ℂ) ^ (⟨c₀, t⟩ : ℂ)‖ = X ^ c₀ := by
        simpa using Complex.norm_cpow_eq_rpow_re_of_pos hX_pos (⟨c₀, t⟩ : ℂ)
      rw [hX_n]
      calc ‖f ⟨c₀, t⟩‖ * X ^ c₀ / ‖(⟨c₀, t⟩ : ℂ) * ((⟨c₀, t⟩ : ℂ) + 1) * ((⟨c₀, t⟩ : ℂ) + 2)‖
          ≤ (Btail * X ^ c₀) / (c₀ * (1 + t ^ 2)) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (hline_bd t) (Real.rpow_nonneg hX_pos.le _))
              (by positivity) (norm_cubic_denom_ge (by linarith))
        _ = (Btail * X ^ c₀ / c₀) * (1 + t ^ 2)⁻¹ := by rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
  have hsplit_int : ((psi2Zeta X : ℝ) : ℂ) =
      (((X - 1) / 6 * (1 - 1 / X) ^ 2 : ℝ) : ℂ) -
        (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, f ⟨c₀, t⟩ * (X : ℂ) ^ (⟨c₀, t⟩ : ℂ) /
          ((⟨c₀, t⟩ : ℂ) * ((⟨c₀, t⟩ : ℂ) + 1) * ((⟨c₀, t⟩ : ℂ) + 2)) := by
    rw [← hperron, ← mellin_pole_integral hc₀_gt hX1, ← mul_sub, ← integral_sub hpole_int hf_int]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [hsplit_pt t]
    set s : ℂ := ⟨c₀, t⟩
    have hs1 : s - 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
    have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
    have hsp1 : s + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
    have hsp2 : s + 2 ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
    field_simp [hs1, hs0, hsp1, hsp2]
  have hshift := (rect_contour_shift_bound (f := f) hX1 hσ₀_pos hσc (by linarith) (by positivity)
    (by positivity) hdiff hrect_bd hcont_line hline_bd).trans (contour_error_le_micro hX)
  have hdiff_main : |psi2Zeta X - (X - 1) / 6 * (1 - 1 / X) ^ 2| ≤ (1e-6 : ℝ) * X := by
    have heq : (((psi2Zeta X - (X - 1) / 6 * (1 - 1 / X) ^ 2 : ℝ) : ℂ)) =
        -((1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, f ⟨c₀, t⟩ * (X : ℂ) ^ (⟨c₀, t⟩ : ℂ) /
          ((⟨c₀, t⟩ : ℂ) * ((⟨c₀, t⟩ : ℂ) + 1) * ((⟨c₀, t⟩ : ℂ) + 2))) := by
      rw [Complex.ofReal_sub, hsplit_int]; ring
    have hnorm := congrArg norm heq
    rw [Complex.norm_real, Real.norm_eq_abs, norm_neg] at hnorm
    linarith
  have hpoly : |(X - 1) / 6 * (1 - 1 / X) ^ 2 - X / 6| ≤ 1 := by
    have hX_ne : X ≠ 0 := hX_pos.ne'
    have heq : (X - 1) / 6 * (1 - 1 / X) ^ 2 - X / 6 = -(1 / 2 - 1 / (2 * X) + 1 / (6 * X ^ 2)) := by
      field_simp [hX_ne]; ring
    rw [heq, abs_neg]
    have h1 : 1 / (2 * X) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    have h2 : 1 / (6 * X ^ 2) ≤ 1 / 6 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith)
    have hnn : 0 ≤ 1 / 2 - 1 / (2 * X) + 1 / (6 * X ^ 2) := by
      have : 0 ≤ 1 / (6 * X ^ 2) := by positivity
      linarith
    rw [abs_of_nonneg hnn]
    have : 0 ≤ 1 / (2 * X) := by positivity
    linarith
  have h1_le : (1 : ℝ) ≤ (1e-6 : ℝ) * X := by
    have : (1e6 : ℝ) ≤ X := le_trans (by linarith [Real.add_one_le_exp (9e8 : ℝ)]) hX
    linarith
  have htri : |psi2Zeta X - X / 6| ≤
      |psi2Zeta X - (X - 1) / 6 * (1 - 1 / X) ^ 2| + |(X - 1) / 6 * (1 - 1 / X) ^ 2 - X / 6| := by
    have := abs_add_le (psi2Zeta X - (X - 1) / 6 * (1 - 1 / X) ^ 2) ((X - 1) / 6 * (1 - 1 / X) ^ 2 - X / 6)
    simpa [sub_add_sub_cancel] using this
  linarith

/- ### 8. Orthogonality mod 8, second finite difference, and explicit PNT for `p ≡ 5 (mod 8)` -/

lemma abs_psi2Mod8Five_sub_le {X : ℝ} (hX : Real.exp (9e8 : ℝ) ≤ X) :
    |psi2Mod8Five X - X / 24| ≤ (2e-6 : ℝ) * X := by
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hX1 : 1 ≤ X := le_trans (by linarith [Real.add_one_le_exp (9e8 : ℝ)]) hX
  have hz := abs_psi2Zeta_sub_le hX
  have hc1 := abs_psi2Char_le χm4 χm4_ne_one (fun n => (χm4_real_vals n).1)
    (fun s h1 h2 => LFunction_χm4_bound h1 h2) hX
  have hc2 := abs_psi2Char_le χ8 χ8_ne_one (fun n => (χ8_real_vals n).1)
    (fun s h1 h2 => LFunction_χ8_bound h1 h2) hX
  have hc3 := abs_psi2Char_le χm8 χm8_ne_one (fun n => (χm8_real_vals n).1)
    (fun s h1 h2 => LFunction_χm8_bound h1 h2) hX
  -- Even prime powers contribution
  let evenSum : ℝ := ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
    if Even n then (1 / 4 : ℝ) * Λ n * ((1 / 2 : ℝ) * (1 - (n : ℝ) / X) ^ 2) else 0
  have heq_mod8 : psi2Mod8Five X =
      (1 / 4 : ℝ) * (psi2Zeta X + psi2Char χm4 X - psi2Char χ8 X - psi2Char χm8 X) - evenSum := by
    unfold psi2Mod8Five psi2Zeta psi2Char
    simp only [evenSum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hmod : n % 4 = (n % 8) % 4 := by omega
    have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
    have h2 : n % 2 = (n % 8) % 2 := by omega
    rw [χm4_nat_apply, χ8_nat_apply, χm8_nat_apply, hmod]
    simp only [Nat.even_iff, h2]
    interval_cases (n % 8) <;> norm_num <;> ring
  have heven_nn : 0 ≤ evenSum := by
    refine Finset.sum_nonneg fun n _ => ?_
    split_ifs
    · exact mul_nonneg (mul_nonneg (by norm_num) ArithmeticFunction.vonMangoldt_nonneg) (by positivity)
    · exact le_rfl
  have heven_le : evenSum ≤ Real.log X := by
    let K := Nat.log 2 ⌊X⌋₊
    have hsub : (Finset.Icc 1 ⌊X⌋₊).filter (fun n => Even n ∧ Λ n ≠ 0) ⊆
        (Finset.Icc 1 K).image (fun k => 2 ^ k) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at hn ⊢
      have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn.2.2
      rcases hpp with ⟨p, k, hp_prime, hk_pos, rfl⟩
      have hp_nat : p.Prime := Nat.prime_iff.mpr hp_prime
      have h2dvd : 2 ∣ p ^ k := even_iff_two_dvd.mp hn.2.1
      have hp2 : p = 2 :=
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_nat).mp
          (Nat.prime_two.dvd_of_dvd_pow h2dvd)).symm
      subst hp2
      refine ⟨k, ⟨hk_pos, ?_⟩, rfl⟩
      exact Nat.le_log_of_pow_le (by decide) hn.1.2
    have hsum1 : evenSum ≤ ∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n => Even n ∧ Λ n ≠ 0), Real.log 2 := by
      have hrew : evenSum = ∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n => Even n ∧ Λ n ≠ 0),
          (1 / 4 : ℝ) * Λ n * ((1 / 2 : ℝ) * (1 - (n : ℝ) / X) ^ 2) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases he : Even n
        · by_cases hL : Λ n = 0
          · simp [he, hL]
          · simp [he, hL]
        · simp [he]
      rw [hrew]
      refine Finset.sum_le_sum fun n hn => ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn.2.2
      rcases hpp with ⟨p, k, hp_prime, hk_pos, rfl⟩
      have hp_nat : p.Prime := Nat.prime_iff.mpr hp_prime
      have hp2 : p = 2 :=
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_nat).mp
          (Nat.prime_two.dvd_of_dvd_pow (even_iff_two_dvd.mp hn.2.1))).symm
      subst hp2
      have hΛ : Λ (2 ^ k) = Real.log 2 := by
        rw [ArithmeticFunction.vonMangoldt_apply_pow hk_pos.ne',
            ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
        norm_num
      rw [hΛ]
      have hleX : ((2 ^ k : ℕ) : ℝ) ≤ X := le_trans (Nat.cast_le.mpr hn.1.2) (Nat.floor_le hX_pos.le)
      have hfrac_le : ((2 ^ k : ℕ) : ℝ) / X ≤ 1 := (div_le_one hX_pos).mpr hleX
      have hfrac_nn : 0 ≤ ((2 ^ k : ℕ) : ℝ) / X := by positivity
      have hsq : (1 - ((2 ^ k : ℕ) : ℝ) / X) ^ 2 ≤ 1 := by nlinarith
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith
    calc evenSum ≤ ∑ _n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n => Even n ∧ Λ n ≠ 0), Real.log 2 := hsum1
      _ ≤ ∑ _n ∈ (Finset.Icc 1 K).image (fun k => 2 ^ k), Real.log 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.log_nonneg (by norm_num)
      _ = (((Finset.Icc 1 K).image (fun k => 2 ^ k)).card : ℝ) * Real.log 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * Real.log 2 := by
          have hcard : ((Finset.Icc 1 K).image (fun k => 2 ^ k)).card ≤ K :=
            Finset.card_image_le.trans (by simp)
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Real.log_nonneg (by norm_num))
      _ ≤ Real.log X := by
          have hpow : (2 : ℕ) ^ K ≤ ⌊X⌋₊ := by
            by_cases hfl : ⌊X⌋₊ = 0
            · have h1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX1)
              omega
            · exact Nat.pow_log_le_self 2 hfl
          have hpowR : (2 : ℝ) ^ K ≤ X := by
            have : ((2 ^ K : ℕ) : ℝ) ≤ (⌊X⌋₊ : ℝ) := Nat.cast_le.mpr hpow
            have hfl := Nat.floor_le hX_pos.le
            push_cast at this; linarith
          have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ K) hpowR
          rwa [Real.log_pow] at hlog
  have hlogX_small : Real.log X ≤ (1e-7 : ℝ) * X := by
    have hT_ge : (9e8 : ℝ) ≤ Real.log X := by
      have := Real.log_le_log (Real.exp_pos _) hX; rwa [Real.log_exp] at this
    have h1 : (Real.log X) ^ 2 / 2 ≤ X := by
      have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ Real.log X) 3
      rw [Real.exp_log hX_pos] at hsum
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    nlinarith
  rw [heq_mod8]
  rw [abs_le] at hz hc1 hc2 hc3 ⊢
  constructor <;> linarith

lemma pi_mod8_five_ge (X : ℝ) (hX : Real.exp (10 ^ 9 : ℝ) ≤ X) :
    0.85 * X / (4 * Real.log X) ≤
      (((Finset.range (⌊X⌋₊ + 1)).filter fun p => p.Prime ∧ p % 8 = 5).card : ℝ) := by
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hX1 : 1 ≤ X := le_trans (by linarith [Real.add_one_le_exp (10 ^ 9 : ℝ)]) hX
  set Y : ℝ := X / 1.1 with hY_def
  set δ : ℝ := 0.05 * Y with hδ_def
  have hY_ge : Real.exp (9e8 : ℝ) ≤ Y := by
    have h1 : Real.exp (9e8 : ℝ) * 1.1 ≤ Real.exp (10 ^ 9 : ℝ) := by
      have he1 : (1.1 : ℝ) ≤ Real.exp (1e8 : ℝ) := by linarith [Real.add_one_le_exp (1e8 : ℝ)]
      calc Real.exp (9e8 : ℝ) * 1.1 ≤ Real.exp (9e8 : ℝ) * Real.exp (1e8 : ℝ) :=
            mul_le_mul_of_nonneg_left he1 (Real.exp_pos _).le
        _ = Real.exp (10 ^ 9 : ℝ) := by rw [← Real.exp_add]; congr 1; norm_num
    rw [hY_def, le_div_iff₀ (by norm_num)]
    exact le_trans h1 hX
  have hY_pos : 0 < Y := lt_of_lt_of_le (Real.exp_pos _) hY_ge
  have hY1_ge : Real.exp (9e8 : ℝ) ≤ Y + δ := by linarith only [hY_ge, show 0 < δ by positivity]
  have hY2_eq : Y + 2 * δ = X := by rw [hδ_def, hY_def]; ring
  have hY2_ge : Real.exp (9e8 : ℝ) ≤ Y + 2 * δ := by linarith only [hY1_ge, show 0 < δ by positivity]
  -- Second finite difference on S₂(Z) = 2 * Z^2 * psi2Mod8Five Z
  let S2 : ℝ → ℝ := fun Z => 2 * Z ^ 2 * psi2Mod8Five Z
  have hS2_eq : ∀ Z : ℝ, 0 < Z → Z ≤ X →
      S2 Z = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, if n % 8 = 5 then Λ n * (max (Z - (n : ℝ)) 0) ^ 2 else 0 := by
    intro Z hZ_pos hZX
    simp only [S2, psi2Mod8Five, Finset.mul_sum]
    have hsub : Finset.Icc 1 ⌊Z⌋₊ ⊆ Finset.Icc 1 ⌊X⌋₊ :=
      Finset.Icc_subset_Icc_right (Nat.floor_mono hZX)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hnZ : (n : ℝ) ≤ Z := le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2) (Nat.floor_le hZ_pos.le)
      split_ifs
      · rw [max_eq_left (by linarith)]
        field_simp [hZ_pos.ne']
      · ring
    · intro n hn hnot
      have hgt : Z < (n : ℝ) := by
        by_contra hle; push Not at hle
        exact hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, (Nat.le_floor_iff hZ_pos.le).mpr hle⟩)
      split_ifs
      · rw [max_eq_right (by linarith)]; ring
      · rfl
  let psi5 : ℝ := ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, if n % 8 = 5 then Λ n else 0
  have hdiff_le : S2 (Y + 2 * δ) - 2 * S2 (Y + δ) + S2 Y ≤ 2 * δ ^ 2 * psi5 := by
    rw [hS2_eq (Y + 2 * δ) (by positivity) (by linarith),
        hS2_eq (Y + δ) (by positivity) (by linarith),
        hS2_eq Y hY_pos (by linarith)]
    simp only [psi5, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ => ?_
    split_ifs with h5
    · have hwt : (max (Y + 2 * δ - (n : ℝ)) 0) ^ 2 - 2 * (max (Y + δ - (n : ℝ)) 0) ^ 2 +
          (max (Y - (n : ℝ)) 0) ^ 2 ≤ 2 * δ ^ 2 := by
        by_cases h1 : (n : ℝ) ≤ Y
        · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
          linarith
        · by_cases h2 : (n : ℝ) ≤ Y + δ
          · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
            nlinarith
          · by_cases h3 : (n : ℝ) ≤ Y + 2 * δ
            · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
              nlinarith
            · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
              nlinarith
      have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
      nlinarith
    · linarith
  -- Lower bound S2 (Y + 2δ) - 2 S2 (Y + δ) + S2 Y using abs_psi2Mod8Five_sub_le
  have hS2_approx : ∀ Z : ℝ, Real.exp (9e8 : ℝ) ≤ Z →
      |S2 Z - Z ^ 3 / 12| ≤ (4e-6 : ℝ) * Z ^ 3 := by
    intro Z hZ
    have hZ_pos : 0 < Z := lt_of_lt_of_le (Real.exp_pos _) hZ
    have h := abs_psi2Mod8Five_sub_le hZ
    have heq : S2 Z - Z ^ 3 / 12 = 2 * Z ^ 2 * (psi2Mod8Five Z - Z / 24) := by simp [S2]; ring
    rw [heq, abs_mul, abs_of_pos (by positivity : 0 < 2 * Z ^ 2)]
    nlinarith [sq_nonneg Z]
  have ha0 := abs_le.mp (hS2_approx Y hY_ge)
  have ha1 := abs_le.mp (hS2_approx (Y + δ) hY1_ge)
  have ha2 := abs_le.mp (hS2_approx (Y + 2 * δ) hY2_ge)
  have hmain_id : (Y + 2 * δ) ^ 3 / 12 - 2 * ((Y + δ) ^ 3 / 12) + Y ^ 3 / 12 =
      (Y + δ) * δ ^ 2 / 2 := by ring
  have hpsi5_ge : 0.90 * (X / 4) ≤ psi5 := by
    have hlow : (Y + δ) * δ ^ 2 / 2 - (4e-6 : ℝ) * ((Y + 2 * δ) ^ 3 + 2 * (Y + δ) ^ 3 + Y ^ 3) ≤
        2 * δ ^ 2 * psi5 := by linarith
    have hY_expr : (Y + 2 * δ) ^ 3 + 2 * (Y + δ) ^ 3 + Y ^ 3 = (1.1 ^ 3 + 2 * 1.05 ^ 3 + 1) * Y ^ 3 := by
      rw [hδ_def]; ring
    have hδ_sq : 2 * δ ^ 2 = 0.005 * Y ^ 2 := by rw [hδ_def]; ring
    have hmain_Y : (Y + δ) * δ ^ 2 / 2 = (1.05 / 4) * (0.005 * Y ^ 2) * Y := by rw [hδ_def]; ring
    rw [hY_expr, hδ_sq, hmain_Y] at hlow
    have hdiv : 0.90 * (X / 4) * (0.005 * Y ^ 2) ≤ (0.005 * Y ^ 2) * psi5 := by
      have hX_Y : X = 1.1 * Y := by rw [hY_def]; ring
      rw [hX_Y]
      nlinarith [pow_pos hY_pos 3]
    exact le_of_mul_le_mul_left (by linarith) (by positivity : 0 < 0.005 * Y ^ 2)
  -- Convert psi5 to theta5 using Chebyshev.psi_sub_theta_le
  let theta5 : ℝ := ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, if n.Prime ∧ n % 8 = 5 then Real.log n else 0
  have hpsi_sub_theta5 : psi5 - theta5 ≤ 2 * Real.sqrt X * Real.log X := by
    have hle : psi5 - theta5 ≤ Chebyshev.psi X - Chebyshev.theta X := by
      rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
      have hpsi_0 : psi5 = ∑ n ∈ Finset.Icc 0 ⌊X⌋₊, if n % 8 = 5 then Λ n else 0 := by
        refine Finset.sum_subset (Finset.Icc_subset_Icc_left (b := ⌊X⌋₊) (Nat.zero_le 1)) fun n hn hnot => ?_
        have hn0 : n = 0 := by simp only [Finset.mem_Icc] at hn hnot; omega
        subst hn0; simp
      have htheta_0 : theta5 = ∑ n ∈ Finset.Icc 0 ⌊X⌋₊, if n.Prime ∧ n % 8 = 5 then Real.log n else 0 := by
        refine Finset.sum_subset (Finset.Icc_subset_Icc_left (b := ⌊X⌋₊) (Nat.zero_le 1)) fun n hn hnot => ?_
        have hn0 : n = 0 := by simp only [Finset.mem_Icc] at hn hnot; omega
        subst hn0; simp
      rw [hpsi_0, htheta_0, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun n _ => ?_
      by_cases hp : n.Prime
      · by_cases h5 : n % 8 = 5
        · simp [hp, h5, ArithmeticFunction.vonMangoldt_apply_prime hp]
        · simp [hp, h5, ArithmeticFunction.vonMangoldt_apply_prime hp]
      · by_cases h5 : n % 8 = 5
        · simp [hp, h5]
        · simp [hp, h5, ArithmeticFunction.vonMangoldt_nonneg]
    exact hle.trans (Chebyshev.psi_sub_theta_le hX1)
  have hsqrt_small : 2 * Real.sqrt X * Real.log X ≤ 0.01 * X := by
    have hT_ge : (10 ^ 9 : ℝ) ≤ Real.log X := by
      have := Real.log_le_log (Real.exp_pos _) hX; rwa [Real.log_exp] at this
    have hsq : Real.log X ≤ 0.005 * Real.sqrt X := by
      have hhalf : Real.sqrt X = Real.exp (Real.log X / 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX_pos]; congr 1; ring
      rw [hhalf]
      have hsum := Real.sum_le_exp_of_nonneg (by linarith only [hT_ge] : 0 ≤ Real.log X / 2) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      nlinarith only [hT_ge, hsum]
    have hsq_mul : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX_pos.le
    nlinarith only [hsq, hsq_mul, Real.sqrt_nonneg X]
  have htheta5_ge : 0.85 * (X / 4) ≤ theta5 := by
    linarith only [hpsi5_ge, hpsi_sub_theta5, hsqrt_small, hX_pos]
  -- Convert theta5 to pi5 * log X
  have htheta5_le : theta5 ≤
      (((Finset.range (⌊X⌋₊ + 1)).filter fun p => p.Prime ∧ p % 8 = 5).card : ℝ) * Real.log X := by
    have hrew : theta5 = ∑ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 8 = 5), Real.log p := by
      simp only [theta5, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · intro ⟨⟨_, hle⟩, hp, h5⟩; exact ⟨Nat.lt_succ_of_le hle, hp, h5⟩
      · intro ⟨hlt, hp, h5⟩; exact ⟨⟨hp.one_le, Nat.lt_succ_iff.mp hlt⟩, hp, h5⟩
    rw [hrew]
    calc ∑ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 8 = 5), Real.log p
        ≤ ∑ _p ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 8 = 5), Real.log X := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [Finset.mem_filter, Finset.mem_range] at hp
          have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.2.1.pos
          have hp_le : (p : ℝ) ≤ X :=
            le_trans (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hp.1)) (Nat.floor_le hX_pos.le)
          exact Real.log_le_log hp_pos hp_le
      _ = (((Finset.range (⌊X⌋₊ + 1)).filter fun p => p.Prime ∧ p % 8 = 5).card : ℝ) * Real.log X := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hlogX_pos : 0 < Real.log X := by
    have h1 := Real.log_le_log (Real.exp_pos _) hX; rw [Real.log_exp] at h1; linarith only [h1]
  rw [div_le_iff₀ (by positivity : 0 < 4 * Real.log X)]
  linarith only [htheta5_ge, htheta5_le]

end

end PNTMod8

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R1_H1_R1.H1 :=
  PNTMod8.pi_mod8_five_ge
