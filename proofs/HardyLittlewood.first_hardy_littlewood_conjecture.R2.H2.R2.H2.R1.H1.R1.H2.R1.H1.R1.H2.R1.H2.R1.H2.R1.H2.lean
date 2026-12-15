import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step HardyLittlewood.first_hardy_littlewood_conjecture.R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction
-- HardyLittlewood.first_hardy_littlewood_conjecture.R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1

/-!
# Elementary AP-count and small-`n` remainder bound

For fixed `W, c₁, c₂, r` and `U = ⌊N^(1/4)⌋ + 1`, each `(b, d)` term of the sum is bounded as follows.

* Chinese remainder theorem (`Nat.Coprime (b * d) W`): the conditions `n ≡ r (mod W)` and
  `b * d ∣ n + c₁` cut out one residue class mod `W * b * d`. Its count in `(0, N]` is within `1`
  of `N / (W * b * d)` (`count_class`).
* The solutions with `n + c₁ ≤ U` number `B` with `B * (b * d) ≤ U` (`small_count`).
* For a prime power `b` (otherwise `Λ b = 0`), `φ(b * d) ≥ φ(b) φ(d) ≥ b / 2`, so
  `b * d / φ(b * d) ≤ 2 d ≤ 2 U`.
* `Λ b ≤ log U` and `Λ (n + c₂) ≤ log (U + c₂)`.

So each term is at most `log U * (3 U + c₂ + U log (U + c₂))`, and the whole expression is
`O(W U³ log² U / N) = O(W log² N / N^(1/4)) → 0` (`final_bound`).
-/

open Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius

namespace OMAStepHLTypeIbSmall

/-- Count of a residue class in `(0, N]` is within `1` of `N / m`. -/
theorem count_class (N m : ℕ) (hm : 0 < m) (a : ℕ) :
    |((((Finset.Ioc 0 N).filter (fun n => n ≡ a [MOD m])).card : ℕ) : ℝ) - (N : ℝ) / m| ≤ 1 := by
  have h := Nat.Ioc_filter_modEq_card 0 N hm a
  set x : ℚ := ((N : ℚ) - a) / m
  set y : ℚ := ((0 : ℕ) - (a : ℚ)) / m
  have hxy : x - y = (N : ℚ) / m := by
    simp only [x, y]; push_cast; ring
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  have h3 := Int.floor_le y
  have h4 := Int.lt_floor_add_one y
  have hk : (0 : ℤ) ≤ ⌊x⌋ - ⌊y⌋ := by
    have hN : (0 : ℚ) ≤ (N : ℚ) / m := by positivity
    have : ((⌊x⌋ - ⌊y⌋ : ℤ) : ℚ) > -1 := by push_cast; linarith
    have : (-1 : ℤ) < ⌊x⌋ - ⌊y⌋ := by exact_mod_cast this
    omega
  rw [max_eq_left hk] at h
  have hq : |(((Finset.Ioc 0 N).filter (fun n => n ≡ a [MOD m])).card : ℚ) - (N : ℚ) / m| ≤ 1 := by
    have hc : (((Finset.Ioc 0 N).filter (fun n => n ≡ a [MOD m])).card : ℚ) =
        ((⌊x⌋ - ⌊y⌋ : ℤ) : ℚ) := by exact_mod_cast h
    rw [hc, abs_le]; push_cast; constructor <;> linarith
  have : |(((Finset.Ioc 0 N).filter (fun n => n ≡ a [MOD m])).card : ℝ) - (N : ℝ) / m| =
      ((|(((Finset.Ioc 0 N).filter (fun n => n ≡ a [MOD m])).card : ℚ) - (N : ℚ) / m| : ℚ) : ℝ) := by
    push_cast; rfl
  rw [this]; exact_mod_cast hq

/-- Chinese remainder: the two congruence conditions form one residue class mod `W * M`. -/
theorem crt_class (W M c : ℕ) (hW : 0 < W) (hM : 0 < M) (hcop : Nat.Coprime W M) (r : ZMod W) :
    ∃ a : ℕ, ∀ n : ℕ, ((n : ZMod W) = r ∧ M ∣ (n + c)) ↔ n ≡ a [MOD W * M] := by
  have : NeZero W := ⟨hW.ne'⟩
  have : NeZero M := ⟨hM.ne'⟩
  have : NeZero (W * M) := ⟨(Nat.mul_pos hW hM).ne'⟩
  let e : ZMod (W * M) ≃+* ZMod W × ZMod M := ZMod.chineseRemainder hcop
  let z : ZMod (W * M) := e.symm (r, -(c : ZMod M))
  refine ⟨z.val, fun n => ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ← e.injective.eq_iff]
  have he : e (n : ZMod (W * M)) = ((n : ZMod W), (n : ZMod M)) := by
    rw [map_natCast]; rfl
  rw [he, RingEquiv.apply_symm_apply, Prod.mk.injEq]
  have hd : M ∣ (n + c) ↔ (n : ZMod M) = -(c : ZMod M) := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  rw [hd]

/-- Small solutions: `B * M ≤ U`. -/
theorem small_count (N U M c : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.Ioc 0 N).filter (fun n : ℕ => P n ∧ n + c ≤ U ∧ M ∣ (n + c))).card * M ≤ U := by
  have hle : ((Finset.Ioc 0 N).filter (fun n : ℕ => P n ∧ n + c ≤ U ∧ M ∣ (n + c))).card ≤
      ((Finset.Ioc 0 U).filter (fun x => M ∣ x)).card := by
    apply Finset.card_le_card_of_injOn (fun n => n + c)
    · intro n hn
      simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq] at hn
      simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq]
      refine ⟨⟨by omega, hn.2.2.1⟩, hn.2.2.2⟩
    · intro x _ y _ hxy; simpa using hxy
  rw [Nat.Ioc_filter_dvd_card_eq_div] at hle
  calc _ ≤ U / M * M := Nat.mul_le_mul_right _ hle
    _ ≤ U := Nat.div_mul_le_self U M

/-- Prime powers: `b ≤ 2 φ(b)`. -/
theorem le_two_totient {b : ℕ} (hb : IsPrimePow b) : b ≤ 2 * b.totient := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff b).mp hb
  rw [Nat.totient_prime_pow hp hk]
  have hp2 := hp.two_le
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  have : p ≤ 2 * (p - 1) := by omega
  calc p ^ j * p ≤ p ^ j * (2 * (p - 1)) := Nat.mul_le_mul_left _ this
    _ = 2 * (p ^ j * (p - 1)) := by ring


theorem pair_bound (W c₁ c₂ N U b d : ℕ) (hW : 0 < W) (r : ZMod W)
    (hb : b ∈ (Finset.Icc 1 U).filter (fun b => Nat.Coprime b W))
    (hd : d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W)) :
    ArithmeticFunction.vonMangoldt b *
      (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) *
          |((N + c₂ : ℕ) : ℝ) / ((W * (b * d) : ℕ) : ℝ) -
            (((Finset.Ioc 0 N).filter
              (fun n : ℕ => (n : ZMod W) = r ∧ U < n + c₁ ∧ b * d ∣ (n + c₁))).card : ℝ)| +
        (W.totient : ℝ) / (W : ℝ) *
          ∑ n ∈ (Finset.Ioc 0 N).filter
              (fun n : ℕ => (n : ZMod W) = r ∧ n + c₁ ≤ U ∧ b * d ∣ (n + c₁)),
            ArithmeticFunction.vonMangoldt (n + c₂)) ≤
      Real.log U * (3 * U + c₂ + U * Real.log (U + c₂)) := by
  simp only [Finset.mem_filter, Finset.mem_Icc] at hb hd
  obtain ⟨⟨hb1, hbU⟩, hbW⟩ := hb
  obtain ⟨⟨hd1, hdU⟩, hdW⟩ := hd
  have hU1 : (1 : ℝ) ≤ U := by exact_mod_cast le_trans hb1 hbU
  have hlogU : 0 ≤ Real.log U := Real.log_nonneg hU1
  have hc20 : (0 : ℝ) ≤ c₂ := by positivity
  have hlogUc : 0 ≤ Real.log ((U : ℝ) + c₂) := Real.log_nonneg (by linarith)
  have hRHS : 0 ≤ Real.log U * (3 * U + c₂ + U * Real.log (U + c₂)) := by positivity
  by_cases hΛ : ArithmeticFunction.vonMangoldt b = 0
  · rw [hΛ, zero_mul]; exact hRHS
  have hpp : IsPrimePow b := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ
  set M := b * d with hMdef
  have hM : 0 < M := Nat.mul_pos (by omega) (by omega)
  have hcop : Nat.Coprime W M := (Nat.Coprime.mul_left hbW hdW).symm
  -- sets
  set A := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r ∧ M ∣ (n + c₁)) with hA
  set C := (Finset.Ioc 0 N).filter
    (fun n : ℕ => (n : ZMod W) = r ∧ U < n + c₁ ∧ M ∣ (n + c₁)) with hC
  set B := (Finset.Ioc 0 N).filter
    (fun n : ℕ => (n : ZMod W) = r ∧ n + c₁ ≤ U ∧ M ∣ (n + c₁)) with hB
  have hsplit : A.card = C.card + B.card := by
    rw [hA, ← Finset.card_filter_add_card_filter_not (fun n => U < n + c₁),
      Finset.filter_filter, Finset.filter_filter]
    have e1 : (Finset.Ioc 0 N).filter
        (fun n : ℕ => ((n : ZMod W) = r ∧ M ∣ n + c₁) ∧ U < n + c₁) = C := by
      rw [hC]; apply Finset.filter_congr; intro n _; tauto
    have e2 : (Finset.Ioc 0 N).filter
        (fun n : ℕ => ((n : ZMod W) = r ∧ M ∣ n + c₁) ∧ ¬ U < n + c₁) = B := by
      rw [hB]; apply Finset.filter_congr; intro n _; simp only [not_lt]; tauto
    rw [e1, e2]
  -- CRT count
  obtain ⟨a, ha⟩ := crt_class W M c₁ hW hM hcop r
  have hAeq : A = (Finset.Ioc 0 N).filter (fun n => n ≡ a [MOD W * M]) := by
    rw [hA]; congr 1; ext n; exact ha n
  have hAcount : |(A.card : ℝ) - (N : ℝ) / ((W * M : ℕ) : ℝ)| ≤ 1 := by
    rw [hAeq]; exact count_class N (W * M) (Nat.mul_pos hW hM) a
  -- small count
  have hBM : B.card * M ≤ U := small_count N U M c₁ (fun n => (n : ZMod W) = r)
  -- totient facts
  have hφM : 0 < M.totient := Nat.totient_pos.mpr hM
  have hMφ : M ≤ 2 * d * M.totient := by
    have h1 := le_two_totient hpp
    have h2 := Nat.totient_super_multiplicative b d
    have h3 : 1 ≤ d.totient := Nat.totient_pos.mpr (by omega)
    calc M = b * d := rfl
      _ ≤ 2 * b.totient * d := Nat.mul_le_mul_right _ h1
      _ ≤ 2 * (b.totient * d.totient) * d := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left
          exact Nat.le_mul_of_pos_right _ h3
      _ ≤ 2 * M.totient * d := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; exact h2
      _ = 2 * d * M.totient := by ring
  -- real-valued quantities
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hφr : (1 : ℝ) ≤ M.totient := by exact_mod_cast hφM
  have hφpos : (0 : ℝ) < M.totient := by linarith
  have hWr1 : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hdU' : (d : ℝ) ≤ U := by exact_mod_cast hdU
  -- T1
  have hT1 : ((M : ℕ) : ℝ) / (M.totient : ℝ) *
      |((N + c₂ : ℕ) : ℝ) / ((W * M : ℕ) : ℝ) - (C.card : ℝ)| ≤ 3 * U + c₂ := by
    have hX : |((N + c₂ : ℕ) : ℝ) / ((W * M : ℕ) : ℝ) - (C.card : ℝ)| ≤
        1 + (c₂ : ℝ) / ((W * M : ℕ) : ℝ) + B.card := by
      have hCB : (C.card : ℝ) = A.card - B.card := by
        rw [hsplit]; push_cast; ring
      have : ((N + c₂ : ℕ) : ℝ) / ((W * M : ℕ) : ℝ) - (C.card : ℝ) =
          -((A.card : ℝ) - (N : ℝ) / ((W * M : ℕ) : ℝ)) + (c₂ : ℝ) / ((W * M : ℕ) : ℝ) + B.card := by
        rw [hCB]; push_cast; ring
      rw [this]
      have hc2 : 0 ≤ (c₂ : ℝ) / ((W * M : ℕ) : ℝ) := by positivity
      have hB0 : (0 : ℝ) ≤ B.card := by positivity
      calc _ ≤ |-((A.card : ℝ) - (N : ℝ) / ((W * M : ℕ) : ℝ)) + (c₂ : ℝ) / ((W * M : ℕ) : ℝ)| +
            |(B.card : ℝ)| := abs_add_le _ _
        _ ≤ |-((A.card : ℝ) - (N : ℝ) / ((W * M : ℕ) : ℝ))| + |(c₂ : ℝ) / ((W * M : ℕ) : ℝ)| +
            |(B.card : ℝ)| := by gcongr; exact abs_add_le _ _
        _ ≤ _ := by
          rw [abs_neg, abs_of_nonneg hc2, abs_of_nonneg hB0]; linarith
    have hfac : 0 ≤ ((M : ℕ) : ℝ) / (M.totient : ℝ) := by positivity
    calc _ ≤ ((M : ℕ) : ℝ) / (M.totient : ℝ) * (1 + (c₂ : ℝ) / ((W * M : ℕ) : ℝ) + B.card) :=
          mul_le_mul_of_nonneg_left hX hfac
      _ = (M : ℝ) / M.totient + (c₂ : ℝ) / (W * M.totient) + (B.card * M : ℕ) / M.totient := by
          push_cast; field_simp
      _ ≤ 2 * U + c₂ + U := by
          gcongr
          · rw [div_le_iff₀ hφpos]
            have : (M : ℝ) ≤ 2 * d * M.totient := by exact_mod_cast hMφ
            nlinarith
          · rw [div_le_iff₀ (by positivity)]
            have h1 : (1 : ℝ) ≤ W * M.totient := by nlinarith
            nlinarith
          · rw [div_le_iff₀ hφpos]
            have : ((B.card * M : ℕ) : ℝ) ≤ U := by exact_mod_cast hBM
            have : (0 : ℝ) ≤ U := by positivity
            nlinarith
      _ = 3 * U + c₂ := by ring
  -- T2
  have hT2 : (W.totient : ℝ) / (W : ℝ) * ∑ n ∈ B, ArithmeticFunction.vonMangoldt (n + c₂) ≤
      U * Real.log (U + c₂) := by
    have hφW : (W.totient : ℝ) / W ≤ 1 := by
      rw [div_le_one hWr]; exact_mod_cast Nat.totient_le W
    have hφW0 : 0 ≤ (W.totient : ℝ) / W := by positivity
    have hsum : ∑ n ∈ B, ArithmeticFunction.vonMangoldt (n + c₂) ≤ B.card * Real.log (U + c₂) := by
      have := Finset.sum_le_card_nsmul B (fun n => ArithmeticFunction.vonMangoldt (n + c₂))
        (Real.log (U + c₂)) (by
          intro n hn
          rw [hB, Finset.mem_filter, Finset.mem_Ioc] at hn
          calc ArithmeticFunction.vonMangoldt (n + c₂) ≤ Real.log ((n + c₂ : ℕ) : ℝ) :=
                ArithmeticFunction.vonMangoldt_le_log
            _ ≤ Real.log (U + c₂) := by
                apply Real.log_le_log (by have : 0 < n + c₂ := by omega
                                          exact_mod_cast this)
                have : n ≤ U := by omega
                push_cast; have : (n : ℝ) ≤ U := by exact_mod_cast this
                linarith)
      simpa [nsmul_eq_mul] using this
    have hBU : (B.card : ℝ) ≤ U := by
      have : B.card ≤ U := le_trans (Nat.le_mul_of_pos_right _ hM) hBM
      exact_mod_cast this
    have hsum0 : 0 ≤ ∑ n ∈ B, ArithmeticFunction.vonMangoldt (n + c₂) :=
      Finset.sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)
    calc _ ≤ 1 * ∑ n ∈ B, ArithmeticFunction.vonMangoldt (n + c₂) :=
          mul_le_mul_of_nonneg_right hφW hsum0
      _ ≤ B.card * Real.log (U + c₂) := by rw [one_mul]; exact hsum
      _ ≤ U * Real.log (U + c₂) := mul_le_mul_of_nonneg_right hBU hlogUc
  -- combine
  have hΛb : ArithmeticFunction.vonMangoldt b ≤ Real.log U := by
    calc ArithmeticFunction.vonMangoldt b ≤ Real.log b := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log U := Real.log_le_log (by exact_mod_cast (show 0 < b by omega))
          (by exact_mod_cast hbU)
  have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt b := ArithmeticFunction.vonMangoldt_nonneg
  have hT1' := hT1
  have hsum0 : 0 ≤ (W.totient : ℝ) / (W : ℝ) * ∑ n ∈ B, ArithmeticFunction.vonMangoldt (n + c₂) := by
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hT10 : 0 ≤ ((M : ℕ) : ℝ) / (M.totient : ℝ) *
      |((N + c₂ : ℕ) : ℝ) / ((W * M : ℕ) : ℝ) - (C.card : ℝ)| := by positivity
  calc _ ≤ Real.log U * ((3 * U + c₂) + U * Real.log (U + c₂)) := by
        apply mul_le_mul hΛb (add_le_add hT1 hT2) (add_nonneg hT10 hsum0) hlogU
    _ = _ := by ring


theorem sqrt_sqrt_pow_four_le (N : ℕ) : (Nat.sqrt (Nat.sqrt N)) ^ 4 ≤ N := by
  have h1 := Nat.sqrt_le' (Nat.sqrt N)
  have h2 := Nat.sqrt_le' N
  calc (Nat.sqrt (Nat.sqrt N)) ^ 4 = ((Nat.sqrt (Nat.sqrt N)) ^ 2) ^ 2 := by ring
    _ ≤ (Nat.sqrt N) ^ 2 := Nat.pow_le_pow_left h1 2
    _ ≤ N := h2

theorem le_sqrt_sqrt {k N : ℕ} (h : k * k * (k * k) ≤ N) : k ≤ Nat.sqrt (Nat.sqrt N) := by
  rw [Nat.le_sqrt, Nat.le_sqrt]; exact h

/-- The final asymptotic estimate. -/
theorem final_bound (W c₂ : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (W : ℝ) / N * ((Nat.sqrt (Nat.sqrt N) + 1 : ℕ) * (Nat.sqrt (Nat.sqrt N) + 1 : ℕ) *
        (Real.log (Nat.sqrt (Nat.sqrt N) + 1 : ℕ) *
          (3 * (Nat.sqrt (Nat.sqrt N) + 1 : ℕ) + c₂ +
            (Nat.sqrt (Nat.sqrt N) + 1 : ℕ) *
              Real.log ((Nat.sqrt (Nat.sqrt N) + 1 : ℕ) + c₂)))) < ε := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hg : Tendsto (fun x : ℝ => 32 * (W : ℝ) *
      (4 * (Real.log x ^ 1 / (1 * x + 0)) + Real.log x ^ 2 / (1 * x + 0))) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := 32 * (W : ℝ))).mul
      ((tendsto_const_nhds (x := (4 : ℝ))).mul h1 |>.add h2)
    simpa using this
  obtain ⟨X, hX⟩ := (tendsto_order.mp hg).2 ε hε |> Filter.eventually_atTop.mp
  set k : ℕ := max (max 1 c₂) ⌈X⌉₊ with hk
  filter_upwards [eventually_ge_atTop (k * k * (k * k))] with N hN
  set s := Nat.sqrt (Nat.sqrt N) with hs
  have hks : k ≤ s := le_sqrt_sqrt hN
  have hs1 : 1 ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hks
  have hc2s : c₂ ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hks
  have hXs : X ≤ 4 * (s : ℝ) := by
    have : (⌈X⌉₊ : ℝ) ≤ s := by exact_mod_cast le_trans (le_max_right _ _) hks
    have h0 : X ≤ ⌈X⌉₊ := Nat.le_ceil X
    have : (0 : ℝ) ≤ s := by positivity
    linarith
  have hs4 : (s : ℝ) ^ 4 ≤ N := by exact_mod_cast sqrt_sqrt_pow_four_le N
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hc2r : (c₂ : ℝ) ≤ s := by exact_mod_cast hc2s
  have hc20 : (0 : ℝ) ≤ c₂ := by positivity
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hs4
  have hW0 : (0 : ℝ) ≤ W := by positivity
  have hgX := hX (4 * s) hXs
  set ℓ := Real.log (4 * (s : ℝ)) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by linarith)
  have hUc : ((s + 1 : ℕ) : ℝ) = s + 1 := by push_cast; ring
  rw [hUc]
  have hlog1 : Real.log ((s : ℝ) + 1) ≤ ℓ := Real.log_le_log (by linarith) (by linarith)
  have hlog2 : Real.log ((s : ℝ) + 1 + c₂) ≤ ℓ := Real.log_le_log (by linarith) (by linarith)
  have hlog1' : 0 ≤ Real.log ((s : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hlog2' : 0 ≤ Real.log ((s : ℝ) + 1 + c₂) := Real.log_nonneg (by linarith)
  -- bound the inner factor
  have hK : Real.log ((s : ℝ) + 1) * (3 * ((s : ℝ) + 1) + c₂ +
      ((s : ℝ) + 1) * Real.log ((s : ℝ) + 1 + c₂)) ≤ 2 * s * ℓ * (4 + ℓ) := by
    have e1 : 3 * ((s : ℝ) + 1) + c₂ + ((s : ℝ) + 1) * Real.log ((s : ℝ) + 1 + c₂) ≤
        2 * s * (4 + ℓ) := by nlinarith
    have e0 : 0 ≤ 3 * ((s : ℝ) + 1) + c₂ + ((s : ℝ) + 1) * Real.log ((s : ℝ) + 1 + c₂) := by
      positivity
    calc _ ≤ ℓ * (2 * s * (4 + ℓ)) := mul_le_mul hlog1 e1 e0 hℓ0
      _ = 2 * s * ℓ * (4 + ℓ) := by ring
  have hU2 : ((s : ℝ) + 1) * ((s : ℝ) + 1) ≤ 4 * s * s := by nlinarith
  have hgval : 32 * (W : ℝ) * (4 * (Real.log (4 * s) ^ 1 / (1 * (4 * s) + 0)) +
      Real.log (4 * s) ^ 2 / (1 * (4 * s) + 0)) = 8 * W * ℓ * (4 + ℓ) / s := by
    rw [← hℓ]; field_simp; ring
  rw [hgval] at hgX
  calc (W : ℝ) / N * (((s : ℝ) + 1) * ((s : ℝ) + 1) * (Real.log ((s : ℝ) + 1) *
          (3 * ((s : ℝ) + 1) + c₂ + ((s : ℝ) + 1) * Real.log ((s : ℝ) + 1 + c₂))))
      ≤ (W : ℝ) / N * ((4 * s * s) * (2 * s * ℓ * (4 + ℓ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul hU2 hK (by positivity) (by positivity)
    _ = 8 * W * ℓ * (4 + ℓ) / s * ((s : ℝ) ^ 4 / N) := by
        field_simp; ring
    _ ≤ 8 * W * ℓ * (4 + ℓ) / s * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_one hNpos]; exact hs4
    _ < ε := by rw [mul_one]; exact hgX

end OMAStepHLTypeIbSmall

theorem OMA.solution : OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro W c₁ c₂ hW r ε hε
  filter_upwards [OMAStepHLTypeIbSmall.final_bound W c₂ ε hε] with N hN
  intro U
  set K : ℝ := Real.log U * (3 * U + c₂ + U * Real.log (U + c₂)) with hKdef
  have hU1 : (1 : ℝ) ≤ U := by
    have : 1 ≤ U := Nat.le_add_left 1 _
    exact_mod_cast this
  have hK0 : 0 ≤ K := by
    have : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg hU1
    have : 0 ≤ Real.log ((U : ℝ) + c₂) := Real.log_nonneg (by
      have : (0 : ℝ) ≤ c₂ := by positivity
      linarith)
    positivity
  have hcard : ∀ s : Finset ℕ, s ⊆ Finset.Icc 1 U → (s.card : ℝ) ≤ U := by
    intro s hs
    have := Finset.card_le_card hs
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    exact_mod_cast this
  calc _ ≤ ((W.totient : ℝ) / (N : ℝ)) *
        ∑ b ∈ (Finset.Icc 1 U).filter (fun b => Nat.Coprime b W),
          ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W), K := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum; intro b hb
        apply Finset.sum_le_sum; intro d hd
        exact OMAStepHLTypeIbSmall.pair_bound W c₁ c₂ N U b d hW r hb hd
    _ ≤ (W : ℝ) / N * (U * U * K) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have h1 := hcard _ (Finset.filter_subset (fun b => Nat.Coprime b W) (Finset.Icc 1 U))
        have hφ : (W.totient : ℝ) ≤ W := by exact_mod_cast Nat.totient_le W
        have hN0 : (0 : ℝ) ≤ N := by positivity
        apply mul_le_mul (div_le_div_of_nonneg_right hφ hN0) _ (by positivity) (by positivity)
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ hK0
        exact mul_le_mul h1 h1 (by positivity) (by positivity)
    _ < ε := hN
