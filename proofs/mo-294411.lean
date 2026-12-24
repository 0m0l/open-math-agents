import OMAStatements.S_mo_294411
import Mathlib
-- Credit: @pankajarm
open MeasureTheory Module

lemma vol_lower (m : ℕ) [NeZero m] (b : Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (hb : ∀ v ∈ Submodule.span ℤ (Set.range b), v ≠ 0 → 2 ≤ ‖v‖) :
    ENNReal.ofReal (√Real.pi ^ m / Real.Gamma (m / 2 + 1)) ≤
      volume (ZSpan.fundamentalDomain b) := by
  by_contra h
  push Not at h
  have fund := ZSpan.isAddFundamentalDomain' b (volume : Measure (EuclideanSpace ℝ (Fin m)))
  have hc : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    have h1 : ((Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin m)))).Countable := by
      rw [← Fintype.range_linearCombination]
      exact Set.countable_range _
    exact h1.to_subtype
  have hball := EuclideanSpace.volume_ball (Fin m) (0 : EuclideanSpace ℝ (Fin m)) 2
  simp only [Fintype.card_fin] at hball
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (μ := volume) (s := Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 2) fund
    (fun x hx => by simpa using hx) (convex_ball _ _) (by
      rw [hball, finrank_euclideanSpace, Fintype.card_fin, mul_comm]
      have : (2 : ENNReal) ^ m = ENNReal.ofReal 2 ^ m := by simp
      rw [this]
      gcongr
      · simp)
  have := hb x x.2 (by simpa using hx0)
  simp at hx
  linarith

lemma lam_formula (lam : ℕ → ℝ) (h0 : lam 0 = 1) (h : ∀ n, lam (n + 24) = lam n / 2 ^ n) :
    ∀ k, lam (24 * k) = ((2 : ℝ) ^ (12 * k * (k - 1)))⁻¹ := by
  intro k
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [show 24 * (k + 1) = 24 * k + 24 by ring, h, ih, div_eq_mul_inv, ← mul_inv, ← pow_add]
    congr 2
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      ring

theorem laminated_no_period : ∀ (lam : ℕ → ℝ)
      (b : (n : ℕ) → Basis (Fin (n + 24)) ℝ (EuclideanSpace ℝ (Fin (n + 24)))),
      lam 0 = 1 →
      (∀ n, lam (n + 24) = (volume (ZSpan.fundamentalDomain (b n))).toReal ^ 2) →
      (∀ n, ∀ v ∈ Submodule.span ℤ (Set.range (b n)), v ≠ 0 → 2 ≤ ‖v‖) →
      ¬ ∀ n, lam (n + 24) = lam n / 2 ^ n := by
  intro lam b h0 hvol hb hrec
  have hf := lam_formula lam h0 hrec 20
  have hv := hvol 456
  rw [show 24 * 20 = 456 + 24 by norm_num] at hf
  rw [hf] at hv
  have hl := vol_lower (456 + 24) (b 456) (hb 456)
  set F := volume (ZSpan.fundamentalDomain (b 456))
  have hpos : 0 ≤ F.toReal := ENNReal.toReal_nonneg
  have hF : F.toReal = ((2 : ℝ) ^ 2280)⁻¹ := by
    have h2 : F.toReal ^ 2 = (((2 : ℝ) ^ 2280)⁻¹) ^ 2 := by
      rw [← hv, inv_pow, ← pow_mul, show 12 * 20 * (20 - 1) = 2280 * 2 by norm_num]
    exact (pow_left_inj₀ hpos (by positivity) (by norm_num)).mp h2
  have hne : F ≠ ⊤ := by
    intro ht
    have h4 : (0:ℝ) < ((2:ℝ)^2280)⁻¹ := by positivity
    rw [← hF, ht] at h4
    simp at h4
  have hle := (ENNReal.ofReal_le_iff_le_toReal hne).mp hl
  rw [hF] at hle
  have hG : Real.Gamma (((456 + 24 : ℕ) : ℝ) / 2 + 1) = ((Nat.factorial 240 : ℕ) : ℝ) := by
    rw [show (((456 + 24 : ℕ) : ℝ) / 2 + 1) = ((240 : ℕ) : ℝ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial]
  rw [hG] at hle
  have hsq : √Real.pi ^ (456 + 24) = Real.pi ^ 240 := by
    rw [show 456 + 24 = 2 * 240 by norm_num, pow_mul, Real.sq_sqrt Real.pi_pos.le]
  rw [hsq] at hle
  have hpi : (1 : ℝ) ≤ Real.pi ^ 240 := one_le_pow₀ (by linarith [Real.pi_gt_three])
  have hfac : ((Nat.factorial 240) : ℝ) ≤ (2 : ℝ) ^ 1920 := by
    have : Nat.factorial 240 ≤ 2 ^ 1920 := by
      calc Nat.factorial 240 ≤ 240 ^ 240 := Nat.factorial_le_pow 240
        _ ≤ 256 ^ 240 := Nat.pow_le_pow_left (by norm_num) _
        _ = 2 ^ 1920 := by rw [show 256 = 2 ^ 8 by norm_num, ← pow_mul]
    exact_mod_cast this
  have hfpos : (0 : ℝ) < (Nat.factorial 240) := by exact_mod_cast Nat.factorial_pos 240
  have : ((2 : ℝ) ^ 1920)⁻¹ ≤ Real.pi ^ 240 / (Nat.factorial 240) := by
    rw [div_eq_mul_inv]
    calc ((2 : ℝ) ^ 1920)⁻¹ ≤ ((Nat.factorial 240) : ℝ)⁻¹ := inv_anti₀ hfpos hfac
      _ ≤ Real.pi ^ 240 * ((Nat.factorial 240) : ℝ)⁻¹ := le_mul_of_one_le_left (by positivity) hpi
  have h3 : ((2 : ℝ) ^ 2280)⁻¹ < ((2 : ℝ) ^ 1920)⁻¹ := by
    apply inv_strictAnti₀ (by positivity)
    exact pow_lt_pow_right₀ (by norm_num) (by norm_num)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_294411.main := laminated_no_period
