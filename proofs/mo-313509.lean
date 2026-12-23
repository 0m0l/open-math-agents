import OMAStatements.S_mo_313509

-- Problem: Quantum versus classical communication complexity
-- Upstream: formal-conjectures statements/mo-313509.lean:0 (declaration OMA.S_mo_313509.main)
-- Credit: @conwaypc98-netizen (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Matrix OMA.S_mo_313509
open scoped BigOperators

private lemma phased_mul_phased {n : ℕ} (x y : Register n → ℝ)
    (hx : ∀ a, (x a) ^ 2 = 1) (hy : ∀ a, (y a) ^ 2 = 1) :
    phased x y * phased x y = 1 := by
  unfold phased
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with a
  have h1 : (x a * y a) * (x a * y a) = (x a) ^ 2 * (y a) ^ 2 := by ring
  rw [h1, hx a, hy a, mul_one]

private lemma phased_transpose {n : ℕ} (x y : Register n → ℝ) :
    (phased x y)ᵀ = phased x y := by
  unfold phased
  exact Matrix.diagonal_transpose _

private lemma branch_sq_sum {n : ℕ} (x y : Register n → ℝ) (b : ZMod 2)
    (hx : ∀ a, (x a) ^ 2 = 1) (hy : ∀ a, (y a) ^ 2 = 1) :
    ∑ i : Index n, (branch x y b i) ^ 2 = (n + 1 : ℝ) := by
  have hterm : ∀ i : Index n, (branch x y b i) ^ 2 = 1 := by
    intro i
    unfold branch
    have h1 : (x (b, i) * y (b, i)) ^ 2 = (x (b, i)) ^ 2 * (y (b, i)) ^ 2 := by ring
    rw [h1, hx (b, i), hy (b, i), mul_one]
  simp [hterm, ZMod.card]

private lemma mulVec_sq_sum {n : ℕ} (H : Matrix (Index n) (Index n) ℝ)
    (hH : Hᵀ * H = 1) (v : Index n → ℝ) :
    ∑ i : Index n, ((H *ᵥ v) i) ^ 2 = ∑ i : Index n, (v i) ^ 2 := by
  have h1 : ∑ i : Index n, ((H *ᵥ v) i) ^ 2 = dotProduct (H *ᵥ v) (H *ᵥ v) := by
    simp [dotProduct, sq]
  have h2 : ∑ i : Index n, (v i) ^ 2 = dotProduct v v := by
    simp [dotProduct, sq]
  rw [h1, h2, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hH,
    Matrix.vecMul_one]

theorem OMA.solution : type_of% @OMA.S_mo_313509.main := by
  constructor
  · intro n H x y hH hx hy
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have h2pos : (0 : ℝ) < 2 * (n + 1 : ℝ) := by positivity
    have hph : phased x y * phased x y = 1 := phased_mul_phased x y hx hy
    have htr : (phased x y)ᵀ = phased x y := phased_transpose x y
    have hsq : (1 / Real.sqrt (2 * (n + 1 : ℝ))) * (1 / Real.sqrt (2 * (n + 1 : ℝ))) =
        1 / (2 * (n + 1 : ℝ)) := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt h2pos)]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · unfold message
      rw [Matrix.transpose_smul, htr, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, hph]
    · unfold message
      rw [Matrix.transpose_smul, htr, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, hph]
    · intro a b
      simp only [erase, Equiv.coe_fn_symm_mk, phased, Matrix.diagonal_apply]
      have hiff : a = b + a ↔ b = 0 := by
        constructor
        · intro h
          have : 0 + a = b + a := by simpa using h
          exact (add_right_cancel this).symm
        · intro h
          simp [h]
      simp [hiff]
    · unfold weight
      exact div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)
    · unfold weight
      exact div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)
    · unfold weight
      rw [← add_div, ← Finset.sum_add_distrib]
      have hsum :
          ∑ i : Index n,
            ((branch x y 0 i + 1 * (H *ᵥ branch x y 1) i) ^ 2 +
              (branch x y 0 i + -1 * (H *ᵥ branch x y 1) i) ^ 2) =
          2 * (∑ i : Index n, (branch x y 0 i) ^ 2) +
          2 * (∑ i : Index n, ((H *ᵥ branch x y 1) i) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, mulVec_sq_sum H hH, branch_sq_sum x y 0 hx hy, branch_sq_sum x y 1 hx hy]
      have hne : (n + 1 : ℝ) ≠ 0 := ne_of_gt hpos
      field_simp [hne]
      ring
    · unfold weight correlation
      rw [← sub_div, ← Finset.sum_sub_distrib]
      have hsum :
          ∑ i : Index n,
            ((branch x y 0 i + 1 * (H *ᵥ branch x y 1) i) ^ 2 -
              (branch x y 0 i + -1 * (H *ᵥ branch x y 1) i) ^ 2) =
          4 * ∑ i : Index n, branch x y 0 i * (H *ᵥ branch x y 1) i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum]
      have hne : (n + 1 : ℝ) ≠ 0 := ne_of_gt hpos
      field_simp [hne]
  · intro n x y mask σ
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hsum :
        (∑ i : Index n, if x i + mask i = y (σ i) then (1 : ℝ) else -1) =
          (n + 1 : ℝ) - 2 * (maskedDistance x y mask σ : ℝ) := by
      have hrew : ∀ i : Index n,
          (if x i + mask i = y (σ i) then (1 : ℝ) else -1) =
            1 - (if x i + mask i ≠ y (σ i) then (2 : ℝ) else 0) := by
        intro i
        by_cases h : x i + mask i = y (σ i)
        · simp [h]
        · simp [h]; norm_num
      simp_rw [hrew]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        mul_one, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
      unfold maskedDistance
      push_cast
      ring
    have heq : bareWeight x y mask σ =
        ((n + 1 : ℝ) - 2 * (maskedDistance x y mask σ : ℝ)) ^ 2 / (n + 1 : ℝ) ^ 3 := by
      unfold bareWeight
      rw [hsum]
    refine ⟨heq, ?_⟩
    rw [heq]
    have hcard_le : (maskedDistance x y mask σ : ℝ) ≤ (n + 1 : ℝ) := by
      unfold maskedDistance
      have h1 : (Finset.univ.filter fun i : Index n => x i + mask i ≠ y (σ i)).card ≤
          (Finset.univ : Finset (Index n)).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_univ, ZMod.card] at h1
      exact_mod_cast h1
    have hcard_nonneg : (0 : ℝ) ≤ (maskedDistance x y mask σ : ℝ) := Nat.cast_nonneg _
    have hsq_le : ((n + 1 : ℝ) - 2 * (maskedDistance x y mask σ : ℝ)) ^ 2 ≤ (n + 1 : ℝ) ^ 2 := by
      nlinarith
    have h3pos : (0 : ℝ) < (n + 1 : ℝ) ^ 3 := by positivity
    rw [div_le_div_iff₀ h3pos hpos]
    nlinarith [hsq_le, hpos]
