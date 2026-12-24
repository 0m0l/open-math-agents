import OMAStatements.S_mo_441952
import Mathlib
open Filter Topology Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_441952.main := by
  intro n _ _ A hA hpos c hc hle x
  set B : Matrix n n ℝ := 1 - (1/c) • A with hB
  have hBT : Bᵀ = B := by
    rw [hB, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hA.eq]
  have hsym : ∀ u w : n → ℝ, (B *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (B *ᵥ w) := by
    intro u w
    rw [← Matrix.vecMul_transpose, hBT, ← Matrix.dotProduct_mulVec]
  have hBv : ∀ z : n → ℝ, z ⬝ᵥ (B *ᵥ z) = z ⬝ᵥ z - (1/c) * (z ⬝ᵥ (A *ᵥ z)) := by
    intro z
    rw [hB, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  have Q1 : ∀ z : n → ℝ, 0 ≤ z ⬝ᵥ (B *ᵥ z) := by
    intro z
    rw [hBv]
    have h1 := hle z
    have h2 : (1/c) * (z ⬝ᵥ (A *ᵥ z)) ≤ z ⬝ᵥ z := by
      rw [one_div, inv_mul_le_iff₀ hc]
      linarith
    linarith
  have Q2 : ∀ z : n → ℝ, z ⬝ᵥ (B *ᵥ z) ≤ z ⬝ᵥ z := by
    intro z
    rw [hBv]
    have h1 := hpos z
    have h2 : 0 ≤ (1/c) * (z ⬝ᵥ (A *ᵥ z)) := mul_nonneg (by positivity) h1
    linarith
  let w : ℕ → (n → ℝ) := fun k => (B ^ k) *ᵥ x
  have hw0 : w 0 = x := by simp [w]
  have hws : ∀ k, w (k+1) = B *ᵥ w k := by
    intro k
    simp only [w, Matrix.mulVec_mulVec, pow_succ']
  let a : ℕ → ℝ := fun k => x ⬝ᵥ w k
  have P : ∀ i j, w i ⬝ᵥ w j = a (i + j) := by
    intro i
    induction i with
    | zero => intro j; simp [a, hw0]
    | succ i ih =>
      intro j
      rw [hws, hsym, ← hws, ih (j+1)]
      congr 1
      omega
  have hself : ∀ z : n → ℝ, 0 ≤ z ⬝ᵥ z := fun z =>
    Finset.sum_nonneg (fun i _ => mul_self_nonneg (z i))
  have hanti_step : ∀ k, a (k+1) ≤ a k := by
    intro k
    rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
    · have h1 := Q2 (w i)
      rw [← hws, P, P] at h1
      have e1 : i + (i + 1) = 2 * i + 1 := by omega
      have e2 : i + i = 2 * i := by omega
      rw [e1, e2] at h1
      exact h1
    · have h1 := Q1 (w i - w (i+1))
      have h2 := Q2 (w (i+1))
      rw [Matrix.mulVec_sub, ← hws, ← hws, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        P, P, P, P] at h1
      rw [← hws, P, P] at h2
      have e1 : i + (i + 1) = 2 * i + 1 := by omega
      have e2 : i + (i + 1 + 1) = 2 * i + 1 + 1 := by omega
      have e3 : i + 1 + (i + 1) = 2 * i + 1 + 1 := by omega
      have e4 : i + 1 + (i + 1 + 1) = 2 * i + 1 + 1 + 1 := by omega
      rw [e1, e2, e3, e4] at h1
      rw [e3, e4] at h2
      linarith
  have hanti : Antitone a := antitone_nat_of_succ_le hanti_step
  have hnonneg : ∀ k, 0 ≤ a k := by
    intro k
    rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
    · have := hself (w i)
      rw [P] at this
      have e2 : i + i = 2 * i := by omega
      rwa [e2] at this
    · have := Q1 (w i)
      rw [← hws, P] at this
      have e1 : i + (i + 1) = 2 * i + 1 := by omega
      rwa [e1] at this
  have hbdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨k, rfl⟩; exact hnonneg k⟩
  have hconv := tendsto_atTop_ciInf hanti hbdd
  set L := ⨅ k, a k
  have hcauchy : CauchySeq w := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε2 : 0 < ε ^ 2 / 4 := by positivity
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hconv) (ε ^ 2 / 4) hε2
    refine ⟨N, fun i hi j hj => ?_⟩
    have h1 := hN (2 * i) (by omega)
    have h2 := hN (i + j) (by omega)
    have h3 := hN (2 * j) (by omega)
    rw [Real.dist_eq] at h1 h2 h3
    have hzz : (w i - w j) ⬝ᵥ (w i - w j) = a (2 * i) - 2 * a (i + j) + a (2 * j) := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, P, P, P, P]
      have e1 : i + i = 2 * i := by omega
      have e2 : j + j = 2 * j := by omega
      have e3 : j + i = i + j := by omega
      rw [e1, e2, e3]
      ring
    have hlt : (w i - w j) ⬝ᵥ (w i - w j) < ε ^ 2 := by
      rw [hzz]
      have := abs_lt.mp h1
      have := abs_lt.mp h2
      have := abs_lt.mp h3
      linarith
    rw [dist_eq_norm, pi_norm_lt_iff hε]
    intro k
    have hk : (w i - w j) k ^ 2 ≤ (w i - w j) ⬝ᵥ (w i - w j) := by
      rw [sq]
      exact Finset.single_le_sum (f := fun l => (w i - w j) l * (w i - w j) l)
        (fun l _ => mul_self_nonneg _) (Finset.mem_univ k)
    rw [Real.norm_eq_abs]
    exact abs_lt_of_sq_lt_sq (by linarith) hε.le
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨y, ?_, hy⟩
  have hcont : Continuous (fun z : n → ℝ => B *ᵥ z) :=
    (Matrix.mulVecLin B).continuous_of_finiteDimensional
  have h1 : Tendsto (fun k => w (k+1)) atTop (𝓝 (B *ᵥ y)) := by
    simp only [hws]
    exact (hcont.tendsto y).comp hy
  have h2 : Tendsto (fun k => w (k+1)) atTop (𝓝 y) := hy.comp (tendsto_add_atTop_nat 1)
  have hBy : B *ᵥ y = y := tendsto_nhds_unique h1 h2
  rw [hB, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, sub_eq_self] at hBy
  rcases smul_eq_zero.mp hBy with h | h
  · exact absurd h (by positivity)
  · exact h
