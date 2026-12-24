import OMAStatements.S_mo_141245

-- Problem: Main problems on lattice-basis reduction algorithms (such as LLL)?
-- Upstream: formal-conjectures statements/mo-141245.lean:0 (declaration OMA.S_mo_141245.main)
-- Credit: @cenyejinxi (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_141245

-- Lagrange identity behind Gram-Schmidt in dimension two: for v₁ ≠ 0,
-- ‖v₁‖² * ‖v₂ - μ v₁‖² = det(v₁, v₂)² with μ = gsMu v₁ v₂.
lemma sol141245_gs_identity (v₁ v₂ : Fin 2 → ℝ) (hN : sqNorm v₁ ≠ 0) :
    sqNorm v₁ * sqNorm (fun i => v₂ i - gsMu v₁ v₂ * v₁ i) =
      (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) ^ 2 := by
  have hμ : gsMu v₁ v₂ * sqNorm v₁ = dot v₁ v₂ := by
    unfold gsMu
    field_simp
  simp only [sqNorm, dot] at hμ ⊢
  linear_combination
    (gsMu v₁ v₂ * (v₁ 0 ^ 2 + v₁ 1 ^ 2) - (v₁ 0 * v₂ 0 + v₁ 1 * v₂ 1)) * hμ

end OMA.S_mo_141245

-- Witness: the lattice spanned by b₁ = (1, 0) and b₂ = (1/2, 2). For a unimodular change of
-- basis (p, q, r, s): if q = 0 then v₁ = ±b₁ and 2μ is an odd integer, so |μ| ≥ 1/2 > η;
-- if q ≠ 0 then ‖v₁‖² ≥ 4 while ‖v₁‖² * ‖v₂ - μ v₁‖² = det² = 4, so the Lovász condition fails.
theorem OMA.solution : type_of% @OMA.S_mo_141245.main := by
  intro η δ hη hδ
  refine ⟨![1, 0], ![1 / 2, 2], by norm_num, ?_⟩
  intro p q r s hdet v₁ v₂ μ
  rintro ⟨hμη, hlov⟩
  have h10 : v₁ 0 = (p : ℝ) + (q : ℝ) / 2 := by
    simp only [v₁, Matrix.cons_val_zero]; ring
  have h11 : v₁ 1 = 2 * (q : ℝ) := by
    simp only [v₁, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  have h20 : v₂ 0 = (r : ℝ) + (s : ℝ) / 2 := by
    simp only [v₂, Matrix.cons_val_zero]; ring
  have h21 : v₂ 1 = 2 * (s : ℝ) := by
    simp only [v₂, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  have hNdef : OMA.S_mo_141245.sqNorm v₁ =
      ((p : ℝ) + (q : ℝ) / 2) ^ 2 + (2 * (q : ℝ)) ^ 2 := by
    simp only [OMA.S_mo_141245.sqNorm, h10, h11]
  have hDdef : OMA.S_mo_141245.dot v₁ v₂ =
      ((p : ℝ) + (q : ℝ) / 2) * ((r : ℝ) + (s : ℝ) / 2) + (2 * (q : ℝ)) * (2 * (s : ℝ)) := by
    simp only [OMA.S_mo_141245.dot, h10, h11, h20, h21]
  have hdetR : ((p : ℝ) * s - q * r) ^ 2 = 1 := by
    rcases hdet with h | h
    · have h' : ((p * s - q * r : ℤ) : ℝ) = 1 := by exact_mod_cast h
      push_cast at h'
      rw [h']; norm_num
    · have h' : ((p * s - q * r : ℤ) : ℝ) = -1 := by exact_mod_cast h
      push_cast at h'
      rw [h']; norm_num
  have hμlt : |μ| < 1 / 2 := lt_of_le_of_lt hμη hη
  have hμ2 : μ ^ 2 < 1 / 4 := by
    have h0 := abs_nonneg μ
    nlinarith [sq_abs μ]
  by_cases hq : q = 0
  · -- `q = 0`: then `v₁ = ± b₁` and `2 μ` is an odd integer, so `|μ| ≥ 1/2`.
    have hqR : (q : ℝ) = 0 := by exact_mod_cast hq
    have hps : p * s = 1 ∨ p * s = -1 := by
      rw [hq] at hdet
      simpa using hdet
    have hp2 : (p : ℝ) ^ 2 = 1 := by
      have hpp : p ^ 2 = 1 := by
        rcases hps with h | h
        · rcases Int.eq_one_or_neg_one_of_mul_eq_one h with h' | h' <;> simp [h']
        · rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one h with h' | h' <;> simp [h']
      exact_mod_cast hpp
    have hN1 : OMA.S_mo_141245.sqNorm v₁ = 1 := by
      rw [hNdef, hqR]
      linear_combination hp2
    have hμD : μ = OMA.S_mo_141245.dot v₁ v₂ := by
      show OMA.S_mo_141245.gsMu v₁ v₂ = _
      rw [OMA.S_mo_141245.gsMu, hN1, div_one]
    have h2μ : 2 * μ = ((2 * (p * r) + p * s : ℤ) : ℝ) := by
      rw [hμD, hDdef, hqR]
      push_cast
      ring
    have hlt : |((2 * (p * r) + p * s : ℤ) : ℝ)| < 1 := by
      rw [← h2μ, abs_mul]
      norm_num
      linarith
    have hlt' : |(2 * (p * r) + p * s : ℤ)| < 1 := by
      exact_mod_cast hlt
    rw [abs_lt] at hlt'
    omega
  · -- `q ≠ 0`: then `‖v₁‖² ≥ 4` and the Lovász condition fails.
    have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ q ^ 2 := by
        rcases lt_or_gt_of_ne hq with h | h <;> nlinarith
      exact_mod_cast h1
    have hN4 : (4 : ℝ) ≤ OMA.S_mo_141245.sqNorm v₁ := by
      rw [hNdef]
      nlinarith [sq_nonneg ((p : ℝ) + (q : ℝ) / 2)]
    have hN0 : OMA.S_mo_141245.sqNorm v₁ ≠ 0 := by linarith
    have hkey : OMA.S_mo_141245.sqNorm v₁ *
        OMA.S_mo_141245.sqNorm (fun i => v₂ i - μ * v₁ i) =
          (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) ^ 2 :=
      OMA.S_mo_141245.sol141245_gs_identity v₁ v₂ hN0
    have hdet4 : (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) ^ 2 = 4 := by
      rw [h10, h11, h20, h21]
      linear_combination 4 * hdetR
    rw [hdet4] at hkey
    set N := OMA.S_mo_141245.sqNorm v₁ with hN
    set W := OMA.S_mo_141245.sqNorm (fun i => v₂ i - μ * v₁ i) with hW
    have hc : 1 / 2 < δ - μ ^ 2 := by linarith
    have hNN : 16 ≤ N * N := by nlinarith
    have h1 : (δ - μ ^ 2) * N * N ≤ W * N := mul_le_mul_of_nonneg_right hlov (by linarith)
    have h2 : 1 / 2 * (N * N) ≤ (δ - μ ^ 2) * (N * N) :=
      mul_le_mul_of_nonneg_right hc.le (by positivity)
    nlinarith
