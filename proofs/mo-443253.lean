import OMAStatements.S_mo_443253

/-!
# Proof of uniform ellipticity, invertibility, and perturbation stability

Uniform ellipticity `c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ)` with `c > 0` forces `A *ᵥ ξ = 0 → ξ = 0`,
giving injectivity of `A.mulVec` and hence `IsUnit A.det`. Cauchy-Schwarz
`(ξ ⬝ᵥ v)^2 ≤ (ξ ⬝ᵥ ξ) * (v ⬝ᵥ v)` (proved via Lagrange's identity) applied to `v = A *ᵥ ξ`
yields `c * √(ξ ⬝ᵥ ξ) ≤ √(Aξ ⬝ᵥ Aξ)`. For `A + δ • B` with `|ξ ⬝ᵥ Bξ| ≤ M (ξ ⬝ᵥ ξ)` and
`δ M < c`, the quadratic form stays bounded below by `(c - δ M) (ξ ⬝ᵥ ξ)`.
-/

namespace OMA.S_mo_443253_Proof

private lemma dot_self_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ dotProduct u u :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

private lemma eq_zero_of_dot_self_le_zero {n : ℕ} {u : Fin n → ℝ} (h : dotProduct u u ≤ 0) :
    u = 0 := by
  have hsum : ∑ i : Fin n, u i * u i = 0 :=
    le_antisymm h (dot_self_nonneg u)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (u i))).mp hsum
  funext i
  exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))

private lemma cauchy_schwarz_dot {n : ℕ} (u v : Fin n → ℝ) :
    (dotProduct u v) ^ 2 ≤ dotProduct u u * dotProduct v v := by
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (u i * v j - u j * v i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hid : ∑ i : Fin n, ∑ j : Fin n, (u i * v j - u j * v i) ^ 2 =
      2 * (dotProduct u u * dotProduct v v - (dotProduct u v) ^ 2) := by
    have hexp : ∀ i j : Fin n, (u i * v j - u j * v i) ^ 2 =
        (u i * u i) * (v j * v j) - 2 * ((u i * v i) * (u j * v j)) +
          (u j * u j) * (v i * v i) := fun i j => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    simp only [dotProduct]
    ring
  linarith

private lemma mulVec_inj_and_unit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hc : 0 < c) (hellip : ∀ ξ : Fin n → ℝ, c * dotProduct ξ ξ ≤ dotProduct ξ (A.mulVec ξ)) :
    Function.Injective A.mulVec ∧ IsUnit A.det := by
  have hinj : Function.Injective A.mulVec := by
    intro ξ₁ ξ₂ h
    have hsub : A.mulVec (ξ₁ - ξ₂) = 0 := by
      rw [Matrix.mulVec_sub, h, sub_self]
    have hle := hellip (ξ₁ - ξ₂)
    rw [hsub, dotProduct_zero] at hle
    have hdot : dotProduct (ξ₁ - ξ₂) (ξ₁ - ξ₂) ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (eq_zero_of_dot_self_le_zero hdot)
  have hunit : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp hinj
  exact ⟨hinj, (Matrix.isUnit_iff_isUnit_det A).mp hunit⟩

end OMA.S_mo_443253_Proof

theorem OMA.solution : type_of% @OMA.S_mo_443253.main := by
  intro n A c hc hellip
  obtain ⟨hinj, hdet⟩ := OMA.S_mo_443253_Proof.mulVec_inj_and_unit hc hellip
  refine ⟨hinj, hdet, ?_, ?_⟩
  · intro ξ
    have hnnξ : 0 ≤ dotProduct ξ ξ := OMA.S_mo_443253_Proof.dot_self_nonneg ξ
    have hnnA : 0 ≤ dotProduct (A.mulVec ξ) (A.mulVec ξ) :=
      OMA.S_mo_443253_Proof.dot_self_nonneg (A.mulVec ξ)
    have hcs := OMA.S_mo_443253_Proof.cauchy_schwarz_dot ξ (A.mulVec ξ)
    have h1 := hellip ξ
    have hsq : c ^ 2 * dotProduct ξ ξ ≤ dotProduct (A.mulVec ξ) (A.mulVec ξ) := by
      rcases eq_or_lt_of_le hnnξ with h0 | hpos
      · rw [← h0, mul_zero]; exact hnnA
      · have hsq1 : (c * dotProduct ξ ξ) ^ 2 ≤ (dotProduct ξ (A.mulVec ξ)) ^ 2 := by
          nlinarith [mul_nonneg (le_of_lt hc) hnnξ]
        have hsq2 : c ^ 2 * (dotProduct ξ ξ) ^ 2 ≤
            dotProduct ξ ξ * dotProduct (A.mulVec ξ) (A.mulVec ξ) := by
          nlinarith
        nlinarith
    have hsq' : (c * Real.sqrt (dotProduct ξ ξ)) ^ 2 ≤ dotProduct (A.mulVec ξ) (A.mulVec ξ) := by
      rw [mul_pow, Real.sq_sqrt hnnξ]
      exact hsq
    exact Real.le_sqrt_of_sq_le hsq'
  · intro B M δ hB hδ hδM
    have hpert : ∀ ξ : Fin n → ℝ,
        (c - δ * M) * dotProduct ξ ξ ≤ dotProduct ξ ((A + δ • B).mulVec ξ) := by
      intro ξ
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hA := hellip ξ
      have hBξ := (abs_le.mp (hB ξ)).1
      nlinarith
    exact ⟨hpert, (OMA.S_mo_443253_Proof.mulVec_inj_and_unit (by linarith) hpert).2⟩
