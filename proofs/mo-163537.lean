import OMAStatements.S_mo_163537

/-!
# Proof of Rayleigh quotient eigenvalue bounds for real symmetric matrices

Expand `x` in the orthonormal eigenbasis `hA.eigenvectorBasis` of `A` as `x = ∑ i, c i • v i`.
By orthonormality, `x ⬝ᵥ x = ∑ i, (c i)^2` and `x ⬝ᵥ (A *ᵥ x) = ∑ i, λ_i * (c i)^2`,
from which both bounds follow term-by-term since `(c i)^2 ≥ 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_163537.main := by
  intro n hn A hA x
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let b := hA.eigenvectorBasis
  let xE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  let c : Fin n → ℝ := fun i => inner ℝ (b i) xE
  have hx_eq : x = ∑ i : Fin n, c i • (b i).ofLp := by
    have hE : xE = ∑ i : Fin n, c i • b i := (b.sum_repr' xE).symm
    have hof := congrArg WithLp.ofLp hE
    simpa [xE] using hof
  have hAx_eq : A.mulVec x = ∑ i : Fin n, (c i * hA.eigenvalues i) • (b i).ofLp := by
    rw [hx_eq, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul]
    have heig : A.mulVec (b i).ofLp = hA.eigenvalues i • (b i).ofLp :=
      hA.mulVec_eigenvectorBasis i
    rw [heig, smul_smul]
  have horth : ∀ i j : Fin n, dotProduct (b i).ofLp (b j).ofLp = if i = j then 1 else 0 := by
    intro i j
    have hinner : inner ℝ (b i) (b j) = if i = j then 1 else 0 :=
      (orthonormal_iff_ite.mp b.orthonormal) i j
    rw [← hinner, PiLp.inner_apply]
    simp only [dotProduct, RCLike.inner_apply, conj_trivial, mul_comm]
  have hdot_x : dotProduct x x = ∑ i : Fin n, (c i) ^ 2 := by
    conv_lhs => rw [hx_eq]
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_sum]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, horth]
    simp [sq]
  have hdot_Ax : dotProduct x (A.mulVec x) = ∑ i : Fin n, hA.eigenvalues i * (c i) ^ 2 := by
    rw [hAx_eq]
    conv_lhs => rw [hx_eq]
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_sum]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, horth]
    simp [sq]
    ring
  rw [hdot_x, hdot_Ax, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_right
      (Finset.inf'_le hA.eigenvalues (Finset.mem_univ i)) (sq_nonneg (c i))
  · refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_right
      (Finset.le_sup' hA.eigenvalues (Finset.mem_univ i)) (sq_nonneg (c i))
