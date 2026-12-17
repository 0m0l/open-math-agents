import OMAStatements.S_mo_100354

namespace OMA.S_mo_100354
open Matrix MeasureTheory ProbabilityTheory Finset
noncomputable section

private def col {n} (X : M n) (i j : Fin n) : E n :=
  WithLp.toLp 2 (fun p => if p.2 = j then X p.1 i else 0)

private theorem col_pair {n} (X : M n) (i j k l : Fin n) :
    inner ℝ (col X i j) (col X k l) = if j=l then gram X i k else 0 := by
  classical
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [col, dotProduct, Pi.star_apply, star_trivial, WithLp.ofLp_toLp,
    Fintype.sum_prod_type, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h : j=l
  · subst l
    simp [gram, Matrix.mul_apply, mul_comm]
  · simp [h]

private theorem col_entry {n} (X : M n) (i j : Fin n) (w : E n) :
    inner ℝ (col X i j) w = (Xᵀ * noise w) i j := by
  classical
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [col, dotProduct, Fintype.sum_prod_type, Matrix.mul_apply, noise, mul_comm]

private def coeff {n} (X : M n) (i j : Fin n) := col X i j + col X j i

private theorem as_linear {n} (X : M n) (i j : Fin n) :
    entry X i j = fun w => inner ℝ (coeff X i j) w := by
  funext w
  simp [entry, model, coeff, inner_add_left, col_entry, Matrix.mul_apply, mul_comm]

private theorem cov_formula {n} (X : M n) (i j k l : Fin n) :
    covariance (entry X i j) (entry X k l) (stdGaussian (E n)) =
      (if j=l then gram X i k else 0) + (if j=k then gram X i l else 0) +
      (if i=l then gram X j k else 0) + (if i=k then gram X j l else 0) := by
  rw [as_linear, as_linear, ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
    covarianceBilin_stdGaussian, innerSL_apply_apply]
  simp [coeff, inner_add_left, inner_add_right, col_pair, add_assoc, add_left_comm, add_comm]

private theorem gram_diag {n} (X : M n) (hX : ∀ i j, X i j = 1 ∨ X i j = -1)
    (i : Fin n) : gram X i i = n := by
  have h (r : Fin n) : X r i * X r i = 1 := by rcases hX r i with h|h <;> simp [h]
  simp [gram, Matrix.mul_apply, h]

private theorem law {n} (X : M n) (hX : ∀ i j, X i j = 1 ∨ X i j = -1) (i j : Fin n) :
    (stdGaussian (E n)).map (entry X i j) = gaussianReal 0 (if i=j then 4*n else 2*n) := by
  let L : StrongDual ℝ (E n) := innerSL ℝ (coeff X i j)
  have he : entry X i j = L := as_linear X i j
  rw [he, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian]
  congr 1
  rw [← he, ← covariance_self (by rw [he]; fun_prop), cov_formula]
  by_cases hij : i=j
  · subst j
    simp only [gram_diag X hX]
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by positivity)]
    push_cast
    ring
  · simp only [if_neg hij, if_neg (Ne.symm hij), gram_diag X hX, add_zero]
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by positivity)]
    push_cast
    ring

private theorem pos_tails {n} (hn : 0 < n) (X : M n) (hX : ∀ i j, X i j = 1 ∨ X i j = -1)
    (t : ℝ) :
    0 < (stdGaussian (E n)) {w | ∃ v, v ⬝ᵥ v = 1 ∧ t < quad (model X w) v} ∧
    0 < (stdGaussian (E n)) {w | ∃ v, v ⬝ᵥ v = 1 ∧ quad (model X w) v < t} := by
  let i : Fin n := ⟨0, hn⟩
  let v : Fin n → ℝ := Pi.single i 1
  have hv : v ⬝ᵥ v = 1 := by simp [v]
  have hq (w : E n) : quad (model X w) v = entry X i i w := by simp [quad, v, entry]
  have hm : Measurable (entry X i i) := by rw [as_linear]; fun_prop
  have hl := law X hX i i
  simp only [if_true] at hl
  have ha := gaussianReal_absolutelyContinuous' (0:ℝ) (v := 4*(n:NNReal)) (by positivity)
  have hup : 0 < gaussianReal 0 (4*(n:NNReal)) (Set.Ioi t) :=
    pos_iff_ne_zero.mpr fun h => (isOpen_Ioi.measure_pos volume Set.nonempty_Ioi).ne' (ha h)
  have hdn : 0 < gaussianReal 0 (4*(n:NNReal)) (Set.Iio t) :=
    pos_iff_ne_zero.mpr fun h => (isOpen_Iio.measure_pos volume Set.nonempty_Iio).ne' (ha h)
  rw [← hl, Measure.map_apply hm measurableSet_Ioi] at hup
  rw [← hl, Measure.map_apply hm measurableSet_Iio] at hdn
  exact ⟨lt_of_lt_of_le hup (measure_mono (fun w hw => ⟨v,hv,by rwa [hq]⟩)),
    lt_of_lt_of_le hdn (measure_mono (fun w hw => ⟨v,hv,by rwa [hq]⟩))⟩

end
end OMA.S_mo_100354

open OMA.S_mo_100354 in
theorem OMA.solution : type_of% @OMA.S_mo_100354.main := by
  intro n hn X hX
  exact ⟨cov_formula X, law X hX, pos_tails hn X hX⟩
