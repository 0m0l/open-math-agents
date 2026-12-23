import OMAStatements.S_mo_100354
open OMA.S_mo_100354 MeasureTheory ProbabilityTheory Finset
theorem OMA.solution : type_of% @OMA.S_mo_100354.main := by
  intro n hn X hX
  classical
  let col (i j : Fin n) : E n := WithLp.toLp 2 fun p => if p.2 = j then X p.1 i else 0
  have cp (i j k l : Fin n) : inner ℝ (col i j) (col k l) = if j = l then gram X i k else 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [col, dotProduct, Pi.star_apply, star_trivial,
      Fintype.sum_prod_type, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
    split_ifs with h
    · subst h; simp [gram, Matrix.mul_apply, mul_comm]
    · simp
  have ce (i j : Fin n) (w : E n) : inner ℝ (col i j) w = (X.transpose * noise w) i j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [col, dotProduct, Fintype.sum_prod_type, Matrix.mul_apply, noise, mul_comm]
  let cf (i j : Fin n) := col i j + col j i
  have al (i j : Fin n) : entry X i j = fun w => inner ℝ (cf i j) w := by
    funext w; simp [entry, model, cf, inner_add_left, ce, Matrix.mul_apply, mul_comm]
  have cov (i j k l : Fin n) : covariance (entry X i j) (entry X k l) (stdGaussian (E n)) =
      (if j = l then gram X i k else 0) + (if j = k then gram X i l else 0) +
      (if i = l then gram X j k else 0) + (if i = k then gram X j l else 0) := by
    rw [al, al, ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian, innerSL_apply_apply]
    simp [cf, inner_add_left, inner_add_right, cp, add_assoc, add_left_comm, add_comm]
  have gd (i : Fin n) : gram X i i = n := by
    have h (r : Fin n) : X r i * X r i = 1 := by rcases hX r i with h | h <;> simp [h]
    simp [gram, Matrix.mul_apply, h]
  have law (i j : Fin n) : (stdGaussian (E n)).map (entry X i j) = gaussianReal 0 (if i = j then 4 * n else 2 * n) := by
    let L : StrongDual ℝ (E n) := innerSL ℝ (cf i j)
    have he : entry X i j = L := al i j
    rw [he, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian]
    congr 1; rw [← he, ← covariance_self (by rw [he]; fun_prop), cov]
    by_cases hij : i = j
    · subst j; apply NNReal.eq; simp [gd, max_eq_left (by positivity : (0 : ℝ) ≤ ↑n + ↑n + ↑n + ↑n)]; ring
    · apply NNReal.eq; simp [hij, Ne.symm hij, gd]; ring
  refine ⟨cov, law, fun t => ?_⟩
  let i : Fin n := ⟨0, hn⟩; let v : Fin n → ℝ := Pi.single i 1
  have hm : Measurable (entry X i i) := by rw [al]; fun_prop
  have hl := law i i; simp only [if_true] at hl
  have ha := gaussianReal_absolutelyContinuous' (0 : ℝ) (v := 4 * (n : NNReal)) (by positivity)
  have h1 : 0 < (stdGaussian (E n)) (entry X i i ⁻¹' Set.Ioi t) := by
    rw [← Measure.map_apply hm measurableSet_Ioi, hl]
    exact pos_iff_ne_zero.mpr fun h => (isOpen_Ioi.measure_pos volume Set.nonempty_Ioi).ne' (ha h)
  have h2 : 0 < (stdGaussian (E n)) (entry X i i ⁻¹' Set.Iio t) := by
    rw [← Measure.map_apply hm measurableSet_Iio, hl]
    exact pos_iff_ne_zero.mpr fun h => (isOpen_Iio.measure_pos volume Set.nonempty_Iio).ne' (ha h)
  exact ⟨lt_of_lt_of_le h1 (measure_mono fun w hw => ⟨v, by simp [v], by simpa [quad, v, entry] using hw⟩),
    lt_of_lt_of_le h2 (measure_mono fun w hw => ⟨v, by simp [v], by simpa [quad, v, entry] using hw⟩)⟩
