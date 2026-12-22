import OMAStatements.S_mo_480798

open OMA.S_mo_480798
open scoped BigOperators

namespace OMA.P_mo_480798

variable {n : ℕ} {e : Coord n → Mat n} {p : Coord n} {s : ℝ}

lemma delta_sym (i j : Fin n) : delta i j = delta j i := by
  simp [delta, eq_comm]

lemma scalar_eq (h : ∀ i j, e p i j = s * delta i j) : e p = s • (1 : Mat n) := by
  ext i j
  simp [h, delta, Matrix.one_apply]

lemma dir_mul {f g : Coord n → ℝ} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (i : Fin n) :
    directional (fun q => f q * g q) p i =
      f p * directional g p i + g p * directional f p i := by
  simp [directional, fderiv_fun_mul hf hg]

lemma metric_dir (h : ∀ i j, e p i j = s * delta i j)
    (hd : ∀ i j, DifferentiableAt ℝ (fun q => e q i j) p) (i j l : Fin n) :
    directional (fun q => metricEntry e q i j) p l =
    s * (directional (fun q => e q i j) p l + directional (fun q => e q j i) p l) := by
  unfold directional metricEntry
  rw [fderiv_fun_sum (u := Finset.univ) (A := fun a q => e q a i * e q a j)
    (fun a _ => (hd a i).mul (hd a j))]
  simp only [sum_apply, fderiv_fun_mul (hd _ _) (hd _ _), ContinuousLinearMap.add_apply,
    smul_apply, smul_eq_mul, h, Finset.sum_add_distrib]
  simp only [mul_assoc, ← Finset.mul_sum]
  simp [delta, Finset.sum_ite_eq', Finset.sum_ite_eq, ite_mul, eq_comm, mul_add, add_comm]

lemma along_eq (h : ∀ i j, e p i j = s * delta i j)
    (hd : ∀ i j, DifferentiableAt ℝ (fun q => e q i j) p) (hs : s ≠ 0) (x : Coord n) :
    s • christoffelAlong e p s x = derivativeAlong e p x + s • connectionAlong e p s x := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, christoffelAlong,
    derivativeAlong, connectionAlong, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  unfold christoffel coefficient exterior
  rw [metric_dir h hd, metric_dir h hd, metric_dir h hd]
  field_simp
  ring

lemma bridge : GeometryBridge := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n e p a h i j
    simp [rebase, h, Matrix.one_apply, delta]
  · intro n e p s hs c
    constructor
    · rintro ⟨hk, ht⟩
      funext i j l
      unfold coefficient
      rw [ht, ht, ht, hk j l i, hk l i j, hk l j i, hk j i l]
      field_simp
      ring
    · rintro rfl
      constructor
      · intro i j l
        unfold coefficient exterior
        ring
      · intro i j l
        unfold coefficient exterior
        field_simp
        ring
  · intro n e p s hs i j l
    have hsym (a b : Fin n) : (fun q => metricEntry e q a b) = (fun q => metricEntry e q b a) := by
      funext q
      simp [metricEntry, mul_comm]
    unfold christoffel
    rw [hsym j l]
    constructor
    · ring
    · rw [hsym j i]
      field_simp
      ring
  · intro n a
    refine ⟨{ toFun := fun u => ⟨_, u.property⟩
              invFun := fun r => ⟨↑(a⁻¹) * r.val, by simpa [← mul_assoc] using r.property⟩
              left_inv := fun u => Subtype.ext (by simp [← mul_assoc])
              right_inv := fun r => Subtype.ext (by simp [← mul_assoc]) }, fun _ => rfl, fun _ => rfl⟩
  · intro n f p x
    have hx : x = ∑ j, x j • axis j := by
      funext i
      simp [axis, delta, Finset.sum_ite_eq, mul_ite]
    conv_lhs => rw [hx]
    simp [sigmaDerivative, directional, map_sum, mul_comm]
  · intro n e p x s h hd hs r u d hr v hv ha
    subst x
    have he := scalar_eq h
    have hm : e p * christoffelAlong e p s v.base =
        derivativeAlong e p v.base + connectionAlong e p s v.base * e p := by
      rw [he, Matrix.smul_mul, one_mul, Matrix.mul_smul, mul_one, along_eq h hd hs]
    unfold geometricForm connectionForm rotated
    rw [ha, rotationVelocity, hr, Matrix.mul_add, ← mul_assoc (e p), hm,
      Matrix.add_mul, mul_assoc (connectionAlong e p s v.base), hr]
    simp only [Matrix.mul_add, mul_assoc]
    abel
  · intro n e p s h hs r v
    have he := scalar_eq h
    refine ⟨(s⁻¹ • (r : Mat n), s⁻¹ • ((r : Mat n) * v.angular -
        derivativeAlong e p v.base * (s⁻¹ • (r : Mat n)))), ?_, ?_⟩
    · simp [rotationVelocity, he, Matrix.smul_mul, smul_smul, hs]
    · rintro ⟨u,d⟩ ⟨hu,hd⟩
      simp [rotationVelocity, he, Matrix.smul_mul] at hu hd
      have hu' := congrArg (fun z : Mat n => s⁻¹ • z) hu
      simp [smul_smul, hs] at hu'
      have hd' := congrArg (fun z : Mat n => s⁻¹ • z) (eq_sub_of_add_eq' hd)
      simp [smul_smul, hs] at hd'
      exact Prod.ext hu' (by simpa [hu'] using hd')
  · intro n r d
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, eq_neg_iff_add_eq_zero]

lemma scaled_normal (h : ∀ i j, e p i j = delta i j) (sigma : Coord n → ℝ) :
    ∀ i j, scaleCoframe sigma e p i j = sigma p * delta i j := by
  simp [scaleCoframe, h]

lemma scaled_connection (h : ∀ i j, e p i j = delta i j)
    (hd : ∀ i j, DifferentiableAt ℝ (fun q => e q i j) p)
    {sigma : Coord n → ℝ} (hs : DifferentiableAt ℝ sigma p) (hp : sigma p ≠ 0)
    (x : Coord n) :
    connectionAlong (scaleCoframe sigma e) p (sigma p) x =
      connectionAlong e p 1 x + correction x (logGradient sigma p) := by
  ext i j
  simp only [connectionAlong, Matrix.add_apply, correction, logGradient]
  have hc (l : Fin n) : coefficient (scaleCoframe sigma e) p (sigma p) i j l =
      coefficient e p 1 i j l + (delta i l * directional sigma p j -
        directional sigma p i * delta j l) / sigma p := by
    unfold coefficient exterior scaleCoframe
    simp only [dir_mul hs (hd _ _), h]
    rw [delta_sym j i, delta_sym l j, delta_sym l i]
    field_simp
    ring
  simp only [hc, add_mul, Finset.sum_add_distrib, add_right_inj, sub_div, sub_mul,
    Finset.sum_sub_distrib, div_mul_eq_mul_div, ← Finset.sum_div, mul_assoc]
  simp [delta, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm, mul_left_comm, div_mul_eq_mul_div] <;> ring

lemma scaled_base (sigma : Coord n → ℝ) (x y : Coord n) :
    baseMetric (scaleCoframe sigma e p) x y = sigma p ^ 2 * baseMetric (e p) x y := by
  simp only [baseMetric, scaleCoframe, mul_assoc, ← Finset.mul_sum]
  conv_lhs => rw [Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

lemma chart : ChartChange := by
  intro n e sigma p h hd hs hp r k v w
  have hf (z : FrameTangent n) : connectionForm (scaleCoframe sigma e) p (sigma p) r z =
      connectionForm e p 1 r z + rotated r (correction z.base (logGradient sigma p)) := by
    simp only [connectionForm, scaled_connection h hd hs hp.ne', rotated,
      Matrix.mul_add, Matrix.add_mul]
    abel
  dsimp
  refine ⟨hf v, ?_, ?_⟩
  · simp only [frameMetric, hf, scaled_base, map_add, LinearMap.add_apply]
    ring
  · intro hv hw
    have hz : connectionAlong (scaleCoframe sigma e) p (sigma p) 0 = 0 := by
      ext i j
      simp [connectionAlong]
    simp [frameMetric, connectionForm, hv, hw, hz, baseMetric, rotated]

lemma scaled_derivative {sigma : Coord n → ℝ} (hd : ∀ i j, DifferentiableAt ℝ (fun q => e q i j) p)
    (hs : DifferentiableAt ℝ sigma p) (x : Coord n) :
    derivativeAlong (scaleCoframe sigma e) p x =
      sigma p • derivativeAlong e p x + sigmaDerivative sigma p x • e p := by
  ext i j
  simp only [derivativeAlong, sigmaDerivative, scaleCoframe, dir_mul hs (hd _ _),
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring

lemma physical : PhysicalChange := by
  intro n e sigma p h hd hs hp r k u d d' x y
  dsimp
  intro hr hx hy
  have he : e p = 1 := by simpa using scalar_eq (s := 1) (by simpa using h)
  have hse : scaleCoframe sigma e p = sigma p • e p := rfl
  have hu : scaleCoframe sigma e p * (sigma p)⁻¹ • u = r := by
    rw [hse, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hp.ne', one_smul, hr]
  have hv (x : Coord n) (d : Mat n) :
      rotationVelocity (scaleCoframe sigma e) p x ((sigma p)⁻¹ • u)
        (scaledVelocity sigma p x u d) = rotationVelocity e p x u d := by
    unfold rotationVelocity scaledVelocity
    rw [scaled_derivative hd hs, hse]
    simp only [Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_sub, smul_smul, ← smul_add]
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
    have hh : (sigma p)⁻¹ * sigmaDerivative sigma p x =
        sigmaDerivative sigma p x / sigma p ^ 2 * sigma p := by field_simp
    rw [hh]
    abel
  obtain ⟨_, _, _, _, _, hb, _, hk⟩ := bridge
  have hd' (i j : Fin n) : DifferentiableAt ℝ (fun q => scaleCoframe sigma e q i j) p := hs.mul (hd i j)
  let v : FrameTangent n := ⟨x, (r : Mat n).transpose * rotationVelocity e p x u d, (hk _ _ _).2 hx⟩
  let w : FrameTangent n := ⟨y, (r : Mat n).transpose * rotationVelocity e p y u d', (hk _ _ _).2 hy⟩
  have hg (z : FrameTangent n) (d : Mat n) (hz : z.angular = (r : Mat n).transpose *
      rotationVelocity e p z.base u d) :=
    hb n e p z.base 1 (by simpa using h) hd one_ne_zero r u d hr z rfl hz
  have hgs (z : FrameTangent n) (d : Mat n) (hz : z.angular = (r : Mat n).transpose *
      rotationVelocity e p z.base u d) :=
    hb n (scaleCoframe sigma e) p z.base (sigma p) (scaled_normal h sigma) hd' hp.ne' r
      ((sigma p)⁻¹ • u) (scaledVelocity sigma p z.base u d) hu z rfl (by rw [hv]; exact hz)
  obtain ⟨hc, hm, hz⟩ := chart n e sigma p h hd hs hp r k v w
  refine ⟨hu, hv x d, ?_, ?_, ?_⟩
  · simpa only [v, hg v d rfl, hgs v d rfl] using hc
  · simpa only [frameMetric, geometricMetric, ← hg v d rfl, ← hg w d' rfl, ← hgs v d rfl, ← hgs w d' rfl] using hm
  · intro h₁ h₂
    simpa only [frameMetric, geometricMetric, ← hgs v d rfl, ← hgs w d' rfl] using hz h₁ h₂

end OMA.P_mo_480798

theorem OMA.solution : type_of% @OMA.S_mo_480798.main :=
  ⟨OMA.P_mo_480798.bridge, OMA.P_mo_480798.chart, OMA.P_mo_480798.physical⟩
