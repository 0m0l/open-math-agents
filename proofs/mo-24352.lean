import OMAStatements.S_mo_24352

-- Problem: mo-24352
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- The multivalued refinement is from Akopyan, Avvakumov and Karasev, arXiv:1804.03057.
-- The prime step below uses cubical labels and integer boundary counts.

namespace OMA.MO24352

open Set Metric Filter MeasureTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

open OMA.S_mo_24352 (Plane circumference)

section Projection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem distance_le_of_nearest_conditions {a b u v : E}
    (ha : ⟪a - u, v - u⟫ ≤ 0) (hb : ⟪b - v, u - v⟫ ≤ 0) :
    dist u v ≤ dist a b := by
  rw [dist_eq_norm, dist_eq_norm]
  by_cases huv : u = v
  · simp [huv]
  have hn : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
  have h₁ : 0 ≤ ⟪a - u, u - v⟫ := by
    rw [← neg_sub v u, inner_neg_right]
    linarith
  have h₂ : ⟪u - v, u - v⟫ ≤ ⟪a - b, u - v⟫ := by
    simp only [inner_sub_left] at h₁ hb ⊢
    linarith
  rw [real_inner_self_eq_norm_mul_norm] at h₂
  exact le_of_mul_le_mul_right (h₂.trans (real_inner_le_norm _ _)) hn

theorem exists_nonexpansive_projection {K : Set E}
    (hK : IsComplete K) (hcv : Convex ℝ K) (h₀ : K.Nonempty) :
    ∃ p : E → E, LipschitzWith 1 p ∧ (∀ a, p a ∈ K) ∧
      ∀ a, ∀ z ∈ K, ⟪a - p a, z - p a⟫ ≤ 0 := by
  have hx (a : E) : ∃ u ∈ K, ∀ z ∈ K, ⟪a - u, z - u⟫ ≤ 0 := by
    obtain ⟨u, hu, heq⟩ := exists_norm_eq_iInf_of_complete_convex h₀ hK hcv a
    exact ⟨u, hu, (norm_eq_iInf_iff_real_inner_le_zero hcv hu).mp heq⟩
  choose p hp hproj using hx
  refine ⟨p, LipschitzWith.of_dist_le_mul (fun a b => ?_), hp, hproj⟩
  simpa using distance_le_of_nearest_conditions (hproj a (p b) (hp b)) (hproj b (p a) (hp a))

/-- A ray starting inside a compact set meets its frontier. -/
theorem exists_frontier_on_ray {L : Set E} (hL : IsCompact L)
    {x u : E} (hx : x ∈ L) (hu : u ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ x + t • u ∈ frontier L := by
  obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall x
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let ray : ℝ → E := fun t => x + t • u
  have hc : Continuous ray := by dsimp [ray]; fun_prop
  let T : Set ℝ := Ici 0 ∩ ray ⁻¹' L
  have hbound : T ⊆ Icc 0 (R / ‖u‖) := by
    rintro s ⟨hs, hsL⟩
    refine ⟨hs, (le_div_iff₀ hun).mpr ?_⟩
    have h := mem_closedBall.mp (hR hsL)
    rwa [show ray s = x + s • u from rfl, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hs] at h
  have hTc : IsCompact T :=
    isCompact_Icc.of_isClosed_subset (isClosed_Ici.inter (hL.isClosed.preimage hc)) hbound
  obtain ⟨t, ht, hm⟩ := hTc.exists_isMaxOn
    (show T.Nonempty from ⟨0, mem_Ici.mpr le_rfl, by simpa [ray] using hx⟩) continuous_id.continuousOn
  refine ⟨t, ht.1, subset_closure ht.2, ?_⟩
  intro hi
  have ho : IsOpen (ray ⁻¹' interior L) := isOpen_interior.preimage hc
  obtain ⟨ε, hε, hball⟩ := isOpen_iff.mp ho t hi
  have ht' : t + ε / 2 ∈ T := by
    refine ⟨?_, ?_⟩
    · change 0 ≤ t + ε / 2
      have ht₀ : 0 ≤ t := ht.1
      linarith
    · change ray (t + ε / 2) ∈ L
      refine interior_subset (show ray (t + ε / 2) ∈ interior L from hball ?_)
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      linarith
  have hh := hm ht'
  change t + ε / 2 ≤ t at hh
  linarith

theorem exists_support_normal [CompleteSpace E] {K : Set E}
    (hcv : Convex ℝ K) (hne : (interior K).Nonempty) {x : E}
    (hx : x ∉ interior K) :
    ∃ u : E, u ≠ 0 ∧ ∀ z ∈ K, ⟪u, z - x⟫ ≤ 0 := by
  obtain ⟨f, hf, h⟩ := geometric_hahn_banach_of_nonempty_interior_point hcv hx hne
  refine ⟨(InnerProductSpace.toDual ℝ E).symm f, ?_, ?_⟩
  · exact fun he => hf ((InnerProductSpace.toDual ℝ E).symm.injective (by simpa using he))
  · intro z hz
    rw [InnerProductSpace.toDual_symm_apply, map_sub, sub_nonpos]
    exact h z hz

end Projection

/-- Inclusion of compact convex planar bodies makes the boundary length nondecreasing.
Project the larger boundary onto the smaller one by the nonexpansive nearest-point map. -/
theorem circumference_mono_of_compact {K L : Set Plane} (hK : IsClosed K)
    (hcv : Convex ℝ K) (hne : (interior K).Nonempty) (hL : IsCompact L) (hsub : K ⊆ L) :
    circumference K ≤ circumference L := by
  obtain ⟨p, hpl, hpK, hp⟩ :=
    exists_nonexpansive_projection hK.isComplete hcv (hne.mono interior_subset)
  have hs : frontier K ⊆ p '' frontier L := by
    intro x hx
    have hxK : x ∈ K := hK.closure_eq ▸ hx.1
    obtain ⟨u, hu, hsupport⟩ := exists_support_normal hcv hne hx.2
    obtain ⟨t, ht, hbd⟩ := exists_frontier_on_ray hL (hsub hxK) hu
    have hvar : ⟪(x + t • u) - x, p (x + t • u) - x⟫ ≤ 0 := by
      rw [add_sub_cancel_left, real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos ht (hsupport _ (hpK _))
    refine ⟨x + t • u, hbd, ?_⟩
    have he := distance_le_of_nearest_conditions (hp _ _ hxK) hvar
    rw [dist_self] at he
    exact dist_le_zero.mp he
  have h := hpl.hausdorffMeasure_image_le (d := 1) zero_le_one (frontier L)
  exact (measure_mono hs).trans (by simpa [circumference] using h)

theorem volume_eq_volume_interior {s : Set Plane} (h : Convex ℝ s) :
    volume s = volume (interior s) := by
  apply (measure_mono interior_subset).antisymm'
  calc
    volume s ≤ volume (interior s ∪ frontier s) := by
      apply measure_mono
      intro x hx
      by_cases hi : x ∈ interior s
      · exact Or.inl hi
      · exact Or.inr ⟨subset_closure hx, hi⟩
    _ ≤ volume (interior s) + volume (frontier s) := measure_union_le _ _
    _ = volume (interior s) := by rw [h.addHaar_frontier volume, add_zero]

theorem convex_interior_nonempty_iff_volume_ne_zero {s : Set Plane} (h : Convex ℝ s) :
    (interior s).Nonempty ↔ volume s ≠ 0 := by
  rw [volume_eq_volume_interior h]
  exact ⟨isOpen_interior.measure_ne_zero volume, fun hn => by
    by_contra! he
    simp [he] at hn⟩

section HausdorffSandwich

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem mem_of_ball_subset_of_hausdorffDist_lt {K L : Set E}
    (hc : Convex ℝ L) (hL : IsComplete L) (hLn : L.Nonempty)
    (hfin : hausdorffEDist K L ≠ ⊤) {x : E} {r : ℝ}
    (hball : ball x r ⊆ K) (hd : hausdorffDist K L < r) : x ∈ L := by
  by_contra hx
  obtain ⟨w, hw, hnear⟩ := exists_norm_eq_iInf_of_complete_convex hLn hL hc x
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero hc hw).mp hnear
  let v := x - w
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_of_not_mem hw hx).symm)
  let d := (hausdorffDist K L + r) / 2
  have hd₀ : 0 < d := by have := hausdorffDist_nonneg (s := K) (t := L); dsimp [d]; linarith
  have hdr : d < r := by dsimp [d]; linarith
  have hdist : hausdorffDist K L < d := by dsimp [d]; linarith
  let y : E := x + (d / ‖v‖) • v
  have hyx : dist y x = d := by
    rw [dist_eq_norm]
    change ‖x + (d / ‖v‖) • v - x‖ = d
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hd₀.le hv.le),
      div_mul_cancel₀ _ hv.ne']
  have hy : y ∈ K := hball (mem_ball.mpr (hyx.trans_lt hdr))
  obtain ⟨z, hz, hyz⟩ := exists_dist_lt_of_hausdorffDist_lt hy hdist hfin
  have hdot : ⟪v, y - x⟫ = d * ‖v‖ := by
    change ⟪v, x + (d / ‖v‖) • v - x⟫ = _
    rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_mul_norm, ← mul_assoc,
      div_mul_cancel₀ _ hv.ne']
  have hlt : ⟪v, y - z⟫ < d * ‖v‖ := calc
    _ ≤ ‖v‖ * ‖y - z‖ := real_inner_le_norm _ _
    _ < ‖v‖ * d := mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hyz) hv
    _ = _ := mul_comm _ _
  have hsum : y - x = (y - z) + (z - w) - v := by dsimp [v]; abel
  rw [hsum, inner_sub_right, inner_add_right, real_inner_self_eq_norm_mul_norm] at hdot
  have hvz : ⟪v, z - w⟫ ≤ 0 := hvar _ hz
  nlinarith

theorem homothety_sandwich_of_hausdorffDist_lt {K L : Set E}
    (hK : Convex ℝ K) (hL : Convex ℝ L) (hLc : IsComplete L)
    (hLn : L.Nonempty) (hfin : hausdorffEDist K L ≠ ⊤)
    {x : E} {r e : ℝ} (hball : ball x r ⊆ K) (hr : 0 < r)
    (he₀ : 0 < e) (he₁ : e < 1) (hd : hausdorffDist K L < e * r) :
    (AffineMap.homothety x (1 - e) '' K ⊆ L) ∧
      (L ⊆ AffineMap.homothety x (1 + e) '' K) := by
  constructor
  · rintro _ ⟨a, ha, rfl⟩
    apply mem_of_ball_subset_of_hausdorffDist_lt hL hLc hLn hfin _ hd
    intro b hb
    let c : E := x + e⁻¹ • (b - AffineMap.homothety x (1 - e) a)
    have hc : c ∈ K := by
      apply hball
      have h := mem_ball.mp hb
      simp only [mem_ball, dist_eq_norm] at h ⊢
      change ‖x + e⁻¹ • (b - AffineMap.homothety x (1 - e) a) - x‖ < r
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr he₀.le),
        ← div_eq_inv_mul, div_lt_iff₀ he₀]
      simpa only [mul_comm] using h
    have hmem := hK ha hc (show 0 ≤ 1 - e by linarith) he₀.le (sub_add_cancel 1 e)
    convert hmem using 1
    dsimp [c]
    simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
    rw [smul_add, smul_smul, mul_inv_cancel₀ he₀.ne', one_smul]
    module
  · intro b hb
    have hfin' : hausdorffEDist L K ≠ ⊤ := by rwa [hausdorffEDist_comm]
    have hd' : hausdorffDist L K < e * r := by rwa [hausdorffDist_comm]
    obtain ⟨a, ha, hab⟩ := exists_dist_lt_of_hausdorffDist_lt hb hd' hfin'
    let c : E := x + e⁻¹ • (b - a)
    have hc : c ∈ K := by
      apply hball
      simp only [mem_ball, dist_eq_norm] at hab ⊢
      change ‖x + e⁻¹ • (b - a) - x‖ < r
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr he₀.le),
        ← div_eq_inv_mul, div_lt_iff₀ he₀]
      simpa only [mul_comm] using hab
    have hnon : 0 < 1 + e := by linarith
    have hs : (1 + e)⁻¹ + e / (1 + e) = 1 := by field_simp
    let u : E := (1 + e)⁻¹ • a + (e / (1 + e)) • c
    refine ⟨u, hK ha hc (inv_nonneg.mpr hnon.le) (div_nonneg he₀.le hnon.le) hs, ?_⟩
    dsimp [u, c]
    simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add,
      smul_sub, smul_add, smul_smul]
    have h1 : (1 + e) * (1 + e)⁻¹ = 1 := mul_inv_cancel₀ hnon.ne'
    have h2 : (1 + e) * (e / (1 + e)) = e := by field_simp
    have h3 : (1 + e) * (e / (1 + e) * e⁻¹) = 1 := by field_simp
    rw [h1, h2, h3]
    module

end HausdorffSandwich


theorem circumference_homothety (K : Set Plane) (x : Plane) {r : ℝ} (hr : r ≠ 0) :
    circumference (AffineMap.homothety x r '' K) = ENNReal.ofReal |r| * circumference K := by
  let f := (AffineEquiv.homothetyUnitsMulHom x (Units.mk0 r hr)).toHomeomorphOfFiniteDimensional
  have hf : (⇑f : Plane → Plane) = AffineMap.homothety x r := by
    exact AffineEquiv.coe_homothetyUnitsMulHom_apply x (Units.mk0 r hr)
  unfold circumference
  rw [← hf, ← f.image_frontier, hf]
  rw [hausdorffMeasure_homothety_image zero_le_one x hr, NNReal.rpow_one, ENNReal.smul_def,
    ENNReal.ofReal_eq_coe_nnreal (abs_nonneg r)]
  congr

theorem hausdorffMeasure_unit_circle_ne_top :
    Measure.hausdorffMeasure 1 (sphere (0 : Plane) 1) ≠ ∞ := by
  let f : ℝ → Plane := fun t => !₂[Real.cos t, Real.sin t]
  have hf : LipschitzWith 2 f := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    have hcos := Real.abs_cos_sub_cos_le a b
    have hsin := Real.abs_sin_sub_sin_le a b
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    change √(|Real.cos a - Real.cos b| ^ 2 + |Real.sin a - Real.sin b| ^ 2) ≤
      ((2 : ℝ≥0) : ℝ) * dist a b
    norm_num [Real.dist_eq]
    apply (Real.sqrt_le_left (by positivity)).2
    have hc := pow_le_pow_left₀ (abs_nonneg _) hcos 2
    have hs := pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rw [sq_abs] at hc hs
    nlinarith [sq_nonneg |a - b|]
  have hcover : sphere (0 : Plane) 1 ⊆ f '' Icc (-Real.pi) Real.pi := by
    intro v hv
    have hvn : ‖v‖ = 1 := by simpa [mem_sphere, dist_eq_norm] using hv
    let z : ℂ := ⟨v 0, v 1⟩
    have hz : ‖z‖ = 1 := by
      have h := EuclideanSpace.real_norm_sq_eq v
      rw [Fin.sum_univ_two, hvn] at h
      have h₂ := Complex.sq_norm z
      change ‖z‖ ^ 2 = v 0 * v 0 + v 1 * v 1 at h₂
      nlinarith [norm_nonneg z]
    have hz₀ : z ≠ 0 := by intro h; simp [h] at hz
    refine ⟨z.arg, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩
    ext i
    fin_cases i
    · change Real.cos z.arg = v 0
      simp [Complex.cos_arg hz₀, hz, z]
    · change Real.sin z.arg = v 1
      simp [Complex.sin_arg, hz, z]
  refine ne_top_of_le_ne_top ?_ ((measure_mono hcover).trans
    (hf.hausdorffMeasure_image_le zero_le_one _))
  rw [ENNReal.rpow_one, hausdorffMeasure_real, Real.volume_Icc]
  norm_num [ENNReal.mul_ne_top]

theorem circumference_ne_top_of_bounded {K : Set Plane} (hK : IsClosed K)
    (hcv : Convex ℝ K) (hne : (interior K).Nonempty) (hb : Bornology.IsBounded K) :
    circumference K ≠ ∞ := by
  obtain ⟨R, hR, hinc⟩ := hb.subset_closedBall_lt 0 (0 : Plane)
  have himage : AffineMap.homothety (0 : Plane) R '' closedBall 0 1 = closedBall 0 R := by
    have hf : (AffineMap.homothety (0 : Plane) R : Plane → Plane) = fun z => R • z := by
      funext z
      simp [AffineMap.homothety_apply]
    rw [hf, Metric.smul_image_closedBall hR.ne']
    simp [Real.norm_of_nonneg hR.le]
  have h := circumference_mono_of_compact hK hcv hne (isCompact_closedBall (0 : Plane) R) hinc
  apply ne_top_of_le_ne_top _ h
  rw [← himage, circumference_homothety _ _ hR.ne', circumference, frontier_closedBall _ one_ne_zero]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hausdorffMeasure_unit_circle_ne_top

/-- Positive convex bodies with the Hausdorff metric. -/
abbrev PositiveBody := {K : ConvexBody Plane // (interior (K : Set Plane)).Nonempty}

abbrev PositiveBody.carrier (K : PositiveBody) : Set Plane := K.1

noncomputable def PositiveBody.homothety (K : PositiveBody) (x : Plane) {r : ℝ} (hr : r ≠ 0) :
    PositiveBody := by
  let f := (AffineEquiv.homothetyUnitsMulHom x (Units.mk0 r hr)).toHomeomorphOfFiniteDimensional
  have hf : (⇑f : Plane → Plane) = AffineMap.homothety x r :=
    AffineEquiv.coe_homothetyUnitsMulHom_apply x (Units.mk0 r hr)
  refine ⟨⟨AffineMap.homothety x r '' K.carrier, K.1.convex.affine_image _,
    ?_, K.1.nonempty.image _⟩, ?_⟩
  · rw [← hf]
    exact K.1.isCompact.image f.continuous
  · change (interior (AffineMap.homothety x r '' K.carrier)).Nonempty
    rw [← hf, ← f.image_interior]
    exact K.2.image _

theorem PositiveBody.homothety_carrier (K : PositiveBody) (x : Plane) {r : ℝ} (hr : r ≠ 0) :
    (K.homothety x hr).carrier = AffineMap.homothety x r '' K.carrier := rfl

/-- A monotone homogeneous functional of a planar convex body is continuous at every body with
nonempty interior. -/
theorem continuous_positiveBody_of_monotone_homogeneous (f : Set Plane → ℝ) (d : ℕ)
    (hmono : ∀ K L : PositiveBody, K.carrier ⊆ L.carrier → f K.carrier ≤ f L.carrier)
    (hscale : ∀ K : PositiveBody, ∀ (x : Plane) {r : ℝ} (hr : 0 < r),
      f (K.homothety x hr.ne').carrier = r ^ d * f K.carrier) :
    Continuous (fun K : PositiveBody => f K.carrier) := by
  rw [continuous_iff_continuousAt]
  intro K
  obtain ⟨x, hx⟩ := K.2
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hlocal {e : ℝ} (he : 0 < e) (he' : e < 1) :
      ∀ᶠ L : PositiveBody in 𝓝 K, (1 - e) ^ d * f K.carrier ≤ f L.carrier ∧
        f L.carrier ≤ (1 + e) ^ d * f K.carrier := by
    filter_upwards [Metric.ball_mem_nhds K (mul_pos he hr)] with L hL
    have hdist : hausdorffDist K.carrier L.carrier < e * r := by
      rw [hausdorffDist_comm]
      exact hL
    obtain ⟨hi, hs⟩ := homothety_sandwich_of_hausdorffDist_lt K.1.convex L.1.convex
      L.1.isCompact.isComplete L.1.nonempty ConvexBody.hausdorffEDist_ne_top hball hr he he' hdist
    have hm : 0 < 1 - e := sub_pos.mpr he'
    have hp : 0 < 1 + e := by linarith
    exact ⟨(hscale K x hm) ▸ hmono (K.homothety x hm.ne') L hi,
      (hscale K x hp) ▸ hmono L (K.homothety x hp.ne') hs⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hc : Continuous (fun e : ℝ => (1 - e) ^ d * f K.carrier) := by fun_prop
    have hv : ∀ᶠ e : ℝ in 𝓝 0, a < (1 - e) ^ d * f K.carrier :=
      (tendsto_order.mp hc.continuousAt).1 a (by simpa using ha)
    have hsmall : ∀ᶠ e : ℝ in 𝓝 0, e < 1 := Iio_mem_nhds zero_lt_one
    have hpos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
    obtain ⟨e, he, he', hea⟩ :=
      (hpos.and ((hsmall.and hv).filter_mono nhdsWithin_le_nhds)).exists
    exact (hlocal he he').mono fun _ h => hea.trans_le h.1
  · intro a ha
    have hc : Continuous (fun e : ℝ => (1 + e) ^ d * f K.carrier) := by fun_prop
    have hv : ∀ᶠ e : ℝ in 𝓝 0, (1 + e) ^ d * f K.carrier < a :=
      (tendsto_order.mp hc.continuousAt).2 a (by simpa using ha)
    have hsmall : ∀ᶠ e : ℝ in 𝓝 0, e < 1 := Iio_mem_nhds zero_lt_one
    have hpos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
    obtain ⟨e, he, he', hea⟩ :=
      (hpos.and ((hsmall.and hv).filter_mono nhdsWithin_le_nhds)).exists
    exact (hlocal he he').mono fun _ h => h.2.trans_lt hea

theorem continuous_circumference_positiveBody :
    Continuous (fun K : PositiveBody => (circumference K.carrier).toReal) := by
  apply continuous_positiveBody_of_monotone_homogeneous (fun S => (circumference S).toReal) 1
  · intro K L h
    apply ENNReal.toReal_mono
      (circumference_ne_top_of_bounded L.1.isClosed L.1.convex L.2 L.1.isBounded)
    exact circumference_mono_of_compact K.1.isClosed K.1.convex K.2 L.1.isCompact h
  · intro K x r hr
    rw [K.homothety_carrier x hr.ne', circumference_homothety _ _ hr.ne', ENNReal.toReal_mul,
      abs_of_pos hr, ENNReal.toReal_ofReal hr.le, pow_one]

theorem continuous_volume_positiveBody :
    Continuous (fun K : PositiveBody => (volume K.carrier).toReal) := by
  apply continuous_positiveBody_of_monotone_homogeneous (fun S => (volume S).toReal) 2
  · intro K L h
    exact ENNReal.toReal_mono L.1.isBounded.measure_lt_top.ne (measure_mono h)
  · intro K x r hr
    have hd : Module.finrank ℝ Plane = 2 := by simp
    rw [K.homothety_carrier x hr.ne', Measure.addHaar_image_homothety, hd, abs_of_nonneg (sq_nonneg r),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- A partition into positive compact convex pieces, before imposing any boundary condition. -/
structure BodyPartition (K : PositiveBody) (n : ℕ) where
  piece : Fin n → PositiveBody
  union_eq : (⋃ i, (piece i).carrier) = K.carrier
  disjoint_interiors : Pairwise (fun i j =>
    Disjoint (interior (piece i).carrier) (interior (piece j).carrier))
  volume_eq : ∀ i, volume (piece i).carrier = volume K.carrier / n

theorem BodyPartition.piece_subset {K : PositiveBody} {n : ℕ}
    (Q : BodyPartition K n) (i : Fin n) : (Q.piece i).carrier ⊆ K.carrier := by
  rw [← Q.union_eq]
  exact subset_iUnion (fun j => (Q.piece j).carrier) i

def BodyPartition.one (K : PositiveBody) : BodyPartition K 1 where
  piece := fun _ => K
  union_eq := iUnion_const _
  disjoint_interiors := fun _ _ h => (h (Subsingleton.elim ..)).elim
  volume_eq := by simp

-- The common-value refinement uses the induction pattern of Akopyan, Avvakumov and
-- Karasev, Convex fair partitions into an arbitrary number of pieces, arXiv:1804.03057, §4.
/-- Compose equipartitions, using a rectangular family of pieces. -/
def BodyPartition.refine {K : PositiveBody} {m n : ℕ} (Q : BodyPartition K m)
    (R : ∀ i, BodyPartition (Q.piece i) n) : BodyPartition K (m * n) := by
  let e : (Fin m × Fin n) ≃ Fin (m * n) := finProdFinEquiv
  let P : Fin (m * n) → PositiveBody := fun j => (R (e.symm j).1).piece (e.symm j).2
  refine ⟨P, ?_, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact Q.piece_subset _ ((R _).piece_subset _ hj)
    · intro hx
      rw [← Q.union_eq] at hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      rw [← (R i).union_eq] at hi
      obtain ⟨j, hj⟩ := mem_iUnion.mp hi
      refine mem_iUnion.mpr ⟨e (i, j), ?_⟩
      change x ∈ ((R (e.symm (e (i, j))).1).piece (e.symm (e (i, j))).2).carrier
      rwa [e.symm_apply_apply]
  · intro i j hij
    by_cases he : (e.symm i).1 = (e.symm j).1
    · have hne : (e.symm i).2 ≠ (e.symm j).2 :=
        fun h => hij (e.symm.injective (Prod.ext he h))
      change Disjoint (interior ((R (e.symm i).1).piece (e.symm i).2).carrier)
        (interior ((R (e.symm j).1).piece (e.symm j).2).carrier)
      rw [← he]
      exact (R _).disjoint_interiors hne
    · exact (Q.disjoint_interiors he).mono
        (interior_mono ((R _).piece_subset _)) (interior_mono ((R _).piece_subset _))
  · intro j
    change volume ((R (e.symm j).1).piece (e.symm j).2).carrier = _
    rw [(R _).volume_eq, Q.volume_eq]
    simp only [div_eq_mul_inv, Nat.cast_mul, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top n))
      (Or.inl (ENNReal.natCast_ne_top m)), mul_assoc]

theorem BodyPartition.refine_piece_property {K : PositiveBody} {m n : ℕ}
    (Q : BodyPartition K m) (R : ∀ i, BodyPartition (Q.piece i) n)
    {S : PositiveBody → Prop} (h : ∀ i j, S ((R i).piece j)) :
    ∀ j, S ((Q.refine R).piece j) :=
  fun j => h (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

/-- Removing points on the boundary of the ambient body leaves the interior, volume and
circumference of a full-dimensional convex piece intact. -/
theorem inter_preserves_positive_piece {C K : Set Plane}
    (hC : Convex ℝ C) (hCn : (interior C).Nonempty)
    (hK : Convex ℝ K) (hKn : (interior K).Nonempty) (hsub : K ⊆ closure C) :
    interior (K ∩ C) = interior K ∧ volume (K ∩ C) = volume K ∧
      circumference (K ∩ C) = circumference K := by
  have hI : interior (K ∩ C) = interior K := by
    rw [interior_inter, inter_eq_left]
    exact (interior_mono hsub).trans (hC.interior_closure_eq_interior_of_nonempty_interior hCn).le
  refine ⟨hI, ?_, ?_⟩
  · rw [volume_eq_volume_interior (hK.inter hC), volume_eq_volume_interior hK, hI]
  · have hne : (interior (K ∩ C)).Nonempty := hI ▸ hKn
    have hcl := (hK.inter hC).closure_interior_eq_closure_of_nonempty_interior hne
    rw [hI, hK.closure_interior_eq_closure_of_nonempty_interior hKn] at hcl
    simp only [circumference, frontier, hI, ← hcl]

section WeightedCells

variable {ι : Type*} [Fintype ι] [Nonempty ι]

noncomputable def affineScore (v : ι → Plane) (w : ι → ℝ) (i : ι) (x : Plane) : ℝ :=
  ⟪v i, x⟫ + w i

theorem continuous_affineScore (v : ι → Plane) (w : ι → ℝ) (i : ι) :
    Continuous (affineScore v w i) :=
  (continuous_const.inner continuous_id).add continuous_const

noncomputable def scoreMax (v : ι → Plane) (w : ι → ℝ) (x : Plane) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => affineScore v w i x)

theorem score_le_max (v : ι → Plane) (w : ι → ℝ) (x : Plane) (i : ι) :
    affineScore v w i x ≤ scoreMax v w x := by
  unfold scoreMax
  exact Finset.le_sup' (s := Finset.univ) (fun j => affineScore v w j x) (Finset.mem_univ i)

theorem exists_score_eq_max (v : ι → Plane) (w : ι → ℝ) (x : Plane) :
    ∃ i, scoreMax v w x = affineScore v w i x := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i => affineScore v w i x)
  exact ⟨i, hi⟩

theorem scoreMax_le_iff {v : ι → Plane} {w : ι → ℝ} {x : Plane} {r : ℝ} :
    scoreMax v w x ≤ r ↔ ∀ i, affineScore v w i x ≤ r := by
  simp [scoreMax, Finset.sup'_le_iff]

theorem continuous_scoreMax (v : ι → Plane) (w : ι → ℝ) :
    Continuous (scoreMax v w) :=
  Continuous.finset_sup'_apply _ fun i _ => continuous_affineScore v w i

noncomputable def expandedCell (C : Set Plane) (v : ι → Plane) (w : ι → ℝ)
    (i : ι) (r : ℝ) : Set Plane :=
  C ∩ ⋂ j, {x | affineScore v w j x ≤ affineScore v w i x + r}

abbrev weightedCell (C : Set Plane) (v : ι → Plane) (w : ι → ℝ) (i : ι) : Set Plane :=
  expandedCell C v w i 0

theorem mem_expandedCell {C : Set Plane} {v : ι → Plane} {w : ι → ℝ}
    {i : ι} {r : ℝ} {x : Plane} :
    x ∈ expandedCell C v w i r ↔ x ∈ C ∧ ∀ j, affineScore v w j x ≤ affineScore v w i x + r := by
  simp [expandedCell]

theorem isClosed_expandedCell {C : Set Plane} (hC : IsClosed C)
    (v : ι → Plane) (w : ι → ℝ) (i : ι) (r : ℝ) :
    IsClosed (expandedCell C v w i r) :=
  hC.inter (isClosed_iInter fun j => isClosed_le (continuous_affineScore v w j)
    ((continuous_affineScore v w i).add continuous_const))

theorem convex_expandedCell {C : Set Plane} (hC : Convex ℝ C)
    (v : ι → Plane) (w : ι → ℝ) (i : ι) (r : ℝ) :
    Convex ℝ (expandedCell C v w i r) := by
  refine hC.inter (convex_iInter fun j => ?_)
  let f : Plane →L[ℝ] ℝ := InnerProductSpace.toDual ℝ Plane (v j - v i)
  have h : {x | affineScore v w j x ≤ affineScore v w i x + r} =
      f ⁻¹' Iic (w i + r - w j) := by
    ext x
    simp only [mem_setOf_eq, affineScore, mem_preimage, mem_Iic, f,
      InnerProductSpace.toDual_apply_apply, inner_sub_left]
    constructor <;> intro h <;> linarith
  rw [h]
  exact (convex_Iic _).linear_preimage f.toLinearMap

theorem volume_level_eq_zero {f : Plane →L[ℝ] ℝ} (hf : f ≠ 0) (a : ℝ) :
    volume (f ⁻¹' {a}) = 0 := by
  have hc : Convex ℝ (f ⁻¹' {a}) := (convex_singleton _).linear_preimage f.toLinearMap
  have hsurj : Function.Surjective f := by
    have hx : ∃ x, f x ≠ 0 := by
      by_contra! he
      exact hf (ContinuousLinearMap.ext fun x => he x)
    obtain ⟨x, hx⟩ := hx
    intro b
    refine ⟨(b / f x) • x, ?_⟩
    simp [div_mul_cancel₀ _ hx]
  rw [volume_eq_volume_interior hc, ← (f.isOpenMap hsurj).preimage_interior_eq_interior_preimage
    f.continuous]
  simp

theorem weightedCell_inter_null (C : Set Plane) {v : ι → Plane}
    (hv : Function.Injective v) (w : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    volume (weightedCell C v w i ∩ weightedCell C v w j) = 0 := by
  let f : Plane →L[ℝ] ℝ := InnerProductSpace.toDual ℝ Plane (v j - v i)
  have hf : f ≠ 0 := by
    intro he
    have he' : (InnerProductSpace.toDual ℝ Plane) (v j - v i) =
        (InnerProductSpace.toDual ℝ Plane) 0 := by rw [map_zero]; exact he
    exact hij ((hv (sub_eq_zero.mp ((InnerProductSpace.toDual ℝ Plane).injective he'))).symm)
  refine measure_mono_null (t := f ⁻¹' {w i - w j}) ?_ (volume_level_eq_zero hf _)
  intro x hx
  have hi := (mem_expandedCell.mp hx.1).2 j
  have hj := (mem_expandedCell.mp hx.2).2 i
  simp only [mem_preimage, mem_singleton_iff, f, InnerProductSpace.toDual_apply_apply, inner_sub_left]
  unfold affineScore at hi hj
  linarith

theorem iUnion_weightedCell (C : Set Plane) (v : ι → Plane) (w : ι → ℝ) :
    (⋃ i, weightedCell C v w i) = C := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact (mem_expandedCell.mp hi).1
  intro hx
  obtain ⟨i, hi⟩ := exists_score_eq_max v w x
  refine mem_iUnion.mpr ⟨i, mem_expandedCell.mpr ⟨hx, fun j => ?_⟩⟩
  simpa [hi] using score_le_max v w x j

theorem sum_volume_weightedCell {C : Set Plane} (hC : IsClosed C)
    {v : ι → Plane} (hv : Function.Injective v) (w : ι → ℝ) :
    ∑ i, volume (weightedCell C v w i) = volume C := by
  have hd : Pairwise (fun i j => AEDisjoint volume (weightedCell C v w i) (weightedCell C v w j)) :=
    fun _ _ h => weightedCell_inter_null C hv w h
  calc
    _ = ∑' i, volume (weightedCell C v w i) := by rw [tsum_fintype]
    _ = volume (⋃ i, weightedCell C v w i) :=
      (measure_iUnion₀ hd (fun i => (isClosed_expandedCell hC v w i 0).nullMeasurableSet)).symm
    _ = volume C := congrArg volume (iUnion_weightedCell C v w)

noncomputable def weightObjective (C : Set Plane) (v : ι → Plane) (w : ι → ℝ) : ℝ :=
  (∫ x in C, scoreMax v w x ∂volume) - (volume.real C / Fintype.card ι) * ∑ i, w i

theorem scoreMax_lip (v : ι → Plane) (x : Plane) (w w' : ι → ℝ) :
    ‖scoreMax v w x - scoreMax v w' x‖ ≤ ‖w - w'‖ := by
  have h (a b : ι → ℝ) : scoreMax v a x - scoreMax v b x ≤ ‖a - b‖ := by
    obtain ⟨i, hi⟩ := exists_score_eq_max v a x
    have h₁ := score_le_max v b x i
    have h₂ := norm_le_pi_norm (a - b) i
    change ‖a i - b i‖ ≤ _ at h₂
    rw [Real.norm_eq_abs] at h₂
    unfold affineScore at hi h₁
    linarith [le_abs_self (a i - b i)]
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by have hb := h w' w; rw [norm_sub_rev] at hb; linarith, h w w'⟩

theorem continuous_weightObjective {C : Set Plane} (hC : IsCompact C) (v : ι → Plane) :
    Continuous (weightObjective C v) := by
  let μ := (volume : Measure Plane).restrict C
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hC.isBounded.measure_lt_top.ne
  have hInt (w : ι → ℝ) : Integrable (scoreMax v w) μ :=
    (continuous_scoreMax v w).continuousOn.integrableOn_compact hC
  have hL : LipschitzWith ⟨volume.real C, ENNReal.toReal_nonneg⟩
      (fun w => ∫ x, scoreMax v w x ∂μ) := by
    refine LipschitzWith.of_dist_le_mul fun w w' => ?_
    change dist _ _ ≤ volume.real C * dist w w'
    simp only [dist_eq_norm, ← integral_sub (hInt w) (hInt w')]
    simpa [μ, mul_comm] using (norm_integral_le_of_norm_le_const (μ := μ)
      (ae_of_all μ (fun x => scoreMax_lip v x w w')))
  exact hL.continuous.sub (continuous_const.mul (continuous_finset_sum _ fun i _ => continuous_apply i))

theorem scoreMax_add_const (v : ι → Plane) (w : ι → ℝ) (b : ℝ) (x : Plane) :
    scoreMax v (fun i => w i + b) x = scoreMax v w x + b := by
  apply le_antisymm
  · refine scoreMax_le_iff.mpr fun j => ?_
    have h := score_le_max v w x j
    unfold affineScore at h ⊢
    linarith
  · obtain ⟨i, hi⟩ := exists_score_eq_max v w x
    have h := score_le_max v (fun j => w j + b) x i
    unfold affineScore at h hi
    linarith

theorem weightObjective_add_const {C : Set Plane} (hC : IsCompact C)
    (v : ι → Plane) (w : ι → ℝ) (b : ℝ) :
    weightObjective C v (fun i => w i + b) = weightObjective C v w := by
  have hfin : volume C ≠ ∞ := hC.isBounded.measure_lt_top.ne
  letI : IsFiniteMeasure (volume.restrict C) := isFiniteMeasure_restrict.mpr hfin
  have hI : IntegrableOn (scoreMax v w) C :=
    (continuous_scoreMax v w).continuousOn.integrableOn_compact hC
  unfold weightObjective
  simp only [scoreMax_add_const, integral_add hI (integrable_const b), integral_const,
    measureReal_restrict_apply_univ, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  <;> ring

theorem exists_min_weightObjective (C : PositiveBody) (v : ι → Plane) :
    ∃ w, ∀ w', weightObjective C.carrier v w ≤ weightObjective C.carrier v w' := by
  open scoped BigOperators in
  classical
  let A := volume.real C.carrier
  let a := A / (Fintype.card ι : ℝ)
  have hA : 0 < A := ENNReal.toReal_pos
    ((convex_interior_nonempty_iff_volume_ne_zero C.1.convex).mp C.2) C.1.isBounded.measure_lt_top.ne
  have ha : 0 < a := div_pos hA (by exact_mod_cast Fintype.card_pos)
  obtain ⟨R, hR, hCv⟩ := C.1.isBounded.exists_pos_norm_le
  let B := (∑ i, ‖v i‖) * R
  have hB (i : ι) (x : Plane) (hx : x ∈ C.carrier) : -B ≤ ⟪v i, x⟫ := by
    have hn := (abs_real_inner_le_norm (v i) x).trans
      (mul_le_mul (Finset.single_le_sum (fun j _ => norm_nonneg (v j)) (Finset.mem_univ i))
        (hCv x hx) (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    exact (abs_le.mp (show |⟪v i, x⟫| ≤ B from hn)).1
  let F := weightObjective C.carrier v
  let S : Set (ι → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ (∃ i, w i = 0) ∧ F w ≤ F 0}
  have hS : IsClosed S := by
    have hs : S = (⋂ i, {w : ι → ℝ | 0 ≤ w i}) ∩
        (⋃ i, {w : ι → ℝ | w i = 0}) ∩ {w | F w ≤ F 0} := by
      ext w
      simp only [S, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_iUnion, and_assoc]
    rw [hs]
    exact ((isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
      (isClosed_iUnion_of_finite (fun i => isClosed_eq (continuous_apply i) continuous_const))).inter
      (isClosed_le (continuous_weightObjective C.1.isCompact v) continuous_const)
  have h0 : (0 : ι → ℝ) ∈ S := ⟨fun _ => le_rfl, ⟨Classical.arbitrary ι, rfl⟩, le_rfl⟩
  have hcoer (w : ι → ℝ) (hw : w ∈ S) (i : ι) : w i ≤ (F 0 + A * B) / a := by
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
    have hjmax (k : ι) : w k ≤ w j := hj ▸ Finset.le_sup' w (Finset.mem_univ k)
    obtain ⟨k, hk⟩ := hw.2.1
    have hsum : w j ≤ ∑ l, (w j - w l) := by
      simpa [hk] using Finset.single_le_sum (f := fun l => w j - w l)
        (fun l _ => sub_nonneg.mpr (hjmax l)) (Finset.mem_univ k)
    let μ := (volume : Measure Plane).restrict C.carrier
    letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr C.1.isBounded.measure_lt_top.ne
    have hint : (∫ _ : Plane, -B + w j ∂μ) ≤ ∫ x, scoreMax v w x ∂μ := by
      refine integral_mono_ae (integrable_const _) ((continuous_scoreMax v w).continuousOn.integrableOn_compact
        C.1.isCompact) ?_
      filter_upwards [ae_restrict_mem C.1.isClosed.measurableSet] with x hx
      have h := score_le_max v w x j
      unfold affineScore at h
      linarith [hB j x hx]
    have hint' : A * (-B + w j) ≤ ∫ x in C.carrier, scoreMax v w x ∂volume := by
      simpa [μ, A, integral_const, measureReal_restrict_apply_univ, smul_eq_mul] using hint
    have ham : a * Fintype.card ι = A := by
      dsimp [a]
      exact div_mul_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero)
    have hsum' : a * w j ≤ a * ((Fintype.card ι : ℝ) * w j - ∑ l, w l) := by
      apply mul_le_mul_of_nonneg_left _ ha.le
      simpa [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] using hsum
    have hf0 : F w ≤ F 0 := hw.2.2
    dsimp only [F, weightObjective] at hf0
    change _ - a * ∑ l, w l ≤ F 0 at hf0
    apply (hjmax i).trans
    apply (le_div_iff₀ ha).mpr
    linarith [show a * ((Fintype.card ι : ℝ) * w j) = A * w j by rw [← mul_assoc, ham]]
  have hbnd : Bornology.IsBounded S := by
    let D := (F 0 + A * B) / a
    have hD : 0 ≤ D := hcoer 0 h0 (Classical.arbitrary ι)
    refine isBounded_closedBall.subset (show S ⊆ closedBall 0 D from ?_)
    intro w hw
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hD]
    intro i
    rw [Real.norm_of_nonneg (hw.1 i)]
    exact hcoer w hw i
  obtain ⟨w, hw, hm⟩ := (isCompact_iff_isClosed_bounded.mpr ⟨hS, hbnd⟩).exists_isMinOn
    ⟨0, h0⟩ (continuous_weightObjective C.1.isCompact v).continuousOn
  refine ⟨w, fun w' => ?_⟩
  by_cases h : F w' ≤ F 0
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty w'
    let w'' : ι → ℝ := fun j => w' j + -(w' i)
    have he : F w'' = F w' := weightObjective_add_const C.1.isCompact v w' _
    have hm' : w'' ∈ S := by
      refine ⟨fun j => ?_, ⟨i, by simp [w'']⟩, he.symm ▸ h⟩
      have hj : w' i ≤ w' j := hi ▸ Finset.inf'_le w' (Finset.mem_univ j)
      dsimp [w'']
      linarith
    change F w ≤ F w'
    rw [← he]
    exact hm hm'
  · exact hw.2.2.trans (le_of_not_ge h)

/-- At a minimum of the weight objective, increasing just one weight bounds the area
from below by the target area. Continuity of measure from above then removes the increment. -/
theorem volume_weightedCell_ge_of_min {C : Set Plane} (hC : IsCompact C)
    (v : ι → Plane) {w : ι → ℝ}
    (hw : ∀ w', weightObjective C v w ≤ weightObjective C v w') (i : ι) :
    volume C / Fintype.card ι ≤ volume (weightedCell C v w i) := by
  classical
  let a := volume.real C / (Fintype.card ι : ℝ)
  let μ := (volume : Measure Plane).restrict C
  have hf : volume C ≠ ∞ := hC.isBounded.measure_lt_top.ne
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hf
  have hI (b : ι → ℝ) : Integrable (scoreMax v b) μ :=
    (continuous_scoreMax v b).continuousOn.integrableOn_compact hC
  have hbound (r : ℝ) (hr : 0 < r) : volume C / Fintype.card ι ≤
      volume (expandedCell C v w i r) := by
    let E := expandedCell C v w i r
    have hE : IsClosed E := isClosed_expandedCell hC.isClosed v w i r
    have hsub : E ⊆ C := fun _ hx => (mem_expandedCell.mp hx).1
    let u : ι → ℝ := fun j => w j + if j = i then r else 0
    have hsum : (∑ j, u j) = (∑ j, w j) + r := by
      simp [u, Finset.sum_add_distrib]
    have ha : a * r ≤ (∫ x, scoreMax v u x ∂μ) - ∫ x, scoreMax v w x ∂μ := by
      have h := hw u
      unfold weightObjective at h
      rw [hsum] at h
      change (∫ x, scoreMax v w x ∂μ) - a * (∑ j, w j) ≤
        (∫ x, scoreMax v u x ∂μ) - a * ((∑ j, w j) + r) at h
      linarith
    have hcomp : (∫ x, (scoreMax v u x - scoreMax v w x) ∂μ) ≤
        ∫ x, E.indicator (fun _ => r) x ∂μ := by
      refine integral_mono_ae ((hI u).sub (hI w)) ((integrable_const r).indicator hE.measurableSet) ?_
      filter_upwards [ae_restrict_mem hC.isClosed.measurableSet] with x hx
      obtain ⟨j, hj⟩ := exists_score_eq_max v u x
      by_cases he : j = i
      · subst j
        have hshift (k : ι) : affineScore v w k x ≤ affineScore v u k x := by
          by_cases hh : k = i <;> simp [affineScore, u, hh, hr.le, le_add_iff_nonneg_right,
            add_assoc]
        have hi : affineScore v u i x = affineScore v w i x + r := by
          simp [affineScore, u, add_assoc]
        have hmem : x ∈ E := mem_expandedCell.mpr
          ⟨hx, fun k => (hshift k).trans ((score_le_max v u x k).trans_eq (hj.trans hi))⟩
        rw [indicator_of_mem hmem, hj, hi]
        linarith [score_le_max v w x i]
      · have hh : scoreMax v u x ≤ scoreMax v w x := by
          rw [hj]
          simpa [affineScore, u, he] using score_le_max v w x j
        exact (sub_nonpos.mpr hh).trans (indicator_nonneg (s := E) (fun _ _ => hr.le) x)
    rw [integral_sub (hI u) (hI w), integral_indicator hE.measurableSet, integral_const] at hcomp
    dsimp only [μ] at hcomp
    rw [measureReal_restrict_apply_univ, measureReal_restrict_apply hE.measurableSet, inter_eq_left.mpr hsub, smul_eq_mul] at hcomp
    have harea : a ≤ volume.real E :=
      le_of_mul_le_mul_right (by simpa [mul_comm] using ha.trans hcomp) hr
    refine (ENNReal.toReal_le_toReal ?_ (measure_ne_top_of_subset hsub hf)).mp ?_
    · exact ENNReal.div_ne_top hf (by simp [Fintype.card_ne_zero])
    · simpa [MeasureTheory.measureReal_def, a, ENNReal.toReal_div] using harea
  let δ (k : ℕ) : ℝ := 1 / (k + 1)
  let D (k : ℕ) := expandedCell C v w i (δ k)
  have hδ (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have hD : Antitone D := by
    intro m n hmn x hx
    obtain ⟨hxc, hmax⟩ := mem_expandedCell.mp hx
    refine mem_expandedCell.mpr ⟨hxc, fun j => (hmax j).trans ?_⟩
    have hle : δ n ≤ δ m := by
      apply one_div_le_one_div_of_le (by positivity)
      exact add_le_add (by exact_mod_cast hmn) le_rfl
    linarith
  have hInter : (⋂ k, D k) = weightedCell C v w i := by
    ext x
    simp only [D, mem_iInter, mem_expandedCell, add_zero]
    constructor
    · intro h
      refine ⟨(h 0).1, fun j => ?_⟩
      by_contra! hlt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      have hk' : δ k < affineScore v w j x - affineScore v w i x := hk
      linarith [(h k).2 j]
    · rintro ⟨hx, h⟩ k
      exact ⟨hx, fun j => by linarith [h j, hδ k]⟩
  rw [← hInter, hD.measure_iInter
    (fun k => (isClosed_expandedCell hC.isClosed v w i (δ k)).nullMeasurableSet)
    ⟨0, measure_ne_top_of_subset (fun x hx => (mem_expandedCell.mp hx).1) hf⟩]
  exact le_iInf fun k => hbound (δ k) (hδ k)

/-- Equal-area affine-score cells for every ordered tuple of distinct sites. -/
theorem exists_eq_volume_weightedCell (C : PositiveBody) {v : ι → Plane}
    (hv : Function.Injective v) :
    ∃ w : ι → ℝ, ∀ i, volume (weightedCell C.carrier v w i) =
      volume C.carrier / Fintype.card ι := by
  obtain ⟨w, hw⟩ := exists_min_weightObjective C v
  refine ⟨w, fun i => ?_⟩
  have hf : volume C.carrier ≠ ∞ := C.1.isBounded.measure_lt_top.ne
  have hf' (j : ι) : volume (weightedCell C.carrier v w j) ≠ ∞ :=
    measure_ne_top_of_subset (fun _ hx => (mem_expandedCell.mp hx).1) hf
  have hdiv : volume C.carrier / Fintype.card ι ≠ ∞ :=
    ENNReal.div_ne_top hf (by simp [Fintype.card_ne_zero])
  have hle (j : ι) := volume_weightedCell_ge_of_min C.1.isCompact v hw j
  have hsum : (∑ j, (volume (weightedCell C.carrier v w j)).toReal) = (volume C.carrier).toReal := by
    rw [← ENNReal.toReal_sum (fun j _ => hf' j), sum_volume_weightedCell C.1.isClosed hv]
  let a := (volume C.carrier / Fintype.card ι).toReal
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ha : (∑ _ : ι, a) = (volume C.carrier).toReal := by
    simp [a, ENNReal.toReal_div, hcard, mul_div_cancel₀]
  have hi := (Finset.sum_eq_sum_iff_of_le
    (fun j _ => ENNReal.toReal_mono (hf' j) (hle j))).mp (ha.trans hsum.symm) i (Finset.mem_univ i)
  exact le_antisymm ((ENNReal.toReal_le_toReal (hf' i) hdiv).mp hi.ge) (hle i)

end WeightedCells

/-- Package the weighted cells with the coverage, disjointness and measure data. -/
theorem exists_weighted_bodyPartition (C : PositiveBody) {n : ℕ} (hn : 0 < n)
    {v : Fin n → Plane} (hv : Function.Injective v) :
    ∃ (w : Fin n → ℝ) (Q : BodyPartition C n),
      ∀ i, (Q.piece i).carrier = weightedCell C.carrier v w i := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨w, hw⟩ := exists_eq_volume_weightedCell C hv
  let S i := weightedCell C.carrier v w i
  have hcv i : Convex ℝ (S i) := convex_expandedCell C.1.convex v w i 0
  have hclosed i : IsClosed (S i) := isClosed_expandedCell C.1.isClosed v w i 0
  have hcompact i : IsCompact (S i) :=
    C.1.isCompact.of_isClosed_subset (hclosed i) (fun _ hx => (mem_expandedCell.mp hx).1)
  have hvol i : volume (S i) = volume C.carrier / n := by simpa [S] using hw i
  have hinter i : (interior (S i)).Nonempty := by
    apply (convex_interior_nonempty_iff_volume_ne_zero (hcv i)).mpr
    rw [hvol]
    exact ENNReal.div_ne_zero.mpr
      ⟨(convex_interior_nonempty_iff_volume_ne_zero C.1.convex).mp C.2,
        ENNReal.natCast_ne_top _⟩
  let pieces (i : Fin n) : PositiveBody :=
    ⟨⟨S i, hcv i, hcompact i, (hinter i).mono interior_subset⟩, hinter i⟩
  refine ⟨w, ⟨pieces, iUnion_weightedCell C.carrier v w, ?_, hvol⟩, fun _ => rfl⟩
  intro i j hij
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  intro hne
  exact ((isOpen_interior.inter isOpen_interior).measure_ne_zero volume hne)
    (measure_mono_null (inter_subset_inter interior_subset interior_subset)
      (weightedCell_inter_null C.carrier hv w hij))

section UniqueCells

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The change in objective, starting at balanced cells, is a sum of nonnegative
integrated score deficits. -/
theorem weightObjective_sub_eq_scoreDeficits (C : PositiveBody)
    {v : ι → Plane} (hv : Function.Injective v) {w : ι → ℝ}
    (hw : ∀ i, volume (weightedCell C.carrier v w i) = volume C.carrier / Fintype.card ι)
    (u : ι → ℝ) :
    weightObjective C.carrier v u - weightObjective C.carrier v w =
      ∑ i, ∫ x in weightedCell C.carrier v w i, (scoreMax v u x - affineScore v u i x) := by
  let S i := weightedCell C.carrier v w i
  let a := volume.real C.carrier / (Fintype.card ι : ℝ)
  let g x := scoreMax v u x - scoreMax v w x
  have hcl i : IsClosed (S i) := isClosed_expandedCell C.1.isClosed v w i 0
  have hsub i : S i ⊆ C.carrier := fun _ hx => (mem_expandedCell.mp hx).1
  have hfin i : volume (S i) ≠ ∞ := measure_ne_top_of_subset (hsub i) C.1.isBounded.measure_lt_top.ne
  have hd : Pairwise (fun i j => AEDisjoint volume (S i) (S j)) :=
    fun _ _ h => weightedCell_inter_null C.carrier hv w h
  have hmass i : volume.real (S i) = a := by
    rw [MeasureTheory.measureReal_def, hw i]
    simp [a, MeasureTheory.measureReal_def, ENNReal.toReal_div]
  have hgc : Continuous g := (continuous_scoreMax v u).sub (continuous_scoreMax v w)
  have hg : IntegrableOn g C.carrier := hgc.continuousOn.integrableOn_compact C.1.isCompact
  have hw_i (i : ι) : (∫ x in S i, (scoreMax v u x - affineScore v u i x)) =
      (∫ x in S i, g x) - a * (u i - w i) := by
    letI : IsFiniteMeasure (volume.restrict (S i)) := isFiniteMeasure_restrict.mpr (hfin i)
    rw [← hmass i, ← smul_eq_mul, ← measureReal_restrict_apply_univ, ← integral_const,
      ← integral_sub (hg.mono_set (hsub i)) (integrable_const (u i - w i))]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (hcl i).measurableSet] with x hx
    have he : scoreMax v w x = affineScore v w i x :=
      (scoreMax_le_iff.mpr (by simpa using (mem_expandedCell.mp hx).2)).antisymm
        (score_le_max v w x i)
    dsimp [g]
    rw [he]
    unfold affineScore
    ring
  have hu : (⋃ i, S i) = C.carrier := iUnion_weightedCell C.carrier v w
  have hgSum : (∫ x in C.carrier, g x) = ∑ i, ∫ x in S i, g x := by
    have hg' : IntegrableOn g (⋃ i, S i) := hu.symm ▸ hg
    have he := integral_iUnion_ae (fun i => (hcl i).nullMeasurableSet) hd hg'
    rw [hu, tsum_fintype] at he
    exact he
  calc
    _ = (∫ x in C.carrier, g x) - a * ∑ i, (u i - w i) := by
      unfold weightObjective
      dsimp [a, g]
      rw [integral_sub ((continuous_scoreMax v u).continuousOn.integrableOn_compact C.1.isCompact)
        ((continuous_scoreMax v w).continuousOn.integrableOn_compact C.1.isCompact), Finset.sum_sub_distrib]
      ring
    _ = _ := by
      change _ = ∑ i, ∫ x in S i, (scoreMax v u x - affineScore v u i x)
      rw [hgSum]
      simp_rw [hw_i]
      simp only [Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]

theorem weightObjective_isMin_of_eq_mass (C : PositiveBody)
    {v : ι → Plane} (hv : Function.Injective v) {w : ι → ℝ}
    (hw : ∀ i, volume (weightedCell C.carrier v w i) = volume C.carrier / Fintype.card ι) :
    ∀ u, weightObjective C.carrier v w ≤ weightObjective C.carrier v u := by
  intro u
  rw [← sub_nonneg, weightObjective_sub_eq_scoreDeficits C hv hw]
  exact Finset.sum_nonneg fun i _ =>
    integral_nonneg fun x => sub_nonneg.mpr (score_le_max v u x i)

theorem weightedCell_eq_of_eq_mass (C : PositiveBody) {v : ι → Plane}
    (hv : Function.Injective v) {w u : ι → ℝ}
    (hw : ∀ i, volume (weightedCell C.carrier v w i) = volume C.carrier / Fintype.card ι)
    (hu : ∀ i, volume (weightedCell C.carrier v u i) = volume C.carrier / Fintype.card ι)
    (i : ι) :
    weightedCell C.carrier v w i = weightedCell C.carrier v u i := by
  have hsub {a b : ι → ℝ}
      (ha : ∀ j, volume (weightedCell C.carrier v a j) = volume C.carrier / Fintype.card ι)
      (hb : ∀ j, volume (weightedCell C.carrier v b j) = volume C.carrier / Fintype.card ι) :
      weightedCell C.carrier v a i ⊆ weightedCell C.carrier v b i := by
    let S j := weightedCell C.carrier v a j
    let d j x := scoreMax v b x - affineScore v b j x
    have hE := (weightObjective_isMin_of_eq_mass C hv hb a).antisymm
      (weightObjective_isMin_of_eq_mass C hv ha b)
    have hsum : (∑ j, ∫ x in S j, d j x) = 0 := by
      rw [← weightObjective_sub_eq_scoreDeficits C hv ha, hE, sub_self]
    have hn (j : ι) (x : Plane) : 0 ≤ d j x := sub_nonneg.mpr (score_le_max v b x j)
    have hInt : (∫ x in S i, d i x) = 0 := by
      refine (Finset.single_le_sum (fun j _ => integral_nonneg (hn j)) (Finset.mem_univ i)).trans_eq
        hsum |>.antisymm (integral_nonneg (hn i))
    have hc : Continuous (d i) := (continuous_scoreMax v b).sub (continuous_affineScore v b i)
    have hcs : IsClosed (S i) := isClosed_expandedCell C.1.isClosed v a i 0
    have hs : S i ⊆ C.carrier := fun _ hx => (mem_expandedCell.mp hx).1
    have hcmp : IsCompact (S i) := C.1.isCompact.of_isClosed_subset hcs hs
    have hIA : ∀ᵐ x ∂volume.restrict (S i), d i x = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (hn i))
        (hc.continuousOn.integrableOn_compact hcmp)).mp hInt
    have hcl : IsClosed {x | d i x = 0} := isClosed_eq hc continuous_const
    have hhd : interior (S i) ⊆ {x | d i x = 0} := by
      intro x hx
      by_contra hbad
      let U := {x | d i x = 0}ᶜ ∩ interior (S i)
      have hU : IsOpen U := hcl.isOpen_compl.inter isOpen_interior
      have hUn : U.Nonempty := ⟨x, hbad, hx⟩
      have hr : (volume.restrict (S i)) {x | d i x = 0}ᶜ = 0 := ae_iff.mp hIA
      rw [Measure.restrict_apply hcl.isOpen_compl.measurableSet] at hr
      exact hU.measure_ne_zero volume hUn
        (measure_mono_null (inter_subset_inter Subset.rfl interior_subset) hr)
    have hcv : Convex ℝ (S i) := convex_expandedCell C.1.convex v a i 0
    have hne : (interior (S i)).Nonempty := by
      apply (convex_interior_nonempty_iff_volume_ne_zero hcv).mpr
      rw [ha i]
      exact ENNReal.div_ne_zero.mpr
        ⟨(convex_interior_nonempty_iff_volume_ne_zero C.1.convex).mp C.2,
          ENNReal.natCast_ne_top _⟩
    have hz := closure_minimal hhd hcl
    rw [hcv.closure_interior_eq_closure_of_nonempty_interior hne, hcs.closure_eq] at hz
    intro x hx
    have he : scoreMax v b x = affineScore v b i x := sub_eq_zero.mp (hz hx)
    refine mem_expandedCell.mpr ⟨hs hx, fun j => ?_⟩
    simpa [Function.comp_def, he] using score_le_max v b x j
  exact subset_antisymm (hsub hw hu) (hsub hu hw)

end UniqueCells


-- Signed distance construction as in Akopyan, Avvakumov and Karasev,
-- arXiv:1804.03057, Claim 5.6.
/-- A closed set which every path from one side to the other meets has a continuous signed
distance in a locally path connected metric space. -/
theorem exists_signed_distance_of_path_separation {X : Type*} [MetricSpace X]
    [LocallyPathConnectedSpace X] {Z B T : Set X} (hc : IsClosed Z) (hne : Z.Nonempty)
    (hB : Disjoint B Z) (hT : Disjoint T Z)
    (hsep : ∀ b ∈ B, ∀ t ∈ T, ¬ JoinedIn Zᶜ b t) :
    ∃ f : X → ℝ, Continuous f ∧ (∀ x, f x = 0 ↔ x ∈ Z) ∧
      (∀ b ∈ B, f b < 0) ∧ ∀ t ∈ T, 0 < f t := by
  classical
  let U := ⋃ b ∈ B, pathComponentIn Zᶜ b
  let V := Zᶜ \ U
  have hU : IsOpen U := isOpen_iUnion fun b => isOpen_iUnion fun _ => hc.isOpen_compl.pathComponentIn b
  have hUs : U ⊆ Zᶜ := iUnion₂_subset fun _ _ => pathComponentIn_subset
  have hV : IsOpen V := by
    have he : V = ⋃ v ∈ V, pathComponentIn Zᶜ v := by
      ext x
      simp only [mem_iUnion]
      constructor
      · intro hx
        exact ⟨x, hx, mem_pathComponentIn_self hx.1⟩
      · rintro ⟨v, hv, hpath⟩
        refine ⟨pathComponentIn_subset hpath, ?_⟩
        intro hx
        obtain ⟨b, hb, hbx⟩ := (show ∃ b ∈ B, x ∈ pathComponentIn Zᶜ b by simpa [U] using hx)
        apply hv.2
        exact mem_iUnion₂.mpr ⟨b, hb, hbx.trans hpath.symm⟩
    rw [he]
    exact isOpen_iUnion fun v => isOpen_iUnion fun _ => hc.isOpen_compl.pathComponentIn v
  have hfront : frontier U ⊆ Z := by
    intro x hx
    by_contra h
    have hu : x ∉ U := by simpa [hU.interior_eq] using hx.2
    have hv : x ∈ V := ⟨h, hu⟩
    have hno : x ∈ (closure U)ᶜ := by
      rw [← interior_compl]
      exact interior_mono (show V ⊆ Uᶜ from fun _ hy => hy.2)
        (hV.interior_eq.symm ▸ hv)
    exact hno hx.1
  let f : X → ℝ := fun x => if x ∈ U then - infDist x Z else infDist x Z
  have hzero (x : X) (hx : x ∈ Z) : infDist x Z = 0 := infDist_zero_of_mem hx
  have hpos (x : X) (hx : x ∉ Z) : 0 < infDist x Z := (hc.notMem_iff_infDist_pos hne).mp hx
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · exact (continuous_infDist_pt Z).neg.if (fun x hx => by simp [hzero x (hfront hx)])
      (continuous_infDist_pt Z)
  · intro x
    by_cases hx : x ∈ Z
    · simp [hx, f, hzero x hx]
    · have hd := (hpos x hx).ne'
      by_cases hu : x ∈ U <;> simp [hx, f, hd, hu]
  · intro b hb
    have hb' : b ∉ Z := fun hz => Set.disjoint_left.mp hB hb hz
    have hbu : b ∈ U := mem_iUnion₂.mpr ⟨b, hb, mem_pathComponentIn_self hb'⟩
    simpa [f, hbu] using hpos b hb'
  · intro t ht
    have ht' : t ∉ Z := fun hz => Set.disjoint_left.mp hT ht hz
    have htu : t ∉ U := by
      intro h
      obtain ⟨b, hb, hbt⟩ := (show ∃ b ∈ B, t ∈ pathComponentIn Zᶜ b by simpa [U] using h)
      exact hsep b hb t ht hbt
    simpa [f, htu] using hpos t ht'

noncomputable def rankKernel (a b : ℝ) : ℝ := max 0 (1 - |a - b|)

noncomputable def rankTerm {n : ℕ} (x : Fin n → ℝ) (i k : Fin n) : ℝ :=
  if k < i then rankKernel (x i) (x k)
  else if i < k then -rankKernel (x i) (x k) else 0

noncomputable def rankHeight {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ k, rankTerm x i k

/-- A lift of the real coordinates to distinct planar sites. When two sites share
their first coordinate, their second coordinates follow the label order. -/
noncomputable def rankLift {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : Plane :=
  !₂[x i, rankHeight x i]

theorem rankHeight_strict_on_equal {n : ℕ} {x : Fin n → ℝ} {i j : Fin n}
    (hij : i < j) (hx : x i = x j) : rankHeight x i < rankHeight x j := by
  apply Finset.sum_lt_sum
  · intro k _
    have h : 0 ≤ rankKernel (x j) (x k) := le_max_left ..
    rw [rankTerm, rankTerm, hx]
    split_ifs <;> first | omega | linarith
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    simp [rankTerm, hij, hx, rankKernel]

theorem rankLift_injective {n : ℕ} (x : Fin n → ℝ) :
    Function.Injective (rankLift x) := by
  intro i j h
  have hx : x i = x j := congrFun (congrArg WithLp.ofLp h) 0
  have hy : rankHeight x i = rankHeight x j := congrFun (congrArg WithLp.ofLp h) 1
  rcases lt_trichotomy i j with hlt | he | hgt
  · exact ((rankHeight_strict_on_equal hlt hx).ne hy).elim
  · exact he
  · exact ((rankHeight_strict_on_equal hgt hx.symm).ne hy.symm).elim

theorem continuous_rankHeight {n : ℕ} (i : Fin n) :
    Continuous (fun x : Fin n → ℝ => rankHeight x i) := by
  unfold rankHeight
  apply continuous_finset_sum
  intro k _
  have hc : Continuous (fun x : Fin n → ℝ => rankKernel (x i) (x k)) := by
    unfold rankKernel
    exact continuous_const.max (continuous_const.sub ((continuous_apply i).sub (continuous_apply k)).abs)
  unfold rankTerm
  split_ifs
  · exact hc
  · exact hc.neg
  · exact continuous_const

theorem continuous_rankLift {n : ℕ} (i : Fin n) :
    Continuous (fun x : Fin n → ℝ => rankLift x i) := by
  unfold rankLift
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro k
  fin_cases k
  · exact continuous_apply i
  · exact continuous_rankHeight i

/-- Across a face with separated blocks, the lift depends only on each block's
internal order. This is the geometric identification behind the shuffle counts. -/
theorem rankLift_permute_separated_blocks {n : ℕ} {β : Type*} (block : Fin n → β)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ)
    (hgap : ∀ i j, block i ≠ block j → 1 ≤ |x i - x j|)
    (hord : ∀ i j, block i = block j → (σ i < σ j ↔ i < j)) (i : Fin n) :
    rankLift (x ∘ σ.symm) (σ i) = rankLift x i := by
  have hy : rankHeight (x ∘ σ.symm) (σ i) = rankHeight x i := by
    unfold rankHeight
    rw [← Equiv.sum_comp σ (fun j => rankTerm (x ∘ σ.symm) (σ i) j)]
    apply Finset.sum_congr rfl
    intro k _
    simp only [rankTerm, Function.comp_apply, Equiv.symm_apply_apply]
    by_cases h : block i = block k
    · simp only [hord i k h, hord k i h.symm]
    · have hzero : rankKernel (x i) (x k) = 0 := max_eq_left (sub_nonpos.mpr (hgap i k h))
      simp [hzero]
  unfold rankLift
  simp only [Function.comp_apply, Equiv.symm_apply_apply, hy]

section CellLimits

theorem mem_convexBody_of_tendsto {A : Type*} {l : Filter A} [l.NeBot]
    {K : A → PositiveBody} {C : PositiveBody} {z : A → Plane} {x : Plane}
    (hK : Tendsto K l (𝓝 C)) (hx : Tendsto z l (𝓝 x))
    (hmem : ∀ᶠ a in l, z a ∈ (K a).carrier) : x ∈ C.carrier := by
  have hD := tendsto_iff_dist_tendsto_zero.mp hK
  have hb := le_of_tendsto_of_tendsto ((continuous_infDist_pt C.carrier).continuousAt.tendsto.comp hx) hD
    (hmem.mono fun a ha => infDist_le_hausdorffDist_of_mem ha ConvexBody.hausdorffEDist_ne_top)
  exact (C.1.isClosed.mem_iff_infDist_zero C.1.nonempty).2 (hb.antisymm infDist_nonneg)

theorem eventually_mem_body_of_mem_interior {A : Type*} {l : Filter A}
    {K : A → PositiveBody} {C : PositiveBody} {x : Plane}
    (hK : Tendsto K l (𝓝 C)) (hx : x ∈ interior C.carrier) :
    ∀ᶠ a in l, x ∈ (K a).carrier := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  filter_upwards [Metric.tendsto_nhds.mp hK r hr] with a ha
  refine mem_of_ball_subset_of_hausdorffDist_lt (K a).1.convex (K a).1.isCompact.isComplete
    (K a).1.nonempty ConvexBody.hausdorffEDist_ne_top hball ?_
  rw [hausdorffDist_comm]
  exact ha

theorem eventually_bodies_in_cthickening {A : Type*} {l : Filter A}
    {K : A → PositiveBody} {C : PositiveBody} (hK : Tendsto K l (𝓝 C))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ a in l, (K a).carrier ⊆ cthickening ε C.carrier := by
  filter_upwards [Metric.tendsto_nhds.mp hK ε hε] with a ha x hx
  obtain ⟨y, hy, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hx ha ConvexBody.hausdorffEDist_ne_top
  exact mem_cthickening_of_dist_le x y ε C.carrier hy hxy.le

theorem eventually_subset_cthickening_of_closed_sequence_graph
    {E : Type*} [MetricSpace E] {C B : Set E} {S : ℕ → Set E} (hB : IsCompact B)
    (hb : ∀ᶠ n in atTop, S n ⊆ B)
    (hg : ∀ (φ : ℕ → ℕ) (_ : StrictMono φ) (z : ℕ → E) {x : E},
      Tendsto z atTop (𝓝 x) → (∀ n, z n ∈ S (φ n)) → x ∈ C)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, S n ⊆ cthickening ε C := by
  classical
  by_contra he
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop ((not_eventually.mp he).and_eventually hb)
  have hx (n : ℕ) : ∃ z ∈ S (φ n), z ∉ cthickening ε C := by
    by_contra! h
    exact (hbad n).1 h
  choose z hz hn using hx
  obtain ⟨x, -, ψ, hψ, hlim⟩ := hB.tendsto_subseq fun n => (hbad n).2 (hz n)
  have hmem := hg (φ ∘ ψ) (hφ.comp hψ) (z ∘ ψ) hlim (fun n => hz (ψ n))
  have hg' : ∀ᶠ n : ℕ in atTop, z (ψ n) ∈ cthickening ε C :=
    (Metric.tendsto_nhds.mp hlim ε hε).mono fun n hh =>
      mem_cthickening_of_dist_le _ x ε C hmem hh.le
  obtain ⟨n, hn'⟩ := hg'.exists
  exact hn (ψ n) hn'

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem interior_weightedCell_strict {C : Set Plane} {v : ι → Plane} (hv : Function.Injective v)
    {w : ι → ℝ} {i j : ι} (hij : j ≠ i) {x : Plane}
    (hx : x ∈ interior (weightedCell C v w i)) :
    affineScore v w j x < affineScore v w i x := by
  let f : Plane →L[ℝ] ℝ := InnerProductSpace.toDual ℝ Plane (v j - v i)
  have hf : f ≠ 0 := by
    intro h
    have he : (InnerProductSpace.toDual ℝ Plane) (v j - v i) =
        (InnerProductSpace.toDual ℝ Plane) 0 := by rw [map_zero]; exact h
    exact hij (hv (sub_eq_zero.mp ((InnerProductSpace.toDual ℝ Plane).injective he)))
  have hsurj : Function.Surjective f := by
    have hne : ∃ x, f x ≠ 0 := by
      by_contra! he
      exact hf (ContinuousLinearMap.ext fun x => he x)
    obtain ⟨y, hy⟩ := hne
    exact fun b => ⟨(b / f y) • y, by simp [div_mul_cancel₀ _ hy]⟩
  have hsub : weightedCell C v w i ⊆ f ⁻¹' Iic (w i - w j) := by
    intro y hy
    have h := (mem_expandedCell.mp hy).2 j
    unfold affineScore at h
    simp only [mem_preimage, mem_Iic, f, InnerProductSpace.toDual_apply_apply, inner_sub_left]
    linarith
  have hi := interior_mono hsub hx
  rw [f.interior_preimage hsurj, interior_Iic] at hi
  simp only [mem_preimage, mem_Iio, f, InnerProductSpace.toDual_apply_apply, inner_sub_left] at hi
  unfold affineScore
  linarith

theorem weightedCell_mem_of_tendsto {A : Type*} {l : Filter A} [l.NeBot]
    {K : A → PositiveBody} {C : PositiveBody} {v : A → ι → Plane} {v₀ : ι → Plane}
    {w : A → ι → ℝ} {w₀ : ι → ℝ} {z : A → Plane} {x : Plane} {i : ι}
    (hK : Tendsto K l (𝓝 C)) (hv : Tendsto v l (𝓝 v₀))
    (hw : Tendsto w l (𝓝 w₀)) (hx : Tendsto z l (𝓝 x))
    (hy : ∀ᶠ a in l, z a ∈ weightedCell (K a).carrier (v a) (w a) i) :
    x ∈ weightedCell C.carrier v₀ w₀ i := by
  have ht (j : ι) : Tendsto (fun a => affineScore (v a) (w a) j (z a)) l
      (𝓝 (affineScore v₀ w₀ j x)) :=
    ((((continuous_apply j).tendsto v₀).comp hv).inner hx).add
      (((continuous_apply j).tendsto w₀).comp hw)
  refine mem_expandedCell.mpr
    ⟨mem_convexBody_of_tendsto hK hx (hy.mono fun _ ha => (mem_expandedCell.mp ha).1), fun j => ?_⟩
  exact le_of_tendsto_of_tendsto (ht j) ((ht i).add_const 0)
    (hy.mono fun _ ha => (mem_expandedCell.mp ha).2 j)

theorem eventually_mem_weightedCell_of_mem_interior {A : Type*} {l : Filter A}
    {K : A → PositiveBody} {C : PositiveBody} {v : A → ι → Plane} {v₀ : ι → Plane}
    {w : A → ι → ℝ} {w₀ : ι → ℝ} {x : Plane} {i : ι}
    (hK : Tendsto K l (𝓝 C)) (hv : Tendsto v l (𝓝 v₀)) (hw : Tendsto w l (𝓝 w₀))
    (hv₀ : Function.Injective v₀) (hx : x ∈ interior (weightedCell C.carrier v₀ w₀ i)) :
    ∀ᶠ a in l, x ∈ weightedCell (K a).carrier (v a) (w a) i := by
  have ht (j : ι) : Tendsto (fun a => affineScore (v a) (w a) j x) l
      (𝓝 (affineScore v₀ w₀ j x)) :=
    ((((continuous_apply j).tendsto v₀).comp hv).inner tendsto_const_nhds).add
      (((continuous_apply j).tendsto w₀).comp hw)
  have hj (j : ι) : ∀ᶠ a in l, affineScore (v a) (w a) j x ≤ affineScore (v a) (w a) i x := by
    by_cases h : j = i
    · subst j
      exact Eventually.of_forall fun _ => le_rfl
    · exact ((ht j).eventually_lt (ht i) (interior_weightedCell_strict hv₀ h hx)).mono
        (fun _ => le_of_lt)
  have hC : x ∈ interior C.carrier := interior_mono (fun _ h => (mem_expandedCell.mp h).1) hx
  filter_upwards [eventually_mem_body_of_mem_interior hK hC, eventually_all.mpr hj] with a ha hb
  exact mem_expandedCell.mpr ⟨ha, fun j => by simpa only [add_zero] using hb j⟩

theorem eventually_weightedCells_subset_cthickening
    {K : ℕ → PositiveBody} {C : PositiveBody} {v : ℕ → ι → Plane} {v₀ : ι → Plane}
    {w : ℕ → ι → ℝ} {w₀ : ι → ℝ}
    (hK : Tendsto K atTop (𝓝 C)) (hv : Tendsto v atTop (𝓝 v₀)) (hw : Tendsto w atTop (𝓝 w₀))
    (i : ι) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, weightedCell (K n).carrier (v n) (w n) i ⊆
      cthickening ε (weightedCell C.carrier v₀ w₀ i) := by
  refine eventually_subset_cthickening_of_closed_sequence_graph
    (C.1.isCompact.cthickening (r := 1)) ?_ ?_ hε
  · exact (eventually_bodies_in_cthickening hK zero_lt_one).mono fun n hn =>
      (fun _ h => hn (mem_expandedCell.mp h).1)
  · intro φ hφ z x hz hmem
    exact weightedCell_mem_of_tendsto (hK.comp hφ.tendsto_atTop) (hv.comp hφ.tendsto_atTop)
      (hw.comp hφ.tendsto_atTop) hz (Eventually.of_forall hmem)

theorem compact_kernel_of_eventually_mem_dense
    {X : Type*} [MetricSpace X] {A : Type*} {l : Filter A}
    {K D : Set X} {S : A → Set X} (hK : IsCompact K) (hd : K ⊆ closure D)
    (hmem : ∀ x ∈ D, ∀ᶠ a in l, x ∈ S a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in l, ∀ x ∈ K, ∃ y ∈ S a, dist x y < ε := by
  have hc : K ⊆ ⋃ y : D, ball (y : X) ε := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hd hx) ε hε
    exact mem_iUnion.mpr ⟨⟨y,hy⟩, hxy⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover _ (fun _ => isOpen_ball) hc
  have he : ∀ᶠ a in l, ∀ y ∈ t, (y : X) ∈ S a :=
    (eventually_all_finset t).mpr (fun y _ => hmem y y.property)
  filter_upwards [he] with a ha x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht hx)
  exact ⟨y, ha y hy, hxy⟩

theorem tendsto_equal_mass {ι : Type*} [Fintype ι] [Nonempty ι]
    {K : ℕ → PositiveBody} {C : PositiveBody} (hK : Tendsto K atTop (𝓝 C)) :
    Tendsto (fun n => volume (K n).carrier / Fintype.card ι) atTop
      (𝓝 (volume C.carrier / Fintype.card ι)) := by
  have he (D : PositiveBody) : ENNReal.ofReal ((volume D.carrier).toReal / (Fintype.card ι : ℝ)) =
      volume D.carrier / Fintype.card ι := by
    rw [← ENNReal.toReal_natCast, ← ENNReal.toReal_div, ENNReal.ofReal_toReal]
    exact ENNReal.div_ne_top D.1.isBounded.measure_lt_top.ne (by simp [Fintype.card_ne_zero])
  simpa [Function.comp_def, he] using
    (ENNReal.continuous_ofReal.comp (continuous_volume_positiveBody.div_const (Fintype.card ι : ℝ))
      |>.tendsto C |>.comp hK)

theorem eq_volume_weightedCell_of_tendsto
    {K : ℕ → PositiveBody} {C : PositiveBody} {v : ℕ → ι → Plane} {v₀ : ι → Plane}
    {w : ℕ → ι → ℝ} {w₀ : ι → ℝ}
    (hK : Tendsto K atTop (𝓝 C)) (hv : Tendsto v atTop (𝓝 v₀)) (hw : Tendsto w atTop (𝓝 w₀))
    (hv₀ : Function.Injective v₀)
    (hm : ∀ n i, volume (weightedCell (K n).carrier (v n) (w n) i) =
      volume (K n).carrier / Fintype.card ι) (i : ι) :
    volume (weightedCell C.carrier v₀ w₀ i) = volume C.carrier / Fintype.card ι := by
  let S j := weightedCell C.carrier v₀ w₀ j
  have hsub j : S j ⊆ C.carrier := fun _ hx => (mem_expandedCell.mp hx).1
  have hfin j : volume (S j) ≠ ∞ := measure_ne_top_of_subset (hsub j) C.1.isBounded.measure_lt_top.ne
  have hcmp j : IsCompact (S j) :=
    C.1.isCompact.of_isClosed_subset (isClosed_expandedCell C.1.isClosed v₀ w₀ j 0) (hsub j)
  have hle (j : ι) : volume C.carrier / Fintype.card ι ≤ volume (S j) := by
    have ht := tendsto_measure_cthickening_of_isCompact (μ := volume) (hcmp j)
    apply ge_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
    refine le_of_tendsto (tendsto_equal_mass (ι := ι) hK) ?_
    exact (eventually_weightedCells_subset_cthickening hK hv hw j hr).mono (fun n hn => hm n j ▸ measure_mono hn)
  have hsum : (∑ j, (volume (S j)).toReal) = (volume C.carrier).toReal := by
    rw [← ENNReal.toReal_sum (fun j _ => hfin j)]
    exact congrArg ENNReal.toReal (sum_volume_weightedCell C.1.isClosed hv₀ w₀)
  let a := (volume C.carrier / Fintype.card ι).toReal
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ha : (∑ _ : ι, a) = (volume C.carrier).toReal := by
    simp [a, ENNReal.toReal_div, hcard, mul_div_cancel₀]
  have hi := (Finset.sum_eq_sum_iff_of_le
    (fun j _ => ENNReal.toReal_mono (hfin j) (hle j))).mp (ha.trans hsum.symm) i (Finset.mem_univ i)
  exact le_antisymm ((ENNReal.toReal_le_toReal (hfin i)
    (ENNReal.div_ne_top C.1.isBounded.measure_lt_top.ne (by simp [Fintype.card_ne_zero]))).mp hi.ge) (hle i)

theorem tendsto_weightedCell_as_positiveBody
    {K : ℕ → PositiveBody} {C : PositiveBody} {v : ℕ → ι → Plane} {v₀ : ι → Plane}
    {w : ℕ → ι → ℝ} {w₀ : ι → ℝ} {D : ℕ → PositiveBody} {L : PositiveBody}
    (hK : Tendsto K atTop (𝓝 C)) (hv : Tendsto v atTop (𝓝 v₀)) (hw : Tendsto w atTop (𝓝 w₀))
    (hv₀ : Function.Injective v₀) {i : ι}
    (hD : ∀ n, (D n).carrier = weightedCell (K n).carrier (v n) (w n) i)
    (hL : L.carrier = weightedCell C.carrier v₀ w₀ i) :
    Tendsto D atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / 2 := half_pos hε
  have hupper := eventually_weightedCells_subset_cthickening hK hv hw i he
  simp_rw [← hD, ← hL] at hupper
  have hlower : ∀ᶠ n in atTop, ∀ x ∈ L.carrier, ∃ y ∈ (D n).carrier, dist x y < ε / 2 := by
    refine compact_kernel_of_eventually_mem_dense (D := interior L.carrier) L.1.isCompact ?_ ?_ he
    · rw [L.1.convex.closure_interior_eq_closure_of_nonempty_interior L.2, L.1.isClosed.closure_eq]
    · simp_rw [hD, hL]
      exact fun x hx => eventually_mem_weightedCell_of_mem_interior hK hv hw hv₀ hx
  filter_upwards [hupper, hlower] with n hun hln
  have hd : hausdorffDist (D n).carrier L.carrier ≤ ε / 2 := by
    refine hausdorffDist_le_of_mem_dist he.le (fun x hx => ?_) (fun x hx => ?_)
    · have h := hun hx
      rw [L.1.isCompact.cthickening_eq_biUnion_closedBall he.le] at h
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp h
      exact ⟨y, hy, mem_closedBall.mp hxy⟩
    · obtain ⟨y, hy, hxy⟩ := hln x hx
      exact ⟨y, hy, hxy.le⟩
  exact hd.trans_lt (half_lt_self hε)

end CellLimits


section SelectedCells

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem weightedCell_shift (C : Set Plane) (v : ι → Plane) (w : ι → ℝ) (r : ℝ) (i : ι) :
    weightedCell C v (fun j => w j + r) i = weightedCell C v w i := by
  ext x
  simp only [mem_expandedCell, affineScore, add_zero, ← add_assoc, add_le_add_iff_right]

theorem weights_norm_le_of_zero_coord {C : Set Plane} {v : ι → Plane} {w : ι → ℝ}
    {j₀ : ι} (hzero : w j₀ = 0) (hne : ∀ i, (weightedCell C v w i).Nonempty)
    {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) (hC : ∀ x ∈ C, ‖x‖ ≤ R) (hv : ∀ i, ‖v i‖ ≤ M) :
    ‖w‖ ≤ 2 * M * R := by
  have hb (i j : ι) : w j - w i ≤ 2 * M * R := by
    obtain ⟨x, hx⟩ := hne i
    have h := (mem_expandedCell.mp hx).2 j
    have hbound (k : ι) : |⟪v k, x⟫| ≤ M * R :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (hv k) (hC x (mem_expandedCell.mp hx).1)
        (norm_nonneg _) hM)
    unfold affineScore at h
    linarith [(abs_le.mp (hbound i)).2, (abs_le.mp (hbound j)).1]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hb i j₀], by linarith [hb j₀ i]⟩

end SelectedCells

abbrev PlanarSites (n : ℕ) := {v : Fin n → Plane // Function.Injective v}

noncomputable def balancedPartition {n : ℕ} (hn : 0 < n)
    (C : PositiveBody) (v : PlanarSites n) : BodyPartition C n :=
  (exists_weighted_bodyPartition C hn v.2).choose_spec.choose

theorem exists_balancedPartition_weights {n : ℕ} (hn : 0 < n)
    (C : PositiveBody) (v : PlanarSites n) (j₀ : Fin n) :
    ∃ w : Fin n → ℝ, w j₀ = 0 ∧ ∀ i,
      ((balancedPartition hn C v).piece i).carrier = weightedCell C.carrier v.1 w i := by
  letI : Nonempty (Fin n) := ⟨j₀⟩
  let w : Fin n → ℝ := (exists_weighted_bodyPartition C hn v.2).choose
  have h (i : Fin n) : ((balancedPartition hn C v).piece i).carrier =
      weightedCell C.carrier v.1 w i := (exists_weighted_bodyPartition C hn v.2).choose_spec.choose_spec i
  refine ⟨fun i => w i + -(w j₀), add_neg_cancel _, fun i => ?_⟩
  rw [weightedCell_shift, ← h]

/-- Equal-area weighted cells vary continuously with the body and the distinct sites. -/
theorem continuous_balancedPiece {n : ℕ} (hn : 0 < n) (i : Fin n) :
    Continuous (fun x : PositiveBody × PlanarSites n =>
      (balancedPartition hn x.1 x.2).piece i) := by
  classical
  letI : Nonempty (Fin n) := ⟨i⟩
  apply continuous_iff_seqContinuous.mpr
  intro s x hs
  let D (a : PositiveBody × PlanarSites n) := (balancedPartition hn a.1 a.2).piece i
  change Tendsto (D ∘ s) atTop (𝓝 (D x))
  have hsK : Tendsto (fun m => (s m).1) atTop (𝓝 x.1) := continuous_fst.continuousAt.tendsto.comp hs
  have hsv : Tendsto (fun m => (s m).2.1) atTop (𝓝 x.2.1) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp hs
  have hex (a : PositiveBody × PlanarSites n) := exists_balancedPartition_weights hn a.1 a.2 i
  choose w hw hrepr using hex
  have hne (a : PositiveBody × PlanarSites n) (j : Fin n) :
      (weightedCell a.1.carrier a.2.1 (w a) j).Nonempty :=
    hrepr a j ▸ ((balancedPartition hn a.1 a.2).piece j).1.nonempty
  have hm (a : PositiveBody × PlanarSites n) (j : Fin n) :
      volume (weightedCell a.1.carrier a.2.1 (w a) j) =
        volume a.1.carrier / Fintype.card (Fin n) := by
    rw [← hrepr a j, (balancedPartition hn a.1 a.2).volume_eq, Fintype.card_fin]
  let B := cthickening 1 x.1.carrier
  obtain ⟨R, hR, hB⟩ := (x.1.1.isCompact.cthickening (r := 1)).isBounded.exists_pos_norm_le
  let M := ‖x.2.1‖ + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hbounded : ∀ᶠ m in atTop, w (s m) ∈ closedBall (0 : Fin n → ℝ) (2 * M * R) := by
    filter_upwards [eventually_bodies_in_cthickening hsK zero_lt_one, Metric.tendsto_nhds.mp hsv 1 zero_lt_one]
      with m hb hv
    rw [mem_closedBall, dist_zero_right]
    refine weights_norm_le_of_zero_coord (hw (s m)) (hne (s m)) hR.le hM
      (fun z hz => hB z (hb hz)) (fun j => (norm_le_pi_norm _ j).trans ?_)
    change ‖(s m).2.1‖ ≤ ‖x.2.1‖ + 1
    have h := norm_add_le ((s m).2.1 - x.2.1) x.2.1
    rw [sub_add_cancel] at h
    rw [dist_eq_norm] at hv
    linarith
  by_contra hf
  rw [Metric.tendsto_nhds] at hf
  push_neg at hf
  obtain ⟨ε, hε, hbad⟩ := hf
  obtain ⟨φ, hφ, hφbad⟩ := extraction_of_frequently_atTop (hbad.and_eventually hbounded)
  obtain ⟨w₀, -, ψ, hψ, hlim⟩ := (isCompact_closedBall (0 : Fin n → ℝ) (2 * M * R)).tendsto_subseq
    (x := fun k => w (s (φ k))) (fun k => (hφbad k).2)
  let θ := φ ∘ ψ
  have hθ : Tendsto θ atTop atTop := (hφ.comp hψ).tendsto_atTop
  have hK := hsK.comp hθ
  have hv := hsv.comp hθ
  have hlim' : Tendsto (fun m => w (s (θ m))) atTop (𝓝 w₀) := hlim
  have hvol (j : Fin n) : volume (weightedCell x.1.carrier x.2.1 w₀ j) =
      volume x.1.carrier / Fintype.card (Fin n) :=
    eq_volume_weightedCell_of_tendsto hK hv hlim' x.2.2 (fun m j => hm (s (θ m)) j) j
  have heq : (D x).carrier = weightedCell x.1.carrier x.2.1 w₀ i :=
    (hrepr x i).trans (weightedCell_eq_of_eq_mass x.1 x.2.2 (hm x) hvol i)
  have hT : Tendsto (fun m => D (s (θ m))) atTop (𝓝 (D x)) :=
    tendsto_weightedCell_as_positiveBody hK hv hlim' x.2.2 (fun m => hrepr (s (θ m)) i) heq
  obtain ⟨m, hm'⟩ := (Metric.tendsto_nhds.mp hT ε hε).exists
  exact (not_lt_of_ge (hφbad (ψ m)).1) hm'

open Finset BigOperators

-- The determinant score of each cube is computed by coning its oriented faces.
-- Subdividing into a uniform grid lets adjacent oriented faces telescope.
def vertexBoundary {X : Type*} {d : ℕ}
    (f : (Fin (d+1) → X) → ℤ) (v : Fin (d+2) → X) : ℤ :=
  ∑ i : Fin (d+2), (-1 : ℤ)^i.val * f (v ∘ i.succAbove)

theorem vertexBoundary_cons {X : Type*} {d : ℕ}
    (f : (Fin (d+2) → X) → ℤ) (x : X) (v : Fin (d+2) → X) :
    vertexBoundary f (Fin.cons x v) =
      f v - vertexBoundary (fun w => f (Fin.cons x w)) v := by
  rw [vertexBoundary, Fin.sum_univ_succ, vertexBoundary]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ,
    mul_neg_one, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  congr 1
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply congrArg f
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [Function.comp_apply]
  · simp [Function.comp_apply, Fin.succ_succAbove_succ]

section Cubes

variable {α : Type*} [LinearOrder α]

def axisSign (A : Finset α) (i : α) : ℤ := (-1)^((A.filter (· < i)).card)

theorem axisSign_erase_lt (A : Finset α) {i j : α} (hi : i ∈ A) (hij : i < j) :
    axisSign (A.erase i) j = -axisSign A j := by
  have hm : i ∈ A.filter (· < j) := Finset.mem_filter.mpr ⟨hi, hij⟩
  have hc : ((A.filter (· < j)).erase i).card + 1 = (A.filter (· < j)).card := by
    simpa using Finset.card_erase_add_one hm
  simp only [axisSign, Finset.filter_erase]
  rw [← hc, pow_succ]
  ring

theorem axisSign_erase_ge (A : Finset α) {i j : α} (hij : j ≤ i) :
    axisSign (A.erase i) j = axisSign A j := by
  simp [axisSign, Finset.filter_erase, Finset.erase_eq_of_notMem, not_lt.mpr hij]

theorem axisSign_anticomm (A : Finset α) {i j : α}
    (hi : i ∈ A) (hj : j ∈ A) (hne : i ≠ j) :
    axisSign A i * axisSign (A.erase i) j =
      -(axisSign A j * axisSign (A.erase j) i) := by
  obtain h | h := lt_or_gt_of_ne hne
  · rw [axisSign_erase_lt A hi h, axisSign_erase_ge A h.le]
    ring
  · rw [axisSign_erase_lt A hj h, axisSign_erase_ge A h.le]
    ring

def cubeEnd (b : α → ℝ × ℝ) (i : α) (top : Bool) : α → ℝ × ℝ :=
  Function.update b i (let t := if top then (b i).2 else (b i).1; (t,t))

theorem cubeEnd_comm {b : α → ℝ × ℝ} {i j : α}
    (hne : i ≠ j) (s t : Bool) :
    cubeEnd (cubeEnd b i s) j t = cubeEnd (cubeEnd b j t) i s := by
  unfold cubeEnd
  simp only [Function.update_of_ne hne, Function.update_of_ne hne.symm]
  exact Function.update_comm hne _ _ _

noncomputable def cubeCenter (b : α → ℝ × ℝ) : α → ℝ :=
  fun i => ((b i).1 + (b i).2) / 2

noncomputable def cubeEval :
    (d : ℕ) → Finset α → (α → ℝ × ℝ) → ((Fin (d+1) → α → ℝ) → ℤ) → ℤ
  | 0, _, b, f => f (fun _ => cubeCenter b)
  | d+1, A, b, f => ∑ i ∈ A, axisSign A i *
      (cubeEval d (A.erase i) (cubeEnd b i true) (fun v => f (Fin.cons (cubeCenter b) v)) -
       cubeEval d (A.erase i) (cubeEnd b i false) (fun v => f (Fin.cons (cubeCenter b) v)))

noncomputable def cubeSides {d : ℕ} (A : Finset α) (b : α → ℝ × ℝ)
    (f : (Fin (d+1) → α → ℝ) → ℤ) : ℤ :=
  ∑ i ∈ A, axisSign A i *
    (cubeEval d (A.erase i) (cubeEnd b i true) f -
     cubeEval d (A.erase i) (cubeEnd b i false) f)

theorem cubeEval_sub (d : ℕ) (A : Finset α) (b : α → ℝ × ℝ)
    (f g : (Fin (d+1) → α → ℝ) → ℤ) :
    cubeEval d A b (fun v => f v - g v) = cubeEval d A b f - cubeEval d A b g := by
  induction d generalizing A b with
  | zero => rfl
  | succ d ih =>
    simp only [cubeEval, ih, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem cubeEval_mul (d : ℕ) (A : Finset α) (b : α → ℝ × ℝ)
    (a : ℤ) (f : (Fin (d+1) → α → ℝ) → ℤ) :
    cubeEval d A b (fun v => a * f v) = a * cubeEval d A b f := by
  induction d generalizing A b with
  | zero => rfl
  | succ d ih =>
    simp only [cubeEval, ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem cubeEval_zero (d : ℕ) (A : Finset α) (b : α → ℝ × ℝ) :
    cubeEval d A b (fun _ => 0) = 0 := by
  simpa using cubeEval_mul d A b 0 (fun _ => 0)

theorem sum_erase_swap (A : Finset α) (f : α → α → ℤ) :
    (∑ i ∈ A, ∑ j ∈ A.erase i, f i j) = ∑ j ∈ A, ∑ i ∈ A.erase j, f i j := by
  have h (i : α) (g : α → ℤ) :
      (∑ j ∈ A.erase i, g j) = ∑ j ∈ A, if j ≠ i then g j else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    rw [mem_erase, mem_filter, and_comm]
  simp_rw [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by
    by_cases h : i = j <;> simp [h, Ne.symm]))

theorem cubeSides_cancel {d : ℕ} (A : Finset α) (b : α → ℝ × ℝ)
    (f : (Fin (d+1) → α → ℝ) → ℤ) :
    (∑ i ∈ A, axisSign A i *
      (cubeSides (A.erase i) (cubeEnd b i true) f -
       cubeSides (A.erase i) (cubeEnd b i false) f)) = 0 := by
  let g := fun (i j : α) =>
    cubeEval d ((A.erase i).erase j) (cubeEnd (cubeEnd b i true) j true) f -
    cubeEval d ((A.erase i).erase j) (cubeEnd (cubeEnd b i true) j false) f -
    (cubeEval d ((A.erase i).erase j) (cubeEnd (cubeEnd b i false) j true) f -
     cubeEval d ((A.erase i).erase j) (cubeEnd (cubeEnd b i false) j false) f)
  let h := fun (i j : α) => axisSign A i * axisSign (A.erase i) j * g i j
  have hg {i j : α} (hne : i ≠ j) : g i j = g j i := by
    dsimp only [g]
    have he : (A.erase i).erase j = (A.erase j).erase i := by
      ext k
      simp only [mem_erase]
      tauto
    rw [he]
    rw [cubeEnd_comm hne true true, cubeEnd_comm hne true false,
      cubeEnd_comm hne false true, cubeEnd_comm hne false false]
    ring
  have hanti : (∑ i ∈ A, ∑ j ∈ A.erase i, h i j) = -(∑ i ∈ A, ∑ j ∈ A.erase i, h i j) := by
    conv_lhs => rw [sum_erase_swap A h]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hne, hj⟩ := mem_erase.mp hj
    dsimp only [h]
    rw [axisSign_anticomm A hi hj hne.symm, hg hne.symm]
    ring
  have heq : (∑ i ∈ A, axisSign A i *
      (cubeSides (A.erase i) (cubeEnd b i true) f -
       cubeSides (A.erase i) (cubeEnd b i false) f)) =
      ∑ i ∈ A, ∑ j ∈ A.erase i, h i j := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [cubeSides, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by dsimp [h, g]; ring)
  rw [heq]
  omega

theorem cubeEval_stokes {d : ℕ} (A : Finset α) (b : α → ℝ × ℝ)
    (f : (Fin (d+1) → α → ℝ) → ℤ) :
    cubeEval (d+1) A b (vertexBoundary f) = cubeSides A b f := by
  induction d generalizing A b with
  | zero =>
    have hel (v : Fin 2 → α → ℝ) :
        vertexBoundary f v = f (fun _ => v 1) - f (fun _ => v 0) := by
      unfold vertexBoundary
      rw [Fin.sum_univ_two]
      have h1 : v ∘ (0 : Fin 2).succAbove = fun _ : Fin 1 => v 1 := by
        funext j; rw [Subsingleton.elim j 0]; rfl
      have h0 : v ∘ (1 : Fin 2).succAbove = fun _ : Fin 1 => v 0 := by
        funext j; rw [Subsingleton.elim j 0]; rfl
      rw [h0, h1]
      norm_num
      ring
    simp only [cubeEval, cubeSides, hel, Fin.cons_zero]
    apply Finset.sum_congr rfl
    intro i _
    have h (v : Fin 1 → α → ℝ) : (fun _ : Fin 1 => (Fin.cons (cubeCenter b) v : Fin 2 → α → ℝ) 1) = v := by
      funext j
      rw [Subsingleton.elim j 0]
      rfl
    simp only [h]
    ring
  | succ d ih =>
    rw [cubeEval]
    simp only [vertexBoundary_cons, cubeEval_sub, ih]
    have hz := cubeSides_cancel A b (fun v => f (Fin.cons (cubeCenter b) v))
    conv_rhs => rw [cubeSides, ← sub_zero (∑ i ∈ A, _), ← hz, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

end Cubes

section Cubes
variable {α : Type*} [LinearOrder α]

def InCube (b : α → ℝ × ℝ) (v : α → ℝ) : Prop :=
  ∀ i, (b i).1 ≤ v i ∧ v i ≤ (b i).2

theorem cubeCenter_in {b : α → ℝ × ℝ} (hb : ∀ i, (b i).1 ≤ (b i).2) :
    InCube b (cubeCenter b) := by
  intro i
  dsimp [cubeCenter]
  constructor <;> linarith [hb i]

theorem cubeEnd_bounds {b : α → ℝ × ℝ} (i : α) (s : Bool)
    (hb : ∀ j, (b j).1 ≤ (b j).2) :
    ∀ j, ((cubeEnd b i s) j).1 ≤ ((cubeEnd b i s) j).2 := by
  intro j
  by_cases h : j = i
  · subst j; simp [cubeEnd]
  · simpa [cubeEnd, Function.update_of_ne h] using hb j

theorem cubeEnd_in {b : α → ℝ × ℝ} (i : α) (s : Bool)
    (hb : ∀ j, (b j).1 ≤ (b j).2) {v : α → ℝ} (hv : InCube (cubeEnd b i s) v) :
    InCube b v := by
  intro j
  have hj := hv j
  by_cases h : j = i
  · subst j
    cases s
    · simp [cubeEnd] at hj
      exact ⟨hj.1, hj.2.trans (hb _)⟩
    · simp [cubeEnd] at hj
      exact ⟨(hb _).trans hj.1, hj.2⟩
  · simpa [cubeEnd, Function.update_of_ne h] using hj

theorem cubeEval_congr_on (d : ℕ) (A : Finset α) (b : α → ℝ × ℝ)
    (hb : ∀ i, (b i).1 ≤ (b i).2)
    {f g : (Fin (d+1) → α → ℝ) → ℤ}
    (h : ∀ v, (∀ j, InCube b (v j)) → f v = g v) :
    cubeEval d A b f = cubeEval d A b g := by
  induction d generalizing A b with
  | zero => exact h _ fun _ => cubeCenter_in hb
  | succ d ih =>
    simp only [cubeEval]
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    all_goals
      apply ih _ _ (cubeEnd_bounds _ _ hb)
      intro v hv
      apply h
      intro j
      exact Fin.cases (cubeCenter_in hb) (fun k => cubeEnd_in _ _ hb (hv k)) j

variable [Fintype α]

abbrev CubeIndex (N : ℕ) (A : Finset α) :=
  {g : α → Fin (N+1) // ∀ i ∉ A, g i = 0}

noncomputable def gridBounds (N : ℕ) (A : Finset α) (a : α → ℝ)
    (g : CubeIndex N A) : α → ℝ × ℝ :=
  fun i => if i ∈ A then ((g.1 i).val / (N+1 : ℝ), ((g.1 i).val + 1) / (N+1 : ℝ))
           else (a i, a i)

theorem gridBounds_order (N : ℕ) (A : Finset α) (a : α → ℝ) (g : CubeIndex N A) :
    ∀ i, ((gridBounds N A a g) i).1 ≤ ((gridBounds N A a g) i).2 := by
  intro i
  by_cases hi : i ∈ A
  · simp only [gridBounds, if_pos hi]
    gcongr
    linarith
  · simp [gridBounds, hi]

noncomputable def gridEval (d N : ℕ) (A : Finset α) (a : α → ℝ)
    (f : (Fin (d+1) → α → ℝ) → ℤ) : ℤ :=
  ∑ g : CubeIndex N A, cubeEval d A (gridBounds N A a g) f

noncomputable def gridSides {d : ℕ} (N : ℕ) (A : Finset α) (a : α → ℝ)
    (f : (Fin (d+1) → α → ℝ) → ℤ) : ℤ :=
  ∑ i ∈ A, axisSign A i *
    (gridEval d N (A.erase i) (Function.update a i 1) f -
     gridEval d N (A.erase i) (Function.update a i 0) f)

def indexSplit {N : ℕ} {A : Finset α} {i : α} (hi : i ∈ A) :
    (CubeIndex N (A.erase i) × Fin (N+1)) ≃ CubeIndex N A where
  toFun u := ⟨Function.update u.1.1 i u.2, fun j hj => by
    have hji : j ≠ i := fun h => hj (h ▸ hi)
    rw [Function.update_of_ne hji]
    exact u.1.2 j (fun h => hj (mem_of_mem_erase h))⟩
  invFun g := (⟨Function.update g.1 i 0, fun j hj => by
    by_cases hji : j = i
    · subst j; simp
    · rw [Function.update_of_ne hji]
      exact g.2 j (fun h => hj (mem_erase.mpr ⟨hji,h⟩))⟩, g.1 i)
  left_inv := by
    rintro ⟨g,k⟩
    apply Prod.ext
    · apply Subtype.ext
      funext j
      by_cases hji : j = i
      · subst j; simpa using (g.2 i (by simp)).symm
      · simp [Function.update_of_ne hji]
    · simp
  right_inv := by
    intro g
    apply Subtype.ext
    funext j
    by_cases hji : j = i
    · subst j; simp
    · simp [Function.update_of_ne hji]

noncomputable def gridPoint (N : ℕ) (k : Fin (N+2)) : ℝ := k.val / (N+1 : ℝ)

theorem face_gridBounds (N : ℕ) (A : Finset α) (a : α → ℝ)
    {i : α} (hi : i ∈ A) (g : CubeIndex N (A.erase i)) (k : Fin (N+1)) (s : Bool) :
    cubeEnd (gridBounds N A a (indexSplit hi (g,k))) i s =
      gridBounds N (A.erase i)
        (Function.update a i (gridPoint N (if s then k.succ else k.castSucc))) g := by
  funext j
  by_cases hji : j = i
  · subst j
    cases s <;> simp [cubeEnd, gridBounds, gridPoint, indexSplit, hi, Nat.cast_succ]
  · by_cases hj : j ∈ A
    · simp [cubeEnd, gridBounds, indexSplit, Function.update_of_ne hji, hji, hj]
    · simp [cubeEnd, gridBounds, indexSplit, Function.update_of_ne hji, hji, hj]

theorem fin_sum_sub_succ (N : ℕ) (f : Fin (N+2) → ℤ) :
    (∑ k : Fin (N+1), (f k.succ - f k.castSucc)) = f (Fin.last (N+1)) - f 0 := by
  rw [Finset.sum_sub_distrib]
  have h₁ := Fin.sum_univ_succ f
  have h₂ := Fin.sum_univ_castSucc f
  omega

theorem gridEval_stokes {d : ℕ} (N : ℕ) (A : Finset α) (a : α → ℝ)
    (f : (Fin (d+1) → α → ℝ) → ℤ) :
    gridEval (d+1) N A a (vertexBoundary f) = gridSides N A a f := by
  unfold gridEval gridSides
  simp only [cubeEval_stokes, cubeSides]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_sum, ← (indexSplit (N := N) hi).sum_comp, Fintype.sum_prod_type]
  have hz : gridPoint N 0 = 0 := by simp [gridPoint]
  have ho : gridPoint N (Fin.last (N+1)) = 1 := by
    simp only [gridPoint, Fin.val_last, Nat.cast_succ]
    exact div_self (by positivity)
  change axisSign A i * _ = axisSign A i * ((∑ g : CubeIndex N (A.erase i), _) - ∑ g : CubeIndex N (A.erase i), _)
  rw [← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  simp only [face_gridBounds N A a hi, Bool.false_eq_true, if_true, if_false]
  exact (fin_sum_sub_succ N (fun t => cubeEval d (A.erase i)
    (gridBounds N (A.erase i) (Function.update a i (gridPoint N t)) g) f)).trans (by rw [ho, hz])

theorem gridEval_mul (d N : ℕ) (A : Finset α) (a : α → ℝ)
    (c : ℤ) (f : (Fin (d+1) → α → ℝ) → ℤ) :
    gridEval d N A a (fun v => c * f v) = c * gridEval d N A a f := by
  simp only [gridEval, cubeEval_mul, Finset.mul_sum]

theorem gridEval_zero (d N : ℕ) (A : Finset α) (a : α → ℝ) :
    gridEval d N A a (fun _ => 0) = 0 := by
  simp [gridEval, cubeEval_zero]

theorem gridEval_congr_on {d N : ℕ} {A : Finset α} {a : α → ℝ}
    {f g : (Fin (d+1) → α → ℝ) → ℤ}
    (h : ∀ idx : CubeIndex N A, ∀ v, (∀ j, InCube (gridBounds N A a idx) (v j)) →
      f v = g v) :
    gridEval d N A a f = gridEval d N A a g := by
  unfold gridEval
  exact Finset.sum_congr rfl fun idx _ => cubeEval_congr_on _ _ _ (gridBounds_order N A a idx) (h idx)

theorem gridBounds_active {N : ℕ} {A : Finset α} {a : α → ℝ} {idx : CubeIndex N A}
    {x : α → ℝ} (hx : InCube (gridBounds N A a idx) x) {i : α} (hi : i ∈ A) :
    (idx.1 i).val / (N+1 : ℝ) ≤ x i ∧ x i ≤ ((idx.1 i).val + 1) / (N+1 : ℝ) := by
  simpa only [gridBounds, if_pos hi] using hx i

theorem gridBounds_inactive {N : ℕ} {A : Finset α} {a : α → ℝ} {idx : CubeIndex N A}
    {x : α → ℝ} (hx : InCube (gridBounds N A a idx) x) {i : α} (hi : i ∉ A) :
    x i = a i := by
  have h : a i ≤ x i ∧ x i ≤ a i := by simpa only [gridBounds, if_neg hi] using hx i
  exact le_antisymm h.2 h.1

theorem gridBounds_unit {N : ℕ} {A : Finset α} {a : α → ℝ} {idx : CubeIndex N A}
    {x : α → ℝ} (hx : InCube (gridBounds N A a idx) x)
    (ha : ∀ i ∉ A, a i ∈ Set.Icc (0 : ℝ) 1) :
    ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := by
  intro i
  by_cases hi : i ∈ A
  · have h := gridBounds_active hx hi
    refine ⟨(by positivity : (0 : ℝ) ≤ (idx.1 i).val / (N+1 : ℝ)).trans h.1, h.2.trans ?_⟩
    have hle : (idx.1 i).val + 1 ≤ N + 1 := (idx.1 i).isLt
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast hle)
  · rw [gridBounds_inactive hx hi]
    exact ha i hi

theorem gridBounds_dist {N : ℕ} {A : Finset α} {a : α → ℝ} {idx : CubeIndex N A}
    {x y : α → ℝ} (hx : InCube (gridBounds N A a idx) x)
    (hy : InCube (gridBounds N A a idx) y) :
    dist x y ≤ 1 / (N+1 : ℝ) := by
  rw [dist_pi_le_iff (by positivity)]
  intro i
  by_cases hi : i ∈ A
  · have hx' := gridBounds_active hx hi
    have hy' := gridBounds_active hy hi
    rw [Real.dist_eq, abs_le]
    constructor
    · calc
        -(1 / (N+1 : ℝ)) =
            (idx.1 i).val / (N+1 : ℝ) - ((idx.1 i).val + 1) / (N+1 : ℝ) := by ring
        _ ≤ x i - y i := sub_le_sub hx'.1 hy'.2
    · calc
        x i - y i ≤ ((idx.1 i).val + 1) / (N+1 : ℝ) - (idx.1 i).val / (N+1 : ℝ) :=
          sub_le_sub hx'.2 hy'.1
        _ = _ := by ring
  · rw [gridBounds_inactive hx hi, gridBounds_inactive hy hi, dist_self]
    positivity

end Cubes


-- Treat each cut coordinate as the probability of inserting that cut.
-- The horizontal position is the expected average rank of its uncut block.
noncomputable def inSameBlock {n : ℕ} (u : Fin (n+1) → ℝ) (i j : Fin (n+1)) : ℝ :=
  ∏ k ∈ Ico (min i j) (max i j), (1 - u k)

noncomputable def meanSlotTerm {n : ℕ} (u : Fin (n+1) → ℝ) (i j : Fin (n+1)) : ℝ :=
  if j < i then 1 - inSameBlock u i j / 2 else if i < j then inSameBlock u i j / 2 else 0

noncomputable def meanSlot {n : ℕ} (u : Fin (n+1) → ℝ) (i : Fin (n+1)) : ℝ :=
  ∑ j, meanSlotTerm u i j

theorem continuous_meanSlot {n : ℕ} (i : Fin (n+1)) : Continuous (fun u => meanSlot u i) := by
  unfold meanSlot
  apply continuous_finset_sum
  intro j _
  unfold meanSlotTerm
  have h : Continuous fun u => inSameBlock u i j := by
    unfold inSameBlock
    exact continuous_finset_prod _ (fun _ _ => continuous_const.sub (continuous_apply _))
  split_ifs <;> fun_prop

theorem inSameBlock_symm {n : ℕ} (u : Fin (n+1) → ℝ) (i j : Fin (n+1)) :
    inSameBlock u i j = inSameBlock u j i := by
  simp only [inSameBlock, min_comm i j, max_comm i j]

theorem inSameBlock_bounds {n : ℕ} {u : Fin (n+1) → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) (i j : Fin (n+1)) :
    0 ≤ inSameBlock u i j ∧ inSameBlock u i j ≤ 1 := by
  unfold inSameBlock
  exact ⟨Finset.prod_nonneg (fun k _ => by linarith [(hu k).2]),
    Finset.prod_le_one (fun k _ => by linarith [(hu k).2]) (fun k _ => by linarith [(hu k).1])⟩

theorem meanSlotTerm_bounds {n : ℕ} {u : Fin (n+1) → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) (i j : Fin (n+1)) :
    0 ≤ meanSlotTerm u i j ∧ meanSlotTerm u i j ≤ 1 := by
  obtain ⟨hl, hh⟩ := inSameBlock_bounds hu i j
  unfold meanSlotTerm
  split_ifs <;> constructor <;> linarith

theorem meanSlot_nonneg {n : ℕ} {u : Fin (n+1) → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) (i : Fin (n+1)) :
    0 ≤ meanSlot u i :=
  Finset.sum_nonneg fun j _ => (meanSlotTerm_bounds hu i j).1

theorem inSameBlock_zero {n : ℕ} {u : Fin (n+1) → ℝ} {i j k : Fin (n+1)}
    (hik : i ≤ k) (hkj : k < j) (hk : u k = 1) :
    inSameBlock u i j = 0 := by
  unfold inSameBlock
  apply Finset.prod_eq_zero (i := k)
  · simp [min_eq_left (hik.trans hkj.le), max_eq_right (hik.trans hkj.le), hik, hkj]
  · simp [hk]

theorem meanSlot_gap {n : ℕ} {u : Fin (n+1) → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) {i j k : Fin (n+1)}
    (hij : i ≤ k) (hkj : k < j) (hk : u k = 1) :
    1 ≤ meanSlot u j - meanSlot u i := by
  have hi : meanSlot u i ≤ k.val := by
    unfold meanSlot
    have he : (∑ b, meanSlotTerm u i b) = ∑ b ∈ (Finset.Iic k).erase i, meanSlotTerm u i b := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hb
      simp only [mem_erase, Finset.mem_Iic, not_and, not_le] at hb
      by_cases h : b = i
      · subst b; simp [meanSlotTerm]
      · have hkb := hb h
        simp [meanSlotTerm, not_lt.mpr (hij.trans hkb.le), hij.trans_lt hkb,
          inSameBlock_zero hij hkb hk]
    rw [he]
    have hc : ((Finset.Iic k).erase i).card = k.val := by
      rw [card_erase_of_mem (Finset.mem_Iic.mpr hij), Fin.card_Iic]
      omega
    calc
      (∑ b ∈ (Finset.Iic k).erase i, meanSlotTerm u i b) ≤ ∑ _b ∈ (Finset.Iic k).erase i, (1 : ℝ) :=
        Finset.sum_le_sum fun b _ => (meanSlotTerm_bounds hu i b).2
      _ = _ := by simp [hc]
  have hj : (k.val : ℝ) + 1 ≤ meanSlot u j := by
    unfold meanSlot
    have he : (∑ b ∈ Finset.Iic k, meanSlotTerm u j b) = (k.val : ℝ) + 1 := by
      calc
        (∑ b ∈ Finset.Iic k, meanSlotTerm u j b) = ∑ _b ∈ Finset.Iic k, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro b hb
          have h := Finset.mem_Iic.mp hb
          rw [meanSlotTerm, if_pos (h.trans_lt hkj), inSameBlock_symm u j b,
            inSameBlock_zero h hkj hk]
          norm_num
        _ = _ := by simp [Fin.card_Iic]
    rw [← he]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun b _ _ => (meanSlotTerm_bounds hu j b).1
  linarith

theorem prod_Ico_lower_eq {n : ℕ} {u : Fin (n+1) → ℝ} {k l j : Fin (n+1)}
    (hl : l.val = k.val + 1) (hkl : l ≤ j) (hk : u k = 0) :
    (∏ a ∈ Finset.Ico k j, (1 - u a)) = ∏ a ∈ Finset.Ico l j, (1 - u a) := by
  have h : Finset.Ico k j = insert k (Finset.Ico l j) := by
    ext a
    simp only [Finset.mem_Ico, Finset.mem_insert]
    constructor
    · rintro ⟨hka,haj⟩
      by_cases e : a = k
      · exact Or.inl e
      · exact Or.inr ⟨show l.val ≤ a.val by
          have hlt : k.val < a.val := lt_of_le_of_ne hka (fun h => e (Fin.ext h.symm))
          omega, haj⟩
    · rintro (e | ⟨hla,haj⟩)
      · rw [e]
        exact ⟨le_rfl, (show k.val < l.val by omega).trans_le hkl⟩
      · exact ⟨(show k.val ≤ l.val by omega).trans hla, haj⟩
  rw [h, Finset.prod_insert (show k ∉ Finset.Ico l j by
    simp only [Finset.mem_Ico]; intro hh; have : l.val ≤ k.val := hh.1; omega), hk, sub_zero, one_mul]

theorem prod_Ico_upper_eq {n : ℕ} {u : Fin (n+1) → ℝ} {k l j : Fin (n+1)}
    (hl : l.val = k.val + 1) (hjk : j ≤ k) (hk : u k = 0) :
    (∏ a ∈ Finset.Ico j l, (1 - u a)) = ∏ a ∈ Finset.Ico j k, (1 - u a) := by
  have h : Finset.Ico j l = insert k (Finset.Ico j k) := by
    ext a
    simp only [Finset.mem_Ico, Finset.mem_insert]
    constructor
    · rintro ⟨hja,hal⟩
      by_cases e : a = k
      · exact Or.inl e
      · right
        refine ⟨hja, ?_⟩
        have hne : a.val ≠ k.val := fun h => e (Fin.ext h)
        change a.val < l.val at hal
        show a.val < k.val
        omega
    · rintro (e | ⟨hja,hak⟩)
      · rw [e]
        exact ⟨hjk, show k.val < l.val by omega⟩
      · exact ⟨hja, hak.trans (show k.val < l.val by omega)⟩
  rw [h, Finset.prod_insert (by simp), hk, sub_zero, one_mul]

theorem meanSlot_adjacent {n : ℕ} {u : Fin (n+1) → ℝ} {k l : Fin (n+1)}
    (hl : l.val = k.val + 1) (hk : u k = 0) :
    meanSlot u k = meanSlot u l := by
  have hkl : k < l := show k.val < l.val by omega
  have hs : inSameBlock u k l = 1 := by
    simp only [inSameBlock, min_eq_left hkl.le, max_eq_right hkl.le]
    rw [prod_Ico_lower_eq hl le_rfl hk]
    simp
  unfold meanSlot
  rw [← Equiv.sum_comp (Equiv.swap k l) (meanSlotTerm u l)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hjk : j = k
  · subst j; simp [meanSlotTerm]
  by_cases hjl : j = l
  · subst j
    norm_num [meanSlotTerm, hkl, not_lt.mpr hkl.le, hs, inSameBlock_symm u l k]
  rw [Equiv.swap_apply_of_ne_of_ne hjk hjl]
  obtain hj | hj := lt_or_gt_of_ne hjk
  · have hjl' := hj.trans hkl
    simp only [meanSlotTerm, if_pos hj, if_pos hjl', inSameBlock, min_eq_right hj.le,
      max_eq_left hj.le, min_eq_right hjl'.le, max_eq_left hjl'.le]
    rw [prod_Ico_upper_eq hl hj.le hk]
  · have hlj : l < j := show l.val < j.val by
      change k.val < j.val at hj
      have : j.val ≠ l.val := fun h => hjl (Fin.ext h)
      omega
    simp only [meanSlotTerm, if_neg (not_lt.mpr hj.le), if_neg (not_lt.mpr hlj.le),
      if_pos hj, if_pos hlj, inSameBlock, min_eq_left hj.le, max_eq_right hj.le,
      min_eq_left hlj.le, max_eq_right hlj.le]
    rw [prod_Ico_lower_eq hl hlj.le hk]

noncomputable def cubeLevels {n : ℕ} (π : Equiv.Perm (Fin (n+1))) (u : Fin (n+1) → ℝ)
    (i : Fin (n+1)) : ℝ :=
  meanSlot u (π.symm i)

theorem continuous_cubeLevels {n : ℕ} (π : Equiv.Perm (Fin (n+1))) :
    Continuous (cubeLevels π) :=
  continuous_pi fun i => continuous_meanSlot (π.symm i)

theorem cubeLevels_adjacent {n : ℕ} (π : Equiv.Perm (Fin (n+1)))
    {u : Fin (n+1) → ℝ} {k l : Fin (n+1)} (hl : l.val = k.val + 1) (hk : u k = 0) :
    cubeLevels (π * Equiv.swap k l) u = cubeLevels π u := by
  funext i
  change meanSlot u ((Equiv.swap k l).symm (π.symm i)) = meanSlot u (π.symm i)
  rw [Equiv.symm_swap]
  generalize π.symm i = j
  by_cases h : j = k
  · subst j
    simp [meanSlot_adjacent hl hk]
  · by_cases h' : j = l
    · subst j
      simp [meanSlot_adjacent hl hk]
    · rw [Equiv.swap_apply_of_ne_of_ne h h']


section Labels

variable {X β : Type*} [DecidableEq β]

def labelMatrix {d : ℕ} (L : X → Option β) (key : Fin (d+1) → β) (v : Fin (d+1) → X) :
    Matrix (Fin (d+1)) (Fin (d+1)) ℤ :=
  Matrix.of fun r c => if L (v r) = some (key c) then 1 else 0

noncomputable def labelDet {d : ℕ} (L : X → Option β) (key : Fin (d+1) → β)
    (v : Fin (d+1) → X) : ℤ :=
  (labelMatrix L key v).det

theorem labelDet_congr {d : ℕ} {L L' : X → Option β} {key : Fin (d+1) → β} {v : Fin (d+1) → X}
    (h : ∀ j, L (v j) = L' (v j)) : labelDet L key v = labelDet L' key v := by
  unfold labelDet
  congr 1
  ext i j
  simp [labelMatrix, h]

theorem labelDet_zero {d : ℕ} {L : X → Option β} {key : Fin (d+1) → β} {v : Fin (d+1) → X}
    (j : Fin (d+1)) (h : ∀ i, L (v i) ≠ some (key j)) : labelDet L key v = 0 := by
  unfold labelDet
  exact Matrix.det_eq_zero_of_column_eq_zero j (fun k => if_neg (h k))

theorem labelDet_laplace {d : ℕ} (L : X → Option β) (key : Fin (d+2) → β)
    (v : Fin (d+2) → X) :
    ((labelMatrix L key v).updateCol 0 (fun _ => 1)).det =
    vertexBoundary (labelDet L (key ∘ Fin.succ)) v := by
  rw [Matrix.det_succ_column_zero, vertexBoundary]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.updateCol_self, mul_one, labelDet]
  congr 1

theorem labelDet_eq_boundary {d : ℕ} {L : X → Option β} {key : Fin (d+2) → β}
    {v : Fin (d+2) → X} (hk : Function.Injective key)
    (hv : ∀ r, ∃ c, L (v r) = some (key c)) :
    labelDet L key v = vertexBoundary (labelDet L (key ∘ Fin.succ)) v := by
  have hsum : ∀ r, (∑ i, (1 : ℤ) • labelMatrix L key v r i) = 1 := by
    intro r
    obtain ⟨c,hc⟩ := hv r
    rw [Finset.sum_eq_single c]
    · simp [labelMatrix, hc]
    · intro i _ hi
      simp [labelMatrix, hc, hk.ne hi.symm]
    · simp
  rw [← labelDet_laplace]
  rw [show (fun _ : Fin (d+2) => (1 : ℤ)) =
      (fun k => ∑ i, (1 : ℤ) • labelMatrix L key v k i) from (funext hsum).symm]
  rw [Matrix.det_updateCol_sum, one_smul]
  rfl

theorem labelDet_boundary_zero_of_repeat {d : ℕ} (L : X → Option β)
    (key : Fin (d+1) → β) (v : Fin (d+2) → X) {i j : Fin (d+2)}
    (hij : i ≠ j) (h : L (v i) = L (v j)) :
    vertexBoundary (labelDet L key) v = 0 := by
  let M : Matrix (Fin (d+2)) (Fin (d+2)) ℤ :=
    Matrix.of fun r c =>
      (Fin.cons (1 : ℤ) (fun k => if L (v r) = some (key k) then (1 : ℤ) else 0) :
        Fin (d+2) → ℤ) c
  have hM : M.det = 0 := Matrix.det_zero_of_row_eq hij (by funext k; simp [M, h])
  rw [← hM, Matrix.det_succ_column_zero, vertexBoundary]
  apply Finset.sum_congr rfl
  intro j _
  simp only [M, Matrix.of_apply, Fin.cons_zero, mul_one, labelDet]
  congr 1

def permOrientation {ι : Type*} [DecidableEq ι] [Fintype ι] (σ : Equiv.Perm ι) : ℤ :=
  (Equiv.Perm.sign σ : ℤ)

theorem permOrientation_mul {ι : Type*} [DecidableEq ι] [Fintype ι]
    (σ τ : Equiv.Perm ι) :
    permOrientation (σ * τ) = permOrientation σ * permOrientation τ := by
  simp [permOrientation]

theorem permOrientation_sq {ι : Type*} [DecidableEq ι] [Fintype ι] (σ : Equiv.Perm ι) :
    permOrientation σ * permOrientation σ = 1 := by
  simpa [permOrientation, pow_two] using Equiv.Perm.sign_sq σ

theorem permOrientation_swap {ι : Type*} [DecidableEq ι] [Fintype ι] {i j : ι} (hne : i ≠ j) :
    permOrientation (Equiv.swap i j) = -1 := by
  simp [permOrientation, Equiv.Perm.sign_swap hne]

theorem labelDet_perm {d : ℕ} (σ : Equiv.Perm (Fin (d+1)))
    {L L' : X → Option (Fin (d+1))} {v : Fin (d+1) → X}
    (h : ∀ j, L' (v j) = (L (v j)).map σ) :
    labelDet L' id v = permOrientation σ * labelDet L id v := by
  have he : labelMatrix L' id v = (labelMatrix L id v).submatrix id σ.symm := by
    ext i j
    simp only [labelMatrix, Matrix.of_apply, Matrix.submatrix_apply, id_eq, h]
    congr 1
    change (Option.map σ (L (v i)) = some j) = (L (v i) = some (σ.symm j))
    generalize L (v i) = v'
    cases v' with
    | none => simp
    | some l =>
      simp only [Option.map_some, Option.some.injEq]
      rw [Equiv.apply_eq_iff_eq_symm_apply]
  unfold labelDet
  rw [he, Matrix.det_permute']
  simp [permOrientation]

end Labels


section Counting

abbrev Slots (n : ℕ) := Fin (n+1)
abbrev CubeLabels (n : ℕ) := Equiv.Perm (Slots n) → (Slots n → ℝ) → Option (Slots n)

def tailAxes (n k : ℕ) : Finset (Slots n) :=
  Finset.univ.filter fun i => k ≤ i.val ∧ i.val < n

@[simp] theorem mem_tailAxes {n k : ℕ} {i : Slots n} :
    i ∈ tailAxes n k ↔ k ≤ i.val ∧ i.val < n := by
  simp [tailAxes]

def prefixPerms (n k : ℕ) : Finset (Equiv.Perm (Slots n)) :=
  Finset.univ.filter fun π => ∀ i : Slots n, i.val < k → π i = i

@[simp] theorem mem_prefixPerms {n k : ℕ} {π : Equiv.Perm (Slots n)} :
    π ∈ prefixPerms n k ↔ ∀ i : Slots n, i.val < k → π i = i := by
  simp [prefixPerms]

def cutNext {n : ℕ} (i : Slots n) (hi : i.val < n) : Slots n :=
  ⟨i.val+1, by omega⟩

def cubeUnit {n : ℕ} (x : Slots n → ℝ) : Prop := ∀ i, x i ∈ Set.Icc (0 : ℝ) 1

def LowerCompatible {n : ℕ} (L : CubeLabels n) : Prop :=
  ∀ π (i : Slots n) (hi : i.val < n) x, cubeUnit x → x i = 0 →
    L (π * Equiv.swap i (cutNext i hi)) x = L π x

def TopCompatible {n : ℕ} (L : CubeLabels n) : Prop :=
  ∀ π x, cubeUnit x → x (Fin.last n) = 1 →
    ∃ j, L π x = some j ∧ ∀ (i : Slots n), i.val < n → x i = 1 → i < π.symm j

theorem prefix_perm_ge {n k : ℕ} {π : Equiv.Perm (Slots n)}
    (hπ : π ∈ prefixPerms n k) {i : Slots n} (hi : k ≤ i.val) :
    k ≤ (π i).val := by
  by_contra! h
  have hfix := mem_prefixPerms.mp hπ (π i) h
  have he := π.injective hfix
  rw [he] at h
  omega

theorem prefix_right_swap_eq {n k : ℕ} (i : Slots n) (hi : i.val < n) (hk : k ≤ i.val)
    (π : Equiv.Perm (Slots n)) :
    (π * Equiv.swap i (cutNext i hi)) ∈ prefixPerms n k ↔ π ∈ prefixPerms n k := by
  simp only [mem_prefixPerms]
  have he (j : Slots n) (hj : j.val < k) : Equiv.swap i (cutNext i hi) j = j := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h; rw [h] at hj; omega
    · intro h; rw [h] at hj; dsimp [cutNext] at hj; omega
  constructor <;> intro h j hj <;> simpa [Equiv.Perm.mul_apply, he j hj] using h j hj

theorem lowerCount_zero {n k d N : ℕ} {L : CubeLabels n} (hL : LowerCompatible L)
    (i : Slots n) (hi : i.val < n) (hki : k ≤ i.val)
    {A : Finset (Slots n)} (hiA : i ∉ A)
    {a : Slots n → ℝ} (ha : cubeUnit a) (hai : a i = 0)
    (key : Fin (d+1) → Slots n) :
    (∑ π ∈ prefixPerms n k, permOrientation π * gridEval d N A a (labelDet (L π) key)) = 0 := by
  classical
  let s : Equiv.Perm (Slots n) := Equiv.swap i (cutNext i hi)
  have hs : permOrientation s = -1 := permOrientation_swap (by
    intro he
    have hh := congrArg Fin.val he
    change i.val = i.val + 1 at hh
    omega)
  let g := fun π => gridEval d N A a (labelDet (L π) key)
  have hg (π : Equiv.Perm (Slots n)) : g (π * s) = g π := by
    apply gridEval_congr_on
    intro idx v hv
    apply labelDet_congr
    intro j
    apply hL π i hi
    · exact gridBounds_unit (hv j) (fun j _ => ha j)
    · exact (gridBounds_inactive (hv j) hiA).trans hai
  let f := fun (π : Equiv.Perm (Slots n)) =>
    if π ∈ prefixPerms n k then permOrientation π * g π else 0
  have hf (π : Equiv.Perm (Slots n)) : f (π * s) = -f π := by
    have hmem := prefix_right_swap_eq i hi hki π
    simp only [f, s] at hmem ⊢
    rw [if_congr hmem rfl rfl]
    by_cases hp : π ∈ prefixPerms n k
    · simp only [hp, if_true, ← show s = Equiv.swap i (cutNext i hi) from rfl,
        permOrientation_mul, hs, hg]
      ring
    · simp [hp]
  have hh := Equiv.sum_comp (Equiv.mulRight s) f
  change (∑ π, f (π * s)) = ∑ π, f π at hh
  simp only [hf, Finset.sum_neg_distrib] at hh
  rw [show (∑ π ∈ prefixPerms n k, permOrientation π * gridEval d N A a
      (labelDet (L π) key)) = ∑ π, f π from by simp [f, g, prefixPerms, Finset.sum_filter]]
  omega

theorem top_label_suffix {n k : ℕ} {L : CubeLabels n} (hL : TopCompatible L)
    {π : Equiv.Perm (Slots n)} (hπ : π ∈ prefixPerms n k)
    {x : Slots n → ℝ} (hx : cubeUnit x) (ht : x (Fin.last n) = 1)
    (hk : k ≤ n) (hs : ∀ i : Slots n, i.val < k → x i = 1) :
    ∃ j, L π x = some j ∧ k ≤ j.val := by
  obtain ⟨j, hj, h⟩ := hL π x hx ht
  refine ⟨j, hj, ?_⟩
  have hb : k ≤ (π.symm j).val := by
    by_contra! hb
    have hi : (π.symm j).val < n := by omega
    exact (lt_irrefl _ (h _ hi (hs _ hb)))
  simpa using prefix_perm_ge hπ hb

def suffixKey {n d k : ℕ} (he : k + d = n) (j : Fin (d+1)) : Slots n :=
  ⟨k + j.val, by omega⟩

theorem suffixKey_inj {n d k : ℕ} (he : k + d = n) :
    Function.Injective (suffixKey he) := by
  intro i j h
  apply Fin.ext
  have h' := congrArg Fin.val h
  dsimp [suffixKey] at h'
  omega

theorem suffixKey_range {n d k : ℕ} (he : k + d = n) {j : Slots n} (hj : k ≤ j.val) :
    ∃ r, suffixKey he r = j := by
  refine ⟨⟨j.val-k, by omega⟩, Fin.ext ?_⟩
  dsimp [suffixKey]
  omega

theorem tailAxes_erase_first {n k : ℕ} (hk : k < n) :
    (tailAxes n k).erase (⟨k, by omega⟩ : Slots n) = tailAxes n (k+1) := by
  ext i
  simp only [mem_erase, mem_tailAxes]
  constructor
  · rintro ⟨hne, hlo, hhi⟩
    have hne' : i.val ≠ k := fun h => hne (Fin.ext h)
    exact ⟨by omega,hhi⟩
  · rintro ⟨hlo,hhi⟩
    exact ⟨fun h => by rw [h] at hlo; change k + 1 ≤ k at hlo; omega, by omega, hhi⟩

theorem axisSign_tail_first {n k : ℕ} (hk : k < n) :
    axisSign (tailAxes n k) (⟨k, by omega⟩ : Slots n) = 1 := by
  unfold axisSign
  have he : (tailAxes n k).filter (· < (⟨k, by omega⟩ : Slots n)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have h := mem_filter.mp hi
    exact (not_lt_of_ge (mem_tailAxes.mp h.1).1) h.2
  simp [he]

theorem prefixPerms_step {n k : ℕ} (hk : k < n) :
    (prefixPerms n k).filter (fun π => π (⟨k, by omega⟩ : Slots n) = ⟨k, by omega⟩) =
      prefixPerms n (k+1) := by
  ext π
  simp only [mem_filter, mem_prefixPerms]
  constructor
  · rintro ⟨hp,h⟩ i hi
    by_cases hi' : i.val < k
    · exact hp i hi'
    · have he : i = (⟨k, by omega⟩ : Slots n) := Fin.ext (by change i.val = k; omega)
      simpa [he] using h
  · intro h
    exact ⟨fun i hi => h i (by omega), h _ (by simp)⟩

theorem gridEval_zero_of_missing {n d N : ℕ} {A : Finset (Slots n)} {a : Slots n → ℝ}
    {L : (Slots n → ℝ) → Option (Slots n)} (key : Fin (d+1) → Slots n)
    (j : Fin (d+1)) (h : ∀ idx : CubeIndex N A, ∀ x, InCube (gridBounds N A a idx) x →
      L x ≠ some (key j)) :
    gridEval d N A a (labelDet L key) = 0 := by
  rw [← gridEval_zero d N A a]
  apply gridEval_congr_on
  intro idx v hv
  exact labelDet_zero j (fun i => h idx _ (hv i))

-- On a unit cut the chosen top label is always in the upper block.
-- Omitting the first remaining label leaves exactly one kind of upper face.
theorem topCount {n d k : ℕ} (N : ℕ) {L : CubeLabels n}
    (hlo : LowerCompatible L) (htop : TopCompatible L) (he : k + d = n) :
    (∑ π ∈ prefixPerms n k, permOrientation π *
      gridEval d N (tailAxes n k) (fun _ => 1) (labelDet (L π) (suffixKey he))) = 1 := by
  classical
  induction d generalizing k with
  | zero =>
    have hk : k = n := by omega
    subst k
    have hp : prefixPerms n n = {1} := by
      ext π
      simp only [mem_prefixPerms, Finset.mem_singleton]
      constructor
      · intro h
        apply Equiv.ext
        intro i
        change π i = i
        by_cases hi : i.val < n
        · exact h i hi
        · by_contra hne
          have hval : (π i).val < n := by
            have hval' : (π i).val ≠ i.val := fun he => hne (Fin.ext he)
            omega
          exact hne (π.injective (h (π i) hval))
      · rintro rfl i _
        rfl
    have ha : tailAxes n n = ∅ := by ext i; simp
    let idx : CubeIndex N (∅ : Finset (Slots n)) := ⟨fun _ => 0, fun _ _ => rfl⟩
    haveI : Subsingleton (CubeIndex N (∅ : Finset (Slots n))) := ⟨fun a b => by
      apply Subtype.ext
      funext i
      rw [a.2 i (by simp), b.2 i (by simp)]⟩
    letI : Unique (CubeIndex N (∅ : Finset (Slots n))) := ⟨⟨idx⟩, fun _ => Subsingleton.elim _ _⟩
    have ht := top_label_suffix htop (π := (1 : Equiv.Perm (Slots n)))
      (k := n) (by simp) (x := fun _ => 1) (by intro i; simp [Set.mem_Icc])
      rfl le_rfl (by simp)
    obtain ⟨j, hj, hjn⟩ := ht
    have hj' : j = suffixKey he (0 : Fin 1) := Fin.ext (by dsimp [suffixKey]; omega)
    rw [hj'] at hj
    have hc : cubeCenter (gridBounds N ∅ (fun _ : Slots n => 1) idx) = fun _ => 1 := by
      funext i
      norm_num [cubeCenter, gridBounds]
    rw [hp, ha, Finset.sum_singleton]
    have hsign : permOrientation (1 : Equiv.Perm (Slots n)) = 1 := by simp [permOrientation]
    simp only [hsign, one_mul, gridEval, Fintype.sum_unique]
    change cubeEval 0 ∅ (gridBounds N ∅ (fun _ : Slots n => 1) idx) _ = 1
    simp [cubeEval, hc, labelDet, labelMatrix, Matrix.det_unique, hj]
  | succ d ih =>
    have hk : k < n := by omega
    let i₀ : Slots n := ⟨k, by omega⟩
    let key := suffixKey (n := n) (d := d) (k := k+1) (by omega)
    have hkEq : suffixKey he ∘ Fin.succ = key := by
      funext i
      exact Fin.ext (by dsimp [key, suffixKey]; omega)
    have hbd (π : Equiv.Perm (Slots n)) (hp : π ∈ prefixPerms n k) :
        gridEval (d+1) N (tailAxes n k) (fun _ => 1) (labelDet (L π) (suffixKey he)) =
          gridSides N (tailAxes n k) (fun _ => 1) (labelDet (L π) key) := by
      rw [← gridEval_stokes]
      apply gridEval_congr_on
      intro idx v hv
      rw [← hkEq]
      apply labelDet_eq_boundary (suffixKey_inj he)
      intro r
      obtain ⟨j, hj, hjk⟩ := top_label_suffix htop hp
        (gridBounds_unit (hv r) (fun i _ => by simp [Set.mem_Icc]))
        (gridBounds_inactive (hv r) (by simp)) hk.le
        (fun i hi => gridBounds_inactive (hv r) (by simp [not_le.mpr hi]))
      obtain ⟨c,hc⟩ := suffixKey_range he hjk
      exact ⟨c, hc ▸ hj⟩
    have heq : (∑ π ∈ prefixPerms n k, permOrientation π *
        gridEval (d+1) N (tailAxes n k) (fun _ => 1) (labelDet (L π) (suffixKey he))) =
        ∑ i ∈ tailAxes n k, axisSign (tailAxes n k) i *
          ((∑ π ∈ prefixPerms n k, permOrientation π * gridEval d N ((tailAxes n k).erase i)
            (fun _ => 1) (labelDet (L π) key)) -
           (∑ π ∈ prefixPerms n k, permOrientation π * gridEval d N ((tailAxes n k).erase i)
            (Function.update (fun _ => 1) i 0) (labelDet (L π) key))) := by
      calc
        _ = ∑ π ∈ prefixPerms n k, ∑ i ∈ tailAxes n k, axisSign (tailAxes n k) i *
            (permOrientation π * gridEval d N ((tailAxes n k).erase i) (fun _ => 1)
              (labelDet (L π) key) -
             permOrientation π * gridEval d N ((tailAxes n k).erase i)
              (Function.update (fun _ => 1) i 0) (labelDet (L π) key)) := by
          apply Finset.sum_congr rfl
          intro π hp
          rw [hbd π hp]
          simp only [gridSides, Finset.mul_sum, Function.update_eq_self _ (fun _ => (1 : ℝ))]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by
          conv_lhs => rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [heq]
    have hzero (i : Slots n) (hi : i ∈ tailAxes n k) :
        (∑ π ∈ prefixPerms n k, permOrientation π *
          gridEval d N ((tailAxes n k).erase i) (Function.update (fun _ => 1) i 0)
            (labelDet (L π) key)) = 0 :=
      lowerCount_zero hlo i (mem_tailAxes.mp hi).2 (mem_tailAxes.mp hi).1
        (by simp) (by intro j; by_cases hh : j = i <;> simp [Function.update_apply, hh, Set.mem_Icc])
        (by simp) key
    have hmiss (i : Slots n) (hi : i ∈ tailAxes n k) (π : Equiv.Perm (Slots n))
        (hp : π ∈ prefixPerms n k) (hn : i ≠ i₀ ∨ π i₀ ≠ i₀) :
        gridEval d N ((tailAxes n k).erase i) (fun _ => 1) (labelDet (L π) key) = 0 := by
      have hle : i₀ ≤ i := (mem_tailAxes.mp hi).1
      have hw : ∃ w ≤ i, k+1 ≤ (π w).val := by
        by_cases hh : π i₀ = i₀
        · have hne := hn.resolve_right (not_not_intro hh)
          have hv : (π i).val ≠ k := by
            intro e
            exact hne (π.injective ((Fin.ext e).trans hh.symm))
          refine ⟨i, le_rfl, ?_⟩
          have := prefix_perm_ge hp (mem_tailAxes.mp hi).1
          omega
        · have hv : (π i₀).val ≠ k := fun h => hh (Fin.ext h)
          refine ⟨i₀,hle,?_⟩
          have := prefix_perm_ge hp (i := i₀) le_rfl
          omega
      obtain ⟨w,hwi,hw⟩ := hw
      obtain ⟨j,hj⟩ := suffixKey_range (show k+1+d=n by omega) hw
      apply gridEval_zero_of_missing key j
      intro idx x hx heq
      obtain ⟨b,hb,h⟩ := htop π x (gridBounds_unit hx (fun j _ => by simp [Set.mem_Icc]))
        (gridBounds_inactive hx (by simp))
      have hi' := h i (mem_tailAxes.mp hi).2 (gridBounds_inactive hx (by simp))
      have hkey : key j = π w := hj
      rw [hb, hkey, Option.some.injEq] at heq
      rw [heq, π.symm_apply_apply] at hi'
      exact (not_lt_of_ge hwi) hi'
    have hi₀ : i₀ ∈ tailAxes n k := by simp [i₀, hk]
    rw [Finset.sum_eq_single_of_mem i₀ hi₀]
    · rw [hzero i₀ hi₀, sub_zero, axisSign_tail_first hk, one_mul]
      rw [tailAxes_erase_first hk]
      convert ih (k := k+1) (by omega) using 1
      rw [← prefixPerms_step hk, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro π hp
      split_ifs with h
      · rfl
      · rw [← tailAxes_erase_first hk, hmiss i₀ hi₀ π hp (Or.inr h), mul_zero]
    · intro i hi hne
      rw [hzero i hi, sub_zero]
      have hz : (∑ π ∈ prefixPerms n k, permOrientation π *
          gridEval d N ((tailAxes n k).erase i) (fun _ => 1) (labelDet (L π) key)) = 0 :=
        Finset.sum_eq_zero fun π hp => by rw [hmiss i hi π hp (Or.inl hne), mul_zero]
      rw [hz, mul_zero]

end Counting


section Sides

def leftLabels {n : ℕ} (i : Slots n) (π : Equiv.Perm (Slots n)) : Finset (Slots n) :=
  (Finset.Iic i).map π.toEmbedding

@[simp] theorem mem_leftLabels {n : ℕ} {i : Slots n} {π : Equiv.Perm (Slots n)} {j : Slots n} :
    j ∈ leftLabels i π ↔ π.symm j ≤ i := by
  simp only [leftLabels, Finset.mem_map, Finset.mem_Iic, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨a,ha,rfl⟩
    simpa
  · intro h
    exact ⟨π.symm j,h,π.apply_symm_apply j⟩

def BlockAligned {α : Type*} [LinearOrder α] (B : Finset α) (σ : Equiv.Perm α) : Prop :=
  ∀ i j, (i ∈ B ↔ j ∈ B) → (σ i < σ j ↔ i < j)

def UpperCompatible {n : ℕ} (L : CubeLabels n) : Prop :=
  ∀ π σ (i : Slots n), i.val < n → BlockAligned (leftLabels i π) σ →
    ∀ x, cubeUnit x → x i = 1 → L (σ * π) x = (L π x).map σ

theorem exists_blockAligned {α : Type*} [LinearOrder α] [Fintype α]
    {B C : Finset α} (h : B.card = C.card) :
    ∃ σ : Equiv.Perm α, (∀ i, σ i ∈ C ↔ i ∈ B) ∧ BlockAligned B σ := by
  classical
  have h' : Bᶜ.card = Cᶜ.card := by simp [Finset.card_compl, h]
  let e := (B.orderIsoOfFin rfl).symm.trans (C.orderIsoOfFin h.symm)
  let f := ((Bᶜ).orderIsoOfFin rfl).symm.trans ((Cᶜ).orderIsoOfFin h'.symm)
  let gB : {i // i ∉ B} ≃ (Bᶜ : Finset α) :=
    Equiv.subtypeEquivRight (fun _ => Finset.mem_compl.symm)
  let gC : {i // i ∉ C} ≃ (Cᶜ : Finset α) :=
    Equiv.subtypeEquivRight (fun _ => Finset.mem_compl.symm)
  let σ : Equiv.Perm α := (Equiv.sumCompl (· ∈ B)).symm.trans
    ((Equiv.sumCongr e.toEquiv (gB.trans (f.toEquiv.trans gC.symm))).trans (Equiv.sumCompl (· ∈ C)))
  have hB (i : α) (hi : i ∈ B) : σ i = (e ⟨i,hi⟩).val := by
    simp [σ, Equiv.sumCompl_symm_apply_of_pos hi]
  have hBc (i : α) (hi : i ∉ B) : σ i = (f (gB ⟨i,hi⟩)).val := by
    rw [show σ i = (gC.symm (f (gB ⟨i,hi⟩))).val by
      simp [σ, Equiv.sumCompl_symm_apply_of_neg hi]]
    rfl
  refine ⟨σ, fun i => ?_, fun i j hij => ?_⟩
  · by_cases hi : i ∈ B
    · rw [hB i hi]
      exact iff_of_true (e ⟨i,hi⟩).2 hi
    · rw [hBc i hi]
      exact iff_of_false (Finset.mem_compl.mp (f (gB ⟨i,hi⟩)).2) hi
  · by_cases hi : i ∈ B
    · rw [hB i hi, hB j (hij.mp hi)]
      exact e.lt_iff_lt
    · have hj : j ∉ B := fun hj => hi (hij.mpr hj)
      rw [hBc i hi, hBc j hj]
      exact f.lt_iff_lt

-- All fibers over lower label sets have equal signed counts.
-- The number of these sets is a proper binomial coefficient of a prime.
theorem shuffle_sum_dvd {n : ℕ} (hp : (n+1).Prime)
    (i : Slots n) (hi : i.val < n)
    (F : Equiv.Perm (Slots n) → ℤ)
    (hF : ∀ π σ, BlockAligned (leftLabels i π) σ → F (σ * π) = F π) :
    ((n+1 : ℕ) : ℤ) ∣ ∑ π, F π := by
  classical
  let D := (Finset.univ : Finset (Slots n)).powersetCard (i.val+1)
  let G := fun B => ∑ π ∈ Finset.univ.filter (fun π => leftLabels i π = B), F π
  have hD (π : Equiv.Perm (Slots n)) : leftLabels i π ∈ D := by
    simp [D, Finset.mem_powersetCard, leftLabels, Fin.card_Iic]
  let B₀ := leftLabels i (1 : Equiv.Perm (Slots n))
  have hconst (B : Finset (Slots n)) (hB : B ∈ D) : G B₀ = G B := by
    have hcard : B₀.card = B.card := by
      exact (Finset.mem_powersetCard.mp (hD 1)).2.trans (Finset.mem_powersetCard.mp hB).2.symm
    obtain ⟨σ,hσ,hord⟩ := exists_blockAligned hcard
    have hmem (π : Equiv.Perm (Slots n)) : leftLabels i (σ * π) = B ↔ leftLabels i π = B₀ := by
      constructor
      · intro heq
        ext j
        have hh : σ j ∈ leftLabels i (σ * π) ↔ j ∈ leftLabels i π := by
          simp [Equiv.Perm.mul_def]
        rw [heq, hσ] at hh
        exact hh.symm
      · intro heq
        ext j
        have hh : j ∈ leftLabels i (σ * π) ↔ σ.symm j ∈ leftLabels i π := by
          simp [Equiv.Perm.mul_def]
        rw [heq, ← hσ, σ.apply_symm_apply] at hh
        exact hh
    unfold G
    simp only [Finset.sum_filter]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft σ)]
    apply Finset.sum_congr rfl
    intro π _
    change (if leftLabels i π = B₀ then F π else 0) =
      if leftLabels i (σ * π) = B then F (σ * π) else 0
    rw [if_congr (hmem π) rfl rfl]
    split_ifs with hh
    · have h := hF π σ (hh.symm ▸ hord)
      exact h.symm
    · rfl
  have hsum : (∑ π, F π) = ∑ B ∈ D, G B := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun π _ => hD π) F
  rw [hsum, Finset.sum_congr rfl (fun B hb => (hconst B hb).symm), Finset.sum_const,
    nsmul_eq_mul]
  apply dvd_mul_of_dvd_left
  have hc : D.card = (n+1).choose (i.val+1) := by simp [D, Finset.card_powersetCard]
  rw [hc]
  exact_mod_cast (hp.dvd_choose_self (show i.val+1 ≠ 0 by omega) (show i.val+1 < n+1 by omega))

theorem gridEval_base_congr {α : Type*} [LinearOrder α] [Fintype α]
    {d N : ℕ} {A : Finset α} {a b : α → ℝ} (h : ∀ i ∉ A, a i = b i)
    (f : (Fin (d+1) → α → ℝ) → ℤ) :
    gridEval d N A a f = gridEval d N A b f := by
  unfold gridEval
  apply Finset.sum_congr rfl
  intro g _
  congr 1
  funext i
  by_cases hi : i ∈ A
  · simp [gridBounds, hi]
  · simp [gridBounds, hi, h i hi]

theorem upperCount_dvd {n N : ℕ} (hp : (n+1).Prime)
    {L : CubeLabels n} (hu : UpperCompatible L) (i : Slots n) (hi : i.val < n) :
    ((n+1 : ℕ) : ℤ) ∣ ∑ π, permOrientation π *
      gridEval n N (Finset.univ.erase i) (Function.update (fun _ => 0) i 1) (labelDet (L π) id) := by
  apply shuffle_sum_dvd hp i hi
  intro π σ hσ
  let A : Finset (Slots n) := Finset.univ.erase i
  let a : Slots n → ℝ := Function.update (fun _ => 0) i 1
  have hr : gridEval n N A a (labelDet (L (σ * π)) id) =
      permOrientation σ * gridEval n N A a (labelDet (L π) id) := by
    rw [← gridEval_mul]
    apply gridEval_congr_on
    intro idx v hv
    apply labelDet_perm σ
    intro j
    apply hu π σ i hi hσ
    · exact gridBounds_unit (hv j) (fun k _ => by
        by_cases hk : k = i <;> simp [a, Function.update_apply, hk, Set.mem_Icc])
    · exact (gridBounds_inactive (hv j) (by simp [A])).trans (by simp [a])
  change permOrientation (σ * π) * gridEval n N A a _ =
    permOrientation π * gridEval n N A a _
  rw [permOrientation_mul, hr]
  calc
    _ = (permOrientation σ * permOrientation σ) *
        (permOrientation π * gridEval n N A a (labelDet (L π) id)) := by ring
    _ = _ := by rw [permOrientation_sq, one_mul]

theorem cubical_obstruction {n N : ℕ} (hp : (n+1).Prime) {L : CubeLabels n}
    (hlo : LowerCompatible L) (hu : UpperCompatible L) (ht : TopCompatible L)
    (hbot : ∀ π x, cubeUnit x → x (Fin.last n) = 0 → L π x = none)
    (hmiss : ∀ π (g : CubeIndex N (Finset.univ : Finset (Slots n)))
      (v : Fin (n+2) → Slots n → ℝ),
      (∀ j, InCube (gridBounds N Finset.univ (fun _ => 0) g) (v j)) →
        ∃ a, ∀ j, L π (v j) ≠ a) : False := by
  classical
  let a : Slots n → ℝ := fun _ => 0
  let A : Finset (Slots n) := Finset.univ
  let q := Fin.last n
  let upper := fun (i : Slots n) => ∑ π, permOrientation π *
    gridEval n N (A.erase i) (Function.update a i 1) (labelDet (L π) id)
  let lower := fun (i : Slots n) => ∑ π, permOrientation π *
    gridEval n N (A.erase i) (Function.update a i 0) (labelDet (L π) id)
  have hz (π : Equiv.Perm (Slots n)) :
      gridSides N A a (labelDet (L π) id) = 0 := by
    rw [← gridEval_stokes, ← gridEval_zero (n+1) N A a]
    apply gridEval_congr_on
    intro g v hv
    obtain ⟨b, hb⟩ := hmiss π g v hv
    have hinj : ¬ Function.Injective (fun j => L π (v j)) := by
      intro hinj
      have hbij := (Fintype.bijective_iff_injective_and_card
        (f := fun j => L π (v j))).mpr ⟨hinj, by simp⟩
      obtain ⟨j,hj⟩ := hbij.2 b
      exact hb j hj
    obtain ⟨i,j,he,hij⟩ := Function.not_injective_iff.mp hinj
    exact labelDet_boundary_zero_of_repeat (L π) id v hij he
  have heq : (∑ i ∈ A, axisSign A i * (upper i - lower i)) = 0 := by
    symm
    calc
      0 = ∑ π, permOrientation π * gridSides N A a (labelDet (L π) id) := by simp [hz]
      _ = ∑ π, ∑ i ∈ A, axisSign A i *
          (permOrientation π * gridEval n N (A.erase i) (Function.update a i 1) (labelDet (L π) id) -
           permOrientation π * gridEval n N (A.erase i) (Function.update a i 0) (labelDet (L π) id)) := by
        apply Finset.sum_congr rfl
        intro π _
        simp only [gridSides, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by
        conv_lhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        simp only [upper, lower]
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  have hloz (i : Slots n) : lower i = 0 := by
    by_cases h : i = q
    · subst i
      apply Finset.sum_eq_zero
      intro π _
      rw [show gridEval n N (A.erase q) (Function.update a q 0) (labelDet (L π) id) = 0 from ?_,
        mul_zero]
      apply gridEval_zero_of_missing id 0
      intro g x hx
      have hx0 : x (Fin.last n) = 0 := (gridBounds_inactive hx
        (show q ∉ A.erase q by simp)).trans (by simp)
      rw [hbot π x (gridBounds_unit hx (fun j _ => by simp [a, Set.mem_Icc])) hx0]
      simp
    · have hi : i.val < n := by
        have hn : i.val ≠ n := fun e => h (Fin.ext e)
        omega
      simpa [lower, prefixPerms] using
        (lowerCount_zero (k := 0) (d := n) (N := N) hlo i hi (Nat.zero_le _) (A := A.erase i)
          (by simp) (a := Function.update a i 0) (by intro j; simp [a, Set.mem_Icc]) (by simp) id)
  have hq : upper q = 1 := by
    have hh : A.erase q = tailAxes n 0 := by
      ext i
      simp only [A, mem_erase, Finset.mem_univ, and_true, mem_tailAxes, Nat.zero_le, true_and]
      exact ⟨fun e => by
        have hn : i.val ≠ n := fun h => e (Fin.ext h)
        omega, fun hi hn => by rw [hn] at hi; exact (lt_irrefl n) hi⟩
    have hh' (π : Equiv.Perm (Slots n)) :
        gridEval n N (A.erase q) (Function.update a q 1) (labelDet (L π) id) =
          gridEval n N (tailAxes n 0) (fun _ => 1) (labelDet (L π) id) := by
      conv_rhs => rw [← hh]
      apply gridEval_base_congr
      intro i hi
      have hh : i = q := by simpa [A] using hi
      simp [hh]
    have hk : suffixKey (n := n) (d := n) (k := 0) (Nat.zero_add n) = id :=
      funext fun i => Fin.ext (Nat.zero_add _)
    unfold upper
    simp_rw [hh']
    simpa [prefixPerms, hk] using topCount (n := n) (d := n) (k := 0) N hlo ht (Nat.zero_add n)
  have hdiv : ((n+1 : ℕ) : ℤ) ∣ ∑ i ∈ A.erase q, axisSign A i * upper i := by
    apply Finset.dvd_sum
    intro i hi
    apply dvd_mul_of_dvd_right
    apply upperCount_dvd hp hu
    have hne := (mem_erase.mp hi).1
    have hn : i.val ≠ n := fun he => hne (Fin.ext he)
    omega
  simp only [hloz, sub_zero] at heq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q), hq, mul_one] at heq
  change axisSign A q + (∑ i ∈ A.erase q, axisSign A i * upper i) = 0 at heq
  have hd : ((n+1 : ℕ) : ℤ) ∣ axisSign A q := by
    have hn : (∑ i ∈ A.erase q, axisSign A i * upper i) = -axisSign A q := by omega
    rwa [hn, dvd_neg] at hdiv
  have hsq : axisSign A q * axisSign A q = 1 := by
    unfold axisSign
    rw [← mul_pow]
    simp
  have hdone := dvd_mul_of_dvd_left hd (axisSign A q)
  rw [hsq] at hdone
  have hh : n+1 ∣ 1 := by exact_mod_cast hdone
  exact hp.ne_one (Nat.dvd_one.mp hh)

end Sides


open Set Metric Filter
open scoped Topology

section Zero

abbrev Sites (n : ℕ) := {v : Slots n → Plane // Function.Injective v}

noncomputable def cubeSites {n : ℕ} (π : Equiv.Perm (Slots n)) (x : Slots n → ℝ) : Sites n :=
  ⟨rankLift (cubeLevels π x), rankLift_injective _⟩

theorem continuous_cubeSites {n : ℕ} (π : Equiv.Perm (Slots n)) : Continuous (cubeSites π) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => (continuous_rankLift i).comp (continuous_cubeLevels π)

def renameSites {n : ℕ} (σ : Equiv.Perm (Slots n)) (v : Sites n) : Sites n :=
  ⟨v.val ∘ σ.symm, v.property.comp σ.symm.injective⟩

theorem cubeLevels_perm {n : ℕ} (π σ : Equiv.Perm (Slots n)) (x : Slots n → ℝ) :
    cubeLevels (σ * π) x = cubeLevels π x ∘ σ.symm := rfl

theorem cubeSites_aligned {n : ℕ} (π σ : Equiv.Perm (Slots n)) (i : Slots n)
    (hσ : BlockAligned (leftLabels i π) σ) (x : Slots n → ℝ) (hx : cubeUnit x) (hi : x i = 1) :
    cubeSites (σ * π) x = renameSites σ (cubeSites π x) := by
  apply Subtype.ext
  funext j
  let B := leftLabels i π
  have hgap (a b : Slots n) (hab : (decide (a ∈ B) : Bool) ≠ decide (b ∈ B)) :
      1 ≤ |cubeLevels π x a - cubeLevels π x b| := by
    by_cases ha : a ∈ B <;> by_cases hb : b ∈ B
    · exact (hab (by simp [ha,hb])).elim
    · have hle : π.symm a ≤ i := mem_leftLabels.mp ha
      have hlt : i < π.symm b := lt_of_not_ge (fun h => hb (mem_leftLabels.mpr h))
      apply (meanSlot_gap hx hle hlt hi).trans
      dsimp [cubeLevels]
      linarith [neg_le_abs (meanSlot x (π.symm a) - meanSlot x (π.symm b))]
    · have hle : π.symm b ≤ i := mem_leftLabels.mp hb
      have hlt : i < π.symm a := lt_of_not_ge (fun h => ha (mem_leftLabels.mpr h))
      exact (meanSlot_gap hx hle hlt hi).trans (le_abs_self _)
    · exact (hab (by simp [ha,hb])).elim
  have h := rankLift_permute_separated_blocks (fun a => (decide (a ∈ B) : Bool)) σ
    (cubeLevels π x) hgap
    (fun a b he => hσ a b (by simpa only [decide_eq_decide] using he)) (σ.symm j)
  rw [σ.apply_symm_apply] at h
  exact h

noncomputable def labelKey {n : ℕ} (s x : Slots n → ℝ) (i : Slots n) : ℝ ×ₗ (ℝ ×ₗ ℝ) :=
  toLex (s i, toLex (x i, rankHeight x i))

theorem labelKey_injective {n : ℕ} (s x : Slots n → ℝ) : Function.Injective (labelKey s x) := by
  intro i j h
  apply rankLift_injective x
  have he := congrArg (fun z : ℝ ×ₗ (ℝ ×ₗ ℝ) => (ofLex (ofLex z).2)) h
  change (x i, rankHeight x i) = (x j, rankHeight x j) at he
  unfold rankLift
  change WithLp.toLp 2 ![x i, rankHeight x i] = WithLp.toLp 2 ![x j, rankHeight x j]
  have h₁ : x i = x j := congrArg Prod.fst he
  have h₂ : rankHeight x i = rankHeight x j := congrArg Prod.snd he
  rw [h₁,h₂]

theorem labelKey_le_value {n : ℕ} {s x : Slots n → ℝ} {i j : Slots n}
    (h : labelKey s x i ≤ labelKey s x j) : s i ≤ s j := by
  rcases Prod.Lex.le_iff.mp h with h | ⟨h,_⟩
  · exact h.le
  · exact h.le

noncomputable def bestSite {n : ℕ} (s x : Slots n → ℝ) : Slots n :=
  (Finset.exists_max_image Finset.univ (labelKey s x) Finset.univ_nonempty).choose

theorem bestSite_max {n : ℕ} (s x : Slots n → ℝ) (i : Slots n) :
    labelKey s x i ≤ labelKey s x (bestSite s x) :=
  (Finset.exists_max_image Finset.univ (labelKey s x) Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ i)

noncomputable def pickLabel {n : ℕ} (s x : Slots n → ℝ) : Option (Slots n) :=
  if 0 < s (bestSite s x) then some (bestSite s x) else none

theorem pickLabel_none_of_nonpos {n : ℕ} {s x : Slots n → ℝ}
    (h : ∀ i, s i ≤ 0) : pickLabel s x = none := by
  simp [pickLabel, not_lt.mpr (h _)]

theorem pickLabel_ne_none {n : ℕ} {s x : Slots n → ℝ} {i : Slots n}
    (h : 0 < s i) : pickLabel s x ≠ none := by
  have hp := h.trans_le (labelKey_le_value (bestSite_max s x i))
  simp [pickLabel, hp]

theorem pickLabel_ne_some {n : ℕ} {s x : Slots n → ℝ} {i : Slots n}
    (h : s i ≤ 0) : pickLabel s x ≠ some i := by
  intro he
  unfold pickLabel at he
  split_ifs at he with hp
  · exact (not_lt_of_ge h) ((Option.some.inj he) ▸ hp)

theorem pickLabel_rename {n : ℕ} (σ : Equiv.Perm (Slots n))
    {s s' x x' : Slots n → ℝ} (hs : ∀ i, s' (σ i) = s i)
    (hx : ∀ i, rankLift x' (σ i) = rankLift x i) :
    pickLabel s' x' = (pickLabel s x).map σ := by
  have hk (i : Slots n) : labelKey s' x' (σ i) = labelKey s x i := by
    have h₀ := congrArg (fun z : Plane => z 0) (hx i)
    have h₁ := congrArg (fun z : Plane => z 1) (hx i)
    simp only [rankLift, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] at h₀ h₁
    simp [labelKey, hs i, h₀, h₁]
  have hb : bestSite s' x' = σ (bestSite s x) := by
    apply labelKey_injective s' x'
    apply le_antisymm _ (bestSite_max s' x' _)
    obtain ⟨j,hj⟩ := σ.surjective (bestSite s' x')
    rw [← hj, hk, hk]
    exact bestSite_max s x j
  simp only [pickLabel, hb, hs]
  split_ifs <;> rfl

theorem isCompact_cubeUnit {n : ℕ} : IsCompact {x : Slots n → ℝ | cubeUnit x} := by
  convert isCompact_univ_pi (fun _ : Slots n => isCompact_Icc (a := (0 : ℝ)) (b := 1)) using 1
  ext x
  simp [cubeUnit, Pi.le_def, forall_and]

theorem exists_mesh_control {n : ℕ}
    (G : Equiv.Perm (Slots n) → (Slots n → ℝ) → Slots n → ℝ)
    (hc : ∀ π, Continuous (G π))
    (hn : ∀ π x, cubeUnit x → G π x ≠ 0)
    (xv : Equiv.Perm (Slots n) → (Slots n → ℝ) → Slots n → ℝ) :
    ∃ N, ∀ π (g : CubeIndex N (Finset.univ : Finset (Slots n)))
      (v : Fin (n+2) → Slots n → ℝ),
      (∀ j, InCube (gridBounds N Finset.univ (fun _ => 0) g) (v j)) →
      ∃ a, ∀ j, pickLabel (G π (v j)) (xv π (v j)) ≠ a := by
  let S := {x : Slots n → ℝ | cubeUnit x}
  have hS : IsCompact S := isCompact_cubeUnit
  have hne : S.Nonempty := ⟨0, fun i => by simp [Set.mem_Icc]⟩
  -- Choose a margin and mesh per permutation, then take one mesh working for the finite family.
  have hfixed (π : Equiv.Perm (Slots n)) : ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (g : CubeIndex N (Finset.univ : Finset (Slots n))) (v : Fin (n+2) → Slots n → ℝ),
      (∀ j, InCube (gridBounds N Finset.univ (fun _ => 0) g) (v j)) →
      ∃ a, ∀ j, pickLabel (G π (v j)) (xv π (v j)) ≠ a := by
    obtain ⟨z,hz,hmin⟩ := hS.exists_isMinOn hne ((hc π).norm.continuousOn)
    let ε := ‖G π z‖
    have he : 0 < ε := norm_pos_iff.mpr (hn π z hz)
    obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
      (hS.uniformContinuousOn_of_continuous (hc π).continuousOn) (ε/2) (by positivity)
    obtain ⟨N₀,hN₀⟩ := exists_nat_gt (1/δ)
    refine ⟨N₀,fun N hN g v hv => ?_⟩
    have hδ' : 1 / (N+1 : ℝ) < δ := by
      have hcast : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      exact (div_lt_iff₀ (by positivity)).mpr (by
        have ht := (div_lt_iff₀ hδ).mp (hN₀.trans_le hcast)
        nlinarith)
    have hunit (j : Fin (n+2)) : v j ∈ S := gridBounds_unit (hv j) (by simp)
    have hi : ∃ i : Slots n, ε/2 < |G π (v 0) i| := by
      by_contra! hh
      have hle : ‖G π (v 0)‖ ≤ ε/2 :=
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by simpa [Real.norm_eq_abs] using hh i
      have hge : ε ≤ ‖G π (v 0)‖ := hmin (hunit 0)
      linarith
    obtain ⟨i,hi⟩ := hi
    have hd (j : Fin (n+2)) : |G π (v 0) i - G π (v j) i| < ε/2 := by
      have ht := (dist_pi_lt_iff (by positivity)).mp (hu _ (hunit 0) _ (hunit j)
        ((gridBounds_dist (hv 0) (hv j)).trans_lt hδ')) i
      simpa [Real.dist_eq] using ht
    rw [lt_abs] at hi
    rcases hi with hi|hi
    · refine ⟨none, fun j => pickLabel_ne_none (i := i) ?_⟩
      have hj := (abs_lt.mp (hd j)).2
      linarith
    · refine ⟨some i, fun j => pickLabel_ne_some ?_⟩
      have hj := (abs_lt.mp (hd j)).1
      linarith
  choose M hM using hfixed
  refine ⟨∑ π, M π, fun π => hM π _ ?_⟩
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ π)

-- A map missing zero yields a fine labeling that omits a label on every small cube.
-- The extra collar at the top lets its labels be read from the horizontal ranks.
theorem exists_prime_cube_zero {n : ℕ} (hp : (n+1).Prime)
    (F : Sites n → ℝ → Slots n → ℝ)
    (hF : Continuous (Function.uncurry F))
    (hperm : ∀ σ v t i, F (renameSites σ v) t (σ i) = F v t i)
    (hneg : ∀ v i, F v 0 i < 0) (hpos : ∀ v i, 0 < F v 1 i) :
    ∃ π x t, cubeUnit x ∧ t ∈ Set.Icc (0 : ℝ) 1 ∧ F (cubeSites π x) t = 0 := by
  classical
  by_contra! hnone
  let τ := fun (x : Slots n → ℝ) => x (Fin.last n)
  let w := fun x => max 0 (2 * τ x - 1)
  let t := fun x => min (2 * τ x) 1
  let G := fun (π : Equiv.Perm (Slots n)) x i =>
    (1 - w x) * F (cubeSites π x) (t x) i + w x * (1 + cubeLevels π x i)
  have hcont (π : Equiv.Perm (Slots n)) : Continuous (G π) := by
    apply continuous_pi
    intro i
    have h := (continuous_apply i).comp (hF.comp
      ((continuous_cubeSites π).prodMk (show Continuous t by dsimp [t, τ]; fun_prop)))
    change Continuous (fun x => (1 - w x) * _ + w x * (1 + cubeLevels π x i))
    have hw : Continuous w := by dsimp [w, τ]; fun_prop
    exact ((continuous_const.sub hw).mul h).add
      (hw.mul (continuous_const.add ((continuous_apply i).comp (continuous_cubeLevels π))))
  have hn (π : Equiv.Perm (Slots n)) (x : Slots n → ℝ) (hx : cubeUnit x) : G π x ≠ 0 := by
    have hτ : τ x ∈ Set.Icc (0 : ℝ) 1 := hx _
    by_cases h : τ x ≤ 1/2
    · have hw : w x = 0 := max_eq_left (by linarith)
      have ht : t x ∈ Set.Icc (0 : ℝ) 1 := by
        exact ⟨le_min (by linarith [hτ.1]) (by norm_num), min_le_right _ _⟩
      simpa [G, hw] using hnone π x (t x) hx ht
    · have ht : t x = 1 := min_eq_right (by linarith [lt_of_not_ge h])
      have hw : w x = 2 * τ x - 1 := max_eq_right (by linarith [lt_of_not_ge h])
      have hpw : 0 < w x := by rw [hw]; linarith [lt_of_not_ge h]
      have hw1 : w x ≤ 1 := by rw [hw]; linarith [hτ.2]
      have hpg : 0 < G π x 0 := by
        dsimp [G]
        rw [ht]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hw1) (hpos _ _).le)
          (mul_pos hpw (by have := meanSlot_nonneg hx (π.symm 0); dsimp [cubeLevels]; linarith))
      intro he
      exact hpg.ne' (congrFun he 0)
  let L : CubeLabels n := fun π x => pickLabel (G π x) (cubeLevels π x)
  obtain ⟨N,hN⟩ := exists_mesh_control G hcont hn cubeLevels
  apply cubical_obstruction (N := N) hp (L := L) ?_ ?_ ?_ ?_ hN
  · intro π i hi x hx hxi
    have he := cubeLevels_adjacent π (l := cutNext i hi) rfl hxi
    dsimp only [L, G, cubeSites]
    simp only [he]
  · intro π σ i hi hσ x hx hxi
    have hs := cubeSites_aligned π σ i hσ x hx hxi
    apply pickLabel_rename σ
    · intro j
      simp [G, hs, hperm, cubeLevels_perm]
    · intro j
      have hh := congrArg (fun v : Sites n => v.val (σ j)) hs
      simpa [cubeSites, renameSites] using hh
  · intro π x hx htx
    have ht' : t x = 1 := by simp [t, τ, htx]
    have hw' : w x = 1 := by norm_num [w, τ, htx]
    have hG (i : Slots n) : G π x i = 1 + cubeLevels π x i := by simp [G, ht', hw']
    let j := bestSite (G π x) (cubeLevels π x)
    have hGj : 0 < G π x j := by
      rw [hG]
      have := meanSlot_nonneg hx (π.symm j)
      dsimp [cubeLevels]
      linarith
    refine ⟨j, by simp [L, pickLabel, ← show j = bestSite _ _ from rfl, hGj], ?_⟩
    intro i hi hxi
    by_contra! hji
    have hlt : i < Fin.last n := hi
    have hgap := meanSlot_gap hx hji hlt hxi
    have hge := labelKey_le_value (bestSite_max (G π x) (cubeLevels π x) (π (Fin.last n)))
    change G π x (π (Fin.last n)) ≤ G π x j at hge
    rw [hG,hG] at hge
    have hm : meanSlot x (Fin.last n) ≤ meanSlot x (π.symm j) := by
      simpa [cubeLevels] using hge
    linarith
  · intro π x _ hx
    have ht' : t x = 0 := by simp [t, τ, hx]
    have hw' : w x = 0 := by simp [w, τ, hx]
    apply pickLabel_none_of_nonpos
    intro i
    simpa [G, ht', hw'] using (hneg (cubeSites π x) i).le

end Zero


open scoped Pointwise

section BodyPaths

theorem mem_convexMix {A B : PositiveBody} {t : ℝ} {x : Plane} :
    x ∈ ((1-t) • A.1 + t • B.1 : ConvexBody Plane) ↔
      ∃ a ∈ A.carrier, ∃ b ∈ B.carrier, (1-t) • a + t • b = x := by
  change x ∈ (1-t) • A.carrier + t • B.carrier ↔ _
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨a,ha,b,hb,rfl⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact Set.add_mem_add (Set.smul_mem_smul_set ha) (Set.smul_mem_smul_set hb)

theorem convexMix_zero (A B : PositiveBody) :
    (1 - (0 : ℝ)) • A.1 + (0 : ℝ) • B.1 = A.1 := by
  apply ConvexBody.ext
  simp [Set.zero_smul_set B.1.nonempty]

theorem convexMix_one (A B : PositiveBody) :
    (1 - (1 : ℝ)) • A.1 + (1 : ℝ) • B.1 = B.1 := by
  apply ConvexBody.ext
  simp [Set.zero_smul_set A.1.nonempty]

noncomputable def bodyMix (A B : PositiveBody) (t : unitInterval) : PositiveBody := by
  refine ⟨(1-(t : ℝ)) • A.1 + (t : ℝ) • B.1, ?_⟩
  by_cases h : (t : ℝ) = 1
  · rw [h, convexMix_one]
    exact B.property
  let s := 1 - (t : ℝ)
  have hs : s ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  obtain ⟨b,hb⟩ := B.1.nonempty
  have hopen : IsOpenMap (fun a : Plane => s • a + (t : ℝ) • b) :=
    (isOpenMap_add_right ((t : ℝ) • b)).comp (isOpenMap_smul₀ hs)
  let U := (fun a : Plane => s • a + (t : ℝ) • b) '' interior A.carrier
  have hU : U ⊆ ((1-(t : ℝ)) • A.1 + (t : ℝ) • B.1 : ConvexBody Plane) := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_convexMix.mpr ⟨a,interior_subset ha,b,hb,rfl⟩
  exact (A.property.image _).mono ((hopen _ isOpen_interior).subset_interior_iff.mpr hU)

@[simp] theorem bodyMix_zero (A B : PositiveBody) : bodyMix A B 0 = A :=
  Subtype.ext (convexMix_zero A B)

@[simp] theorem bodyMix_one (A B : PositiveBody) : bodyMix A B 1 = B :=
  Subtype.ext (convexMix_one A B)

theorem bodyMix_mem {A B : PositiveBody} {t : unitInterval} {x : Plane} :
    x ∈ (bodyMix A B t).carrier ↔
      ∃ a ∈ A.carrier, ∃ b ∈ B.carrier, (1-(t : ℝ)) • a + (t : ℝ) • b = x :=
  mem_convexMix

theorem exists_close_body {A B : PositiveBody} {x : Plane} (hx : x ∈ A.carrier) :
    ∃ y ∈ B.carrier, dist x y ≤ dist A B := by
  obtain ⟨y,hy,he⟩ := Metric.exists_mem_closure_infDist_eq_dist B.1.nonempty x
  refine ⟨y, by simpa only [B.1.isClosed.closure_eq] using hy, ?_⟩
  change dist x y ≤ hausdorffDist A.carrier B.carrier
  rw [← he]
  exact Metric.infDist_le_hausdorffDist_of_mem hx
    (ConvexBody.hausdorffEDist_ne_top (K := A.1) (L := B.1))

theorem dist_bodyMix_left (A B : PositiveBody) (t : unitInterval) :
    dist (bodyMix A B t) A ≤ (t : ℝ) * dist A B := by
  change hausdorffDist (bodyMix A B t).carrier A.carrier ≤ _
  refine hausdorffDist_le_of_mem_dist (mul_nonneg t.property.1 dist_nonneg) ?_ ?_
  · intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := bodyMix_mem.mp hx
    obtain ⟨a',ha',hd⟩ := exists_close_body (B := A) hb
    refine ⟨(1-(t : ℝ)) • a + (t : ℝ) • a',
      A.1.convex ha ha' (sub_nonneg.mpr t.property.2) t.property.1 (by ring), ?_⟩
    rw [dist_eq_norm, show (1-(t : ℝ)) • a + (t : ℝ) • b -
        ((1-(t : ℝ)) • a + (t : ℝ) • a') = (t : ℝ) • (b-a') by module,
      norm_smul, Real.norm_of_nonneg t.property.1, ← dist_eq_norm]
    apply mul_le_mul_of_nonneg_left _ t.property.1
    simpa only [dist_comm B A] using hd
  · intro a ha
    obtain ⟨b,hb,hd⟩ := exists_close_body (B := B) ha
    refine ⟨(1-(t : ℝ)) • a + (t : ℝ) • b, bodyMix_mem.mpr ⟨a,ha,b,hb,rfl⟩, ?_⟩
    rw [dist_eq_norm, show a - ((1-(t : ℝ)) • a + (t : ℝ) • b) =
        (t : ℝ) • (a-b) by module, norm_smul, Real.norm_of_nonneg t.property.1, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left hd t.property.1

theorem continuous_bodyMix (A B : PositiveBody) : Continuous (bodyMix A B) := by
  obtain ⟨U,hU,hUA⟩ := A.1.isCompact.isBounded.exists_pos_norm_le
  obtain ⟨V,hV,hVB⟩ := B.1.isCompact.isBounded.exists_pos_norm_le
  apply LipschitzWith.continuous (K := ⟨U+V, by positivity⟩)
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have hd (a : Plane) (ha : a ∈ A.carrier) (b : Plane) (hb : b ∈ B.carrier) :
      dist ((1-(s : ℝ)) • a + (s : ℝ) • b) ((1-(t : ℝ)) • a + (t : ℝ) • b) ≤
        (U+V) * dist s t := by
    rw [dist_eq_norm, show (1-(s : ℝ)) • a + (s : ℝ) • b -
        ((1-(t : ℝ)) • a + (t : ℝ) • b) = ((s : ℝ) - t) • (b-a) by module,
      norm_smul, mul_comm (U+V), ← dist_eq_norm]
    apply mul_le_mul_of_nonneg_left _ dist_nonneg
    exact (norm_sub_le b a).trans ((add_le_add (hVB b hb) (hUA a ha)).trans_eq (add_comm V U))
  change hausdorffDist (bodyMix A B s).carrier (bodyMix A B t).carrier ≤ (U+V) * dist s t
  refine hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
  · intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := bodyMix_mem.mp hx
    exact ⟨_, bodyMix_mem.mpr ⟨a,ha,b,hb,rfl⟩, hd a ha b hb⟩
  · intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := bodyMix_mem.mp hx
    exact ⟨_, bodyMix_mem.mpr ⟨a,ha,b,hb,rfl⟩, by rw [dist_comm]; exact hd a ha b hb⟩

theorem locallyPathConnected_positiveBody : LocallyPathConnectedSpace PositiveBody := by
  rw [locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds]
  intro A S hS hA
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hS A hA
  apply Filter.mem_of_superset (Metric.ball_mem_nhds A hε)
  intro B hB
  refine ⟨⟨⟨bodyMix A B, continuous_bodyMix A B⟩, bodyMix_zero A B, bodyMix_one A B⟩, fun t => ?_⟩
  apply hsub
  change dist (bodyMix A B t) A < ε
  have hz : (t : ℝ) * dist A B ≤ dist A B := by
    exact mul_le_of_le_one_left dist_nonneg t.property.2
  exact ((dist_bodyMix_left A B t).trans hz).trans_lt (by simpa [dist_comm] using hB)

end BodyPaths

-- The multivalued refinement follows Akopyan, Avvakumov and Karasev,
-- Convex fair partitions into an arbitrary number of pieces, arXiv:1804.03057, Sections 4 and 5.
section Assembly

theorem weightedCell_rename {n : ℕ} (C : Set Plane) (σ : Equiv.Perm (Slots n))
    (v : Slots n → Plane) (w : Slots n → ℝ) (i : Slots n) :
    weightedCell C (v ∘ σ.symm) (w ∘ σ.symm) (σ i) = weightedCell C v w i := by
  ext y
  simp only [mem_expandedCell, affineScore, Function.comp_apply, Equiv.symm_apply_apply]
  apply and_congr_right
  intro _
  constructor
  · intro h j
    simpa only [σ.symm_apply_apply] using h (σ j)
  · intro h j
    exact h (σ.symm j)

theorem balancedPiece_rename {n : ℕ} (C : PositiveBody) (σ : Equiv.Perm (Slots n))
    (v : Sites n) (i : Slots n) :
    (balancedPartition (Nat.succ_pos n) C (renameSites σ v)).piece (σ i) =
      (balancedPartition (Nat.succ_pos n) C v).piece i := by
  obtain ⟨w,_,hw⟩ := exists_balancedPartition_weights (Nat.succ_pos n) C v 0
  obtain ⟨a,_,ha⟩ := exists_balancedPartition_weights (Nat.succ_pos n) C (renameSites σ v) 0
  have he (j : Slots n) : weightedCell C.carrier (renameSites σ v).1 (w ∘ σ.symm) j =
      ((balancedPartition (Nat.succ_pos n) C v).piece (σ.symm j)).carrier := by
    change weightedCell C.carrier (v.1 ∘ σ.symm) (w ∘ σ.symm) j = _
    simpa only [Equiv.apply_symm_apply, ← hw] using weightedCell_rename C.carrier σ v.1 w (σ.symm j)
  apply Subtype.ext
  apply ConvexBody.ext
  change ((balancedPartition (Nat.succ_pos n) C (renameSites σ v)).piece (σ i)).carrier =
    ((balancedPartition (Nat.succ_pos n) C v).piece i).carrier
  rw [ha, ← show weightedCell C.carrier (renameSites σ v).1 (w ∘ σ.symm) (σ i) =
    ((balancedPartition (Nat.succ_pos n) C v).piece i).carrier by simpa using he (σ i)]
  apply weightedCell_eq_of_eq_mass C (renameSites σ v).property
  · intro j
    rw [← ha]
    simpa using (balancedPartition (Nat.succ_pos n) C (renameSites σ v)).volume_eq j
  · intro j
    rw [he]
    simpa using (balancedPartition (Nat.succ_pos n) C v).volume_eq (σ.symm j)

noncomputable def splitTest {n : ℕ} (f : PositiveBody × ℝ → ℝ)
    (z : PositiveBody × ℝ) (v : Sites n) (i : Slots n) : ℝ :=
  f ((balancedPartition (Nat.succ_pos n) z.1 v).piece i, z.2)

theorem continuous_splitTest {n : ℕ} {f : PositiveBody × ℝ → ℝ} (hf : Continuous f) :
    Continuous fun z : (PositiveBody × ℝ) × Sites n => splitTest f z.1 z.2 := by
  apply continuous_pi
  intro i
  exact hf.comp (((continuous_balancedPiece (Nat.succ_pos n) i).comp
    (continuous_fst.fst.prodMk continuous_snd)).prodMk continuous_fst.snd)

theorem splitTest_rename {n : ℕ} (f : PositiveBody × ℝ → ℝ) (z : PositiveBody × ℝ)
    (σ : Equiv.Perm (Slots n)) (v : Sites n) (i : Slots n) :
    splitTest f z (renameSites σ v) (σ i) = splitTest f z v i := by
  rw [splitTest, splitTest, balancedPiece_rename]

abbrev CubeDomain (n : ℕ) := {x : Slots n → ℝ // cubeUnit x}

theorem isClosed_prime_split {n : ℕ} {f : PositiveBody × ℝ → ℝ} (hf : Continuous f) :
    IsClosed {z : PositiveBody × ℝ | ∃ (π : Equiv.Perm (Slots n)) (x : CubeDomain n),
      splitTest f z (cubeSites π x.val) = 0} := by
  haveI : CompactSpace (CubeDomain n) := isCompact_iff_compactSpace.mp isCompact_cubeUnit
  have hπ (π : Equiv.Perm (Slots n)) :
      IsClosed {z : PositiveBody × ℝ | ∃ x : CubeDomain n, splitTest f z (cubeSites π x.val) = 0} := by
    let g := fun z : (PositiveBody × ℝ) × CubeDomain n => splitTest f z.1 (cubeSites π z.2.val)
    have hg : Continuous g := (continuous_splitTest hf).comp
      (continuous_fst.prodMk ((continuous_cubeSites π).comp (continuous_subtype_val.comp continuous_snd)))
    have hg' : IsClosed {z : (PositiveBody × ℝ) × CubeDomain n | g z = 0} :=
      isClosed_eq hg continuous_const
    have h := isClosedMap_fst_of_compactSpace _ hg'
    convert h using 1
    ext z
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨(z,x),hx,rfl⟩
    · rintro ⟨⟨z',x⟩,hx,rfl⟩
      exact ⟨x,hx⟩
  have h := isClosed_iUnion_of_finite hπ
  convert h using 1
  ext z
  simp

theorem exists_prime_separator {n : ℕ} (hp : (n+1).Prime)
    (K : PositiveBody) {f : PositiveBody × ℝ → ℝ} (hf : Continuous f)
    (hb : ∀ C, f (C,0) < 0) (ht : ∀ C, 0 < f (C,1)) :
    ∃ g : PositiveBody × ℝ → ℝ, Continuous g ∧
      (∀ C, g (C,0) < 0) ∧ (∀ C, 0 < g (C,1)) ∧
      ∀ C r, g (C,r) = 0 → ∃ Q : BodyPartition C (n+1),
        ∀ i, f (Q.piece i,r) = 0 := by
  letI := locallyPathConnected_positiveBody
  let X := PositiveBody × ℝ
  let B : Set X := {z | z.2 = 0}
  let T : Set X := {z | z.2 = 1}
  let Z : Set X := {z | ∃ (π : Equiv.Perm (Slots n)) (x : CubeDomain n), splitTest f z (cubeSites π x.val) = 0}
  have hZ : IsClosed Z := isClosed_prime_split hf
  have hh (z : X) : z ∈ Z ↔ ∃ (π : Equiv.Perm (Slots n)) (x : CubeDomain n), splitTest f z (cubeSites π x.val) = 0 := Iff.rfl
  have hB : Disjoint B Z := by
    rw [Set.disjoint_left]
    rintro ⟨C,r⟩ (hr : r = 0) ⟨π,x,hx⟩
    subst r
    exact (hb _).ne (congrFun hx 0)
  have hT : Disjoint T Z := by
    rw [Set.disjoint_left]
    rintro ⟨C,r⟩ (hr : r = 1) ⟨π,x,hx⟩
    subst r
    exact (ht _).ne' (congrFun hx 0)
  have hnon : Z.Nonempty := by
    let F := fun (v : Sites n) r => splitTest f (K,r) v
    have hFc : Continuous (Function.uncurry F) :=
      (continuous_splitTest hf).comp ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)
    obtain ⟨π, x, r, hx, _, hz⟩ := exists_prime_cube_zero hp F hFc
      (fun σ v t => splitTest_rename f (K,t) σ v)
      (fun _ _ => hb _) (fun _ _ => ht _)
    exact ⟨(K,r), π, ⟨x,hx⟩, hz⟩
  have hsep : ∀ b ∈ B, ∀ t ∈ T, ¬ JoinedIn Zᶜ b t := by
    intro b hb' t ht' h
    let clamp : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
    have hc : Continuous clamp := continuous_projIcc
    have h0 : clamp 0 = 0 := Set.projIcc_left zero_le_one
    have h1 : clamp 1 = 1 := Set.projIcc_right zero_le_one
    let F := fun (v : Sites n) r => splitTest f (h.somePath (clamp r)) v
    have hFc : Continuous (Function.uncurry F) :=
      (continuous_splitTest hf).comp ((h.somePath.continuous.comp (hc.comp continuous_snd)).prodMk
        continuous_fst)
    have hneg (v : Sites n) i : F v 0 i < 0 := by
      change splitTest f (h.somePath (clamp 0)) v i < 0
      rw [h0, Path.source, splitTest, show b.2 = 0 from hb']
      exact hb _
    have hpos (v : Sites n) i : 0 < F v 1 i := by
      change 0 < splitTest f (h.somePath (clamp 1)) v i
      rw [h1, Path.target, splitTest, show t.2 = 1 from ht']
      exact ht _
    obtain ⟨π,x,r,hx,_,hz⟩ := exists_prime_cube_zero hp F hFc
      (fun σ v s => splitTest_rename f (h.somePath (clamp s)) σ v)
      hneg hpos
    exact (h.somePath_mem (clamp r)) ((hh _).mpr ⟨π,⟨x,hx⟩,hz⟩)
  obtain ⟨g,hg,hgZ,hgB,hgT⟩ := exists_signed_distance_of_path_separation hZ hnon hB hT hsep
  refine ⟨g,hg,fun C => hgB (C,0) rfl, fun C => hgT (C,1) rfl, ?_⟩
  intro C r hr
  obtain ⟨π,x,h⟩ := (hh (C,r)).mp ((hgZ _).mp hr)
  exact ⟨balancedPartition (Nat.succ_pos n) C (cubeSites π x.val), fun i => congrFun h i⟩

noncomputable def bodyCirc (C : PositiveBody) : ℝ := (circumference C.carrier).toReal

noncomputable def bodyValue (C : PositiveBody) : ℝ := (1 + bodyCirc C) / (2 + bodyCirc C)

theorem bodyCirc_nonneg (C : PositiveBody) : 0 ≤ bodyCirc C := ENNReal.toReal_nonneg

theorem bodyValue_pos (C : PositiveBody) : 0 < bodyValue C :=
  div_pos (by linarith [bodyCirc_nonneg C]) (by linarith [bodyCirc_nonneg C])

theorem bodyValue_lt_one (C : PositiveBody) : bodyValue C < 1 :=
  (div_lt_one (by linarith [bodyCirc_nonneg C])).mpr (by linarith)

theorem continuous_bodyValue : Continuous bodyValue :=
  (continuous_const.add continuous_circumference_positiveBody).div
    (continuous_const.add continuous_circumference_positiveBody)
      (fun C => by change 2 + bodyCirc C ≠ 0; linarith [bodyCirc_nonneg C])

theorem circumference_eq_of_bodyValue_eq {A B : PositiveBody} (h : bodyValue A = bodyValue B) :
    circumference A.carrier = circumference B.carrier := by
  have hA := circumference_ne_top_of_bounded A.1.isClosed A.1.convex A.2 A.1.isCompact.isBounded
  have hB := circumference_ne_top_of_bounded B.1.isClosed B.1.convex B.2 B.1.isCompact.isBounded
  apply (ENNReal.toReal_eq_toReal_iff' hA hB).mp
  change bodyCirc A = bodyCirc B
  dsimp only [bodyValue] at h
  have h' := (div_eq_div_iff (show 2 + bodyCirc A ≠ 0 by linarith [bodyCirc_nonneg A])
    (show 2 + bodyCirc B ≠ 0 by linarith [bodyCirc_nonneg B])).mp h
  nlinarith

def RefinementSeparator (m : ℕ) : Prop :=
  ∃ f : PositiveBody × ℝ → ℝ, Continuous f ∧
    (∀ C, f (C,0) < 0) ∧ (∀ C, 0 < f (C,1)) ∧
    ∀ C r, f (C,r) = 0 → ∃ P : BodyPartition C m, ∀ i, bodyValue (P.piece i) = r

theorem exists_refinementSeparator (K : PositiveBody) {m : ℕ} (hm : 0 < m) :
    RefinementSeparator m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m = 1
    · subst m
      refine ⟨fun z => z.2 - bodyValue z.1, continuous_snd.sub
        (continuous_bodyValue.comp continuous_fst), ?_, ?_, ?_⟩
      · intro C
        simpa using neg_neg_of_pos (bodyValue_pos C)
      · intro C
        exact sub_pos.mpr (bodyValue_lt_one C)
      · intro C r hr
        exact ⟨BodyPartition.one C, fun _ => (sub_eq_zero.mp hr).symm⟩
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (n := m) h
    obtain ⟨k,hpk⟩ := hpd
    have hk : 0 < k := by
      by_contra! hz
      have : k = 0 := by omega
      simp [this] at hpk
      omega
    have hkm : k < m := by
      rw [hpk]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hk
    obtain ⟨f,hf,hfb,hft,hfzero⟩ := ih k hkm hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    obtain ⟨g,hg,hgb,hgt,hgzero⟩ := exists_prime_separator hp K hf hfb hft
    refine ⟨g,hg,hgb,hgt,fun C r hr => ?_⟩
    obtain ⟨Q,hQ⟩ := hgzero C r hr
    choose R hR using fun i => hfzero (Q.piece i) r (hQ i)
    rw [hpk]
    exact ⟨Q.refine R, BodyPartition.refine_piece_property Q R (S := fun B => bodyValue B = r) hR⟩

theorem exists_fair_bodyPartition (K : PositiveBody) {n : ℕ} (hn : 0 < n) :
    ∃ P : BodyPartition K n, ∀ i j, circumference (P.piece i).carrier =
      circumference (P.piece j).carrier := by
  obtain ⟨f,hf,hb,ht,hz⟩ := exists_refinementSeparator K hn
  have hcont : Continuous (fun t => f (K,t)) := hf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨r,_,hr⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    hcont.continuousOn (show 0 ∈ Set.Icc (f (K,0)) (f (K,1)) from ⟨(hb K).le,(ht K).le⟩)
  obtain ⟨P,hP⟩ := hz K r hr
  exact ⟨P, fun i j => circumference_eq_of_bodyValue_eq ((hP i).trans (hP j).symm)⟩

end Assembly

end OMA.MO24352

open OMA.S_mo_24352 (Plane circumference)
open OMA.MO24352
open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_24352.main := by
  intro C hC hbounded hne n hn
  let K : PositiveBody := ⟨⟨closure C, hC.closure, hbounded.isCompact_closure,
    hne.mono (interior_subset.trans subset_closure)⟩, hne.mono (interior_mono subset_closure)⟩
  obtain ⟨P,hP⟩ := exists_fair_bodyPartition K (Nat.succ_le_iff.mp hn)
  let Q : Fin n → Set Plane := fun i => (P.piece i).carrier ∩ C
  have hQ (i : Fin n) :
      interior (Q i) = interior (P.piece i).carrier ∧
      volume (Q i) = volume (P.piece i).carrier ∧
      circumference (Q i) = circumference (P.piece i).carrier :=
    inter_preserves_positive_piece hC hne (P.piece i).1.convex (P.piece i).2 (P.piece_subset i)
  refine ⟨Q, fun i => (P.piece i).1.convex.inter hC, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rw [(hQ i).1, (hQ j).1]
    exact P.disjoint_interiors hij
  · change (⋃ i, (P.piece i).carrier ∩ C) = C
    rw [← Set.iUnion_inter, P.union_eq]
    exact Set.inter_eq_right.mpr subset_closure
  · intro i j
    rw [(hQ i).2.1, (hQ j).2.1, P.volume_eq i, P.volume_eq j]
  · intro i j
    rw [(hQ i).2.2, (hQ j).2.2]
    exact hP i j
