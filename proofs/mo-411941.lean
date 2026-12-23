import OMAStatements.S_mo_411941

open OMA.S_mo_411941
open Set MeasureTheory

namespace OMA.P_mo_411941

lemma radial_continuous : Continuous radialSq := by
  unfold radialSq
  fun_prop

lemma cylinder_continuous (b : ℝ) : Continuous (cylinderSq b) := by
  unfold cylinderSq
  fun_prop

lemma body_compact (b : ℝ) : IsCompact (body b) := by
  have hc : IsClosed (body b) :=
    (isClosed_le radial_continuous continuous_const).inter
      (isClosed_le (cylinder_continuous b) continuous_const)
  apply (isCompact_closedBall (0 : V) 1).of_isClosed_subset hc
  intro p hp
  change radialSq p ≤ 1 ∧ cylinderSq b p ≤ 1 at hp
  have hr := hp.1
  unfold radialSq at hr
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rw [Real.norm_eq_abs]
  have hs : p i ^ 2 ≤ (1 : ℝ)^2 := by
    fin_cases i
    · change p 0 ^ 2 ≤ (1 : ℝ)^2
      nlinarith only [hr, sq_nonneg (p 1), sq_nonneg (p 2)]
    · change p 1 ^ 2 ≤ (1 : ℝ)^2
      nlinarith only [hr, sq_nonneg (p 0), sq_nonneg (p 2)]
    · change p 2 ^ 2 ≤ (1 : ℝ)^2
      nlinarith only [hr, sq_nonneg (p 0), sq_nonneg (p 1)]
  simpa only [abs_one] using sq_le_sq.mp hs

lemma sq_mix {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c = 1) (x y : ℝ) :
    (a * x + c * y)^2 ≤ a * x^2 + c * y^2 := by
  have hid : a * x^2 + c * y^2 - (a * x + c * y)^2 = a * c * (x - y)^2 := by
    rw [show c = 1 - a by linarith]
    ring
  linarith [mul_nonneg (mul_nonneg ha hc) (sq_nonneg (x - y))]

lemma body_convex (b : ℝ) : Convex ℝ (body b) := by
  intro p hp q hq a c ha hc hac
  have h0 := sq_mix ha hc hac (p 0) (q 0)
  have h1 := sq_mix ha hc hac (p 1) (q 1)
  have h2 := sq_mix ha hc hac (p 2) (q 2)
  have hy := sq_mix ha hc hac (b * p 1) (b * q 1)
  change radialSq p ≤ 1 ∧ cylinderSq b p ≤ 1 at hp
  change radialSq q ≤ 1 ∧ cylinderSq b q ≤ 1 at hq
  change radialSq (a • p + c • q) ≤ 1 ∧ cylinderSq b (a • p + c • q) ≤ 1
  constructor
  · have hp' := mul_le_mul_of_nonneg_left hp.1 ha
    have hq' := mul_le_mul_of_nonneg_left hq.1 hc
    simp only [radialSq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp' hq' ⊢
    linarith
  · have hp' := mul_le_mul_of_nonneg_left hp.2 ha
    have hq' := mul_le_mul_of_nonneg_left hq.2 hc
    simp only [cylinderSq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp' hq' ⊢
    rw [show b * (a * p 1 + c * q 1) = a * (b * p 1) + c * (b * q 1) by ring]
    linarith

lemma body_interior (b : ℝ) : (interior (body b)).Nonempty := by
  let U : Set V := {p | radialSq p < 1 ∧ cylinderSq b p < 1}
  have hU : IsOpen U :=
    (isOpen_lt radial_continuous continuous_const).inter
      (isOpen_lt (cylinder_continuous b) continuous_const)
  have hsub : U ⊆ body b := fun _ hp => ⟨hp.1.le, hp.2.le⟩
  refine ⟨0, hU.subset_interior_iff.mpr hsub ?_⟩
  norm_num [U, radialSq, cylinderSq]

lemma body_quarter_turn (b : ℝ) (hb : 2 ≤ b) :
    ∃ p ∈ body b, rotateY (Real.pi / 2) p ∉ body b := by
  have hb' : 0 < b := by linarith
  have hinv : 0 < b⁻¹ := inv_pos.mpr hb'
  have hinv' : b⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ hb' (by norm_num : (0 : ℝ) < 2)).mpr
    linarith
  have hid : b * b⁻¹ = 1 := mul_inv_cancel₀ hb'.ne'
  refine ⟨vec 0 b⁻¹ (1 / 2), ?_, ?_⟩
  · constructor
    · change (0 : ℝ)^2 + (b⁻¹)^2 + (1 / 2)^2 ≤ 1
      nlinarith only [mul_nonneg (sub_nonneg.mpr hinv') (show 0 ≤ 1 / 2 + b⁻¹ by positivity)]
    · simp [cylinderSq, vec, hid]
  · intro h
    have hh := h.2
    change (Real.cos (Real.pi / 2) * 0 + Real.sin (Real.pi / 2) * (1 / 2))^2 +
      (b * b⁻¹)^2 ≤ 1 at hh
    norm_num [Real.cos_pi_div_two, Real.sin_pi_div_two, hid] at hh

def flip (i : Fin 3) (p : V) : V := fun j => if j = i then -p j else p j

lemma flip_involutive (i : Fin 3) : Function.Involutive (flip i) := by
  intro p
  funext j
  by_cases h : j = i <;> simp [flip, h]

lemma flip_preserving (i : Fin 3) : MeasurePreserving (flip i) volume volume := by
  apply volume_preserving_pi (f := fun j x => if j = i then -x else x)
  intro j
  by_cases h : j = i
  · simpa [h] using Measure.measurePreserving_neg (volume : Measure ℝ)
  · simp only [if_neg h]
    exact MeasurePreserving.id _

def flipEquiv (i : Fin 3) : V ≃ᵐ V where
  toEquiv := (flip_involutive i).toPerm (flip i)
  measurable_toFun := (flip_preserving i).measurable
  measurable_invFun := (flip_preserving i).measurable

lemma flip_body (b : ℝ) (i : Fin 3) : flip i ⁻¹' body b = body b := by
  ext p
  fin_cases i <;> simp [body, radialSq, cylinderSq, flip, mul_neg]

lemma flip_preserving_body (b : ℝ) (i : Fin 3) :
    MeasurePreserving (flipEquiv i) (volume.restrict (body b)) (volume.restrict (body b)) := by
  have hi := flip_preserving i
  change MeasurePreserving (flip i) _ _
  refine ⟨hi.measurable, ?_⟩
  rw [← flip_body b i, ← Measure.restrict_map hi.measurable (body_compact b).isClosed.measurableSet,
    hi.map_eq, flip_body b i]

lemma odd_integral (b : ℝ) (i : Fin 3) (f : V → ℝ)
    (hf : ∀ p, f (flip i p) = -f p) : (∫ p in body b, f p) = 0 := by
  have h := (flip_preserving_body b i).integral_comp' f
  change (∫ p in body b, f (flip i p)) = ∫ p in body b, f p at h
  simp only [hf, integral_neg] at h
  linarith

lemma centered (b : ℝ) : CenteredPrincipal (body b) := by
  refine ⟨fun i => odd_integral b i (fun p => p i) ?_, ?_, ?_⟩
  · intro p
    simp [flip]
  · exact odd_integral b 1 (fun p => p 0 * p 1) (by intro p; simp [flip])
  · exact odd_integral b 1 (fun p => p 2 * p 1) (by intro p; simp [flip])

lemma mass_positive (b : ℝ) : 0 < mass (body b) := by
  apply ENNReal.toReal_pos
  · exact (Measure.measure_pos_of_nonempty_interior volume (body_interior b)).ne'
  · exact (body_compact b).measure_lt_top.ne

noncomputable def contactPoint (θ : ℝ) : V := vec (Real.sin θ) 0 (-Real.cos θ)

lemma contact_mem (b θ : ℝ) : contactPoint θ ∈ body b := by
  have h := Real.sin_sq_add_cos_sq θ
  constructor
  · change Real.sin θ ^ 2 + (0 : ℝ)^2 + (-Real.cos θ)^2 ≤ 1
    nlinarith only [h]
  · change Real.sin θ ^ 2 + (b * 0)^2 ≤ 1
    rw [mul_zero]
    nlinarith only [h, sq_nonneg (Real.cos θ)]

lemma contact_rotate (θ : ℝ) : rotateY θ (contactPoint θ) = vec 0 0 (-1) := by
  ext i
  fin_cases i <;> simp [rotateY, contactPoint, vec]
  · ring
  · nlinarith only [Real.sin_sq_add_cos_sq θ]

lemma contact_place (x θ : ℝ) : place x θ (contactPoint θ) = vec x 0 0 := by
  rw [place, contact_rotate]
  ext i
  fin_cases i <;> norm_num [vec]

lemma support {b : ℝ} (x θ : ℝ) {p : V} (hp : p ∈ body b) :
    0 ≤ place x θ p 2 ∧ (place x θ p 2 = 0 ↔ p = contactPoint θ) := by
  let z := -Real.sin θ * p 0 + Real.cos θ * p 2
  let dx := p 0 - Real.sin θ
  let dz := p 2 + Real.cos θ
  have hsum : dx^2 + (p 1)^2 + dz^2 = radialSq p + 1 + 2 * z := by
    dsimp [dx, dz, radialSq, z]
    linarith only [Real.sin_sq_add_cos_sq θ]
  have hr : radialSq p ≤ 1 := hp.1
  have hdx := sq_nonneg dx
  have hy := sq_nonneg (p 1)
  have hdz := sq_nonneg dz
  change 0 ≤ 1 + z ∧ (1 + z = 0 ↔ p = contactPoint θ)
  refine ⟨by linarith, ?_⟩
  constructor
  · intro hz
    have hx' : dx = 0 := by nlinarith only [hsum, hr, hy, hdz, hz]
    have hy' : p 1 = 0 := by nlinarith only [hsum, hr, hdx, hdz, hz]
    have hz' : dz = 0 := by nlinarith only [hsum, hr, hdx, hy, hz]
    ext i
    fin_cases i <;> simp [contactPoint, vec]
    · exact sub_eq_zero.mp hx'
    · exact hy'
    · exact eq_neg_of_add_eq_zero_left hz'
  · intro h
    have hh := congrFun (contact_place x θ) 2
    subst p
    simpa [place, rotateY, z, vec] using hh

lemma accel_deriv (d t : ℝ) :
    HasDerivAt (fun s : ℝ => (d / 2) * s^2) (d * t) t := by
  apply (((hasDerivAt_id t).pow 2).const_mul (d / 2)).congr_deriv
  norm_num [id]
  ring

lemma velocity_deriv (d t : ℝ) :
    HasDerivAt (fun s : ℝ => d * s) d t := by
  simpa using (hasDerivAt_id t).const_mul d

lemma material_deriv {u : ℝ → ℝ} {w t : ℝ} (h : HasDerivAt u w t) (i : Fin 3) :
    HasDerivAt (fun s => place (u s) (u s) (contactPoint (u t)) i) 0 t := by
  fin_cases i
  · apply (h.add ((h.cos.mul_const (Real.sin (u t))).add
      (h.sin.mul_const (-Real.cos (u t))))).congr_deriv
    have hsum : w * (Real.sin (u t)^2 + Real.cos (u t)^2) = w := by
      rw [Real.sin_sq_add_cos_sq, mul_one]
    linarith only [hsum]
  · simpa [place, rotateY, contactPoint, vec] using (hasDerivAt_const t (0 : ℝ))
  · apply ((hasDerivAt_const t (1 : ℝ)).add
      (((h.sin.neg).mul_const (Real.sin (u t))).add
        (h.cos.mul_const (-Real.cos (u t))))).congr_deriv
    ring

lemma body_roll (b g n : ℝ) (hg : 0 < g) (hn : 0 < n) : StraightRoll (body b) g n := by
  let m := mass (body b)
  let J := inertiaY (body b)
  have hm : 0 < m := mass_positive b
  have hJ : 0 ≤ J := integral_nonneg (fun p => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hmn : 0 < m * n := mul_pos hm hn
  have hden : 0 < m + J := by linarith
  let d := m * g / (m + J)
  have hd : 0 < d := div_pos (mul_pos hm hg) hden
  have heq : d * (m + J) = m * g := div_mul_cancel₀ _ hden.ne'
  let f := m * (d - g)
  let u : ℝ → ℝ := fun t => (d / 2) * t^2
  have hu : StrictMonoOn u (Ici 0) := by
    intro a ha c hc hac
    change 0 ≤ a at ha
    change 0 ≤ c at hc
    apply mul_lt_mul_of_pos_left _ (by positivity : 0 < d / 2)
    nlinarith [mul_pos (sub_pos.mpr hac) (show 0 < c + a by linarith)]
  refine ⟨centered b, u, u, (fun t => d * t), (fun t => d * t),
    (fun _ => d), (fun _ => d), contactPoint ∘ u, f, |f| / (m * n),
    by simp [u], by simp [u], by simp, by simp, hu, by positivity, ?_, ?_⟩
  · change |f| ≤ |f| / (m * n) * (m * n)
    rw [div_mul_cancel₀ _ hmn.ne']
  · intro t _
    refine ⟨accel_deriv d t, accel_deriv d t, velocity_deriv d t, velocity_deriv d t,
      ?_, ?_, contact_mem b _, contact_rotate _, contact_place _ _, ?_, ?_⟩
    · change m * d = m * g + m * (d - g)
      ring
    · change J * d = -(m * (d - g))
      linarith
    · exact fun p hp => support (u t) (u t) hp
    · exact material_deriv (accel_deriv d t)

end OMA.P_mo_411941

theorem OMA.solution : type_of% @OMA.S_mo_411941.main := by
  intro b hb
  exact ⟨OMA.P_mo_411941.body_compact b, OMA.P_mo_411941.body_convex b,
    OMA.P_mo_411941.body_interior b, OMA.P_mo_411941.body_quarter_turn b hb,
    OMA.P_mo_411941.body_roll b⟩
