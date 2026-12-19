import OMAStatements.S_mo_151087
import Mathlib

/-!
For a unit vector u the square of the radial boundary distance is 2 + u₀/2.
The positive part of ‖x‖ − 1 gives a convex sublevel description of the body.
Along opposite rays the two squared distances add to 4, making every central
section have area 2π by polar integration. The product of the two distances
varies with direction, which rules out every translated ball.
-/

namespace OMA.EquiarealBody
open OMA.S_mo_151087 MeasureTheory
open scoped ENNReal
open Set Metric
private noncomputable def excess (x : E3) := max (‖x‖-1) 0
/-- An explicit convex body in three-space with constant central section area. -/
def body : Set E3 := {x | excess x ^ 3 + 3*excess x ^ 2 + excess x - 1 - x 0/2 ≤ 0}

private theorem axis_bound (x : E3) : |x 0| ≤ ‖x‖ := PiLp.norm_apply_le x 0

private theorem convex_body : Convex ℝ body := by
  have ht : ConvexOn ℝ univ excess := ((convexOn_norm (E := E3) convex_univ).add_const (-1)).sup
    (convexOn_const 0 convex_univ)
  have ht0 : ∀ ⦃x⦄, x ∈ (univ : Set E3) → 0 ≤ excess x := fun _ _ => le_max_right _ _
  have linear : ConcaveOn ℝ univ (fun x : E3 => x 0/2) := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b _ _ _
    change a*(x 0/2)+b*(y 0/2) ≤ (a*x 0+b*y 0)/2
    linarith
  have h := (((((ht.pow ht0 3).add ((ht.pow ht0 2).smul (by norm_num : (0:ℝ) ≤ 3))).add ht).add_const (-1)).sub linear).convex_le 0
  simpa [body, Pi.sub_apply, Pi.add_apply, Pi.pow_apply,sub_eq_add_neg,smul_eq_mul] using h

private theorem continuous_excess : Continuous excess := by unfold excess; fun_prop
private theorem closed_body : IsClosed body := by
  apply isClosed_le _ continuous_const
  have he := continuous_excess
  fun_prop

private theorem ray (u : E3) (hu : ‖u‖ = 1) (t : ℝ) (ht : 0 ≤ t) :
    t • u ∈ body ↔ t^2 ≤ 2 + u 0/2 := by
  have ab := abs_le.mp (axis_bound u)
  rw [hu] at ab
  change excess (t • u)^3 + 3*excess (t • u)^2 + excess (t • u) - 1 -
    t*u 0/2 ≤ 0 ↔ _
  have hx : excess (t • u) = max (t-1) 0 := by simp [excess,norm_smul,hu,abs_of_nonneg ht]
  rw [hx]
  by_cases h : t ≤ 1
  · rw [max_eq_right (by linarith)]
    constructor
    · intro _; nlinarith [mul_self_le_mul_self ht h]
    · intro _; nlinarith [mul_le_mul_of_nonneg_left ab.1 ht]
  · rw [max_eq_left (by linarith)]
    have hp : 0 < t := by linarith
    calc
      _ ↔ t*t^2 ≤ t*(2+u 0/2) := by constructor <;> intro H <;> nlinarith only [H]
      _ ↔ _ := mul_le_mul_iff_right₀ hp

private theorem small_ball : closedBall (0:E3) 1 ⊆ body := by
  intro x hx
  have hx' : ‖x‖ ≤ 1 := by simpa [mem_closedBall] using hx
  have ax := (abs_le.mp (axis_bound x)).1
  change excess x ^3 + 3*excess x ^2 + excess x -1-x 0/2 ≤ 0
  simp only [excess,max_eq_right (by linarith : ‖x‖-1 ≤ 0)]
  linarith

private theorem compact_body : IsCompact body := by
  apply (isCompact_closedBall (0:E3) 2).of_isClosed_subset closed_body
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  by_contra! h
  change excess x ^3 + 3*excess x ^2 + excess x - 1 - x 0/2 ≤ 0 at hx
  have ax := (abs_le.mp (axis_bound x)).2
  simp only [excess,max_eq_left (by linarith : 0 ≤ ‖x‖-1)] at hx
  nlinarith [mul_nonneg (show 0 ≤ ‖x‖ - 2 by linarith) (sq_nonneg ‖x‖),
    sq_nonneg (‖x‖-2)]

private noncomputable def radius (u : E3) := Real.sqrt (2+u 0/2)

private theorem radius_pos {u : E3} (hu : ‖u‖ = 1) : 0 < radius u := by
  have h := (abs_le.mp (axis_bound u)).1
  rw [hu] at h
  exact Real.sqrt_pos.mpr (by linarith)

private theorem radius_sq {u : E3} (hu : ‖u‖ = 1) : radius u ^2 = 2+u 0/2 :=
  Real.sq_sqrt ((Real.sqrt_pos.mp (radius_pos hu)).le)

private theorem end_dist {u c : E3} {r : ℝ} (hu : ‖u‖ = 1) (h : body = closedBall c r) :
    dist (radius u • u) c = r := by
  have hp := radius_pos hu
  have he := radius_sq hu
  have belongs : radius u • u ∈ body := (ray u hu _ hp.le).2 he.le
  have unders : dist (radius u • u) c ≤ r := by rwa [h,mem_closedBall] at belongs
  apply le_antisymm unders
  by_contra! hs
  let δ := (r-dist (radius u • u) c)/2
  have hd : 0 < δ := by unfold δ; linarith
  have step : dist ((radius u+δ) • u) (radius u • u) = δ := by
    rw [dist_eq_norm, add_smul,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hd.le,hu,mul_one]
  have outside : (radius u+δ) • u ∈ body := by
    rw [h,mem_closedBall]
    have tri := dist_triangle ((radius u+δ) • u) (radius u • u) c
    rw [step] at tri
    unfold δ at tri
    linarith
  have hin := (ray u hu _ (by linarith)).mp outside
  nlinarith [mul_pos hd hp, sq_nonneg δ]

private theorem chord_product {c : E3} {r : ℝ} (h : body = closedBall c r)
    (u : E3) (hu : ‖u‖ = 1) : radius u * radius (-u) = r^2 - ‖c‖^2 := by
  have hn : ‖-u‖ = 1 := by simpa using hu
  have calcDist (w : E3) (hw : ‖w‖ = 1) :
      r^2 = radius w ^2 - 2*radius w*inner ℝ w c + ‖c‖^2 := by
    rw [←end_dist hw h,dist_eq_norm,norm_sub_sq_real,norm_smul,
      Real.norm_of_nonneg (radius_pos hw).le,hw,mul_one,real_inner_smul_left]
    ring
  have e := calcDist u hu
  have f := calcDist (-u) hn
  rw [inner_neg_left] at f
  have sumpos := add_pos (radius_pos hu) (radius_pos hn)
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (radius u*radius (-u)-(r^2-‖c‖^2))*(radius u+radius (-u)) = 0 by
    linear_combination -radius (-u)*e - radius u*f)).resolve_right sumpos.ne'

private theorem not_ball (c : E3) (r : ℝ) : body ≠ closedBall c r := by
  intro h
  let u : E3 := EuclideanSpace.single 0 1
  let v : E3 := EuclideanSpace.single 1 1
  have hu : ‖u‖ = 1 := by simp [u]
  have hv : ‖v‖ = 1 := by simp [v]
  have en : radius u * radius (-u) = radius v * radius (-v) :=
    (chord_product h u hu).trans (chord_product h v hv).symm
  have sq := congrArg (fun t : ℝ => t^2) en
  simp only [mul_pow, radius_sq hu, radius_sq hv, radius_sq (by simpa using hu : ‖-u‖ = 1),
    radius_sq (by simpa using hv : ‖-v‖ = 1)] at sq
  norm_num [u,v,EuclideanSpace.single,PiLp.single_apply,PiLp.neg_apply] at sq

open MeasureTheory MeasureTheory.Measure
private abbrev CircleDir := sphere (0:ℂ) 1
private abbrev PosRadius := Ioi (0:ℝ)
private noncomputable def angleMeasure : Measure CircleDir := (volume : Measure ℂ).toSphere
private noncomputable def slice (s : Set ℂ) (u : CircleDir) : ℝ≥0∞ :=
  Measure.volumeIoiPow 1 {t : PosRadius | t.val • u.val ∈ s}

private theorem polar_area (s : Set ℂ) (hs : MeasurableSet s) :
    volume s = ∫⁻ u, slice s u ∂angleMeasure := by
  let H := homeomorphUnitSphereProd ℂ
  have hp := (volume : Measure ℂ).measurePreserving_homeomorphUnitSphereProd
  rw [Complex.finrank_real_complex] at hp
  have hi := MeasurePreserving.symm H.toMeasurableEquiv hp
  have hcoe := measurePreserving_subtype_coe (μa := (volume : Measure ℂ))
    (measurableSet_singleton (0:ℂ)).compl
  have full : (volume : Measure ℂ).restrict ({0}ᶜ : Set ℂ) = volume :=
    Measure.restrict_eq_self_of_ae_mem ((volume : Measure ℂ).ae_ne 0)
  rw [full] at hcoe
  have h := (hcoe.comp hi).measure_preimage hs.nullMeasurableSet
  rw [←h,Measure.prod_apply (hs.preimage (hcoe.comp hi).measurable)]
  rfl

private theorem slice_radius (s : Set ℂ) (u : CircleDir) (R : ℝ) (hp : 0 < R)
    (h : ∀ t : PosRadius, t.val • u.val ∈ s ↔ t.val ≤ R) :
    slice s u = ENNReal.ofReal (R^2 / 2) := by
  let a : PosRadius := ⟨R,hp⟩
  have heq : {t : PosRadius | t.val • u.val ∈ s} = Iic a := Set.ext h
  rw [slice,heq,←measure_congr (Iio_ae_eq_Iic' (a := a) (μ := Measure.volumeIoiPow 1) ?_)]
  · convert! Measure.volumeIoiPow_apply_Iio 1 a using 1 <;> norm_num [a]
  · unfold Measure.volumeIoiPow
    apply withDensity_absolutelyContinuous
    rw [comap_subtype_coe_apply measurableSet_Ioi]
    simp

set_option maxHeartbeats 850000 in
private theorem plane_area (L : ℂ →ₗᵢ[ℝ] E3) :
    volume (L ⁻¹' body) = angleMeasure univ := by
  let A := L ⁻¹' body
  let B := (fun w : ℂ => -w) ⁻¹' A
  have hA : MeasurableSet A := closed_body.measurableSet.preimage L.continuous.measurable
  have hB : MeasurableSet B := hA.preimage measurable_neg
  have same : volume B = volume A := (Measure.measurePreserving_neg (volume : Measure ℂ)).measure_preimage hA.nullMeasurableSet
  have combined (u : CircleDir) : slice A u + slice B u = 2 := by
    have hn : ‖L u.val‖ = 1 := by simpa [mem_sphere] using u.property
    have hneg : ‖-L u.val‖ = 1 := by simpa using hn
    have along (v : E3) (hv : ‖v‖ = 1) (t : PosRadius) :
        t.val • v ∈ body ↔ t.val ≤ radius v := by
      rw [ray v hv _ t.property.le, ←radius_sq hv]
      exact sq_le_sq₀ t.property.le (radius_pos hv).le
    rw [slice_radius A u _ (radius_pos hn) (fun t => by change L (t.val • u.val) ∈ body ↔ _; rw [map_smul]; exact along _ hn t),
      slice_radius B u _ (radius_pos hneg) (fun t => by change L (-(t.val • u.val)) ∈ body ↔ _; rw [map_neg,map_smul,←smul_neg]; exact along _ hneg t),
      ←ENNReal.ofReal_add (by positivity) (by positivity),radius_sq hn,radius_sq hneg]
    have z : (2+(L u.val) 0/2)/2 + (2+(-L u.val) 0/2)/2 = 2 := by
      change (2+(L u.val) 0/2)/2 + (2+ -(L u.val) 0/2)/2 = 2
      ring
    rw [z]; norm_num
  have mA : Measurable (slice A) := by
    let polar (p : CircleDir × PosRadius) := p.2.val • p.1.val
    have hm : Measurable polar := (measurable_subtype_coe.comp measurable_snd).smul
      (measurable_subtype_coe.comp measurable_fst)
    have hpre : MeasurableSet (polar ⁻¹' A) := hA.preimage hm
    have meas := measurable_measure_prodMk_left (ν := Measure.volumeIoiPow 1) (s := polar ⁻¹' A) hpre
    exact meas
  have total : volume A + volume B = angleMeasure univ + angleMeasure univ := by
    rw [polar_area A hA,polar_area B hB,←lintegral_add_left mA]
    simp only [combined,lintegral_const]
    ring
  rw [same] at total
  simpa only [←two_mul] using (ENNReal.mul_right_inj (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by norm_num : (2:ℝ≥0∞) ≠ ⊤)).mp (by simpa only [two_mul] using total)

private theorem plane_section (P : AffineSubspace ℝ E3) (h0 : (0:E3) ∈ P)
    (hr : Module.finrank ℝ P.direction = 2) :
    μHE[2] (body ∩ (P : Set E3)) = angleMeasure univ := by
  let V := P.direction
  let e := Complex.isometryOfOrthonormal ((stdOrthonormalBasis ℝ V).reindex (finCongr hr))
  let L : ℂ →ₗᵢ[ℝ] E3 := V.subtypeₗᵢ.comp e.toLinearIsometry
  have rangeL : Set.range L = (P : Set E3) := by
    have imageV : Set.range L = (V : Set E3) := by
      ext x
      constructor
      · rintro ⟨w,rfl⟩; exact (e w).property
      · intro hx
        obtain ⟨w,hw⟩ := e.surjective (⟨x,hx⟩ : V)
        exact ⟨w,congrArg Subtype.val hw⟩
    rw [imageV]
    exact congrArg (fun A : AffineSubspace ℝ E3 => (A : Set E3))
      (AffineSubspace.direction_eq_self_iff_zero_mem.mpr h0)
  rw [←rangeL,←L.isometry.euclideanHausdorffMeasure_preimage body]
  have hvol : (μHE[2] : Measure ℂ) = volume := by
    simpa only [Complex.finrank_real_complex] using
      (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℂ))
  rw [hvol]
  exact plane_area L

/-- In these coordinates the common sectional area is exactly twice the area of the unit disk. -/
theorem explicit_sections (P : AffineSubspace ℝ E3) (h0 : (0:E3) ∈ P)
    (hr : Module.finrank ℝ P.direction = 2) :
    μHE[2] (body ∩ (P : Set E3)) = 2*(NNReal.pi : ℝ≥0∞) := by
  rw [plane_section P h0 hr]
  simp [angleMeasure, Measure.toSphere_apply_univ]

theorem solved : ∃ S : Set E3, IsCompact S ∧ Convex ℝ S ∧ (interior S).Nonempty ∧
    (∃ p : E3, IsEquiarealPoint S p) ∧ ∀ (c : E3) (r : ℝ), S ≠ closedBall c r := by
  have h : ball (0:E3) 1 ⊆ body := ball_subset_closedBall.trans small_ball
  have hz : (0:E3) ∈ ball 0 1 := mem_ball_self (by norm_num)
  exact ⟨body,compact_body,convex_body,⟨0,interior_maximal h isOpen_ball hz⟩,
    ⟨0,h hz,2*(NNReal.pi : ℝ≥0∞),explicit_sections⟩,not_ball⟩

end OMA.EquiarealBody

theorem OMA.solution : type_of% @OMA.S_mo_151087.main := OMA.EquiarealBody.solved
