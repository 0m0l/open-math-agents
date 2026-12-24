import OMAReductions.R_oeis_a222068_R1

-- Credit: @nixhound

open Metric MeasureTheory OMA.S_oeis_a222068

namespace PackingFiniteSample

abbrev E := EuclideanSpace ℝ (Fin 4)

/-- Only finitely many centers can contribute to the volume inside a bounded ball. -/
theorem finite_centers {C : Set E} (hC : IsSpherePacking 4 C) (R : ℝ) :
    (C ∩ closedBall 0 R).Finite := by
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0 : E) R).totallyBounded 1 zero_lt_one
  have hf : ∀ a ∈ t, (C ∩ ball a 1).Finite := by
    intro a _
    apply Set.Subsingleton.finite
    intro x hx y hy
    by_contra hne
    have hsep := hC x hx.1 y hy.1 hne
    have hx' := Metric.mem_ball.mp hx.2
    have hy' := Metric.mem_ball.mp hy.2
    linarith [dist_triangle_right x y a]
  apply (ht.biUnion hf).subset
  intro x hx
  obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp (hcover hx.2)
  exact Set.mem_iUnion₂.mpr ⟨a, ha, hx.1, hxa⟩

/-- A ball's covered volume is bounded by the number of nearby centers times
the volume of one sphere's interior. -/
theorem covered_volume_le {C : Set E} (hC : IsSpherePacking 4 C) (R : ℝ) :
    volume ((⋃ x ∈ C, ball x 1) ∩ ball 0 R) ≤
      ((finite_centers hC (R+1)).toFinset.card : ENNReal) * volume (ball (0 : E) 1) := by
  classical
  let F := (finite_centers hC (R+1)).toFinset
  have hsub : (⋃ x ∈ C, ball x 1) ∩ ball 0 R ⊆ ⋃ x ∈ F, ball x 1 := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp hy.1
    have hyR := Metric.mem_ball.mp hy.2
    have hyx := Metric.mem_ball.mp hxy
    have hxR : dist x 0 ≤ R+1 := by
      linarith [dist_triangle_left x 0 y]
    have hxF : x ∈ F := (Set.Finite.mem_toFinset _).mpr ⟨hx, hxR⟩
    exact Set.mem_iUnion₂.mpr ⟨x, hxF, hxy⟩
  calc
    _ ≤ _ := measure_mono hsub
    _ ≤ ∑ x ∈ F, volume (ball x 1) := measure_biUnion_finset_le _ _
    _ = _ := by simp [Measure.addHaar_ball_center, F]

open Filter

/-- A strict density lower bound forces many centers in arbitrarily large balls. -/
theorem frequently_many_centers {C : Set E} (hC : IsSpherePacking 4 C) {b : ℝ}
    (hb : b < upperDensity 4 C) :
    ∃ᶠ R : ℝ in atTop, b * R ^ 4 < ((finite_centers hC (R+1)).toFinset.card : ℝ) := by
  let V := (volume (ball (0 : E) 1)).toReal
  have hV : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne
  unfold upperDensity at hb
  have hfreq := frequently_lt_of_lt_limsup (h := hb) (hu :=
    (Filter.isBoundedUnder_of ⟨0, fun R => div_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg⟩).isCoboundedUnder_le)
  apply (hfreq.and_eventually (eventually_gt_atTop 0)).mono
  rintro R ⟨h, hR⟩
  have hden : (volume (ball (0 : E) R)).toReal = R^4 * V := by
    rw [Measure.addHaar_ball_of_pos volume 0 hR, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [hden, lt_div_iff₀ (mul_pos (pow_pos hR 4) hV)] at h
  have hu := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) measure_ball_lt_top.ne)
    (covered_volume_le hC R)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hu
  apply (mul_lt_mul_iff_left₀ hV).mp
  calc b * R ^ 4 * V = b * (R ^ 4 * V) := mul_assoc _ _ _
       _ < _ := h
       _ ≤ _ := hu

end PackingFiniteSample

open MeasureTheory
open scoped ENNReal

namespace PackingSample

/-- Summing window measures counts every point with its multiplicity. -/
lemma sum_volume_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (F : Finset ι) (W : ι → Set α) (B : Set α) (hB : MeasurableSet B)
    (hm : ∀ i ∈ F, MeasurableSet (W i)) (hs : ∀ i ∈ F, W i ⊆ B)
    (M : ℝ≥0∞) (hb : ∀ x ∈ B, (∑ i ∈ F, (W i).indicator (1 : α → ℝ≥0∞) x) ≤ M) :
    ∑ i ∈ F, μ (W i) ≤ M * μ B := by
  classical
  calc
    ∑ i ∈ F, μ (W i) = ∑ i ∈ F, ∫⁻ x, (W i).indicator (1 : α → ℝ≥0∞) x ∂μ := by
      exact Finset.sum_congr rfl fun i hi => (lintegral_indicator_one (hm i hi)).symm
    _ = ∫⁻ x, ∑ i ∈ F, (W i).indicator (1 : α → ℝ≥0∞) x ∂μ :=
      (lintegral_finsetSum F fun i hi => measurable_one.indicator (hm i hi)).symm
    _ ≤ ∫⁻ x, B.indicator (fun _ => M) x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ B
      · simpa [hx] using hb x hx
      · rw [Set.indicator_of_notMem hx]
        exact le_of_eq (Finset.sum_eq_zero fun i hi =>
          Set.indicator_of_notMem (fun hw => hx (hs i hi hw)) _)
    _ = M * μ B := lintegral_indicator_const hB M

/-- Some point lies in at least the average number of windows. -/
lemma exists_dense_window {α ι : Type*} [MeasurableSpace α] [Nonempty α]
    (μ : Measure α) (F : Finset ι) (W : ι → Set α) (B : Set α)
    (hB : MeasurableSet B) (hm : ∀ i ∈ F, MeasurableSet (W i))
    (hs : ∀ i ∈ F, W i ⊆ B) :
    ∃ (x : α) (G : Finset ι), G ⊆ F ∧ (∀ i ∈ G, x ∈ W i) ∧
      ∑ i ∈ F, μ (W i) ≤ (G.card : ℝ≥0∞) * μ B := by
  classical
  let g (x : α) := F.filter fun i => x ∈ W i
  have hf : (Set.range g).Finite := F.powerset.finite_toSet.subset (by
    rintro _ ⟨x, rfl⟩
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _))
  obtain ⟨G, ⟨x, rfl⟩, hmax⟩ :=
    Set.exists_max_image (Set.range g) Finset.card hf (Set.range_nonempty _)
  refine ⟨x, g x, Finset.filter_subset _ _, fun i hi => (Finset.mem_filter.mp hi).2, ?_⟩
  apply sum_volume_le μ F W B hB hm hs
  intro y _
  have bound := hmax (g y) ⟨y, rfl⟩
  simpa [Set.indicator, Finset.sum_boole, g] using
    (show ((g y).card : ℝ≥0∞) ≤ (g x).card by exact_mod_cast bound)

end PackingSample

namespace PackingSample

abbrev E := EuclideanSpace ℝ (Fin 4)

/-- Possible lower corners of a cube of side L containing x. -/
def corners (x : E) (L : ℝ) : Set E :=
  WithLp.ofLp ⁻¹' Set.Icc (fun i => x i - L) (WithLp.ofLp x)

lemma corners_measurable (x : E) (L : ℝ) : MeasurableSet (corners x L) :=
  (PiLp.volume_preserving_ofLp (Fin 4)).measurable measurableSet_Icc

lemma corners_volume (x : E) (L : ℝ) :
    volume (corners x L) = (ENNReal.ofReal L)^4 := by
  unfold corners
  rw [(PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi]
  simp

lemma corners_bounded {x y : E} {L R : ℝ} (hL : 0 ≤ L)
    (hx : x ∈ Metric.closedBall 0 R) (hy : y ∈ corners x L) :
    y ∈ Metric.closedBall 0 (R+2*L) := by
  have hc : ∀ i, (y-x) i ^ 2 ≤ L^2 := by
    intro i
    have ha := hy.1 i
    have hb := hy.2 i
    change x i - L ≤ y i at ha
    change y i ≤ x i at hb
    change (y i-x i)^2 ≤ L^2
    exact sq_le_sq' (by linarith) (by linarith)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc i)
  rw [← EuclideanSpace.real_norm_sq_eq] at hsum
  simp at hsum
  have hd : ‖y-x‖ ≤ 2*L := by nlinarith [norm_nonneg (y-x)]
  have hx' : ‖x‖ ≤ R := by simpa using hx
  simpa using (show ‖y‖ ≤ R+2*L by
    have := norm_add_le (y-x) x
    rw [sub_add_cancel] at this
    linarith)

end PackingSample

open Filter
open scoped Topology

namespace PackingSample

lemma fourth_ratio (c : ℝ) :
    Tendsto (fun r : ℝ => (r / (r + c)) ^ 4) atTop (𝓝 1) := by
  have ht : Tendsto (fun r : ℝ => r + c) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have h := (tendsto_const_nhds (x := c)).div_atTop ht
  have hs := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  have hr : Tendsto (fun r : ℝ => r / (r+c)) atTop (𝓝 1) := by
    refine (by simpa using hs : Tendsto (fun r : ℝ => 1 - c / (r+c)) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_gt_atTop (-c)] with r h
    field_simp [show r+c ≠ 0 by linarith]
    ring
  simpa using hr.pow 4

lemma choose_windows {d e : ℝ} (h : d < e) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ R : ℝ in atTop,
      d < e * (L / (L+2))^4 * (R / (R+(1+2*L)))^4 := by
  have ht := (fourth_ratio 2).const_mul e
  have hev := (by simpa using ht : Tendsto (fun L : ℝ => e*(L/(L+2))^4) atTop (𝓝 e)).eventually (lt_mem_nhds h)
  obtain ⟨L,hL,hval⟩ := ((eventually_gt_atTop (0 : ℝ)).and hev).exists
  refine ⟨L,hL, ?_⟩
  have hf := (fourth_ratio (1+2*L)).const_mul (e*(L/(L+2))^4)
  exact (by simpa using hf : Tendsto _ atTop (𝓝 (e*(L/(L+2))^4))).eventually (lt_mem_nhds hval)

end PackingSample

namespace PackingSample
open Filter MeasureTheory Metric OMA.S_oeis_a222068

lemma window_sample (S : Finset E) {r L : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hs : ∀ x ∈ S, x ∈ closedBall 0 r) :
    ∃ (y : E) (G : Finset E), G ⊆ S ∧ (∀ x ∈ G, y ∈ corners x L) ∧
      (S.card : ℝ)*L^4 ≤ (G.card : ℝ)*(r+2*L)^4*(Real.pi^2/2) := by
  obtain ⟨y,G,hG,hy,hv⟩ := exists_dense_window volume S (fun x => corners x L)
    (closedBall 0 (r+2*L)) measurableSet_closedBall (fun i _ => corners_measurable i L)
    (fun i hi y hy => corners_bounded hL.le (hs i hi) hy)
  refine ⟨y,G,hG,hy,?_⟩
  simp only [corners_volume, Finset.sum_const, nsmul_eq_mul] at hv
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) measure_closedBall_lt_top.ne) hv
  rw [Measure.addHaar_closedBall_eq_addHaar_ball, Measure.addHaar_ball_of_pos volume 0
    (show 0 < r+2*L by linarith), finrank_euclideanSpace_fin] at h
  have hv1 : (volume (ball (0 : E) 1)).toReal = Real.pi^2/2 := by
    rw [InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp)]
    simp [Nat.factorial]
    positivity
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL.le, ENNReal.toReal_ofReal
    (show 0 ≤ (r+2*L)^4 by positivity), hv1, mul_assoc] using h

theorem finite_sample (C : Set E) (hp : IsSpherePacking 4 C) (d : ℝ) (_hd : 0 < d)
    (hdc : d < upperDensity 4 C) :
    ∃ (L : ℝ) (F : Finset E), 0 ≤ L ∧ IsSpherePacking 4 (F : Set E) ∧
      (∀ x ∈ F, ∀ i, 0 ≤ x i ∧ x i ≤ L) ∧
      d * (L+2)^4 < (F.card : ℝ)*(Real.pi^2/2) := by
  classical
  obtain ⟨e,hde,he⟩ := exists_between hdc
  obtain ⟨L,hL,hwin⟩ := choose_windows hde
  obtain ⟨R,hN,hR,hratio⟩ := ((PackingFiniteSample.frequently_many_centers hp he).and_eventually
    ((eventually_gt_atTop (0 : ℝ)).and hwin)).exists
  let S := (PackingFiniteSample.finite_centers hp (R+1)).toFinset
  obtain ⟨y,G,hGS,hy,hvol⟩ := window_sample S (by linarith : 0 < R+1) hL
    (fun x hx => ((Set.Finite.mem_toFinset _).mp hx).2)
  let F := G.image (fun x => x-y)
  refine ⟨L,F,hL.le,?_,?_,?_⟩
  · intro a ha b hb hn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hb
    rw [dist_sub_right]
    exact hp x ((Set.Finite.mem_toFinset _).mp (hGS hx)).1 z
      ((Set.Finite.mem_toFinset _).mp (hGS hz)).1 (fun h => hn (h ▸ rfl))
  · intro a ha i
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨h1,h2⟩ := hy x hx
    have hu := h1 i
    have hl := h2 i
    change x i - L ≤ y i at hu
    change y i ≤ x i at hl
    change 0 ≤ x i-y i ∧ x i-y i ≤ L
    constructor <;> linarith
  · have hc : F.card = G.card := Finset.card_image_of_injective _ (sub_left_injective (b := y))
    rw [hc]
    change e*R^4 < (S.card : ℝ) at hN
    let A := R+1+2*L
    have hA : 0 < A := by dsimp [A]; positivity
    have heq : R+(1+2*L) = A := by dsimp [A]; ring
    rw [heq, div_pow, div_pow] at hratio
    have hL2 : 0 < L+2 := by positivity
    field_simp [hA.ne',hL2.ne'] at hratio
    have hmid := mul_lt_mul_of_pos_right hN (pow_pos hL 4)
    apply lt_of_mul_lt_mul_right (a := A^4)
    calc
      d*(L+2)^4*A^4 < e*L^4*R^4 := by linarith only [hratio]
      _ < (S.card : ℝ)*L^4 := by linarith only [hmid]
      _ ≤ (G.card : ℝ)*(Real.pi^2/2)*A^4 := by dsimp [A]; linarith only [hvol]
    positivity

end PackingSample

theorem OMA.solution : OMA.R_oeis_a222068_R1.H2 := PackingSample.finite_sample
