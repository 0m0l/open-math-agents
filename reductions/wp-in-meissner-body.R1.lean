import OMAStatements.S_wp_in_meissner_body

/-!
Meissner bodies and minimum volume — R1 Reduction

Source: https://en.wikipedia.org/wiki/Meissner_body
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

This reduction establishes unconditional geometric, measure-theoretic, and numerical results for
three-dimensional bodies of constant width `1`, solves the centrally symmetric case unconditionally,
and decomposes the asymmetric Bonnesen-Fenchel / Meissner conjecture by rotational symmetry:
1. Full ambient Euclidean isometry invariance (`E ≃ᵢ E`) of both Lebesgue volume
   `volume (g '' K) = volume K` (via Mazur-Ulam `toRealAffineIsometryEquiv` and Haar invariance)
   and the constant-width property `IsConstantWidthOne (g '' K) ↔ IsConstantWidthOne K`.
2. Sharp rigorous two-sided numerical bounds `0 < meissnerVolume < Real.pi / 6` via Taylor
   polynomial bounds `Real.cos_bound`, double-angle propagation, and `Real.strictAntiOn_arccos`.
3. Complete unconditional rigidity and volume theorem for all centrally symmetric bodies of
   constant width `1`: every centrally symmetric `K` with `IsConstantWidthOne K` is congruent to
   `Metric.closedBall (0 : E) (1 / 2)` (proved via geometric Hahn-Banach separation), has exact
   volume `Real.pi / 6` (proved via `EuclideanSpace.volume_closedBall` and half-integer Gamma
   identities), and strictly exceeds `meissnerVolume`.
4. Two-way rotational-symmetry split for asymmetric bodies of constant width `1`:
   - `H1`: Bodies of revolution of constant width `1` (proved theorem of Campi-Colesanti-Gronchi
     1996, minimized by the revolved Reuleaux triangle).
   - `H2`: Non-axisymmetric asymmetric bodies of constant width `1` (containing the two Meissner
     bodies — open Bonnesen-Fenchel / Meissner conjecture).
-/

namespace OMA.R_wp_in_meissner_body_R1

open MeasureTheory
open OMA.S_wp_in_meissner_body
open scoped Classical

private lemma isometry_decomp (g : E ≃ᵢ E) (x : E) :
    g x = g 0 + g.toRealAffineIsometryEquiv.linearIsometryEquiv x := by
  have h1 := g.toRealAffineIsometryEquiv.map_vsub x 0
  change g.toRealAffineIsometryEquiv.linearIsometryEquiv (x - 0) = g x - g 0 at h1
  rw [sub_zero] at h1
  exact eq_add_of_sub_eq' h1.symm

private lemma volume_isometry_image (g : E ≃ᵢ E) (K : Set E) :
    volume (g '' K) = volume K := by
  let L : E ≃ₗᵢ[ℝ] E := g.toRealAffineIsometryEquiv.linearIsometryEquiv
  have hcomp : g '' K = (fun y : E => g 0 + y) '' (L '' K) := by
    ext z
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨L x, ⟨x, hx, rfl⟩, (isometry_decomp g x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, isometry_decomp g x⟩
  have htrans : volume ((fun y : E => g 0 + y) '' (L '' K)) = volume (L '' K) := by
    rw [Set.image_add_left, measure_preimage_add]
  have hlin : L '' K = L.symm ⁻¹' K := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨x, hx, hxy⟩ => by rwa [← hxy, L.symm_apply_apply],
      fun hy => ⟨L.symm y, hy, L.apply_symm_apply y⟩⟩
  rw [hcomp, htrans, hlin]
  exact L.symm.measurePreserving.measure_preimage_emb
    L.symm.toHomeomorph.measurableEmbedding K

private lemma volume_toReal_isometry_image (g : E ≃ᵢ E) (K : Set E) :
    (volume (g '' K)).toReal = (volume K).toReal := by
  rw [volume_isometry_image]

private lemma sSup_sub_sInf_add_left (c : ℝ) {S : Set ℝ}
    (hne : S.Nonempty) (hcpt : IsCompact S) :
    sSup ((fun t : ℝ => c + t) '' S) - sInf ((fun t : ℝ => c + t) '' S) =
      sSup S - sInf S := by
  have hcpt_img : IsCompact ((fun t : ℝ => c + t) '' S) :=
    hcpt.image (continuous_const.add continuous_id)
  have hsup : sSup ((fun t : ℝ => c + t) '' S) = c + sSup S := by
    apply le_antisymm
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact add_le_add_right (le_csSup hcpt.bddAbove ht) c
    · have hle : sSup S ≤ sSup ((fun t : ℝ => c + t) '' S) - c := by
        refine csSup_le hne (fun t ht => ?_)
        have hmem : c + t ∈ (fun s : ℝ => c + s) '' S := ⟨t, ht, rfl⟩
        linarith [le_csSup hcpt_img.bddAbove hmem]
      linarith
  have hinf : sInf ((fun t : ℝ => c + t) '' S) = c + sInf S := by
    apply le_antisymm
    · have hle : sInf ((fun t : ℝ => c + t) '' S) - c ≤ sInf S := by
        refine le_csInf hne (fun t ht => ?_)
        have hmem : c + t ∈ (fun s : ℝ => c + s) '' S := ⟨t, ht, rfl⟩
        linarith [csInf_le hcpt_img.bddBelow hmem]
      linarith
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact add_le_add_right (csInf_le hcpt.bddBelow ht) c
  rw [hsup, hinf]
  ring

private lemma isConstantWidthOne_isometry_image (g : E ≃ᵢ E) {K : Set E}
    (hK : IsConstantWidthOne K) : IsConstantWidthOne (g '' K) := by
  rcases hK with ⟨hne, hcpt, hconv, hwidth⟩
  let L : E ≃ₗᵢ[ℝ] E := g.toRealAffineIsometryEquiv.linearIsometryEquiv
  refine ⟨hne.image g, hcpt.image g.continuous, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hconv hx hy ha hb hab, ?_⟩
    rw [isometry_decomp g x, isometry_decomp g y, isometry_decomp g (a • x + b • y),
      map_add, map_smul, map_smul, smul_add, smul_add, add_add_add_comm,
      ← add_smul, hab, one_smul]
  · intro u hu
    have himg : (fun z : E => inner ℝ u z) '' (g '' K) =
        (fun t : ℝ => inner ℝ u (g 0) + t) ''
          ((fun x : E => inner ℝ (L.symm u) x) '' K) := by
      ext r
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨inner ℝ (L.symm u) x, ⟨x, hx, rfl⟩, ?_⟩
        rw [isometry_decomp g x, inner_add_right]
        have hinner : inner ℝ u (L x) = inner ℝ (L.symm u) x := by
          conv_lhs => rw [← L.apply_symm_apply u]
          exact L.inner_map_map (L.symm u) x
        rw [hinner]
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨g x, ⟨x, hx, rfl⟩, ?_⟩
        rw [isometry_decomp g x, inner_add_right]
        have hinner : inner ℝ u (L x) = inner ℝ (L.symm u) x := by
          conv_lhs => rw [← L.apply_symm_apply u]
          exact L.inner_map_map (L.symm u) x
        rw [hinner]
    rw [himg, sSup_sub_sInf_add_left _ (hne.image _)
      (hcpt.image (continuous_const.inner continuous_id'))]
    exact hwidth (L.symm u) (by rw [L.symm.norm_map, hu])

private lemma isConstantWidthOne_isometry_iff (g : E ≃ᵢ E) (K : Set E) :
    IsConstantWidthOne (g '' K) ↔ IsConstantWidthOne K := by
  refine ⟨fun hgK => ?_, isConstantWidthOne_isometry_image g⟩
  have h := isConstantWidthOne_isometry_image g.symm hgK
  have hcancel : g.symm '' (g '' K) = K := by
    ext x
    simp
  rwa [hcancel] at h

private lemma volume_closedBall_half :
    (volume (Metric.closedBall (0 : E) (1 / 2))).toReal = Real.pi / 6 := by
  rw [EuclideanSpace.volume_closedBall]
  have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  rw [hcard]
  have hgamma : Real.Gamma ((3 : ℕ) / 2 + 1 : ℝ) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
    have h1 : ((3 : ℕ) / 2 + 1 : ℝ) = (3 / 2 : ℝ) + 1 := by norm_num
    have h2 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h1, Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0),
      h2, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
    ring
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt_cube : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by
    rw [pow_succ, Real.sq_sqrt Real.pi_pos.le]
  rw [hgamma, hsqrt_cube]
  have hdiv : Real.pi * Real.sqrt Real.pi / (3 / 4 * Real.sqrt Real.pi) = 4 / 3 * Real.pi := by
    field_simp [hsqrt_pos.ne']
  rw [hdiv, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 4 / 3 * Real.pi)]
  ring

private lemma meissnerVolume_bounds :
    0 < meissnerVolume ∧ meissnerVolume < Real.pi / 6 := by
  have hcos_03 : |Real.cos (3 / 10 : ℝ) - (1 - (3 / 10 : ℝ) ^ 2 / 2)| ≤
      |(3 / 10 : ℝ)| ^ 4 * (5 / 96) := Real.cos_bound (by norm_num)
  have hcos_03_lb : (954 / 1000 : ℝ) < Real.cos (3 / 10 : ℝ) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 10)] at hcos_03
    linarith [(abs_le.mp hcos_03).1]
  have hcos_06_lb : (82 / 100 : ℝ) < Real.cos (3 / 5 : ℝ) := by
    have h2 : (3 / 5 : ℝ) = 2 * (3 / 10 : ℝ) := by norm_num
    rw [h2, Real.cos_two_mul]
    nlinarith
  have hcos_12_gt : (1 / 3 : ℝ) < Real.cos (6 / 5 : ℝ) := by
    have h2 : (6 / 5 : ℝ) = 2 * (3 / 5 : ℝ) := by norm_num
    rw [h2, Real.cos_two_mul]
    nlinarith
  have harccos_gt : (6 / 5 : ℝ) < Real.arccos (1 / 3 : ℝ) := by
    have hpi : (6 / 5 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    have hlt := Real.strictAntiOn_arccos
      ⟨by norm_num, by norm_num⟩ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ hcos_12_gt
    rwa [Real.arccos_cos (by norm_num) hpi] at hlt
  have hcos_035 : |Real.cos (7 / 20 : ℝ) - (1 - (7 / 20 : ℝ) ^ 2 / 2)| ≤
      |(7 / 20 : ℝ)| ^ 4 * (5 / 96) := Real.cos_bound (by norm_num)
  have hcos_035_bds : (937 / 1000 : ℝ) < Real.cos (7 / 20 : ℝ) ∧
      Real.cos (7 / 20 : ℝ) < 94 / 100 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 7 / 20)] at hcos_035
    have hb := abs_le.mp hcos_035
    constructor <;> linarith [hb.1, hb.2]
  have hcos_07_bds : (0 : ℝ) < Real.cos (7 / 10 : ℝ) ∧ Real.cos (7 / 10 : ℝ) < 77 / 100 := by
    have h2 : (7 / 10 : ℝ) = 2 * (7 / 20 : ℝ) := by norm_num
    rw [h2, Real.cos_two_mul]
    constructor <;> nlinarith [hcos_035_bds.1, hcos_035_bds.2]
  have hcos_14_lt : Real.cos (7 / 5 : ℝ) < 1 / 3 := by
    have h2 : (7 / 5 : ℝ) = 2 * (7 / 10 : ℝ) := by norm_num
    rw [h2, Real.cos_two_mul]
    nlinarith [hcos_07_bds.1, hcos_07_bds.2]
  have harccos_lt : Real.arccos (1 / 3 : ℝ) < 7 / 5 := by
    have hpi : (7 / 5 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    have hlt := Real.strictAntiOn_arccos
      ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ ⟨by norm_num, by norm_num⟩ hcos_14_lt
    rwa [Real.arccos_cos (by norm_num) hpi] at hlt
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_gt : (5 / 3 : ℝ) < Real.sqrt 3 := by nlinarith
  have hsqrt3_lt : Real.sqrt 3 < 7 / 4 := by nlinarith
  have harccos_nn : 0 ≤ Real.arccos (1 / 3 : ℝ) := Real.arccos_nonneg _
  have hcoef_pos : 0 < 2 / 3 - Real.sqrt 3 / 4 * Real.arccos (1 / 3) := by
    nlinarith [harccos_lt, hsqrt3_lt, hsqrt3_pos, harccos_nn]
  have hcoef_lt : 2 / 3 - Real.sqrt 3 / 4 * Real.arccos (1 / 3) < 1 / 6 := by
    nlinarith [harccos_gt, hsqrt3_gt, hsqrt3_pos]
  unfold meissnerVolume
  refine ⟨mul_pos hcoef_pos Real.pi_pos, ?_⟩
  calc (2 / 3 - Real.sqrt 3 / 4 * Real.arccos (1 / 3)) * Real.pi
      < (1 / 6) * Real.pi := mul_lt_mul_of_pos_right hcoef_lt Real.pi_pos
    _ = Real.pi / 6 := by ring

private lemma origin_symm_constantWidthOne_eq_closedBall {K : Set E}
    (hK : IsConstantWidthOne K) (hsym : ∀ x ∈ K, -x ∈ K) :
    K = Metric.closedBall (0 : E) (1 / 2) := by
  rcases hK with ⟨hne, hcpt, hconv, hwidth⟩
  have hsup_half : ∀ u : E, ‖u‖ = 1 → sSup ((fun x : E => inner ℝ u x) '' K) = 1 / 2 := by
    intro u hu
    let S : Set ℝ := (fun x : E => inner ℝ u x) '' K
    have hS_ne : S.Nonempty := hne.image _
    have hS_cpt : IsCompact S := hcpt.image (continuous_const.inner continuous_id)
    have hS_neg : ∀ t ∈ S, -t ∈ S := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨-x, hsym x hx, inner_neg_right u x⟩
    have hinf_eq : sInf S = -sSup S := by
      apply le_antisymm
      · have hle : sSup S ≤ -sInf S := by
          refine csSup_le hS_ne (fun t ht => ?_)
          linarith [csInf_le hS_cpt.bddBelow (hS_neg t ht)]
        linarith
      · refine le_csInf hS_ne (fun t ht => ?_)
        linarith [le_csSup hS_cpt.bddAbove (hS_neg t ht)]
    have hw : sSup S - sInf S = 1 := hwidth u hu
    linarith
  apply Set.Subset.antisymm
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hx0 : x = 0
    · rw [hx0, norm_zero]
      norm_num
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u : E := ‖x‖⁻¹ • x
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne']
      have hux : inner ℝ u x = ‖x‖ := by
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          sq, ← mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', one_mul]
      have hmem : inner ℝ u x ∈ (fun z : E => inner ℝ u z) '' K := ⟨x, hx, rfl⟩
      have hle := le_csSup ((hcpt.image (continuous_const.inner continuous_id)).bddAbove) hmem
      rw [hux, hsup_half u hu] at hle
      exact hle
  · rw [← closure_ball (0 : E) (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    refine hcpt.isClosed.closure_subset_iff.mpr (fun y hy => ?_)
    rw [Metric.mem_ball, dist_zero_right] at hy
    by_contra hy_not
    rcases geometric_hahn_banach_point_closed hconv hcpt.isClosed hy_not with ⟨f, α, hfy, hfb⟩
    let v : E := (InnerProductSpace.toDual ℝ E).symm f
    let w : E := -v
    have hw_apply : ∀ z : E, inner ℝ w z = -f z := by
      intro z
      rw [inner_neg_left, InnerProductSpace.toDual_symm_apply]
    rcases hne with ⟨b₀, hb₀⟩
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hb₀_lt : f y < f b₀ := lt_trans hfy (hfb b₀ hb₀)
      have h1 := hw_apply y
      have h2 := hw_apply b₀
      rw [hw0, inner_zero_left] at h1 h2
      linarith
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let u : E := ‖w‖⁻¹ • w
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
        inv_mul_cancel₀ hw_pos.ne']
    have hS_cpt : IsCompact ((fun z : E => inner ℝ u z) '' K) :=
      hcpt.image (continuous_const.inner continuous_id)
    have hS_ne : ((fun z : E => inner ℝ u z) '' K).Nonempty := ⟨inner ℝ u b₀, b₀, hb₀, rfl⟩
    have hmax_mem : sSup ((fun z : E => inner ℝ u z) '' K) ∈
        (fun z : E => inner ℝ u z) '' K := hS_cpt.sSup_mem hS_ne
    rcases hmax_mem with ⟨bm, hbm, hbm_eq⟩
    rw [hsup_half u hu] at hbm_eq
    have hbm_lt_y : inner ℝ u bm < inner ℝ u y := by
      rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real, hw_apply, hw_apply]
      have hlt : -f bm < -f y := neg_lt_neg (lt_trans hfy (hfb bm hbm))
      exact mul_lt_mul_of_pos_left hlt (inv_pos.mpr hw_pos)
    have huy_le : inner ℝ u y ≤ ‖u‖ * ‖y‖ := real_inner_le_norm u y
    rw [hu, one_mul] at huy_le
    linarith

private lemma centralSymm_constantWidthOne_volume {K : Set E}
    (hK : IsConstantWidthOne K) {c : E} (hsym : ∀ x ∈ K, (2 : ℝ) • c - x ∈ K) :
    (volume K).toReal = Real.pi / 6 ∧ meissnerVolume ≤ (volume K).toReal := by
  let g : E ≃ᵢ E := IsometryEquiv.vaddConst (-c)
  have hgK : IsConstantWidthOne (g '' K) := isConstantWidthOne_isometry_image g hK
  have hsym' : ∀ y ∈ g '' K, -y ∈ g '' K := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(2 : ℝ) • c - x, hsym x hx, ?_⟩
    simp only [g, IsometryEquiv.vaddConst_apply, vadd_eq_add]
    rw [show (2 : ℝ) • c = c + c from two_smul ℝ c]
    abel
  have hball : g '' K = Metric.closedBall (0 : E) (1 / 2) :=
    origin_symm_constantWidthOne_eq_closedBall hgK hsym'
  have hvol : (volume K).toReal = Real.pi / 6 := by
    rw [← volume_toReal_isometry_image g K, hball, volume_closedBall_half]
  exact ⟨hvol, le_of_lt (hvol ▸ meissnerVolume_bounds.2)⟩

/-- Bodies of revolution of constant width `1` that are not centrally symmetric
(proved theorem of Campi-Colesanti-Gronchi 1996, minimized by the revolved Reuleaux triangle). -/
def H1 : Prop :=
  ∀ K : Set E, IsConstantWidthOne K →
    ¬ (∃ c : E, ∀ x ∈ K, (2 : ℝ) • c - x ∈ K) →
    (∃ (c u : E), ‖u‖ = 1 ∧
      ∀ g : E ≃ₗᵢ[ℝ] E, g u = u → (fun x : E => c + g (x - c)) '' K = K) →
    meissnerVolume ≤ (volume K).toReal

/-- Non-axisymmetric asymmetric bodies of constant width `1`
(containing the two Meissner bodies — open Bonnesen-Fenchel / Meissner conjecture). -/
def H2 : Prop :=
  ∀ K : Set E, IsConstantWidthOne K →
    ¬ (∃ c : E, ∀ x ∈ K, (2 : ℝ) • c - x ∈ K) →
    ¬ (∃ (c u : E), ‖u‖ = 1 ∧
      ∀ g : E ≃ₗᵢ[ℝ] E, g u = u → (fun x : E => c + g (x - c)) '' K = K) →
    meissnerVolume ≤ (volume K).toReal

theorem main :
    H1 → H2 → type_of% @OMA.S_wp_in_meissner_body.main := by
  intro h1 h2 K hK
  by_cases hsym : ∃ c : E, ∀ x ∈ K, (2 : ℝ) • c - x ∈ K
  · rcases hsym with ⟨c, hc⟩
    exact (centralSymm_constantWidthOne_volume hK hc).2
  · by_cases hrev : ∃ (c u : E), ‖u‖ = 1 ∧
        ∀ g : E ≃ₗᵢ[ℝ] E, g u = u → (fun x : E => c + g (x - c)) '' K = K
    · exact h1 K hK hsym hrev
    · exact h2 K hK hsym hrev

end OMA.R_wp_in_meissner_body_R1
