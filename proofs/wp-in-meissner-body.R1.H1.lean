import OMAReductions.R_wp_in_meissner_body_R1

/-!
# Volume of a body of revolution of constant width one

After moving the axis to the vertical coordinate, consider the maxima of
`t*x + z` and `t*x - z` over the body. For nonnegative slopes these support
functions increase at rates bounded by one half, and their sum is
`sqrt (1 + t²)`. Comparing two slopes across the threshold `1 / sqrt 3`
gives the vertical chord profile of the revolved Reuleaux triangle as a
pointwise lower bound. Integrating that profile over horizontal annuli
gives the volume lower bound `π * (2/3 - π/6)`.
-/

open MeasureTheory
open OMA.S_wp_in_meissner_body
namespace OMA.MeissnerCoord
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


theorem normalize {K : Set E} (hK : IsConstantWidthOne K) {c u : E} (hu : ‖u‖ = 1)
    (hrot : ∀ g : E ≃ₗᵢ[ℝ] E, g u = u → (fun x : E => c + g (x - c)) '' K = K) :
    ∃ J : Set E, IsConstantWidthOne J ∧ volume J = volume K ∧
      (∀ {p q : E}, p ∈ J → p 2 = q 2 → ‖p‖ = ‖q‖ → q ∈ J) := by
  let e : E := EuclideanSpace.single 2 1
  have he : ‖e‖ = 1 := by simp [e]
  let L : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (u - e))ᗮ.reflection
  have hLu : L u = e := Submodule.reflection_sub (hu.trans he.symm)
  let F : E ≃ᵢ E := (IsometryEquiv.vaddConst (-c)).trans L.toIsometryEquiv
  have hF (x : E) : F x = L (x - c) := by simp [F, sub_eq_add_neg]
  refine ⟨F '' K, isConstantWidthOne_isometry_image F hK, volume_isometry_image F K, ?_⟩
  intro p q hp hz hn
  obtain ⟨x, hx, hxp⟩ := hp
  let G : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (p-q))ᗮ.reflection
  have hGp : G p = q := Submodule.reflection_sub hn
  have hGe : G e = e := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp [e, EuclideanSpace.inner_single_left, hz, PiLp.sub_apply]
  let g := (L.trans G).trans L.symm
  have hgu : g u = u := by
    change L.symm (G (L u)) = u
    rw [hLu, hGe, ← hLu, L.symm_apply_apply]
  have hx' : c + g (x-c) ∈ K := hrot g hgu ▸ Set.mem_image_of_mem _ hx
  refine ⟨_, hx', ?_⟩
  rw [hF]
  have hxc : L (x-c) = p := (hF x).symm.trans hxp
  rw [add_sub_cancel_left]
  simp [g, hxc, hGp]

end OMA.MeissnerCoord

open OMA.S_wp_in_meissner_body
open scoped InnerProductSpace

namespace OMA.MeissnerGeometry

theorem projection_sub_le {K : Set E} (hK : IsConstantWidthOne K)
    {u : E} (hu : ‖u‖ = 1) {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    ⟪u, x - y⟫_ℝ ≤ 1 := by
  rcases hK with ⟨hne, hc, _, hw⟩
  have hcomp := hc.image (continuous_const.inner continuous_id' :
    Continuous (fun z : E => ⟪u,z⟫_ℝ))
  have hmax := le_csSup hcomp.bddAbove (Set.mem_image_of_mem _ hx)
  have hmin := csInf_le hcomp.bddBelow (Set.mem_image_of_mem _ hy)
  change ⟪u, x⟫_ℝ ≤ _ at hmax
  change _ ≤ ⟪u, y⟫_ℝ at hmin
  rw [inner_sub_right]
  linarith [hw u hu]

theorem norm_sub_le_one {K : Set E} (hK : IsConstantWidthOne K)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) : ‖x-y‖ ≤ 1 := by
  by_cases hz : x-y = 0
  · simp [hz]
  have hn := norm_pos_iff.mpr hz
  have hu : ‖‖x-y‖⁻¹ • (x-y)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have h := projection_sub_le hK hu hx hy
  rwa [real_inner_smul_left, real_inner_self_eq_norm_mul_norm, ← mul_assoc,
    inv_mul_cancel₀ hn.ne', one_mul] at h

theorem directional_chord {K : Set E} (hK : IsConstantWidthOne K)
    {u : E} (hu : ‖u‖ = 1) :
    ∃ p ∈ K, ∃ q ∈ K, p - q = u ∧
      (∀ x ∈ K, ⟪u,x⟫_ℝ ≤ ⟪u,p⟫_ℝ) ∧ (∀ x ∈ K, ⟪u,q⟫_ℝ ≤ ⟪u,x⟫_ℝ) := by
  have hKcopy := hK
  obtain ⟨hne, hc, _, hw⟩ := hKcopy
  have hcomp := hc.image (continuous_const.inner continuous_id' :
    Continuous (fun z : E => ⟪u,z⟫_ℝ))
  obtain ⟨p, hp, heq₁⟩ := hcomp.sSup_mem (hne.image _)
  obtain ⟨q, hq, heq₂⟩ := hcomp.sInf_mem (hne.image _)
  change ⟪u,p⟫_ℝ = _ at heq₁
  change ⟪u,q⟫_ℝ = _ at heq₂
  have hproj : ⟪u,p-q⟫_ℝ = 1 := by rw [inner_sub_right, heq₁, heq₂, hw u hu]
  have hd := norm_sub_le_one hK hp hq
  have heq : u - (p-q) = 0 := by
    apply norm_eq_zero.mp
    have he := norm_sub_sq_real u (p-q)
    rw [hu, hproj] at he
    nlinarith [norm_nonneg (p-q), norm_nonneg (u-(p-q)),
      mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 1 + ‖p-q‖ by positivity)]
  refine ⟨p, hp, q, hq, (sub_eq_zero.mp heq).symm, ?_, ?_⟩
  · intro x hx
    rw [heq₁]
    exact le_csSup hcomp.bddAbove (Set.mem_image_of_mem _ hx)
  · intro x hx
    rw [heq₂]
    exact csInf_le hcomp.bddBelow (Set.mem_image_of_mem _ hx)

def Radial (K : Set E) : Prop :=
  ∀ {p q : E}, p ∈ K → p 2 = q 2 → ‖p‖ = ‖q‖ → q ∈ K

theorem flip_mem {K : Set E} (hrad : Radial K) {p : E} (hp : p ∈ K) :
    (!₂[-p 0, p 1, p 2] : E) ∈ K := by
  apply hrad (q := !₂[-p 0,p 1,p 2]) hp rfl
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

theorem coord_le_half {K : Set E} (hK : IsConstantWidthOne K) (hrad : Radial K)
    {p : E} (hp : p ∈ K) : p 0 ≤ 1 / 2 := by
  let e : E := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hi := projection_sub_le hK he hp (flip_mem hrad hp)
  simp [e, EuclideanSpace.inner_single_left] at hi
  linarith

theorem exists_coord_half {K : Set E} (hK : IsConstantWidthOne K) (hrad : Radial K) :
    ∃ p ∈ K, p 0 = 1 / 2 := by
  let e : E := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨p, hp, q, hq, heq, _, _⟩ := directional_chord hK he
  have h1 := coord_le_half hK hrad hp
  have h2 := coord_le_half hK hrad (flip_mem hrad hq)
  change -(q 0) ≤ 1 / 2 at h2
  have h3 := congrArg (fun v : E => v 0) heq
  change p 0 - q 0 = e 0 at h3
  simp [e] at h3
  exact ⟨p, hp, by linarith⟩

noncomputable def support (K : Set E) (a t : ℝ) : ℝ :=
  sSup ((fun p : E => t * p 0 + a * p 2) '' K)

private theorem compact_scores {K : Set E} (hK : IsConstantWidthOne K) (a t : ℝ) :
    IsCompact ((fun p : E => t * p 0 + a * p 2) '' K) :=
  hK.2.1.image ((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).add
    (continuous_const.mul (PiLp.continuous_apply 2 _ 2)))

theorem le_support {K : Set E} (hK : IsConstantWidthOne K) (a t : ℝ)
    {p : E} (hp : p ∈ K) : t * p 0 + a * p 2 ≤ support K a t :=
  le_csSup (compact_scores hK a t).bddAbove (Set.mem_image_of_mem _ hp)

theorem exists_support {K : Set E} (hK : IsConstantWidthOne K) (a t : ℝ) :
    ∃ p ∈ K, t * p 0 + a * p 2 = support K a t :=
  (compact_scores hK a t).sSup_mem (hK.1.image _)

theorem support_mono {K : Set E} (hK : IsConstantWidthOne K) (hrad : Radial K)
    (a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : support K a s ≤ support K a t := by
  obtain ⟨p, hp, heq⟩ := exists_support hK a s
  rw [← heq]
  by_cases hx : 0 ≤ p 0
  · have h := le_support hK a t hp
    nlinarith [mul_nonneg (sub_nonneg.mpr hst) hx]
  · have h := le_support hK a t (flip_mem hrad hp)
    change t * -(p 0) + a * p 2 ≤ _ at h
    nlinarith [mul_nonneg (show 0 ≤ s+t by linarith) (show 0 ≤ -p 0 by linarith)]

theorem support_slope {K : Set E} (hK : IsConstantWidthOne K) (hrad : Radial K)
    (a : ℝ) {s t : ℝ} (hst : s ≤ t) : support K a t - support K a s ≤ (t-s)/2 := by
  obtain ⟨p, hp, heq⟩ := exists_support hK a t
  rw [← heq]
  have h0 := le_support hK a s hp
  have h1 := coord_le_half hK hrad hp
  nlinarith [mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr h1)]

theorem support_sum {K : Set E} (hK : IsConstantWidthOne K) (hrad : Radial K)
    (t : ℝ) : support K 1 t + support K (-1) t = Real.sqrt (1 + t^2) := by
  let v : E := !₂[t,0,1]
  have hvsq : ‖v‖ ^ 2 = 1 + t^2 := by
    simp [v, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, add_comm]
  have hv : 0 < ‖v‖ := by nlinarith [norm_nonneg v, sq_nonneg t]
  have hnorm : ‖v‖ = Real.sqrt (1+t^2) := by
    rw [← hvsq, Real.sqrt_sq (norm_nonneg _)]
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hv.ne']
  have hv_eval (x : E) : ⟪v,x⟫_ℝ = t * x 0 + x 2 := by
    simp [v, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  have hrel (x : E) : ‖v‖ * ⟪u,x⟫_ℝ = t*x 0 + x 2 := by
    dsimp only [u]
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul, hv_eval]
  obtain ⟨p, hp, q, hq, he, hmax, hmin⟩ := directional_chord hK hu
  obtain ⟨P, hP, hPval⟩ := exists_support hK 1 t
  obtain ⟨Q, hQ, hQval⟩ := exists_support hK (-1) t
  have hA : support K 1 t = t*p 0 + p 2 := by
    have h1 := le_support hK 1 t hp
    have h2 := mul_le_mul_of_nonneg_left (hmax P hP) hv.le
    rw [hrel, hrel] at h2
    linarith
  have hB : support K (-1) t = -(t*q 0 + q 2) := by
    have h1 := le_support hK (-1) t (flip_mem hrad hq)
    change t * -(q 0) + -1 * q 2 ≤ _ at h1
    have h2 := mul_le_mul_of_nonneg_left (hmin _ (flip_mem hrad hQ)) hv.le
    rw [hrel, hrel] at h2
    change t * q 0 + q 2 ≤ t * -(Q 0) + Q 2 at h2
    linarith
  have huv : ⟪u,p⟫_ℝ - ⟪u,q⟫_ℝ = 1 := by
    rw [← inner_sub_right, he, real_inner_self_eq_norm_sq, hu]
    norm_num
  rw [hA, hB, ← hnorm, ← hrel, ← hrel]
  linear_combination ‖v‖ * huv


theorem flatten_mem {K : Set E} (hK : IsConstantWidthOne K) (hrad : Radial K)
    {p : E} (hp : p ∈ K) : (!₂[p 0,0,p 2] : E) ∈ K := by
  let q : E := !₂[p 0,-p 1,p 2]
  have hq : q ∈ K := by
    apply hrad (q := q) hp rfl
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [q, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hmid := hK.2.2.1 hp hq (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) + 1/2 = 1)
  convert hmid using 1
  ext i
  fin_cases i <;> simp [q] <;> ring

/-- Reflection and flattening realize the choice of the horizontal sign for any meridian test. -/
private theorem signed_flatten {K : Set E} (hK : IsConstantWidthOne K) (hrad : Radial K)
    (a : ℝ) {p : E} (hp : p ∈ K) :
    ∃ x : ℝ, (!₂[x,0,p 2] : E) ∈ K ∧ a*x = |a| * p 0 := by
  by_cases h : 0 ≤ a
  · exact ⟨p 0, flatten_mem hK hrad hp, by rw [abs_of_nonneg h]⟩
  · have hq := flip_mem hrad (flatten_mem hK hrad hp)
    exact ⟨-(p 0), hq, by rw [abs_of_neg (lt_of_not_ge h)]; ring⟩

theorem meridian_mem_of_support {K : Set E} (hK : IsConstantWidthOne K) (hrad : Radial K)
    {r z : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hA : ∀ t ≥ 0, t*r+z ≤ support K 1 t)
    (hB : ∀ t ≥ 0, t*r-z ≤ support K (-1) t) : (!₂[r,0,z] : E) ∈ K := by
  have htest (a b : ℝ) :
      ∃ x y : ℝ, (!₂[x,0,y] : E) ∈ K ∧ a*r+b*z ≤ a*x+b*y := by
    have hax : a*r ≤ |a| * r := mul_le_mul_of_nonneg_right (le_abs_self _) hr
    suffices h : ∃ p ∈ K, |a| * r+b*z ≤ |a| * p 0+b*p 2 by
      obtain ⟨p, hp, hle⟩ := h
      obtain ⟨x, hx, hxp⟩ := signed_flatten hK hrad a hp
      exact ⟨x,p 2,hx,by linarith⟩
    rcases lt_trichotomy 0 b with hb | hb | hb
    · let t := |a| / b
      have ht : 0 ≤ t := div_nonneg (abs_nonneg _) hb.le
      obtain ⟨p, hp, heq⟩ := exists_support hK 1 t
      have h1 := hA t ht
      rw [← heq, one_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hb.le
      have htb : b*t= |a| := by dsimp [t]; field_simp
      exact ⟨p,hp,by linear_combination (norm := (ring_nf; norm_num)) h2 - (r-p 0)*htb⟩
    · obtain ⟨p,hp,heq⟩ := exists_coord_half hK hrad
      subst b
      exact ⟨p,hp,by simpa [heq] using mul_le_mul_of_nonneg_left hr' (abs_nonneg a)⟩
    · let t := |a| / (-b)
      have ht : 0 ≤ t := div_nonneg (abs_nonneg _) (by linarith)
      obtain ⟨p, hp, heq⟩ := exists_support hK (-1) t
      have h1 := hB t ht
      rw [← heq, neg_one_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ -b by linarith)
      have htb : (-b)*t= |a| := by dsimp [t]; field_simp [hb.ne]
      exact ⟨p,hp,by linear_combination (norm := (ring_nf; norm_num)) h2 - (r-p 0)*htb⟩
  by_contra hout
  obtain ⟨f, α, hf, hbound⟩ := geometric_hahn_banach_point_closed hK.2.2.1 hK.2.1.isClosed hout
  let w : E := (InnerProductSpace.toDual ℝ E).symm f
  have heval (x y : ℝ) : f (!₂[x,0,y] : E) = w 0*x+w 2*y := by
    rw [← InnerProductSpace.toDual_symm_apply]
    change ⟪w, !₂[x,0,y]⟫_ℝ = _
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  obtain ⟨x,y,hmem,hle⟩ := htest (-(w 0)) (-(w 2))
  have hlt := hf.trans (hbound _ hmem)
  rw [heval, heval] at hlt
  linarith
end OMA.MeissnerGeometry

namespace MeissnerScalar

private theorem circle_support {r : ℝ} (hr : r ∈ Set.Icc 0 1) (t : ℝ) :
    Real.sqrt (1-r^2) + t*r ≤ Real.sqrt (1+t^2) := by
  have hs := Real.sq_sqrt (show 0 ≤ 1-r^2 by nlinarith [hr.1, hr.2, mul_nonneg hr.1 (sub_nonneg.mpr hr.2)])
  have ht := Real.sq_sqrt (show 0 ≤ 1+t^2 by positivity)
  have h : (Real.sqrt (1-r^2) + t*r)^2 + (t*Real.sqrt (1-r^2) - r)^2 = 1+t^2 := by
    linear_combination (1+t^2)*hs
  nlinarith [sq_nonneg (t*Real.sqrt (1-r^2) - r), Real.sqrt_nonneg (1+t^2)]

private theorem support_pair_ordered (A B : ℝ → ℝ)
    (hsum : ∀ t ≥ 0, A t + B t = Real.sqrt (1+t^2))
    (hAmono : MonotoneOn A (Set.Ici 0))
    (hBbound : ∀ s ≥ 0, ∀ t ≥ s, B t - B s ≤ (t-s)/2)
    {r a b : ℝ} (hr : r ∈ Set.Icc 0 (1/2)) (hb : 0 ≤ b) (hab : b ≤ a) :
    Real.sqrt (1-r^2) + Real.sqrt (1-(r+1/2)^2) - Real.sqrt 3 / 2 ≤
      A a + B b - r*(a+b) := by
  let d := Real.sqrt 3 / 3
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hthree : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnorm : Real.sqrt (1+d^2) = Real.sqrt 3 / 2 + d/2 := by
    apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2
    dsimp [d]
    nlinarith only [hthree]
  have h1 (t : ℝ) := circle_support (show r ∈ Set.Icc 0 1 from ⟨hr.1, by linarith [hr.2]⟩) t
  have h2 (t : ℝ) := circle_support (show r+1/2 ∈ Set.Icc 0 1 from ⟨by linarith [hr.1], by linarith [hr.2]⟩) t
  have ha := hb.trans hab
  rcases le_total a d with had | hda
  · have hm := hAmono hb ha hab
    have h := h2 d
    rw [hnorm] at h
    nlinarith only [h1 b, h, hsum b hb, hm, mul_nonneg hr.1 (sub_nonneg.mpr had)]
  rcases le_total d b with hdb | hbd
  · have h := h1 d
    rw [hnorm] at h
    nlinarith only [h2 a, h, hsum a ha, hBbound b hb a hab,
      mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hdb)]
  · have hm := hAmono hb hd hbd
    have h := hsum d hd
    rw [hnorm] at h
    linarith only [h1 b, h2 a, h, hsum a ha, hsum b hb, hm, hBbound d hd a hda]

/-- The height of the vertical section of the revolved Reuleaux triangle is
bounded by every pair of upper and lower supporting affine functions. -/
theorem support_pair (A B : ℝ → ℝ)
    (hsum : ∀ t ≥ 0, A t + B t = Real.sqrt (1+t^2))
    (hAmono : MonotoneOn A (Set.Ici 0)) (hBmono : MonotoneOn B (Set.Ici 0))
    (hAbound : ∀ s ≥ 0, ∀ t ≥ s, A t - A s ≤ (t-s)/2)
    (hBbound : ∀ s ≥ 0, ∀ t ≥ s, B t - B s ≤ (t-s)/2)
    {r a b : ℝ} (hr : r ∈ Set.Icc 0 (1/2)) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (1-r^2) + Real.sqrt (1-(r+1/2)^2) - Real.sqrt 3 / 2 ≤
      A a + B b - r*(a+b) := by
  rcases le_total b a with h | h
  · exact support_pair_ordered A B hsum hAmono hBbound hr hb h
  · have hf := support_pair_ordered B A
      (fun t ht => (add_comm _ _).trans (hsum t ht)) hBmono hAbound hr ha h
    simpa only [add_comm] using hf

end MeissnerScalar

open OMA.S_wp_in_meissner_body
namespace OMA.MeissnerCoord

theorem fill {K : Set E} (hc : Convex ℝ K)
    (hrad : ∀ {p q : E}, p ∈ K → p 2 = q 2 → ‖p‖ = ‖q‖ → q ∈ K)
    {r z : ℝ} (hp : (!₂[r,0,z] : E) ∈ K)
    (q : EuclideanSpace ℝ (Fin 2)) (hq : ‖q‖ ≤ r) : (!₂[q 0,q 1,z] : E) ∈ K := by
  have hn : 0 ≤ ‖q‖ := norm_nonneg q
  have hneg : (!₂[-r,0,z] : E) ∈ K := by
    apply hrad (q := !₂[-r,0,z]) hp rfl
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hline : (!₂[‖q‖,0,z] : E) ∈ K := by
    by_cases hr : r = 0
    · simpa only [le_antisymm (hq.trans_eq hr) hn, hr] using hp
    have hr' : 0 < r := lt_of_le_of_ne (hn.trans hq) (Ne.symm hr)
    let t := ‖q‖ / r
    have ht : 0 ≤ t := div_nonneg hn hr'.le
    have ht' : t ≤ 1 := (div_le_one hr').2 hq
    have htq : t * r = ‖q‖ := div_mul_cancel₀ _ hr
    have hm := hc hp hneg (a := (1+t)/2) (b := (1-t)/2)
      (by linarith) (by linarith) (by ring)
    convert hm using 1
    ext i
    fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply] <;> linarith
  apply hrad (q := !₂[q 0,q 1,z]) hline rfl
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]

theorem height_interval (A B : ℝ → ℝ) {r l : ℝ} (hl : 0 ≤ l)
    (h : ∀ a ≥ 0, ∀ b ≥ 0, l ≤ A a + B b - r*(a+b)) :
    ∃ lo hi : ℝ, lo ≤ hi ∧ l ≤ hi-lo ∧ ∀ z ∈ Set.Icc lo hi,
      (∀ t ≥ 0, t*r + z ≤ A t) ∧ (∀ t ≥ 0, t*r - z ≤ B t) := by
  let S := (fun b : ℝ => r*b - B b) '' Set.Ici 0
  have hS : S.Nonempty := ⟨_, 0, (show (0:ℝ) ≤ 0 from le_rfl), rfl⟩
  have hupper (a : ℝ) (ha : 0 ≤ a) : ∀ x ∈ S, x ≤ A a - r*a - l := by
    rintro _ ⟨b, hb, rfl⟩
    linarith only [h a ha b hb]
  have hbd : BddAbove S := ⟨_, hupper 0 le_rfl⟩
  refine ⟨sSup S, sSup S+l, by linarith, by linarith, ?_⟩
  intro z hz
  constructor
  · intro t ht
    linarith only [csSup_le hS (hupper t ht), hz.2]
  · intro t ht
    have hmem : r*t-B t ∈ S := ⟨t, ht, rfl⟩
    linarith only [le_csSup hbd hmem, hz.1]

theorem profile_nonneg {r : ℝ} (hr : r ∈ Set.Icc 0 (1/2)) :
    0 ≤ Real.sqrt (1-r^2) + Real.sqrt (1-(r+1/2)^2) - Real.sqrt 3 / 2 := by
  have h : 3/4 ≤ 1-r^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1/2-r by linarith [hr.2])
      (show 0 ≤ 1/2+r by linarith [hr.1])]
  have h' := Real.sqrt_le_sqrt h
  rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by norm_num] at h'
  linarith only [h', Real.sqrt_nonneg (1-(r+1/2)^2)]

end OMA.MeissnerCoord

namespace MeissnerSections

open MeasureTheory Set
open scoped ENNReal

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable def coords : Space ≃ᵐ ℝ × Plane :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

theorem coords_preserves : MeasurePreserving coords := by
  let e := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he : MeasurePreserving e :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin 2))
  exact he.comp ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)))

lemma coords_vec (x y z : ℝ) : coords !₂[x,y,z] = (z,!₂[x,y]) := by
  apply Prod.ext
  · rfl
  · ext i
    fin_cases i <;> rfl

theorem volume_coords (K : Set Space) : volume (coords '' K) = volume K := by
  rw [coords.image_eq_preimage_symm]
  exact coords_preserves.symm.measure_preimage_emb coords.symm.measurableEmbedding K

private lemma disk_area {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall (0 : Plane) r) = r^2 * Real.pi := by
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_pos.le]

/-- Add lower bounds for disjoint vertical annuli of a body. Each cylinder may have its
own vertical interval. Radii beyond the last sampled radius are irrelevant. -/
theorem ring_sum_le {K : Set Space} (hK : IsCompact K) {n : ℕ} (r : ℕ → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hm : Monotone r) (L : Fin n → ℝ)
    (h : ∀ i : Fin n, ∃ a b : ℝ, a ≤ b ∧ L i ≤ b-a ∧
      ∀ q : Plane, ‖q‖ ≤ r (i.val+1) → ∀ z ∈ Icc a b, !₂[q 0,q 1,z] ∈ K) :
    Real.pi * (∑ i : Fin n, (r (i.val+1)^2 - r i.val^2) * L i) ≤
      (volume K).toReal := by
  classical
  choose a b hab hL hsub using h
  let d (i : ℕ) := Metric.closedBall (0 : Plane) (r i)
  let C (i : Fin n) := Icc (a i) (b i) ×ˢ (d (i.val+1) \ d i.val)
  have hmem {i : ℕ} {q : Plane} : q ∈ d i ↔ ‖q‖ ≤ r i := by simp [d,Metric.mem_closedBall]
  have hdm (i j : ℕ) (hij : i ≤ j) : d i ⊆ d j := by
    intro x hx
    exact hmem.mpr ((hmem.mp hx).trans (hm hij))
  have hCm (i : Fin n) : MeasurableSet (C i) :=
    measurableSet_Icc.prod (Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet)
  have hCs (i : Fin n) : C i ⊆ coords '' K := by
    rintro ⟨z,q⟩ ⟨hz,hq,_⟩
    refine ⟨!₂[q 0,q 1,z], hsub i q (hmem.mp hq) z hz, ?_⟩
    rw [coords_vec]
    congr 1
    ext j
    fin_cases j <;> rfl
  have hdj (i j : Fin n) (hij : i < j) : Disjoint (C i) (C j) := by
    refine Set.disjoint_left.mpr (fun p hp hq => hq.2.2 ?_)
    exact hdm _ _ (show i.val + 1 ≤ j.val from hij) hp.2.1
  have hvol (i : Fin n) : volume.real (C i) =
      (b i-a i) * ((r (i.val+1)^2-r i.val^2)*Real.pi) := by
    change (volume.prod volume).real _ = _
    rw [measureReal_prod_prod, Real.volume_real_Icc_of_le (hab i),
      measureReal_sdiff (hdm _ _ (Nat.le_succ _)) Metric.isClosed_closedBall.measurableSet (isCompact_closedBall (0 : Plane) _).measure_lt_top.ne,
      show volume.real (d (i.val+1)) = _ from disk_area (hr _),
      show volume.real (d i.val) = _ from disk_area (hr _)]
    ring
  have hfin : volume (coords '' K) ≠ ⊤ := by
    rw [volume_coords]
    exact hK.measure_lt_top.ne
  calc
    _ = ∑ i : Fin n, Real.pi * ((r (i.val+1)^2-r i.val^2)*L i) := Finset.mul_sum ..
    _ ≤ ∑ i : Fin n, volume.real (C i) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [hvol]
      have he : 0 ≤ r (i.val+1)^2-r i.val^2 := by
        have : r i.val ≤ r (i.val + 1) := hm (Nat.le_succ _)
        nlinarith [hr i.val, hr (i.val+1)]
      have := mul_le_mul_of_nonneg_left (hL i) (mul_nonneg Real.pi_pos.le he)
      linarith only [this]
    _ = volume.real (⋃ i, C i) := (measureReal_iUnion_fintype
      (fun i j hij => (lt_or_gt_of_ne hij).elim (hdj i j) (fun hji => (hdj j i hji).symm))
      hCm (fun i => measure_ne_top_of_subset (hCs i) hfin)).symm
    _ ≤ volume.real (coords '' K) := measureReal_mono (iUnion_subset hCs) hfin
    _ = _ := congrArg ENNReal.toReal (volume_coords K)

end MeissnerSections

namespace MeissnerSections
open MeasureTheory Set

/-- Approximate a continuous lower bound for vertical chord lengths by inscribed annular
cylinders. This proof also permits the vertical interval to depend on the radius. -/
theorem radial_integral_le {K : Set Space} (hK : IsCompact K) {L : ℝ → ℝ} (hL : Continuous L)
    (h : ∀ r ∈ Icc (0:ℝ) (1/2), ∃ a b : ℝ, a ≤ b ∧ L r ≤ b-a ∧
      ∀ q : Plane, ‖q‖ ≤ r → ∀ z ∈ Icc a b, !₂[q 0,q 1,z] ∈ K) :
    Real.pi * (∫ r in (0:ℝ)..1/2, 2*r*L r) ≤ (volume K).toReal := by
  by_contra! hlt
  let A := ∫ r in (0:ℝ)..1/2, 2*r*L r
  let V := (volume K).toReal
  let ε := (Real.pi*A-V)/Real.pi
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) Real.pi_pos
  have hu := (isCompact_Icc (a := (0:ℝ)) (b := 1/2)).uniformContinuousOn_of_continuous hL.continuousOn
  obtain ⟨δ,hδ,hu'⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  obtain ⟨n,hn,hnδ⟩ := Real.exists_nat_pos_inv_lt hδ
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  let grid (i : ℕ) : ℝ := (i : ℝ) / (2 * n)
  have hg (i : ℕ) : 0 ≤ grid i := by dsimp [grid]; positivity
  have hgm : Monotone grid := by
    intro i j hij
    apply div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)
  have hg0 : grid 0 = 0 := by simp [grid]
  have hgn : grid n = 1/2 := by dsimp [grid]; field_simp [hnr.ne']
  have hmesh (i : ℕ) : grid (i+1) - grid i < δ := by
    have hh : grid (i+1) - grid i = (n:ℝ)⁻¹/2 := by
      dsimp [grid]
      push_cast
      ring
    rw [hh]
    linarith [inv_pos.mpr hnr]
  have hr (i : ℕ) (hi : i ≤ n) : grid i ∈ Icc (0:ℝ) (1/2) :=
    ⟨hg i, (hgm hi).trans_eq hgn⟩
  have hring := ring_sum_le hK grid hg hgm (fun i : Fin n => L (grid (i.val+1)))
    (fun i => h _ (hr _ i.isLt))
  let f (x : ℝ) := 2*x*L x - ε
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hpiece (i : ℕ) (hi : i < n) :
      (∫ x in grid i..grid (i+1), f x) ≤
        (grid (i+1)^2 - grid i^2) * L (grid (i+1)) := by
    let y := grid (i+1)
    have hiy : grid i ≤ y := hgm (Nat.le_succ _)
    have hy := hr _ hi
    change y ∈ Icc (0:ℝ) (1/2) at hy
    calc
      _ ≤ ∫ x in grid i..y, 2*x*L y := by
        apply intervalIntegral.integral_mono_on hiy (hf.intervalIntegrable ..)
          ((by fun_prop : Continuous (fun x : ℝ => 2*x*L y)).intervalIntegrable ..)
        intro x hx
        have hx' : x ∈ Icc (0:ℝ) (1/2) := ⟨(hg _).trans hx.1, hx.2.trans hy.2⟩
        have hxy : dist x y < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)]
          linarith [hmesh i, hx.1, show y = grid (i+1) from rfl]
        have hv := hu' _ hx' _ hy hxy
        rw [Real.dist_eq, abs_lt] at hv
        have h1 := mul_le_mul_of_nonneg_left hv.2.le (show 0 ≤ 2*x by linarith [hx'.1])
        dsimp [f]
        nlinarith only [h1, mul_nonneg hε.le (show 0 ≤ 1-2*x by linarith [hx'.2])]
      _ = _ := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
          integral_id]
        dsimp [y]
        ring
  have hsum : (∫ x in (0:ℝ)..1/2, f x) ≤
      ∑ i : Fin n, (grid (i.val+1)^2-grid i.val^2)*L (grid (i.val+1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (grid (k+1)^2-grid k^2)*L (grid (k+1))), ← hg0, ← hgn,
      ← intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hf.intervalIntegrable (grid k) (grid (k+1)))]
    exact Finset.sum_le_sum (fun i hi => hpiece i (Finset.mem_range.mp hi))
  have hfi : (∫ x in (0:ℝ)..1/2, f x) = A - ε/2 := by
    dsimp [f,A]
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous (fun x : ℝ => 2*x*L x)).intervalIntegrable ..)
      (intervalIntegrable_const),intervalIntegral.integral_const]
    simp
    ring
  have hfinal := (mul_le_mul_of_nonneg_left hsum Real.pi_pos.le).trans hring
  rw [hfi] at hfinal
  have he : ε*Real.pi = Real.pi*A-V := div_mul_cancel₀ _ Real.pi_pos.ne'
  change Real.pi*(A-ε/2) ≤ V at hfinal
  nlinarith only [hfinal, he, mul_pos Real.pi_pos hε]

end MeissnerSections
namespace MeissnerNumeric

open OMA.S_wp_in_meissner_body

noncomputable def profile (r : ℝ) : ℝ :=
  Real.sqrt (1-r^2) + Real.sqrt (1-(r+1/2)^2) - Real.sqrt 3 / 2

private theorem meissner_coef :
    meissnerVolume ≤ Real.pi * (273/2000) := by
  have hsm : (9531/10000:ℝ) ≤ Real.cos (49/160) := by
    linarith only [Real.one_sub_sq_div_two_le_cos (x := (49/160:ℝ))]
  have hm : (8167/10000:ℝ) ≤ Real.cos (49/80) := by
    rw [show (49/80:ℝ) = 2*(49/160) by norm_num, Real.cos_two_mul]
    nlinarith only [hsm, sq_nonneg (Real.cos (49/160) - 9531/10000)]
  have hc : (1/3:ℝ) < Real.cos (49/40) := by
    rw [show (49/40:ℝ) = 2*(49/80) by norm_num, Real.cos_two_mul]
    nlinarith only [hm, sq_nonneg (Real.cos (49/80) - 8167/10000)]
  have harc : (49/40:ℝ) < Real.arccos (1/3) := by
    have h := Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩
      ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ hc
    rwa [Real.arccos_cos (by norm_num) (by linarith [Real.two_le_pi])] at h
  have h3 : (433/250:ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hcoef : 2/3 - Real.sqrt 3/4 * Real.arccos (1/3) ≤ 273/2000 := by
    linarith only [mul_le_mul h3 harc.le (by norm_num : (0:ℝ) ≤ 49/40) (Real.sqrt_nonneg _)]
  rw [mul_comm Real.pi]
  exact mul_le_mul_of_nonneg_right hcoef Real.pi_pos.le

theorem le_reuleaux : meissnerVolume ≤ Real.pi * (2/3 - Real.pi/6) := by
  apply meissner_coef.trans
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  linarith only [Real.pi_lt_d2]

end MeissnerNumeric

namespace MeissnerNumeric

private noncomputable def cap (c x : ℝ) : ℝ :=
  -(2/3) * Real.sqrt (1-x^2)^3 - c*((x*Real.sqrt (1-x^2)+Real.arcsin x)/2)

private theorem hasDerivAt_cap (c : ℝ) {x : ℝ} (hx₀ : 0 ≤ x) (hx : x < 1) :
    HasDerivAt (cap c) ((2*x-c)*Real.sqrt (1-x^2)) x := by
  have hpos : 0 < 1-x^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hx) (show 0 < 1+x by linarith)]
  let s := Real.sqrt (1-x^2)
  have hs : 0 < s := Real.sqrt_pos.mpr hpos
  have he : s ^ 2 = 1-x^2 := Real.sq_sqrt hpos.le
  have hd : HasDerivAt (fun y : ℝ => Real.sqrt (1-y^2)) (-x/s) x := by
    apply ((((hasDerivAt_id x).pow 2).const_sub 1).sqrt hpos.ne').congr_deriv
    dsimp [s]
    ring
  have hfirst : HasDerivAt (fun y : ℝ => -(2/3)*Real.sqrt (1-y^2)^3) (2*x*s) x := by
    apply ((hd.pow 3).const_mul (-(2/3):ℝ)).congr_deriv
    change -(2/3)*(3*s^(3-1)*(-x/s)) = 2*x*s
    field_simp [hs.ne']
    ring
  have hsecond : HasDerivAt (fun y : ℝ => (y*Real.sqrt (1-y^2)+Real.arcsin y)/2) s x := by
    have ha := Real.hasDerivAt_arcsin (show x ≠ -1 by linarith) hx.ne
    apply ((((hasDerivAt_id x).mul hd).add ha).div_const 2).congr_deriv
    change ((1*s+x*(-x/s)) + 1/s)/2 = s
    field_simp [hs.ne']
    nlinarith only [he]
  apply (hfirst.sub (hsecond.const_mul c)).congr_deriv
  dsimp [s]
  ring

private noncomputable def radialPrimitive (x : ℝ) :=
  cap 0 x + cap 1 (x+1/2) - Real.sqrt 3/2 * x^2

theorem profile_integral :
    (∫ r in (0 : ℝ)..1/2, 2*r*profile r) = 2/3 - Real.pi/6 := by
  have hc : Continuous radialPrimitive := by unfold radialPrimitive cap; fun_prop
  have hprof : Continuous (fun r : ℝ => 2*r*profile r) := by unfold profile; fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := radialPrimitive)
    (f' := fun r : ℝ => 2*r*profile r) (show (0:ℝ) ≤ 1/2 by norm_num)
    hc.continuousOn (fun x hx => ?_) (hprof.intervalIntegrable _ _)
  · rw [hFTC]
    have ha : Real.arcsin (1/2) = Real.pi/6 := by
      rw [← Real.sin_pi_div_six, Real.arcsin_sin]
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
    have hs : Real.sqrt ((3:ℝ)/4) = Real.sqrt 3/2 := by rw [Real.sqrt_div (by norm_num)]; norm_num
    norm_num [radialPrimitive, cap, hs, ha, Real.arcsin_one]
    ring
  · have h1 := hasDerivAt_cap 0 hx.1.le (by linarith [hx.2])
    have h2 := (hasDerivAt_cap 1 (x:=x+1/2) (by linarith [hx.1]) (by linarith [hx.2])).comp x
      ((hasDerivAt_id x).add_const (1/2:ℝ))
    have h3 := ((hasDerivAt_id x).pow 2).const_mul (Real.sqrt 3/2)
    apply ((h1.add h2).sub h3).congr_deriv
    dsimp [profile]
    ring

end MeissnerNumeric

open OMA.S_wp_in_meissner_body
open OMA.MeissnerGeometry
open MeissnerNumeric
open MeasureTheory

private theorem meissner_cylinders {J : Set E} (hJ : IsConstantWidthOne J) (hs : Radial J)
    {r : ℝ} (hr : r ∈ Set.Icc 0 (1/2)) :
    ∃ a b : ℝ, a ≤ b ∧ profile r ≤ b-a ∧
      ∀ q : EuclideanSpace ℝ (Fin 2), ‖q‖ ≤ r → ∀ z ∈ Set.Icc a b, !₂[q 0,q 1,z] ∈ J := by
  have hmono (s : ℝ) : MonotoneOn (support J s) (Set.Ici 0) :=
    fun _ hx _ _ hxy => support_mono hJ hs s hx hxy
  have hsl (a : ℝ) : ∀ s ≥ 0, ∀ t ≥ s, support J a t - support J a s ≤ (t-s)/2 :=
    fun _ _ _ h => support_slope hJ hs a h
  have hpair (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :=
    MeissnerScalar.support_pair (support J 1) (support J (-1))
      (fun t _ => support_sum hJ hs t) (hmono _) (hmono _) (hsl _) (hsl _) hr ha hb
  obtain ⟨a,b,hab,hl,hm⟩ := OMA.MeissnerCoord.height_interval (support J 1) (support J (-1))
    (l := profile r) (r := r) (OMA.MeissnerCoord.profile_nonneg hr)
    (fun a ha b hb => hpair a b ha hb)
  refine ⟨a,b,hab,hl,?_⟩
  intro q hq z hz
  have h := hm z hz
  exact OMA.MeissnerCoord.fill hJ.2.2.1 hs (meridian_mem_of_support hJ hs hr.1 hr.2 h.1 h.2) q hq


/-- The volume bound for every width-one body of revolution, including the centrally
symmetric case. Each meridian section contains a vertical chord at least as long as
the corresponding chord of the revolved Reuleaux triangle. -/
theorem OMA.MeissnerCoord.axisymmetric_volume {K : Set E} (hK : IsConstantWidthOne K)
    {c u : E} (hu : ‖u‖ = 1)
    (hrot : ∀ g : E ≃ₗᵢ[ℝ] E, g u = u → (fun x : E => c + g (x - c)) '' K = K) :
    Real.pi * (2/3 - Real.pi/6) ≤ (volume K).toReal := by
  obtain ⟨J,hJ,hvol,hs⟩ := OMA.MeissnerCoord.normalize hK hu hrot
  rw [← hvol, ← MeissnerNumeric.profile_integral]
  apply MeissnerSections.radial_integral_le hJ.2.1 (by unfold profile; fun_prop)
  exact fun _ hr => meissner_cylinders hJ hs hr

theorem OMA.solution : OMA.R_wp_in_meissner_body_R1.H1 := by
  intro K hK _ haxis
  obtain ⟨c,u,hu,hrot⟩ := haxis
  exact MeissnerNumeric.le_reuleaux.trans (OMA.MeissnerCoord.axisymmetric_volume hK hu hrot)
