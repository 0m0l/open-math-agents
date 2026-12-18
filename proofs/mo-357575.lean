import OMAStatements.S_mo_357575

open OMA.S_mo_357575

namespace OMA.P_mo_357575

noncomputable section

open scoped InnerProductSpace

universe u v w

/-! Section 1: Basic unitary and centralCircle lemmas -/

lemma unitary_coe_mul {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (u w : unitary (H →L[ℂ] H)) :
    ((u * w : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = (u : H →L[ℂ] H) * (w : H →L[ℂ] H) := rfl

lemma unitary_coe_one {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    ((1 : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H := rfl

lemma unitary_coe_inv_mul {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (u : unitary (H →L[ℂ] H)) (ξ : H) :
    ((u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ((u : H →L[ℂ] H) ξ) = ξ := by
  have h : ((u⁻¹ * u : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = 1 := by
    rw [inv_mul_cancel]; rfl
  exact congrArg (fun T : H →L[ℂ] H => T ξ) h

lemma unitary_coe_mul_inv {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (u : unitary (H →L[ℂ] H)) (ξ : H) :
    (u : H →L[ℂ] H) (((u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ) = ξ := by
  have h : ((u * u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = 1 := by
    rw [mul_inv_cancel]; rfl
  exact congrArg (fun T : H →L[ℂ] H => T ξ) h

lemma unitary_inner {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (u : unitary (H →L[ℂ] H)) (ξ η : H) :
    ⟪(u : H →L[ℂ] H) ξ, (u : H →L[ℂ] H) η⟫_ℂ = ⟪ξ, η⟫_ℂ := by
  have h1 : (star (u : H →L[ℂ] H)) * (u : H →L[ℂ] H) = 1 := u.prop.1
  rw [← ContinuousLinearMap.adjoint_inner_right]
  rw [← ContinuousLinearMap.star_eq_adjoint]
  change ⟪ξ, ((star (u : H →L[ℂ] H)) * (u : H →L[ℂ] H)) η⟫_ℂ = ⟪ξ, η⟫_ℂ
  rw [h1]
  rfl

lemma unitary_norm_apply {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (u : unitary (H →L[ℂ] H)) (ξ : H) :
    ‖(u : H →L[ℂ] H) ξ‖ = ‖ξ‖ := by
  exact ContinuousLinearMap.norm_map_of_mem_unitary u.2 ξ









lemma unitary_of_isometry_inv {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T S : H →L[ℂ] H) (hTS : T * S = 1) (hST : S * T = 1) (hiso : ∀ ξ, ‖T ξ‖ = ‖ξ‖) :
    T ∈ unitary (H →L[ℂ] H) := by
  let L : H →ₗᵢ[ℂ] H := { toLinearMap := T.toLinearMap, norm_map' := hiso }
  have hinner : ∀ ξ η, ⟪T ξ, T η⟫_ℂ = ⟪ξ, η⟫_ℂ := fun ξ η => L.inner_map_map ξ η
  have hadj : S = ContinuousLinearMap.adjoint T := by
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro ξ η
    calc ⟪S ξ, η⟫_ℂ = ⟪T (S ξ), T η⟫_ℂ := (hinner (S ξ) η).symm
      _ = ⟪(T * S) ξ, T η⟫_ℂ := rfl
      _ = ⟪ξ, T η⟫_ℂ := by rw [hTS]; rfl
  constructor
  · rw [ContinuousLinearMap.star_eq_adjoint, ← hadj]; exact hST
  · rw [ContinuousLinearMap.star_eq_adjoint, ← hadj]; exact hTS

lemma centralCircleHom_apply {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (z : Circle) (ξ : H) :
    ((centralCircleHom H z : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ = (z : ℂ) • ξ := rfl

lemma centralCircleHom_mul_apply {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (z : Circle) (u : unitary (H →L[ℂ] H)) :
    ((centralCircleHom H z * u : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = (z : ℂ) • (u : H →L[ℂ] H) := by
  ext ξ; rfl

lemma centralCircleHom_mul_comm {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (z : Circle) (u : unitary (H →L[ℂ] H)) :
    centralCircleHom H z * u = u * centralCircleHom H z := by
  apply Subtype.ext
  ext ξ
  change (z : ℂ) • (u : H →L[ℂ] H) ξ = (u : H →L[ℂ] H) ((z : ℂ) • ξ)
  rw [map_smul]

lemma comm_central {G : Type*} [Group G] (c1 c2 u w : G) (h1 : ∀ a, c1 * a = a * c1)
    (h2 : ∀ a, c2 * a = a * c2) :
    (c1 * u) * (c2 * w) * (c1 * u)⁻¹ * (c2 * w)⁻¹ = u * w * u⁻¹ * w⁻¹ := by
  have e1 : (c1 * u) * (c2 * w) = (u * w) * (c1 * c2) := by
    calc (c1 * u) * (c2 * w) = u * ((w * c2) * c1) := by rw [h1 u, mul_assoc, h1 (c2 * w), h2 w]
      _ = (u * w) * (c1 * c2) := by rw [h1 c2]; group
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, e1]
  have e3 : u * w * u⁻¹ * w⁻¹ * (c2 * w) * (c1 * u) = u * w * u⁻¹ * (c2 * u) * c1 := by
    rw [h2 w, h1 u]; group
  rw [e3, h2 u, h1 c2]; group

lemma comm_central' {G : Type*} [Group G] (c u w : G) (h : ∀ a, c * a = a * c) :
    c * u * w * (u⁻¹ * c⁻¹) * w⁻¹ = u * w * u⁻¹ * w⁻¹ := by
  have h' : c * (u * w * u⁻¹) = (u * w * u⁻¹) * c := h _
  calc c * u * w * (u⁻¹ * c⁻¹) * w⁻¹ = (c * (u * w * u⁻¹)) * c⁻¹ * w⁻¹ := by group
    _ = u * w * u⁻¹ * w⁻¹ := by rw [h']; group

lemma centralCircleHom_injective {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] :
    Function.Injective (centralCircleHom H) := by
  intro z w h
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
  have h1 : ((centralCircleHom H z : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ =
      ((centralCircleHom H w : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ := by rw [h]
  change (z : ℂ) • ξ = (w : ℂ) • ξ at h1
  exact Subtype.ext (smul_left_injective ℂ hξ h1)

lemma puProj_eq_iff {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (u w : unitary (H →L[ℂ] H)) :
    puProj H u = puProj H w ↔ ∃ z : Circle, u = centralCircleHom H z * w := by
  change ((u : unitary (H →L[ℂ] H) ⧸ centralCircle H)) = (w : unitary (H →L[ℂ] H) ⧸ centralCircle H) ↔ _
  rw [QuotientGroup.eq]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z⁻¹, ?_⟩
    rw [map_inv]
    have h1 : u⁻¹ * w = centralCircleHom H z := hz.symm
    calc u = w * (u⁻¹ * w)⁻¹ := by group
      _ = w * (centralCircleHom H z)⁻¹ := by rw [h1]
      _ = (centralCircleHom H z)⁻¹ * w := by
          rw [← map_inv, centralCircleHom_mul_comm, map_inv]
  · rintro ⟨z, rfl⟩
    refine ⟨z⁻¹, ?_⟩
    rw [map_inv]
    calc (centralCircleHom H z)⁻¹ = w⁻¹ * (centralCircleHom H z)⁻¹ * w := by
          rw [← map_inv, ← centralCircleHom_mul_comm]; group
      _ = (centralCircleHom H z * w)⁻¹ * w := by group

lemma exists_unit_vector {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H] :
    ∃ ξ : H, ‖ξ‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  refine ⟨((‖x‖ : ℂ)⁻¹) • x, ?_⟩
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-! Section 2: Strong operator topology on U(H) and quotient topology on PU(H) -/

lemma continuous_unitarySOT_iff {X : Type*} [TopologicalSpace X]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (f : X → unitary (H →L[ℂ] H)) :
    @Continuous X _ _ (unitarySOT H) f ↔ ∀ ξ : H, Continuous (fun x => (f x : H →L[ℂ] H) ξ) := by
  letI : TopologicalSpace (unitary (H →L[ℂ] H)) := unitarySOT H
  exact continuous_induced_rng.trans continuous_pi_iff

lemma continuousAt_unitarySOT_iff {X : Type*} [TopologicalSpace X]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (f : X → unitary (H →L[ℂ] H)) (x₀ : X) :
    @ContinuousAt X _ _ (unitarySOT H) f x₀ ↔
      ∀ ξ : H, ContinuousAt (fun x => (f x : H →L[ℂ] H) ξ) x₀ := by
  letI : TopologicalSpace (unitary (H →L[ℂ] H)) := unitarySOT H
  exact (Topology.IsInducing.continuousAt_iff ⟨rfl⟩).trans continuousAt_pi

lemma continuousAt_unitarySOT_mul {X : Type*} [TopologicalSpace X]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {f g : X → unitary (H →L[ℂ] H)} {x₀ : X}
    (hf : @ContinuousAt X _ _ (unitarySOT H) f x₀)
    (hg : @ContinuousAt X _ _ (unitarySOT H) g x₀) :
    @ContinuousAt X _ _ (unitarySOT H) (fun x => f x * g x) x₀ := by
  rw [continuousAt_unitarySOT_iff] at hf hg ⊢
  intro ξ
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 := Metric.tendsto_nhds.mp (hg ξ) (ε / 2) (half_pos hε)
  have h2 := Metric.tendsto_nhds.mp (hf ((g x₀ : H →L[ℂ] H) ξ)) (ε / 2) (half_pos hε)
  filter_upwards [h1, h2] with x hx1 hx2
  rw [dist_eq_norm] at hx1 hx2 ⊢
  have htri : ‖(f x : H →L[ℂ] H) ((g x : H →L[ℂ] H) ξ) -
      (f x₀ : H →L[ℂ] H) ((g x₀ : H →L[ℂ] H) ξ)‖ ≤
      ‖(f x : H →L[ℂ] H) ((g x : H →L[ℂ] H) ξ - (g x₀ : H →L[ℂ] H) ξ)‖ +
      ‖(f x : H →L[ℂ] H) ((g x₀ : H →L[ℂ] H) ξ) - (f x₀ : H →L[ℂ] H) ((g x₀ : H →L[ℂ] H) ξ)‖ := by
    calc ‖(f x : H →L[ℂ] H) ((g x : H →L[ℂ] H) ξ) - (f x₀ : H →L[ℂ] H) ((g x₀ : H →L[ℂ] H) ξ)‖
        = ‖((f x : H →L[ℂ] H) ((g x : H →L[ℂ] H) ξ) - (f x : H →L[ℂ] H) ((g x₀ : H →L[ℂ] H) ξ)) +
           ((f x : H →L[ℂ] H) ((g x₀ : H →L[ℂ] H) ξ) - (f x₀ : H →L[ℂ] H) ((g x₀ : H →L[ℂ] H) ξ))‖ := by
          congr 1; abel
      _ ≤ ‖(f x : H →L[ℂ] H) ((g x : H →L[ℂ] H) ξ) - (f x : H →L[ℂ] H) ((g x₀ : H →L[ℂ] H) ξ)‖ +
          ‖(f x : H →L[ℂ] H) ((g x₀ : H →L[ℂ] H) ξ) - (f x₀ : H →L[ℂ] H) ((g x₀ : H →L[ℂ] H) ξ)‖ :=
          norm_add_le _ _
      _ = ‖(f x : H →L[ℂ] H) ((g x : H →L[ℂ] H) ξ - (g x₀ : H →L[ℂ] H) ξ)‖ +
          ‖(f x : H →L[ℂ] H) ((g x₀ : H →L[ℂ] H) ξ) - (f x₀ : H →L[ℂ] H) ((g x₀ : H →L[ℂ] H) ξ)‖ := by
          rw [map_sub]
  rw [unitary_norm_apply] at htri
  change ‖(f x : H →L[ℂ] H) ((g x : H →L[ℂ] H) ξ) - (f x₀ : H →L[ℂ] H) ((g x₀ : H →L[ℂ] H) ξ)‖ < ε
  linarith

lemma continuousAt_unitarySOT_inv {X : Type*} [TopologicalSpace X]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {f : X → unitary (H →L[ℂ] H)} {x₀ : X}
    (hf : @ContinuousAt X _ _ (unitarySOT H) f x₀) :
    @ContinuousAt X _ _ (unitarySOT H) (fun x => (f x)⁻¹) x₀ := by
  rw [continuousAt_unitarySOT_iff] at hf ⊢
  intro ξ
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 := Metric.tendsto_nhds.mp
    (hf ((((f x₀)⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ)) ε hε
  filter_upwards [h1] with x hx
  rw [dist_eq_norm] at hx ⊢
  have heq : ‖(((f x)⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ -
      (((f x₀)⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ‖ =
      ‖(f x : H →L[ℂ] H) ((((f x₀)⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ) -
      (f x₀ : H →L[ℂ] H) ((((f x₀)⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ)‖ := by
    calc ‖(((f x)⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ -
            (((f x₀)⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ‖
        = ‖(f x : H →L[ℂ] H) ((((f x)⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ -
            (((f x₀)⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ)‖ :=
          (unitary_norm_apply (f x) _).symm
      _ = ‖(f x : H →L[ℂ] H) ((((f x)⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ) -
            (f x : H →L[ℂ] H) ((((f x₀)⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ)‖ := by
          rw [map_sub]
      _ = ‖ξ - (f x : H →L[ℂ] H) ((((f x₀)⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ)‖ := by
          rw [unitary_coe_mul_inv]
      _ = ‖(f x₀ : H →L[ℂ] H) ((((f x₀)⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ) -
            (f x : H →L[ℂ] H) ((((f x₀)⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ)‖ := by
          rw [unitary_coe_mul_inv]
      _ = ‖(f x : H →L[ℂ] H) ((((f x₀)⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ) -
            (f x₀ : H →L[ℂ] H) ((((f x₀)⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ)‖ := by
          rw [norm_sub_rev]
  rw [heq]
  exact hx

lemma continuous_unitarySOT_mul {X : Type*} [TopologicalSpace X]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {f g : X → unitary (H →L[ℂ] H)}
    (hf : @Continuous X _ _ (unitarySOT H) f) (hg : @Continuous X _ _ (unitarySOT H) g) :
    @Continuous X _ _ (unitarySOT H) (fun x => f x * g x) := by
  letI : TopologicalSpace (unitary (H →L[ℂ] H)) := unitarySOT H
  rw [continuous_iff_continuousAt]
  exact fun x => continuousAt_unitarySOT_mul hf.continuousAt hg.continuousAt

lemma continuous_unitarySOT_inv {X : Type*} [TopologicalSpace X]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {f : X → unitary (H →L[ℂ] H)}
    (hf : @Continuous X _ _ (unitarySOT H) f) :
    @Continuous X _ _ (unitarySOT H) (fun x => (f x)⁻¹) := by
  letI : TopologicalSpace (unitary (H →L[ℂ] H)) := unitarySOT H
  rw [continuous_iff_continuousAt]
  exact fun x => continuousAt_unitarySOT_inv hf.continuousAt

lemma continuous_unitarySOT_centralCircleHom {X : Type*} [TopologicalSpace X]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {z : X → Circle} (hz : Continuous z) :
    @Continuous X _ _ (unitarySOT H) (fun x => centralCircleHom H (z x)) := by
  rw [continuous_unitarySOT_iff]
  intro ξ
  exact (continuous_subtype_val.comp hz).smul continuous_const

lemma continuousAt_unitarySOT_centralCircleHom {X : Type*} [TopologicalSpace X]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {z : X → Circle} {x₀ : X} (hz : ContinuousAt z x₀) :
    @ContinuousAt X _ _ (unitarySOT H) (fun x => centralCircleHom H (z x)) x₀ := by
  rw [continuousAt_unitarySOT_iff]
  intro ξ
  exact (continuous_subtype_val.continuousAt.comp hz).smul continuousAt_const

lemma continuous_of_centralCircleHom_unitarySOT {X : Type*} [TopologicalSpace X]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {z : X → Circle} (hz : @Continuous X _ _ (unitarySOT H) (fun x => centralCircleHom H (z x))) :
    Continuous z := by
  rw [continuous_unitarySOT_iff] at hz
  obtain ⟨ξ, hξ⟩ := exists_unit_vector (H := H)
  have h1 : Continuous (fun x => ⟪ξ, (z x : ℂ) • ξ⟫_ℂ) :=
    Continuous.inner continuous_const (hz ξ)
  have h2 : (fun x => ⟪ξ, (z x : ℂ) • ξ⟫_ℂ) = (fun x => (z x : ℂ)) := by
    funext x
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hξ]
    simp
  rw [h2] at h1
  exact Topology.IsInducing.subtypeVal.continuous_iff.mpr h1

lemma continuousAt_of_centralCircleHom_unitarySOT {X : Type*} [TopologicalSpace X]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {z : X → Circle} {x₀ : X}
    (hz : @ContinuousAt X _ _ (unitarySOT H) (fun x => centralCircleHom H (z x)) x₀) :
    ContinuousAt z x₀ := by
  rw [continuousAt_unitarySOT_iff] at hz
  obtain ⟨ξ, hξ⟩ := exists_unit_vector (H := H)
  have h1 : ContinuousAt (fun x => ⟪ξ, (z x : ℂ) • ξ⟫_ℂ) x₀ :=
    ContinuousAt.inner continuousAt_const (hz ξ)
  have h2 : (fun x => ⟪ξ, (z x : ℂ) • ξ⟫_ℂ) = (fun x => (z x : ℂ)) := by
    funext x
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hξ]
    simp
  rw [h2] at h1
  exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr h1

lemma continuous_unitarySOT_const {X : Type*} [TopologicalSpace X]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (u : unitary (H →L[ℂ] H)) :
    @Continuous X _ _ (unitarySOT H) (fun _ => u) := by
  rw [continuous_unitarySOT_iff]
  intro ξ
  exact continuous_const

/-! Section 3: Continuous characters ℝ → Circle -/

lemma exp_eq_one_forall_imp_zero {a : ℝ} (h : ∀ t : ℝ, Circle.exp (a * t) = 1) : a = 0 := by
  by_contra ha
  have h1 := h (Real.pi / a)
  rw [mul_div_cancel₀ _ ha] at h1
  exact Circle.exp_pi_ne_one h1

lemma arg_abs_lt_pi_div_three_of_norm_sub_one_lt_half {z : Circle}
    (hz : ‖(z : ℂ) - 1‖ < 1 / 2) :
    |Complex.arg (z : ℂ)| < Real.pi / 3 ∧ (z : ℂ) ∈ Complex.slitPlane := by
  have hre_sub : |(z : ℂ).re - 1| < 1 / 2 := by
    calc |(z : ℂ).re - 1| = |((z : ℂ) - 1).re| := by simp
      _ ≤ ‖(z : ℂ) - 1‖ := Complex.abs_re_le_norm _
      _ < 1 / 2 := hz
  have hre : 1 / 2 < (z : ℂ).re := by linarith [(abs_lt.mp hre_sub).1]
  have hslit : (z : ℂ) ∈ Complex.slitPlane := Or.inl (by linarith)
  refine ⟨?_, hslit⟩
  have hcos : Real.cos (Complex.arg (z : ℂ)) = (z : ℂ).re := by
    rw [Complex.cos_arg (by intro h0; rw [h0] at hre; norm_num at hre), Circle.norm_coe, div_one]
  have hcos_gt : Real.cos (Real.pi / 3) < Real.cos (Complex.arg (z : ℂ)) := by
    rw [Real.cos_pi_div_three, hcos]; exact hre
  have harg_le : |Complex.arg (z : ℂ)| ≤ Real.pi := by
    rw [abs_le]
    exact ⟨le_of_lt (Complex.neg_pi_lt_arg _), Complex.arg_le_pi _⟩
  by_contra hnot
  push_neg at hnot
  have hcos_le : Real.cos (Complex.arg (z : ℂ)) ≤ Real.cos (Real.pi / 3) := by
    rw [← Real.cos_abs]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨abs_nonneg _, harg_le⟩ hnot
  linarith

lemma circle_exp_arg {z : Circle} : Circle.exp (Complex.arg (z : ℂ)) = z := by
  apply Subtype.ext
  rw [Circle.coe_exp]
  have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  exact h

lemma arg_eq_of_exp_eq {x y : ℝ} (hx : |x| < Real.pi) (hy : |y| < Real.pi)
    (h : Circle.exp x = Circle.exp y) : x = y := by
  have h1 : Complex.exp (x * Complex.I) = Complex.exp (y * Complex.I) := by
    exact_mod_cast congrArg (fun z : Circle => (z : ℂ)) h
  rw [Complex.exp_eq_exp_iff_exists_int] at h1
  obtain ⟨n, hn⟩ := h1
  have h2 : x = y + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simp at this
    linarith
  have hlt : |x - y| < 2 * Real.pi := by
    calc |x - y| ≤ |x| + |y| := abs_sub x y
      _ < Real.pi + Real.pi := add_lt_add hx hy
      _ = 2 * Real.pi := by ring
  rw [h2, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hlt
  have hn0 : |(n : ℝ)| < 1 := by nlinarith [Real.pi_pos]
  have hn_int : n = 0 := by
    have : (|n| : ℝ) < 1 := by exact_mod_cast hn0
    have : |n| < 1 := by exact_mod_cast this
    exact Int.abs_lt_one_iff.mp this
  rw [hn_int] at h2
  simp at h2
  exact h2

lemma exists_unique_exp_of_continuous_hom (χ : Multiplicative ℝ →* Circle)
    (hχ : Continuous (fun t : ℝ => χ (Multiplicative.ofAdd t))) :
    ∃! a : ℝ, ∀ t : ℝ, χ (Multiplicative.ofAdd t) = Circle.exp (a * t) := by
  have h0 : χ (Multiplicative.ofAdd 0) = 1 := map_one χ
  have hcont0 : ContinuousAt (fun t : ℝ => (χ (Multiplicative.ofAdd t) : ℂ)) 0 :=
    (continuous_subtype_val.comp hχ).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont0 (1 / 2) (by norm_num)
  let e : ℝ := δ / 4
  have he_pos : 0 < e := by positivity
  have hsmall : ∀ t : ℝ, |t| ≤ 2 * e →
      |Complex.arg (χ (Multiplicative.ofAdd t) : ℂ)| < Real.pi / 3 ∧
      (χ (Multiplicative.ofAdd t) : ℂ) ∈ Complex.slitPlane := by
    intro t ht
    apply arg_abs_lt_pi_div_three_of_norm_sub_one_lt_half
    have he : e = δ / 4 := rfl
    have hlt : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero]
      linarith
    have := hδ hlt
    rw [dist_eq_norm, h0] at this
    simpa using this
  let g : ℝ → ℝ := fun t => Complex.arg (χ (Multiplicative.ofAdd t) : ℂ)
  have hg_add : ∀ t s : ℝ, |t| ≤ e → |s| ≤ e → g (t + s) = g t + g s := by
    intro t s ht hs
    have hts : |t + s| ≤ 2 * e := by
      calc |t + s| ≤ |t| + |s| := abs_add_le t s
        _ ≤ e + e := add_le_add ht hs
        _ = 2 * e := by ring
    have h1 := (hsmall t (by linarith)).1
    have h2 := (hsmall s (by linarith)).1
    have h3 := (hsmall (t + s) hts).1
    apply arg_eq_of_exp_eq (by linarith [Real.pi_pos])
    · calc |g t + g s| ≤ |g t| + |g s| := abs_add_le _ _
        _ < Real.pi / 3 + Real.pi / 3 := add_lt_add h1 h2
        _ < Real.pi := by linarith [Real.pi_pos]
    · rw [Circle.exp_add, circle_exp_arg, circle_exp_arg, circle_exp_arg, ← map_mul, ← ofAdd_add]
  have hg_zero : g 0 = 0 := by
    simp [g, h0]
  have hg_neg : ∀ t : ℝ, |t| ≤ e → g (-t) = -g t := by
    intro t ht
    have := hg_add t (-t) ht (by rwa [abs_neg])
    rw [add_neg_cancel, hg_zero] at this
    linarith
  let a : ℝ := g e / e
  have hg_pow2 : ∀ n : ℕ, g (e / 2 ^ n) = a * (e / 2 ^ n) := by
    intro n
    induction n with
    | zero => simp [a, div_mul_cancel₀ _ (ne_of_gt he_pos)]
    | succ n ih =>
      have hle : |e / 2 ^ (n + 1)| ≤ e := by
        rw [abs_of_pos (by positivity)]
        have : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
        exact div_le_self (le_of_lt he_pos) this
      have hadd := hg_add (e / 2 ^ (n + 1)) (e / 2 ^ (n + 1)) hle hle
      have hhalf : e / 2 ^ (n + 1) + e / 2 ^ (n + 1) = e / 2 ^ n := by
        rw [pow_succ]; ring
      rw [hhalf, ih] at hadd
      have h2 : a * (e / 2 ^ (n + 1)) = a * (e / 2 ^ n) / 2 := by rw [pow_succ]; ring
      linarith
  have hg_dyad_nat : ∀ n : ℕ, ∀ k : ℕ, k ≤ 2 ^ n → g (k * (e / 2 ^ n)) = a * (k * (e / 2 ^ n)) := by
    intro n k hk
    induction k with
    | zero => simp [hg_zero]
    | succ k ih =>
      have hk_le : k ≤ 2 ^ n := Nat.le_of_succ_le hk
      have hle1 : |(k : ℝ) * (e / 2 ^ n)| ≤ e := by
        rw [abs_of_nonneg (by positivity)]
        have h1 : (k : ℝ) ≤ 2 ^ n := by exact_mod_cast hk_le
        calc (k : ℝ) * (e / 2 ^ n) ≤ (2 ^ n : ℝ) * (e / 2 ^ n) := by gcongr
          _ = e := by field_simp
      have hle2 : |e / 2 ^ n| ≤ e := by
        rw [abs_of_pos (by positivity)]
        exact div_le_self (le_of_lt he_pos) (one_le_pow₀ (by norm_num))
      have hstep : ((k + 1 : ℕ) : ℝ) * (e / 2 ^ n) = (k : ℝ) * (e / 2 ^ n) + e / 2 ^ n := by
        push_cast; ring
      rw [hstep, hg_add _ _ hle1 hle2, ih hk_le, hg_pow2 n]
      ring
  have hg_cont : ContinuousOn g (Set.Icc (-e) e) := by
    intro t ht
    have hslit := (hsmall t (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])).2
    have hc : ContinuousAt (fun t : ℝ => (χ (Multiplicative.ofAdd t) : ℂ)) t :=
      (continuous_subtype_val.comp hχ).continuousAt
    exact (ContinuousAt.comp (f := fun t : ℝ => (χ (Multiplicative.ofAdd t) : ℂ))
      (Complex.continuousAt_arg hslit) hc).continuousWithinAt
  have hg_eq : ∀ t ∈ Set.Icc (-e) e, g t = a * t := by
    have hg_nonneg : ∀ t ∈ Set.Icc 0 e, g t = a * t := by
      intro t ht
      let seq : ℕ → ℝ := fun n => (Nat.floor (t * 2 ^ n / e) : ℝ) * (e / 2 ^ n)
      have hseq_mem : ∀ n, seq n ∈ Set.Icc (-e) e := by
        intro n
        have hfl : (Nat.floor (t * 2 ^ n / e) : ℝ) ≤ t * 2 ^ n / e :=
          Nat.floor_le (by positivity [ht.1])
        have hle_e : seq n ≤ e := by
          calc seq n ≤ (t * 2 ^ n / e) * (e / 2 ^ n) := mul_le_mul_of_nonneg_right hfl (by positivity)
            _ = t := by field_simp
            _ ≤ e := ht.2
        exact ⟨by linarith [show 0 ≤ seq n by positivity], hle_e⟩
      have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds t) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (e / ε)
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq]
        have hfl1 : (Nat.floor (t * 2 ^ n / e) : ℝ) ≤ t * 2 ^ n / e :=
          Nat.floor_le (by positivity [ht.1])
        have hfl2 : t * 2 ^ n / e - 1 < (Nat.floor (t * 2 ^ n / e) : ℝ) := by
          linarith [Nat.lt_floor_add_one (t * 2 ^ n / e)]
        have h1 : seq n ≤ t := by
          calc seq n ≤ (t * 2 ^ n / e) * (e / 2 ^ n) := mul_le_mul_of_nonneg_right hfl1 (by positivity)
            _ = t := by field_simp
        have h2 : t - e / 2 ^ n < seq n := by
          calc t - e / 2 ^ n = (t * 2 ^ n / e - 1) * (e / 2 ^ n) := by field_simp
            _ < seq n := mul_lt_mul_of_pos_right hfl2 (by positivity)
        rw [abs_lt]
        have hpow : (N : ℝ) < (2 : ℝ) ^ n := by
          have h1 : N ≤ n := hn
          have h2 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
          have h3 : (N : ℝ) ≤ n := by exact_mod_cast h1
          linarith
        have hbound : e / 2 ^ n < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have : e / ε < 2 ^ n := lt_trans hN hpow
          have h3 := (div_lt_iff₀ hε).mp this
          linarith
        constructor <;> linarith
      have hseq_eq : ∀ n, g (seq n) = a * seq n := by
        intro n
        apply hg_dyad_nat n
        have hfl : (Nat.floor (t * 2 ^ n / e) : ℝ) ≤ 2 ^ n := by
          calc (Nat.floor (t * 2 ^ n / e) : ℝ) ≤ t * 2 ^ n / e :=
                Nat.floor_le (by positivity [ht.1])
            _ ≤ e * 2 ^ n / e := by gcongr; exact ht.2
            _ = 2 ^ n := by field_simp
        exact_mod_cast hfl
      have hlim1 : Filter.Tendsto (fun n => g (seq n)) Filter.atTop (nhds (g t)) := by
        have ht_mem : t ∈ Set.Icc (-e) e := ⟨by linarith [ht.1], ht.2⟩
        exact (hg_cont t ht_mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tendsto
            (Filter.Eventually.of_forall hseq_mem))
      have hlim2 : Filter.Tendsto (fun n => a * seq n) Filter.atTop (nhds (a * t)) :=
        (continuous_const.mul continuous_id).continuousAt.tendsto.comp hseq_tendsto
      simp_rw [hseq_eq] at hlim1
      exact tendsto_nhds_unique hlim1 hlim2
    intro t ht
    by_cases ht0 : 0 ≤ t
    · exact hg_nonneg t ⟨ht0, ht.2⟩
    · have hnt : -t ∈ Set.Icc 0 e := ⟨by linarith, by linarith [ht.1]⟩
      have h1 := hg_nonneg (-t) hnt
      rw [hg_neg t (by rw [abs_le]; exact ht)] at h1
      linarith
  have hχ_local : ∀ t ∈ Set.Icc (-e) e, χ (Multiplicative.ofAdd t) = Circle.exp (a * t) := by
    intro t ht
    rw [← hg_eq t ht]
    exact circle_exp_arg.symm
  have hχ_all : ∀ t : ℝ, χ (Multiplicative.ofAdd t) = Circle.exp (a * t) := by
    intro t
    obtain ⟨N, hN⟩ := exists_nat_gt (|t| / e)
    let m : ℕ := N + 1
    have hm_pos : (0 : ℝ) < m := by positivity
    have hmem : t / m ∈ Set.Icc (-e) e := by
      rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hm_pos, div_le_iff₀ hm_pos]
      have : |t| < N * e := (div_lt_iff₀ he_pos).mp hN
      have : (N : ℝ) < m := by simp [m]
      nlinarith
    have h1 := hχ_local (t / m) hmem
    have h2 : t = m • (t / m) := by
      rw [nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hm_pos)]
    calc χ (Multiplicative.ofAdd t)
        = χ (Multiplicative.ofAdd (m • (t / m))) := by rw [← h2]
      _ = χ (Multiplicative.ofAdd (t / m) ^ m) := by rw [ofAdd_nsmul]
      _ = (χ (Multiplicative.ofAdd (t / m))) ^ m := map_pow _ _ _
      _ = (Circle.exp (a * (t / m))) ^ m := by rw [h1]
      _ = Circle.exp (m * (a * (t / m))) := (Circle.exp_natCast_mul _ m).symm
      _ = Circle.exp (a * t) := by congr 1; field_simp
  refine ⟨a, hχ_all, ?_⟩
  intro b hb
  have hdiff : ∀ t : ℝ, Circle.exp ((b - a) * t) = 1 := by
    intro t
    rw [sub_mul, Circle.exp_sub, ← hb t, ← hχ_all t, div_self']
  linarith [exp_eq_one_forall_imp_zero hdiff]

/-! Section 4: Commutator and alternating ℝ-bilinear form ω -/

def liftUnitary {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (p : PU H) : unitary (H →L[ℂ] H) :=
  Classical.choose (QuotientGroup.mk'_surjective (centralCircle H) p)

lemma puProj_liftUnitary {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (p : PU H) : puProj H (liftUnitary p) = p :=
  Classical.choose_spec (QuotientGroup.mk'_surjective (centralCircle H) p)

lemma commutator_mem_central {V : Type u} [AddCommGroup V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : Multiplicative V →* PU H) (u w : unitary (H →L[ℂ] H)) (f g : V)
    (hu : puProj H u = φ (Multiplicative.ofAdd f))
    (hw : puProj H w = φ (Multiplicative.ofAdd g)) :
    u * w * u⁻¹ * w⁻¹ ∈ centralCircle H := by
  have h1 : puProj H (u * w * u⁻¹ * w⁻¹) = 1 := by
    simp only [map_mul, map_inv, hu, hw]
    rw [← map_mul, ← ofAdd_add, add_comm f g, ofAdd_add, map_mul]
    group
  exact (QuotientGroup.eq_one_iff _).mp h1

def commutator {V : Type u} [AddCommGroup V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : Multiplicative V →* PU H) (f g : V) : Circle :=
  Classical.choose (commutator_mem_central φ
    (liftUnitary (φ (Multiplicative.ofAdd f)))
    (liftUnitary (φ (Multiplicative.ofAdd g)))
    f g (puProj_liftUnitary _) (puProj_liftUnitary _))

lemma commutator_spec {V : Type u} [AddCommGroup V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (φ : Multiplicative V →* PU H) {f g : V} {u w : unitary (H →L[ℂ] H)}
    (hu : puProj H u = φ (Multiplicative.ofAdd f))
    (hw : puProj H w = φ (Multiplicative.ofAdd g)) :
    u * w = centralCircleHom H (commutator φ f g) * (w * u) := by
  have hdef : centralCircleHom H (commutator φ f g) =
      liftUnitary (φ (Multiplicative.ofAdd f)) * liftUnitary (φ (Multiplicative.ofAdd g)) *
      (liftUnitary (φ (Multiplicative.ofAdd f)))⁻¹ * (liftUnitary (φ (Multiplicative.ofAdd g)))⁻¹ :=
    Classical.choose_spec (commutator_mem_central φ
      (liftUnitary (φ (Multiplicative.ofAdd f)))
      (liftUnitary (φ (Multiplicative.ofAdd g)))
      f g (puProj_liftUnitary _) (puProj_liftUnitary _))
  obtain ⟨z1, hz1⟩ := (puProj_eq_iff u (liftUnitary (φ (Multiplicative.ofAdd f)))).mp
    (hu.trans (puProj_liftUnitary _).symm)
  obtain ⟨z2, hz2⟩ := (puProj_eq_iff w (liftUnitary (φ (Multiplicative.ofAdd g)))).mp
    (hw.trans (puProj_liftUnitary _).symm)
  have hcomm : u * w * u⁻¹ * w⁻¹ =
      liftUnitary (φ (Multiplicative.ofAdd f)) * liftUnitary (φ (Multiplicative.ofAdd g)) *
      (liftUnitary (φ (Multiplicative.ofAdd f)))⁻¹ * (liftUnitary (φ (Multiplicative.ofAdd g)))⁻¹ := by
    rw [hz1, hz2]
    set u0 := liftUnitary (φ (Multiplicative.ofAdd f))
    set w0 := liftUnitary (φ (Multiplicative.ofAdd g))
    exact comm_central _ _ u0 w0 (fun a => centralCircleHom_mul_comm z1 a)
      (fun a => centralCircleHom_mul_comm z2 a)
  rw [hdef, ← hcomm]
  group

lemma commutator_eq_of_eq {V : Type u} [AddCommGroup V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (φ : Multiplicative V →* PU H) {f g : V} {u w : unitary (H →L[ℂ] H)} {z : Circle}
    (hu : puProj H u = φ (Multiplicative.ofAdd f))
    (hw : puProj H w = φ (Multiplicative.ofAdd g))
    (h : u * w = centralCircleHom H z * (w * u)) :
    commutator φ f g = z := by
  have h1 := commutator_spec φ hu hw
  have h2 : centralCircleHom H (commutator φ f g) * (w * u) = centralCircleHom H z * (w * u) :=
    h1.symm.trans h
  exact centralCircleHom_injective (mul_right_cancel h2)

lemma commutator_self {V : Type u} [AddCommGroup V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (φ : Multiplicative V →* PU H) (f : V) :
    commutator φ f f = 1 := by
  apply commutator_eq_of_eq φ (puProj_liftUnitary (φ (Multiplicative.ofAdd f)))
    (puProj_liftUnitary (φ (Multiplicative.ofAdd f)))
  simp

lemma commutator_swap {V : Type u} [AddCommGroup V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (φ : Multiplicative V →* PU H) (f g : V) :
    commutator φ g f = (commutator φ f g)⁻¹ := by
  set u := liftUnitary (φ (Multiplicative.ofAdd f))
  set w := liftUnitary (φ (Multiplicative.ofAdd g))
  have h := commutator_spec φ (puProj_liftUnitary (φ (Multiplicative.ofAdd f)))
    (puProj_liftUnitary (φ (Multiplicative.ofAdd g)))
  apply commutator_eq_of_eq φ (puProj_liftUnitary (φ (Multiplicative.ofAdd g)))
    (puProj_liftUnitary (φ (Multiplicative.ofAdd f)))
  rw [map_inv]
  calc w * u = (centralCircleHom H (commutator φ f g))⁻¹ *
        (centralCircleHom H (commutator φ f g) * (w * u)) := by group
    _ = (centralCircleHom H (commutator φ f g))⁻¹ * (u * w) := by rw [← h]

lemma commutator_add_left {V : Type u} [AddCommGroup V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (φ : Multiplicative V →* PU H) (f₁ f₂ g : V) :
    commutator φ (f₁ + f₂) g = commutator φ f₁ g * commutator φ f₂ g := by
  set u₁ := liftUnitary (φ (Multiplicative.ofAdd f₁))
  set u₂ := liftUnitary (φ (Multiplicative.ofAdd f₂))
  set w := liftUnitary (φ (Multiplicative.ofAdd g))
  have hu12 : puProj H (u₁ * u₂) = φ (Multiplicative.ofAdd (f₁ + f₂)) := by
    rw [map_mul, puProj_liftUnitary, puProj_liftUnitary, ← map_mul, ← ofAdd_add]
  have h1 := commutator_spec φ (puProj_liftUnitary (φ (Multiplicative.ofAdd f₁)))
    (puProj_liftUnitary (φ (Multiplicative.ofAdd g)))
  have h2 := commutator_spec φ (puProj_liftUnitary (φ (Multiplicative.ofAdd f₂)))
    (puProj_liftUnitary (φ (Multiplicative.ofAdd g)))
  apply commutator_eq_of_eq φ hu12 (puProj_liftUnitary (φ (Multiplicative.ofAdd g)))
  rw [map_mul]
  calc u₁ * u₂ * w = u₁ * (u₂ * w) := mul_assoc _ _ _
    _ = u₁ * (centralCircleHom H (commutator φ f₂ g) * (w * u₂)) := by rw [h2]
    _ = centralCircleHom H (commutator φ f₂ g) * (u₁ * w * u₂) := by
        rw [← mul_assoc, ← centralCircleHom_mul_comm, mul_assoc, mul_assoc]
    _ = centralCircleHom H (commutator φ f₂ g) *
        (centralCircleHom H (commutator φ f₁ g) * (w * u₁) * u₂) := by rw [h1]
    _ = centralCircleHom H (commutator φ f₁ g) * centralCircleHom H (commutator φ f₂ g) *
        (w * (u₁ * u₂)) := by
        rw [← map_mul, mul_comm (commutator φ f₁ g), map_mul]
        simp only [mul_assoc]

lemma commutator_add_right {V : Type u} [AddCommGroup V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (φ : Multiplicative V →* PU H) (f g₁ g₂ : V) :
    commutator φ f (g₁ + g₂) = commutator φ f g₁ * commutator φ f g₂ := by
  rw [commutator_swap, commutator_add_left, mul_inv, ← commutator_swap, ← commutator_swap, mul_comm]

lemma continuous_commutator_smul {V : Type u} [AddCommGroup V] [Module ℝ V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (φ : Multiplicative V →* PU H) (hφ : IsRaySOTContinuous φ) (f g : V) :
    Continuous (fun t : ℝ => commutator φ (t • f) g) := by
  set w := liftUnitary (φ (Multiplicative.ofAdd g))
  let Φ : unitary (H →L[ℂ] H) → unitary (H →L[ℂ] H) := fun u => u * w * u⁻¹ * w⁻¹
  have hΦ_inv : ∀ u₁ u₂, puProj H u₁ = puProj H u₂ → Φ u₁ = Φ u₂ := by
    intro u₁ u₂ h
    obtain ⟨z, rfl⟩ := (puProj_eq_iff u₁ u₂).mp h
    simp only [Φ, mul_inv_rev]
    exact comm_central' _ u₂ w (fun a => centralCircleHom_mul_comm z a)
  let Ψ : PU H → unitary (H →L[ℂ] H) := Quotient.lift Φ (fun a b h => hΦ_inv a b (Quotient.sound h))
  have hΦ_cont : @Continuous _ _ (unitarySOT H) (unitarySOT H) Φ := by
    letI : TopologicalSpace (unitary (H →L[ℂ] H)) := unitarySOT H
    have hid : @Continuous _ _ (unitarySOT H) (unitarySOT H) id := continuous_id
    exact continuous_unitarySOT_mul
      (continuous_unitarySOT_mul (continuous_unitarySOT_mul hid (continuous_unitarySOT_const w))
        (continuous_unitarySOT_inv hid))
      (continuous_unitarySOT_const w⁻¹)
  have hΨ_cont : @Continuous _ _ (puSOT H) (unitarySOT H) Ψ := by
    letI : TopologicalSpace (unitary (H →L[ℂ] H)) := unitarySOT H
    letI : TopologicalSpace (PU H) := puSOT H
    exact continuous_coinduced_dom.mpr hΦ_cont
  have hcomp : @Continuous _ _ _ (unitarySOT H)
      (fun t : ℝ => Ψ (φ (Multiplicative.ofAdd (t • f)))) := by
    letI : TopologicalSpace (unitary (H →L[ℂ] H)) := unitarySOT H
    letI : TopologicalSpace (PU H) := puSOT H
    exact hΨ_cont.comp (hφ f)
  have heq : (fun t : ℝ => Ψ (φ (Multiplicative.ofAdd (t • f)))) =
      (fun t : ℝ => centralCircleHom H (commutator φ (t • f) g)) := by
    funext t
    set u := liftUnitary (φ (Multiplicative.ofAdd (t • f)))
    have hu : puProj H u = φ (Multiplicative.ofAdd (t • f)) := puProj_liftUnitary _
    rw [← hu]
    change u * w * u⁻¹ * w⁻¹ = centralCircleHom H (commutator φ (t • f) g)
    have hsp : u * w = centralCircleHom H (commutator φ (t • f) g) * (w * u) :=
      commutator_spec φ hu (puProj_liftUnitary (φ (Multiplicative.ofAdd g)))
    rw [hsp]
    group
  rw [heq] at hcomp
  exact continuous_of_centralCircleHom_unitarySOT hcomp

def commutatorRayHom {V : Type u} [AddCommGroup V] [Module ℝ V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (φ : Multiplicative V →* PU H) (f g : V) : Multiplicative ℝ →* Circle where
  toFun t := commutator φ (Multiplicative.toAdd t • f) g
  map_one' := by
    change commutator φ ((0 : ℝ) • f) g = 1
    rw [zero_smul]
    have h := commutator_add_left φ 0 0 g
    rw [add_zero] at h
    exact mul_eq_right.mp h.symm
  map_mul' t s := by
    change commutator φ ((Multiplicative.toAdd t + Multiplicative.toAdd s) • f) g = _
    rw [add_smul, commutator_add_left]

def omegaFun {V : Type u} [AddCommGroup V] [Module ℝ V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (φ : Multiplicative V →* PU H) (hφ : IsRaySOTContinuous φ) (f g : V) : ℝ :=
  Classical.choose (exists_unique_exp_of_continuous_hom (commutatorRayHom φ f g)
    (continuous_commutator_smul φ hφ f g))

lemma omegaFun_spec {V : Type u} [AddCommGroup V] [Module ℝ V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (φ : Multiplicative V →* PU H) (hφ : IsRaySOTContinuous φ) (f g : V) (t : ℝ) :
    commutator φ (t • f) g = Circle.exp (omegaFun φ hφ f g * t) :=
  (Classical.choose_spec (exists_unique_exp_of_continuous_hom (commutatorRayHom φ f g)
    (continuous_commutator_smul φ hφ f g))).1 t

lemma omegaFun_unique {V : Type u} [AddCommGroup V] [Module ℝ V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (φ : Multiplicative V →* PU H) (hφ : IsRaySOTContinuous φ) (f g : V) {a : ℝ}
    (ha : ∀ t : ℝ, commutator φ (t • f) g = Circle.exp (a * t)) :
    a = omegaFun φ hφ f g :=
  (Classical.choose_spec (exists_unique_exp_of_continuous_hom (commutatorRayHom φ f g)
    (continuous_commutator_smul φ hφ f g))).2 a ha

lemma omegaFun_self {V : Type u} [AddCommGroup V] [Module ℝ V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (φ : Multiplicative V →* PU H) (hφ : IsRaySOTContinuous φ) (f : V) :
    omegaFun φ hφ f f = 0 := by
  have h1 : ∀ n : ℕ, n ≠ 0 → Circle.exp (omegaFun φ hφ f f / n) = 1 := by
    intro n hn
    have hmul : commutator φ ((n : ℝ)⁻¹ • f) f = 1 := by
      have hf : f = n • ((n : ℝ)⁻¹ • f) := by
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]
      have hpow : ∀ k : ℕ, commutator φ ((n : ℝ)⁻¹ • f) (k • ((n : ℝ)⁻¹ • f)) = 1 := by
        intro k
        induction k with
        | zero =>
          simp only [zero_smul]
          have h := commutator_add_right φ ((n : ℝ)⁻¹ • f) 0 0
          rw [add_zero] at h
          exact mul_eq_right.mp h.symm
        | succ k ih =>
          rw [succ_nsmul, commutator_add_right, ih, commutator_self, mul_one]
      have h3 := hpow n
      rwa [← hf] at h3
    have h2 := omegaFun_spec φ hφ f f ((n : ℝ)⁻¹)
    rw [hmul, ← div_eq_mul_inv] at h2
    exact h2.symm
  by_contra hne
  obtain ⟨n, hn⟩ := exists_nat_gt (|omegaFun φ hφ f f| / Real.pi)
  let m : ℕ := n + 1
  have hm0 : m ≠ 0 := Nat.succ_ne_zero n
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlt : |omegaFun φ hφ f f / m| < Real.pi := by
    rw [abs_div, abs_of_pos hm_pos, div_lt_iff₀ hm_pos]
    have : |omegaFun φ hφ f f| < n * Real.pi := (div_lt_iff₀ Real.pi_pos).mp hn
    have : (n : ℝ) < m := by simp [m]
    nlinarith [Real.pi_pos]
  have heq : omegaFun φ hφ f f / m = 0 := arg_eq_of_exp_eq hlt (by simp [Real.pi_pos]) (by rw [h1 m hm0, Circle.exp_zero])
  have : omegaFun φ hφ f f = 0 := (div_eq_zero_iff.mp heq).resolve_right (ne_of_gt hm_pos)
  exact hne this

lemma omegaFun_add_left {V : Type u} [AddCommGroup V] [Module ℝ V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (φ : Multiplicative V →* PU H) (hφ : IsRaySOTContinuous φ) (f₁ f₂ g : V) :
    omegaFun φ hφ (f₁ + f₂) g = omegaFun φ hφ f₁ g + omegaFun φ hφ f₂ g := by
  symm
  apply omegaFun_unique φ hφ (f₁ + f₂) g
  intro t
  rw [smul_add, commutator_add_left, omegaFun_spec, omegaFun_spec, add_mul, Circle.exp_add]

lemma omegaFun_smul_left {V : Type u} [AddCommGroup V] [Module ℝ V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (φ : Multiplicative V →* PU H) (hφ : IsRaySOTContinuous φ) (r : ℝ) (f g : V) :
    omegaFun φ hφ (r • f) g = r * omegaFun φ hφ f g := by
  symm
  apply omegaFun_unique φ hφ (r • f) g
  intro t
  rw [smul_smul, omegaFun_spec φ hφ]
  congr 1; ring

lemma omegaFun_add_right {V : Type u} [AddCommGroup V] [Module ℝ V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (φ : Multiplicative V →* PU H) (hφ : IsRaySOTContinuous φ) (f g₁ g₂ : V) :
    omegaFun φ hφ f (g₁ + g₂) = omegaFun φ hφ f g₁ + omegaFun φ hφ f g₂ := by
  symm
  apply omegaFun_unique φ hφ f (g₁ + g₂)
  intro t
  rw [commutator_add_right, omegaFun_spec, omegaFun_spec, add_mul, Circle.exp_add]

lemma omegaFun_swap {V : Type u} [AddCommGroup V] [Module ℝ V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (φ : Multiplicative V →* PU H) (hφ : IsRaySOTContinuous φ) (f g : V) :
    omegaFun φ hφ g f = -omegaFun φ hφ f g := by
  have h := omegaFun_self φ hφ (f + g)
  rw [omegaFun_add_left, omegaFun_add_right, omegaFun_add_right,
    omegaFun_self, omegaFun_self] at h
  linarith

lemma omegaFun_smul_right {V : Type u} [AddCommGroup V] [Module ℝ V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (φ : Multiplicative V →* PU H) (hφ : IsRaySOTContinuous φ) (r : ℝ) (f g : V) :
    omegaFun φ hφ f (r • g) = r * omegaFun φ hφ f g := by
  rw [← neg_neg (omegaFun φ hφ f (r • g)), ← omegaFun_swap, omegaFun_smul_left, omegaFun_swap]
  ring

def omegaForm {V : Type u} [AddCommGroup V] [Module ℝ V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (φ : Multiplicative V →* PU H) (hφ : IsRaySOTContinuous φ) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ where
  toFun f :=
    { toFun := fun g => omegaFun φ hφ f g
      map_add' := fun g₁ g₂ => omegaFun_add_right φ hφ f g₁ g₂
      map_smul' := fun r g => omegaFun_smul_right φ hφ r f g }
  map_add' f₁ f₂ := by
    ext g; exact omegaFun_add_left φ hφ f₁ f₂ g
  map_smul' r f := by
    ext g; exact omegaFun_smul_left φ hφ r f g

lemma omegaForm_isAlternating {V : Type u} [AddCommGroup V] [Module ℝ V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (φ : Multiplicative V →* PU H) (hφ : IsRaySOTContinuous φ) :
    IsAlternating (omegaForm φ hφ) :=
  fun f => omegaFun_self φ hφ f

lemma commutator_eq_exp_omegaForm {V : Type u} [AddCommGroup V] [Module ℝ V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (φ : Multiplicative V →* PU H) (hφ : IsRaySOTContinuous φ) (f g : V) :
    commutator φ f g = Circle.exp (omegaForm φ hφ f g) := by
  have h := omegaFun_spec φ hφ f g 1
  rw [one_smul, mul_one] at h
  exact h

lemma omega_unique_of_isWeylLift {V : Type u} [AddCommGroup V] [Module ℝ V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (φ : Multiplicative V →* PU H) (hφ : IsRaySOTContinuous φ)
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (W : V → unitary (H →L[ℂ] H)) (hW : IsWeylLift φ ω W) :
    ω = omegaForm φ hφ := by
  ext f g
  apply omegaFun_unique φ hφ f g
  intro t
  have h1 := hW.2.2.2 (t • f) g
  have h2 : W (t • f) * W g =
      centralCircleHom H (Circle.exp (ω f g * t)) * (W g * W (t • f)) := by
    apply Subtype.ext
    rw [centralCircleHom_mul_apply, Circle.coe_exp, h1]
    congr 2
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    push_cast; ring
  exact commutator_eq_of_eq φ (hW.1 (t • f)) (hW.1 g) h2

/-! Section 5: Lifting a continuous 1-parameter subgroup ℝ → PU(H) to U(H) -/

set_option maxHeartbeats 2000000 in
lemma extend_dyadic_unitary
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (γ : Multiplicative ℝ →* PU H)
    (ξ₀ : H) (hξ₀ : ‖ξ₀‖ = 1)
    (δ ε : ℝ) (hδ_pos : 0 < δ) (hε_pos : 0 < ε)
    (u₀ : ℝ → unitary (H →L[ℂ] H))
    (hu₀_proj : ∀ t : ℝ, |t| < δ → puProj H (u₀ t) = γ (Multiplicative.ofAdd t))
    (hu₀_contAt : ∀ t : ℝ, |t| < δ → @ContinuousAt ℝ _ _ (unitarySOT H) u₀ t)
    (Udyad : ℤ → ℕ → unitary (H →L[ℂ] H))
    (hUdyad_scale : ∀ (k : ℤ) (n d : ℕ), Udyad ((2 : ℤ) ^ d * k) (n + d) = Udyad k n)
    (hUdyad_add : ∀ (k₁ k₂ : ℤ) (n : ℕ), Udyad k₁ n * Udyad k₂ n = Udyad (k₁ + k₂) n)
    (hUdyad_inv : ∀ (k : ℤ) (n : ℕ), (Udyad k n)⁻¹ = Udyad (-k) n)
    (hUdyad_proj : ∀ (k : ℤ) (n : ℕ), puProj H (Udyad k n) = γ (Multiplicative.ofAdd ((k : ℝ) * ε / 2 ^ n)))
    (hUdyad_unif : ∀ (ξ : H) (η : ℝ), 0 < η → ∃ r > 0, ∀ (k : ℤ) (n : ℕ),
      |(k : ℝ) * ε / 2 ^ n| < r → ‖(Udyad k n : H →L[ℂ] H) ξ - ξ‖ < η) :
    ∃ U : Multiplicative ℝ →* unitary (H →L[ℂ] H),
      (∀ t : ℝ, puProj H (U (Multiplicative.ofAdd t)) = γ (Multiplicative.ofAdd t)) ∧
      @Continuous ℝ _ _ (unitarySOT H) (fun t => U (Multiplicative.ofAdd t)) := by
  let dseq : ℝ → ℕ → ℤ := fun t n => Int.floor (t * 2 ^ n / ε)
  have hdseq_dist : ∀ t : ℝ, ∀ n : ℕ, |(dseq t n : ℝ) * ε / 2 ^ n - t| ≤ ε / 2 ^ n := by
    intro t n
    have h1 : (dseq t n : ℝ) ≤ t * 2 ^ n / ε := Int.floor_le _
    have h2 : t * 2 ^ n / ε - 1 < (dseq t n : ℝ) := by linarith [Int.lt_floor_add_one (t * 2 ^ n / ε)]
    rw [abs_le]
    have hmul1 : (dseq t n : ℝ) * ε / 2 ^ n ≤ t := by
      calc (dseq t n : ℝ) * ε / 2 ^ n ≤ (t * 2 ^ n / ε) * ε / 2 ^ n := by gcongr
        _ = t := by field_simp
    have hmul2 : t - ε / 2 ^ n < (dseq t n : ℝ) * ε / 2 ^ n := by
      calc t - ε / 2 ^ n = (t * 2 ^ n / ε - 1) * ε / 2 ^ n := by field_simp
        _ < (dseq t n : ℝ) * ε / 2 ^ n := by gcongr
    constructor <;> linarith
  have hUdyad_diff_norm : ∀ (k₁ : ℤ) (n₁ : ℕ) (k₂ : ℤ) (n₂ : ℕ) (ξ : H),
      ∃ (k : ℤ) (n : ℕ),
        (k : ℝ) * ε / 2 ^ n = (k₁ : ℝ) * ε / 2 ^ n₁ - (k₂ : ℝ) * ε / 2 ^ n₂ ∧
        ‖(Udyad k₁ n₁ : H →L[ℂ] H) ξ - (Udyad k₂ n₂ : H →L[ℂ] H) ξ‖ =
          ‖(Udyad k n : H →L[ℂ] H) ξ - ξ‖ := by
    intro k₁ n₁ k₂ n₂ ξ
    let n : ℕ := max n₁ n₂
    let k₁' : ℤ := (2 : ℤ) ^ (n - n₁) * k₁
    let k₂' : ℤ := (2 : ℤ) ^ (n - n₂) * k₂
    have h1 : Udyad k₁' n = Udyad k₁ n₁ := by
      have := hUdyad_scale k₁ n₁ (n - n₁)
      rwa [Nat.add_sub_of_le (le_max_left _ _)] at this
    have h2 : Udyad k₂' n = Udyad k₂ n₂ := by
      have := hUdyad_scale k₂ n₂ (n - n₂)
      rwa [Nat.add_sub_of_le (le_max_right _ _)] at this
    refine ⟨k₁' - k₂', n, ?_, ?_⟩
    · have hv1 : (k₁' : ℝ) * ε / 2 ^ n = (k₁ : ℝ) * ε / 2 ^ n₁ := by
        have hn1 : n₁ ≤ n := le_max_left _ _
        have hp : (2 : ℝ) ^ n = 2 ^ (n - n₁) * 2 ^ n₁ := by rw [← pow_add]; congr 1; omega
        simp only [k₁', Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
        rw [hp, mul_assoc, mul_div_mul_left _ _ (by positivity)]
      have hv2 : (k₂' : ℝ) * ε / 2 ^ n = (k₂ : ℝ) * ε / 2 ^ n₂ := by
        have hn1 : n₂ ≤ n := le_max_right _ _
        have hp : (2 : ℝ) ^ n = 2 ^ (n - n₂) * 2 ^ n₂ := by rw [← pow_add]; congr 1; omega
        simp only [k₂', Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
        rw [hp, mul_assoc, mul_div_mul_left _ _ (by positivity)]
      rw [Int.cast_sub, sub_mul, sub_div, hv1, hv2]
    · rw [← h1, ← h2]
      calc ‖(Udyad k₁' n : H →L[ℂ] H) ξ - (Udyad k₂' n : H →L[ℂ] H) ξ‖
          = ‖(((Udyad k₂' n)⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ((Udyad k₁' n : H →L[ℂ] H) ξ - (Udyad k₂' n : H →L[ℂ] H) ξ)‖ :=
            (unitary_norm_apply _ _).symm
        _ = ‖(((Udyad k₂' n)⁻¹ * Udyad k₁' n : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ - ξ‖ := by
            rw [map_sub, unitary_coe_inv_mul]; rfl
        _ = ‖(Udyad (k₁' - k₂') n : H →L[ℂ] H) ξ - ξ‖ := by
            rw [hUdyad_inv, hUdyad_add, show -k₂' + k₁' = k₁' - k₂' by omega]
  have hcauchy : ∀ (t : ℝ) (ξ : H), CauchySeq (fun n => (Udyad (dseq t n) n : H →L[ℂ] H) ξ) := by
    intro t ξ
    rw [Metric.cauchySeq_iff]
    intro η hη
    obtain ⟨r, hr_pos, hr⟩ := hUdyad_unif ξ η hη
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * ε / r)
    refine ⟨N, fun n₁ hn₁ n₂ hn₂ => ?_⟩
    rw [dist_eq_norm]
    obtain ⟨k, n, hval, hnorm⟩ := hUdyad_diff_norm (dseq t n₁) n₁ (dseq t n₂) n₂ ξ
    rw [hnorm]
    apply hr k n
    rw [hval]
    have hd1 := hdseq_dist t n₁
    have hd2 := hdseq_dist t n₂
    have hpow1 : ε / 2 ^ n₁ < r / 2 := by
      have h1 : (N : ℝ) < (2 : ℝ) ^ n₁ := by
        have : (n₁ : ℝ) < (2 : ℝ) ^ n₁ := by exact_mod_cast Nat.lt_two_pow_self
        have : (N : ℝ) ≤ n₁ := by exact_mod_cast hn₁
        linarith
      rw [div_lt_iff₀ (by positivity)]
      have : 2 * ε / r < 2 ^ n₁ := lt_trans hN h1
      have : 2 * ε < 2 ^ n₁ * r := (div_lt_iff₀ hr_pos).mp this
      linarith
    have hpow2 : ε / 2 ^ n₂ < r / 2 := by
      have h1 : (N : ℝ) < (2 : ℝ) ^ n₂ := by
        have : (n₂ : ℝ) < (2 : ℝ) ^ n₂ := by exact_mod_cast Nat.lt_two_pow_self
        have : (N : ℝ) ≤ n₂ := by exact_mod_cast hn₂
        linarith
      rw [div_lt_iff₀ (by positivity)]
      have : 2 * ε / r < 2 ^ n₂ := lt_trans hN h1
      have : 2 * ε < 2 ^ n₂ * r := (div_lt_iff₀ hr_pos).mp this
      linarith
    calc |(dseq t n₁ : ℝ) * ε / 2 ^ n₁ - (dseq t n₂ : ℝ) * ε / 2 ^ n₂|
        = |((dseq t n₁ : ℝ) * ε / 2 ^ n₁ - t) - ((dseq t n₂ : ℝ) * ε / 2 ^ n₂ - t)| := by ring_nf
      _ ≤ |(dseq t n₁ : ℝ) * ε / 2 ^ n₁ - t| + |(dseq t n₂ : ℝ) * ε / 2 ^ n₂ - t| := abs_sub _ _
      _ ≤ ε / 2 ^ n₁ + ε / 2 ^ n₂ := add_le_add hd1 hd2
      _ < r / 2 + r / 2 := add_lt_add hpow1 hpow2
      _ = r := add_halves r
  let Ufun : ℝ → H → H := fun t ξ =>
    Classical.choose (cauchySeq_tendsto_of_complete (hcauchy t ξ))
  have hUfun_tendsto : ∀ t ξ,
      Filter.Tendsto (fun n => (Udyad (dseq t n) n : H →L[ℂ] H) ξ) Filter.atTop (nhds (Ufun t ξ)) :=
    fun t ξ => Classical.choose_spec (cauchySeq_tendsto_of_complete (hcauchy t ξ))
  have hUfun_tendsto_any : ∀ (t : ℝ) (ξ : H) (k : ℕ → ℤ) (m : ℕ → ℕ),
      Filter.Tendsto (fun j => (k j : ℝ) * ε / 2 ^ (m j)) Filter.atTop (nhds t) →
      Filter.Tendsto (fun j => (Udyad (k j) (m j) : H →L[ℂ] H) ξ) Filter.atTop (nhds (Ufun t ξ)) := by
    intro t ξ k m hkm
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨r, hr_pos, hr⟩ := hUdyad_unif ξ (η / 2) (half_pos hη)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hUfun_tendsto t ξ) (η / 2) (half_pos hη)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hkm (r / 2) (half_pos hr_pos)
    obtain ⟨N₃, hN₃⟩ := exists_nat_gt (2 * ε / r)
    refine ⟨max N₂ (max N₁ N₃), fun j hj => ?_⟩
    let n : ℕ := max N₁ N₃
    have hj2 : N₂ ≤ j := le_trans (le_max_left _ _) hj
    have hn1 : N₁ ≤ n := le_max_left _ _
    have hn3 : N₃ ≤ n := le_max_right _ _
    have hd_dist : |(dseq t n : ℝ) * ε / 2 ^ n - t| < r / 2 := by
      have h1 : (N₃ : ℝ) < (2 : ℝ) ^ n := by
        have : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
        have : (N₃ : ℝ) ≤ n := by exact_mod_cast hn3
        linarith
      have h2 : ε / 2 ^ n < r / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        have : 2 * ε / r < 2 ^ n := lt_trans hN₃ h1
        have : 2 * ε < 2 ^ n * r := (div_lt_iff₀ hr_pos).mp this
        linarith
      exact lt_of_le_of_lt (hdseq_dist t n) h2
    have hkm_dist : |(k j : ℝ) * ε / 2 ^ (m j) - t| < r / 2 := by
      have h := hN₂ j hj2
      rwa [Real.dist_eq] at h
    obtain ⟨kd, nd, hval, hnorm⟩ := hUdyad_diff_norm (k j) (m j) (dseq t n) n ξ
    have hdiff1 : dist ((Udyad (k j) (m j) : H →L[ℂ] H) ξ) ((Udyad (dseq t n) n : H →L[ℂ] H) ξ) < η / 2 := by
      rw [dist_eq_norm, hnorm]
      apply hr kd nd
      rw [hval]
      calc |(k j : ℝ) * ε / 2 ^ (m j) - (dseq t n : ℝ) * ε / 2 ^ n|
          = |((k j : ℝ) * ε / 2 ^ (m j) - t) - ((dseq t n : ℝ) * ε / 2 ^ n - t)| := by ring_nf
        _ ≤ |(k j : ℝ) * ε / 2 ^ (m j) - t| + |(dseq t n : ℝ) * ε / 2 ^ n - t| := abs_sub _ _
        _ < r / 2 + r / 2 := add_lt_add hkm_dist hd_dist
        _ = r := add_halves r
    have hdiff2 : dist ((Udyad (dseq t n) n : H →L[ℂ] H) ξ) (Ufun t ξ) < η / 2 := hN₁ n hn1
    calc dist ((Udyad (k j) (m j) : H →L[ℂ] H) ξ) (Ufun t ξ)
        ≤ dist ((Udyad (k j) (m j) : H →L[ℂ] H) ξ) ((Udyad (dseq t n) n : H →L[ℂ] H) ξ) +
          dist ((Udyad (dseq t n) n : H →L[ℂ] H) ξ) (Ufun t ξ) := dist_triangle _ _ _
      _ < η / 2 + η / 2 := add_lt_add hdiff1 hdiff2
      _ = η := add_halves η
  have hUfun_add_vec : ∀ t ξ η, Ufun t (ξ + η) = Ufun t ξ + Ufun t η := by
    intro t ξ η
    have h1 := (hUfun_tendsto t ξ).add (hUfun_tendsto t η)
    have h2 := hUfun_tendsto t (ξ + η)
    simp_rw [map_add] at h2
    exact tendsto_nhds_unique h2 h1
  have hUfun_smul_vec : ∀ t (c : ℂ) ξ, Ufun t (c • ξ) = c • Ufun t ξ := by
    intro t c ξ
    have h1 := (hUfun_tendsto t ξ).const_smul c
    have h2 := hUfun_tendsto t (c • ξ)
    simp_rw [map_smul] at h2
    exact tendsto_nhds_unique h2 h1
  have hUfun_norm : ∀ t ξ, ‖Ufun t ξ‖ = ‖ξ‖ := by
    intro t ξ
    have h1 := (hUfun_tendsto t ξ).norm
    simp_rw [unitary_norm_apply] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hUdyad_zero : ∀ n, Udyad 0 n = 1 := by
    intro n
    have h := hUdyad_add 0 0 n
    rw [add_zero] at h
    have h' := congrArg (· * (Udyad 0 n)⁻¹) h
    simpa using h'
  have hUfun_zero : ∀ ξ, Ufun 0 ξ = ξ := by
    intro ξ
    have h := hUfun_tendsto 0 ξ
    have h0 : ∀ n, dseq 0 n = 0 := by intro n; simp [dseq]
    simp_rw [h0] at h
    have h1 : ∀ n, (Udyad 0 n : H →L[ℂ] H) ξ = ξ := by
      intro n; rw [hUdyad_zero n]; rfl
    simp_rw [h1] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hUfun_add_time : ∀ t s ξ, Ufun (t + s) ξ = Ufun t (Ufun s ξ) := by
    intro t s ξ
    have hsum_tendsto : Filter.Tendsto (fun n => ((dseq t n + dseq s n : ℤ) : ℝ) * ε / 2 ^ n)
        Filter.atTop (nhds (t + s)) := by
      have ht : Filter.Tendsto (fun n => (dseq t n : ℝ) * ε / 2 ^ n) Filter.atTop (nhds t) := by
        rw [Metric.tendsto_atTop]
        intro η hη
        obtain ⟨N, hN⟩ := exists_nat_gt (ε / η)
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq]
        have h1 : (N : ℝ) < (2 : ℝ) ^ n := by
          have : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
          have : (N : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        have h2 : ε / 2 ^ n < η := by
          rw [div_lt_iff₀ (by positivity)]
          have h9 := (div_lt_iff₀ hη).mp (lt_trans hN h1)
          linarith
        exact lt_of_le_of_lt (hdseq_dist t n) h2
      have hs : Filter.Tendsto (fun n => (dseq s n : ℝ) * ε / 2 ^ n) Filter.atTop (nhds s) := by
        rw [Metric.tendsto_atTop]
        intro η hη
        obtain ⟨N, hN⟩ := exists_nat_gt (ε / η)
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq]
        have h1 : (N : ℝ) < (2 : ℝ) ^ n := by
          have : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
          have : (N : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        have h2 : ε / 2 ^ n < η := by
          rw [div_lt_iff₀ (by positivity)]
          have h9 := (div_lt_iff₀ hη).mp (lt_trans hN h1)
          linarith
        exact lt_of_le_of_lt (hdseq_dist s n) h2
      have hadd := ht.add hs
      convert hadd using 1
      funext n; push_cast; ring
    have hL := hUfun_tendsto_any (t + s) ξ (fun n => dseq t n + dseq s n) id hsum_tendsto
    have hR : Filter.Tendsto (fun n => (Udyad (dseq t n + dseq s n) n : H →L[ℂ] H) ξ)
        Filter.atTop (nhds (Ufun t (Ufun s ξ))) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hUfun_tendsto s ξ) (η / 2) (half_pos hη)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hUfun_tendsto t (Ufun s ξ)) (η / 2) (half_pos hη)
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      rw [dist_eq_norm, ← hUdyad_add]
      change ‖(Udyad (dseq t n) n : H →L[ℂ] H) ((Udyad (dseq s n) n : H →L[ℂ] H) ξ) -
        Ufun t (Ufun s ξ)‖ < η
      have h1 : ‖(Udyad (dseq t n) n : H →L[ℂ] H) ((Udyad (dseq s n) n : H →L[ℂ] H) ξ) -
          (Udyad (dseq t n) n : H →L[ℂ] H) (Ufun s ξ)‖ < η / 2 := by
        rw [← map_sub, unitary_norm_apply, ← dist_eq_norm]
        exact hN₁ n (le_trans (le_max_left _ _) hn)
      have h2 : ‖(Udyad (dseq t n) n : H →L[ℂ] H) (Ufun s ξ) - Ufun t (Ufun s ξ)‖ < η / 2 := by
        rw [← dist_eq_norm]
        exact hN₂ n (le_trans (le_max_right _ _) hn)
      calc ‖(Udyad (dseq t n) n : H →L[ℂ] H) ((Udyad (dseq s n) n : H →L[ℂ] H) ξ) - Ufun t (Ufun s ξ)‖
          = ‖((Udyad (dseq t n) n : H →L[ℂ] H) ((Udyad (dseq s n) n : H →L[ℂ] H) ξ) -
              (Udyad (dseq t n) n : H →L[ℂ] H) (Ufun s ξ)) +
             ((Udyad (dseq t n) n : H →L[ℂ] H) (Ufun s ξ) - Ufun t (Ufun s ξ))‖ := by
            congr 1; abel
        _ ≤ ‖(Udyad (dseq t n) n : H →L[ℂ] H) ((Udyad (dseq s n) n : H →L[ℂ] H) ξ) -
              (Udyad (dseq t n) n : H →L[ℂ] H) (Ufun s ξ)‖ +
            ‖(Udyad (dseq t n) n : H →L[ℂ] H) (Ufun s ξ) - Ufun t (Ufun s ξ)‖ := norm_add_le _ _
        _ < η / 2 + η / 2 := add_lt_add h1 h2
        _ = η := add_halves η
    exact tendsto_nhds_unique hL hR
  let Uclm : ℝ → (H →L[ℂ] H) := fun t =>
    LinearMap.mkContinuous
      { toFun := Ufun t
        map_add' := hUfun_add_vec t
        map_smul' := hUfun_smul_vec t }
      1 (fun ξ => by simp [hUfun_norm])
  have hUclm_mem : ∀ t : ℝ, Uclm t ∈ unitary (H →L[ℂ] H) := by
    intro t
    apply unitary_of_isometry_inv (Uclm t) (Uclm (-t))
    · ext ξ; change Ufun t (Ufun (-t) ξ) = ξ; rw [← hUfun_add_time, add_neg_cancel, hUfun_zero]
    · ext ξ; change Ufun (-t) (Ufun t ξ) = ξ; rw [← hUfun_add_time, neg_add_cancel, hUfun_zero]
    · intro ξ; exact hUfun_norm t ξ
  let U : Multiplicative ℝ →* unitary (H →L[ℂ] H) :=
    { toFun := fun t => ⟨Uclm (Multiplicative.toAdd t), hUclm_mem _⟩
      map_one' := by
        apply Subtype.ext; ext ξ
        exact hUfun_zero ξ
      map_mul' := fun t s => by
        apply Subtype.ext; ext ξ
        exact hUfun_add_time (Multiplicative.toAdd t) (Multiplicative.toAdd s) ξ }
  have hU_cont : @Continuous ℝ _ _ (unitarySOT H) (fun t => U (Multiplicative.ofAdd t)) := by
    rw [continuous_unitarySOT_iff]
    intro ξ
    rw [Metric.continuous_iff]
    intro t₀ η hη
    obtain ⟨r, hr_pos, hr⟩ := hUdyad_unif ξ (η / 2) (half_pos hη)
    refine ⟨r / 2, half_pos hr_pos, fun t ht => ?_⟩
    rw [Real.dist_eq] at ht
    rw [dist_eq_norm]
    have hdiff : ‖Ufun t ξ - Ufun t₀ ξ‖ = ‖Ufun (t - t₀) ξ - ξ‖ := by
      calc ‖Ufun t ξ - Ufun t₀ ξ‖
          = ‖Uclm (-t₀) (Uclm t ξ - Uclm t₀ ξ)‖ := (hUfun_norm (-t₀) _).symm
        _ = ‖Uclm (-t₀) (Uclm t ξ) - Uclm (-t₀) (Uclm t₀ ξ)‖ := by rw [map_sub]
        _ = ‖Ufun (-t₀ + t) ξ - Ufun (-t₀ + t₀) ξ‖ := by
            change ‖Ufun (-t₀) (Ufun t ξ) - Ufun (-t₀) (Ufun t₀ ξ)‖ = _
            rw [← hUfun_add_time, ← hUfun_add_time]
        _ = ‖Ufun (t - t₀) ξ - ξ‖ := by rw [neg_add_cancel, hUfun_zero, neg_add_eq_sub]
    change ‖Ufun t ξ - Ufun t₀ ξ‖ < η
    rw [hdiff]
    have hd_tendsto : Filter.Tendsto (fun n => (dseq (t - t₀) n : ℝ) * ε / 2 ^ n)
        Filter.atTop (nhds (t - t₀)) := by
      rw [Metric.tendsto_atTop]
      intro η' hη'
      obtain ⟨N, hN⟩ := exists_nat_gt (ε / η')
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have h1 : (N : ℝ) < (2 : ℝ) ^ n := by
        have : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have h2 : ε / 2 ^ n < η' := by
        rw [div_lt_iff₀ (by positivity)]
        have h9 := (div_lt_iff₀ hη').mp (lt_trans hN h1)
        linarith
      exact lt_of_le_of_lt (hdseq_dist (t - t₀) n) h2
    have hev : ∀ᶠ n in Filter.atTop, ‖(Udyad (dseq (t - t₀) n) n : H →L[ℂ] H) ξ - ξ‖ ≤ η / 2 := by
      have hopen : IsOpen {x : ℝ | |x| < r} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hd_tendsto.eventually (hopen.mem_nhds (by show |t - t₀| < r; linarith))] with n hn
      exact le_of_lt (hr (dseq (t - t₀) n) n hn)
    have hlim : Filter.Tendsto (fun n => ‖(Udyad (dseq (t - t₀) n) n : H →L[ℂ] H) ξ - ξ‖)
        Filter.atTop (nhds ‖Ufun (t - t₀) ξ - ξ‖) :=
      ((hUfun_tendsto (t - t₀) ξ).sub tendsto_const_nhds).norm
    have hle : ‖Ufun (t - t₀) ξ - ξ‖ ≤ η / 2 := le_of_tendsto hlim hev
    linarith
  have hU_proj : ∀ t : ℝ, puProj H (U (Multiplicative.ofAdd t)) = γ (Multiplicative.ofAdd t) := by
    have hlocal : ∀ t : ℝ, |t| < δ / 2 → puProj H (U (Multiplicative.ofAdd t)) = γ (Multiplicative.ofAdd t) := by
      intro t ht
      have hd_tendsto : Filter.Tendsto (fun n => (dseq t n : ℝ) * ε / 2 ^ n) Filter.atTop (nhds t) := by
        rw [Metric.tendsto_atTop]
        intro η hη
        obtain ⟨N, hN⟩ := exists_nat_gt (ε / η)
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq]
        have h1 : (N : ℝ) < (2 : ℝ) ^ n := by
          have : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
          have : (N : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        have h2 : ε / 2 ^ n < η := by
          rw [div_lt_iff₀ (by positivity)]
          have h9 := (div_lt_iff₀ hη).mp (lt_trans hN h1)
          linarith
        exact lt_of_le_of_lt (hdseq_dist t n) h2
      have hsmall_ev : ∀ᶠ n in Filter.atTop, |(dseq t n : ℝ) * ε / 2 ^ n| < δ := by
        have hopen : IsOpen {x : ℝ | |x| < δ} := isOpen_lt continuous_abs continuous_const
        exact hd_tendsto.eventually (hopen.mem_nhds (by show |t| < δ; linarith))
      have hz_exists : ∀ n, |(dseq t n : ℝ) * ε / 2 ^ n| < δ →
          ∃ z : Circle, Udyad (dseq t n) n = centralCircleHom H z * u₀ ((dseq t n : ℝ) * ε / 2 ^ n) := by
        intro n hn
        rw [← puProj_eq_iff, hUdyad_proj, hu₀_proj _ hn]
      let zseq : ℕ → ℂ := fun n =>
        ⟪(u₀ ((dseq t n : ℝ) * ε / 2 ^ n) : H →L[ℂ] H) ξ₀,
         (Udyad (dseq t n) n : H →L[ℂ] H) ξ₀⟫_ℂ
      have hz_lim : Filter.Tendsto zseq Filter.atTop
          (nhds ⟪(u₀ t : H →L[ℂ] H) ξ₀, Ufun t ξ₀⟫_ℂ) := by
        have hu₀_lim : Filter.Tendsto (fun n => (u₀ ((dseq t n : ℝ) * ε / 2 ^ n) : H →L[ℂ] H) ξ₀)
            Filter.atTop (nhds ((u₀ t : H →L[ℂ] H) ξ₀)) :=
          ((continuousAt_unitarySOT_iff u₀ t).mp (hu₀_contAt t (by linarith)) ξ₀).tendsto.comp hd_tendsto
        exact hu₀_lim.inner (hUfun_tendsto t ξ₀)
      have hz_eq_ev : ∀ᶠ n in Filter.atTop,
          ∀ ξ : H, (Udyad (dseq t n) n : H →L[ℂ] H) ξ =
            zseq n • (u₀ ((dseq t n : ℝ) * ε / 2 ^ n) : H →L[ℂ] H) ξ := by
        filter_upwards [hsmall_ev] with n hn ξ
        obtain ⟨z, hz⟩ := hz_exists n hn
        have hzval : zseq n = (z : ℂ) := by
          simp only [zseq, hz, centralCircleHom_mul_apply, ContinuousLinearMap.smul_apply,
            inner_smul_right, inner_self_eq_norm_sq_to_K, unitary_norm_apply, hξ₀]
          simp
        rw [hzval, hz, centralCircleHom_mul_apply, ContinuousLinearMap.smul_apply]
      set zlim : ℂ := ⟪(u₀ t : H →L[ℂ] H) ξ₀, Ufun t ξ₀⟫_ℂ
      have hzlim_norm : ‖zlim‖ = 1 := by
        have hnorm_ev : ∀ᶠ n in Filter.atTop, ‖zseq n‖ = 1 := by
          filter_upwards [hsmall_ev] with n hn
          obtain ⟨z, hz⟩ := hz_exists n hn
          have hzval : zseq n = (z : ℂ) := by
            simp only [zseq, hz, centralCircleHom_mul_apply, ContinuousLinearMap.smul_apply,
              inner_smul_right, inner_self_eq_norm_sq_to_K, unitary_norm_apply, hξ₀]
            simp
          rw [hzval, Circle.norm_coe]
        exact tendsto_nhds_unique hz_lim.norm (tendsto_const_nhds.congr' (hnorm_ev.mono fun _ h => h.symm))
      let zc : Circle := ⟨zlim, by simp [Submonoid.unitSphere, hzlim_norm]⟩
      have hU_eq : U (Multiplicative.ofAdd t) = centralCircleHom H zc * u₀ t := by
        apply Subtype.ext; ext ξ
        have h1 : Filter.Tendsto (fun n => (Udyad (dseq t n) n : H →L[ℂ] H) ξ)
            Filter.atTop (nhds (Ufun t ξ)) := hUfun_tendsto t ξ
        have h2 : Filter.Tendsto (fun n => zseq n • (u₀ ((dseq t n : ℝ) * ε / 2 ^ n) : H →L[ℂ] H) ξ)
            Filter.atTop (nhds (zlim • (u₀ t : H →L[ℂ] H) ξ)) := by
          have hu₀_lim : Filter.Tendsto (fun n => (u₀ ((dseq t n : ℝ) * ε / 2 ^ n) : H →L[ℂ] H) ξ)
              Filter.atTop (nhds ((u₀ t : H →L[ℂ] H) ξ)) :=
            ((continuousAt_unitarySOT_iff u₀ t).mp (hu₀_contAt t (by linarith)) ξ).tendsto.comp hd_tendsto
          exact hz_lim.smul hu₀_lim
        have h1' : Filter.Tendsto (fun n => zseq n • (u₀ ((dseq t n : ℝ) * ε / 2 ^ n) : H →L[ℂ] H) ξ)
            Filter.atTop (nhds (Ufun t ξ)) :=
          h1.congr' (hz_eq_ev.mono fun n hn => hn ξ)
        exact tendsto_nhds_unique h1' h2
      rw [hU_eq, map_mul]
      have h1 : puProj H (centralCircleHom H zc) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr ⟨zc, rfl⟩
      rw [h1, one_mul, hu₀_proj t (by linarith)]
    intro t
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * |t| / δ)
    let m : ℕ := N + 1
    have hm_pos : (0 : ℝ) < m := by positivity
    have hlt : |t / m| < δ / 2 := by
      rw [abs_div, abs_of_pos hm_pos, div_lt_iff₀ hm_pos]
      have : 2 * |t| < N * δ := (div_lt_iff₀ hδ_pos).mp hN
      have : (N : ℝ) < m := by simp [m]
      nlinarith
    have h2 : t = m • (t / m) := by rw [nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hm_pos)]
    calc puProj H (U (Multiplicative.ofAdd t))
        = puProj H (U (Multiplicative.ofAdd (m • (t / m)))) := by rw [← h2]
      _ = (puProj H (U (Multiplicative.ofAdd (t / m)))) ^ m := by
          rw [ofAdd_nsmul, map_pow, map_pow]
      _ = (γ (Multiplicative.ofAdd (t / m))) ^ m := by rw [hlocal (t / m) hlt]
      _ = γ (Multiplicative.ofAdd t) := by rw [← map_pow, ← ofAdd_nsmul, ← h2]
  exact ⟨U, hU_proj, hU_cont⟩

set_option maxHeartbeats 4000000 in
lemma lift_one_param_subgroup
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (γ : Multiplicative ℝ →* PU H)
    (hγ : @Continuous ℝ (PU H) _ (puSOT H) (fun t => γ (Multiplicative.ofAdd t))) :
    ∃ U : Multiplicative ℝ →* unitary (H →L[ℂ] H),
      (∀ t : ℝ, puProj H (U (Multiplicative.ofAdd t)) = γ (Multiplicative.ofAdd t)) ∧
      @Continuous ℝ _ _ (unitarySOT H) (fun t => U (Multiplicative.ofAdd t)) := by
  obtain ⟨ξ₀, hξ₀⟩ := exists_unit_vector (H := H)
  -- Step 1: Open neighborhood O of 1 in PU(H) and continuous local section s : PU(H) → U(H)
  let innerU : unitary (H →L[ℂ] H) → ℂ := fun u => inner ℂ ξ₀ ((u : H →L[ℂ] H) ξ₀)
  let νU : unitary (H →L[ℂ] H) → ℝ := fun u => ‖innerU u‖
  have hinnerU_central : ∀ (z : Circle) (u : unitary (H →L[ℂ] H)),
      innerU (centralCircleHom H z * u) = (z : ℂ) * innerU u := by
    intro z u
    change ⟪ξ₀, (z : ℂ) • (u : H →L[ℂ] H) ξ₀⟫_ℂ = _
    rw [inner_smul_right]
  have hνU_inv : ∀ u₁ u₂, puProj H u₁ = puProj H u₂ → νU u₁ = νU u₂ := by
    intro u₁ u₂ h
    obtain ⟨z, rfl⟩ := (puProj_eq_iff u₁ u₂).mp h
    simp only [νU, hinnerU_central, norm_mul, Circle.norm_coe, one_mul]
  let ν : PU H → ℝ := Quotient.lift νU (fun a b h => hνU_inv a b (Quotient.sound h))
  have hinnerU_cont : @Continuous _ _ (unitarySOT H) _ innerU := by
    letI : TopologicalSpace (unitary (H →L[ℂ] H)) := unitarySOT H
    have hev : Continuous (fun u : unitary (H →L[ℂ] H) => (u : H →L[ℂ] H) ξ₀) :=
      (continuous_unitarySOT_iff id).mp continuous_id ξ₀
    exact continuous_const.inner hev
  have hνU_cont : @Continuous _ _ (unitarySOT H) _ νU := by
    letI : TopologicalSpace (unitary (H →L[ℂ] H)) := unitarySOT H
    exact hinnerU_cont.norm
  have hν_cont : @Continuous _ _ (puSOT H) _ ν := by
    letI : TopologicalSpace (unitary (H →L[ℂ] H)) := unitarySOT H
    letI : TopologicalSpace (PU H) := puSOT H
    exact continuous_coinduced_dom.mpr hνU_cont
  let O : Set (PU H) := ν ⁻¹' Set.Ioi 0
  have hO_open : @IsOpen (PU H) (puSOT H) O := by
    letI : TopologicalSpace (PU H) := puSOT H
    exact isOpen_Ioi.preimage hν_cont
  have h1_mem_O : (1 : PU H) ∈ O := by
    change 0 < ‖⟪ξ₀, (1 : H →L[ℂ] H) ξ₀⟫_ℂ‖
    change 0 < ‖⟪ξ₀, ξ₀⟫_ℂ‖
    rw [inner_self_eq_norm_sq_to_K, hξ₀]; simp
  let phaseU : unitary (H →L[ℂ] H) → Circle := fun u =>
    if h : innerU u ≠ 0 then
      ⟨(innerU u / (‖innerU u‖ : ℂ))⁻¹, by
        have hn : ‖innerU u‖ ≠ 0 := norm_ne_zero_iff.mpr h
        change (innerU u / (‖innerU u‖ : ℂ))⁻¹ ∈ Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, norm_inv, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _), div_self hn, inv_one]⟩
    else 1
  let secU : unitary (H →L[ℂ] H) → unitary (H →L[ℂ] H) := fun u => centralCircleHom H (phaseU u) * u
  have hsecU_inv : ∀ u₁ u₂, puProj H u₁ = puProj H u₂ → puProj H u₂ ∈ O → secU u₁ = secU u₂ := by
    intro u₁ u₂ h hu₂O
    obtain ⟨z, rfl⟩ := (puProj_eq_iff u₁ u₂).mp h
    have hne2 : innerU u₂ ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hu₂O)
    have hne1 : innerU (centralCircleHom H z * u₂) ≠ 0 := by
      rw [hinnerU_central]; exact mul_ne_zero (Circle.coe_ne_zero z) hne2
    have hnorm1 : ‖innerU (centralCircleHom H z * u₂)‖ = ‖innerU u₂‖ := by
      rw [hinnerU_central, norm_mul, Circle.norm_coe, one_mul]
    have hphase : phaseU (centralCircleHom H z * u₂) = z⁻¹ * phaseU u₂ := by
      have hp1 : phaseU (centralCircleHom H z * u₂) = ⟨(innerU (centralCircleHom H z * u₂) /
          (‖innerU (centralCircleHom H z * u₂)‖ : ℂ))⁻¹, _⟩ := dif_pos hne1
      have hp2 : phaseU u₂ = ⟨(innerU u₂ / (‖innerU u₂‖ : ℂ))⁻¹, _⟩ := dif_pos hne2
      apply Circle.ext
      rw [Circle.coe_mul, Circle.coe_inv, hp1, hp2]
      change (innerU (centralCircleHom H z * u₂) / (‖innerU (centralCircleHom H z * u₂)‖ : ℂ))⁻¹ =
        (z : ℂ)⁻¹ * (innerU u₂ / (‖innerU u₂‖ : ℂ))⁻¹
      rw [hnorm1, hinnerU_central, mul_div_assoc, mul_inv]
    simp only [secU, hphase, map_mul, map_inv]
    have hcc : centralCircleHom H (phaseU u₂) * centralCircleHom H z =
        centralCircleHom H z * centralCircleHom H (phaseU u₂) := (centralCircleHom_mul_comm z _).symm
    calc _ = (centralCircleHom H z)⁻¹ * (centralCircleHom H (phaseU u₂) * centralCircleHom H z) * u₂ := by
          group
      _ = _ := by rw [hcc]; group
  let sec : PU H → unitary (H →L[ℂ] H) := fun p => secU (liftUnitary p)
  have hsec_proj : ∀ u, puProj H u ∈ O → sec (puProj H u) = secU u := by
    intro u huO
    simp only [sec]
    exact hsecU_inv (liftUnitary (puProj H u)) u (puProj_liftUnitary (puProj H u)) huO
  have hpuProj_sec : ∀ p ∈ O, puProj H (sec p) = p := by
    intro p _
    simp only [sec, secU, map_mul]
    have h1 : puProj H (centralCircleHom H (phaseU (liftUnitary p))) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨phaseU (liftUnitary p), rfl⟩
    rw [h1, one_mul, puProj_liftUnitary]
  have hsec_one : sec 1 = 1 := by
    have h1 : puProj H (1 : unitary (H →L[ℂ] H)) = 1 := map_one _
    rw [← h1, hsec_proj 1 (by rwa [h1])]
    have hinner1 : innerU 1 = 1 := by
      change ⟪ξ₀, ξ₀⟫_ℂ = 1
      rw [inner_self_eq_norm_sq_to_K, hξ₀]; simp
    have hphase1 : phaseU 1 = 1 := by
      apply Subtype.ext
      simp [phaseU, hinner1]
    simp [secU, hphase1]
  have hsecU_contAt : ∀ u, puProj H u ∈ O →
      @ContinuousAt _ _ (unitarySOT H) (unitarySOT H) secU u := by
    intro u huO
    have hne : innerU u ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt huO)
    have hphase_contAt : @ContinuousAt _ _ (unitarySOT H) _ phaseU u := by
      letI : TopologicalSpace (unitary (H →L[ℂ] H)) := unitarySOT H
      have h1 : ContinuousAt (fun w => (innerU w / (‖innerU w‖ : ℂ))⁻¹) u := by
        have hc1 : ContinuousAt innerU u := hinnerU_cont.continuousAt
        have hc2 : ContinuousAt (fun w => (‖innerU w‖ : ℂ)) u :=
          Complex.continuous_ofReal.continuousAt.comp hc1.norm
        have hdiv : ContinuousAt (fun w => innerU w / (‖innerU w‖ : ℂ)) u :=
          hc1.div hc2 (by exact_mod_cast norm_ne_zero_iff.mpr hne)
        exact hdiv.inv₀ (div_ne_zero hne (by exact_mod_cast norm_ne_zero_iff.mpr hne))
      have hev : ∀ᶠ w in nhds u, (phaseU w : ℂ) = (innerU w / (‖innerU w‖ : ℂ))⁻¹ := by
        have hopen : IsOpen {w : unitary (H →L[ℂ] H) | innerU w ≠ 0} :=
          isOpen_ne.preimage hinnerU_cont
        filter_upwards [hopen.mem_nhds hne] with w hw
        have hp : phaseU w = ⟨(innerU w / (‖innerU w‖ : ℂ))⁻¹, _⟩ := dif_pos hw
        rw [hp]
      have hval : ContinuousAt (fun w => (phaseU w : ℂ)) u := h1.congr (Filter.EventuallyEq.symm hev)
      exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hval
    letI : TopologicalSpace (unitary (H →L[ℂ] H)) := unitarySOT H
    exact continuousAt_unitarySOT_mul (continuousAt_unitarySOT_centralCircleHom hphase_contAt)
      continuousAt_id
  -- Step 2: Local continuous lift u₀ on [-δ, δ]
  have hγO_open : IsOpen ((fun t : ℝ => γ (Multiplicative.ofAdd t)) ⁻¹' O) := by
    letI : TopologicalSpace (PU H) := puSOT H
    exact hO_open.preimage hγ
  have h0_mem : (0 : ℝ) ∈ (fun t : ℝ => γ (Multiplicative.ofAdd t)) ⁻¹' O := by
    change γ (Multiplicative.ofAdd 0) ∈ O
    rw [ofAdd_zero, map_one]; exact h1_mem_O
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hγO_open 0 h0_mem
  let u₀ : ℝ → unitary (H →L[ℂ] H) := fun t => sec (γ (Multiplicative.ofAdd t))
  have hu₀_mem_O : ∀ t : ℝ, |t| < δ → γ (Multiplicative.ofAdd t) ∈ O := by
    intro t ht
    apply hδ_ball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact ht
  have hu₀_zero : u₀ 0 = 1 := by
    simp only [u₀, ofAdd_zero, map_one, hsec_one]
  have hu₀_proj : ∀ t : ℝ, |t| < δ → puProj H (u₀ t) = γ (Multiplicative.ofAdd t) := by
    intro t ht
    exact hpuProj_sec _ (hu₀_mem_O t ht)
  have hu₀_contAt : ∀ t : ℝ, |t| < δ → @ContinuousAt ℝ _ _ (unitarySOT H) u₀ t := by
    intro t ht
    letI : TopologicalSpace (unitary (H →L[ℂ] H)) := unitarySOT H
    letI : TopologicalSpace (PU H) := puSOT H
    rw [continuousAt_def]
    intro W hW
    obtain ⟨V, hVW, hV_open, hmemV⟩ := mem_nhds_iff.mp hW
    have hOV_open : IsOpen (O ∩ sec ⁻¹' V) := by
      change @IsOpen _ (TopologicalSpace.coinduced (puProj H) (unitarySOT H)) _
      rw [isOpen_coinduced]
      have heq : puProj H ⁻¹' (O ∩ sec ⁻¹' V) = puProj H ⁻¹' O ∩ secU ⁻¹' V := by
        ext w
        simp only [Set.mem_preimage, Set.mem_inter_iff]
        constructor
        · rintro ⟨hwO, hwV⟩
          exact ⟨hwO, by rwa [← hsec_proj w hwO]⟩
        · rintro ⟨hwO, hwV⟩
          exact ⟨hwO, by rwa [hsec_proj w hwO]⟩
      rw [heq]
      rw [isOpen_iff_mem_nhds]
      intro w ⟨hwO, hwV⟩
      have h1 : puProj H ⁻¹' O ∈ nhds w := (hO_open.preimage continuous_coinduced_rng).mem_nhds hwO
      have h2 : secU ⁻¹' V ∈ nhds w := (hsecU_contAt w hwO).preimage_mem_nhds (hV_open.mem_nhds hwV)
      exact Filter.inter_mem h1 h2
    have ht_mem : t ∈ (fun s : ℝ => γ (Multiplicative.ofAdd s)) ⁻¹' (O ∩ sec ⁻¹' V) :=
      ⟨hu₀_mem_O t ht, hmemV⟩
    have hpre_open : IsOpen ((fun s : ℝ => γ (Multiplicative.ofAdd s)) ⁻¹' (O ∩ sec ⁻¹' V)) :=
      hOV_open.preimage hγ
    exact Filter.mem_of_superset (hpre_open.mem_nhds ht_mem) (fun s hs => hVW hs.2)
  -- Step 3: Local 2-cocycle α and its real lift β on [-2ε, 2ε]²
  have hcocycle_mem : ∀ t s : ℝ, |t| < δ / 2 → |s| < δ / 2 →
      u₀ t * u₀ s * (u₀ (t + s))⁻¹ ∈ centralCircle H := by
    intro t s ht hs
    have hts : |t + s| < δ := by
      calc |t + s| ≤ |t| + |s| := abs_add_le t s
        _ < δ / 2 + δ / 2 := add_lt_add ht hs
        _ = δ := add_halves δ
    rw [← QuotientGroup.eq_one_iff]
    change puProj H (u₀ t * u₀ s * (u₀ (t + s))⁻¹) = 1
    rw [map_mul, map_mul, map_inv, hu₀_proj t (by linarith), hu₀_proj s (by linarith),
      hu₀_proj (t + s) hts, ← map_mul, ← ofAdd_add, mul_inv_cancel]
  let α : ℝ → ℝ → Circle := fun t s =>
    if h : |t| < δ / 2 ∧ |s| < δ / 2 then
      Classical.choose (hcocycle_mem t s h.1 h.2)
    else 1
  have hα_spec : ∀ t s : ℝ, |t| < δ / 2 → |s| < δ / 2 →
      centralCircleHom H (α t s) = u₀ t * u₀ s * (u₀ (t + s))⁻¹ := by
    intro t s ht hs
    simp only [α, dif_pos (And.intro ht hs)]
    exact Classical.choose_spec (hcocycle_mem t s ht hs)
  have hα_mul : ∀ t s : ℝ, |t| < δ / 2 → |s| < δ / 2 →
      u₀ t * u₀ s = centralCircleHom H (α t s) * u₀ (t + s) := by
    intro t s ht hs
    rw [hα_spec t s ht hs]
    group
  have hα_contAt : ∀ p : ℝ × ℝ, |p.1| < δ / 2 → |p.2| < δ / 2 →
      ContinuousAt (fun q : ℝ × ℝ => α q.1 q.2) p := by
    intro p hp1 hp2
    letI : TopologicalSpace (unitary (H →L[ℂ] H)) := unitarySOT H
    apply continuousAt_of_centralCircleHom_unitarySOT (H := H)
    have h1 : @ContinuousAt (ℝ × ℝ) _ _ (unitarySOT H) (fun q => u₀ q.1) p :=
      ContinuousAt.comp (g := u₀) (f := fun q : ℝ × ℝ => q.1) (x := p)
        (hu₀_contAt p.1 (by linarith)) continuous_fst.continuousAt
    have h2 : @ContinuousAt (ℝ × ℝ) _ _ (unitarySOT H) (fun q => u₀ q.2) p :=
      ContinuousAt.comp (g := u₀) (f := fun q : ℝ × ℝ => q.2) (x := p)
        (hu₀_contAt p.2 (by linarith)) continuous_snd.continuousAt
    have h3 : @ContinuousAt (ℝ × ℝ) _ _ (unitarySOT H) (fun q => u₀ (q.1 + q.2)) p := by
      have hp12 : |p.1 + p.2| < δ := by
        calc |p.1 + p.2| ≤ |p.1| + |p.2| := abs_add_le _ _
          _ < δ / 2 + δ / 2 := add_lt_add hp1 hp2
          _ = δ := add_halves δ
      exact ContinuousAt.comp (g := u₀) (f := fun q : ℝ × ℝ => q.1 + q.2) (x := p)
        (hu₀_contAt (p.1 + p.2) hp12) (continuous_fst.add continuous_snd).continuousAt
    have hprod : @ContinuousAt (ℝ × ℝ) _ _ (unitarySOT H)
        (fun q => u₀ q.1 * u₀ q.2 * (u₀ (q.1 + q.2))⁻¹) p :=
      continuousAt_unitarySOT_mul (continuousAt_unitarySOT_mul h1 h2) (continuousAt_unitarySOT_inv h3)
    have hev : ∀ᶠ q in nhds p, centralCircleHom H (α q.1 q.2) = u₀ q.1 * u₀ q.2 * (u₀ (q.1 + q.2))⁻¹ := by
      have hopen : IsOpen {q : ℝ × ℝ | |q.1| < δ / 2 ∧ |q.2| < δ / 2} :=
        (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
          (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
      filter_upwards [hopen.mem_nhds ⟨hp1, hp2⟩] with q ⟨hq1, hq2⟩
      exact hα_spec q.1 q.2 hq1 hq2
    letI : TopologicalSpace (unitary (H →L[ℂ] H)) := unitarySOT H
    exact hprod.congr (Filter.EventuallyEq.symm hev)
  have hα_zero_left : ∀ s : ℝ, |s| < δ / 2 → α 0 s = 1 := by
    intro s hs
    apply centralCircleHom_injective (H := H)
    rw [hα_spec 0 s (by simp [hδ_pos]) hs, hu₀_zero, one_mul, zero_add, mul_inv_cancel, map_one]
  have hα_zero_right : ∀ t : ℝ, |t| < δ / 2 → α t 0 = 1 := by
    intro t ht
    apply centralCircleHom_injective (H := H)
    rw [hα_spec t 0 ht (by simp [hδ_pos]), hu₀_zero, mul_one, add_zero, mul_inv_cancel, map_one]
  have hα_cont0 : ContinuousAt (fun q : ℝ × ℝ => (α q.1 q.2 : ℂ)) (0, 0) :=
    continuous_subtype_val.continuousAt.comp (hα_contAt (0, 0) (by simp [hδ_pos]) (by simp [hδ_pos]))
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.continuousAt_iff.mp hα_cont0 (1 / 2) (by norm_num)
  let ε : ℝ := min (δ / 8) (r₀ / 4)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_lt_δ : 2 * ε < δ / 2 := by
    have : ε ≤ δ / 8 := min_le_left _ _
    linarith
  let β : ℝ → ℝ → ℝ := fun t s => Complex.arg (α t s : ℂ)
  have hβ_small : ∀ t s : ℝ, |t| ≤ 2 * ε → |s| ≤ 2 * ε →
      |β t s| < Real.pi / 3 ∧ (α t s : ℂ) ∈ Complex.slitPlane := by
    intro t s ht hs
    apply arg_abs_lt_pi_div_three_of_norm_sub_one_lt_half
    have hdist : dist (t, s) (0, 0) < r₀ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      have : ε ≤ r₀ / 4 := min_le_right _ _
      exact max_lt (by linarith) (by linarith)
    have h1 := hr₀ hdist
    rw [dist_eq_norm, hα_zero_left 0 (by simp [hδ_pos])] at h1
    simpa using h1
  have hβ_exp : ∀ t s : ℝ, Circle.exp (β t s) = α t s := fun t s => circle_exp_arg
  have hβ_mul : ∀ t s : ℝ, |t| ≤ 2 * ε → |s| ≤ 2 * ε →
      u₀ t * u₀ s = centralCircleHom H (Circle.exp (β t s)) * u₀ (t + s) := by
    intro t s ht hs
    rw [hβ_exp]
    exact hα_mul t s (by linarith) (by linarith)
  have hβ_zero_left : ∀ s : ℝ, |s| ≤ 2 * ε → β 0 s = 0 := by
    intro s hs
    simp [β, hα_zero_left s (by linarith)]
  have hβ_zero_right : ∀ t : ℝ, |t| ≤ 2 * ε → β t 0 = 0 := by
    intro t ht
    simp [β, hα_zero_right t (by linarith)]
  have hβ_cont0 : ContinuousAt (fun q : ℝ × ℝ => β q.1 q.2) (0, 0) := by
    have hslit : (α 0 0 : ℂ) ∈ Complex.slitPlane :=
      (hβ_small 0 0 (by simp [le_of_lt hε_pos]) (by simp [le_of_lt hε_pos])).2
    exact ContinuousAt.comp (g := Complex.arg) (f := fun q : ℝ × ℝ => (α q.1 q.2 : ℂ)) (x := (0, 0))
      (Complex.continuousAt_arg hslit) hα_cont0
  have hβ_cocycle : ∀ t s r : ℝ, 0 ≤ t → 0 ≤ s → 0 ≤ r → t + s + r ≤ ε →
      β t s + β (t + s) r = β s r + β t (s + r) := by
    intro t s r ht hs hr hsum
    have ht_le : |t| ≤ 2 * ε := by rw [abs_of_nonneg ht]; linarith
    have hs_le : |s| ≤ 2 * ε := by rw [abs_of_nonneg hs]; linarith
    have hr_le : |r| ≤ 2 * ε := by rw [abs_of_nonneg hr]; linarith
    have hts_le : |t + s| ≤ 2 * ε := by rw [abs_of_nonneg (by linarith)]; linarith
    have hsr_le : |s + r| ≤ 2 * ε := by rw [abs_of_nonneg (by linarith)]; linarith
    apply arg_eq_of_exp_eq
    · calc |β t s + β (t + s) r| ≤ |β t s| + |β (t + s) r| := abs_add_le _ _
        _ < Real.pi / 3 + Real.pi / 3 := add_lt_add (hβ_small t s ht_le hs_le).1 (hβ_small (t + s) r hts_le hr_le).1
        _ < Real.pi := by linarith [Real.pi_pos]
    · calc |β s r + β t (s + r)| ≤ |β s r| + |β t (s + r)| := abs_add_le _ _
        _ < Real.pi / 3 + Real.pi / 3 := add_lt_add (hβ_small s r hs_le hr_le).1 (hβ_small t (s + r) ht_le hsr_le).1
        _ < Real.pi := by linarith [Real.pi_pos]
    · apply centralCircleHom_injective (H := H)
      have hL : u₀ t * u₀ s * u₀ r =
          centralCircleHom H (Circle.exp (β t s + β (t + s) r)) * u₀ (t + s + r) := by
        rw [hβ_mul t s ht_le hs_le, mul_assoc, hβ_mul (t + s) r hts_le hr_le, ← mul_assoc,
          ← map_mul, ← Circle.exp_add]
      have hR : u₀ t * (u₀ s * u₀ r) =
          centralCircleHom H (Circle.exp (β s r + β t (s + r))) * u₀ (t + (s + r)) := by
        rw [hβ_mul s r hs_le hr_le, ← mul_assoc, ← centralCircleHom_mul_comm, mul_assoc,
          hβ_mul t (s + r) ht_le hsr_le, ← mul_assoc, ← map_mul, ← Circle.exp_add]
      rw [mul_assoc, add_assoc] at hL
      exact mul_right_cancel (hL.symm.trans hR)
  -- Step 4: Dyadic refinement θ, b, ψ
  let θ : ℕ → ℝ := Nat.rec 0 (fun n th => (th - β (ε / 2 ^ (n + 1)) (ε / 2 ^ (n + 1))) / 2)
  have hθ_zero : θ 0 = 0 := rfl
  have hθ_succ : ∀ n, θ (n + 1) = (θ n - β (ε / 2 ^ (n + 1)) (ε / 2 ^ (n + 1))) / 2 := fun _ => rfl
  let b : ℕ → unitary (H →L[ℂ] H) := fun n => centralCircleHom H (Circle.exp (θ n)) * u₀ (ε / 2 ^ n)
  have hb_sq : ∀ n, b (n + 1) * b (n + 1) = b n := by
    intro n
    have hle : |ε / 2 ^ (n + 1)| ≤ 2 * ε := by
      rw [abs_of_pos (by positivity)]
      have h1 : ε / 2 ^ (n + 1) ≤ ε := div_le_self (le_of_lt hε_pos) (one_le_pow₀ (by norm_num))
      linarith
    have hhalf : ε / 2 ^ (n + 1) + ε / 2 ^ (n + 1) = ε / 2 ^ n := by rw [pow_succ]; ring
    simp only [b]
    calc centralCircleHom H (Circle.exp (θ (n + 1))) * u₀ (ε / 2 ^ (n + 1)) *
          (centralCircleHom H (Circle.exp (θ (n + 1))) * u₀ (ε / 2 ^ (n + 1)))
        = centralCircleHom H (Circle.exp (θ (n + 1))) *
          centralCircleHom H (Circle.exp (θ (n + 1))) *
          (u₀ (ε / 2 ^ (n + 1)) * u₀ (ε / 2 ^ (n + 1))) := by
          simp only [mul_assoc]
          rw [← mul_assoc (u₀ (ε / 2 ^ (n + 1))), ← centralCircleHom_mul_comm, mul_assoc]
      _ = centralCircleHom H (Circle.exp (2 * θ (n + 1) + β (ε / 2 ^ (n + 1)) (ε / 2 ^ (n + 1)))) *
          u₀ (ε / 2 ^ n) := by
          rw [hβ_mul _ _ hle hle, hhalf, ← mul_assoc, ← map_mul, ← map_mul,
            ← Circle.exp_add, ← Circle.exp_add]
          congr 2; ring
      _ = centralCircleHom H (Circle.exp (θ n)) * u₀ (ε / 2 ^ n) := by
          congr 2; rw [hθ_succ]; ring
  have hθ_tendsto : Filter.Tendsto θ Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp hβ_cont0 (η / 2) (half_pos hη)
    obtain ⟨N, hN⟩ := exists_nat_gt (ε / r₁)
    have hβ_small_tail : ∀ n ≥ N, |β (ε / 2 ^ (n + 1)) (ε / 2 ^ (n + 1))| < η / 2 := by
      intro n hn
      have hpow : (N : ℝ) < (2 : ℝ) ^ (n + 1) := by
        have h1 : N ≤ n := hn
        have h2 : (n + 1 : ℝ) < (2 : ℝ) ^ (n + 1) := by exact_mod_cast Nat.lt_two_pow_self
        have h3 : (N : ℝ) ≤ n := by exact_mod_cast h1
        linarith
      have hlt : ε / 2 ^ (n + 1) < r₁ := by
        rw [div_lt_iff₀ (by positivity)]
        have : ε / r₁ < 2 ^ (n + 1) := lt_trans hN hpow
        have h9 := (div_lt_iff₀ hr₁_pos).mp this
        linarith
      have hdist : dist (ε / 2 ^ (n + 1), ε / 2 ^ (n + 1)) (0, 0) < r₁ := by
        rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
        exact max_lt hlt hlt
      have h1 := hr₁ hdist
      rw [Real.dist_eq, hβ_zero_left 0 (by simp [le_of_lt hε_pos]), sub_zero] at h1
      exact h1
    have htail_bound : ∀ m : ℕ, |θ (N + m)| ≤ |θ N| / 2 ^ m + η / 2 := by
      intro m
      induction m with
      | zero => simp; linarith
      | succ m ih =>
        rw [show N + (m + 1) = (N + m) + 1 by omega, hθ_succ]
        have hbm := hβ_small_tail (N + m) (by omega)
        have h1 : |(θ (N + m) - β (ε / 2 ^ (N + m + 1)) (ε / 2 ^ (N + m + 1))) / 2| ≤
            (|θ (N + m)| + |β (ε / 2 ^ (N + m + 1)) (ε / 2 ^ (N + m + 1))|) / 2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          gcongr
          exact abs_sub _ _
        calc |(θ (N + m) - β (ε / 2 ^ (N + m + 1)) (ε / 2 ^ (N + m + 1))) / 2|
            ≤ (|θ (N + m)| + |β (ε / 2 ^ (N + m + 1)) (ε / 2 ^ (N + m + 1))|) / 2 := h1
          _ ≤ ((|θ N| / 2 ^ m + η / 2) + η / 2) / 2 := by linarith
          _ = |θ N| / 2 ^ (m + 1) + η / 2 := by rw [pow_succ]; ring
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * |θ N| / η)
    refine ⟨N + M, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hsub := htail_bound (n - N)
    rw [Nat.add_sub_of_le (by omega)] at hsub
    have hpow : (M : ℝ) < (2 : ℝ) ^ (n - N) := by
      have h1 : M ≤ n - N := by omega
      have h2 : ((n - N : ℕ) : ℝ) < (2 : ℝ) ^ (n - N) := by exact_mod_cast Nat.lt_two_pow_self
      have h3 : (M : ℝ) ≤ (n - N : ℕ) := by exact_mod_cast h1
      linarith
    have hdiv : |θ N| / 2 ^ (n - N) < η / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have : 2 * |θ N| / η < 2 ^ (n - N) := lt_trans hM hpow
      have : 2 * |θ N| < 2 ^ (n - N) * η := (div_lt_iff₀ hη).mp this
      linarith
    linarith
  -- Step 5: Phase function ψ n k and the 3η induction
  let ψ : ℕ → ℕ → ℝ := fun n =>
    Nat.rec 0 (fun k v => v + θ n + β (k * ε / 2 ^ n) (ε / 2 ^ n))
  have hψ_zero : ∀ n, ψ n 0 = 0 := fun _ => rfl
  have hψ_succ : ∀ n k, ψ n (k + 1) = ψ n k + θ n + β (k * ε / 2 ^ n) (ε / 2 ^ n) := fun _ _ => rfl
  have hψ_one : ∀ n, ψ n 1 = θ n := by
    intro n
    have h : ψ n 1 = ψ n 0 + θ n + β ((0 : ℕ) * ε / 2 ^ n) (ε / 2 ^ n) := hψ_succ n 0
    rw [h, hψ_zero, zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_div]
    rw [hβ_zero_left (ε / 2 ^ n) (by
      rw [abs_of_pos (by positivity)]
      have h1 : ε / 2 ^ n ≤ ε := div_le_self (le_of_lt hε_pos) (one_le_pow₀ (by norm_num))
      linarith), add_zero]
  have hb_pow : ∀ n k : ℕ, k ≤ 2 ^ n →
      (b n) ^ k = centralCircleHom H (Circle.exp (ψ n k)) * u₀ (k * ε / 2 ^ n) := by
    intro n k hk
    induction k with
    | zero => simp [hψ_zero, hu₀_zero]
    | succ k ih =>
      have hk_le : k ≤ 2 ^ n := Nat.le_of_succ_le hk
      rw [pow_succ, ih hk_le]
      simp only [b]
      have hle1 : |(k : ℝ) * ε / 2 ^ n| ≤ 2 * ε := by
        rw [abs_of_nonneg (by positivity)]
        have h1 : (k : ℝ) ≤ 2 ^ n := by exact_mod_cast hk_le
        have h2 : (k : ℝ) * ε / 2 ^ n ≤ ε := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        linarith
      have hle2 : |ε / 2 ^ n| ≤ 2 * ε := by
        rw [abs_of_pos (by positivity)]
        have h1 : ε / 2 ^ n ≤ ε := div_le_self (le_of_lt hε_pos) (one_le_pow₀ (by norm_num))
        linarith
      have hstep : (k : ℝ) * ε / 2 ^ n + ε / 2 ^ n = ((k + 1 : ℕ) : ℝ) * ε / 2 ^ n := by
        push_cast; ring
      calc centralCircleHom H (Circle.exp (ψ n k)) * u₀ ((k : ℝ) * ε / 2 ^ n) *
            (centralCircleHom H (Circle.exp (θ n)) * u₀ (ε / 2 ^ n))
          = centralCircleHom H (Circle.exp (ψ n k)) * centralCircleHom H (Circle.exp (θ n)) *
            (u₀ ((k : ℝ) * ε / 2 ^ n) * u₀ (ε / 2 ^ n)) := by
            simp only [mul_assoc]
            rw [← mul_assoc (u₀ ((k : ℝ) * ε / 2 ^ n)), ← centralCircleHom_mul_comm, mul_assoc]
        _ = centralCircleHom H (Circle.exp (ψ n (k + 1))) * u₀ (((k + 1 : ℕ) : ℝ) * ε / 2 ^ n) := by
            rw [hβ_mul _ _ hle1 hle2, hstep, ← mul_assoc, ← map_mul, ← map_mul,
              ← Circle.exp_add, ← Circle.exp_add, hψ_succ]
  have hψ_add : ∀ n k l : ℕ, k + l ≤ 2 ^ n →
      ψ n (k + l) = ψ n k + ψ n l + β (k * ε / 2 ^ n) (l * ε / 2 ^ n) := by
    intro n k l hkl
    induction l with
    | zero =>
      simp only [add_zero, hψ_zero, Nat.cast_zero, zero_mul, zero_div]
      rw [hβ_zero_right]
      · ring
      · rw [abs_of_nonneg (by positivity)]
        have h1 : (k : ℝ) ≤ 2 ^ n := by exact_mod_cast hkl
        have h2 : (k : ℝ) * ε / 2 ^ n ≤ ε := by rw [div_le_iff₀ (by positivity)]; nlinarith
        linarith
    | succ l ih =>
      have hkl' : k + l ≤ 2 ^ n := Nat.le_of_succ_le hkl
      rw [← add_assoc, hψ_succ, ih hkl', hψ_succ]
      have hcoc := hβ_cocycle ((k : ℝ) * ε / 2 ^ n) ((l : ℝ) * ε / 2 ^ n) (ε / 2 ^ n)
        (by positivity) (by positivity) (by positivity) (by
          have h1 : (k : ℝ) + l + 1 ≤ 2 ^ n := by exact_mod_cast hkl
          have h2 : ((k : ℝ) + l + 1) * ε / 2 ^ n ≤ ε := by
            rw [div_le_iff₀ (by positivity)]; nlinarith
          have heq : (k : ℝ) * ε / 2 ^ n + (l : ℝ) * ε / 2 ^ n + ε / 2 ^ n =
              ((k : ℝ) + l + 1) * ε / 2 ^ n := by ring
          linarith)
      have heq1 : (k : ℝ) * ε / 2 ^ n + (l : ℝ) * ε / 2 ^ n = ((k + l : ℕ) : ℝ) * ε / 2 ^ n := by
        push_cast; ring
      have heq2 : (l : ℝ) * ε / 2 ^ n + ε / 2 ^ n = ((l + 1 : ℕ) : ℝ) * ε / 2 ^ n := by
        push_cast; ring
      rw [heq1, heq2] at hcoc
      linarith
  have hψ_double : ∀ n k : ℕ, k ≤ 2 ^ n → ψ (n + 1) (2 * k) = ψ n k := by
    intro n k hk
    induction k with
    | zero => simp [hψ_zero]
    | succ k ih =>
      have hk' : k ≤ 2 ^ n := Nat.le_of_succ_le hk
      have h2k : 2 * k + 2 ≤ 2 ^ (n + 1) := by rw [pow_succ]; omega
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, hψ_add (n + 1) (2 * k) 2 h2k, ih hk']
      have hψ2 : ψ (n + 1) 2 = θ n := by
        have h : ψ (n + 1) 2 = ψ (n + 1) 1 + θ (n + 1) +
            β ((1 : ℕ) * ε / 2 ^ (n + 1)) (ε / 2 ^ (n + 1)) := hψ_succ (n + 1) 1
        rw [h, hψ_one (n + 1)]
        simp only [Nat.cast_one, one_mul]
        rw [hθ_succ n]; ring
      rw [hψ2, hψ_succ n k]
      have h1 : ((2 * k : ℕ) : ℝ) * ε / 2 ^ (n + 1) = (k : ℝ) * ε / 2 ^ n := by
        push_cast; rw [pow_succ]; ring
      have h2 : ((2 : ℕ) : ℝ) * ε / 2 ^ (n + 1) = ε / 2 ^ n := by
        push_cast; rw [pow_succ]; ring
      rw [h1, h2]
  have hψ_top : ∀ n : ℕ, ψ n (2 ^ n) = 0 := by
    intro n
    induction n with
    | zero => simp [hψ_one, hθ_zero]
    | succ n ih =>
      rw [pow_succ', hψ_double n (2 ^ n) le_rfl, ih]
  have hψ_pow_scale : ∀ m r k : ℕ, k ≤ 2 ^ m → ψ (m + r) (2 ^ r * k) = ψ m k := by
    intro m r
    induction r with
    | zero => intro k _; simp
    | succ r ih =>
      intro k hk
      rw [show m + (r + 1) = (m + r) + 1 by omega,
        show 2 ^ (r + 1) * k = 2 * (2 ^ r * k) by rw [pow_succ']; ring,
        hψ_double (m + r) (2 ^ r * k) (by rw [pow_add, mul_comm (2 ^ m)]; exact Nat.mul_le_mul_left _ hk),
        ih k hk]
  -- The 3η bound on ψ(m + r, k)
  have hψ_small : ∀ η > 0, ∃ m : ℕ, ∀ r k : ℕ, k ≤ 2 ^ r → |ψ (m + r) k| ≤ 4 * η := by
    intro η hη
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp hβ_cont0 η hη
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hθ_tendsto η hη
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (ε / r₁)
    let m : ℕ := max N₁ N₂
    refine ⟨m, ?_⟩
    have hθm : |θ m| ≤ η := by
      have h := hN₁ m (le_max_left _ _)
      rw [Real.dist_eq, sub_zero] at h
      exact le_of_lt h
    have hβ_le : ∀ x y : ℝ, 0 ≤ x → x ≤ ε / 2 ^ m → 0 ≤ y → y ≤ ε / 2 ^ m → |β x y| ≤ η := by
      intro x y hx0 hxm hy0 hym
      have hpow : (N₂ : ℝ) < (2 : ℝ) ^ m := by
        have h1 : N₂ ≤ m := le_max_right _ _
        have h2 : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
        have h3 : (N₂ : ℝ) ≤ m := by exact_mod_cast h1
        linarith
      have hlt : ε / 2 ^ m < r₁ := by
        rw [div_lt_iff₀ (by positivity)]
        have : ε / r₁ < 2 ^ m := lt_trans hN₂ hpow
        have h9 := (div_lt_iff₀ hr₁_pos).mp this
        linarith
      have hdist : dist (x, y) (0, 0) < r₁ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
          abs_of_nonneg hx0, abs_of_nonneg hy0]
        exact max_lt (lt_of_le_of_lt hxm hlt) (lt_of_le_of_lt hym hlt)
      have h1 := hr₁ hdist
      rw [Real.dist_eq, hβ_zero_left 0 (by simp [le_of_lt hε_pos]), sub_zero] at h1
      exact le_of_lt h1
    let efun : ℕ → ℕ → ℝ := fun r k => ψ (m + r) k - ((k : ℝ) / 2 ^ r) * θ m
    have he_add : ∀ r k l : ℕ, k + l ≤ 2 ^ r →
        efun r (k + l) = efun r k + efun r l + β (k * ε / 2 ^ (m + r)) (l * ε / 2 ^ (m + r)) := by
      intro r k l hkl
      have hle : k + l ≤ 2 ^ (m + r) := by
        calc k + l ≤ 2 ^ r := hkl
          _ = 1 * 2 ^ r := (one_mul _).symm
          _ ≤ 2 ^ m * 2 ^ r := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by norm_num))
          _ = 2 ^ (m + r) := (pow_add 2 m r).symm
      simp only [efun]
      rw [hψ_add (m + r) k l hle]
      push_cast; ring
    have he_top : ∀ r : ℕ, efun r (2 ^ r) = 0 := by
      intro r
      simp only [efun]
      have h1 : ψ (m + r) (2 ^ r) = θ m := by
        have := hψ_pow_scale m r 1 (Nat.one_le_pow _ _ (by norm_num))
        rw [mul_one, hψ_one] at this
        exact this
      rw [h1]
      push_cast
      rw [div_self (by positivity), one_mul, sub_self]
    have he_double : ∀ r k : ℕ, k ≤ 2 ^ r → efun (r + 1) (2 * k) = efun r k := by
      intro r k hk
      simp only [efun]
      have hle : k ≤ 2 ^ (m + r) := by
        calc k ≤ 2 ^ r := hk
          _ = 1 * 2 ^ r := (one_mul _).symm
          _ ≤ 2 ^ m * 2 ^ r := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by norm_num))
          _ = 2 ^ (m + r) := (pow_add 2 m r).symm
      rw [show m + (r + 1) = (m + r) + 1 by omega, hψ_double (m + r) k hle]
      push_cast; rw [pow_succ]; ring
    have he_bound : ∀ r : ℕ, ∀ k : ℕ, k ≤ 2 ^ r → |efun r k| ≤ 3 * η := by
      intro r
      induction r with
      | zero =>
        intro k hk
        have hcases : k = 0 ∨ k = 1 := by omega
        rcases hcases with rfl | rfl
        · simp [efun, hψ_zero]; linarith
        · have := he_top 0; simp at this; rw [this]; simp; linarith
      | succ r ih =>
        have hhalf : ∀ k : ℕ, k ≤ 2 ^ r → |efun (r + 1) k| ≤ 2 * η := by
          intro k hk
          have h2k : k + k ≤ 2 ^ (r + 1) := by rw [pow_succ']; omega
          have hadd := he_add (r + 1) k k h2k
          rw [show k + k = 2 * k by omega, he_double r k hk] at hadd
          have hkx : (k : ℝ) * ε / 2 ^ (m + (r + 1)) ≤ ε / 2 ^ m := by
            have hk_le : (k : ℝ) ≤ 2 ^ (r + 1) := by
              have : k ≤ 2 ^ (r + 1) := by rw [pow_succ']; omega
              exact_mod_cast this
            rw [pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
            have h7 := mul_le_mul_of_nonneg_left hk_le (by positivity : (0 : ℝ) ≤ ε * 2 ^ m)
            linarith
          have hb := hβ_le _ _ (by positivity) hkx (by positivity) hkx
          have hih := ih k hk
          have h1 : 2 * |efun (r + 1) k| = |2 * efun (r + 1) k| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h2 : 2 * efun (r + 1) k = efun r k - β (k * ε / 2 ^ (m + (r + 1))) (k * ε / 2 ^ (m + (r + 1))) := by
            linarith
          rw [h2] at h1
          have h3 : |efun r k - β (k * ε / 2 ^ (m + (r + 1))) (k * ε / 2 ^ (m + (r + 1)))| ≤
              |efun r k| + |β (k * ε / 2 ^ (m + (r + 1))) (k * ε / 2 ^ (m + (r + 1)))| := abs_sub _ _
          linarith
        intro k hk
        by_cases hkle : k ≤ 2 ^ r
        · linarith [hhalf k hkle]
        · let l : ℕ := 2 ^ (r + 1) - k
          have hl : l ≤ 2 ^ r := by
            have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
            show 2 ^ (r + 1) - k ≤ 2 ^ r
            omega
          have hkl : k + l = 2 ^ (r + 1) := by omega
          have hadd := he_add (r + 1) k l (le_of_eq hkl)
          rw [hkl, he_top (r + 1)] at hadd
          have hkx : (k : ℝ) * ε / 2 ^ (m + (r + 1)) ≤ ε / 2 ^ m := by
            have hk_le : (k : ℝ) ≤ 2 ^ (r + 1) := by exact_mod_cast hk
            rw [pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
            have h7 := mul_le_mul_of_nonneg_left hk_le (by positivity : (0 : ℝ) ≤ ε * 2 ^ m)
            linarith
          have hly : (l : ℝ) * ε / 2 ^ (m + (r + 1)) ≤ ε / 2 ^ m := by
            have hl_le : (l : ℝ) ≤ 2 ^ (r + 1) := by
              have : l ≤ 2 ^ (r + 1) := by omega
              exact_mod_cast this
            rw [pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
            have h7 := mul_le_mul_of_nonneg_left hl_le (by positivity : (0 : ℝ) ≤ ε * 2 ^ m)
            linarith
          have hb := hβ_le _ _ (by positivity) hkx (by positivity) hly
          have hhl := hhalf l hl
          have h1 : efun (r + 1) k = -efun (r + 1) l -
              β (k * ε / 2 ^ (m + (r + 1))) (l * ε / 2 ^ (m + (r + 1))) := by linarith
          rw [h1]
          calc |-efun (r + 1) l - β (k * ε / 2 ^ (m + (r + 1))) (l * ε / 2 ^ (m + (r + 1)))|
              ≤ |-efun (r + 1) l| + |β (k * ε / 2 ^ (m + (r + 1))) (l * ε / 2 ^ (m + (r + 1)))| :=
                abs_sub _ _
            _ = |efun (r + 1) l| + |β (k * ε / 2 ^ (m + (r + 1))) (l * ε / 2 ^ (m + (r + 1)))| := by
                rw [abs_neg]
            _ ≤ 2 * η + η := add_le_add hhl hb
            _ = 3 * η := by ring
    intro r k hk
    have he := he_bound r k hk
    have hfrac : (k : ℝ) / 2 ^ r ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast hk
    have hprod : |((k : ℝ) / 2 ^ r) * θ m| ≤ η := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc ((k : ℝ) / 2 ^ r) * |θ m| ≤ 1 * η := mul_le_mul hfrac hθm (abs_nonneg _) zero_le_one
        _ = η := one_mul _
    have hsplit : ψ (m + r) k = efun r k + ((k : ℝ) / 2 ^ r) * θ m := by simp [efun]
    rw [hsplit]
    calc |efun r k + ((k : ℝ) / 2 ^ r) * θ m| ≤ |efun r k| + |((k : ℝ) / 2 ^ r) * θ m| :=
          abs_add_le _ _
      _ ≤ 3 * η + η := add_le_add he hprod
      _ = 4 * η := by ring
  -- Step 6: Dyadic subgroup U_dyad and its uniform continuity
  let Udyad : ℤ → ℕ → unitary (H →L[ℂ] H) := fun k n => (b n) ^ k
  have hUdyad_scale1 : ∀ (k : ℤ) (n : ℕ), Udyad (2 * k) (n + 1) = Udyad k n := by
    intro k n
    simp only [Udyad]
    rw [zpow_mul, zpow_two, hb_sq n]
  have hUdyad_scale : ∀ (k : ℤ) (n d : ℕ), Udyad ((2 : ℤ) ^ d * k) (n + d) = Udyad k n := by
    intro k n d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show n + (d + 1) = (n + d) + 1 by omega, pow_succ', mul_assoc, hUdyad_scale1, ih]
  have hUdyad_add : ∀ (k₁ k₂ : ℤ) (n : ℕ), Udyad k₁ n * Udyad k₂ n = Udyad (k₁ + k₂) n := by
    intro k₁ k₂ n
    simp only [Udyad, zpow_add]
  have hUdyad_inv : ∀ (k : ℤ) (n : ℕ), (Udyad k n)⁻¹ = Udyad (-k) n := by
    intro k n
    simp only [Udyad, zpow_neg]
  have hUdyad_proj : ∀ (k : ℤ) (n : ℕ), puProj H (Udyad k n) = γ (Multiplicative.ofAdd ((k : ℝ) * ε / 2 ^ n)) := by
    intro k n
    have hb_proj : puProj H (b n) = γ (Multiplicative.ofAdd (ε / 2 ^ n)) := by
      simp only [b, map_mul]
      have h1 : puProj H (centralCircleHom H (Circle.exp (θ n))) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr ⟨Circle.exp (θ n), rfl⟩
      rw [h1, one_mul, hu₀_proj]
      rw [abs_of_pos (by positivity)]
      have hle : ε / 2 ^ n ≤ ε := div_le_self (le_of_lt hε_pos) (one_le_pow₀ (by norm_num))
      linarith
    simp only [Udyad]
    rw [map_zpow, hb_proj, ← map_zpow, ← ofAdd_zsmul, zsmul_eq_mul]
    congr 2; ring
  have hUdyad_unif : ∀ (ξ : H) (η : ℝ), 0 < η → ∃ r > 0, ∀ (k : ℤ) (n : ℕ),
      |(k : ℝ) * ε / 2 ^ n| < r → ‖(Udyad k n : H →L[ℂ] H) ξ - ξ‖ < η := by
    intro ξ η hη
    -- First handle nonneg k via ψ and u₀
    have hη_pos_norm : 0 < η / (2 * (‖ξ‖ + 1)) := by positivity
    obtain ⟨m, hm⟩ := hψ_small (η / (8 * (‖ξ‖ + 1))) (by positivity)
    have hu₀_cont0 : ContinuousAt (fun t : ℝ => (u₀ t : H →L[ℂ] H) ξ) 0 :=
      (continuousAt_unitarySOT_iff u₀ 0).mp (hu₀_contAt 0 (by simp [hδ_pos])) ξ
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp hu₀_cont0 (η / 2) (half_pos hη)
    let r : ℝ := min (ε / 2 ^ m) r₁
    have hr_pos : 0 < r := lt_min (by positivity) hr₁_pos
    refine ⟨r, hr_pos, ?_⟩
    have hnonneg : ∀ (k : ℕ) (n : ℕ), (k : ℝ) * ε / 2 ^ n < r →
        ‖(Udyad (k : ℤ) n : H →L[ℂ] H) ξ - ξ‖ < η := by
      intro k n hkn
      -- Lift to level max n m so n' = m + r'
      let d : ℕ := m
      have hscale : Udyad (k : ℤ) n = Udyad ((2 : ℤ) ^ d * (k : ℤ)) (n + d) :=
        (hUdyad_scale (k : ℤ) n d).symm
      rw [hscale]
      let k' : ℕ := 2 ^ d * k
      have hk'_eq : ((2 : ℤ) ^ d * (k : ℤ)) = (k' : ℤ) := by push_cast [k']; rfl
      rw [hk'_eq]
      have hval_eq : (k' : ℝ) * ε / 2 ^ (n + d) = (k : ℝ) * ε / 2 ^ n := by
        simp only [k', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
        field_simp
      have hval_lt_m : (k' : ℝ) * ε / 2 ^ (n + d) < ε / 2 ^ m :=
        lt_of_lt_of_le (by rwa [hval_eq]) (min_le_left _ _)
      have hk'_le : k' ≤ 2 ^ n := by
        have h1 : (k' : ℝ) * ε / 2 ^ (n + d) < ε / 2 ^ d := hval_lt_m
        rw [pow_add, div_lt_div_iff₀ (by positivity) (by positivity)] at h1
        have h2 : (k' : ℝ) < 2 ^ n := by
          by_contra hcon
          have hcon' : (2 : ℝ) ^ n ≤ k' := not_lt.mp hcon
          have h7 := mul_le_mul_of_nonneg_left hcon' (by positivity : (0 : ℝ) ≤ ε * 2 ^ d)
          linarith
        exact_mod_cast le_of_lt h2
      have hk'_le_all : k' ≤ 2 ^ (m + n) := by
        calc k' ≤ 2 ^ n := hk'_le
          _ = 1 * 2 ^ n := (one_mul _).symm
          _ ≤ 2 ^ m * 2 ^ n := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by norm_num))
          _ = 2 ^ (m + n) := (pow_add 2 m n).symm
      have hU_eq : Udyad (k' : ℤ) (n + d) =
          centralCircleHom H (Circle.exp (ψ (m + n) k')) * u₀ ((k' : ℝ) * ε / 2 ^ (m + n)) := by
        simp only [Udyad, zpow_natCast, show n + d = m + n by omega]
        exact hb_pow (m + n) k' hk'_le_all
      rw [hU_eq]
      have hψ_bound : |ψ (m + n) k'| ≤ 4 * (η / (8 * (‖ξ‖ + 1))) := hm n k' hk'_le
      have hexp_bound : ‖(Circle.exp (ψ (m + n) k') : ℂ) - 1‖ ≤ |ψ (m + n) k'| := by
        rw [Circle.coe_exp, mul_comm]
        have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := ψ (m + n) k')
        rwa [Real.norm_eq_abs] at h1
      have hu₀_bound : ‖(u₀ ((k' : ℝ) * ε / 2 ^ (m + n)) : H →L[ℂ] H) ξ - ξ‖ < η / 2 := by
        have hdist : dist ((k' : ℝ) * ε / 2 ^ (m + n)) 0 < r₁ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), show m + n = n + d by omega,
            hval_eq]
          exact lt_of_lt_of_le hkn (min_le_right _ _)
        have h1 := hr₁ hdist
        rw [dist_eq_norm, hu₀_zero] at h1
        exact h1
      change ‖(Circle.exp (ψ (m + n) k') : ℂ) • (u₀ ((k' : ℝ) * ε / 2 ^ (m + n)) : H →L[ℂ] H) ξ - ξ‖ < η
      have htri : ‖(Circle.exp (ψ (m + n) k') : ℂ) • (u₀ ((k' : ℝ) * ε / 2 ^ (m + n)) : H →L[ℂ] H) ξ - ξ‖ ≤
          ‖((Circle.exp (ψ (m + n) k') : ℂ) - 1) • (u₀ ((k' : ℝ) * ε / 2 ^ (m + n)) : H →L[ℂ] H) ξ‖ +
          ‖(u₀ ((k' : ℝ) * ε / 2 ^ (m + n)) : H →L[ℂ] H) ξ - ξ‖ := by
        calc _ = ‖((Circle.exp (ψ (m + n) k') : ℂ) - 1) • (u₀ ((k' : ℝ) * ε / 2 ^ (m + n)) : H →L[ℂ] H) ξ +
              ((u₀ ((k' : ℝ) * ε / 2 ^ (m + n)) : H →L[ℂ] H) ξ - ξ)‖ := by
                congr 1; rw [sub_smul, one_smul]; abel
          _ ≤ _ := norm_add_le _ _
      rw [norm_smul, unitary_norm_apply] at htri
      have hterm1 : ‖(Circle.exp (ψ (m + n) k') : ℂ) - 1‖ * ‖ξ‖ < η / 2 := by
        have h0 : 4 * (η / (8 * (‖ξ‖ + 1))) = η / (2 * (‖ξ‖ + 1)) := by
          rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]; ring
        have h1 : ‖(Circle.exp (ψ (m + n) k') : ℂ) - 1‖ ≤ η / (2 * (‖ξ‖ + 1)) := by linarith
        have h2 : ‖ξ‖ < ‖ξ‖ + 1 := lt_add_one _
        calc ‖(Circle.exp (ψ (m + n) k') : ℂ) - 1‖ * ‖ξ‖
            ≤ (η / (2 * (‖ξ‖ + 1))) * ‖ξ‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ < (η / (2 * (‖ξ‖ + 1))) * (‖ξ‖ + 1) := by
              exact mul_lt_mul_of_pos_left h2 (by positivity)
          _ = η / 2 := by field_simp
      linarith
    intro k n hkn
    by_cases hk0 : 0 ≤ k
    · lift k to ℕ using hk0
      apply hnonneg k n
      rwa [abs_of_nonneg (by positivity)] at hkn
    · have hkneg : 0 ≤ -k := by omega
      lift -k to ℕ using hkneg with j hj
      have hk_eq : k = -(j : ℤ) := by omega
      rw [hk_eq] at hkn ⊢
      have hj_lt : (j : ℝ) * ε / 2 ^ n < r := by
        push_cast at hkn
        rwa [neg_mul, neg_div, abs_neg, abs_of_nonneg (by positivity)] at hkn
      have hinv_norm : ‖(Udyad (-(j : ℤ)) n : H →L[ℂ] H) ξ - ξ‖ =
          ‖(Udyad (j : ℤ) n : H →L[ℂ] H) ξ - ξ‖ := by
        rw [← hUdyad_inv]
        calc ‖(((Udyad (j : ℤ) n)⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ - ξ‖
            = ‖(Udyad (j : ℤ) n : H →L[ℂ] H) ((((Udyad (j : ℤ) n)⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ - ξ)‖ :=
              (unitary_norm_apply _ _).symm
          _ = ‖ξ - (Udyad (j : ℤ) n : H →L[ℂ] H) ξ‖ := by rw [map_sub, unitary_coe_mul_inv]
          _ = ‖(Udyad (j : ℤ) n : H →L[ℂ] H) ξ - ξ‖ := norm_sub_rev _ _
      rw [hinv_norm]
      exact hnonneg j n hj_lt
  exact extend_dyadic_unitary γ ξ₀ hξ₀ δ ε hδ_pos hε_pos u₀ hu₀_proj hu₀_contAt
    Udyad hUdyad_scale hUdyad_add hUdyad_inv hUdyad_proj hUdyad_unif

/-! Section 6: Constructing the Weyl lift W from a basis -/

def orderedProd {I : Type w} {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : I → Multiplicative ℝ →* unitary (H →L[ℂ] H)) (c : I → ℝ) :
    List I → unitary (H →L[ℂ] H)
  | [] => 1
  | i :: L => U i (Multiplicative.ofAdd (c i)) * orderedProd U c L

def orderedPhase {I : Type w} {V : Type u} [AddCommGroup V] [Module ℝ V]
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : Module.Basis I ℝ V) (c : I → ℝ) : List I → ℝ
  | [] => 0
  | i :: L => (L.map (fun j => c i * c j * ω (b i) (b j))).sum + orderedPhase ω b c L

def orderedVec {I : Type w} {V : Type u} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis I ℝ V) (c : I → ℝ) : List I → V
  | [] => 0
  | i :: L => c i • b i + orderedVec b c L

def weylOnList {I : Type w} {V : Type u} [AddCommGroup V] [Module ℝ V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : I → Multiplicative ℝ →* unitary (H →L[ℂ] H))
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : Module.Basis I ℝ V) (c : I → ℝ) (L : List I) :
    unitary (H →L[ℂ] H) :=
  centralCircleHom H (Circle.exp (-orderedPhase ω b c L / 2)) * orderedProd U c L

lemma puProj_orderedProd {I : Type w} {V : Type u} [AddCommGroup V] [Module ℝ V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : Multiplicative V →* PU H) (b : Module.Basis I ℝ V)
    (U : I → Multiplicative ℝ →* unitary (H →L[ℂ] H))
    (hU : ∀ i t, puProj H (U i (Multiplicative.ofAdd t)) = φ (Multiplicative.ofAdd (t • b i)))
    (c : I → ℝ) (L : List I) :
    puProj H (orderedProd U c L) = φ (Multiplicative.ofAdd (orderedVec b c L)) := by
  induction L with
  | nil => simp [orderedProd, orderedVec]
  | cons i L ih =>
    rw [orderedProd, orderedVec, map_mul, hU, ih, ← map_mul, ← ofAdd_add]

lemma puProj_weylOnList {I : Type w} {V : Type u} [AddCommGroup V] [Module ℝ V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : Multiplicative V →* PU H) (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : Module.Basis I ℝ V)
    (U : I → Multiplicative ℝ →* unitary (H →L[ℂ] H))
    (hU : ∀ i t, puProj H (U i (Multiplicative.ofAdd t)) = φ (Multiplicative.ofAdd (t • b i)))
    (c : I → ℝ) (L : List I) :
    puProj H (weylOnList U ω b c L) = φ (Multiplicative.ofAdd (orderedVec b c L)) := by
  simp only [weylOnList, map_mul]
  have h1 : puProj H (centralCircleHom H (Circle.exp (-orderedPhase ω b c L / 2))) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨_, rfl⟩
  rw [h1, one_mul, puProj_orderedProd φ b U hU c L]

lemma orderedProd_filter {I : Type w} {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : I → Multiplicative ℝ →* unitary (H →L[ℂ] H)) (c : I → ℝ) (L : List I) :
    orderedProd U c L = orderedProd U c (L.filter (fun i => decide (c i ≠ 0))) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [orderedProd, List.filter_cons]
    by_cases h : c i = 0
    · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        ofAdd_zero, map_one, one_mul]
      exact ih
    · simp only [ne_eq, h, not_false_eq_true, decide_true, ↓reduceIte, orderedProd]
      rw [ih]

lemma orderedPhase_filter {I : Type w} {V : Type u} [AddCommGroup V] [Module ℝ V]
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : Module.Basis I ℝ V) (c : I → ℝ) (L : List I) :
    orderedPhase ω b c L = orderedPhase ω b c (L.filter (fun i => decide (c i ≠ 0))) := by
  have hsum_filter : ∀ (i : I) (M : List I),
      (M.map (fun j => c i * c j * ω (b i) (b j))).sum =
      ((M.filter (fun j => decide (c j ≠ 0))).map (fun j => c i * c j * ω (b i) (b j))).sum := by
    intro i M
    induction M with
    | nil => rfl
    | cons j M ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      by_cases h : c j = 0
      · simp only [h, mul_zero, zero_mul, zero_add, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ↓reduceIte]
        exact ih
      · simp only [ne_eq, h, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons,
          List.sum_cons]
        rw [ih]
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [orderedPhase, List.filter_cons]
    by_cases h : c i = 0
    · simp only [h, zero_mul, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h0 : (L.map (fun _ => (0 : ℝ))).sum = 0 := by
        induction L with
        | nil => rfl
        | cons _ _ ihL => simp
      rw [h0, zero_add]
      exact ih
    · simp only [ne_eq, h, not_false_eq_true, decide_true, ↓reduceIte, orderedPhase]
      rw [hsum_filter i L, ih]

lemma weylOnList_filter {I : Type w} {V : Type u} [AddCommGroup V] [Module ℝ V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : I → Multiplicative ℝ →* unitary (H →L[ℂ] H))
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : Module.Basis I ℝ V) (c : I → ℝ) (L : List I) :
    weylOnList U ω b c L = weylOnList U ω b c (L.filter (fun i => decide (c i ≠ 0))) := by
  unfold weylOnList
  rw [orderedProd_filter U c L, orderedPhase_filter ω b c L]

lemma list_eq_of_pairwise_lt_of_mem_iff {I : Type*} [LinearOrder I]
    {L₁ L₂ : List I} (h₁ : L₁.Pairwise (· < ·)) (h₂ : L₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons b bs =>
      exfalso
      have : b ∈ ([] : List I) := (hmem b).mpr (by simp)
      simp at this
  | cons a as ih =>
    cases L₂ with
    | nil =>
      exfalso
      have : a ∈ ([] : List I) := (hmem a).mp (by simp)
      simp at this
    | cons b bs =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        have ha : a ∈ b :: bs := (hmem a).mp (by simp)
        have hb : b ∈ a :: as := (hmem b).mpr (by simp)
        rcases List.mem_cons.mp ha with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · exfalso; exact lt_asymm (h₁.1 b hb') (h₂.1 a ha')
      subst hab
      congr 1
      apply ih h₁.2 h₂.2
      intro x
      have hx := hmem x
      simp only [List.mem_cons] at hx
      constructor
      · intro hxa
        have hne : x ≠ a := ne_of_gt (h₁.1 x hxa)
        exact (hx.mp (Or.inr hxa)).resolve_left hne
      · intro hxb
        have hne : x ≠ a := ne_of_gt (h₂.1 x hxb)
        exact (hx.mpr (Or.inr hxb)).resolve_left hne

lemma weylOnList_eq_of_support_subset {I : Type w} [LinearOrder I]
    {V : Type u} [AddCommGroup V] [Module ℝ V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : I → Multiplicative ℝ →* unitary (H →L[ℂ] H))
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : Module.Basis I ℝ V) (c : I →₀ ℝ)
    (L : List I) (hL_sorted : L.Pairwise (· < ·)) (hsub : ∀ i ∈ c.support, i ∈ L) :
    weylOnList U ω b c L = weylOnList U ω b c (c.support.sort (· ≤ ·)) := by
  rw [weylOnList_filter U ω b c L, weylOnList_filter U ω b c (c.support.sort (· ≤ ·))]
  congr 1
  have h1 : (L.filter (fun i => decide (c i ≠ 0))).Pairwise (· < ·) := hL_sorted.filter _
  have hsort_lt : (c.support.sort (· ≤ ·)).Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort c.support (· ≤ ·)
    have hnd := Finset.sort_nodup c.support (· ≤ ·)
    exact (hle.and hnd).imp (fun ⟨ha, hb⟩ => lt_of_le_of_ne ha hb)
  have h2 : ((c.support.sort (· ≤ ·)).filter (fun i => decide (c i ≠ 0))).Pairwise (· < ·) :=
    hsort_lt.filter _
  apply list_eq_of_pairwise_lt_of_mem_iff h1 h2
  intro x
  simp only [List.mem_filter, decide_eq_true_eq, Finset.mem_sort, Finsupp.mem_support_iff]
  constructor
  · rintro ⟨_, hx⟩; exact ⟨hx, hx⟩
  · rintro ⟨hx, _⟩; exact ⟨hsub x (Finsupp.mem_support_iff.mpr hx), hx⟩

lemma omega_orderedVec_right {I : Type w} {V : Type u} [AddCommGroup V] [Module ℝ V]
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : Module.Basis I ℝ V) (x : V) (c : I → ℝ) (L : List I) :
    ω x (orderedVec b c L) = (L.map (fun j => c j * ω x (b j))).sum := by
  induction L with
  | nil => simp [orderedVec]
  | cons j L ih => simp [orderedVec, ih]

lemma omega_orderedVec_left {I : Type w} {V : Type u} [AddCommGroup V] [Module ℝ V]
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : Module.Basis I ℝ V) (c : I → ℝ) (L : List I) (y : V) :
    ω (orderedVec b c L) y = (L.map (fun i => c i * ω (b i) y)).sum := by
  induction L with
  | nil => simp [orderedVec]
  | cons i L ih => simp [orderedVec, ih]

lemma weylOnList_mul {I : Type w} {V : Type u} [AddCommGroup V] [Module ℝ V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (φ : Multiplicative V →* PU H) (hφ : IsRaySOTContinuous φ) (b : Module.Basis I ℝ V)
    (U : I → Multiplicative ℝ →* unitary (H →L[ℂ] H))
    (hU : ∀ i t, puProj H (U i (Multiplicative.ofAdd t)) = φ (Multiplicative.ofAdd (t • b i)))
    (c₁ c₂ : I → ℝ) (L : List I) :
    weylOnList U (omegaForm φ hφ) b c₁ L * weylOnList U (omegaForm φ hφ) b c₂ L =
      centralCircleHom H (Circle.exp (omegaForm φ hφ (orderedVec b c₁ L) (orderedVec b c₂ L) / 2)) *
        weylOnList U (omegaForm φ hφ) b (c₁ + c₂) L := by
  set ω := omegaForm φ hφ
  have hprod_mul : ∀ M : List I,
      orderedProd U c₁ M * orderedProd U c₂ M =
        centralCircleHom H (Circle.exp
          (-orderedPhase ω b (c₁ + c₂) M / 2 + orderedPhase ω b c₁ M / 2 + orderedPhase ω b c₂ M / 2 +
            ω (orderedVec b c₁ M) (orderedVec b c₂ M) / 2)) *
          orderedProd U (c₁ + c₂) M := by
    intro M
    induction M with
    | nil => simp [orderedProd, orderedPhase, orderedVec]
    | cons i M ih =>
      simp only [orderedProd]
      have hcomm : orderedProd U c₁ M * U i (Multiplicative.ofAdd (c₂ i)) =
          centralCircleHom H (Circle.exp (ω (orderedVec b c₁ M) (c₂ i • b i))) *
            (U i (Multiplicative.ofAdd (c₂ i)) * orderedProd U c₁ M) := by
        rw [← commutator_eq_exp_omegaForm φ hφ]
        exact commutator_spec φ (puProj_orderedProd φ b U hU c₁ M) (hU i (c₂ i))
      have hUi : U i (Multiplicative.ofAdd (c₁ i)) * U i (Multiplicative.ofAdd (c₂ i)) =
          U i (Multiplicative.ofAdd ((c₁ + c₂) i)) := by
        rw [← map_mul, ← ofAdd_add]; rfl
      calc U i (Multiplicative.ofAdd (c₁ i)) * orderedProd U c₁ M *
            (U i (Multiplicative.ofAdd (c₂ i)) * orderedProd U c₂ M)
          = U i (Multiplicative.ofAdd (c₁ i)) *
            (orderedProd U c₁ M * U i (Multiplicative.ofAdd (c₂ i))) * orderedProd U c₂ M := by
            simp only [mul_assoc]
        _ = U i (Multiplicative.ofAdd (c₁ i)) *
            (centralCircleHom H (Circle.exp (ω (orderedVec b c₁ M) (c₂ i • b i))) *
              (U i (Multiplicative.ofAdd (c₂ i)) * orderedProd U c₁ M)) * orderedProd U c₂ M := by
            rw [hcomm]
        _ = centralCircleHom H (Circle.exp (ω (orderedVec b c₁ M) (c₂ i • b i))) *
            (U i (Multiplicative.ofAdd ((c₁ + c₂) i)) * (orderedProd U c₁ M * orderedProd U c₂ M)) := by
            rw [← mul_assoc (U i _), ← centralCircleHom_mul_comm, mul_assoc, mul_assoc, ← hUi]
            simp only [mul_assoc]
        _ = centralCircleHom H (Circle.exp
              (ω (orderedVec b c₁ M) (c₂ i • b i) +
                (-orderedPhase ω b (c₁ + c₂) M / 2 + orderedPhase ω b c₁ M / 2 + orderedPhase ω b c₂ M / 2 +
                  ω (orderedVec b c₁ M) (orderedVec b c₂ M) / 2))) *
            (U i (Multiplicative.ofAdd ((c₁ + c₂) i)) * orderedProd U (c₁ + c₂) M) := by
            rw [ih, ← mul_assoc (U i _), ← centralCircleHom_mul_comm,
              ← mul_assoc (centralCircleHom H _), ← mul_assoc (centralCircleHom H _),
              ← map_mul, ← Circle.exp_add, mul_assoc]
        _ = centralCircleHom H (Circle.exp
              (-orderedPhase ω b (c₁ + c₂) (i :: M) / 2 + orderedPhase ω b c₁ (i :: M) / 2 +
                orderedPhase ω b c₂ (i :: M) / 2 +
                ω (orderedVec b c₁ (i :: M)) (orderedVec b c₂ (i :: M)) / 2)) *
            (U i (Multiplicative.ofAdd ((c₁ + c₂) i)) * orderedProd U (c₁ + c₂) M) := by
            congr 2
            simp only [orderedPhase, orderedVec, map_add, LinearMap.add_apply, map_smul,
              LinearMap.smul_apply, smul_eq_mul]
            have hS1 : (M.map (fun j => (c₁ + c₂) i * (c₁ + c₂) j * ω (b i) (b j))).sum =
                (M.map (fun j => c₁ i * c₁ j * ω (b i) (b j))).sum +
                (M.map (fun j => c₂ i * c₂ j * ω (b i) (b j))).sum +
                c₁ i * ω (b i) (orderedVec b c₂ M) +
                c₂ i * ω (b i) (orderedVec b c₁ M) := by
              rw [omega_orderedVec_right, omega_orderedVec_right]
              clear ih hcomm
              induction M with
              | nil => simp
              | cons j M ihM =>
                simp only [List.map_cons, List.sum_cons]
                rw [ihM]
                simp only [Pi.add_apply]
                ring
            have hswap : ω (orderedVec b c₁ M) (b i) = -ω (b i) (orderedVec b c₁ M) :=
              omegaFun_swap φ hφ (b i) (orderedVec b c₁ M)
            have hself : ω (b i) (b i) = 0 := omegaForm_isAlternating φ hφ (b i)
            congr 1
            rw [hS1, hswap, hself]
            ring
  simp only [weylOnList]
  calc centralCircleHom H (Circle.exp (-orderedPhase ω b c₁ L / 2)) * orderedProd U c₁ L *
        (centralCircleHom H (Circle.exp (-orderedPhase ω b c₂ L / 2)) * orderedProd U c₂ L)
      = centralCircleHom H (Circle.exp (-orderedPhase ω b c₁ L / 2 + -orderedPhase ω b c₂ L / 2)) *
        (orderedProd U c₁ L * orderedProd U c₂ L) := by
        simp only [mul_assoc]
        rw [← mul_assoc (orderedProd U c₁ L), ← centralCircleHom_mul_comm,
          ← mul_assoc (centralCircleHom H _), ← mul_assoc (centralCircleHom H _),
          ← map_mul, ← Circle.exp_add, mul_assoc]
    _ = centralCircleHom H (Circle.exp (ω (orderedVec b c₁ L) (orderedVec b c₂ L) / 2)) *
        (centralCircleHom H (Circle.exp (-orderedPhase ω b (c₁ + c₂) L / 2)) *
          orderedProd U (c₁ + c₂) L) := by
        rw [hprod_mul L, ← mul_assoc, ← map_mul, ← Circle.exp_add, ← mul_assoc, ← map_mul,
          ← Circle.exp_add]
        congr 3; ring

lemma list_map_sum_sort {I : Type w} [LinearOrder I] {M : Type u} [AddCommMonoid M]
    (S : Finset I) (g : I → M) :
    ((S.sort (· ≤ ·)).map g).sum = ∑ i ∈ S, g i := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq S (· ≤ ·)]
  rfl

lemma orderedVec_sort_eq {I : Type w} [LinearOrder I]
    {V : Type u} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis I ℝ V) (f : V) :
    orderedVec b (b.repr f) ((b.repr f).support.sort (· ≤ ·)) = f := by
  have h1 : ∀ L : List I, orderedVec b (b.repr f) L = (L.map (fun i => b.repr f i • b i)).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons i L ih => simp [orderedVec, ih]
  rw [h1, list_map_sum_sort]
  exact b.linearCombination_repr f

lemma continuous_weylOnList {X : Type*} [TopologicalSpace X]
    {I : Type w} {V : Type u} [AddCommGroup V] [Module ℝ V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : I → Multiplicative ℝ →* unitary (H →L[ℂ] H))
    (hU_cont : ∀ i, @Continuous ℝ _ _ (unitarySOT H) (fun t => U i (Multiplicative.ofAdd t)))
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : Module.Basis I ℝ V)
    (c : X → I → ℝ) (hc : ∀ i, Continuous (fun x => c x i)) (L : List I) :
    @Continuous X _ _ (unitarySOT H) (fun x => weylOnList U ω b (c x) L) := by
  have hsum : ∀ (i : I) (M : List I),
      Continuous (fun x => (M.map (fun j => c x i * c x j * ω (b i) (b j))).sum) := by
    intro i M
    induction M with
    | nil => exact continuous_const
    | cons j M ihM =>
      simp only [List.map_cons, List.sum_cons]
      exact (((hc i).mul (hc j)).mul continuous_const).add ihM
  have hphase : Continuous (fun x => orderedPhase ω b (c x) L) := by
    induction L with
    | nil => exact continuous_const
    | cons i L ih =>
      simp only [orderedPhase]
      exact (hsum i L).add ih
  have hprod : @Continuous X _ _ (unitarySOT H) (fun x => orderedProd U (c x) L) := by
    clear hphase
    induction L with
    | nil => exact continuous_unitarySOT_const 1
    | cons i L ih =>
      simp only [orderedProd]
      have hUi : @Continuous X _ _ (unitarySOT H) (fun x => U i (Multiplicative.ofAdd (c x i))) := by
        let _ : TopologicalSpace (unitary (H →L[ℂ] H)) := unitarySOT H
        exact (hU_cont i).comp (hc i)
      exact continuous_unitarySOT_mul hUi ih
  have hcirc : Continuous (fun x => Circle.exp (-orderedPhase ω b (c x) L / 2)) :=
    Circle.exp.continuous.comp (hphase.neg.div_const 2)
  exact continuous_unitarySOT_mul (continuous_unitarySOT_centralCircleHom hcirc) hprod

lemma build_weyl_lift_from_basis {I : Type w} [LinearOrder I]
    {V : Type u} [AddCommGroup V] [Module ℝ V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (φ : Multiplicative V →* PU H) (hφ : IsRaySOTContinuous φ) (b : Module.Basis I ℝ V) :
    ∃ W : V → unitary (H →L[ℂ] H),
      IsWeylLift φ (omegaForm φ hφ) W ∧
      (∀ (f : V) (ξ : H), Continuous (fun t : ℝ => (W (t • f) : H →L[ℂ] H) ξ)) ∧
      (∀ (L : List I), L.Pairwise (· < ·) →
        (∀ f : V, ∀ i ∈ (b.repr f).support, i ∈ L) →
        ∃ (U : I → Multiplicative ℝ →* unitary (H →L[ℂ] H)),
          (∀ i, @Continuous ℝ _ _ (unitarySOT H) (fun t => U i (Multiplicative.ofAdd t))) ∧
          ∀ f : V, W f = weylOnList U (omegaForm φ hφ) b (b.repr f) L) := by
  have hlift_exists : ∀ i : I,
      ∃ U : Multiplicative ℝ →* unitary (H →L[ℂ] H),
        (∀ t : ℝ, puProj H (U (Multiplicative.ofAdd t)) = φ (Multiplicative.ofAdd (t • b i))) ∧
        @Continuous ℝ _ _ (unitarySOT H) (fun t => U (Multiplicative.ofAdd t)) := by
    intro i
    let γ : Multiplicative ℝ →* PU H :=
      { toFun := fun t => φ (Multiplicative.ofAdd (Multiplicative.toAdd t • b i))
        map_one' := by change φ (Multiplicative.ofAdd ((0 : ℝ) • b i)) = 1; simp
        map_mul' := fun t s => by
          change φ (Multiplicative.ofAdd ((Multiplicative.toAdd t + Multiplicative.toAdd s) • b i)) = _
          rw [add_smul, ofAdd_add, map_mul] }
    exact lift_one_param_subgroup γ (hφ (b i))
  let U : I → Multiplicative ℝ →* unitary (H →L[ℂ] H) := fun i => Classical.choose (hlift_exists i)
  have hU_proj : ∀ i t, puProj H (U i (Multiplicative.ofAdd t)) = φ (Multiplicative.ofAdd (t • b i)) :=
    fun i => (Classical.choose_spec (hlift_exists i)).1
  have hU_cont : ∀ i, @Continuous ℝ _ _ (unitarySOT H) (fun t => U i (Multiplicative.ofAdd t)) :=
    fun i => (Classical.choose_spec (hlift_exists i)).2
  let ω := omegaForm φ hφ
  let W : V → unitary (H →L[ℂ] H) :=
    fun f => weylOnList U ω b (b.repr f) ((b.repr f).support.sort (· ≤ ·))
  have hW_proj : ∀ f, puProj H (W f) = φ (Multiplicative.ofAdd f) := by
    intro f
    simp only [W]
    rw [puProj_weylOnList φ ω b U hU_proj, orderedVec_sort_eq]
  have hW_mul : ∀ f g, ((W f * W g : unitary (H →L[ℂ] H)) : H →L[ℂ] H) =
      Complex.exp (Complex.I * ((ω f g / 2 : ℝ) : ℂ)) • (W (f + g) : H →L[ℂ] H) := by
    intro f g
    let S : Finset I := (b.repr f).support ∪ (b.repr g).support
    let L : List I := S.sort (· ≤ ·)
    have hL_sorted : L.Pairwise (· < ·) := by
      have hle := Finset.pairwise_sort S (· ≤ ·)
      have hnd := Finset.sort_nodup S (· ≤ ·)
      exact (hle.and hnd).imp (fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2)
    have hf_sub : ∀ i ∈ (b.repr f).support, i ∈ L := fun i hi =>
      (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union_left _ hi)
    have hg_sub : ∀ i ∈ (b.repr g).support, i ∈ L := fun i hi =>
      (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union_right _ hi)
    have hfg_sub : ∀ i ∈ (b.repr (f + g)).support, i ∈ L := by
      intro i hi
      rw [map_add] at hi
      exact (Finset.mem_sort (· ≤ ·)).mpr (Finsupp.support_add hi)
    have hWf : W f = weylOnList U ω b (b.repr f) L :=
      (weylOnList_eq_of_support_subset U ω b (b.repr f) L hL_sorted hf_sub).symm
    have hWg : W g = weylOnList U ω b (b.repr g) L :=
      (weylOnList_eq_of_support_subset U ω b (b.repr g) L hL_sorted hg_sub).symm
    have hWfg : W (f + g) = weylOnList U ω b (b.repr f + b.repr g) L := by
      have h := (weylOnList_eq_of_support_subset U ω b (b.repr (f + g)) L hL_sorted hfg_sub).symm
      simpa only [W, map_add, Finsupp.coe_add] using h
    have hvec_f : orderedVec b (b.repr f) L = f := by
      have h1 : ∀ M : List I, orderedVec b (b.repr f) M = (M.map (fun i => b.repr f i • b i)).sum := by
        intro M; induction M with | nil => rfl | cons i M ih => simp [orderedVec, ih]
      rw [h1, list_map_sum_sort, ← Finset.sum_subset Finset.subset_union_left (fun i _ hi => by
        simp [Finsupp.notMem_support_iff.mp hi])]
      exact b.linearCombination_repr f
    have hvec_g : orderedVec b (b.repr g) L = g := by
      have h1 : ∀ M : List I, orderedVec b (b.repr g) M = (M.map (fun i => b.repr g i • b i)).sum := by
        intro M; induction M with | nil => rfl | cons i M ih => simp [orderedVec, ih]
      rw [h1, list_map_sum_sort, ← Finset.sum_subset Finset.subset_union_right (fun i _ hi => by
        simp [Finsupp.notMem_support_iff.mp hi])]
      exact b.linearCombination_repr g
    have hmul := weylOnList_mul φ hφ b U hU_proj (b.repr f) (b.repr g) L
    rw [← hWf, ← hWg, ← hWfg, hvec_f, hvec_g] at hmul
    have hcoe := congrArg (fun u : unitary (H →L[ℂ] H) => (u : H →L[ℂ] H)) hmul
    rw [centralCircleHom_mul_apply, Circle.coe_exp] at hcoe
    rw [hcoe]
    congr 2; ring
  have hW_zero : W 0 = 1 := by
    simp [W, weylOnList, orderedPhase, orderedProd]
  have hW_neg : ∀ f, W (-f) = star (W f) := by
    intro f
    have h1 := hW_mul f (-f)
    rw [map_neg, omegaForm_isAlternating φ hφ f, neg_zero, zero_div, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, one_smul, add_neg_cancel, hW_zero] at h1
    have h2 : W f * W (-f) = 1 := Subtype.ext h1
    have h3 : W (-f) = (W f)⁻¹ := eq_inv_of_mul_eq_one_right h2
    rw [h3]
    rfl
  have hW_comm : ∀ f g, ((W f * W g : unitary (H →L[ℂ] H)) : H →L[ℂ] H) =
      Complex.exp (Complex.I * (ω f g : ℂ)) • ((W g * W f : unitary (H →L[ℂ] H)) : H →L[ℂ] H) := by
    intro f g
    rw [hW_mul f g, hW_mul g f, add_comm g f, smul_smul, ← Complex.exp_add]
    have hswap : ω g f = -ω f g := omegaFun_swap φ hφ f g
    rw [hswap]
    congr 2
    push_cast; ring
  have hW_ray : ∀ (f : V) (ξ : H), Continuous (fun t : ℝ => (W (t • f) : H →L[ℂ] H) ξ) := by
    intro f
    let L : List I := (b.repr f).support.sort (· ≤ ·)
    have hL_sorted : L.Pairwise (· < ·) := by
      have hle := Finset.pairwise_sort (b.repr f).support (· ≤ ·)
      have hnd := Finset.sort_nodup (b.repr f).support (· ≤ ·)
      exact (hle.and hnd).imp (fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2)
    have heq : (fun t : ℝ => W (t • f)) =
        (fun t : ℝ => weylOnList U ω b (fun i => t * b.repr f i) L) := by
      funext t
      have hsub : ∀ i ∈ (b.repr (t • f)).support, i ∈ L := by
        intro i hi
        rw [map_smul] at hi
        exact (Finset.mem_sort (· ≤ ·)).mpr (Finsupp.support_smul hi)
      have h := (weylOnList_eq_of_support_subset U ω b (b.repr (t • f)) L hL_sorted hsub).symm
      have hfun : (⇑(b.repr (t • f)) : I → ℝ) = fun i => t * b.repr f i := by
        funext i; simp
      change weylOnList U ω b (b.repr (t • f)) ((b.repr (t • f)).support.sort (· ≤ ·)) = _
      rw [h, hfun]
    rw [← continuous_unitarySOT_iff, heq]
    exact continuous_weylOnList U hU_cont ω b (fun t i => t * b.repr f i)
      (fun i => continuous_id.mul continuous_const) L
  refine ⟨W, ⟨hW_proj, hW_neg, hW_mul, hW_comm⟩, hW_ray, ?_⟩
  intro L hL_sorted hsub
  refine ⟨U, hU_cont, fun f => ?_⟩
  exact (weylOnList_eq_of_support_subset U ω b (b.repr f) L hL_sorted (hsub f)).symm

/-! Section 7: Part (1) Discontinuous counterexample -/

lemma exists_nonlinear_additive_real : ∃ α : ℝ →+ ℝ, α 1 = 1 ∧ α (Real.sqrt 2) = 0 := by
  have hli : LinearIndependent ℚ (![1, Real.sqrt 2] : Fin 2 → ℝ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℝ) * 1 + (g 1 : ℝ) * Real.sqrt 2 = 0 := by
      simpa [Fin.sum_univ_two, Rat.smul_def] using hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have h1r : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h1
      have hrat : Real.sqrt 2 = ↑(-g 0 / g 1) := by
        push_cast
        field_simp
        linarith
      exact irrational_sqrt_two ⟨-g 0 / g 1, hrat.symm⟩
    have hg0 : g 0 = 0 := by
      rw [hg1, Rat.cast_zero, zero_mul, add_zero, mul_one] at hsum
      exact Rat.cast_eq_zero.mp hsum
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  let s : Set ℝ := Set.range (![1, Real.sqrt 2] : Fin 2 → ℝ)
  have hli_s : LinearIndepOn ℚ id s := by
    have heq : (![1, Real.sqrt 2] : Fin 2 → ℝ) ∘ (Equiv.ofInjective _ hli.injective).symm =
        (Subtype.val : s → ℝ) := by
      funext x
      exact congrArg Subtype.val ((Equiv.ofInjective _ hli.injective).apply_symm_apply x)
    have h1 : LinearIndependent ℚ (Subtype.val : s → ℝ) := by
      rw [← heq]
      exact hli.comp _ (Equiv.injective _)
    exact h1
  let b := Module.Basis.extend hli_s
  let f : LinearIndepOn.extend hli_s (Set.subset_univ s) → ℚ := fun x =>
    if (x : ℝ) = 1 then 1 else 0
  let φ : ℝ →ₗ[ℚ] ℚ := b.constr ℚ f
  refine ⟨(Rat.castHom ℝ).toAddMonoidHom.comp φ.toAddMonoidHom, ?_, ?_⟩
  · have h1_mem : (1 : ℝ) ∈ LinearIndepOn.extend hli_s (Set.subset_univ s) :=
      LinearIndepOn.subset_extend hli_s (Set.subset_univ s) ⟨0, rfl⟩
    have hb1 : b ⟨1, h1_mem⟩ = 1 := Module.Basis.extend_apply_self hli_s ⟨1, h1_mem⟩
    change (φ 1 : ℝ) = 1
    conv_lhs => rw [← hb1, Module.Basis.constr_basis]
    simp [f]
  · have h2_mem : Real.sqrt 2 ∈ LinearIndepOn.extend hli_s (Set.subset_univ s) :=
      LinearIndepOn.subset_extend hli_s (Set.subset_univ s) ⟨1, rfl⟩
    have hb2 : b ⟨Real.sqrt 2, h2_mem⟩ = Real.sqrt 2 :=
      Module.Basis.extend_apply_self hli_s ⟨Real.sqrt 2, h2_mem⟩
    change (φ (Real.sqrt 2) : ℝ) = 0
    rw [← hb2, Module.Basis.constr_basis]
    have hne : Real.sqrt 2 ≠ 1 := by
      intro h
      have hsq : Real.sqrt 2 ^ 2 = 1 ^ 2 := by rw [h]
      rw [Real.sq_sqrt (by norm_num)] at hsq
      norm_num at hsq
    simp [f, hne]

abbrev L2R : Type := lp (fun _ : ℝ => ℂ) 2

lemma l2R_nontrivial : Nontrivial L2R := by
  refine ⟨⟨0, lp.single 2 (0 : ℝ) (1 : ℂ), ?_⟩⟩
  intro h
  have h0 := congrArg (fun x : L2R => x 0) h
  simp at h0

def shiftModOp (α : ℝ →+ ℝ) (p : ℝ × ℝ) : L2R →L[ℂ] L2R := by
  let f : L2R → L2R := fun ξ =>
    ⟨fun t => (Circle.exp (p.2 * α t) : ℂ) * ξ (t - p.1), by
      change Memℓp _ 2
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
      have hsum : Summable (fun t : ℝ => ‖ξ t‖ ^ (2 : ENNReal).toReal) :=
        (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp (lp.memℓp ξ)
      have hcomp : Summable (fun t : ℝ => ‖ξ (t - p.1)‖ ^ (2 : ENNReal).toReal) :=
        (Equiv.summable_iff (Equiv.subRight p.1)).mpr hsum
      simpa only [norm_mul, Circle.norm_coe, one_mul] using hcomp⟩
  have hnorm_eq : ∀ ξ : L2R, ‖f ξ‖ = ‖ξ‖ := by
    intro ξ
    have h1 := lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal) (f ξ)
    have h2 := lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal) ξ
    rw [h1, h2]
    congr 1
    have htsum : (∑' t : ℝ, ‖(Circle.exp (p.2 * α t) : ℂ) * ξ (t - p.1)‖ ^ (2 : ENNReal).toReal) =
        ∑' t : ℝ, ‖ξ (t - p.1)‖ ^ (2 : ENNReal).toReal := by
      congr 1; funext t; rw [norm_mul, Circle.norm_coe, one_mul]
    exact htsum.trans (Equiv.tsum_eq (Equiv.subRight p.1) (fun t => ‖ξ t‖ ^ (2 : ENNReal).toReal))
  exact LinearMap.mkContinuous
    { toFun := f
      map_add' := fun ξ η => by
        ext t; change (f (ξ + η)) t = (f ξ) t + (f η) t; simp [f, mul_add]
      map_smul' := fun c ξ => by
        ext t; simp [f]; ring }
    1 (fun ξ => by simp [hnorm_eq])

lemma shiftModOp_apply (α : ℝ →+ ℝ) (p : ℝ × ℝ) (ξ : L2R) (t : ℝ) :
    (shiftModOp α p ξ) t = (Circle.exp (p.2 * α t) : ℂ) * ξ (t - p.1) := rfl

lemma shiftModOp_mul (α : ℝ →+ ℝ) (p q : ℝ × ℝ) :
    shiftModOp α p * shiftModOp α q =
      (Circle.exp (-(q.2 * α p.1)) : ℂ) • shiftModOp α (p + q) := by
  ext ξ t
  change (shiftModOp α p (shiftModOp α q ξ)) t =
    (Circle.exp (-(q.2 * α p.1)) : ℂ) * (shiftModOp α (p + q) ξ) t
  simp only [shiftModOp_apply, Prod.fst_add, Prod.snd_add, map_sub]
  rw [show t - p.1 - q.1 = t - (p.1 + q.1) by ring]
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  simp only [Circle.coe_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma shiftModOp_zero (α : ℝ →+ ℝ) : shiftModOp α (0, 0) = 1 := by
  ext ξ t
  simp [shiftModOp_apply]

lemma shiftModOp_mem_unitary (α : ℝ →+ ℝ) (p : ℝ × ℝ) :
    shiftModOp α p ∈ unitary (L2R →L[ℂ] L2R) := by
  let S : L2R →L[ℂ] L2R := (Circle.exp (-(p.2 * α p.1)) : ℂ) • shiftModOp α (-p)
  apply unitary_of_isometry_inv (shiftModOp α p) S
  · simp only [S, mul_smul_comm, shiftModOp_mul, smul_smul, add_neg_cancel]
    have h0 : shiftModOp α 0 = 1 := shiftModOp_zero α
    rw [h0, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add]
    have harg : ((-(p.2 * α p.1) : ℝ) : ℂ) * Complex.I + ((-((-p).2 * α p.1) : ℝ) : ℂ) * Complex.I = 0 := by
      simp only [Prod.snd_neg]; push_cast; ring
    rw [harg, Complex.exp_zero, one_smul]
  · simp only [S, smul_mul_assoc, shiftModOp_mul, smul_smul, neg_add_cancel]
    have h0 : shiftModOp α 0 = 1 := shiftModOp_zero α
    rw [h0, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add]
    have harg : ((-(p.2 * α p.1) : ℝ) : ℂ) * Complex.I + ((-(p.2 * α (-p).1) : ℝ) : ℂ) * Complex.I = 0 := by
      simp only [Prod.fst_neg, map_neg]; push_cast; ring
    rw [harg, Complex.exp_zero, one_smul]
  · intro ξ
    have h1 := lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal) (shiftModOp α p ξ)
    have h2 := lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal) ξ
    rw [h1, h2]
    congr 1
    have htsum : (∑' t : ℝ, ‖(Circle.exp (p.2 * α t) : ℂ) * ξ (t - p.1)‖ ^ (2 : ENNReal).toReal) =
        ∑' t : ℝ, ‖ξ (t - p.1)‖ ^ (2 : ENNReal).toReal := by
      congr 1; funext t; rw [norm_mul, Circle.norm_coe, one_mul]
    exact htsum.trans (Equiv.tsum_eq (Equiv.subRight p.1) (fun t => ‖ξ t‖ ^ (2 : ENNReal).toReal))

lemma part1 :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V)
      (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : Nontrivial H) (φ : Multiplicative V →* PU H),
      ∀ (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (W : V → unitary (H →L[ℂ] H)),
        IsAlternating ω →
        (∀ f, puProj H (W f) = φ (Multiplicative.ofAdd f)) →
        ¬ ∀ f g, ((W f * W g : unitary (H →L[ℂ] H)) : H →L[ℂ] H) =
            Complex.exp (Complex.I * (ω f g : ℂ)) •
              ((W g * W f : unitary (H →L[ℂ] H)) : H →L[ℂ] H) := by
  obtain ⟨α, hα1, hα2⟩ := exists_nonlinear_additive_real
  let U : ℝ × ℝ → unitary (L2R →L[ℂ] L2R) := fun p => ⟨shiftModOp α p, shiftModOp_mem_unitary α p⟩
  let φ : Multiplicative (ℝ × ℝ) →* PU L2R :=
    { toFun := fun p => puProj L2R (U (Multiplicative.toAdd p))
      map_one' := by
        have h0 : U (0, 0) = 1 := Subtype.ext (shiftModOp_zero α)
        change puProj L2R (U (0, 0)) = 1
        rw [h0, map_one]
      map_mul' := fun p q => by
        change puProj L2R (U (Multiplicative.toAdd p + Multiplicative.toAdd q)) =
          puProj L2R (U (Multiplicative.toAdd p)) * puProj L2R (U (Multiplicative.toAdd q))
        rw [← map_mul]
        symm
        rw [puProj_eq_iff]
        refine ⟨Circle.exp (-(Multiplicative.toAdd q).2 * α (Multiplicative.toAdd p).1), ?_⟩
        apply Subtype.ext
        rw [centralCircleHom_mul_apply]
        simpa [U] using shiftModOp_mul α (Multiplicative.toAdd p) (Multiplicative.toAdd q) }
  have : Nontrivial L2R := l2R_nontrivial
  refine ⟨ℝ × ℝ, inferInstance, inferInstance, L2R, inferInstance, inferInstance, inferInstance,
    inferInstance, φ, ?_⟩
  intro ω W _hω_alt hW_proj hW_comm
  have hα_eq : ∀ x : ℝ, α x = -ω (x, 0) (0, 1) := by
    intro x
    have hdiff : ∀ y : ℝ, Circle.exp ((ω (x, 0) (0, 1) + α x) * y) = 1 := by
      intro y
      have hc1 : commutator φ (x, 0) (0, y) = Circle.exp (ω (x, 0) (0, y)) := by
        apply commutator_eq_of_eq φ (hW_proj (x, 0)) (hW_proj (0, y))
        apply Subtype.ext
        rw [centralCircleHom_mul_apply, Circle.coe_exp, hW_comm (x, 0) (0, y)]
        congr 2; ring
      have hc2 : commutator φ (x, 0) (0, y) = Circle.exp (-(y * α x)) := by
        apply commutator_eq_of_eq φ (show puProj L2R (U (x, 0)) = _ from rfl)
          (show puProj L2R (U (0, y)) = _ from rfl)
        apply Subtype.ext
        rw [centralCircleHom_mul_apply]
        change shiftModOp α (x, 0) * shiftModOp α (0, y) =
          (Circle.exp (-(y * α x)) : ℂ) • (shiftModOp α (0, y) * shiftModOp α (x, 0))
        rw [shiftModOp_mul, shiftModOp_mul]
        simp [Prod.mk_add_mk]
      have heq := hc1.symm.trans hc2
      have hlin : ω (x, 0) (0, y) = y * ω (x, 0) (0, 1) := by
        have h : (0, y) = y • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        rw [h, map_smul, smul_eq_mul]
      rw [hlin] at heq
      have h3 : Circle.exp (y * ω (x, 0) (0, 1)) / Circle.exp (-(y * α x)) = 1 := by
        rw [heq, div_self']
      rw [← Circle.exp_sub] at h3
      convert h3 using 2; ring
    linarith [exp_eq_one_forall_imp_zero hdiff]
  have h2 : α (Real.sqrt 2) = Real.sqrt 2 * α 1 := by
    rw [hα_eq (Real.sqrt 2), hα_eq 1]
    have h : (Real.sqrt 2, (0 : ℝ)) = Real.sqrt 2 • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
    rw [h, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [hα1, hα2, mul_one] at h2
  have hsq : Real.sqrt 2 ^ 2 = 0 := by rw [← h2]; norm_num
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-! Section 8: Parts (2) and (3) -/

lemma part2 (V : Type u) [AddCommGroup V] [Module ℝ V]
    (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (φ : Multiplicative V →* PU H) (hφ : IsRaySOTContinuous φ) :
    ∃! ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ,
      IsAlternating ω ∧
      ∃ W : V → unitary (H →L[ℂ] H),
        IsWeylLift φ ω W ∧
        ∀ (f : V) (ξ : H), Continuous (fun t : ℝ => (W (t • f) : H →L[ℂ] H) ξ) := by
  let b := Module.Basis.ofVectorSpace ℝ V
  let _ := Classical.decRel (WellOrderingRel (α := Module.Basis.ofVectorSpaceIndex ℝ V))
  let _ : LinearOrder (Module.Basis.ofVectorSpaceIndex ℝ V) := linearOrderOfSTO WellOrderingRel
  obtain ⟨W, hW_lift, hW_ray, _⟩ := build_weyl_lift_from_basis φ hφ b
  refine ⟨omegaForm φ hφ, ⟨omegaForm_isAlternating φ hφ, W, hW_lift, hW_ray⟩, ?_⟩
  rintro ω ⟨_, W', hW'_lift, _⟩
  exact omega_unique_of_isWeylLift φ hφ ω W' hW'_lift

lemma part3 (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (φ : Multiplicative V →* PU H) (hφ : IsRaySOTContinuous φ) :
    ∃! ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ,
      IsAlternating ω ∧
      ∃ W : V → unitary (H →L[ℂ] H),
        IsWeylLift φ ω W ∧
        ∀ ξ : H, Continuous (fun f : V => (W f : H →L[ℂ] H) ξ) := by
  let b := Module.finBasis ℝ V
  obtain ⟨W, hW_lift, _, hW_list⟩ := build_weyl_lift_from_basis φ hφ b
  let L : List (Fin (Module.finrank ℝ V)) := (Finset.univ : Finset (Fin (Module.finrank ℝ V))).sort (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort (Finset.univ : Finset (Fin (Module.finrank ℝ V))) (· ≤ ·)
    have hnd := Finset.sort_nodup (Finset.univ : Finset (Fin (Module.finrank ℝ V))) (· ≤ ·)
    exact (hle.and hnd).imp (fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2)
  have hsub : ∀ f : V, ∀ i ∈ (b.repr f).support, i ∈ L := fun _ i _ =>
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ i)
  obtain ⟨U, hU_cont, hW_eq⟩ := hW_list L hL_sorted hsub
  have hW_cont : ∀ ξ : H, Continuous (fun f : V => (W f : H →L[ℂ] H) ξ) := by
    rw [← continuous_unitarySOT_iff]
    have hfun : W = fun f : V => weylOnList U (omegaForm φ hφ) b (fun i => b.repr f i) L := by
      funext f; exact hW_eq f
    rw [hfun]
    have hcoord_cont : ∀ i : Fin (Module.finrank ℝ V), Continuous (fun f : V => b.repr f i) := by
      intro i
      exact (continuous_apply i).comp b.equivFunL.continuous
    exact continuous_weylOnList U hU_cont (omegaForm φ hφ) b (fun f i => b.repr f i) hcoord_cont L
  refine ⟨omegaForm φ hφ, ⟨omegaForm_isAlternating φ hφ, W, hW_lift, hW_cont⟩, ?_⟩
  rintro ω ⟨_, W', hW'_lift, _⟩
  exact omega_unique_of_isWeylLift φ hφ ω W' hW'_lift

end

end OMA.P_mo_357575

theorem OMA.solution : type_of% @OMA.S_mo_357575.main :=
  ⟨OMA.P_mo_357575.part1, OMA.P_mo_357575.part2, OMA.P_mo_357575.part3⟩
