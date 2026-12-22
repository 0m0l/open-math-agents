import OMAStatements.S_mo_326012

open OMA.S_mo_326012
open Module
open scoped RealInnerProductSpace

namespace OMA.P_mo_326012

section Symplectic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {β : LinearMap.BilinForm ℝ V}

lemma skew_of_alt (h_alt : ∀ x, β x x = 0) (x y : V) : β y x = -β x y := by
  have h := h_alt (x + y)
  simp only [map_add, LinearMap.add_apply, h_alt, zero_add, add_zero] at h
  linarith

lemma isRefl_of_alt (h_alt : ∀ x, β x x = 0) : β.IsRefl := by
  intro x y hxy
  rw [skew_of_alt h_alt, hxy, neg_zero]

lemma finrank_of_isLagrangian {n : ℕ} (hdim : finrank ℝ V = 2 * n)
    {L : Submodule ℝ V} (hL : IsLagrangian β L) : finrank ℝ L = n := by
  have h := hL.2
  omega

lemma isCompl_of_disjoint_isLagrangian {n : ℕ} (hdim : finrank ℝ V = 2 * n)
    {L₁ L₂ : Submodule ℝ V} (hL₁ : IsLagrangian β L₁) (hL₂ : IsLagrangian β L₂)
    (hd : Disjoint L₁ L₂) : IsCompl L₁ L₂ := by
  refine ⟨hd, codisjoint_iff.mpr ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  have h := Submodule.finrank_sup_add_finrank_inf_eq L₁ L₂
  rw [hd.eq_bot, finrank_bot, add_zero, finrank_of_isLagrangian hdim hL₁,
    finrank_of_isLagrangian hdim hL₂] at h
  omega

lemma finrank_orthogonal_eq (h_alt : ∀ x, β x x = 0)
    (h_nd : ∀ x, (∀ y, β x y = 0) → x = 0) (U : Submodule ℝ V) :
    finrank ℝ (β.orthogonal U) = finrank ℝ V - finrank ℝ U := by
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal (isRefl_of_alt h_alt) U
  have hbot : β.orthogonal ⊤ = ⊥ := by
    ext x
    simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_top, forall_true_left,
      Submodule.mem_bot]
    constructor
    · intro hx
      exact h_nd x fun y => by rw [skew_of_alt h_alt, hx y, neg_zero]
    · rintro rfl y
      simp
  rw [hbot, inf_bot_eq, finrank_bot, add_zero] at h
  omega

lemma orthogonal_eq_of_isLagrangian {n : ℕ} (hdim : finrank ℝ V = 2 * n)
    (h_alt : ∀ x, β x x = 0) (h_nd : ∀ x, (∀ y, β x y = 0) → x = 0)
    {L : Submodule ℝ V} (hL : IsLagrangian β L) : β.orthogonal L = L := by
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · intro x hx y hy
    exact hL.1 y hy x hx
  · rw [finrank_orthogonal_eq h_alt h_nd L, hdim, finrank_of_isLagrangian hdim hL]
    omega

lemma exists_mem_not_mem_union {E A B : Submodule ℝ V}
    (hA : ¬ E ≤ A) (hB : ¬ E ≤ B) : ∃ v ∈ E, v ∉ A ∧ v ∉ B := by
  rw [SetLike.not_le_iff_exists] at hA hB
  obtain ⟨x, hxE, hxA⟩ := hA
  obtain ⟨y, hyE, hyB⟩ := hB
  by_cases hxB : x ∈ B
  · by_cases hyA : y ∈ A
    · refine ⟨x + y, E.add_mem hxE hyE, ?_, ?_⟩
      · intro h
        exact hxA (by simpa using A.sub_mem h hyA)
      · intro h
        exact hyB (by simpa using B.sub_mem h hxB)
    · exact ⟨y, hyE, hyA, hyB⟩
  · exact ⟨x, hxE, hxA, hxB⟩

lemma finrank_orth_inf_sup_le {n k : ℕ} (hdim : finrank ℝ V = 2 * n)
    (h_alt : ∀ x, β x x = 0) (h_nd : ∀ x, (∀ y, β x y = 0) → x = 0)
    {U L : Submodule ℝ V} (hiso : ∀ x ∈ U, ∀ y ∈ U, β x y = 0)
    (hUdim : finrank ℝ U = k) (hL : IsLagrangian β L) (hd : Disjoint U L) :
    finrank ℝ (β.orthogonal U ⊓ (U ⊔ L) : Submodule ℝ V) ≤ n := by
  have hsub : (β.orthogonal U ⊓ (U ⊔ L) : Submodule ℝ V) ≤ U ⊔ (β.orthogonal U ⊓ L) := by
    rintro x ⟨hxO, hxUL⟩
    change x ∈ U ⊔ L at hxUL
    rw [Submodule.mem_sup] at hxUL
    obtain ⟨u, hu, l, hl, rfl⟩ := hxUL
    refine Submodule.mem_sup.mpr ⟨u, hu, l, ⟨?_, hl⟩, rfl⟩
    intro y hy
    have h1 : β y (u + l) = 0 := hxO y hy
    rw [map_add, hiso y hy u hu, zero_add] at h1
    exact h1
  have horth_eq : (β.orthogonal U ⊓ L : Submodule ℝ V) = β.orthogonal (U ⊔ L) := by
    ext x
    simp only [Submodule.mem_inf, LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · rintro ⟨hxU, hxL⟩ y hy
      rw [Submodule.mem_sup] at hy
      obtain ⟨u, hu, l, hl, rfl⟩ := hy
      rw [map_add, LinearMap.add_apply, hxU u hu, hL.1 l hl x hxL, add_zero]
    · intro hx
      refine ⟨fun u hu => hx u (Submodule.mem_sup_left hu), ?_⟩
      rw [← orthogonal_eq_of_isLagrangian hdim h_alt h_nd hL]
      exact fun l hl => hx l (Submodule.mem_sup_right hl)
  have hsup_dim : finrank ℝ (U ⊔ L : Submodule ℝ V) = k + n := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq U L
    rw [hd.eq_bot, finrank_bot, add_zero, hUdim, finrank_of_isLagrangian hdim hL] at h
    exact h
  have hkn : k ≤ n := by
    have := Submodule.finrank_le (U ⊔ L : Submodule ℝ V)
    omega
  have hinf_dim : finrank ℝ (β.orthogonal U ⊓ L : Submodule ℝ V) = n - k := by
    rw [horth_eq, finrank_orthogonal_eq h_alt h_nd, hdim, hsup_dim]
    omega
  calc finrank ℝ (β.orthogonal U ⊓ (U ⊔ L) : Submodule ℝ V)
      ≤ finrank ℝ (U ⊔ (β.orthogonal U ⊓ L) : Submodule ℝ V) := Submodule.finrank_mono hsub
    _ ≤ finrank ℝ U + finrank ℝ (β.orthogonal U ⊓ L : Submodule ℝ V) := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq U (β.orthogonal U ⊓ L)
        omega
    _ = k + (n - k) := by rw [hUdim, hinf_dim]
    _ = n := by omega

lemma exists_common_lagrangian_compl {n : ℕ} (hdim : finrank ℝ V = 2 * n)
    (h_alt : ∀ x, β x x = 0) (h_nd : ∀ x, (∀ y, β x y = 0) → x = 0)
    {L₀ L₁ : Submodule ℝ V} (hL₀ : IsLagrangian β L₀) (hL₁ : IsLagrangian β L₁) :
    ∃ W : Submodule ℝ V, IsLagrangian β W ∧ IsCompl W L₀ ∧ IsCompl W L₁ := by
  suffices h : ∀ k ≤ n, ∃ U : Submodule ℝ V,
      (∀ x ∈ U, ∀ y ∈ U, β x y = 0) ∧ finrank ℝ U = k ∧ Disjoint U L₀ ∧ Disjoint U L₁ by
    obtain ⟨W, hiso, hWdim, hd₀, hd₁⟩ := h n le_rfl
    have hW : IsLagrangian β W := ⟨hiso, by omega⟩
    exact ⟨W, hW, isCompl_of_disjoint_isLagrangian hdim hW hL₀ hd₀,
      isCompl_of_disjoint_isLagrangian hdim hW hL₁ hd₁⟩
  intro k hk
  induction k with
  | zero =>
    refine ⟨⊥, ?_, finrank_bot ℝ V, disjoint_bot_left, disjoint_bot_left⟩
    intro x hx y hy
    simp_all
  | succ k ih =>
    obtain ⟨U, hiso, hUdim, hd₀, hd₁⟩ := ih (by omega)
    set E := β.orthogonal U
    have hEdim : finrank ℝ E = 2 * n - k := by
      rw [finrank_orthogonal_eq h_alt h_nd U, hdim, hUdim]
    have hnot₀ : ¬ E ≤ U ⊔ L₀ := by
      intro hle
      have h1 : finrank ℝ E ≤ finrank ℝ (E ⊓ (U ⊔ L₀) : Submodule ℝ V) := by
        rw [inf_of_le_left hle]
      have h2 : finrank ℝ (E ⊓ (U ⊔ L₀) : Submodule ℝ V) ≤ n :=
        finrank_orth_inf_sup_le hdim h_alt h_nd hiso hUdim hL₀ hd₀
      omega
    have hnot₁ : ¬ E ≤ U ⊔ L₁ := by
      intro hle
      have h1 : finrank ℝ E ≤ finrank ℝ (E ⊓ (U ⊔ L₁) : Submodule ℝ V) := by
        rw [inf_of_le_left hle]
      have h2 : finrank ℝ (E ⊓ (U ⊔ L₁) : Submodule ℝ V) ≤ n :=
        finrank_orth_inf_sup_le hdim h_alt h_nd hiso hUdim hL₁ hd₁
      omega
    obtain ⟨v, hvE, hv₀, hv₁⟩ := exists_mem_not_mem_union hnot₀ hnot₁
    have hvU : v ∉ U := fun h => hv₀ (Submodule.mem_sup_left h)
    have hv_ne : v ≠ 0 := fun h => hvU (h ▸ U.zero_mem)
    refine ⟨U ⊔ (ℝ ∙ v), ?_, ?_, ?_, ?_⟩
    · intro x hx y hy
      rw [Submodule.mem_sup] at hx hy
      obtain ⟨u₁, hu₁, w₁, hw₁, rfl⟩ := hx
      obtain ⟨u₂, hu₂, w₂, hw₂, rfl⟩ := hy
      rw [Submodule.mem_span_singleton] at hw₁ hw₂
      obtain ⟨a, rfl⟩ := hw₁
      obtain ⟨b, rfl⟩ := hw₂
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hiso u₁ hu₁ u₂ hu₂, hvE u₁ hu₁, h_alt v, skew_of_alt h_alt u₂ v, hvE u₂ hu₂]
      ring
    · have hd_v : Disjoint U (ℝ ∙ v) := by
        rw [Submodule.disjoint_def]
        intro x hxU hxv
        rw [Submodule.mem_span_singleton] at hxv
        obtain ⟨a, rfl⟩ := hxv
        by_cases ha : a = 0
        · simp [ha]
        · exfalso
          exact hvU (by simpa [inv_smul_smul₀ ha] using U.smul_mem a⁻¹ hxU)
      have h := Submodule.finrank_sup_add_finrank_inf_eq U (ℝ ∙ v)
      rw [hd_v.eq_bot, finrank_bot, add_zero, hUdim, finrank_span_singleton hv_ne] at h
      exact h
    · rw [Submodule.disjoint_def]
      intro x hxU' hxL
      rw [Submodule.mem_sup] at hxU'
      obtain ⟨u, hu, w, hw, rfl⟩ := hxU'
      rw [Submodule.mem_span_singleton] at hw
      obtain ⟨a, rfl⟩ := hw
      by_cases ha : a = 0
      · simp only [ha, zero_smul, add_zero] at hxL ⊢
        exact Submodule.disjoint_def.mp hd₀ u hu hxL
      · exfalso
        have hmem : a • v ∈ U ⊔ L₀ := by
          have := (U ⊔ L₀).sub_mem (Submodule.mem_sup_right hxL) (Submodule.mem_sup_left hu)
          simpa using this
        exact hv₀ (by simpa [inv_smul_smul₀ ha] using (U ⊔ L₀).smul_mem a⁻¹ hmem)
    · rw [Submodule.disjoint_def]
      intro x hxU' hxL
      rw [Submodule.mem_sup] at hxU'
      obtain ⟨u, hu, w, hw, rfl⟩ := hxU'
      rw [Submodule.mem_span_singleton] at hw
      obtain ⟨a, rfl⟩ := hw
      by_cases ha : a = 0
      · simp only [ha, zero_smul, add_zero] at hxL ⊢
        exact Submodule.disjoint_def.mp hd₁ u hu hxL
      · exfalso
        have hmem : a • v ∈ U ⊔ L₁ := by
          have := (U ⊔ L₁).sub_mem (Submodule.mem_sup_right hxL) (Submodule.mem_sup_left hu)
          simpa using this
        exact hv₁ (by simpa [inv_smul_smul₀ ha] using (U ⊔ L₁).smul_mem a⁻¹ hmem)

end Symplectic

section ChartExistence

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

lemma starProjection_add_injective_iff_isCompl {n : ℕ} (hdim : finrank ℝ V = 2 * n)
    {W L : Submodule ℝ V} (hW : finrank ℝ W = n) (hL : finrank ℝ L = n) :
    Function.Injective (W.starProjection + L.starProjection : V →L[ℝ] V) ↔ IsCompl W L := by
  have hker : ∀ v : V, (W.starProjection + L.starProjection) v = 0 ↔ v ∈ (W ⊔ L)ᗮ := by
    intro v
    refine ⟨fun hv => ?_, fun hv => ?_⟩
    · have hinner : inner ℝ ((W.starProjection + L.starProjection) v) v = 0 := by
        rw [hv, inner_zero_left]
      simp only [ContinuousLinearMap.add_apply, inner_add_left] at hinner
      have hW_ip : inner ℝ (W.starProjection v) v = ‖W.starProjection v‖ ^ 2 := by
        have : inner ℝ (W.starProjection v) v =
            inner ℝ (W.starProjection v) (W.starProjection v) +
            inner ℝ (W.starProjection v) (v - W.starProjection v) := by
          rw [← inner_add_right, add_sub_cancel]
        have hz : inner ℝ (v - W.starProjection v) (W.starProjection v) = 0 :=
          Submodule.starProjection_inner_eq_zero v _ (Submodule.coe_mem _)
        rw [this, real_inner_self_eq_norm_sq,
          real_inner_comm (v - W.starProjection v) (W.starProjection v), hz, add_zero]
      have hL_ip : inner ℝ (L.starProjection v) v = ‖L.starProjection v‖ ^ 2 := by
        have : inner ℝ (L.starProjection v) v =
            inner ℝ (L.starProjection v) (L.starProjection v) +
            inner ℝ (L.starProjection v) (v - L.starProjection v) := by
          rw [← inner_add_right, add_sub_cancel]
        have hz : inner ℝ (v - L.starProjection v) (L.starProjection v) = 0 :=
          Submodule.starProjection_inner_eq_zero v _ (Submodule.coe_mem _)
        rw [this, real_inner_self_eq_norm_sq,
          real_inner_comm (v - L.starProjection v) (L.starProjection v), hz, add_zero]
      rw [hW_ip, hL_ip] at hinner
      have hWn : W.starProjection v = 0 := by
        have : ‖W.starProjection v‖ ^ 2 = 0 := by
          nlinarith [sq_nonneg ‖W.starProjection v‖, sq_nonneg ‖L.starProjection v‖]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
      have hLn : L.starProjection v = 0 := by
        have : ‖L.starProjection v‖ ^ 2 = 0 := by
          nlinarith [sq_nonneg ‖W.starProjection v‖, sq_nonneg ‖L.starProjection v‖]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
      rw [Submodule.mem_orthogonal]
      intro u hu
      rw [Submodule.mem_sup] at hu
      obtain ⟨w, hw, l, hl, rfl⟩ := hu
      rw [inner_add_left]
      have hw0 : inner ℝ w v = 0 := by
        have := Submodule.starProjection_inner_eq_zero v w hw
        rw [hWn, sub_zero, real_inner_comm] at this
        exact this
      have hl0 : inner ℝ l v = 0 := by
        have := Submodule.starProjection_inner_eq_zero v l hl
        rw [hLn, sub_zero, real_inner_comm] at this
        exact this
      rw [hw0, hl0, add_zero]
    · rw [ContinuousLinearMap.add_apply]
      have hWn : W.starProjection v = 0 := by
        have h := Submodule.starProjection_inner_eq_zero v (W.starProjection v)
          (Submodule.coe_mem _)
        rw [inner_sub_left, real_inner_comm (W.starProjection v) v,
          hv (W.starProjection v) (Submodule.mem_sup_left (Submodule.coe_mem _)),
          zero_sub, neg_eq_zero, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h
        exact h
      have hLn : L.starProjection v = 0 := by
        have h := Submodule.starProjection_inner_eq_zero v (L.starProjection v)
          (Submodule.coe_mem _)
        rw [inner_sub_left, real_inner_comm (L.starProjection v) v,
          hv (L.starProjection v) (Submodule.mem_sup_right (Submodule.coe_mem _)),
          zero_sub, neg_eq_zero, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h
        exact h
      rw [hWn, hLn, add_zero]
  have hinj : Function.Injective (W.starProjection + L.starProjection : V →L[ℝ] V) ↔
      (W ⊔ L)ᗮ = ⊥ := by
    constructor
    · intro hi
      ext v
      simp only [Submodule.mem_bot]
      constructor
      · intro hv
        apply hi
        rw [(hker v).mpr hv, map_zero]
      · rintro rfl
        exact (W ⊔ L)ᗮ.zero_mem
    · intro hbot x y hxy
      have hz : (W.starProjection + L.starProjection) (x - y) = 0 := by
        rw [map_sub, hxy, sub_self]
      have hmem := (hker (x - y)).mp hz
      rw [hbot, Submodule.mem_bot, sub_eq_zero] at hmem
      exact hmem
  rw [hinj, Submodule.orthogonal_eq_bot_iff]
  constructor
  · intro htop
    have hd : Disjoint W L := by
      rw [disjoint_iff]
      apply Submodule.finrank_eq_zero.mp
      have h := Submodule.finrank_sup_add_finrank_inf_eq W L
      rw [htop, finrank_top, hdim, hW, hL] at h
      omega
    exact ⟨hd, codisjoint_iff.mpr htop⟩
  · intro hc
    exact hc.codisjoint.eq_top

lemma continuous_det_clm : Continuous fun T : V →L[ℝ] V => LinearMap.det T.toLinearMap := by
  let b := Module.finBasis ℝ V
  have hfun : (fun T : V →L[ℝ] V => LinearMap.det T.toLinearMap) =
      fun T => (LinearMap.toMatrix b b T.toLinearMap).det := by
    ext T
    exact (LinearMap.det_toMatrix b T.toLinearMap).symm
  rw [hfun]
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hfun_eq : (fun T : V →L[ℝ] V => (LinearMap.toMatrix b b T.toLinearMap) i j) =
      fun T => b.repr (T (b j)) i := by
    ext T
    exact LinearMap.toMatrix_apply b b T.toLinearMap i j
  rw [hfun_eq]
  have h1 : Continuous fun T : V →L[ℝ] V => T (b j) :=
    (ContinuousLinearMap.apply ℝ V (b j)).continuous
  have h2 : Continuous fun x : V => b.repr x i :=
    ((Finsupp.lapply i).comp b.repr.toLinearMap).continuous_of_finiteDimensional
  exact h2.comp h1

lemma isOpen_isCompl_set {n : ℕ} (hdim : finrank ℝ V = 2 * n)
    {W : Submodule ℝ V} (hW : finrank ℝ W = n)
    {lam : unitInterval → Submodule ℝ V} (hL : ∀ t, finrank ℝ (lam t) = n)
    (hcont : Continuous fun t => (lam t).starProjection) :
    IsOpen {t : unitInterval | IsCompl W (lam t)} := by
  have heq : {t : unitInterval | IsCompl W (lam t)} =
      (fun t => LinearMap.det (W.starProjection + (lam t).starProjection).toLinearMap) ⁻¹' {0}ᶜ := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    rw [← starProjection_add_injective_iff_isCompl hdim hW (hL t)]
    constructor
    · intro hi hdet
      have hne := (LinearMap.isUnit_iff_ker_eq_bot _).mpr (LinearMap.ker_eq_bot.mpr hi)
      have hunit : IsUnit (LinearMap.det (W.starProjection + (lam t).starProjection).toLinearMap) :=
        LinearMap.isUnit_det _ hne
      exact hunit.ne_zero hdet
    · intro hne
      let b := Module.finBasis ℝ V
      have hmat_det : IsUnit (LinearMap.toMatrix b b
          (W.starProjection + (lam t).starProjection).toLinearMap).det := by
        rw [LinearMap.det_toMatrix b]
        exact isUnit_iff_ne_zero.mpr hne
      have hmat_unit : IsUnit (LinearMap.toMatrixAlgEquiv b
          (W.starProjection + (lam t).starProjection).toLinearMap) :=
        (Matrix.isUnit_iff_isUnit_det _).mpr hmat_det
      have hunit : IsUnit (W.starProjection + (lam t).starProjection).toLinearMap := by
        simpa using hmat_unit.map (LinearMap.toMatrixAlgEquiv b).symm.toRingHom.toMonoidHom
      exact LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp hunit)
  rw [heq]
  exact isOpen_compl_singleton.preimage
    (continuous_det_clm.comp (continuous_const.add hcont))

lemma exists_chartSubdivision {n : ℕ} (hdim : finrank ℝ V = 2 * n)
    {β : LinearMap.BilinForm ℝ V} (h_alt : ∀ x, β x x = 0)
    (h_nd : ∀ x, (∀ y, β x y = 0) → x = 0)
    {lam₀ lam₁ : unitInterval → Submodule ℝ V}
    (h0 : IsLagrangianPath β lam₀) (h1 : IsLagrangianPath β lam₁) :
    ∃ D : ChartSubdivision V, IsChartSubdivision β lam₀ lam₁ D := by
  classical
  have hW_ex : ∀ s : unitInterval, ∃ W : Submodule ℝ V,
      IsLagrangian β W ∧ IsCompl W (lam₀ s) ∧ IsCompl W (lam₁ s) :=
    fun s => exists_common_lagrangian_compl hdim h_alt h_nd (h0.1 s) (h1.1 s)
  choose W hW_lag hW_c0 hW_c1 using hW_ex
  let U : unitInterval → Set unitInterval :=
    fun s => {t | IsCompl (W s) (lam₀ t) ∧ IsCompl (W s) (lam₁ t)}
  have hU_open : ∀ s, IsOpen (U s) := fun s =>
    (isOpen_isCompl_set hdim (finrank_of_isLagrangian hdim (hW_lag s))
      (fun t => finrank_of_isLagrangian hdim (h0.1 t)) h0.2).inter
    (isOpen_isCompl_set hdim (finrank_of_isLagrangian hdim (hW_lag s))
      (fun t => finrank_of_isLagrangian hdim (h1.1 t)) h1.2)
  have hU_cover : Set.univ ⊆ ⋃ s, U s := fun s _ => Set.mem_iUnion.mpr ⟨s, hW_c0 s, hW_c1 s⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU_open hU_cover
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  set N : ℕ := m + 1 with hN_def
  have hN_pos : (0 : ℝ) < N := by positivity
  let t : ℕ → unitInterval := fun j =>
    ⟨min 1 ((j : ℝ) / N), by
      refine ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩
  have ht_le : ∀ j < N, t j ≤ t (j + 1) := by
    intro j _
    change min 1 ((j : ℝ) / N) ≤ min 1 (((j + 1 : ℕ) : ℝ) / N)
    apply min_le_min le_rfl
    apply div_le_div_of_nonneg_right _ hN_pos.le
    exact_mod_cast Nat.le_succ j
  have hpiece : ∀ j < N, ∃ W' : Submodule ℝ V, IsLagrangian β W' ∧
      ∀ r : unitInterval, t j ≤ r → r ≤ t (j + 1) →
        IsCompl W' (lam₀ r) ∧ IsCompl W' (lam₁ r) := by
    intro j hj
    obtain ⟨s, hs⟩ := hleb (t j) (Set.mem_univ _)
    refine ⟨W s, hW_lag s, fun r hlr hru => hs ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have h1 : (t j : ℝ) ≤ r := hlr
    have h2 : (r : ℝ) ≤ (t (j + 1) : ℝ) := hru
    have htj : (t j : ℝ) = (j : ℝ) / N := min_eq_right (by
      rw [div_le_one hN_pos]
      exact_mod_cast hj.le)
    have htj1 : (t (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) / N := min_eq_right (by
      rw [div_le_one hN_pos]
      exact_mod_cast hj)
    have hdiff : (r : ℝ) - (t j : ℝ) ≤ 1 / (N : ℝ) := by
      calc (r : ℝ) - (t j : ℝ) ≤ (t (j + 1) : ℝ) - (t j : ℝ) := by linarith
        _ = ((j + 1 : ℕ) : ℝ) / N - (j : ℝ) / N := by rw [htj, htj1]
        _ = 1 / (N : ℝ) := by push_cast; ring
    have hm' : 1 / (N : ℝ) < δ := by
      have : (N : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hN_def
      rw [this]; exact hm
    rw [abs_of_nonneg (by linarith)]
    exact lt_of_le_of_lt hdiff hm'
  refine ⟨⟨N, t, fun j => if h : j < N then (hpiece j h).choose else ⊥⟩, ?_, ?_, ?_⟩
  · change t 0 = 0
    ext; simp [t]
  · change t N = 1
    ext; simp [t, ne_of_gt hN_pos]
  · intro j hj
    simp only [dif_pos hj]
    exact ⟨ht_le j hj, (hpiece j hj).choose_spec.1, (hpiece j hj).choose_spec.2⟩

end ChartExistence

section Inertia

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

noncomputable def posInd (B : LinearMap.BilinForm ℝ E) : ℕ :=
  sSup {d : ℕ | ∃ S : Submodule ℝ E, finrank ℝ S = d ∧ ∀ x ∈ S, x ≠ 0 → 0 < B x x}

noncomputable def negInd (B : LinearMap.BilinForm ℝ E) : ℕ :=
  sSup {d : ℕ | ∃ S : Submodule ℝ E, finrank ℝ S = d ∧ ∀ x ∈ S, x ≠ 0 → B x x < 0}

lemma posInd_eq_card_of_ortho {B : LinearMap.BilinForm ℝ E}
    (v : Basis (Fin (finrank ℝ E)) ℝ E) (hv : B.IsOrthoᵢ v) :
    posInd B = (Finset.univ.filter fun i => 0 < B (v i) (v i)).card := by
  classical
  set Ipos := Finset.univ.filter fun i => 0 < B (v i) (v i)
  set Inonpos := Finset.univ.filter fun i => B (v i) (v i) ≤ 0
  have hB_diag : ∀ x : E, B x x = ∑ i, (v.repr x i) ^ 2 * B (v i) (v i) := by
    intro x
    have hx : x = ∑ i, v.repr x i • v i := (v.sum_repr x).symm
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · ring
    · intro j _ hji
      rw [hv hji, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hcard_sum : Ipos.card + Inonpos.card = finrank ℝ E := by
    have hdisj : Disjoint Ipos Inonpos := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; linarith
    have hunion : Ipos ∪ Inonpos = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        Ipos, Inonpos]
      exact lt_or_ge 0 (B (v i) (v i)) |>.imp id (fun h => h) |>.elim Or.inl Or.inr
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have hbdd : BddAbove {d : ℕ | ∃ S : Submodule ℝ E, finrank ℝ S = d ∧
      ∀ x ∈ S, x ≠ 0 → 0 < B x x} := by
    refine ⟨finrank ℝ E, ?_⟩
    rintro d ⟨S, rfl, _⟩
    exact Submodule.finrank_le S
  apply le_antisymm
  · apply csSup_le
    · refine ⟨0, ⊥, finrank_bot ℝ E, fun x hx hne => (hne hx).elim⟩
    · rintro d ⟨S, rfl, hS⟩
      set Q := Submodule.span ℝ (v '' (Inonpos : Set _))
      have hQ_dim : finrank ℝ Q = Inonpos.card := by
        have hli : LinearIndependent ℝ (fun i : Inonpos => v i.1) :=
          v.linearIndependent.comp _ Subtype.val_injective
        have heq : (v '' (Inonpos : Set _)) = Set.range (fun i : Inonpos => v i.1) := by
          ext x; simp
        change finrank ℝ (Submodule.span ℝ (v '' (Inonpos : Set _))) = _
        rw [heq, finrank_span_eq_card hli, Fintype.card_coe]
      have hQ_nonpos : ∀ x ∈ Q, B x x ≤ 0 := by
        intro x hx
        rw [hB_diag x]
        apply Finset.sum_nonpos
        intro i _
        by_cases hi : i ∈ Inonpos
        · have hbi : B (v i) (v i) ≤ 0 := (Finset.mem_filter.mp hi).2
          exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hbi
        · have hci : v.repr x i = 0 := by
            refine Submodule.span_induction (fun y hy => ?_) (by simp)
              (fun y z _ _ hy hz => by simp [hy, hz])
              (fun a y _ hy => by simp [hy]) hx
            obtain ⟨j, hj, rfl⟩ := hy
            simp [Basis.repr_self, Finsupp.single_apply, show j ≠ i from fun h => hi (h ▸ hj)]
          simp [hci]
      have hd : Disjoint S Q := by
        rw [Submodule.disjoint_def]
        intro x hxS hxQ
        by_contra hne
        linarith [hS x hxS hne, hQ_nonpos x hxQ]
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq S Q
      rw [hd.eq_bot, finrank_bot, add_zero, hQ_dim] at hsum
      have hle := Submodule.finrank_le (S ⊔ Q)
      omega
  · apply le_csSup hbdd
    set P := Submodule.span ℝ (v '' (Ipos : Set _))
    have hP_dim : finrank ℝ P = Ipos.card := by
      have hli : LinearIndependent ℝ (fun i : Ipos => v i.1) :=
        v.linearIndependent.comp _ Subtype.val_injective
      have heq : (v '' (Ipos : Set _)) = Set.range (fun i : Ipos => v i.1) := by
        ext x; simp
      change finrank ℝ (Submodule.span ℝ (v '' (Ipos : Set _))) = _
      rw [heq, finrank_span_eq_card hli, Fintype.card_coe]
    refine ⟨P, hP_dim, fun x hx hne => ?_⟩
    rw [hB_diag x]
    have hsupp : ∀ i, i ∉ Ipos → v.repr x i = 0 := by
      intro i hi
      refine Submodule.span_induction (fun y hy => ?_) (by simp)
        (fun y z _ _ hy hz => by simp [hy, hz])
        (fun a y _ hy => by simp [hy]) hx
      obtain ⟨j, hj, rfl⟩ := hy
      simp [Basis.repr_self, Finsupp.single_apply, show j ≠ i from fun h => hi (h ▸ hj)]
    have hex : ∃ i, v.repr x i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hne (v.repr.injective (by ext i; simp [h i]))
    obtain ⟨i₀, hi₀⟩ := hex
    have hi₀_mem : i₀ ∈ Ipos := by
      by_contra hnot
      exact hi₀ (hsupp i₀ hnot)
    apply Finset.sum_pos'
    · intro i _
      by_cases hi : i ∈ Ipos
      · exact mul_nonneg (sq_nonneg _) (Finset.mem_filter.mp hi).2.le
      · simp [hsupp i hi]
    · exact ⟨i₀, Finset.mem_univ i₀,
        mul_pos (sq_pos_of_ne_zero hi₀) (Finset.mem_filter.mp hi₀_mem).2⟩

lemma ker_finrank_eq_card_of_ortho {B : LinearMap.BilinForm ℝ E}
    (v : Basis (Fin (finrank ℝ E)) ℝ E) (hv : B.IsOrthoᵢ v) :
    finrank ℝ (LinearMap.ker B) = (Finset.univ.filter fun i => B (v i) (v i) = 0).card := by
  classical
  set Izero := Finset.univ.filter fun i => B (v i) (v i) = 0
  have hker_eq : LinearMap.ker B = Submodule.span ℝ (v '' (Izero : Set _)) := by
    ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro hx
      have hx_sum : x = ∑ i, v.repr x i • v i := (v.sum_repr x).symm
      rw [hx_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hbi : B (v i) (v i) = 0
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, hbi⟩, rfl⟩)
      · have hval : B x (v i) = v.repr x i * B (v i) (v i) := by
          conv_lhs => rw [hx_sum]
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single i]
          · intro j _ hji; rw [hv hji, mul_zero]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        rw [hx, LinearMap.zero_apply] at hval
        have hci : v.repr x i = 0 := (mul_eq_zero.mp hval.symm).resolve_right hbi
        simp [hci]
    · intro hx
      refine Submodule.span_induction (fun y hy => ?_) (map_zero _)
        (fun y z _ _ hy hz => by rw [map_add, hy, hz, add_zero])
        (fun a y _ hy => by rw [map_smul, hy, smul_zero]) hx
      obtain ⟨i, hi, rfl⟩ := hy
      have hbi : B (v i) (v i) = 0 := (Finset.mem_filter.mp hi).2
      apply LinearMap.ext
      intro z
      rw [← v.sum_repr z, map_sum, LinearMap.zero_apply]
      apply Finset.sum_eq_zero
      intro j _
      rw [map_smul, smul_eq_mul]
      by_cases hij : i = j
      · rw [← hij, hbi, mul_zero]
      · rw [hv hij, mul_zero]
  rw [hker_eq]
  have hli : LinearIndependent ℝ (fun i : Izero => v i.1) :=
    v.linearIndependent.comp _ Subtype.val_injective
  have heq : (v '' (Izero : Set _)) = Set.range (fun i : Izero => v i.1) := by
    ext x; simp
  rw [heq, finrank_span_eq_card hli, Fintype.card_coe]

lemma inertia_eq {B : LinearMap.BilinForm ℝ E} (hB : B.IsSymm) :
    posInd B + negInd B + finrank ℝ (LinearMap.ker B) = finrank ℝ E := by
  classical
  letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B)
    (LinearMap.BilinForm.isSymm_iff.mp hB)
  have hpos := posInd_eq_card_of_ortho (B := B) v hv
  have hneg : negInd B = (Finset.univ.filter fun i => B (v i) (v i) < 0).card := by
    have hnegB : negInd B = posInd (-B) := by
      unfold negInd posInd
      congr 1; ext d
      simp [LinearMap.neg_apply, neg_pos]
    rw [hnegB, posInd_eq_card_of_ortho (B := -B) v (fun i j hij => by
      change (-B) (v i) (v j) = 0
      rw [LinearMap.neg_apply, LinearMap.neg_apply, hv hij, neg_zero])]
    congr 1; ext i; simp [LinearMap.neg_apply]
  have hzero := ker_finrank_eq_card_of_ortho v hv
  rw [hpos, hneg, hzero]
  set Ipos := Finset.univ.filter fun i => 0 < B (v i) (v i)
  set Ineg := Finset.univ.filter fun i => B (v i) (v i) < 0
  set Izero := Finset.univ.filter fun i => B (v i) (v i) = 0
  have hd12 : Disjoint Ipos Ineg := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; linarith
  have hd123 : Disjoint (Ipos ∪ Ineg) Izero := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Ipos, Ineg, Izero] at h1 h2
    rcases h1 with h1 | h1 <;> linarith
  have hunion : Ipos ∪ Ineg ∪ Izero = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      Ipos, Ineg, Izero]
    rcases lt_trichotomy (B (v i) (v i)) 0 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  have h1 := Finset.card_union_of_disjoint hd123
  have h2 := Finset.card_union_of_disjoint hd12
  rw [hunion, Finset.card_univ, Fintype.card_fin] at h1
  omega

end Inertia

section SignatureParity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

lemma chartSignature_eq {n : ℕ} (hdim : finrank ℝ V = 2 * n)
    {β : LinearMap.BilinForm ℝ V} (h_alt : ∀ x, β x x = 0)
    (h_nd : ∀ x, (∀ y, β x y = 0) → x = 0)
    {W L₀ L₁ : Submodule ℝ V}
    (hW : IsLagrangian β W) (hL₀ : IsLagrangian β L₀) (hL₁ : IsLagrangian β L₁)
    (hc0 : IsCompl W L₀) (hc1 : IsCompl W L₁) :
    chartSignature β W L₀ L₁ =
      (n : ℤ) - (finrank ℝ ↥(L₀ ⊓ L₁) : ℤ) - 2 * (chartNegIndex β W L₀ L₁ : ℤ) := by
  let π : L₀ →ₗ[ℝ] L₁ := (L₁.linearProjOfIsCompl W hc1.symm).comp L₀.subtype
  have hπ_mem : ∀ x : L₀, (π x : V) - (x : V) ∈ W := by
    intro x
    have h : (L₁.linearProjOfIsCompl W hc1.symm (x : V) : V) +
        (W.linearProjOfIsCompl L₁ hc1 (x : V) : V) = (x : V) := by
      have hmem : (x : V) ∈ L₁ ⊔ W := by rw [hc1.symm.codisjoint.eq_top]; trivial
      rw [Submodule.mem_sup] at hmem
      obtain ⟨y, hy, w, hw, hsum⟩ := hmem
      have h1 : L₁.linearProjOfIsCompl W hc1.symm y = ⟨y, hy⟩ :=
        Submodule.linearProjOfIsCompl_apply_left hc1.symm ⟨y, hy⟩
      have h2 : L₁.linearProjOfIsCompl W hc1.symm w = 0 :=
        Submodule.linearProjOfIsCompl_apply_right hc1.symm ⟨w, hw⟩
      have h3 : W.linearProjOfIsCompl L₁ hc1 y = 0 :=
        Submodule.linearProjOfIsCompl_apply_right hc1 ⟨y, hy⟩
      have h4 : W.linearProjOfIsCompl L₁ hc1 w = ⟨w, hw⟩ :=
        Submodule.linearProjOfIsCompl_apply_left hc1 ⟨w, hw⟩
      rw [← hsum, map_add, map_add, h1, h2, h3, h4]
      simp
    have hsub : (π x : V) - (x : V) = -(W.linearProjOfIsCompl L₁ hc1 (x : V) : V) := by
      change (L₁.linearProjOfIsCompl W hc1.symm (x : V) : V) - (x : V) = _
      have := congrArg (fun z : V => (L₁.linearProjOfIsCompl W hc1.symm (x : V) : V) - z) h
      rw [← this]
      abel
    rw [hsub]
    exact W.neg_mem (Submodule.coe_mem _)
  have hπ_uniq : ∀ (x : L₀) (y : V), y ∈ L₁ → y - (x : V) ∈ W → y = (π x : V) := by
    intro x y hyL hyW
    have hdiff : y - (π x : V) ∈ W ⊓ L₁ := by
      refine ⟨?_, L₁.sub_mem hyL (Submodule.coe_mem _)⟩
      have : y - (π x : V) = (y - (x : V)) - ((π x : V) - (x : V)) := by abel
      rw [this]
      exact W.sub_mem hyW (hπ_mem x)
    rw [hc1.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hdiff
    exact hdiff
  let B : LinearMap.BilinForm ℝ L₀ :=
    LinearMap.mk₂ ℝ (fun x₁ x₂ => β (π x₁ : V) (x₂ : V))
      (fun x₁ x₂ x₃ => by simp [map_add])
      (fun a x₁ x₂ => by simp [map_smul])
      (fun x₁ x₂ x₃ => by simp [map_add])
      (fun a x₁ x₂ => by simp [map_smul])
  have hB_symm : B.IsSymm := by
    refine ⟨fun x₁ x₂ => ?_⟩
    change β (π x₁ : V) (x₂ : V) = β (π x₂ : V) (x₁ : V)
    set w₁ : V := (π x₁ : V) - (x₁ : V)
    set w₂ : V := (π x₂ : V) - (x₂ : V)
    have hπ₁ : (π x₁ : V) = (x₁ : V) + w₁ := by simp [w₁]
    have hπ₂ : (π x₂ : V) = (x₂ : V) + w₂ := by simp [w₂]
    have h1 : β (π x₁ : V) (x₂ : V) = β w₁ (x₂ : V) := by
      rw [hπ₁, map_add, LinearMap.add_apply, hL₀.1 _ x₁.2 _ x₂.2, zero_add]
    have h2 : β (π x₂ : V) (x₁ : V) = β w₂ (x₁ : V) := by
      rw [hπ₂, map_add, LinearMap.add_apply, hL₀.1 _ x₂.2 _ x₁.2, zero_add]
    have h0 : β (π x₁ : V) (π x₂ : V) = 0 := hL₁.1 _ (π x₁).2 _ (π x₂).2
    rw [hπ₁, hπ₂] at h0
    simp only [map_add, LinearMap.add_apply] at h0
    rw [hL₀.1 _ x₁.2 _ x₂.2, hW.1 w₁ (hπ_mem x₁) w₂ (hπ_mem x₂),
      skew_of_alt h_alt w₂ (x₁ : V)] at h0
    rw [h1, h2]
    linarith
  have hpos_eq : chartPosIndex β W L₀ L₁ = posInd B := by
    unfold chartPosIndex posInd
    congr 1; ext d
    constructor
    · rintro ⟨S, hSL, rfl, hS⟩
      refine ⟨S.comap L₀.subtype, ?_, ?_⟩
      · have hmap : (S.comap L₀.subtype).map L₀.subtype = S := by
          ext v; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
          exact ⟨fun ⟨x, hx, hxv⟩ => hxv ▸ hx, fun hv => ⟨⟨v, hSL hv⟩, hv, rfl⟩⟩
        rw [← Submodule.finrank_map_subtype_eq L₀ (S.comap L₀.subtype), hmap]
      · intro x hx hne
        have hcoe_ne : (x : V) ≠ 0 := fun h => hne (Subtype.ext h)
        exact hS (x : V) hx hcoe_ne (π x : V) (π x).2 (hπ_mem x)
    · rintro ⟨S, rfl, hS⟩
      refine ⟨S.map L₀.subtype, Submodule.map_subtype_le L₀ S, ?_, ?_⟩
      · exact Submodule.finrank_map_subtype_eq L₀ S
      · rintro _ ⟨x, hx, rfl⟩ hne y hyL hyW
        have hne' : x ≠ 0 := fun h => hne (by simp [h])
        rw [hπ_uniq x y hyL hyW]
        exact hS x hx hne'
  have hneg_eq : chartNegIndex β W L₀ L₁ = negInd B := by
    unfold chartNegIndex negInd
    congr 1; ext d
    constructor
    · rintro ⟨S, hSL, rfl, hS⟩
      refine ⟨S.comap L₀.subtype, ?_, ?_⟩
      · have hmap : (S.comap L₀.subtype).map L₀.subtype = S := by
          ext v; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
          exact ⟨fun ⟨x, hx, hxv⟩ => hxv ▸ hx, fun hv => ⟨⟨v, hSL hv⟩, hv, rfl⟩⟩
        rw [← Submodule.finrank_map_subtype_eq L₀ (S.comap L₀.subtype), hmap]
      · intro x hx hne
        have hcoe_ne : (x : V) ≠ 0 := fun h => hne (Subtype.ext h)
        exact hS (x : V) hx hcoe_ne (π x : V) (π x).2 (hπ_mem x)
    · rintro ⟨S, rfl, hS⟩
      refine ⟨S.map L₀.subtype, Submodule.map_subtype_le L₀ S, ?_, ?_⟩
      · exact Submodule.finrank_map_subtype_eq L₀ S
      · rintro _ ⟨x, hx, rfl⟩ hne y hyL hyW
        have hne' : x ≠ 0 := fun h => hne (by simp [h])
        rw [hπ_uniq x y hyL hyW]
        exact hS x hx hne'
  have hker_mem : ∀ x : L₀, x ∈ LinearMap.ker B ↔ (x : V) ∈ L₀ ⊓ L₁ := by
    intro x
    simp only [LinearMap.mem_ker, Submodule.mem_inf]
    constructor
    · intro hx
      refine ⟨x.2, ?_⟩
      have hw_orth : (π x : V) - (x : V) ∈ β.orthogonal L₀ := by
        intro z hz
        have h0 : β (π x : V) z = 0 := by
          have := LinearMap.congr_fun hx ⟨z, hz⟩
          exact this
        have hsub : β ((π x : V) - (x : V)) z = 0 := by
          rw [map_sub, LinearMap.sub_apply, h0, hL₀.1 _ x.2 z hz, sub_zero]
        rw [skew_of_alt h_alt, hsub, neg_zero]
      rw [orthogonal_eq_of_isLagrangian hdim h_alt h_nd hL₀] at hw_orth
      have hw_bot : (π x : V) - (x : V) ∈ W ⊓ L₀ := ⟨hπ_mem x, hw_orth⟩
      rw [hc0.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hw_bot
      rw [← hw_bot]
      exact (π x).2
    · rintro ⟨_, hxL₁⟩
      apply LinearMap.ext
      intro z
      change β (π x : V) (z : V) = 0
      have huniq := hπ_uniq x (x : V) hxL₁ (by simp [W.zero_mem])
      rw [← huniq]
      exact hL₀.1 _ x.2 _ z.2
  have hker_dim : finrank ℝ (LinearMap.ker B) = finrank ℝ ↥(L₀ ⊓ L₁) := by
    have hmap : (LinearMap.ker B).map L₀.subtype = L₀ ⊓ L₁ := by
      ext v
      simp only [Submodule.mem_map, Submodule.coe_subtype]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (hker_mem x).mp hx
      · rintro hv
        exact ⟨⟨v, hv.1⟩, (hker_mem ⟨v, hv.1⟩).mpr hv, rfl⟩
    rw [← hmap, Submodule.finrank_map_subtype_eq L₀ (LinearMap.ker B)]
  have hinert := inertia_eq hB_symm
  rw [← hpos_eq, ← hneg_eq, hker_dim, finrank_of_isLagrangian hdim hL₀] at hinert
  unfold chartSignature
  omega

lemma chartMaslov_parity {n : ℕ} (hdim : finrank ℝ V = 2 * n)
    {β : LinearMap.BilinForm ℝ V} (h_alt : ∀ x, β x x = 0)
    (h_nd : ∀ x, (∀ y, β x y = 0) → x = 0)
    {lam₀ lam₁ : unitInterval → Submodule ℝ V}
    (h0 : IsLagrangianPath β lam₀) (h1 : IsLagrangianPath β lam₁)
    (hstart : lam₀ 0 = lam₁ 0) (hend : IsCompl (lam₀ 1) (lam₁ 1))
    {D : ChartSubdivision V} (hD : IsChartSubdivision β lam₀ lam₁ D) :
    ∃ k : ℤ, (n : ℝ) / 2 - chartMaslov β lam₀ lam₁ D = k := by
  let M : ℤ := ∑ j ∈ Finset.range D.N,
    ((chartNegIndex β (D.W j) (lam₀ (D.t j)) (lam₁ (D.t j)) : ℤ) -
      chartNegIndex β (D.W j) (lam₀ (D.t (j + 1))) (lam₁ (D.t (j + 1))))
  refine ⟨-M, ?_⟩
  have hterm : ∀ j ∈ Finset.range D.N,
      chartSignature β (D.W j) (lam₀ (D.t (j + 1))) (lam₁ (D.t (j + 1))) -
      chartSignature β (D.W j) (lam₀ (D.t j)) (lam₁ (D.t j)) =
      ((finrank ℝ ↥(lam₀ (D.t j) ⊓ lam₁ (D.t j)) : ℤ) -
        finrank ℝ ↥(lam₀ (D.t (j + 1)) ⊓ lam₁ (D.t (j + 1)))) +
      2 * ((chartNegIndex β (D.W j) (lam₀ (D.t j)) (lam₁ (D.t j)) : ℤ) -
        chartNegIndex β (D.W j) (lam₀ (D.t (j + 1))) (lam₁ (D.t (j + 1)))) := by
    intro j hj
    have hjN : j < D.N := Finset.mem_range.mp hj
    obtain ⟨htj, hWj, hcomp⟩ := hD.2.2 j hjN
    have hc_start := hcomp (D.t j) le_rfl htj
    have hc_end := hcomp (D.t (j + 1)) htj le_rfl
    rw [chartSignature_eq hdim h_alt h_nd hWj (h0.1 _) (h1.1 _) hc_end.1 hc_end.2,
      chartSignature_eq hdim h_alt h_nd hWj (h0.1 _) (h1.1 _) hc_start.1 hc_start.2]
    ring
  have hsum : ∑ j ∈ Finset.range D.N,
      (chartSignature β (D.W j) (lam₀ (D.t (j + 1))) (lam₁ (D.t (j + 1))) -
        chartSignature β (D.W j) (lam₀ (D.t j)) (lam₁ (D.t j))) =
      (n : ℤ) + 2 * M := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have htel : ∑ j ∈ Finset.range D.N,
        ((finrank ℝ ↥(lam₀ (D.t j) ⊓ lam₁ (D.t j)) : ℤ) -
          finrank ℝ ↥(lam₀ (D.t (j + 1)) ⊓ lam₁ (D.t (j + 1)))) =
        (finrank ℝ ↥(lam₀ (D.t 0) ⊓ lam₁ (D.t 0)) : ℤ) -
        finrank ℝ ↥(lam₀ (D.t D.N) ⊓ lam₁ (D.t D.N)) :=
      Finset.sum_range_sub' (fun j => (finrank ℝ ↥(lam₀ (D.t j) ⊓ lam₁ (D.t j)) : ℤ)) D.N
    rw [htel, hD.1, hD.2.1, hstart, inf_idem, finrank_of_isLagrangian hdim (h1.1 0),
      hend.inf_eq_bot, finrank_bot]
    simp [M]
  have hmaslov : chartMaslov β lam₀ lam₁ D = (n : ℝ) / 2 + (M : ℝ) := by
    unfold chartMaslov
    rw [← Finset.sum_div]
    have hcast : (∑ j ∈ Finset.range D.N,
        ((chartSignature β (D.W j) (lam₀ (D.t (j + 1))) (lam₁ (D.t (j + 1))) : ℝ) -
          chartSignature β (D.W j) (lam₀ (D.t j)) (lam₁ (D.t j)))) =
        (n : ℝ) + 2 * (M : ℝ) := by
      exact_mod_cast hsum
    rw [hcast]
    ring
  rw [hmaslov]
  push_cast
  ring

end SignatureParity

end OMA.P_mo_326012

theorem OMA.solution : type_of% @OMA.S_mo_326012.main := by
  intro n V _ _ _ hdim β h_alt h_nd lam₀ lam₁ h0 h1 hstart hend
  exact ⟨OMA.P_mo_326012.exists_chartSubdivision hdim h_alt h_nd h0 h1,
    fun D hD => OMA.P_mo_326012.chartMaslov_parity hdim h_alt h_nd h0 h1 hstart hend hD⟩
