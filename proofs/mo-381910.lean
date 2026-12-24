import OMAStatements.S_mo_381910

open OMA.S_mo_381910

namespace OMA.P_mo_381910

open Set Real Metric Filter
open scoped Topology NNReal

structure IsFlow (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : W → W) (G : ℝ → W → W) : Prop where
  zero : ∀ w, G 0 w = w
  add : ∀ s t w, G (s + t) w = G s (G t w)
  deriv : ∀ w t, HasDerivAt (fun s => G s w) (B (G t w)) t

lemma isFlow_of_flow {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : V × E → E} {g : ℝ → V × E → E} (hg : Flow b g) :
    IsFlow (V × E) (fun z => (0, b z)) (fun t z => (z.1, g t z)) where
  zero z := Prod.ext rfl (hg.1 z)
  add s t z := Prod.ext rfl (hg.2.1 t s z)
  deriv z t := (hasDerivAt_const t z.1).prodMk (hg.2.2 z t)

lemma isFlow_rev {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {B : W → W} {G : ℝ → W → W} (hG : IsFlow W B G) :
    IsFlow W (-B) (fun t w => G (-t) w) where
  zero w := by simpa using hG.zero w
  add s t w := by
    rw [neg_add, hG.add]
  deriv w t := by
    have hd := (hG.deriv w (-t)).scomp t (hasDerivAt_neg t)
    simpa [Function.comp_def, neg_smul, one_smul] using hd

lemma hasDerivWithinAt_Ici_of_Icc {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {f' : F} {a b s : ℝ} (hs : s ∈ Ico a b)
    (hf : HasDerivWithinAt f f' (Icc a b) s) : HasDerivWithinAt f f' (Ici s) s :=
  hf.mono_of_mem_nhdsWithin <| by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Iio b, Iio_mem_nhds hs.2, fun u hu => ⟨le_trans hs.1 hu.2, le_of_lt hu.1⟩⟩

lemma compact_fderiv_bound {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {B : W → W} (hB : ContDiff ℝ 1 B) {γ : ℝ → W} {T : ℝ} (hT : 0 ≤ T)
    (hγ : ContinuousOn γ (Icc 0 T)) :
    ∃ (r : ℝ) (M : ℝ≥0), 0 < r ∧ 0 < (M : ℝ) ∧
      ∀ s ∈ Icc 0 T, ∀ y ∈ ball (γ s) r, ‖fderiv ℝ B y‖ ≤ M := by
  have hcont : Continuous (fderiv ℝ B) := hB.continuous_fderiv one_ne_zero
  have hK : IsCompact (γ '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hγ
  have hloc : ∀ x : W, ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ ball x δ, ‖fderiv ℝ B y‖ ≤ ‖fderiv ℝ B x‖ + 1 := by
    intro x
    have hnhd : ∀ᶠ y in 𝓝 x, ‖fderiv ℝ B y‖ < ‖fderiv ℝ B x‖ + 1 :=
      (hcont.norm.tendsto x).eventually (gt_mem_nhds (lt_add_one _))
    rcases Metric.mem_nhds_iff.mp hnhd with ⟨δ, hδ0, hδ⟩
    exact ⟨δ, hδ0, fun y hy => le_of_lt (hδ hy)⟩
  choose δ hδ0 hδ using hloc
  have hcover : γ '' Icc 0 T ⊆ ⋃ x ∈ γ '' Icc 0 T, ball x (δ x / 2) := by
    intro x hx
    exact mem_biUnion hx (mem_ball_self (half_pos (hδ0 x)))
  rcases hK.elim_finite_subcover_image (fun x _ => isOpen_ball) hcover with
    ⟨t, _, ht_fin, ht_cov⟩
  have ht_ne : t.Nonempty := by
    have h0 : γ 0 ∈ γ '' Icc 0 T := ⟨0, ⟨le_rfl, hT⟩, rfl⟩
    rcases mem_iUnion₂.mp (ht_cov h0) with ⟨x, hx, _⟩
    exact ⟨x, hx⟩
  let tf : Finset W := ht_fin.toFinset
  have htf_ne : tf.Nonempty := by
    rcases ht_ne with ⟨x, hx⟩
    exact ⟨x, ht_fin.mem_toFinset.mpr hx⟩
  let r : ℝ := tf.inf' htf_ne (fun x => δ x / 2)
  have hr : 0 < r := by
    rw [Finset.lt_inf'_iff]
    intro x _
    exact half_pos (hδ0 x)
  let M0 : ℝ := tf.sup' htf_ne (fun x => ‖fderiv ℝ B x‖ + 1)
  have hM0_pos : 0 < M0 := by
    rcases htf_ne with ⟨x, hx⟩
    have hxle : ‖fderiv ℝ B x‖ + 1 ≤ M0 := Finset.le_sup' (fun z => ‖fderiv ℝ B z‖ + 1) hx
    linarith [norm_nonneg (fderiv ℝ B x)]
  refine ⟨r, ⟨M0, le_of_lt hM0_pos⟩, hr, hM0_pos, ?_⟩
  intro s hs y hy
  have hs_mem : γ s ∈ γ '' Icc 0 T := ⟨s, hs, rfl⟩
  rcases mem_iUnion₂.mp (ht_cov hs_mem) with ⟨x, hx, hgx⟩
  have hxtf : x ∈ tf := ht_fin.mem_toFinset.mpr hx
  have hr_le : r ≤ δ x / 2 := Finset.inf'_le (fun z => δ z / 2) hxtf
  have hyx : y ∈ ball x (δ x) := by
    rw [mem_ball] at hy hgx ⊢
    have htri := dist_triangle y (γ s) x
    linarith
  have hbd : ‖fderiv ℝ B y‖ ≤ ‖fderiv ℝ B x‖ + 1 := hδ x y hyx
  have hM_le : ‖fderiv ℝ B x‖ + 1 ≤ M0 := Finset.le_sup' (fun z => ‖fderiv ℝ B z‖ + 1) hxtf
  exact le_trans hbd hM_le

lemma tube_bound {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {B : W → W} {G : ℝ → W → W} (hG : IsFlow W B G)
    {w₀ : W} {T r : ℝ} {M : ℝ≥0} (hT : 0 ≤ T) (hr : 0 < r)
    (hB_lip : ∀ s ∈ Icc 0 T, LipschitzOnWith M B (ball (G s w₀) r)) :
    ∀ w ∈ ball w₀ ((r / 2) * Real.exp (-M * T)), ∀ s ∈ Icc 0 T,
      dist (G s w) (G s w₀) ≤ dist w w₀ * Real.exp (M * s) ∧
      dist (G s w) (G s w₀) < r / 2 := by
  intro w hw
  set ρ := (r / 2) * Real.exp (-M * T)
  have hρ_pos : 0 < ρ := mul_pos (half_pos hr) (Real.exp_pos _)
  have hcont : Continuous (fun s => dist (G s w) (G s w₀)) :=
    (continuous_iff_continuousAt.mpr fun s => (hG.deriv w s).continuousAt).dist
      (continuous_iff_continuousAt.mpr fun s => (hG.deriv w₀ s).continuousAt)
  have hstay : ∀ s ∈ Icc 0 T, dist (G s w) (G s w₀) < 3 * r / 4 := by
    by_contra hnot
    push_neg at hnot
    let S : Set ℝ := {s ∈ Icc 0 T | 3 * r / 4 ≤ dist (G s w) (G s w₀)}
    have hS_ne : S.Nonempty := by
      rcases hnot with ⟨s, hs, hdist⟩
      exact ⟨s, hs, hdist⟩
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (isClosed_le continuous_const hcont)
    have hS_bdd : BddBelow S := ⟨0, fun _ hx => hx.1.1⟩
    let t₁ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht₁_Icc : t₁ ∈ Icc 0 T := ht₁_mem.1
    have ht₁_ge : 3 * r / 4 ≤ dist (G t₁ w) (G t₁ w₀) := ht₁_mem.2
    have h0_not : (0 : ℝ) ∉ S := by
      intro h0
      have h0d : 3 * r / 4 ≤ dist w w₀ := by
        simpa [S, hG.zero] using h0.2
      have hwlt : dist w w₀ < ρ := mem_ball.mp hw
      have hM_nonneg : 0 ≤ (M : ℝ) * T := mul_nonneg M.2 hT
      have hexp_le : Real.exp (-M * T) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith
      have hρ_le : ρ ≤ r / 2 := by
        calc ρ = (r / 2) * Real.exp (-M * T) := rfl
          _ ≤ (r / 2) * 1 := mul_le_mul_of_nonneg_left hexp_le (le_of_lt (half_pos hr))
          _ = r / 2 := mul_one _
      linarith
    have hless : ∀ s ∈ Ico 0 t₁, G s w ∈ ball (G s w₀) r := by
      intro s hs
      have hs_Icc : s ∈ Icc 0 T := ⟨hs.1, le_trans (le_of_lt hs.2) ht₁_Icc.2⟩
      have hs_not : s ∉ S := fun h => not_lt_of_ge (csInf_le hS_bdd h) hs.2
      have hlt : dist (G s w) (G s w₀) < 3 * r / 4 := by
        by_contra hge
        exact hs_not ⟨hs_Icc, le_of_not_gt hge⟩
      rw [mem_ball]
      linarith
    have hgron := dist_le_of_trajectories_ODE_of_mem (a := 0) (b := t₁) (v := fun _ => B)
      (s := fun t => ball (G t w₀) r) (δ := dist w w₀)
      (fun t ht => hB_lip t ⟨ht.1, le_trans (le_of_lt ht.2) ht₁_Icc.2⟩)
      (fun s _ => (hG.deriv w s).continuousAt.continuousWithinAt)
      (fun t _ => (hG.deriv w t).hasDerivWithinAt)
      hless
      (fun s _ => (hG.deriv w₀ s).continuousAt.continuousWithinAt)
      (fun t _ => (hG.deriv w₀ t).hasDerivWithinAt)
      (fun t _ => mem_ball_self hr)
      (by simp [hG.zero])
      t₁ ⟨ht₁_Icc.1, le_rfl⟩
    have hlt_r2 : dist w w₀ * Real.exp ((M : ℝ) * (t₁ - 0)) < r / 2 := by
      have hexp : Real.exp ((M : ℝ) * (t₁ - 0)) ≤ Real.exp ((M : ℝ) * T) := by
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ M.2
        linarith [ht₁_Icc.2]
      have hwlt : dist w w₀ < ρ := mem_ball.mp hw
      calc dist w w₀ * Real.exp ((M : ℝ) * (t₁ - 0))
        _ ≤ dist w w₀ * Real.exp ((M : ℝ) * T) :=
          mul_le_mul_of_nonneg_left hexp dist_nonneg
        _ < ρ * Real.exp ((M : ℝ) * T) :=
          mul_lt_mul_of_pos_right hwlt (Real.exp_pos _)
        _ = r / 2 := by
          simp only [ρ, mul_assoc, ← Real.exp_add]
          simp
    linarith
  have hmem : ∀ s ∈ Ico 0 T, G s w ∈ ball (G s w₀) r := by
    intro s hs
    have hlt := hstay s (Ico_subset_Icc_self hs)
    rw [mem_ball]
    linarith
  have hgron := dist_le_of_trajectories_ODE_of_mem (a := 0) (b := T) (v := fun _ => B)
    (s := fun t => ball (G t w₀) r) (δ := dist w w₀)
    (fun t ht => hB_lip t (Ico_subset_Icc_self ht))
    (fun s _ => (hG.deriv w s).continuousAt.continuousWithinAt)
    (fun t _ => (hG.deriv w t).hasDerivWithinAt)
    hmem
    (fun s _ => (hG.deriv w₀ s).continuousAt.continuousWithinAt)
    (fun t _ => (hG.deriv w₀ t).hasDerivWithinAt)
    (fun t _ => mem_ball_self hr)
    (by simp [hG.zero])
  intro s hs
  refine ⟨by simpa using hgron s hs, ?_⟩
  have hexp : Real.exp ((M : ℝ) * (s - 0)) ≤ Real.exp ((M : ℝ) * T) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ M.2
    linarith [hs.2]
  have hwlt : dist w w₀ < ρ := mem_ball.mp hw
  calc dist (G s w) (G s w₀)
    _ ≤ dist w w₀ * Real.exp ((M : ℝ) * (s - 0)) := hgron s hs
    _ ≤ dist w w₀ * Real.exp ((M : ℝ) * T) := mul_le_mul_of_nonneg_left hexp dist_nonneg
    _ < ρ * Real.exp ((M : ℝ) * T) := mul_lt_mul_of_pos_right hwlt (Real.exp_pos _)
    _ = r / 2 := by
      simp only [ρ, mul_assoc, ← Real.exp_add]
      simp

lemma exists_linear_ode_step {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {T : ℝ} {A : ℝ → (W →L[ℝ] W)} {M : ℝ≥0}
    (hA_cont : ContinuousOn A (Icc 0 T)) (hA_bd : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ M)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) (ht₁ : t₁ ∈ Icc 0 T) (ht₀₁ : t₀ ≤ t₁)
    (hstep : 2 * (M : ℝ) * (t₁ - t₀) ≤ 1) :
    ∃ Φ : ℝ → (W →L[ℝ] W), Φ t₀ = ContinuousLinearMap.id ℝ W ∧
      ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt Φ ((A t).comp (Φ t)) (Icc t₀ t₁) t := by
  let f : ℝ → (W →L[ℝ] W) → (W →L[ℝ] W) := fun t Y => (A t).comp Y
  have hsub : Icc t₀ t₁ ⊆ Icc 0 T := Icc_subset_Icc ht₀.1 ht₁.2
  have hpl : IsPicardLindelof f (⟨t₀, ⟨le_rfl, ht₀₁⟩⟩ : Icc t₀ t₁)
      (ContinuousLinearMap.id ℝ W) 1 0 (2 * M) M := by
    refine
      { lipschitzOnWith := ?_
        continuousOn := ?_
        norm_le := ?_
        mul_max_le := ?_ }
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro Y₁ _ Y₂ _
      rw [dist_eq_norm, dist_eq_norm]
      change ‖(A t).comp Y₁ - (A t).comp Y₂‖ ≤ (M : ℝ) * ‖Y₁ - Y₂‖
      rw [← ContinuousLinearMap.comp_sub]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hA_bd t (hsub ht)) (norm_nonneg _))
    · intro Y _
      exact (hA_cont.mono hsub).clm_comp continuousOn_const
    · intro t ht Y hY
      rw [mem_closedBall, dist_eq_norm] at hY
      have hY_norm : ‖Y‖ ≤ 2 := by
        have h1 : ‖Y‖ ≤ ‖Y - ContinuousLinearMap.id ℝ W‖ + ‖ContinuousLinearMap.id ℝ W‖ := by
          simpa using norm_add_le (Y - ContinuousLinearMap.id ℝ W) (ContinuousLinearMap.id ℝ W)
        have hid : ‖ContinuousLinearMap.id ℝ W‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        simp only [NNReal.coe_one] at hY
        linarith
      change ‖(A t).comp Y‖ ≤ ((2 * M : ℝ≥0) : ℝ)
      push_cast
      calc ‖(A t).comp Y‖
        _ ≤ ‖A t‖ * ‖Y‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (M : ℝ) * 2 := mul_le_mul (hA_bd t (hsub ht)) hY_norm (norm_nonneg _) M.2
        _ = 2 * (M : ℝ) := mul_comm _ _
    · push_cast
      rw [sub_zero, sub_self, max_eq_left (sub_nonneg.mpr ht₀₁)]
      exact hstep
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

lemma exists_linear_ode_Icc {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {T : ℝ} (hT : 0 ≤ T) {A : ℝ → (W →L[ℝ] W)} {M : ℝ≥0}
    (hA_cont : ContinuousOn A (Icc 0 T)) (hA_bd : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ M) :
    ∃ Y : ℝ → (W →L[ℝ] W), Y 0 = ContinuousLinearMap.id ℝ W ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt Y ((A t).comp (Y t)) (Icc 0 T) t := by
  let δ : ℝ := 1 / (2 * ((M : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hstep_δ : ∀ x y : ℝ, y - x ≤ δ → 2 * (M : ℝ) * (y - x) ≤ 1 := by
    intro x y hxy
    have hM : 2 * (M : ℝ) * δ ≤ 1 := by
      dsimp only [δ]
      rw [div_eq_mul_inv, one_mul]
      have hden : 0 < 2 * ((M : ℝ) + 1) := by positivity
      calc 2 * (M : ℝ) * (2 * ((M : ℝ) + 1))⁻¹
        _ ≤ 2 * ((M : ℝ) + 1) * (2 * ((M : ℝ) + 1))⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (le_of_lt hden))
          linarith
        _ = 1 := mul_inv_cancel₀ (ne_of_gt hden)
    calc 2 * (M : ℝ) * (y - x)
      _ ≤ 2 * (M : ℝ) * δ := mul_le_mul_of_nonneg_left hxy (by positivity)
      _ ≤ 1 := hM
  have hind : ∀ n : ℕ, ∃ Y : ℝ → (W →L[ℝ] W), Y 0 = ContinuousLinearMap.id ℝ W ∧
      ∀ t ∈ Icc 0 (min ((n : ℝ) * δ) T),
        HasDerivWithinAt Y ((A t).comp (Y t)) (Icc 0 (min ((n : ℝ) * δ) T)) t := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ => ContinuousLinearMap.id ℝ W, rfl, fun t ht => ?_⟩
      simp only [Nat.cast_zero, zero_mul, min_eq_left hT] at ht ⊢
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0
      have hsub : (Icc (0 : ℝ) 0) = {0} := Icc_self 0
      rw [hsub, hasDerivWithinAt_iff_tendsto, nhdsWithin_singleton, tendsto_pure_left]
      intro U hU
      simpa using mem_of_mem_nhds hU
    | succ n ih =>
      rcases ih with ⟨Y, hY0, hYd⟩
      set t₀ := min ((n : ℝ) * δ) T
      set t₁ := min (((n + 1 : ℕ) : ℝ) * δ) T
      have ht₀_Icc : t₀ ∈ Icc 0 T := ⟨le_min (mul_nonneg (Nat.cast_nonneg n) (le_of_lt hδ)) hT, min_le_right _ _⟩
      have ht₁_Icc : t₁ ∈ Icc 0 T := ⟨le_min (mul_nonneg (Nat.cast_nonneg (n + 1)) (le_of_lt hδ)) hT, min_le_right _ _⟩
      have ht₀₁ : t₀ ≤ t₁ := by
        apply min_le_min _ le_rfl
        apply mul_le_mul_of_nonneg_right _ (le_of_lt hδ)
        exact_mod_cast Nat.le_succ n
      by_cases hfull : t₀ = T
      · have ht₁_eq : t₁ = T := le_antisymm ht₁_Icc.2 (hfull ▸ ht₀₁)
        rw [ht₁_eq]
        rw [hfull] at hYd
        exact ⟨Y, hY0, hYd⟩
      · have ht₀_eq : t₀ = (n : ℝ) * δ := by
          rcases min_cases ((n : ℝ) * δ) T with ⟨h, _⟩ | ⟨h, _⟩
          · exact h
          · exact (hfull h).elim
        have ht₁_sub : t₁ - t₀ ≤ δ := by
          have : t₁ ≤ ((n + 1 : ℕ) : ℝ) * δ := min_le_left _ _
          push_cast at this
          linarith
        rcases exists_linear_ode_step hA_cont hA_bd ht₀_Icc ht₁_Icc ht₀₁ (hstep_δ t₀ t₁ ht₁_sub) with
          ⟨Φ, hΦ0, hΦd⟩
        let Y' : ℝ → (W →L[ℝ] W) := fun t => if t ≤ t₀ then Y t else (Φ t).comp (Y t₀)
        refine ⟨Y', ?_, ?_⟩
        · simp only [Y', if_pos ht₀_Icc.1, hY0]
        · intro t ht
          have hIcc_eq : Icc 0 t₁ = Icc 0 t₀ ∪ Icc t₀ t₁ := (Icc_union_Icc_eq_Icc ht₀_Icc.1 ht₀₁).symm
          have hleft : ∀ s ∈ Icc 0 t₀, Y' s = Y s := fun s hs => if_pos hs.2
          have hright : ∀ s ∈ Icc t₀ t₁, Y' s = (Φ s).comp (Y t₀) := by
            intro s hs
            by_cases hst : s ≤ t₀
            · have hs_eq : s = t₀ := le_antisymm hst hs.1
              subst hs_eq
              simp [Y', hΦ0]
            · simp [Y', hst]
          rcases lt_trichotomy t t₀ with hlt | hteq | hgt
          · have h1 : HasDerivWithinAt Y' ((A t).comp (Y' t)) (Icc 0 t₀) t := by
              have hd := (hYd t ⟨ht.1, le_of_lt hlt⟩).congr_of_eventuallyEq
                (eventually_nhdsWithin_of_forall hleft) (hleft t ⟨ht.1, le_of_lt hlt⟩)
              simpa [hleft t ⟨ht.1, le_of_lt hlt⟩] using hd
            have hnhd : Icc 0 t₀ ∈ 𝓝[Icc 0 t₁] t := by
              rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
              refine ⟨Iio t₀, Iio_mem_nhds hlt, ?_⟩
              intro s hs
              exact ⟨hs.2.1, le_of_lt hs.1⟩
            exact h1.mono_of_mem_nhdsWithin hnhd
          · subst hteq
            have h1 : HasDerivWithinAt Y' ((A t₀).comp (Y' t₀)) (Icc 0 t₀) t₀ := by
              have hd := (hYd t₀ ⟨ht₀_Icc.1, le_rfl⟩).congr_of_eventuallyEq
                (eventually_nhdsWithin_of_forall hleft) (hleft t₀ ⟨ht₀_Icc.1, le_rfl⟩)
              simpa [hleft t₀ ⟨ht₀_Icc.1, le_rfl⟩] using hd
            have h2 : HasDerivWithinAt Y' ((A t₀).comp (Y' t₀)) (Icc t₀ t₁) t₀ := by
              have hΦd' := (hΦd t₀ ⟨le_rfl, ht₀₁⟩).clm_comp (hasDerivWithinAt_const t₀ (Icc t₀ t₁) (Y t₀))
              simp only [ContinuousLinearMap.comp_zero, add_zero] at hΦd'
              have hd := hΦd'.congr_of_eventuallyEq
                (eventually_nhdsWithin_of_forall hright) (hright t₀ ⟨le_rfl, ht₀₁⟩)
              have hYt : Y' t₀ = (Φ t₀).comp (Y t₀) := by simp [Y', hΦ0]
              simpa [← hYt, ContinuousLinearMap.comp_assoc] using hd
            rw [hIcc_eq]
            exact h1.union h2
          · have h2 : HasDerivWithinAt Y' ((A t).comp (Y' t)) (Icc t₀ t₁) t := by
              have hΦd' := (hΦd t ⟨le_of_lt hgt, ht.2⟩).clm_comp (hasDerivWithinAt_const t (Icc t₀ t₁) (Y t₀))
              simp only [ContinuousLinearMap.comp_zero, add_zero] at hΦd'
              have hd := hΦd'.congr_of_eventuallyEq
                (eventually_nhdsWithin_of_forall hright) (hright t ⟨le_of_lt hgt, ht.2⟩)
              simpa [hright t ⟨le_of_lt hgt, ht.2⟩, ContinuousLinearMap.comp_assoc] using hd
            have hnhd : Icc t₀ t₁ ∈ 𝓝[Icc 0 t₁] t := by
              rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
              refine ⟨Ioi t₀, Ioi_mem_nhds hgt, ?_⟩
              intro s hs
              exact ⟨le_of_lt hs.1, hs.2.2⟩
            exact h2.mono_of_mem_nhdsWithin hnhd
  obtain ⟨n, hn⟩ := exists_nat_gt (T / δ)
  have hTn : T ≤ (n : ℝ) * δ := by
    have := mul_lt_mul_of_pos_right hn hδ
    rw [div_mul_cancel₀ _ (ne_of_gt hδ)] at this
    exact le_of_lt this
  rcases hind n with ⟨Y, hY0, hYd⟩
  rw [min_eq_right hTn] at hYd
  exact ⟨Y, hY0, hYd⟩

lemma flow_contDiff_one_Icc {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {B : W → W} {G : ℝ → W → W}
    (hB : ContDiff ℝ 1 B) (hG : IsFlow W B G) {T : ℝ} (hT : 0 < T) :
    (∀ t ∈ Icc 0 T, ContDiff ℝ 1 (G t)) ∧
    (∀ w, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s => fderiv ℝ (G s) w)
        ((fderiv ℝ B (G t w)).comp (fderiv ℝ (G t) w)) t) := by
  have hB_diff : Differentiable ℝ B := hB.differentiable one_ne_zero
  have hB_cont : Continuous (fderiv ℝ B) := hB.continuous_fderiv one_ne_zero
  have h_local : ∀ w₀ : W, ∃ (ρ : ℝ) (M : ℝ≥0) (Y : W → ℝ → (W →L[ℝ] W)),
      0 < ρ ∧ 0 < (M : ℝ) ∧
      (∀ w₁ ∈ ball w₀ ρ, ∀ w₂ ∈ ball w₀ ρ, ∀ s ∈ Icc 0 T,
        dist (G s w₁) (G s w₂) ≤ dist w₁ w₂ * Real.exp (M * s)) ∧
      (∀ w ∈ ball w₀ ρ, Y w 0 = ContinuousLinearMap.id ℝ W ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt (Y w) ((fderiv ℝ B (G t w)).comp (Y w t)) (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T, ‖fderiv ℝ B (G t w)‖ ≤ M) ∧
        (∀ t ∈ Icc 0 T, HasFDerivAt (G t) (Y w t) w)) ∧
      (∀ t ∈ Icc 0 T, ContinuousAt (fun w => Y w t) w₀) := by
    intro w₀
    have hγ : ContinuousOn (fun s => G s w₀) (Icc 0 T) :=
      fun s _ => (hG.deriv w₀ s).continuousAt.continuousWithinAt
    rcases compact_fderiv_bound hB (le_of_lt hT) hγ with ⟨r, M, hr, hM, hbd⟩
    have hB_lip : ∀ s ∈ Icc 0 T, LipschitzOnWith M B (ball (G s w₀) r) := by
      intro s hs
      exact Convex.lipschitzOnWith_of_nnnorm_fderiv_le (fun x _ => hB_diff x)
        (fun x hx => by simpa [← coe_nnnorm] using hbd s hs x hx) (convex_ball (G s w₀) r)
    set ρ := (r / 2) * Real.exp (-M * T)
    have hρ : 0 < ρ := mul_pos (half_pos hr) (Real.exp_pos _)
    have htube := tube_bound hG (le_of_lt hT) hr hB_lip
    have hlip_w : ∀ w₁ ∈ ball w₀ ρ, ∀ w₂ ∈ ball w₀ ρ, ∀ s ∈ Icc 0 T,
        dist (G s w₁) (G s w₂) ≤ dist w₁ w₂ * Real.exp (M * s) := by
      intro w₁ hw₁ w₂ hw₂ s hs
      have hm1 : ∀ t ∈ Ico 0 T, G t w₁ ∈ ball (G t w₀) r := fun t ht => by
        rw [mem_ball]
        linarith [(htube w₁ hw₁ t (Ico_subset_Icc_self ht)).2]
      have hm2 : ∀ t ∈ Ico 0 T, G t w₂ ∈ ball (G t w₀) r := fun t ht => by
        rw [mem_ball]
        linarith [(htube w₂ hw₂ t (Ico_subset_Icc_self ht)).2]
      have hgr := dist_le_of_trajectories_ODE_of_mem (a := 0) (b := T) (v := fun _ => B)
        (s := fun t => ball (G t w₀) r) (δ := dist w₁ w₂)
        (fun t ht => hB_lip t (Ico_subset_Icc_self ht))
        (fun t _ => (hG.deriv w₁ t).continuousAt.continuousWithinAt)
        (fun t _ => (hG.deriv w₁ t).hasDerivWithinAt) hm1
        (fun t _ => (hG.deriv w₂ t).continuousAt.continuousWithinAt)
        (fun t _ => (hG.deriv w₂ t).hasDerivWithinAt) hm2
        (by simp [hG.zero]) s hs
      simpa using hgr
    have hY_ex : ∀ w : W, ∃ Y : ℝ → (W →L[ℝ] W),
        (w ∈ ball w₀ ρ → Y 0 = ContinuousLinearMap.id ℝ W ∧
          (∀ t ∈ Icc 0 T, HasDerivWithinAt Y ((fderiv ℝ B (G t w)).comp (Y t)) (Icc 0 T) t) ∧
          (∀ t ∈ Icc 0 T, ‖fderiv ℝ B (G t w)‖ ≤ M)) := by
      intro w
      by_cases hw : w ∈ ball w₀ ρ
      · have hA_cont : ContinuousOn (fun t => fderiv ℝ B (G t w)) (Icc 0 T) :=
          hB_cont.comp_continuousOn (fun t _ => (hG.deriv w t).continuousAt.continuousWithinAt)
        have hA_bd : ∀ t ∈ Icc 0 T, ‖fderiv ℝ B (G t w)‖ ≤ M := fun t ht =>
          hbd t ht (G t w) (by rw [mem_ball]; linarith [(htube w hw t ht).2])
        rcases exists_linear_ode_Icc (le_of_lt hT) hA_cont hA_bd with ⟨Y, hY0, hYd⟩
        exact ⟨Y, fun _ => ⟨hY0, hYd, hA_bd⟩⟩
      · exact ⟨fun _ => 0, fun h => (hw h).elim⟩
    choose Y hY using hY_ex
    have hcompact_uc : ∀ (w : W) (η : ℝ), 0 < η → ∃ δ₁ : ℝ, 0 < δ₁ ∧
        ∀ t ∈ Icc 0 T, ∀ z ∈ ball (G t w) δ₁, ‖fderiv ℝ B z - fderiv ℝ B (G t w)‖ ≤ η := by
      intro w η hη
      have hKw : IsCompact ((fun t => G t w) '' Icc 0 T) :=
        isCompact_Icc.image_of_continuousOn (fun t _ => (hG.deriv w t).continuousAt.continuousWithinAt)
      have hloc : ∀ x : W, ∃ δ : ℝ, 0 < δ ∧
          ∀ z ∈ ball x (2 * δ), ‖fderiv ℝ B z - fderiv ℝ B x‖ ≤ η / 2 := by
        intro x
        have h0 : ‖fderiv ℝ B x - fderiv ℝ B x‖ < η / 2 := by simpa using half_pos hη
        have hnhd : ∀ᶠ z in 𝓝 x, ‖fderiv ℝ B z - fderiv ℝ B x‖ < η / 2 :=
          ((hB_cont.sub continuous_const).norm.tendsto x).eventually (gt_mem_nhds h0)
        rcases Metric.mem_nhds_iff.mp hnhd with ⟨δ', hδ'0, hδ'⟩
        refine ⟨δ' / 2, half_pos hδ'0, fun z hz => ?_⟩
        rw [mem_ball] at hz
        have hz' : z ∈ ball x δ' := by rw [mem_ball]; linarith
        exact le_of_lt (hδ' hz')
      choose δ hδ0 hδ using hloc
      have hcov : (fun t => G t w) '' Icc 0 T ⊆
          ⋃ x ∈ (fun t => G t w) '' Icc 0 T, ball x (δ x) := by
        intro x hx
        exact mem_biUnion hx (mem_ball_self (hδ0 x))
      rcases hKw.elim_finite_subcover_image (fun _ _ => isOpen_ball) hcov with
        ⟨t, _, ht_fin, ht_cov⟩
      have ht_ne : t.Nonempty := by
        have h0 : G 0 w ∈ (fun s => G s w) '' Icc 0 T := ⟨0, ⟨le_rfl, le_of_lt hT⟩, rfl⟩
        rcases mem_iUnion₂.mp (ht_cov h0) with ⟨x, hx, _⟩
        exact ⟨x, hx⟩
      let tf : Finset W := ht_fin.toFinset
      have htf_ne : tf.Nonempty := by
        rcases ht_ne with ⟨x, hx⟩
        exact ⟨x, ht_fin.mem_toFinset.mpr hx⟩
      refine ⟨tf.inf' htf_ne δ, ?_, ?_⟩
      · rw [Finset.lt_inf'_iff]
        intro x _
        exact hδ0 x
      · intro s hs z hz
        have hs_mem : G s w ∈ (fun t => G t w) '' Icc 0 T := ⟨s, hs, rfl⟩
        rcases mem_iUnion₂.mp (ht_cov hs_mem) with ⟨x, hx, hgx⟩
        have hxtf : x ∈ tf := ht_fin.mem_toFinset.mpr hx
        have hδ_le : tf.inf' htf_ne δ ≤ δ x := Finset.inf'_le δ hxtf
        rw [mem_ball] at hz hgx
        have hzx : z ∈ ball x (2 * δ x) := by
          rw [mem_ball]
          have htri := dist_triangle z (G s w) x
          linarith
        have hgx2 : G s w ∈ ball x (2 * δ x) := by
          rw [mem_ball]
          linarith [hδ0 x]
        calc ‖fderiv ℝ B z - fderiv ℝ B (G s w)‖
          _ ≤ ‖fderiv ℝ B z - fderiv ℝ B x‖ + ‖fderiv ℝ B x - fderiv ℝ B (G s w)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖fderiv ℝ B z - fderiv ℝ B x‖ + ‖fderiv ℝ B (G s w) - fderiv ℝ B x‖ := by
            rw [norm_sub_rev (fderiv ℝ B x)]
          _ ≤ η / 2 + η / 2 := add_le_add (hδ x z hzx) (hδ x (G s w) hgx2)
          _ = η := add_halves η
    have hfderiv : ∀ w ∈ ball w₀ ρ, ∀ t ∈ Icc 0 T, HasFDerivAt (G t) (Y w t) w := by
      intro w hw t ht
      rcases hY w hw with ⟨hYw0, hYwd, hYwbd⟩
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have hC_pos : 0 < Real.exp ((M : ℝ) * T) * gronwallBound 0 M 1 T + 1 := by
        have hg_nn : 0 ≤ gronwallBound 0 (M : ℝ) 1 T := by
          have := gronwallBound_mono (δ := 0) (ε := 1) (K := (M : ℝ)) le_rfl zero_le_one M.2 (le_of_lt hT)
          rwa [gronwallBound_x0] at this
        positivity
      set η := c / (Real.exp ((M : ℝ) * T) * gronwallBound 0 M 1 T + 1)
      have hη : 0 < η := div_pos hc hC_pos
      rcases hcompact_uc w η hη with ⟨δ₁, hδ₁, huc⟩
      have hw_dist : 0 < ρ - dist w w₀ := sub_pos.mpr (mem_ball.mp hw)
      set δ := min (ρ - dist w w₀) (δ₁ * Real.exp (-M * T))
      have hδ : 0 < δ := lt_min hw_dist (mul_pos hδ₁ (Real.exp_pos _))
      rw [Metric.eventually_nhds_iff]
      refine ⟨δ, hδ, fun h hh => ?_⟩
      rw [dist_zero_right] at hh
      have hwh : w + h ∈ ball w₀ ρ := by
        rw [mem_ball]
        calc dist (w + h) w₀ ≤ dist (w + h) w + dist w w₀ := dist_triangle _ _ _
          _ = ‖h‖ + dist w w₀ := by rw [dist_eq_norm, add_sub_cancel_left]
          _ < ρ := by linarith [lt_of_lt_of_le hh (min_le_left _ _)]
      have hGh_dist : ∀ s ∈ Icc 0 T, dist (G s (w + h)) (G s w) ≤ ‖h‖ * Real.exp ((M : ℝ) * T) := by
        intro s hs
        have h1 := hlip_w (w + h) hwh w hw s hs
        rw [dist_eq_norm (w + h) w, add_sub_cancel_left] at h1
        have hexp : Real.exp ((M : ℝ) * s) ≤ Real.exp ((M : ℝ) * T) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 M.2)
        exact h1.trans (mul_le_mul_of_nonneg_left hexp (norm_nonneg _))
      have hGh_ball : ∀ s ∈ Icc 0 T, G s (w + h) ∈ ball (G s w) δ₁ := by
        intro s hs
        rw [mem_ball]
        have hlt : ‖h‖ < δ₁ * Real.exp (-M * T) := lt_of_lt_of_le hh (min_le_right _ _)
        calc dist (G s (w + h)) (G s w)
          _ ≤ ‖h‖ * Real.exp ((M : ℝ) * T) := hGh_dist s hs
          _ < (δ₁ * Real.exp (-M * T)) * Real.exp ((M : ℝ) * T) :=
            mul_lt_mul_of_pos_right hlt (Real.exp_pos _)
          _ = δ₁ := by
            simp only [mul_assoc, ← Real.exp_add]
            simp
      let R : ℝ → W := fun s => G s (w + h) - G s w - (Y w s) h
      let R' : ℝ → W := fun s => B (G s (w + h)) - B (G s w) - ((fderiv ℝ B (G s w)).comp (Y w s)) h
      have hR_cont : ContinuousOn R (Icc 0 T) := by
        intro s hs
        have h1 : ContinuousWithinAt (fun s => G s (w + h)) (Icc 0 T) s :=
          (hG.deriv (w + h) s).continuousAt.continuousWithinAt
        have h2 : ContinuousWithinAt (fun s => G s w) (Icc 0 T) s :=
          (hG.deriv w s).continuousAt.continuousWithinAt
        have h3 : ContinuousWithinAt (fun s => (Y w s) h) (Icc 0 T) s :=
          ((ContinuousLinearMap.apply ℝ W h).continuous.continuousWithinAt).comp
            (hYwd s hs).continuousWithinAt (fun _ _ => mem_univ _)
        exact (h1.sub h2).sub h3
      have hR_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt R (R' s) (Icc 0 T) s := by
        intro s hs
        have hs' : s ∈ Icc 0 T := Ico_subset_Icc_self hs
        have h1 : HasDerivWithinAt (fun s => G s (w + h)) (B (G s (w + h))) (Icc 0 T) s :=
          (hG.deriv (w + h) s).hasDerivWithinAt
        have h2 : HasDerivWithinAt (fun s => G s w) (B (G s w)) (Icc 0 T) s :=
          (hG.deriv w s).hasDerivWithinAt
        have h3 : HasDerivWithinAt (fun s => (Y w s) h) (((fderiv ℝ B (G s w)).comp (Y w s)) h) (Icc 0 T) s :=
          ((ContinuousLinearMap.apply ℝ W h).hasFDerivAt.comp_hasDerivWithinAt s (hYwd s hs'))
        exact (h1.sub h2).sub h3
      have hR_bound : ∀ s ∈ Ico 0 T, ‖R' s‖ ≤ (M : ℝ) * ‖R s‖ + η * Real.exp ((M : ℝ) * T) * ‖h‖ := by
        intro s hs
        have hs' : s ∈ Icc 0 T := Ico_subset_Icc_self hs
        have heq : R' s = (B (G s (w + h)) - B (G s w) - fderiv ℝ B (G s w) (G s (w + h) - G s w)) +
            fderiv ℝ B (G s w) (R s) := by
          simp only [R, R', ContinuousLinearMap.comp_apply, map_sub]
          abel
        have hmv : ‖B (G s (w + h)) - B (G s w) - fderiv ℝ B (G s w) (G s (w + h) - G s w)‖ ≤
            η * Real.exp ((M : ℝ) * T) * ‖h‖ := by
          let φ : W → W := fun z => B z - fderiv ℝ B (G s w) z
          have hφ_diff : ∀ z ∈ ball (G s w) δ₁, DifferentiableAt ℝ φ z := fun z _ =>
            (hB_diff z).sub (fderiv ℝ B (G s w)).differentiableAt
          have hφ_fderiv : ∀ z ∈ ball (G s w) δ₁, ‖fderiv ℝ φ z‖ ≤ η := by
            intro z hz
            have heq_f : fderiv ℝ φ z = fderiv ℝ B z - fderiv ℝ B (G s w) :=
              ((hB_diff z).hasFDerivAt.sub (fderiv ℝ B (G s w)).hasFDerivAt).fderiv
            rw [heq_f]
            exact huc s hs' z hz
          have hnorm := Convex.norm_image_sub_le_of_norm_fderiv_le hφ_diff hφ_fderiv
            (convex_ball (G s w) δ₁) (mem_ball_self hδ₁) (hGh_ball s hs')
          have hφ_sub : φ (G s (w + h)) - φ (G s w) =
              B (G s (w + h)) - B (G s w) - fderiv ℝ B (G s w) (G s (w + h) - G s w) := by
            simp only [φ, map_sub]
            abel
          rw [hφ_sub] at hnorm
          have hdist : ‖G s (w + h) - G s w‖ ≤ ‖h‖ * Real.exp ((M : ℝ) * T) := by
            rw [← dist_eq_norm]
            exact hGh_dist s hs'
          calc ‖B (G s (w + h)) - B (G s w) - fderiv ℝ B (G s w) (G s (w + h) - G s w)‖
            _ ≤ η * ‖G s (w + h) - G s w‖ := hnorm
            _ ≤ η * (‖h‖ * Real.exp ((M : ℝ) * T)) :=
              mul_le_mul_of_nonneg_left hdist (le_of_lt hη)
            _ = η * Real.exp ((M : ℝ) * T) * ‖h‖ := by ring
        have hlin : ‖fderiv ℝ B (G s w) (R s)‖ ≤ (M : ℝ) * ‖R s‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hYwbd s hs') (norm_nonneg _))
        rw [heq]
        have htri := norm_add_le
          (B (G s (w + h)) - B (G s w) - fderiv ℝ B (G s w) (G s (w + h) - G s w))
          (fderiv ℝ B (G s w) (R s))
        linarith
      have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) hR_cont
        (fun s hs => hasDerivWithinAt_Ici_of_Icc hs (hR_deriv s hs))
        (by simp [R, hG.zero, hYw0]) hR_bound t ht
      have hgr_eq : gronwallBound 0 (M : ℝ) (η * Real.exp ((M : ℝ) * T) * ‖h‖) (t - 0) =
          (η * Real.exp ((M : ℝ) * T) * ‖h‖) * gronwallBound 0 (M : ℝ) 1 t := by
        rw [sub_zero]
        unfold gronwallBound
        split_ifs <;> ring
      have hgr_mono : gronwallBound 0 (M : ℝ) 1 t ≤ gronwallBound 0 (M : ℝ) 1 T :=
        gronwallBound_mono le_rfl zero_le_one M.2 ht.2
      have hgr_nn : 0 ≤ gronwallBound 0 (M : ℝ) 1 t := by
        have := gronwallBound_mono (δ := 0) (ε := 1) (K := (M : ℝ)) le_rfl zero_le_one M.2 ht.1
        rwa [gronwallBound_x0] at this
      calc ‖G t (w + h) - G t w - (Y w t) h‖
        _ = ‖R t‖ := rfl
        _ ≤ gronwallBound 0 (M : ℝ) (η * Real.exp ((M : ℝ) * T) * ‖h‖) (t - 0) := hgr
        _ = (η * Real.exp ((M : ℝ) * T) * ‖h‖) * gronwallBound 0 (M : ℝ) 1 t := hgr_eq
        _ ≤ (η * Real.exp ((M : ℝ) * T) * ‖h‖) * gronwallBound 0 (M : ℝ) 1 T :=
          mul_le_mul_of_nonneg_left hgr_mono (by positivity)
        _ = η * (Real.exp ((M : ℝ) * T) * gronwallBound 0 (M : ℝ) 1 T) * ‖h‖ := by ring
        _ ≤ η * (Real.exp ((M : ℝ) * T) * gronwallBound 0 (M : ℝ) 1 T + 1) * ‖h‖ := by
          gcongr
          linarith
        _ = c * ‖h‖ := by
          simp only [η]
          rw [div_mul_cancel₀ _ (ne_of_gt hC_pos)]
    have hcont_Y : ∀ t ∈ Icc 0 T, ContinuousAt (fun w => Y w t) w₀ := by
      intro t ht
      rw [Metric.continuousAt_iff]
      intro ε hε
      rcases hY w₀ (mem_ball_self hρ) with ⟨hY00, hYd0, hYbd0⟩
      have hY0_norm : ∀ s ∈ Icc 0 T, ‖Y w₀ s‖ ≤ Real.exp ((M : ℝ) * T) := by
        intro s hs
        have hcont0 : ContinuousOn (Y w₀) (Icc 0 T) := fun u hu => (hYd0 u hu).continuousWithinAt
        have hgr0 := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 1) hcont0
          (fun u hu => hasDerivWithinAt_Ici_of_Icc hu (hYd0 u (Ico_subset_Icc_self hu)))
          (by rw [hY00]; exact ContinuousLinearMap.norm_id_le)
          (fun u hu => by
            rw [add_zero]
            exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_right (hYbd0 u (Ico_subset_Icc_self hu)) (norm_nonneg _)))
          s hs
        rw [sub_zero, gronwallBound_ε0, one_mul] at hgr0
        exact hgr0.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 M.2))
      have hC_pos : 0 < Real.exp ((M : ℝ) * T) * gronwallBound 0 M 1 T + 1 := by
        have hg_nn : 0 ≤ gronwallBound 0 (M : ℝ) 1 T := by
          have := gronwallBound_mono (δ := 0) (ε := 1) (K := (M : ℝ)) le_rfl zero_le_one M.2 (le_of_lt hT)
          rwa [gronwallBound_x0] at this
        positivity
      set η := (ε / 2) / (Real.exp ((M : ℝ) * T) * gronwallBound 0 M 1 T + 1)
      have hη : 0 < η := div_pos (half_pos hε) hC_pos
      rcases hcompact_uc w₀ η hη with ⟨δ₁, hδ₁, huc⟩
      refine ⟨min ρ (δ₁ * Real.exp (-M * T)), lt_min hρ (mul_pos hδ₁ (Real.exp_pos _)), ?_⟩
      intro w hw
      have hw_ball : w ∈ ball w₀ ρ := mem_ball.mpr (lt_of_lt_of_le hw (min_le_left _ _))
      rcases hY w hw_ball with ⟨hYw0, hYwd, hYwbd⟩
      have hGw_ball : ∀ s ∈ Icc 0 T, G s w ∈ ball (G s w₀) δ₁ := by
        intro s hs
        rw [mem_ball]
        have h1 := (htube w hw_ball s hs).1
        have hexp : Real.exp ((M : ℝ) * s) ≤ Real.exp ((M : ℝ) * T) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 M.2)
        have hlt : dist w w₀ < δ₁ * Real.exp (-M * T) := lt_of_lt_of_le hw (min_le_right _ _)
        calc dist (G s w) (G s w₀)
          _ ≤ dist w w₀ * Real.exp ((M : ℝ) * s) := h1
          _ ≤ dist w w₀ * Real.exp ((M : ℝ) * T) := mul_le_mul_of_nonneg_left hexp dist_nonneg
          _ < (δ₁ * Real.exp (-M * T)) * Real.exp ((M : ℝ) * T) :=
            mul_lt_mul_of_pos_right hlt (Real.exp_pos _)
          _ = δ₁ := by
            simp only [mul_assoc, ← Real.exp_add]
            simp
      let Z : ℝ → (W →L[ℝ] W) := fun s => Y w s - Y w₀ s
      let Z' : ℝ → (W →L[ℝ] W) := fun s =>
        (fderiv ℝ B (G s w)).comp (Y w s) - (fderiv ℝ B (G s w₀)).comp (Y w₀ s)
      have hZ_cont : ContinuousOn Z (Icc 0 T) :=
        ContinuousOn.sub (fun s hs => (hYwd s hs).continuousWithinAt)
          (fun s hs => (hYd0 s hs).continuousWithinAt)
      have hZ_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt Z (Z' s) (Icc 0 T) s := fun s hs =>
        (hYwd s (Ico_subset_Icc_self hs)).sub (hYd0 s (Ico_subset_Icc_self hs))
      have hZ_bd : ∀ s ∈ Ico 0 T, ‖Z' s‖ ≤ (M : ℝ) * ‖Z s‖ + η * Real.exp ((M : ℝ) * T) := by
        intro s hs
        have hs' : s ∈ Icc 0 T := Ico_subset_Icc_self hs
        have heq : Z' s = (fderiv ℝ B (G s w)).comp (Z s) +
            (fderiv ℝ B (G s w) - fderiv ℝ B (G s w₀)).comp (Y w₀ s) := by
          simp only [Z, Z', ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
          abel
        have h1 : ‖(fderiv ℝ B (G s w)).comp (Z s)‖ ≤ (M : ℝ) * ‖Z s‖ :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (hYwbd s hs') (norm_nonneg _))
        have h2 : ‖(fderiv ℝ B (G s w) - fderiv ℝ B (G s w₀)).comp (Y w₀ s)‖ ≤
            η * Real.exp ((M : ℝ) * T) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (huc s hs' (G s w) (hGw_ball s hs')) (hY0_norm s hs')
              (norm_nonneg _) (le_of_lt hη))
        rw [heq]
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
      have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) hZ_cont
        (fun s hs => hasDerivWithinAt_Ici_of_Icc hs (hZ_deriv s hs))
        (by simp [Z, hYw0, hY00]) hZ_bd t ht
      have hgr_eq : gronwallBound 0 (M : ℝ) (η * Real.exp ((M : ℝ) * T)) (t - 0) =
          (η * Real.exp ((M : ℝ) * T)) * gronwallBound 0 (M : ℝ) 1 t := by
        rw [sub_zero]
        unfold gronwallBound
        split_ifs <;> ring
      have hgr_mono : gronwallBound 0 (M : ℝ) 1 t ≤ gronwallBound 0 (M : ℝ) 1 T :=
        gronwallBound_mono le_rfl zero_le_one M.2 ht.2
      rw [dist_eq_norm]
      calc ‖Y w t - Y w₀ t‖
        _ = ‖Z t‖ := rfl
        _ ≤ gronwallBound 0 (M : ℝ) (η * Real.exp ((M : ℝ) * T)) (t - 0) := hgr
        _ = (η * Real.exp ((M : ℝ) * T)) * gronwallBound 0 (M : ℝ) 1 t := hgr_eq
        _ ≤ (η * Real.exp ((M : ℝ) * T)) * gronwallBound 0 (M : ℝ) 1 T :=
          mul_le_mul_of_nonneg_left hgr_mono (by positivity)
        _ < η * (Real.exp ((M : ℝ) * T) * gronwallBound 0 (M : ℝ) 1 T + 1) := by
          rw [mul_assoc]
          exact mul_lt_mul_of_pos_left (lt_add_one _) hη
        _ = ε / 2 := by
          simp only [η]
          rw [div_mul_cancel₀ _ (ne_of_gt hC_pos)]
        _ < ε := half_lt_self hε
    exact ⟨ρ, M, Y, hρ, hM, hlip_w, fun w hw => ⟨(hY w hw).1, (hY w hw).2.1, (hY w hw).2.2, hfderiv w hw⟩, hcont_Y⟩
  constructor
  · intro t ht
    rw [contDiff_one_iff_fderiv]
    constructor
    · intro w₀
      rcases h_local w₀ with ⟨ρ, _, Y, hρ, _, _, hloc, _⟩
      exact ((hloc w₀ (mem_ball_self hρ)).2.2.2 t ht).differentiableAt
    · rw [continuous_iff_continuousAt]
      intro w₀
      rcases h_local w₀ with ⟨ρ, _, Y, hρ, _, _, hloc, hcont_Y⟩
      have hev : (fun w => fderiv ℝ (G t) w) =ᶠ[𝓝 w₀] (fun w => Y w t) := by
        rw [Filter.eventuallyEq_iff_exists_mem]
        refine ⟨ball w₀ ρ, ball_mem_nhds w₀ hρ, fun w hw => ?_⟩
        exact ((hloc w hw).2.2.2 t ht).fderiv
      exact (hcont_Y t ht).congr_of_eventuallyEq hev
  · intro w₀ t ht
    rcases h_local w₀ with ⟨ρ, _, Y, hρ, _, _, hloc, _⟩
    rcases hloc w₀ (mem_ball_self hρ) with ⟨_, hYd, _, hYf⟩
    have hev : (fun s => fderiv ℝ (G s) w₀) =ᶠ[𝓝 t] (Y w₀) := by
      rw [Filter.eventuallyEq_iff_exists_mem]
      refine ⟨Icc 0 T, Icc_mem_nhds ht.1 ht.2, fun s hs => ?_⟩
      exact (hYf s hs).fderiv
    have hdt : HasDerivAt (Y w₀) ((fderiv ℝ B (G t w₀)).comp (Y w₀ t)) t :=
      (hYd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hds := hdt.congr_of_eventuallyEq hev
    rwa [← (hYf t (Ioo_subset_Icc_self ht)).fderiv] at hds

lemma flow_contDiff_one {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {B : W → W} {G : ℝ → W → W}
    (hB : ContDiff ℝ 1 B) (hG : IsFlow W B G) :
    (∀ t : ℝ, ContDiff ℝ 1 (G t)) ∧
    (∀ (w : W) (t : ℝ),
      HasDerivAt (fun s => fderiv ℝ (G s) w)
        ((fderiv ℝ B (G t w)).comp (fderiv ℝ (G t) w)) t) := by
  have h1 : ∀ t : ℝ, ContDiff ℝ 1 (G t) := by
    intro t
    by_cases ht : 0 ≤ t
    · exact (flow_contDiff_one_Icc hB hG (T := t + 1) (by linarith)).1 t ⟨ht, by linarith⟩
    · push_neg at ht
      have hGrev := isFlow_rev hG
      have hBrev : ContDiff ℝ 1 (-B) := hB.neg
      have hrev := (flow_contDiff_one_Icc hBrev hGrev (T := -t + 1) (by linarith)).1 (-t)
        ⟨by linarith, by linarith⟩
      simpa using hrev
  refine ⟨h1, fun w t => ?_⟩
  let u : ℝ := t - 1
  have hu_diff : Differentiable ℝ (G u) := (h1 u).differentiable one_ne_zero
  have h_pos := (flow_contDiff_one_Icc hB hG (T := 2) zero_lt_two).2 (G u w) 1 ⟨zero_lt_one, one_lt_two⟩
  have h_comp : HasDerivAt (fun τ => (fderiv ℝ (G τ) (G u w)).comp (fderiv ℝ (G u) w))
      (((fderiv ℝ B (G 1 (G u w))).comp (fderiv ℝ (G 1) (G u w))).comp (fderiv ℝ (G u) w)) 1 := by
    have hd := h_pos.clm_comp (hasDerivAt_const 1 (fderiv ℝ (G u) w))
    simpa using hd
  have h_comp' : HasDerivAt (fun τ => (fderiv ℝ (G τ) (G u w)).comp (fderiv ℝ (G u) w))
      (((fderiv ℝ B (G 1 (G u w))).comp (fderiv ℝ (G 1) (G u w))).comp (fderiv ℝ (G u) w)) (t - u) := by
    simpa [show t - u = 1 by simp [u]] using h_comp
  have hsub_d : HasDerivAt (fun x : ℝ => x - u) 1 t := by
    simpa using (hasDerivAt_id t).sub_const u
  have h_shift := h_comp'.scomp t hsub_d
  have h_eq : ((fun τ => (fderiv ℝ (G τ) (G u w)).comp (fderiv ℝ (G u) w)) ∘ (fun s => s - u)) =
      (fun s => fderiv ℝ (G s) w) := by
    ext s x
    have hs_diff : DifferentiableAt ℝ (G (s - u)) (G u w) :=
      ((h1 (s - u)).differentiable one_ne_zero) (G u w)
    have hfun : G s = (G (s - u)) ∘ (G u) := by
      ext z
      simp only [Function.comp_apply, ← hG.add, sub_add_cancel]
    rw [Function.comp_apply, hfun, fderiv_comp w hs_diff (hu_diff w)]
  rw [h_eq, one_smul] at h_shift
  have hGt : G 1 (G u w) = G t w := by
    rw [← hG.add]
    congr 1
    simp [u]
  have hfGt : (fderiv ℝ (G 1) (G u w)).comp (fderiv ℝ (G u) w) = fderiv ℝ (G t) w := by
    have h1_diff : DifferentiableAt ℝ (G 1) (G u w) :=
      ((h1 1).differentiable one_ne_zero) (G u w)
    have hfun : G t = (G 1) ∘ (G u) := by
      ext z
      simp only [Function.comp_apply, ← hG.add]
      congr 1
      simp [u]
    rw [hfun, fderiv_comp w h1_diff (hu_diff w)]
  rw [hGt, ContinuousLinearMap.comp_assoc, hfGt] at h_shift
  exact h_shift

lemma flow_contDiff_nat (k : ℕ) (hk : 1 ≤ k) :
    ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      (B : W → W) (G : ℝ → W → W),
      ContDiff ℝ k B → IsFlow W B G → ∀ t : ℝ, ContDiff ℝ k (G t) := by
  induction k with
  | zero => exact absurd hk (by decide)
  | succ n ih =>
    intro W _ _ _ B G hB hG t
    by_cases hn : n = 0
    · subst hn
      exact (flow_contDiff_one (by simpa using hB) hG).1 t
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hB1 : ContDiff ℝ 1 B := hB.of_le (by exact_mod_cast Nat.le_add_left 1 n)
      obtain ⟨hG1, hG1d⟩ := flow_contDiff_one hB1 hG
      have hBn : ContDiff ℝ n (fderiv ℝ B) := by
        have := (contDiff_succ_iff_fderiv (n := (n : WithTop ℕ∞))).mp (by simpa [Nat.cast_add] using hB)
        exact this.2.2
      let W₁ := W × (W →L[ℝ] W)
      let B₁ : W₁ → W₁ := fun p => (B p.1, (fderiv ℝ B p.1).comp p.2)
      let G₁ : ℝ → W₁ → W₁ := fun s p => (G s p.1, (fderiv ℝ (G s) p.1).comp p.2)
      have hB₁ : ContDiff ℝ n B₁ := by
        have hB_n : ContDiff ℝ n (fun p : W₁ => B p.1) :=
          (hB.of_le (by exact_mod_cast Nat.le_succ n)).comp contDiff_fst
        have hfB_n : ContDiff ℝ n (fun p : W₁ => fderiv ℝ B p.1) :=
          hBn.comp contDiff_fst
        exact hB_n.prodMk (hfB_n.clm_comp contDiff_snd)
      have hG₁ : IsFlow W₁ B₁ G₁ := by
        refine ⟨?_, ?_, ?_⟩
        · intro p
          apply Prod.ext
          · exact hG.zero p.1
          · have hG0 : G 0 = id := funext hG.zero
            have hid : fderiv ℝ (G 0) p.1 = ContinuousLinearMap.id ℝ W := by
              rw [hG0]
              exact (hasFDerivAt_id p.1).fderiv
            simp [G₁, hid]
        · intro s₁ s₂ p
          apply Prod.ext
          · exact hG.add s₁ s₂ p.1
          · have hs1_diff : DifferentiableAt ℝ (G s₁) (G s₂ p.1) :=
              ((hG1 s₁).differentiable one_ne_zero) _
            have hs2_diff : DifferentiableAt ℝ (G s₂) p.1 :=
              ((hG1 s₂).differentiable one_ne_zero) _
            have hfun : G (s₁ + s₂) = G s₁ ∘ G s₂ := funext (hG.add s₁ s₂)
            simp only [G₁, hfun, fderiv_comp p.1 hs1_diff hs2_diff, ContinuousLinearMap.comp_assoc]
        · intro p s
          apply HasDerivAt.prodMk
          · exact hG.deriv p.1 s
          · have hd := (hG1d p.1 s).clm_comp (hasDerivAt_const s p.2)
            simpa [B₁, G₁, ContinuousLinearMap.comp_assoc] using hd
      have hG₁_cd := ih hn1 W₁ B₁ G₁ hB₁ hG₁ t
      have hfG_cd : ContDiff ℝ n (fderiv ℝ (G t)) := by
        have hcomp : fderiv ℝ (G t) = fun w => (G₁ t (w, ContinuousLinearMap.id ℝ W)).2 := by
          ext w x
          simp [G₁]
        rw [hcomp]
        exact contDiff_snd.comp (hG₁_cd.comp (contDiff_id.prodMk contDiff_const))
      have hGt_diff : Differentiable ℝ (G t) := (hG1 t).differentiable one_ne_zero
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast]
      exact contDiff_succ_iff_fderiv.mpr ⟨hGt_diff, fun h => by simp at h, hfG_cd⟩

lemma rise_add_time {a : ℝ} {u : ℝ → ℝ} (hu : Continuous u) (s t x : ℝ) :
    rise a u (s + t) x = rise a u t x + rise a u s (x + a * t) := by
  unfold rise
  have hint1 : IntervalIntegrable (fun τ => u (x + a * τ)) MeasureTheory.volume 0 t :=
    (hu.comp (by fun_prop)).intervalIntegrable 0 t
  have hint2 : IntervalIntegrable (fun τ => u (x + a * τ)) MeasureTheory.volume t (s + t) :=
    (hu.comp (by fun_prop)).intervalIntegrable t (s + t)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  congr 1
  have hshift := (intervalIntegral.integral_comp_add_right (fun τ => u (x + a * τ)) t (a := 0) (b := s)).symm
  simp only [zero_add] at hshift
  rw [hshift]
  congr 1
  ext τ
  ring_nf

lemma iteratedDeriv_cos_mul {c n φ : ℝ} (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun y => c * Real.cos (n * y - φ)) x =
      c * n ^ j * Real.cos (n * x - φ + (j : ℝ) * (π / 2)) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv j (fun y => c * Real.cos (n * y - φ)) =
        fun y => c * n ^ j * Real.cos (n * y - φ + (j : ℝ) * (π / 2)) := funext ih
    rw [hfun]
    have hd : HasDerivAt (fun y => c * n ^ j * Real.cos (n * y - φ + (j : ℝ) * (π / 2)))
        (c * n ^ j * (-Real.sin (n * x - φ + (j : ℝ) * (π / 2)) * n)) x := by
      have harg : HasDerivAt (fun y => n * y - φ + (j : ℝ) * (π / 2)) n x := by
        simpa using (((hasDerivAt_id x).const_mul n).sub_const φ).add_const ((j : ℝ) * (π / 2))
      exact (Real.hasDerivAt_cos _ |>.comp x harg).const_mul _
    rw [hd.deriv]
    have hcos : Real.cos (n * x - φ + ((j + 1 : ℕ) : ℝ) * (π / 2)) =
        -Real.sin (n * x - φ + (j : ℝ) * (π / 2)) := by
      have heq : n * x - φ + ((j + 1 : ℕ) : ℝ) * (π / 2) =
          (n * x - φ + (j : ℝ) * (π / 2)) + π / 2 := by
        push_cast
        ring
      rw [heq, Real.cos_add_pi_div_two]
    rw [hcos, pow_succ]
    ring

lemma integral_cos_two_pi (c : ℝ) :
    ∫ s in (0 : ℝ)..1, Real.cos (c + 2 * π * s) = 0 := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => Real.sin (c + 2 * π * t) / (2 * π)) (Real.cos (c + 2 * π * s)) s := by
    intro s _
    have harg : HasDerivAt (fun t => c + 2 * π * t) (2 * π) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * π)).const_add c
    have hsin := (Real.hasDerivAt_sin (c + 2 * π * s)).comp s harg
    have hdiv := hsin.div_const (2 * π)
    rwa [mul_div_cancel_right₀ _ (by positivity)] at hdiv
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cos.comp (by fun_prop)).intervalIntegrable 0 1)]
  have h1 : c + 2 * π * 1 = c + 2 * π := by ring
  have h0 : c + 2 * π * 0 = c := by ring
  rw [h1, h0, Real.sin_add_two_pi, sub_self]

lemma observe_zero_fun (k : ℕ) (a : ℝ) : observe k a 0 = 0 := by
  unfold observe rise
  have h0 : (fun x : ℝ => ∫ s in (0 : ℝ)..1, (0 : ℝ → ℝ) (x + a * s)) = fun _ => 0 := by
    ext x
    simp
  rw [h0]
  simp

lemma exists_jump (k : ℕ) (hk : 1 ≤ k) :
    ∀ r > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ a ∈ Ioo (0 : ℝ) δ, ∃ u,
      Small k r a u ∧ |observe k a u - observe k 0 u| ≥ r := by
  intro r hr δ hδ
  have hm_pos : 0 < min δ r := lt_min hδ hr
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * π / min δ r)
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by
    have : 0 < 2 * π / min δ r := div_pos (by positivity) hm_pos
    exact this.trans hn
  have hn_pos : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hn_pos_real
  let a : ℝ := 2 * π / (n : ℝ)
  have ha_pos : 0 < a := div_pos (by positivity) hn_pos_real
  have ha_lt_min : a < min δ r := by
    rw [div_lt_iff₀ hn_pos_real]
    have := mul_lt_mul_of_pos_right hn hm_pos
    rw [div_mul_cancel₀ _ (ne_of_gt hm_pos)] at this
    linarith
  have ha_lt_δ : a < δ := lt_of_lt_of_le ha_lt_min (min_le_left _ _)
  have ha_le_r : a ≤ r := le_of_lt (lt_of_lt_of_le ha_lt_min (min_le_right _ _))
  let φ : ℝ := (k : ℝ) * (π / 2)
  let c : ℝ := r / (n : ℝ) ^ k
  let u : ℝ → ℝ := fun x => c * Real.cos ((n : ℝ) * x - φ)
  refine ⟨a, ⟨ha_pos, ha_lt_δ⟩, u, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [abs_of_pos ha_pos]
      exact ha_le_r
    · intro x
      dsimp only [u]
      have harg : (n : ℝ) * (x + 2 * π) - φ = ((n : ℝ) * x - φ) + (n : ℝ) * (2 * π) := by ring
      rw [harg, Real.cos_add_nat_mul_two_pi]
    · exact contDiff_const.mul (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
    · intro j hj x
      rw [iteratedDeriv_cos_mul j x, abs_mul, abs_mul]
      have hc_nn : 0 ≤ c := by positivity
      have hnj_le : (n : ℝ) ^ j ≤ (n : ℝ) ^ k := by
        gcongr
        exact_mod_cast hn_pos
      have hcn : |c| * |(n : ℝ) ^ j| ≤ r := by
        rw [abs_of_nonneg hc_nn, abs_of_nonneg (pow_nonneg (le_of_lt hn_pos_real) _)]
        calc (r / (n : ℝ) ^ k) * (n : ℝ) ^ j
          _ ≤ (r / (n : ℝ) ^ k) * (n : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left hnj_le (by positivity)
          _ = r := div_mul_cancel₀ r (pow_ne_zero k (ne_of_gt hn_pos_real))
      calc |c| * |(n : ℝ) ^ j| * |Real.cos ((n : ℝ) * x - φ + (j : ℝ) * (π / 2))|
        _ ≤ r * 1 := mul_le_mul hcn (Real.abs_cos_le_one _) (abs_nonneg _) (le_of_lt hr)
        _ = r := mul_one r
  · have h_obs_a : observe k a u = 0 := by
      unfold observe rise
      have hzero : (fun x : ℝ => ∫ s in (0 : ℝ)..1, u (x + a * s)) = fun _ => 0 := by
        ext x
        have harg : ∀ s : ℝ, (n : ℝ) * (x + a * s) - φ = ((n : ℝ) * x - φ) + 2 * π * s := by
          intro s
          have hna : (n : ℝ) * a = 2 * π := mul_div_cancel₀ _ (ne_of_gt hn_pos_real)
          calc (n : ℝ) * (x + a * s) - φ
            _ = (n : ℝ) * x - φ + ((n : ℝ) * a) * s := by ring
            _ = (n : ℝ) * x - φ + 2 * π * s := by rw [hna]
        simp only [u, harg, intervalIntegral.integral_const_mul, integral_cos_two_pi, mul_zero]
      rw [hzero]
      simp
    have h_obs_0 : observe k 0 u = r := by
      unfold observe rise
      have hid : (fun x : ℝ => ∫ s in (0 : ℝ)..1, u (x + 0 * s)) = u := by
        ext x
        simp
      rw [hid, iteratedDeriv_cos_mul k 0]
      have heq : (n : ℝ) * 0 - φ + (k : ℝ) * (π / 2) = 0 := by simp [φ]
      rw [heq, Real.cos_zero, mul_one]
      dsimp only [c]
      exact div_mul_cancel₀ r (pow_ne_zero k (ne_of_gt hn_pos_real))
    rw [h_obs_a, h_obs_0, zero_sub, abs_neg, abs_of_pos hr]

end OMA.P_mo_381910

open OMA.P_mo_381910
open Set Real Metric Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_381910.main := by
  intro k hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V E _ _ _ _ _ _ b g hb hg t
    have hflow := isFlow_of_flow hg
    have hB : ContDiff ℝ k (fun z : V × E => ((0 : V), b z)) :=
      contDiff_const.prodMk hb
    have hG_cd : ContDiff ℝ k (fun z : V × E => (z.1, g t z)) :=
      flow_contDiff_nat k hk (V × E) (fun z => ((0 : V), b z)) (fun t z => (z.1, g t z)) hB hflow t
    have hg_cd : ContDiff ℝ k (g t) := contDiff_snd.comp hG_cd
    refine ⟨hg_cd, ?_⟩
    intro K hK p ε hε
    have hstep : ∀ j ≤ k, ∃ δ : ℝ, 0 < δ ∧
        ∀ q : V, ‖q - p‖ < δ → ∀ x ∈ K,
          ‖iteratedFDeriv ℝ j (fun y => g t (q, y)) x -
            iteratedFDeriv ℝ j (fun y => g t (p, y)) x‖ < ε := by
      intro j hj
      have hj_le : (j : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hj
      have hcont : Continuous (iteratedFDeriv ℝ j (g t)) :=
        hg_cd.continuous_iteratedFDeriv hj_le
      have hcomp_eq : ∀ q : V, ∀ x : E,
          iteratedFDeriv ℝ j (fun y => g t (q, y)) x =
            (iteratedFDeriv ℝ j (g t) (q, x)).compContinuousLinearMap
              (fun _ => ContinuousLinearMap.inr ℝ V E) := by
        intro q x
        have hfun : (fun y : E => g t (q, y)) =
            (fun z : V × E => g t ((q, 0) + z)) ∘ (ContinuousLinearMap.inr ℝ V E) := by
          ext y
          simp
        have hadd_cd : ContDiff ℝ k (fun z : V × E => g t ((q, 0) + z)) :=
          hg_cd.comp (contDiff_const.add contDiff_id)
        rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_right _ hadd_cd x hj_le,
          iteratedFDeriv_comp_add_left]
        simp
      by_cases hK_ne : K.Nonempty
      · have hloc : ∀ x : E, ∃ δx : ℝ, 0 < δx ∧
            ∀ z ∈ ball (p, x) (2 * δx),
              ‖iteratedFDeriv ℝ j (g t) z - iteratedFDeriv ℝ j (g t) (p, x)‖ < ε / 2 := by
          intro x
          have h0 : ‖iteratedFDeriv ℝ j (g t) (p, x) - iteratedFDeriv ℝ j (g t) (p, x)‖ < ε / 2 := by
            simpa using half_pos hε
          have hnhd : ∀ᶠ z in 𝓝 (p, x),
              ‖iteratedFDeriv ℝ j (g t) z - iteratedFDeriv ℝ j (g t) (p, x)‖ < ε / 2 :=
            ((hcont.sub continuous_const).norm.tendsto (p, x)).eventually (gt_mem_nhds h0)
          rcases Metric.mem_nhds_iff.mp hnhd with ⟨δ', hδ'0, hδ'⟩
          refine ⟨δ' / 2, half_pos hδ'0, fun z hz => hδ' (by rw [mem_ball] at hz ⊢; linarith)⟩
        choose δx hδx0 hδx using hloc
        have hcov : K ⊆ ⋃ x ∈ K, ball x (δx x) := by
          intro x hx
          exact mem_biUnion hx (mem_ball_self (hδx0 x))
        rcases hK.elim_finite_subcover_image (fun _ _ => isOpen_ball) hcov with
          ⟨s, _, hs_fin, hs_cov⟩
        have hs_ne : s.Nonempty := by
          rcases hK_ne with ⟨x, hx⟩
          rcases mem_iUnion₂.mp (hs_cov hx) with ⟨y, hy, _⟩
          exact ⟨y, hy⟩
        let sf : Finset E := hs_fin.toFinset
        have hsf_ne : sf.Nonempty := by
          rcases hs_ne with ⟨y, hy⟩
          exact ⟨y, hs_fin.mem_toFinset.mpr hy⟩
        have hδ_pos : 0 < sf.inf' hsf_ne δx := by
          rw [Finset.lt_inf'_iff]
          intro y _
          exact hδx0 y
        refine ⟨sf.inf' hsf_ne δx, hδ_pos, ?_⟩
        intro q hq x hx
        rcases mem_iUnion₂.mp (hs_cov hx) with ⟨y, hy, hxy⟩
        have hysf : y ∈ sf := hs_fin.mem_toFinset.mpr hy
        have hδ_le : sf.inf' hsf_ne δx ≤ δx y := Finset.inf'_le δx hysf
        have hqx_ball : (q, x) ∈ ball (p, y) (2 * δx y) := by
          rw [mem_ball, Prod.dist_eq, max_lt_iff]
          rw [mem_ball] at hxy
          rw [← dist_eq_norm] at hq
          exact ⟨by linarith [hδx0 y], by linarith [hδx0 y]⟩
        have hpx_ball : (p, x) ∈ ball (p, y) (2 * δx y) := by
          rw [mem_ball, Prod.dist_eq, dist_self, max_lt_iff]
          rw [mem_ball] at hxy
          exact ⟨by linarith [hδx0 y], by linarith [hδx0 y]⟩
        have hdiff_norm :
            ‖iteratedFDeriv ℝ j (g t) (q, x) - iteratedFDeriv ℝ j (g t) (p, x)‖ < ε := by
          calc ‖iteratedFDeriv ℝ j (g t) (q, x) - iteratedFDeriv ℝ j (g t) (p, x)‖
            _ ≤ ‖iteratedFDeriv ℝ j (g t) (q, x) - iteratedFDeriv ℝ j (g t) (p, y)‖ +
                ‖iteratedFDeriv ℝ j (g t) (p, y) - iteratedFDeriv ℝ j (g t) (p, x)‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ = ‖iteratedFDeriv ℝ j (g t) (q, x) - iteratedFDeriv ℝ j (g t) (p, y)‖ +
                ‖iteratedFDeriv ℝ j (g t) (p, x) - iteratedFDeriv ℝ j (g t) (p, y)‖ := by
              rw [norm_sub_rev (iteratedFDeriv ℝ j (g t) (p, y))]
            _ < ε / 2 + ε / 2 := add_lt_add (hδx y (q, x) hqx_ball) (hδx y (p, x) hpx_ball)
            _ = ε := add_halves ε
        have hsub_eq :
            (iteratedFDeriv ℝ j (g t) (q, x)).compContinuousLinearMap
                (fun _ => ContinuousLinearMap.inr ℝ V E) -
              (iteratedFDeriv ℝ j (g t) (p, x)).compContinuousLinearMap
                (fun _ => ContinuousLinearMap.inr ℝ V E) =
            (iteratedFDeriv ℝ j (g t) (q, x) - iteratedFDeriv ℝ j (g t) (p, x)).compContinuousLinearMap
              (fun _ => ContinuousLinearMap.inr ℝ V E) := by
          ext m
          simp
        rw [hcomp_eq q x, hcomp_eq p x, hsub_eq]
        have hclm := (ContinuousMultilinearMap.norm_compContinuousLinearMap_le
          (iteratedFDeriv ℝ j (g t) (q, x) - iteratedFDeriv ℝ j (g t) (p, x))
          (fun _ : Fin j => ContinuousLinearMap.inr ℝ V E))
        have hprod_le : (∏ _i : Fin j, ‖ContinuousLinearMap.inr ℝ V E‖) ≤ 1 := by
          apply Finset.prod_le_one
          · intro _ _; exact norm_nonneg _
          · intro _ _; exact ContinuousLinearMap.norm_inr_le_one ℝ V E
        calc ‖(iteratedFDeriv ℝ j (g t) (q, x) - iteratedFDeriv ℝ j (g t) (p, x)).compContinuousLinearMap
              (fun _ => ContinuousLinearMap.inr ℝ V E)‖
          _ ≤ ‖iteratedFDeriv ℝ j (g t) (q, x) - iteratedFDeriv ℝ j (g t) (p, x)‖ *
              ∏ _i : Fin j, ‖ContinuousLinearMap.inr ℝ V E‖ := hclm
          _ ≤ ‖iteratedFDeriv ℝ j (g t) (q, x) - iteratedFDeriv ℝ j (g t) (p, x)‖ * 1 :=
            mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
          _ = ‖iteratedFDeriv ℝ j (g t) (q, x) - iteratedFDeriv ℝ j (g t) (p, x)‖ := mul_one _
          _ < ε := hdiff_norm
      · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
        subst hK_ne
        exact ⟨1, zero_lt_one, fun _ _ _ hx => hx.elim⟩
    choose δj hδj0 hδj using hstep
    let finK : Finset ℕ := Finset.Icc 0 k
    have hfinK_ne : finK.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le k⟩⟩
    have hδ_pos : 0 < finK.inf' hfinK_ne (fun j => if hj : j ≤ k then δj j hj else 1) := by
      rw [Finset.lt_inf'_iff]
      intro j hj
      have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
      simp only [dif_pos hjk]
      exact hδj0 j hjk
    refine ⟨finK.inf' hfinK_ne (fun j => if hj : j ≤ k then δj j hj else 1), hδ_pos, ?_⟩
    intro q hq j hj x hx
    have hq_lt : ‖q - p‖ < δj j hj := by
      have hjmem : j ∈ finK := Finset.mem_Icc.mpr ⟨Nat.zero_le j, hj⟩
      have hle : finK.inf' hfinK_ne (fun i => if hi : i ≤ k then δj i hi else 1) ≤ δj j hj := by
        calc finK.inf' hfinK_ne (fun i => if hi : i ≤ k then δj i hi else 1)
          _ ≤ if hj' : j ≤ k then δj j hj' else 1 := Finset.inf'_le _ hjmem
          _ = δj j hj := dif_pos hj
      exact lt_of_lt_of_le hq hle
    exact hδj j hj q hq_lt x hx
  · intro a u hu hper
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro z
      ext <;> simp [rise]
    · intro t s z
      ext
      · dsimp only
        ring
      · dsimp only
        rw [rise_add_time hu s t z.2.1]
        ring
    · intro z t
      apply HasDerivAt.prodMk
      · simpa using ((hasDerivAt_id t).const_mul a).const_add z.2.1
      · have hcont : Continuous (fun s => u (z.2.1 + a * s)) :=
          hu.comp (continuous_const.add (continuous_const.mul continuous_id))
        have hint : IntervalIntegrable (fun s => u (z.2.1 + a * s)) MeasureTheory.volume 0 t :=
          hcont.intervalIntegrable 0 t
        have hm : StronglyMeasurableAtFilter (fun s => u (z.2.1 + a * s)) (𝓝 t) MeasureTheory.volume :=
          hcont.stronglyMeasurable.stronglyMeasurableAtFilter
        have hc : ContinuousAt (fun s => u (z.2.1 + a * s)) t :=
          hcont.continuousAt
        have hderiv := intervalIntegral.integral_hasDerivAt_right hint hm hc
        simpa [rise] using hderiv.const_add z.2.2
    · intro t x
      unfold rise
      congr 1
      ext s
      have heq : x + 2 * π + a * s = (x + a * s) + 2 * π := by ring
      rw [heq, hper]
  · exact exists_jump k hk
  · rintro ⟨L, hLadd, hL⟩
    rcases hL (1 / 8) (by norm_num) with ⟨δ, hδ, hLbound⟩
    let r : ℝ := min (δ / 2) 1
    have hr_pos : 0 < r := lt_min (half_pos hδ) zero_lt_one
    have hr_lt : r < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    rcases exists_jump k hk r hr_pos δ hδ with ⟨a, _, u, hSmall, hjump⟩
    have hSmall_0u : Small k r 0 u := by
      refine ⟨?_, hSmall.2.1, hSmall.2.2.1, hSmall.2.2.2⟩
      simpa using le_of_lt hr_pos
    have hSmall_a0 : Small k r a 0 := by
      refine ⟨hSmall.1, ?_, contDiff_const, ?_⟩
      · intro x; rfl
      · intro j _ x
        simp only [iteratedDeriv_const_zero, abs_zero]
        exact le_of_lt hr_pos
    have hSmall_00 : Small k r 0 0 := by
      refine ⟨?_, ?_, contDiff_const, ?_⟩
      · simpa using le_of_lt hr_pos
      · intro x; rfl
      · intro j _ x
        simp only [iteratedDeriv_const_zero, abs_zero]
        exact le_of_lt hr_pos
    have h1 := hLbound r ⟨hr_pos, hr_lt⟩ a u hSmall
    have h2 := hLbound r ⟨hr_pos, hr_lt⟩ 0 u hSmall_0u
    have h3 := hLbound r ⟨hr_pos, hr_lt⟩ a 0 hSmall_a0
    have hL00 : L 0 0 = 0 := by linarith [hLadd 0 0]
    have hid : observe k a u - observe k 0 u =
        (observe k a u - L a u) - (observe k 0 u - L 0 u) -
        (observe k a 0 - L a 0) := by
      rw [observe_zero_fun k a, hLadd a u, hLadd 0 u, hLadd a 0, hL00]
      ring
    have hle : |observe k a u - observe k 0 u| ≤ 3 / 8 * r := by
      rw [hid]
      have htri2 := abs_sub
        ((observe k a u - L a u) - (observe k 0 u - L 0 u))
        (observe k a 0 - L a 0)
      have htri3 := abs_sub (observe k a u - L a u) (observe k 0 u - L 0 u)
      linarith
    linarith
