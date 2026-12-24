import OMAReductions.R_wpc_sausage_conjecture_R2
import Mathlib

open MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

namespace OMA.CapsuleVolume

private lemma exists_linearIsometryEquiv_map_eq {m : ℕ}
    (a b : EuclideanSpace ℝ (Fin (m + 1))) (h : ‖a‖ = ‖b‖) :
    ∃ U : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)), U a = b := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))) := Submodule.span ℝ {a - b}
  let R := K.reflection
  let U := R.trans (LinearIsometryEquiv.neg ℝ)
  refine ⟨U, ?_⟩
  have h1 : R (a - b) = a - b :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.subset_span rfl)
  have horth : a + b ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [inner_smul_left, RCLike.conj_to_real, inner_sub_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm b a, h]
    ring
  have h2 : R (a + b) = -(a + b) := by
    exact Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg horth
  have hsum : (2 : ℝ) • R a = (2 : ℝ) • (-b) := by
    calc (2 : ℝ) • R a = R ((2 : ℝ) • a) := (R.map_smul (2 : ℝ) a).symm
      _ = R ((a + b) + (a - b)) := by congr 1; module
      _ = R (a + b) + R (a - b) := R.map_add _ _
      _ = -(a + b) + (a - b) := by rw [h1, h2]
      _ = (2 : ℝ) • (-b) := by module
  have hRa : R a = -b := smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) hsum
  change -(R a) = b
  rw [hRa, neg_neg]

private lemma axis_capsule_eq {m : ℕ} {L : ℝ} (hL : 0 ≤ L) :
    let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
    convexHull ℝ (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ∪ closedBall (L • e₀) 1) =
      {z | ∃ t ∈ Icc (0 : ℝ) L, ‖z - t • e₀‖ ≤ 1} := by
  intro e₀
  apply Subset.antisymm
  · apply convexHull_min
    · apply union_subset
      · intro z hz
        refine ⟨0, ⟨le_rfl, hL⟩, ?_⟩
        simpa [mem_closedBall, dist_eq_norm] using hz
      · intro z hz
        refine ⟨L, ⟨hL, le_rfl⟩, ?_⟩
        simpa [mem_closedBall, dist_eq_norm] using hz
    · intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      rcases hz₁ with ⟨t₁, ht₁, h₁⟩
      rcases hz₂ with ⟨t₂, ht₂, h₂⟩
      refine ⟨a * t₁ + b * t₂, ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht₁.2, ht₂.2]⟩, ?_⟩
      have hdecomp :
          a • z₁ + b • z₂ - (a * t₁ + b * t₂) • e₀ =
            a • (z₁ - t₁ • e₀) + b • (z₂ - t₂ • e₀) := by
        rw [add_smul, mul_smul, mul_smul, smul_sub, smul_sub]
        abel
      rw [hdecomp]
      calc ‖a • (z₁ - t₁ • e₀) + b • (z₂ - t₂ • e₀)‖
          ≤ ‖a • (z₁ - t₁ • e₀)‖ + ‖b • (z₂ - t₂ • e₀)‖ := norm_add_le _ _
        _ = a * ‖z₁ - t₁ • e₀‖ + b * ‖z₂ - t₂ • e₀‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := by gcongr
        _ = 1 := by linarith
  · rintro z ⟨t, ht, hz⟩
    let A := closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ∪ closedBall (L • e₀) 1
    let u := z - t • e₀
    have hu : ‖u‖ ≤ 1 := hz
    rcases hL.eq_or_lt with rfl | hLpos
    · have ht0 : t = 0 := le_antisymm ht.2 ht.1
      have hzu : z = u := by simp [u, ht0]
      rw [hzu]
      exact subset_convexHull ℝ A (Or.inl (by simpa [mem_closedBall, dist_eq_norm] using hu))
    · let s := t / L
      have hs0 : 0 ≤ s := div_nonneg ht.1 hLpos.le
      have hs1 : s ≤ 1 := (div_le_one hLpos).mpr ht.2
      have hsL : s * L = t := div_mul_cancel₀ t hLpos.ne'
      have ha : u ∈ convexHull ℝ A :=
        subset_convexHull ℝ A (Or.inl (by simpa [mem_closedBall, dist_eq_norm] using hu))
      have hb : L • e₀ + u ∈ convexHull ℝ A :=
        subset_convexHull ℝ A (Or.inr (by simpa [mem_closedBall, dist_eq_norm] using hu))
      have hc := convex_convexHull ℝ A ha hb (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)
      have heq : (1 - s) • u + s • (L • e₀ + u) = z := by
        rw [smul_add, sub_smul, one_smul, smul_smul, hsL]
        simp [u]
      rwa [heq] at hc

private lemma volume_axis_capsule {m : ℕ} {L : ℝ} (hL : 0 ≤ L) :
    let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
    volume {z : EuclideanSpace ℝ (Fin (m + 1)) | ∃ t ∈ Icc (0 : ℝ) L, ‖z - t • e₀‖ ≤ 1} =
      volume (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) +
        ENNReal.ofReal L * volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) := by
  intro e₀
  let ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin m) :=
    Prod.map id (WithLp.toLp 2) ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0) ∘ WithLp.ofLp
  have hψ : MeasurePreserving ψ volume volume :=
    (((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin m))).comp
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0)).comp
      (PiLp.volume_preserving_ofLp (Fin (m + 1)))
  have hnorm_sq : ∀ (z : EuclideanSpace ℝ (Fin (m + 1))) (t : ℝ),
      ‖z - t • e₀‖ ^ 2 = ((ψ z).1 - t) ^ 2 + ‖(ψ z).2‖ ^ 2 := by
    intro z t
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    congr 1
    · simp [ψ, e₀, Real.norm_eq_abs, sq_abs]
    · apply Finset.sum_congr rfl
      intro j _
      have hne : j.succ ≠ (0 : Fin (m + 1)) := Fin.succ_ne_zero j
      simp [ψ, e₀, hne, Fin.tail]
  have hle_iff : ∀ (z : EuclideanSpace ℝ (Fin (m + 1))) (t : ℝ),
      ‖z - t • e₀‖ ≤ 1 ↔ ((ψ z).1 - t) ^ 2 + ‖(ψ z).2‖ ^ 2 ≤ 1 := by
    intro z t
    rw [← hnorm_sq z t]
    constructor
    · intro h; nlinarith [norm_nonneg (z - t • e₀)]
    · intro h; nlinarith [norm_nonneg (z - t • e₀)]
  let A₁ : Set (ℝ × EuclideanSpace ℝ (Fin m)) := {p | p.1 < 0 ∧ p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ 1}
  let A₂ : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
    Icc (0 : ℝ) L ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1
  let A₃ : Set (ℝ × EuclideanSpace ℝ (Fin m)) := {p | L < p.1 ∧ (p.1 - L) ^ 2 + ‖p.2‖ ^ 2 ≤ 1}
  let A₃' : Set (ℝ × EuclideanSpace ℝ (Fin m)) := {p | 0 < p.1 ∧ p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ 1}
  let B : Set (ℝ × EuclideanSpace ℝ (Fin m)) := {p | p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ 1}
  have hmeas_sq : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin m) => p.1 ^ 2 + ‖p.2‖ ^ 2) :=
    (continuous_fst.pow 2 |>.add (continuous_snd.norm.pow 2)).measurable
  have hmeas_sqL : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin m) => (p.1 - L) ^ 2 + ‖p.2‖ ^ 2) :=
    (((continuous_fst.sub continuous_const).pow 2).add (continuous_snd.norm.pow 2)).measurable
  have hA₁m : MeasurableSet A₁ :=
    (measurableSet_lt measurable_fst measurable_const).inter (hmeas_sq measurableSet_Iic)
  have hA₂m : MeasurableSet A₂ := measurableSet_Icc.prod measurableSet_closedBall
  have hA₃m : MeasurableSet A₃ :=
    (measurableSet_lt measurable_const measurable_fst).inter (hmeas_sqL measurableSet_Iic)
  have hA₃'m : MeasurableSet A₃' :=
    (measurableSet_lt measurable_const measurable_fst).inter (hmeas_sq measurableSet_Iic)
  have hBm : MeasurableSet B := hmeas_sq measurableSet_Iic
  have hC_eq : {z : EuclideanSpace ℝ (Fin (m + 1)) | ∃ t ∈ Icc (0 : ℝ) L, ‖z - t • e₀‖ ≤ 1} =
      ψ ⁻¹' (A₁ ∪ A₂ ∪ A₃) := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, mem_union, A₁, A₂, A₃, mem_prod, mem_Icc, mem_closedBall,
      dist_zero_right, hle_iff]
    constructor
    · rintro ⟨t, ⟨ht0, htL⟩, hle⟩
      by_cases h1 : (ψ z).1 < 0
      · exact Or.inl (Or.inl ⟨h1, by nlinarith⟩)
      · by_cases h2 : (ψ z).1 ≤ L
        · refine Or.inl (Or.inr ⟨⟨not_lt.mp h1, h2⟩, ?_⟩)
          nlinarith [norm_nonneg (ψ z).2, sq_nonneg ((ψ z).1 - t)]
        · exact Or.inr ⟨not_le.mp h2, by nlinarith⟩
    · rintro ((⟨_, hle⟩ | ⟨⟨h0, h1⟩, hle⟩) | ⟨_, hle⟩)
      · exact ⟨0, ⟨le_rfl, hL⟩, by simpa using hle⟩
      · exact ⟨(ψ z).1, ⟨h0, h1⟩, by nlinarith [norm_nonneg (ψ z).2]⟩
      · exact ⟨L, ⟨hL, le_rfl⟩, hle⟩
  have hB_eq : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 = ψ ⁻¹' B := by
    ext z
    have h0 := hle_iff z 0
    simpa [mem_closedBall, dist_eq_norm, B] using h0
  have hd12 : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun p hp1 hp2 => not_lt.mpr hp2.1.1 hp1.1
  have hd13 : Disjoint A₁ A₃ := Set.disjoint_left.mpr fun p hp1 hp3 => by linarith [hp1.1, hp3.1]
  have hd23 : Disjoint A₂ A₃ := Set.disjoint_left.mpr fun p hp2 hp3 => not_lt.mpr hp2.1.2 hp3.1
  have hd13' : Disjoint A₁ A₃' := Set.disjoint_left.mpr fun p hp1 hp3 => by linarith [hp1.1, hp3.1]
  have hvol_A₃ : volume A₃ = volume A₃' := by
    let φ : ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin m) := Prod.map (· + L) id
    have hφ : MeasurePreserving φ volume volume :=
      (measurePreserving_add_right volume L).prod (MeasurePreserving.id volume)
    have hpre : A₃' = φ ⁻¹' A₃ := by
      ext ⟨u, w⟩
      simp [φ, A₃, A₃']
    rw [hpre, hφ.measure_preimage hA₃m.nullMeasurableSet]
  have hvol_B : volume B = volume A₁ + volume A₃' := by
    let S₀ : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
      {0} ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1
    have hS₀ : volume S₀ = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hsub1 : A₁ ∪ A₃' ⊆ B := by
      rintro p (hp | hp)
      · exact hp.2
      · exact hp.2
    have hsub2 : B ⊆ (A₁ ∪ A₃') ∪ S₀ := by
      rintro ⟨u, w⟩ huw
      rcases lt_trichotomy u 0 with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨hlt, huw⟩)
      · refine Or.inr ⟨rfl, ?_⟩
        rw [mem_closedBall, dist_zero_right]
        have : ‖w‖ ^ 2 ≤ 1 := by simpa [B] using huw
        nlinarith [norm_nonneg w]
      · exact Or.inl (Or.inr ⟨hgt, huw⟩)
    have hle1 : volume (A₁ ∪ A₃') ≤ volume B := measure_mono hsub1
    have hle2 : volume B ≤ volume (A₁ ∪ A₃') := by
      calc volume B ≤ volume ((A₁ ∪ A₃') ∪ S₀) := measure_mono hsub2
        _ ≤ volume (A₁ ∪ A₃') + volume S₀ := measure_union_le _ _
        _ = volume (A₁ ∪ A₃') := by rw [hS₀, add_zero]
    rw [le_antisymm hle2 hle1, measure_union hd13' hA₃'m]
  have hvol_A₂ : volume A₂ =
      ENNReal.ofReal L * volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero]
  rw [hC_eq, hψ.measure_preimage ((hA₁m.union hA₂m).union hA₃m).nullMeasurableSet,
    hB_eq, hψ.measure_preimage hBm.nullMeasurableSet,
    measure_union (hd13.union_left hd23) hA₃m, measure_union hd12 hA₂m,
    hvol_A₃, hvol_A₂, hvol_B]
  abel

end OMA.CapsuleVolume

theorem OMA.solution : OMA.R_wpc_sausage_conjecture_R2.H1 := by
  intro n hn x y
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  change volume (convexHull ℝ (closedBall x 1 ∪ closedBall y 1)) =
    volume (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) +
      ENNReal.ofReal (dist x y) * volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)
  let v : EuclideanSpace ℝ (Fin (m + 1)) := y - x
  let L : ℝ := ‖v‖
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
  have hdist : dist x y = L := by
    rw [dist_comm, dist_eq_norm]
  have hL : 0 ≤ L := norm_nonneg v
  have hnorm_eq : ‖v‖ = ‖L • e₀‖ := by
    rw [norm_smul, Real.norm_of_nonneg hL, PiLp.norm_single 2 (fun _ : Fin (m + 1) => ℝ),
      norm_one, mul_one]
  obtain ⟨U, hU⟩ := OMA.CapsuleVolume.exists_linearIsometryEquiv_map_eq v (L • e₀) hnorm_eq
  let T := (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin (m + 1))) (-x)).toAffineMap
  have hT_img : T '' (closedBall x 1 ∪ closedBall y 1) = closedBall 0 1 ∪ closedBall v 1 := by
    ext z
    simp only [mem_image, mem_union, mem_closedBall, dist_eq_norm, T,
      AffineEquiv.coe_toAffineMap, AffineEquiv.constVAdd_apply, vadd_eq_add]
    constructor
    · rintro ⟨w, hw | hw, rfl⟩
      · left; simpa [sub_eq_add_neg, add_comm, add_left_comm] using hw
      · right
        have : -x + w - (y - x) = w - y := by abel
        rwa [this]
    · rintro (hz | hz)
      · refine ⟨x + z, Or.inl ?_, by simp⟩
        simpa [sub_zero] using hz
      · refine ⟨x + z, Or.inr ?_, by simp⟩
        have : x + z - y = z - (y - x) := by abel
        rwa [this]
  have hU_img :
      U.toLinearMap '' (closedBall 0 1 ∪ closedBall v 1) = closedBall 0 1 ∪ closedBall (L • e₀) 1 := by
    ext z
    simp only [mem_image, mem_union, mem_closedBall]
    constructor
    · rintro ⟨w, hw | hw, rfl⟩
      · left
        change dist (U w) 0 ≤ 1
        rwa [← map_zero U, U.dist_map]
      · right
        change dist (U w) (L • e₀) ≤ 1
        rwa [← hU, U.dist_map]
    · rintro (hz | hz)
      · refine ⟨U.symm z, Or.inl ?_, U.apply_symm_apply z⟩
        rwa [← U.dist_map, U.apply_symm_apply, map_zero]
      · refine ⟨U.symm z, Or.inr ?_, U.apply_symm_apply z⟩
        rwa [← U.dist_map, U.apply_symm_apply, hU]
  have hvol_T :
      volume (convexHull ℝ (closedBall x 1 ∪ closedBall y 1)) =
        volume (convexHull ℝ (closedBall 0 1 ∪ closedBall v 1)) := by
    rw [← hT_img, ← T.image_convexHull]
    change volume (convexHull ℝ (closedBall x 1 ∪ closedBall y 1)) =
      volume ((fun z => -x + z) '' convexHull ℝ (closedBall x 1 ∪ closedBall y 1))
    rw [image_add_left, measure_preimage_add]
  have hvol_U :
      volume (convexHull ℝ (closedBall 0 1 ∪ closedBall v 1)) =
        volume (convexHull ℝ (closedBall 0 1 ∪ closedBall (L • e₀) 1)) := by
    rw [← hU_img, ← U.toLinearMap.image_convexHull]
    have himg : (U.toLinearMap : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) ''
        convexHull ℝ (closedBall 0 1 ∪ closedBall v 1) =
        U.symm ⁻¹' convexHull ℝ (closedBall 0 1 ∪ closedBall v 1) :=
      U.toEquiv.image_eq_preimage_symm _
    rw [himg]
    exact (U.symm.measurePreserving.measure_preimage_emb U.symm.toHomeomorph.measurableEmbedding _).symm
  rw [hvol_T, hvol_U, hdist, OMA.CapsuleVolume.axis_capsule_eq hL,
    OMA.CapsuleVolume.volume_axis_capsule hL]
