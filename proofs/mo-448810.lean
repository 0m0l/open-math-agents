import OMAStatements.S_mo_448810

open OMA.S_mo_448810
open MeasureTheory Set Filter Topology
open scoped ENNReal Pointwise

namespace OMA.P_mo_448810

lemma exists_gamma (d : ℕ) (hd : 2 ≤ d) : ∃ γ : Γ d, (γ : G d) ≠ 1 := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  let T : Matrix.SpecialLinearGroup (Fin d) ℤ :=
    ⟨Matrix.transvection i j 1, Matrix.det_transvection_of_ne i j hij 1⟩
  refine ⟨⟨Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) T,
    MonoidHom.mem_range.2 ⟨T, rfl⟩⟩, fun h => ?_⟩
  have e1 : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) T).1 i j = ((T.1 i j : ℤ) : ℝ) := by
    rw [Matrix.SpecialLinearGroup.map_apply_coe]
    rfl
  have e2 : T.1 i j = 1 := by
    show (Matrix.transvection i j (1 : ℤ)) i j = 1
    simp [Matrix.transvection, hij]
  have e3 : (1 : G d).1 i j = 0 := by
    rw [Matrix.SpecialLinearGroup.coe_one]
    exact Matrix.one_apply_ne hij
  have h2 : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) T).1 i j = (1 : G d).1 i j :=
    congrArg (fun A : G d => A.1 i j) h
  rw [e1, e2, e3] at h2
  norm_num at h2

lemma one_null (d : ℕ) (hd : 2 ≤ d) (μ : Measure (G d)) [μ.IsHaarMeasure] :
    μ {(1 : G d)} = 0 := by
  by_contra h0
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  let φ : ℝ → G d := fun t =>
    ⟨Matrix.transvection i j t, Matrix.det_transvection_of_ne i j hij t⟩
  have hφc : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_matrix fun a b => ?_
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
    by_cases h : i = a ∧ j = b
    · simp only [if_pos h]; exact continuous_const.add continuous_id
    · simp only [if_neg h]; exact continuous_const.add continuous_const
  have hφij : ∀ t : ℝ, (φ t : Matrix (Fin d) (Fin d) ℝ) i j = t := by
    intro t
    show (Matrix.transvection i j t) i j = t
    simp [Matrix.transvection, hij]
  have hinj : Function.Injective φ := by
    intro s t h
    have h2 := congrArg (fun A : G d => (A : Matrix (Fin d) (Fin d) ℝ) i j) h
    rw [← hφij s, ← hφij t]
    exact h2
  have hK : IsCompact (φ '' Icc (0 : ℝ) 1) := isCompact_Icc.image hφc
  have hKinf : (φ '' Icc (0 : ℝ) 1).Infinite :=
    (Set.Icc_infinite (zero_lt_one' ℝ)).image hinj.injOn
  have htop : μ (φ '' Icc (0 : ℝ) 1) = ∞ :=
    hKinf.meas_eq_top ⟨μ {(1 : G d)}, h0, fun y _ => (Measure.haar_singleton μ y).ge⟩
  exact (hK.measure_lt_top (μ := μ)).ne htop

lemma exists_S (d : ℕ) (hd : 2 ≤ d) (μ : Measure (G d)) [μ.IsHaarMeasure] (F : Set (G d))
    (hFm : MeasurableSet F) (hμF : μ F = 1) :
    ∃ S : ℕ → Set (G d), (∀ n, MeasurableSet (S n)) ∧ (∀ n, 0 < μ (S n)) ∧
      (∀ n, S n ⊆ F) ∧ (∀ y, ∃ N, ∀ n, N ≤ n → y ∉ S n) := by
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (G d) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology
  have hat : ∀ y : G d, μ {y} = 0 := fun y => by
    rw [Measure.haar_singleton]; exact one_null d hd μ
  obtain ⟨x, hxF, hx⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure (μ := μ) (s := F)
    (by rw [hμF]; exact one_ne_zero)
  obtain ⟨U, hUo, hU⟩ := (nhds_basis_opens x).exists_antitone_subbasis
  refine ⟨fun n => (F ∩ U n) \ {x}, fun n => ?_, fun n => ?_, fun n z hz => hz.1.1, fun y => ?_⟩
  · exact (hFm.inter (hUo n).2.measurableSet).diff (measurableSet_singleton x)
  · show 0 < μ ((F ∩ U n) \ {x})
    rw [measure_sdiff_null (hat x)]
    exact hx _ (inter_mem_nhdsWithin F ((hUo n).2.mem_nhds (hUo n).1))
  · by_cases hyx : y = x
    · exact ⟨0, fun n _ h => h.2 hyx⟩
    · obtain ⟨N, -, hN⟩ := hU.toHasBasis.mem_iff.1
        (isOpen_compl_singleton.mem_nhds (show x ∈ ({y} : Set (G d))ᶜ from fun h => hyx h.symm))
      exact ⟨N, fun n hn h => hN (hU.antitone hn h.1.2) rfl⟩

lemma exists_g (d : ℕ) (hd : 2 ≤ d) (μ : Measure (G d)) [μ.IsHaarMeasure] (F : Set (G d))
    (hFm : MeasurableSet F) (hμF : μ F = 1) :
    ∃ g : G d → ℝ≥0∞, Measurable g ∧ (∀ x, g x < ∞) ∧ (∀ x, x ∉ F → g x = 0) ∧
      ∫⁻ x, g x ∂μ = ∞ := by
  obtain ⟨S, hSm, hSpos, hSF, hSfin⟩ := exists_S d hd μ F hFm hμF
  have z0 : ∀ a : ℝ≥0∞, 0 ≤ a := fun a => by simp
  have hSlt : ∀ n, μ (S n) ≠ ∞ := fun n =>
    ((measure_mono (hSF n)).trans_lt (by rw [hμF]; exact ENNReal.one_lt_top)).ne
  refine ⟨fun y => ⨆ n : ℕ, (S n).indicator (fun _ => (n : ℝ≥0∞) / μ (S n)) y, ?_, ?_, ?_, ?_⟩
  · exact Measurable.iSup fun n => measurable_const.indicator (hSm n)
  · intro y
    obtain ⟨N, hN⟩ := hSfin y
    have hb : (⨆ n : ℕ, (S n).indicator (fun _ => (n : ℝ≥0∞) / μ (S n)) y) ≤
        ∑ m ∈ Finset.range N, (m : ℝ≥0∞) / μ (S m) := by
      refine iSup_le fun n => ?_
      by_cases hn : n < N
      · exact le_trans (Set.indicator_le_self' (fun _ _ => z0 _) y)
          (Finset.single_le_sum (f := fun m : ℕ => (m : ℝ≥0∞) / μ (S m))
            (fun _ _ => z0 _) (Finset.mem_range.2 hn))
      · rw [Set.indicator_of_notMem (hN n (not_lt.1 hn))]
        exact z0 _
    exact lt_of_le_of_lt hb (ENNReal.sum_lt_top.2 fun m _ =>
      ENNReal.div_lt_top (ENNReal.natCast_ne_top m) (hSpos m).ne')
  · intro y hy
    exact le_antisymm (iSup_le fun n =>
      (Set.indicator_of_notMem (fun h => hy (hSF n h)) _).le) (z0 _)
  · refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge r
    have h1 : ∫⁻ y, (S n).indicator (fun _ => (n : ℝ≥0∞) / μ (S n)) y ∂μ = n := by
      rw [lintegral_indicator_const (hSm n), ENNReal.div_mul_cancel (hSpos n).ne' (hSlt n)]
    have h2 : ∫⁻ y, (S n).indicator (fun _ => (n : ℝ≥0∞) / μ (S n)) y ∂μ ≤
        ∫⁻ y, ⨆ m : ℕ, (S m).indicator (fun _ => (m : ℝ≥0∞) / μ (S m)) y ∂μ :=
      lintegral_mono fun y =>
        le_iSup (fun m : ℕ => (S m).indicator (fun _ => (m : ℝ≥0∞) / μ (S m)) y) n
    have h3 : (r : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast hn
    rw [h1] at h2
    exact h3.trans h2

end OMA.P_mo_448810

theorem OMA.solution : type_of% @OMA.S_mo_448810.main := by
  intro d hd μ _ _ F hF hμF
  obtain ⟨hFm, hcov, hdisj⟩ := hF
  obtain ⟨γ, hγ1⟩ := OMA.P_mo_448810.exists_gamma d hd
  obtain ⟨g, hgm, hgfin, hg0, hgint⟩ := OMA.P_mo_448810.exists_g d hd μ F hFm hμF
  have hF'm : MeasurableSet ((fun x : G d => x * (γ : G d)⁻¹) ⁻¹' F) :=
    (measurable_mul_const _) hFm
  have hnull : μ (F ∩ (fun x : G d => x * (γ : G d)⁻¹) ⁻¹' F) = 0 := by
    have hne : (1 : Γ d) ≠ γ := fun h => hγ1 (by rw [← h]; rfl)
    have h1 : μ (((fun x : G d => x * ((1 : Γ d) : G d)) '' F) ∩
        ((fun x : G d => x * (γ : G d)) '' F)) = 0 := hdisj hne
    refine measure_mono_null ?_ h1
    rintro y ⟨hy, hy'⟩
    exact ⟨⟨y, hy, by simp⟩, ⟨y * (γ : G d)⁻¹, hy', by simp⟩⟩
  refine ⟨(fun x : G d => x * (γ : G d)⁻¹) ⁻¹' F, ⟨hF'm, ?_, ?_⟩, ?_,
    fun y => g (y * (γ : G d)⁻¹), ?_, ?_, ?_, ?_⟩
  · filter_upwards [hcov] with x hx
    obtain ⟨γ1, h1⟩ := hx
    refine ⟨γ1 * γ, ?_⟩
    show x * ((γ1 : G d) * (γ : G d)) * (γ : G d)⁻¹ ∈ F
    have e : x * ((γ1 : G d) * (γ : G d)) * (γ : G d)⁻¹ = x * (γ1 : G d) := by group
    rw [e]
    exact h1
  · intro a b hab
    have key : ∀ c : Γ d,
        (fun x : G d => x * (c : G d)) '' ((fun x : G d => x * (γ : G d)⁻¹) ⁻¹' F) =
          (fun x : G d => x * ((γ * c : Γ d) : G d)) '' F := by
      intro c
      rw [Set.image_mul_right, Set.image_mul_right]
      ext y
      simp [mul_assoc]
    show AEDisjoint μ _ _
    rw [key a, key b]
    exact hdisj (fun h => hab (mul_left_cancel h))
  · exact (measure_preimage_mul_right μ _ F).trans hμF
  · exact hgm.comp (measurable_mul_const _)
  · intro y
    exact hgfin _
  · have hae : (fun y : G d => g (y * (γ : G d)⁻¹)) =ᵐ[μ.restrict F] fun _ => 0 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' hFm]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with y hy hyF
      exact hg0 _ (fun h => hy ⟨hyF, h⟩)
    have h0 : ∫⁻ y in F, g (y * (γ : G d)⁻¹) ∂μ = 0 := by
      rw [lintegral_congr_ae hae]
      simp
    show ∫⁻ y in F, g (y * (γ : G d)⁻¹) ∂μ < ∞
    rw [h0]
    exact ENNReal.zero_lt_top
  · have hind : ∀ y, ((fun x : G d => x * (γ : G d)⁻¹) ⁻¹' F).indicator
        (fun y => g (y * (γ : G d)⁻¹)) y = g (y * (γ : G d)⁻¹) := by
      intro y
      by_cases hy : y ∈ (fun x : G d => x * (γ : G d)⁻¹) ⁻¹' F
      · exact Set.indicator_of_mem hy _
      · rw [Set.indicator_of_notMem hy]
        exact (hg0 _ hy).symm
    have h2 : ∫⁻ y in ((fun x : G d => x * (γ : G d)⁻¹) ⁻¹' F), g (y * (γ : G d)⁻¹) ∂μ =
        ∫⁻ y, g (y * (γ : G d)⁻¹) ∂μ := by
      rw [← lintegral_indicator hF'm]
      exact lintegral_congr hind
    show ∫⁻ y in ((fun x : G d => x * (γ : G d)⁻¹) ⁻¹' F), g (y * (γ : G d)⁻¹) ∂μ = ∞
    rw [h2, lintegral_mul_right_eq_self g, hgint]
