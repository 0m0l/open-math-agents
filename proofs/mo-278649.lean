import OMAStatements.S_mo_278649

namespace OMA.P_mo_278649

open Matrix MeasureTheory UpperHalfPlane OMA.S_mo_278649
open scoped ENNReal

noncomputable def mapInt (M : SpecialLinearGroup (Fin 2) ℤ) : SpecialLinearGroup (Fin 2) ℝ :=
  M.map (Int.castRingHom ℝ)

noncomputable def gammaSL2Z : Subgroup (SpecialLinearGroup (Fin 2) ℝ) :=
  (SpecialLinearGroup.map (Int.castRingHom ℝ)).range

lemma mapInt_inj : Function.Injective mapInt := fun A B h => by
  ext i j
  have := congr_arg (fun X : SpecialLinearGroup (Fin 2) ℝ => (X : Matrix (Fin 2) (Fin 2) ℝ) i j) h
  exact Int.cast_injective this

lemma gamma_discrete : DiscreteTopology gammaSL2Z := by
  rw [discreteTopology_iff_isOpen_singleton_one]
  let U : Set (SpecialLinearGroup (Fin 2) ℝ) :=
    { M | ∀ i j, |(M : Matrix (Fin 2) (Fin 2) ℝ) i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| < 1 }
  have hU : IsOpen U := by
    have : U = ⋂ i : Fin 2, ⋂ j : Fin 2,
        { M : SpecialLinearGroup (Fin 2) ℝ |
          |(M : Matrix (Fin 2) (Fin 2) ℝ) i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| < 1 } := by
      ext M; simp [U]
    rw [this]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    have hc : Continuous (fun M : SpecialLinearGroup (Fin 2) ℝ => (M : Matrix (Fin 2) (Fin 2) ℝ) i j) :=
      (continuous_apply_apply i j).comp continuous_induced_dom
    exact isOpen_lt ((hc.sub continuous_const).abs) continuous_const
  have hsub : ({1} : Set gammaSL2Z) = Subtype.val ⁻¹' U := by
    ext ⟨M, A, hA⟩
    simp only [Set.mem_singleton_iff, Set.mem_preimage, Subtype.ext_iff,
      OneMemClass.coe_one, Set.mem_ofPred_eq, U]
    constructor
    · intro h i j; subst h; simp
    · intro h; ext i j
      have hM := h i j
      rw [← hA] at hM ⊢
      change |(A.1 i j : ℝ) - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| < 1 at hM
      change (A.1 i j : ℝ) = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
      have hdiff : ((A : Matrix (Fin 2) (Fin 2) ℤ) i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) = 0 := by
        rw [← Int.abs_lt_one_iff, ← Int.cast_lt (R := ℝ)]
        have h1 : ((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
          fin_cases i <;> fin_cases j <;> simp
        simpa [h1] using hM
      have heq : A.1 i j = (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := sub_eq_zero.mp hdiff
      rw [heq]; fin_cases i <;> fin_cases j <;> simp
  rw [hsub]
  exact hU.preimage continuous_subtype_val

noncomputable def nMat (x : ℝ) : SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![1, x; 0, 1], by simp⟩

noncomputable def aMat (y : ℝ) (hy : 0 < y) : SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![Real.sqrt y, 0; 0, (Real.sqrt y)⁻¹], by
    simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr hy).ne']⟩

lemma nMat_continuous : Continuous nMat := by
  refine continuous_induced_rng.mpr (continuous_matrix fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

lemma aMat_continuous : Continuous (fun y : Set.Ioi (0 : ℝ) => aMat y.1 y.2) := by
  refine continuous_induced_rng.mpr (continuous_matrix fun i j => ?_)
  fin_cases i <;> fin_cases j
  · exact Real.continuous_sqrt.comp continuous_subtype_val
  · exact continuous_const
  · exact continuous_const
  · exact (Real.continuous_sqrt.comp continuous_subtype_val).inv₀
      (fun y => (Real.sqrt_pos.mpr y.2).ne')

lemma nMat_smul_eq (x : ℝ) (z : ℍ) : ((nMat x • z : ℍ) : ℂ) = (z : ℂ) + x := by
  rw [UpperHalfPlane.specialLinearGroup_apply]
  simp [nMat]

lemma aMat_smul_eq {y : ℝ} (hy : 0 < y) (z : ℍ) : ((aMat y hy • z : ℍ) : ℂ) = y * (z : ℂ) := by
  rw [UpperHalfPlane.specialLinearGroup_apply]
  simp only [aMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue, Algebra.algebraMap_self, RingHom.id_apply,
    Complex.ofReal_zero, zero_mul, add_zero, zero_add]
  have hs : (Real.sqrt y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy).ne'
  rw [Complex.ofReal_inv, div_inv_eq_mul, mul_assoc, mul_left_comm, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hy.le, mul_comm]

lemma iwasawa (M : SpecialLinearGroup (Fin 2) ℝ) :
    let x := (M • UpperHalfPlane.I).re
    let y := (M • UpperHalfPlane.I).im
    ∃ (hy : 0 < y) (R : SpecialLinearGroup (Fin 2) ℝ),
      (∀ i j, |(R : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1) ∧ M = nMat x * aMat y hy * R := by
  intro x y
  have hy : 0 < y := (M • UpperHalfPlane.I).im_pos
  refine ⟨hy, (aMat y hy)⁻¹ * (nMat (-x)) * M, ?_, ?_⟩
  · have hfix : ((aMat y hy)⁻¹ * nMat (-x) * M) • UpperHalfPlane.I = UpperHalfPlane.I := by
      rw [mul_smul, mul_smul, inv_smul_eq_iff]
      apply UpperHalfPlane.ext
      rw [aMat_smul_eq hy, nMat_smul_eq]
      change ((M • UpperHalfPlane.I : ℍ) : ℂ) + (-x : ℝ) = y * Complex.I
      apply Complex.ext <;> simp [x, y]
    set R := (aMat y hy)⁻¹ * nMat (-x) * M
    have hnum : (R 0 0 : ℂ) * Complex.I + R 0 1 =
        ((R 1 0 : ℂ) * Complex.I + R 1 1) * Complex.I := by
      have h1 : ((R • UpperHalfPlane.I : ℍ) : ℂ) = Complex.I := congr_arg UpperHalfPlane.coe hfix
      rw [UpperHalfPlane.specialLinearGroup_apply] at h1
      have hden : (R 1 0 : ℂ) * Complex.I + R 1 1 ≠ 0 := UpperHalfPlane.denom_ne_zero R UpperHalfPlane.I
      simpa [num, denom, mul_comm Complex.I] using (div_eq_iff hden).mp h1
    have h00 : R 0 0 = R 1 1 := by
      have := congr_arg Complex.im hnum; simpa using this
    have h01 : R 0 1 = -R 1 0 := by
      have := congr_arg Complex.re hnum; simpa using this
    have hdet : R 1 1 ^ 2 + R 1 0 ^ 2 = 1 := by
      have hd := R.det_coe; rw [det_fin_two, h00, h01] at hd; linarith
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, h00, h01] <;>
      rw [abs_le] <;> constructor <;>
      nlinarith [hdet, sq_nonneg (R 1 1), sq_nonneg (R 1 0)]
  · have hnx : nMat x * nMat (-x) = 1 := by
      ext i j
      change ((nMat x).1 * (nMat (-x)).1) i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, nMat]
      fin_cases i <;> fin_cases j <;> simp
    calc M = (nMat x * nMat (-x)) * M := by rw [hnx, one_mul]
      _ = nMat x * (aMat y hy * (aMat y hy)⁻¹) * nMat (-x) * M := by rw [mul_inv_cancel, mul_one]
      _ = nMat x * aMat y hy * ((aMat y hy)⁻¹ * nMat (-x) * M) := by simp only [mul_assoc]

lemma gamma_isLattice : IsLattice gammaSL2Z := by
  let _ := borel (SpecialLinearGroup (Fin 2) ℝ)
  have _ : BorelSpace (SpecialLinearGroup (Fin 2) ℝ) := ⟨rfl⟩
  have hce : Topology.IsClosedEmbedding
      (Subtype.val : SpecialLinearGroup (Fin 2) ℝ → (Fin 2 → Fin 2 → ℝ)) :=
    { toIsInducing := ⟨rfl⟩
      injective := Subtype.val_injective
      isClosed_range := by
        have hr : Set.range (Subtype.val : SpecialLinearGroup (Fin 2) ℝ → (Fin 2 → Fin 2 → ℝ)) =
            { A : Matrix (Fin 2) (Fin 2) ℝ | A.det = 1 } := by
          ext A; exact ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun hA => ⟨⟨A, hA⟩, rfl⟩⟩
        rw [hr]; exact isClosed_eq continuous_id.matrix_det continuous_const }
  have _ : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  have _ : LocallyCompactSpace (SpecialLinearGroup (Fin 2) ℝ) := hce.locallyCompactSpace
  refine ⟨gamma_discrete, ?_⟩
  let F : Set (SpecialLinearGroup (Fin 2) ℝ) := { M | M • UpperHalfPlane.I ∈ ModularGroup.fd }
  refine ⟨F, ?_, ?_, fun g => ?_⟩
  · have hfd : IsClosed ModularGroup.fd := by
      have : ModularGroup.fd = { z : ℍ | 1 ≤ Complex.normSq (z : ℂ) } ∩ { z : ℍ | |z.re| ≤ 1 / 2 } := rfl
      rw [this]
      refine IsClosed.inter (isClosed_le continuous_const (Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe))
        (isClosed_le (UpperHalfPlane.continuous_re.abs) continuous_const)
    have hcont : Continuous (fun M : SpecialLinearGroup (Fin 2) ℝ => M • UpperHalfPlane.I) :=
      continuous_id.smul continuous_const
    exact (hfd.preimage hcont).measurableSet
  · -- Bound Measure.haar F < ⊤ via compact K₁ and dyadic slices!
    let Rbox : Set (SpecialLinearGroup (Fin 2) ℝ) :=
      { R | ∀ i j, |(R : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 }
    have hR_comp : IsCompact Rbox := by
      have hbox : IsCompact (Set.pi Set.univ fun _ : Fin 2 => Set.pi Set.univ fun _ : Fin 2 => Set.Icc (-1 : ℝ) 1) :=
        isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
      have hpre : Rbox = (Subtype.val : SpecialLinearGroup (Fin 2) ℝ → (Fin 2 → Fin 2 → ℝ)) ⁻¹'
          (Set.pi Set.univ fun _ : Fin 2 => Set.pi Set.univ fun _ : Fin 2 => Set.Icc (-1 : ℝ) 1) := by
        ext R
        exact ⟨fun h i _ j _ => abs_le.mp (h i j), fun h i j => abs_le.mpr (h i trivial j trivial)⟩
      rw [hpre]
      exact hce.isCompact_preimage hbox
    let Vbox : Set (Set.Ioi (0 : ℝ)) := Subtype.val ⁻¹' Set.Icc (Real.sqrt 3 / 2) (Real.sqrt 3)
    have hV_comp : IsCompact Vbox := by
      rw [Topology.IsInducing.subtypeVal.isCompact_iff]
      have himg : Subtype.val '' Vbox = Set.Icc (Real.sqrt 3 / 2) (Real.sqrt 3) := by
        ext v; simp only [Set.mem_image, Set.mem_preimage, Vbox, Subtype.exists, Set.mem_Ioi]
        exact ⟨fun ⟨w, _, hw, h⟩ => h ▸ hw, fun hv => ⟨v, by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3), hv.1], hv, rfl⟩⟩
      rw [himg]; exact isCompact_Icc
    let mulMap (p : ℝ × Set.Ioi (0 : ℝ) × SpecialLinearGroup (Fin 2) ℝ) : SpecialLinearGroup (Fin 2) ℝ :=
      nMat p.1 * aMat p.2.1.1 p.2.1.2 * p.2.2
    have hmul_cont : Continuous mulMap :=
      ((nMat_continuous.comp continuous_fst).mul (aMat_continuous.comp (continuous_fst.comp continuous_snd))).mul
        (continuous_snd.comp continuous_snd)
    let K₁ : Set (SpecialLinearGroup (Fin 2) ℝ) :=
      mulMap '' (Set.Icc (-1 / 2 : ℝ) (3 / 2) ×ˢ Vbox ×ˢ Rbox)
    have hK_lt : Measure.haar K₁ < ⊤ :=
      (isCompact_Icc.prod (hV_comp.prod hR_comp) |>.image hmul_cont).measure_lt_top
    let Fk (k : ℕ) : Set (SpecialLinearGroup (Fin 2) ℝ) :=
      { M ∈ F | (2 : ℝ) ^ k * (Real.sqrt 3 / 2) ≤ (M • UpperHalfPlane.I).im ∧
        (M • UpperHalfPlane.I).im ≤ (2 : ℝ) ^ (k + 1) * (Real.sqrt 3 / 2) }
    have hF_sub : F ⊆ ⋃ k : ℕ, Fk k := by
      intro M hM
      have hy0 : Real.sqrt 3 / 2 ≤ (M • UpperHalfPlane.I).im := by
        have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hM
        have him : 0 < (M • UpperHalfPlane.I).im := (M • UpperHalfPlane.I).im_pos
        rw [div_le_iff₀ zero_lt_two, mul_comm, ← Real.sqrt_sq (by linarith : 0 ≤ 2 * (M • UpperHalfPlane.I).im)]
        exact Real.sqrt_le_sqrt (by linarith)
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((M • UpperHalfPlane.I).im / (Real.sqrt 3 / 2)) (by norm_num : (1 : ℝ) < 2)
      have hpos : 0 < Real.sqrt 3 / 2 := by positivity
      -- pick minimal k or just split on dyadic interval
      have hex : ∃ n : ℕ, (2 : ℝ) ^ n * (Real.sqrt 3 / 2) ≤ (M • UpperHalfPlane.I).im ∧
          (M • UpperHalfPlane.I).im ≤ (2 : ℝ) ^ (n + 1) * (Real.sqrt 3 / 2) := by
        have hne : ∃ n : ℕ, (M • UpperHalfPlane.I).im < (2 : ℝ) ^ n * (Real.sqrt 3 / 2) :=
          ⟨k, by rwa [div_lt_iff₀ hpos] at hk⟩
        have hm_pos : 0 < Nat.find hne := by
          by_contra hm0
          have hmz : Nat.find hne = 0 := Nat.eq_zero_of_not_pos hm0
          have hspec := Nat.find_spec hne
          rw [hmz, pow_zero, one_mul] at hspec; linarith
        refine ⟨Nat.find hne - 1, ?_, ?_⟩
        · by_contra hlt
          exact Nat.find_min hne (Nat.sub_lt hm_pos zero_lt_one) (not_le.mp hlt)
        · have hspec := Nat.find_spec hne
          rw [Nat.sub_add_cancel hm_pos]; exact hspec.le
      obtain ⟨n, hn1, hn2⟩ := hex
      exact Set.mem_iUnion.mpr ⟨n, hM, hn1, hn2⟩
    have hFk_meas : ∀ k, MeasurableSet (Fk k) := fun k => by
      have hfd : IsClosed ModularGroup.fd := by
        have : ModularGroup.fd = { z : ℍ | 1 ≤ Complex.normSq (z : ℂ) } ∩ { z : ℍ | |z.re| ≤ 1 / 2 } := rfl
        rw [this]
        refine IsClosed.inter (isClosed_le continuous_const (Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe))
          (isClosed_le UpperHalfPlane.continuous_re.abs continuous_const)
      have hFc : IsClosed F := hfd.preimage (continuous_id.smul continuous_const)
      have hc : Continuous (fun M : SpecialLinearGroup (Fin 2) ℝ => (M • UpperHalfPlane.I).im) :=
        UpperHalfPlane.continuous_im.comp (continuous_id.smul continuous_const)
      exact (hFc.inter ((isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const))).measurableSet
    have hFk_bound : ∀ k : ℕ, Measure.haar (Fk k) ≤ ((1 / 2 : ℝ≥0∞) ^ k) * (2 * Measure.haar K₁) := fun k => by
      let d : ℝ := (2 : ℝ) ^ (-(k : ℤ))
      have hd : 0 < d := by positivity
      have him_inv : ∀ M : SpecialLinearGroup (Fin 2) ℝ, ((aMat d hd * M) • UpperHalfPlane.I).im = d * (M • UpperHalfPlane.I).im := by
        intro M; rw [mul_smul, UpperHalfPlane.im, aMat_smul_eq hd]; simp
      have hre_inv : ∀ M : SpecialLinearGroup (Fin 2) ℝ, ((aMat d hd * M) • UpperHalfPlane.I).re = d * (M • UpperHalfPlane.I).re := by
        intro M; rw [mul_smul, UpperHalfPlane.re, aMat_smul_eq hd]; simp
      have hsub_K : ∀ (u : ℝ) (M : SpecialLinearGroup (Fin 2) ℝ), M ∈ Fk k →
          u + d * (M • UpperHalfPlane.I).re ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2) →
          nMat u * (aMat d hd * M) ∈ K₁ := by
        intro u M hMk hu
        obtain ⟨hy, R, hR, hMeq⟩ := iwasawa (nMat u * (aMat d hd * M))
        have hre_eq : ((nMat u * (aMat d hd * M)) • UpperHalfPlane.I).re = u + d * (M • UpperHalfPlane.I).re := by
          rw [mul_smul, UpperHalfPlane.re, nMat_smul_eq]; simp [hre_inv, add_comm]
        have him_eq : ((nMat u * (aMat d hd * M)) • UpperHalfPlane.I).im = d * (M • UpperHalfPlane.I).im := by
          rw [mul_smul, UpperHalfPlane.im, nMat_smul_eq]
          simp only [Complex.add_im, Complex.ofReal_im, add_zero]
          exact him_inv M
        refine ⟨(u + d * (M • UpperHalfPlane.I).re, ⟨((nMat u * (aMat d hd * M)) • UpperHalfPlane.I).im, hy⟩, R),
          ⟨hu, ?_, hR⟩, by rw [← hre_eq]; exact hMeq.symm⟩
        simp only [Vbox, Set.mem_preimage, Set.mem_Icc, him_eq]
        have hd_pow : d * (2 : ℝ) ^ k = 1 := by simp [d, _root_.zpow_neg, zpow_natCast]
        have hd_pow2 : d * (2 : ℝ) ^ (k + 1) = 2 := by rw [pow_succ, ← mul_assoc, hd_pow, one_mul]
        constructor
        · calc Real.sqrt 3 / 2 = d * ((2 : ℝ) ^ k * (Real.sqrt 3 / 2)) := by rw [← mul_assoc, hd_pow, one_mul]
            _ ≤ d * (M • UpperHalfPlane.I).im := mul_le_mul_of_nonneg_left hMk.2.1 hd.le
        · calc d * (M • UpperHalfPlane.I).im ≤ d * ((2 : ℝ) ^ (k + 1) * (Real.sqrt 3 / 2)) :=
              mul_le_mul_of_nonneg_left hMk.2.2 hd.le
            _ = Real.sqrt 3 := by rw [← mul_assoc, hd_pow2]; ring
      by_cases hk0 : k = 0
      · subst hk0
        have hF0_sub : Fk 0 ⊆ K₁ := fun M hM => by
          have ha1 : aMat d hd = 1 := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [aMat, d]
          have h1 : nMat 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [nMat]
          have hmem := hsub_K 0 M hM (by
            have hre := hM.1.2
            change |(M • UpperHalfPlane.I).re| ≤ 1 / 2 at hre
            rw [abs_le] at hre
            have hd1 : d = 1 := by simp [d]
            rw [hd1, one_mul, zero_add]
            exact ⟨by linarith [hre.1], by linarith [hre.2]⟩)
          simpa [ha1, h1] using hmem
        calc Measure.haar (Fk 0) ≤ Measure.haar K₁ := measure_mono hF0_sub
          _ ≤ (1 / 2 : ℝ≥0∞) ^ 0 * (2 * Measure.haar K₁) := by
            simp only [pow_zero, one_mul]
            exact le_mul_of_one_le_left bot_le (by norm_num)
      · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
        let N := 2 ^ (k - 1)
        let img (j : ℕ) : Set (SpecialLinearGroup (Fin 2) ℝ) :=
          (fun M => (nMat (2 * (j : ℝ) * d) * aMat d hd) * M) '' Fk k
        have himg_eq : ∀ j, img j = (fun M => (nMat (2 * (j : ℝ) * d) * aMat d hd)⁻¹ * M) ⁻¹' Fk k := by
          intro j; ext M; simp only [img, Set.mem_image, Set.mem_preimage]
          constructor
          · rintro ⟨x, hx, rfl⟩; rwa [inv_mul_cancel_left]
          · intro hx; exact ⟨(nMat (2 * (j : ℝ) * d) * aMat d hd)⁻¹ * M, hx, mul_inv_cancel_left _ _⟩
        have himg_meas : ∀ j, MeasurableSet (img j) := fun j => by
          rw [himg_eq j]; exact (hFk_meas k).preimage (continuous_const.mul continuous_id).measurable
        have himg_haar : ∀ j, Measure.haar (img j) = Measure.haar (Fk k) := fun j => by
          rw [himg_eq j, measure_preimage_mul]
        have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) img := by
          intro j₁ hj₁ j₂ hj₂ hne
          change Disjoint (img j₁) (img j₂)
          rw [Set.disjoint_left]
          rintro _ ⟨M₁, hM₁, rfl⟩ ⟨M₂, hM₂, heq⟩
          have hre_eq := congr_arg (fun M : SpecialLinearGroup (Fin 2) ℝ => (M • UpperHalfPlane.I).re) heq
          have hre_val : ∀ (j : ℕ) (M : SpecialLinearGroup (Fin 2) ℝ),
              ((nMat (2 * (j : ℝ) * d) * aMat d hd * M) • UpperHalfPlane.I).re =
              2 * (j : ℝ) * d + d * (M • UpperHalfPlane.I).re := fun j M => by
            rw [mul_assoc, mul_smul, UpperHalfPlane.re, nMat_smul_eq]; simp [hre_inv, add_comm]
          rw [hre_val, hre_val] at hre_eq
          have h1 : |(M₁ • UpperHalfPlane.I).re| ≤ 1 / 2 := hM₁.1.2
          have h2 : |(M₂ • UpperHalfPlane.I).re| ≤ 1 / 2 := hM₂.1.2
          rw [abs_le] at h1 h2
          have hdiff : |(j₁ : ℝ) - j₂| * (2 * d) ≤ d := by
            have : (2 * ((j₁ : ℝ) - j₂)) * d = d * ((M₂ • UpperHalfPlane.I).re - (M₁ • UpperHalfPlane.I).re) := by linarith
            calc |(j₁ : ℝ) - j₂| * (2 * d) = |(2 * ((j₁ : ℝ) - j₂)) * d| := by
                  rw [abs_mul, abs_mul, abs_two, abs_of_pos hd]; ring
              _ = d * |(M₂ • UpperHalfPlane.I).re - (M₁ • UpperHalfPlane.I).re| := by
                  rw [this, abs_mul, abs_of_pos hd]
              _ ≤ d * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) hd.le
              _ = d := mul_one d
          have hj_ge : (1 : ℝ) ≤ |(j₁ : ℝ) - j₂| := by
            rw [← Int.cast_natCast j₁, ← Int.cast_natCast j₂, ← Int.cast_sub, ← Int.cast_abs, ← Int.cast_one, Int.cast_le]
            exact Int.one_le_abs (sub_ne_zero.mpr (Nat.cast_injective.ne hne))
          nlinarith
        have huni_sub : (⋃ j ∈ Finset.range N, img j) ⊆ K₁ := by
          intro x hx
          simp only [Set.mem_iUnion, Finset.mem_range, img, Set.mem_image] at hx
          rcases hx with ⟨j, hj, M, hM, rfl⟩
          rw [mul_assoc]
          refine hsub_K (2 * (j : ℝ) * d) M hM ?_
          have hre : |(M • UpperHalfPlane.I).re| ≤ 1 / 2 := hM.1.2
          rw [abs_le] at hre
          have hd_le : d ≤ 1 / 2 := by
            have hk1 : (1 : ℕ) ≤ k := hk_pos
            have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
              simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk1
            simp only [d, _root_.zpow_neg, zpow_natCast]
            rw [one_div]
            exact inv_anti₀ (by norm_num) h2k
          have hjd_le : 2 * (j : ℝ) * d ≤ 1 := by
            have hjN : (j : ℝ) ≤ (N : ℝ) := (Nat.cast_lt.mpr hj).le
            have hNd : 2 * (N : ℝ) * d = 1 := by
              simp only [N, d, Nat.cast_pow, Nat.cast_ofNat, _root_.zpow_neg, zpow_natCast]
              have hk' : 2 * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k := by
                conv_rhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ, mul_comm]
              rw [hk', mul_inv_cancel₀ (by positivity)]
            have hmul : 2 * (j : ℝ) * d ≤ 2 * (N : ℝ) * d := by nlinarith
            linarith
          have hjd_nn : 0 ≤ 2 * (j : ℝ) * d := by positivity
          exact ⟨by nlinarith, by nlinarith⟩
        have hle_K : (N : ℝ≥0∞) * Measure.haar (Fk k) ≤ Measure.haar K₁ := by
          calc (N : ℝ≥0∞) * Measure.haar (Fk k)
              = ∑ j ∈ Finset.range N, Measure.haar (img j) := by
                simp [himg_haar]
            _ = Measure.haar (⋃ j ∈ Finset.range N, img j) :=
                (measure_biUnion_finset hdisj (fun j _ => himg_meas j)).symm
            _ ≤ Measure.haar K₁ := measure_mono huni_sub
        have hinv : (1 / 2 : ℝ≥0∞) ^ (k - 1) * (N : ℝ≥0∞) = 1 := by
          simp only [N, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
          rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
        have hpow_eq : (1 / 2 : ℝ≥0∞) ^ k * (2 * Measure.haar K₁) =
            (1 / 2 : ℝ≥0∞) ^ (k - 1) * Measure.haar K₁ := by
          have hk' : (1 / 2 : ℝ≥0∞) ^ k * 2 = (1 / 2 : ℝ≥0∞) ^ (k - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ, mul_assoc]
            rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
          rw [← mul_assoc, hk']
        calc Measure.haar (Fk k)
            = ((1 / 2 : ℝ≥0∞) ^ (k - 1) * (N : ℝ≥0∞)) * Measure.haar (Fk k) := by
              rw [hinv, one_mul]
          _ = (1 / 2 : ℝ≥0∞) ^ (k - 1) * ((N : ℝ≥0∞) * Measure.haar (Fk k)) := by rw [mul_assoc]
          _ ≤ (1 / 2 : ℝ≥0∞) ^ (k - 1) * Measure.haar K₁ := by gcongr
          _ = (1 / 2 : ℝ≥0∞) ^ k * (2 * Measure.haar K₁) := hpow_eq.symm
    calc Measure.haar F ≤ Measure.haar (⋃ k : ℕ, Fk k) := measure_mono hF_sub
      _ ≤ ∑' k : ℕ, Measure.haar (Fk k) := measure_iUnion_le _
      _ ≤ ∑' k : ℕ, ((1 / 2 : ℝ≥0∞) ^ k) * (2 * Measure.haar K₁) := ENNReal.tsum_le_tsum hFk_bound
      _ < ⊤ := by
        rw [ENNReal.tsum_mul_right]
        exact ENNReal.mul_lt_top (by rw [ENNReal.tsum_geometric]; norm_num) (ENNReal.mul_lt_top (by norm_num) hK_lt)
  · obtain ⟨γ₀, hγ₀⟩ := ModularGroup.exists_smul_mem_fd (g • UpperHalfPlane.I)
    refine ⟨mapInt γ₀, ⟨γ₀, rfl⟩, ?_⟩
    change (mapInt γ₀ * g) • UpperHalfPlane.I ∈ ModularGroup.fd
    rw [mul_smul]
    exact hγ₀

/-! ### Explicit `conjT (M⁻¹)` entries and `phi 142 1` bounds -/

private lemma conjT_inv_entries (M : SpecialLinearGroup (Fin 2) ℝ) :
    let a := (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    let b := (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1
    let c := (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0
    let d := (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1
    (conjT M⁻¹).1 1 1 = ((a + d : ℝ) : ℂ) / 2 + ((b - c : ℝ) : ℂ) * Complex.I / 2 ∧
    (conjT M⁻¹).1 0 1 = ((d - a : ℝ) : ℂ) / 2 + ((b + c : ℝ) : ℂ) * Complex.I / 2 := by
  intro a b c d
  have hinv : (M⁻¹ : SpecialLinearGroup (Fin 2) ℝ).1 = !![d, -b; -c, a] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  have hmap : ((M⁻¹.map Complex.ofRealHom : SpecialLinearGroup (Fin 2) ℂ).1 : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(d : ℂ), -(b : ℂ); -(c : ℂ), (a : ℂ)] := by
    ext i j
    change Complex.ofReal ((M⁻¹ : SpecialLinearGroup (Fin 2) ℝ).1 i j) = _
    rw [hinv]; fin_cases i <;> fin_cases j <;> simp
  constructor
  · simp only [conjT, Tmat, Tinv, hmap, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue]
    push_cast; ring_nf; simp only [Complex.I_sq]; ring
  · simp only [conjT, Tmat, Tinv, hmap, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue]
    push_cast; ring_nf; simp only [Complex.I_sq]; ring

private lemma conjT_inv_norm_sq (M : SpecialLinearGroup (Fin 2) ℝ) :
    let a := (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    let b := (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1
    let c := (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0
    let d := (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1
    ‖(conjT M⁻¹).1 1 1‖ ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + 2) / 4 ∧
    ‖(conjT M⁻¹).1 0 1‖ ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - 2) / 4 := by
  intro a b c d
  obtain ⟨h11, h01⟩ := conjT_inv_entries M
  have hdet : a * d - b * c = 1 := by
    have := M.det_coe; rwa [det_fin_two] at this
  constructor
  · rw [← Complex.normSq_eq_norm_sq, h11, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    nlinarith
  · rw [← Complex.normSq_eq_norm_sq, h01, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    nlinarith

private lemma norm_phi_le (M : SpecialLinearGroup (Fin 2) ℝ) :
    let a := (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    let b := (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1
    let c := (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0
    let d := (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1
    ‖phi 142 1 M‖ ≤ ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + 2) / 4)⁻¹ ^ 71 := by
  intro a b c d
  obtain ⟨h11, h01⟩ := conjT_inv_norm_sq M
  have hpos : 0 < ‖(conjT M⁻¹).1 1 1‖ ^ 2 := by
    rw [h11]; nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have h11_pos : 0 < ‖(conjT M⁻¹).1 1 1‖ := by nlinarith [norm_nonneg ((conjT M⁻¹).1 1 1)]
  have hle_ratio : ‖(conjT M⁻¹).1 0 1 / (conjT M⁻¹).1 1 1‖ ≤ 1 := by
    rw [norm_div, div_le_one h11_pos]
    have hsq : ‖(conjT M⁻¹).1 0 1‖ ^ 2 ≤ ‖(conjT M⁻¹).1 1 1‖ ^ 2 := by linarith
    nlinarith [norm_nonneg ((conjT M⁻¹).1 0 1), norm_nonneg ((conjT M⁻¹).1 1 1)]
  simp only [phi, pow_one, norm_mul, _root_.zpow_neg, zpow_natCast, norm_inv, norm_pow]
  have hpow : (‖(conjT M⁻¹).1 1 1‖ ^ 142)⁻¹ = ((‖(conjT M⁻¹).1 1 1‖ ^ 2)⁻¹) ^ 71 := by
    rw [inv_pow, ← pow_mul]
  calc (‖(conjT M⁻¹).1 1 1‖ ^ 142)⁻¹ * ‖(conjT M⁻¹).1 0 1 / (conjT M⁻¹).1 1 1‖
      ≤ (‖(conjT M⁻¹).1 1 1‖ ^ 142)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hle_ratio (by positivity)
    _ = ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + 2) / 4)⁻¹ ^ 71 := by rw [mul_one, hpow, h11]

/-! ### Left average vanishes identically for `m = 142` -/

private def Smat : SpecialLinearGroup (Fin 2) ℤ := ⟨!![0, -1; 1, 0], by simp⟩

private lemma mapInt_apply (A : SpecialLinearGroup (Fin 2) ℤ) (i j : Fin 2) :
    (mapInt A : Matrix (Fin 2) (Fin 2) ℝ) i j = (A.1 i j : ℝ) := rfl

private lemma phi_mul_S (M : SpecialLinearGroup (Fin 2) ℝ) :
    phi 142 1 (mapInt Smat * M) = -phi 142 1 M := by
  let a := (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  let b := (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  let c := (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  let d := (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  obtain ⟨h11, h01⟩ := conjT_inv_entries M
  obtain ⟨h11', h01'⟩ := conjT_inv_entries (mapInt Smat * M)
  have hSM : (mapInt Smat * M : SpecialLinearGroup (Fin 2) ℝ).1 = !![-c, -d; a, b] := by
    ext i j
    change ((mapInt Smat).1 * M.1) i j = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, mapInt_apply]
    fin_cases i <;> fin_cases j <;> simp [Smat, a, b, c, d]
  have h11_eq : (conjT (mapInt Smat * M)⁻¹).1 1 1 = -Complex.I * (conjT M⁻¹).1 1 1 := by
    rw [h11', h11]
    simp only [hSM, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue]
    push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have h01_eq : (conjT (mapInt Smat * M)⁻¹).1 0 1 = -Complex.I * (conjT M⁻¹).1 0 1 := by
    rw [h01', h01]
    simp only [hSM, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue]
    push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hI : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  have hIpow : (-Complex.I : ℂ) ^ (-((142 : ℕ) : ℤ)) = -1 := by
    rw [_root_.zpow_neg, zpow_natCast]
    have h142 : (-Complex.I : ℂ) ^ 142 = -1 := by
      have : (-Complex.I : ℂ) ^ 142 = ((-Complex.I) ^ 2) ^ 71 := by ring
      rw [this, show (-Complex.I : ℂ) ^ 2 = -1 by simp]
      norm_num
    rw [h142]; norm_num
  simp only [phi, pow_one]
  rw [h11_eq, h01_eq, mul_div_mul_left _ _ hI, mul_zpow, hIpow]
  ring

private lemma left_avg_eq_zero (g : SpecialLinearGroup (Fin 2) ℝ) :
    (∑' γ : gammaSL2Z, phi 142 1 (γ.1 * g)) = 0 := by
  let γ₀ : gammaSL2Z := ⟨mapInt Smat, Smat, rfl⟩
  have h1 : (∑' γ : gammaSL2Z, phi 142 1 (γ.1 * g)) =
      ∑' γ : gammaSL2Z, phi 142 1 ((γ₀ * γ).1 * g) :=
    ((Equiv.mulLeft γ₀).tsum_eq fun γ => phi 142 1 (γ.1 * g)).symm
  have h2 : (∑' γ : gammaSL2Z, phi 142 1 ((γ₀ * γ).1 * g)) =
      -(∑' γ : gammaSL2Z, phi 142 1 (γ.1 * g)) := by
    rw [← tsum_neg]
    exact tsum_congr fun γ => by
      change phi 142 1 (mapInt Smat * γ.1 * g) = -phi 142 1 (γ.1 * g)
      rw [mul_assoc, phi_mul_S]
  have h3 := h1.trans h2
  have h4 : (2 : ℂ) * (∑' γ : gammaSL2Z, phi 142 1 (γ.1 * g)) = 0 := by
    linear_combination h3
  exact (mul_eq_zero.mp h4).resolve_left two_ne_zero

/-! ### Right average is nonzero at `g = diag(101/100, 100/101)` -/

private lemma am_gm_four {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    x * y * z * w ≤ ((x + y + z + w) / 4) ^ 4 := by
  have h1 : 4 * (x * y) ≤ (x + y) ^ 2 := by nlinarith [sq_nonneg (x - y)]
  have h2 : 4 * (z * w) ≤ (z + w) ^ 2 := by nlinarith [sq_nonneg (z - w)]
  have h3 : 4 * ((x + y) * (z + w)) ≤ (x + y + z + w) ^ 2 := by nlinarith [sq_nonneg (x + y - z - w)]
  have h12 : 16 * (x * y * z * w) ≤ ((x + y) * (z + w)) ^ 2 := by
    have : 16 * (x * y * z * w) = (4 * (x * y)) * (4 * (z * w)) := by ring
    rw [this, mul_pow]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have h3sq : 16 * ((x + y) * (z + w)) ^ 2 ≤ (x + y + z + w) ^ 4 := by
    have : (x + y + z + w) ^ 4 = ((x + y + z + w) ^ 2) ^ 2 := by ring
    rw [this]
    have : 16 * ((x + y) * (z + w)) ^ 2 = (4 * ((x + y) * (z + w))) ^ 2 := by ring
    rw [this]
    exact pow_le_pow_left₀ (by positivity) h3 2
  nlinarith

private lemma summable_and_tsum_f1D :
    let r : ℝ := 101 / 100
    let f : ℤ → ℝ := fun k => (r⁻¹ ^ 2 * (k : ℝ) ^ 2 + 1 / 2)⁻¹
    Summable f ∧ (∑' k : ℤ, f k) ≤ 7 := by
  intro r f
  have hf_nn : ∀ k : ℤ, 0 ≤ f k := fun k => by positivity
  have hf_even : ∀ k : ℤ, f (-k) = f k := fun k => by simp [f]
  have htele : HasSum (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity)]
    have hpart : ∀ N : ℕ, (∑ n ∈ Finset.range N, 1 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))) =
        1 - 1 / ((N + 1 : ℕ) : ℝ) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        have h2 : ((N + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        have hdiff : ((N + 2 : ℕ) : ℝ) - ((N + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
        field_simp [h1, h2]
        push_cast; ring
    simp_rw [hpart]
    have h0 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / ((N + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      have ht : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [Nat.cast_add, Nat.cast_one] using ht
    simpa using tendsto_const_nhds.sub h0
  have hdom_pos : ∀ n : ℕ, f (↑(n + 2)) ≤ r ^ 2 * (1 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))) := by
    intro n
    have hr : 0 < r := by norm_num [r]
    have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < r⁻¹ ^ 2 * ((↑(n + 2) : ℤ) : ℝ) ^ 2 + 1 / 2 := by positivity
    have hle : r⁻¹ ^ 2 * (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) ≤
        r⁻¹ ^ 2 * ((↑(n + 2) : ℤ) : ℝ) ^ 2 + 1 / 2 := by
      have hsq : ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by
        nlinarith [show ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ _]
      have : ((↑(n + 2) : ℤ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by norm_cast
      rw [this]; nlinarith [sq_nonneg r⁻¹]
    calc f (↑(n + 2))
        ≤ (r⁻¹ ^ 2 * (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)))⁻¹ := inv_anti₀ (by positivity) hle
      _ = r ^ 2 * (1 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))) := by
          field_simp [hr.ne', h1.ne']
  have hsum_tail : Summable (fun n : ℕ => f (↑(n + 2))) :=
    Summable.of_nonneg_of_le (fun n => hf_nn _) hdom_pos (htele.summable.mul_left (r ^ 2))
  have htsum_tail : (∑' n : ℕ, f (↑(n + 2))) ≤ r ^ 2 := by
    calc (∑' n : ℕ, f (↑(n + 2)))
        ≤ ∑' n : ℕ, r ^ 2 * (1 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))) :=
          hsum_tail.tsum_le_tsum hdom_pos (htele.summable.mul_left (r ^ 2))
      _ = r ^ 2 * 1 := by rw [tsum_mul_left, htele.tsum_eq]
      _ = r ^ 2 := mul_one _
  have hsum_nat1 : Summable (fun n : ℕ => f (↑(n + 1))) :=
    (summable_nat_add_iff 1).mp (by simpa [add_assoc] using hsum_tail)
  have htsum_nat1 : (∑' n : ℕ, f (↑(n + 1))) ≤ f 1 + r ^ 2 := by
    rw [hsum_nat1.tsum_eq_zero_add]
    have heq : (∑' n : ℕ, f (↑(n + 1 + 1))) = ∑' n : ℕ, f (↑(n + 2)) := rfl
    have h01 : f ((0 + 1 : ℕ) : ℤ) = f 1 := by norm_num
    rw [heq, h01]; linarith
  have hsum_nat : Summable (fun n : ℕ => f (n : ℤ)) :=
    (summable_nat_add_iff 1).mp hsum_nat1
  have htsum_nat : (∑' n : ℕ, f (n : ℤ)) = f 0 + ∑' n : ℕ, f (↑(n + 1)) := by
    rw [hsum_nat.tsum_eq_zero_add]; rfl
  have hsum_neg : Summable (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ))) := by
    have : (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ))) = fun n : ℕ => f (↑(n + 1)) := by
      ext n; exact hf_even _
    rw [this]; exact hsum_nat1
  let fpos : ℤ → ℝ := fun k => if 0 ≤ k then f k else 0
  let fneg : ℤ → ℝ := fun k => if 0 ≤ k then 0 else f k
  have hhas_pos : HasSum fpos (∑' n : ℕ, f (n : ℤ)) := by
    refine (Function.Injective.hasSum_iff (f := fpos) (g := (Nat.cast : ℕ → ℤ))
      Nat.cast_injective ?_).mp ?_
    · intro k hk
      have hlt : ¬ (0 : ℤ) ≤ k := fun h0 => hk ⟨k.toNat, Int.toNat_of_nonneg h0⟩
      simp [fpos, hlt]
    · have hpos_eq : fpos ∘ (Nat.cast : ℕ → ℤ) = fun n : ℕ => f (n : ℤ) := by
        ext n; dsimp only [Function.comp_def, fpos]; exact if_pos (Int.natCast_nonneg n)
      rw [hpos_eq]; exact hsum_nat.hasSum
  have hhas_neg : HasSum fneg (∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))) := by
    have hinj : Function.Injective (fun n : ℕ => -((n + 1 : ℕ) : ℤ)) := fun a b h => by
      have : (a : ℤ) + 1 = (b : ℤ) + 1 := by push_cast at h; linarith
      omega
    refine (Function.Injective.hasSum_iff (f := fneg) (g := fun n : ℕ => -((n + 1 : ℕ) : ℤ))
      hinj ?_).mp ?_
    · intro k hk
      have hge : (0 : ℤ) ≤ k := by
        by_contra hlt
        refine hk ⟨(-k - 1).toNat, ?_⟩
        dsimp only; omega
      simp [fneg, hge]
    · have heq : fneg ∘ (fun n : ℕ => -((n + 1 : ℕ) : ℤ)) = fun n : ℕ => f (-((n + 1 : ℕ) : ℤ)) := by
        ext n; dsimp only [Function.comp_def, fneg]; exact if_neg (by omega)
      rw [heq]; exact hsum_neg.hasSum
  have hhas_all : HasSum f ((∑' n : ℕ, f (n : ℤ)) + ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))) := by
    have hadd := hhas_pos.add hhas_neg
    rwa [show (fun k => fpos k + fneg k) = f by ext k; by_cases h : 0 ≤ k <;> simp [fpos, fneg, h]] at hadd
  refine ⟨hhas_all.summable, ?_⟩
  rw [hhas_all.tsum_eq, htsum_nat]
  have hneg_eq : (∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))) = ∑' n : ℕ, f (↑(n + 1)) :=
    tsum_congr fun n => hf_even _
  rw [hneg_eq]
  have hf0 : f 0 = 2 := by norm_num [f]
  have hf1 : f 1 ≤ 10201 / 10000 := by norm_num [f, r]
  have hr2 : r ^ 2 = 10201 / 10000 := by norm_num [r]
  rw [hf0]; rw [hr2] at htsum_nat1
  linarith [htsum_nat1, hf1]

private noncomputable def g0Mat : SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![(101 / 100 : ℝ), 0; 0, (101 / 100 : ℝ)⁻¹], by norm_num⟩

private noncomputable def S4Set : Finset gammaSL2Z :=
  {⟨mapInt 1, 1, rfl⟩, ⟨mapInt (-1), -1, rfl⟩, ⟨mapInt Smat, Smat, rfl⟩, ⟨mapInt (-Smat), -Smat, rfl⟩}

private lemma S4_card_and_vals :
    S4Set.card = 4 ∧
    ∀ γ ∈ S4Set, phi 142 1 (g0Mat * γ.1) =
      -((((((101 / 100 : ℝ) + (101 / 100 : ℝ)⁻¹) / 2)⁻¹ ^ 142 *
        (((101 / 100 : ℝ) - (101 / 100 : ℝ)⁻¹) / ((101 / 100 : ℝ) + (101 / 100 : ℝ)⁻¹)) : ℝ) : ℂ)) := by
  let r : ℝ := 101 / 100
  let γ1 : gammaSL2Z := ⟨mapInt 1, 1, rfl⟩
  let γ2 : gammaSL2Z := ⟨mapInt (-1), -1, rfl⟩
  let γ3 : gammaSL2Z := ⟨mapInt Smat, Smat, rfl⟩
  let γ4 : gammaSL2Z := ⟨mapInt (-Smat), -Smat, rfl⟩
  have hval1 : phi 142 1 (g0Mat * γ1.1) =
      -((((((r + r⁻¹) / 2)⁻¹ ^ 142 * ((r - r⁻¹) / (r + r⁻¹)) : ℝ) : ℂ))) := by
    have hm : (g0Mat * γ1.1 : SpecialLinearGroup (Fin 2) ℝ) = g0Mat := by
      simp [γ1, mapInt]
    rw [hm]
    obtain ⟨h11, h01⟩ := conjT_inv_entries g0Mat
    have h11' : (conjT g0Mat⁻¹).1 1 1 = ((r + r⁻¹ : ℝ) : ℂ) / 2 := by
      simpa [g0Mat, r] using h11
    have h01' : (conjT g0Mat⁻¹).1 0 1 = ((r⁻¹ - r : ℝ) : ℂ) / 2 := by
      simpa [g0Mat, r] using h01
    simp only [phi, pow_one, h11', h01', _root_.zpow_neg, zpow_natCast]
    push_cast
    have hsum_ne : ((r : ℂ) + (r : ℂ)⁻¹) ≠ 0 := by norm_cast; norm_num [r]
    field_simp [hsum_ne]; ring
  have hneg_phi : ∀ M : SpecialLinearGroup (Fin 2) ℝ, phi 142 1 (-M) = phi 142 1 M := by
    intro M
    obtain ⟨h11, h01⟩ := conjT_inv_entries (-M)
    obtain ⟨h11', h01'⟩ := conjT_inv_entries M
    have h1 : (conjT (-M)⁻¹).1 1 1 = -(conjT M⁻¹).1 1 1 := by
      rw [h11, h11']; simp; ring
    have h0 : (conjT (-M)⁻¹).1 0 1 = -(conjT M⁻¹).1 0 1 := by
      rw [h01, h01']; simp; ring
    simp only [phi, pow_one, h1, h0, neg_div_neg_eq, _root_.zpow_neg, zpow_natCast]
    rw [show (-(conjT M⁻¹).1 1 1) ^ 142 = ((conjT M⁻¹).1 1 1) ^ 142 by rw [neg_pow]; norm_num]
  have hval2 : phi 142 1 (g0Mat * γ2.1) = phi 142 1 (g0Mat * γ1.1) := by
    have hm : (g0Mat * γ2.1 : SpecialLinearGroup (Fin 2) ℝ) = -g0Mat := by
      ext i j
      change (g0Mat.1 * (mapInt (-1)).1) i j = -(g0Mat.1 i j)
      simp only [Matrix.mul_apply, Fin.sum_univ_two, mapInt_apply]
      have hneg1 : ∀ a b : Fin 2, ((-1 : SpecialLinearGroup (Fin 2) ℤ).1 a b : ℝ) =
          -((1 : Matrix (Fin 2) (Fin 2) ℝ) a b) := fun a b => by
        change ((-(1 : Matrix (Fin 2) (Fin 2) ℤ) a b : ℤ) : ℝ) = _
        fin_cases a <;> fin_cases b <;> simp
      simp only [hneg1]; fin_cases i <;> fin_cases j <;> simp [g0Mat, Matrix.one_apply]
    have hm1 : (g0Mat * γ1.1 : SpecialLinearGroup (Fin 2) ℝ) = g0Mat := by simp [γ1, mapInt]
    rw [hm, hm1, hneg_phi]
  have hval3 : phi 142 1 (g0Mat * γ3.1) = phi 142 1 (g0Mat * γ1.1) := by
    have hm : (g0Mat * γ3.1 : SpecialLinearGroup (Fin 2) ℝ).1 = !![0, -r; r⁻¹, 0] := by
      ext i j
      change (g0Mat.1 * (mapInt Smat).1) i j = _
      simp only [Matrix.mul_apply, Fin.sum_univ_two, mapInt_apply]
      fin_cases i <;> fin_cases j <;> simp [g0Mat, Smat, r]
    obtain ⟨h11, h01⟩ := conjT_inv_entries (g0Mat * γ3.1)
    obtain ⟨h11', h01'⟩ := conjT_inv_entries g0Mat
    have h11_eq : (conjT (g0Mat * γ3.1)⁻¹).1 1 1 = -Complex.I * (conjT g0Mat⁻¹).1 1 1 := by
      rw [h11, h11', hm]
      simp only [g0Mat, r, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
      push_cast; ring_nf
    have h01_eq : (conjT (g0Mat * γ3.1)⁻¹).1 0 1 = Complex.I * (conjT g0Mat⁻¹).1 0 1 := by
      rw [h01, h01', hm]
      simp only [g0Mat, r, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
      push_cast; ring_nf
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hIpow : (-Complex.I : ℂ) ^ (-((142 : ℕ) : ℤ)) = -1 := by
      rw [_root_.zpow_neg, zpow_natCast]
      have : (-Complex.I : ℂ) ^ 142 = ((-Complex.I) ^ 2) ^ 71 := by ring
      rw [this, show (-Complex.I : ℂ) ^ 2 = -1 by simp]; norm_num
    have hm1 : (g0Mat * γ1.1 : SpecialLinearGroup (Fin 2) ℝ) = g0Mat := by simp [γ1, mapInt]
    rw [hm1]; simp only [phi, pow_one, h11_eq, h01_eq]
    rw [mul_zpow, hIpow, show Complex.I * (conjT g0Mat⁻¹).1 0 1 / (-Complex.I * (conjT g0Mat⁻¹).1 1 1) =
      -((conjT g0Mat⁻¹).1 0 1 / (conjT g0Mat⁻¹).1 1 1) by
      rw [neg_mul, div_neg, mul_div_mul_left _ _ hI]]
    ring
  have hval4 : phi 142 1 (g0Mat * γ4.1) = phi 142 1 (g0Mat * γ3.1) := by
    have hm : (g0Mat * γ4.1 : SpecialLinearGroup (Fin 2) ℝ) = -(g0Mat * γ3.1) := by
      ext i j
      change (g0Mat.1 * (mapInt (-Smat)).1) i j = -((g0Mat.1 * (mapInt Smat).1) i j)
      simp only [Matrix.mul_apply, Fin.sum_univ_two, mapInt_apply]
      have hnegS : ∀ a b : Fin 2, ((-Smat : SpecialLinearGroup (Fin 2) ℤ).1 a b : ℝ) =
          -(Smat.1 a b : ℝ) := fun a b => by
        change ((-(Smat.1 a b) : ℤ) : ℝ) = _; simp
      simp only [hnegS]; ring
    rw [hm, hneg_phi]
  have hcard : S4Set.card = 4 := by
    have hne : ∀ A B : SpecialLinearGroup (Fin 2) ℤ, A ≠ B →
        (⟨mapInt A, A, rfl⟩ : gammaSL2Z) ≠ ⟨mapInt B, B, rfl⟩ :=
      fun A B hAB h => hAB (mapInt_inj (congr_arg Subtype.val h))
    have h12 : (1 : SpecialLinearGroup (Fin 2) ℤ) ≠ -1 := fun h => by
      have := congr_arg (fun X : SpecialLinearGroup (Fin 2) ℤ => X.1 0 0) h
      change (1 : ℤ) = -1 at this; omega
    have h13 : (1 : SpecialLinearGroup (Fin 2) ℤ) ≠ Smat := fun h => by
      have := congr_arg (fun X : SpecialLinearGroup (Fin 2) ℤ => X.1 0 0) h
      change (1 : ℤ) = 0 at this; omega
    have h14 : (1 : SpecialLinearGroup (Fin 2) ℤ) ≠ -Smat := fun h => by
      have := congr_arg (fun X : SpecialLinearGroup (Fin 2) ℤ => X.1 0 0) h
      change (1 : ℤ) = -0 at this; omega
    have h23 : (-1 : SpecialLinearGroup (Fin 2) ℤ) ≠ Smat := fun h => by
      have := congr_arg (fun X : SpecialLinearGroup (Fin 2) ℤ => X.1 0 0) h
      change (-1 : ℤ) = 0 at this; omega
    have h24 : (-1 : SpecialLinearGroup (Fin 2) ℤ) ≠ -Smat := fun h => by
      have := congr_arg (fun X : SpecialLinearGroup (Fin 2) ℤ => X.1 0 0) h
      change (-1 : ℤ) = -0 at this; omega
    have h34 : Smat ≠ -Smat := fun h => by
      have := congr_arg (fun X : SpecialLinearGroup (Fin 2) ℤ => X.1 1 0) h
      change (1 : ℤ) = -1 at this; omega
    simp [S4Set, hne _ _ h12, hne _ _ h13, hne _ _ h14, hne _ _ h23, hne _ _ h24, hne _ _ h34]
  refine ⟨hcard, fun γ hγ => ?_⟩
  simp only [S4Set, Finset.mem_insert, Finset.mem_singleton] at hγ
  rcases hγ with rfl | rfl | rfl | rfl
  · exact hval1
  · rw [hval2, hval1]
  · rw [hval3, hval1]
  · rw [hval4, hval3, hval1]

private lemma sl2z_sum_sq_ge3 (γ : gammaSL2Z) (hγ : γ ∉ S4Set) :
    let A := γ.2.choose
    (3 : ℤ) ≤ A.1 0 0 ^ 2 + A.1 0 1 ^ 2 + A.1 1 0 ^ 2 + A.1 1 1 ^ 2 := by
  let A := γ.2.choose
  have hA : mapInt A = γ.1 := γ.2.choose_spec
  let a : ℤ := A.1 0 0; let b : ℤ := A.1 0 1; let c : ℤ := A.1 1 0; let d : ℤ := A.1 1 1
  have hdet : a * d - b * c = 1 := by have := A.det_coe; rwa [det_fin_two] at this
  by_contra hlt
  push Not at hlt
  have hsq0 : (a - d) ^ 2 + (b + c) ^ 2 = 0 := by
    have h1 : (a - d) ^ 2 + (b + c) ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - 2 := by
      linear_combination -2 * hdet
    nlinarith [sq_nonneg (a - d), sq_nonneg (b + c)]
  have had : a = d := by nlinarith [sq_nonneg (a - d), sq_nonneg (b + c)]
  have hbc : b = -c := by nlinarith [sq_nonneg (a - d), sq_nonneg (b + c)]
  have h1 : a ^ 2 + c ^ 2 = 1 := by rw [had, hbc] at hdet; nlinarith
  have ha_cases : a = 0 ∨ a = 1 ∨ a = -1 := by
    have : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
    have : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    omega
  apply hγ
  simp only [S4Set, Finset.mem_insert, Finset.mem_singleton]
  rcases ha_cases with ha0 | ha1 | ham1
  · have hc_cases : c = 1 ∨ c = -1 := by
      rw [ha0] at h1
      rcases sq_eq_one_iff.mp (show c ^ 2 = 1 by linarith) with h | h <;> [left; right] <;> exact h
    rcases hc_cases with hc1 | hcm1
    · right; right; left
      apply Subtype.ext; rw [← hA]; congr 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [Smat, a, b, c, d] at * <;> omega
    · right; right; right
      apply Subtype.ext; rw [← hA]; congr 1
      ext i j
      change A.1 i j = -(Smat.1 i j)
      fin_cases i <;> fin_cases j <;> simp [Smat, a, b, c, d] at * <;> omega
  · have hc0 : c = 0 := by nlinarith
    left; apply Subtype.ext; rw [← hA]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d] at * <;> omega
  · have hc0 : c = 0 := by nlinarith
    right; left; apply Subtype.ext; rw [← hA]; congr 1
    ext i j
    change A.1 i j = -((1 : Matrix (Fin 2) (Fin 2) ℤ) i j)
    fin_cases i <;> fin_cases j <;> simp [a, b, c, d] at * <;> omega

private lemma D_core_bounds (γ : gammaSL2Z) :
    let r : ℝ := 101 / 100
    let f : ℤ → ℝ := fun k => (r⁻¹ ^ 2 * (k : ℝ) ^ 2 + 1 / 2)⁻¹
    let A := γ.2.choose
    let D : ℝ := ((r * A.1 0 0) ^ 2 + (r * A.1 0 1) ^ 2 +
      (r⁻¹ * A.1 1 0) ^ 2 + (r⁻¹ * A.1 1 1) ^ 2 + 2) / 4
    ‖phi 142 1 (g0Mat * γ.1)‖ ≤ D⁻¹ ^ 71 ∧ 1 ≤ D ∧
      (D ^ 4)⁻¹ ≤ f (A.1 0 0) * f (A.1 0 1) * f (A.1 1 0) * f (A.1 1 1) ∧
      (γ ∉ S4Set → (6 / 5 : ℝ) ≤ D) := by
  intro r f A D
  have hA : mapInt A = γ.1 := γ.2.choose_spec
  let a : ℤ := A.1 0 0; let b : ℤ := A.1 0 1; let c : ℤ := A.1 1 0; let d : ℤ := A.1 1 1
  have hM : (g0Mat * γ.1 : SpecialLinearGroup (Fin 2) ℝ).1 =
      !![r * a, r * b; r⁻¹ * c, r⁻¹ * d] := by
    ext i j
    change (g0Mat.1 * γ.1.1) i j = _
    rw [← hA]; simp only [Matrix.mul_apply, Fin.sum_univ_two, mapInt_apply]
    fin_cases i <;> fin_cases j <;> simp [g0Mat, r, a, b, c, d]
  have hbd := norm_phi_le (g0Mat * γ.1)
  simp only [hM, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue] at hbd
  have hD_ge : (r⁻¹ ^ 2 * (a : ℝ) ^ 2 + 1 / 2 + (r⁻¹ ^ 2 * (b : ℝ) ^ 2 + 1 / 2) +
      (r⁻¹ ^ 2 * (c : ℝ) ^ 2 + 1 / 2) + (r⁻¹ ^ 2 * (d : ℝ) ^ 2 + 1 / 2)) / 4 ≤ D := by
    have hr2 : r⁻¹ ^ 2 ≤ r ^ 2 := by norm_num [r]
    simp only [D, a, b, c, d]
    nlinarith [sq_nonneg (a : ℝ), sq_nonneg (b : ℝ), sq_nonneg (c : ℝ), sq_nonneg (d : ℝ)]
  have hD_ge1 : 1 ≤ D := by
    have hdet : (a : ℝ) * d - (b : ℝ) * c = 1 := by
      have := A.det_coe; rw [det_fin_two] at this; exact_mod_cast this
    have hrne : r ≠ 0 := by norm_num [r]
    have hrr : (r * a) * (r⁻¹ * d) - (r * b) * (r⁻¹ * c) = 1 := by
      calc (r * a) * (r⁻¹ * d) - (r * b) * (r⁻¹ * c)
          = (r * r⁻¹) * ((a : ℝ) * d - (b : ℝ) * c) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hrne, hdet, one_mul]
    simp only [D]
    nlinarith [sq_nonneg (r * a - r⁻¹ * d), sq_nonneg (r * b + r⁻¹ * c)]
  have hD4_inv : (D ^ 4)⁻¹ ≤ f a * f b * f c * f d := by
    have ham := am_gm_four (x := r⁻¹ ^ 2 * (a : ℝ) ^ 2 + 1 / 2) (y := r⁻¹ ^ 2 * (b : ℝ) ^ 2 + 1 / 2)
      (z := r⁻¹ ^ 2 * (c : ℝ) ^ 2 + 1 / 2) (w := r⁻¹ ^ 2 * (d : ℝ) ^ 2 + 1 / 2)
      (by positivity) (by positivity) (by positivity) (by positivity)
    have hD4 := ham.trans (pow_le_pow_left₀ (by positivity) hD_ge 4)
    calc (D ^ 4)⁻¹ ≤ ((r⁻¹ ^ 2 * (a : ℝ) ^ 2 + 1 / 2) * (r⁻¹ ^ 2 * (b : ℝ) ^ 2 + 1 / 2) *
          (r⁻¹ ^ 2 * (c : ℝ) ^ 2 + 1 / 2) * (r⁻¹ ^ 2 * (d : ℝ) ^ 2 + 1 / 2))⁻¹ :=
        inv_anti₀ (by positivity) hD4
      _ = f a * f b * f c * f d := by simp [f]; ring
  refine ⟨hbd, hD_ge1, hD4_inv, fun hγ => ?_⟩
  have h3r : (3 : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 + (c : ℝ) ^ 2 + (d : ℝ) ^ 2 := by
    exact_mod_cast sl2z_sum_sq_ge3 γ hγ
  have h1 : (r⁻¹ ^ 2 * 3 + 2) / 4 ≤ D := by nlinarith
  have h2 : (6 / 5 : ℝ) ≤ (r⁻¹ ^ 2 * 3 + 2) / 4 := by norm_num [r]
  linarith

private lemma summable_and_tsum_prod_four {f : ℤ → ℝ} (hf_nn : ∀ k, 0 ≤ f k) (hf_sum : Summable f) :
    Summable (fun p : ℤ × ℤ × ℤ × ℤ => f p.1 * f p.2.1 * f p.2.2.1 * f p.2.2.2) ∧
    (∑' p : ℤ × ℤ × ℤ × ℤ, f p.1 * f p.2.1 * f p.2.2.1 * f p.2.2.2) = (∑' k : ℤ, f k) ^ 4 := by
  let g2 : ℤ × ℤ → ℝ := fun p => f p.1 * f p.2
  have h2s : Summable g2 := Summable.mul_of_nonneg hf_sum hf_sum hf_nn hf_nn
  have h2nn : ∀ p, 0 ≤ g2 p := fun p => mul_nonneg (hf_nn _) (hf_nn _)
  let g3 : ℤ × (ℤ × ℤ) → ℝ := fun p => f p.1 * g2 p.2
  have h3s : Summable g3 := Summable.mul_of_nonneg hf_sum h2s hf_nn h2nn
  have h3nn : ∀ p, 0 ≤ g3 p := fun p => mul_nonneg (hf_nn _) (h2nn _)
  let g4 : ℤ × (ℤ × (ℤ × ℤ)) → ℝ := fun p => f p.1 * g3 p.2
  have h4s : Summable g4 := Summable.mul_of_nonneg hf_sum h3s hf_nn h3nn
  have heq : (fun p : ℤ × ℤ × ℤ × ℤ => f p.1 * f p.2.1 * f p.2.2.1 * f p.2.2.2) = g4 := by
    ext p; simp only [g4, g3, g2]; ring
  rw [heq]
  refine ⟨h4s, ?_⟩
  have h2 : (∑' p, g2 p) = (∑' k, f k) * (∑' k, f k) :=
    (tsum_mul_tsum_of_summable_norm hf_sum.norm hf_sum.norm).symm
  have h3 : (∑' p, g3 p) = (∑' k, f k) * (∑' p, g2 p) :=
    (tsum_mul_tsum_of_summable_norm hf_sum.norm h2s.norm).symm
  have h4 : (∑' p, g4 p) = (∑' k, f k) * (∑' p, g3 p) :=
    (tsum_mul_tsum_of_summable_norm hf_sum.norm h3s.norm).symm
  rw [h4, h3, h2]; ring

private lemma right_avg_ne_zero :
    ∃ g : SpecialLinearGroup (Fin 2) ℝ, (∑' γ : gammaSL2Z, phi 142 1 (g * γ.1)) ≠ 0 := by
  let r : ℝ := 101 / 100
  refine ⟨g0Mat, ?_⟩
  obtain ⟨hS4_card, hmain_val⟩ := S4_card_and_vals
  let f : ℤ → ℝ := fun k => (r⁻¹ ^ 2 * (k : ℝ) ^ 2 + 1 / 2)⁻¹
  let f4 : ℤ × ℤ × ℤ × ℤ → ℝ := fun p => f p.1 * f p.2.1 * f p.2.2.1 * f p.2.2.2
  obtain ⟨hf_sum, hf_le⟩ := summable_and_tsum_f1D
  obtain ⟨hf4_sum, hf4_eq⟩ := summable_and_tsum_prod_four (f := f) (fun _ => by positivity) hf_sum
  have hf4_tsum : (∑' p : ℤ × ℤ × ℤ × ℤ, f4 p) ≤ 7 ^ 4 := by
    rw [hf4_eq]; exact pow_le_pow_left₀ (tsum_nonneg fun _ => by positivity) hf_le 4
  let embed : gammaSL2Z → ℤ × ℤ × ℤ × ℤ := fun γ =>
    let A := γ.2.choose; (A.1 0 0, A.1 0 1, A.1 1 0, A.1 1 1)
  have hembed_inj : Function.Injective embed := fun x y hxy => by
    have hA : x.2.choose = y.2.choose := by
      ext i j; simp only [embed, Prod.mk.injEq] at hxy
      fin_cases i <;> fin_cases j <;> simp [hxy]
    exact Subtype.ext (by rw [← x.2.choose_spec, ← y.2.choose_spec, hA])
  have hnorm_all : ∀ γ : gammaSL2Z, ‖phi 142 1 (g0Mat * γ.1)‖ ≤ f4 (embed γ) := fun γ => by
    obtain ⟨hbd, hge1, hD4, _⟩ := D_core_bounds γ
    have hle1 : (_ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
    exact hbd.trans ((pow_le_pow_of_le_one (by positivity) hle1 (show 4 ≤ 71 by omega)).trans
      ((inv_pow _ 4).trans_le hD4))
  have hnorm_tail : ∀ γ : gammaSL2Z, γ ∉ S4Set →
      ‖phi 142 1 (g0Mat * γ.1)‖ ≤ (5 / 6 : ℝ) ^ 67 * f4 (embed γ) := fun γ hγ => by
    obtain ⟨hbd, _, hD4, h65⟩ := D_core_bounds γ
    have hinv := (inv_anti₀ (by norm_num) (h65 hγ)).trans_eq (show (6 / 5 : ℝ)⁻¹ = 5 / 6 by norm_num)
    have hsplit71 : (((101 / 100 * (γ.2.choose.1 0 0 : ℝ)) ^ 2 + (101 / 100 * (γ.2.choose.1 0 1 : ℝ)) ^ 2 +
        ((101 / 100 : ℝ)⁻¹ * (γ.2.choose.1 1 0 : ℝ)) ^ 2 + ((101 / 100 : ℝ)⁻¹ * (γ.2.choose.1 1 1 : ℝ)) ^ 2 + 2) / 4)⁻¹ ^ 71 =
      (((101 / 100 * (γ.2.choose.1 0 0 : ℝ)) ^ 2 + (101 / 100 * (γ.2.choose.1 0 1 : ℝ)) ^ 2 +
        ((101 / 100 : ℝ)⁻¹ * (γ.2.choose.1 1 0 : ℝ)) ^ 2 + ((101 / 100 : ℝ)⁻¹ * (γ.2.choose.1 1 1 : ℝ)) ^ 2 + 2) / 4)⁻¹ ^ 67 *
      ((((101 / 100 * (γ.2.choose.1 0 0 : ℝ)) ^ 2 + (101 / 100 * (γ.2.choose.1 0 1 : ℝ)) ^ 2 +
        ((101 / 100 : ℝ)⁻¹ * (γ.2.choose.1 1 0 : ℝ)) ^ 2 + ((101 / 100 : ℝ)⁻¹ * (γ.2.choose.1 1 1 : ℝ)) ^ 2 + 2) / 4) ^ 4)⁻¹ := by
      rw [show (71 : ℕ) = 67 + 4 by rfl, pow_add]; congr 1; exact inv_pow _ 4
    calc ‖phi 142 1 (g0Mat * γ.1)‖ ≤ _ := hbd
      _ = _ := hsplit71
      _ ≤ (5 / 6 : ℝ) ^ 67 * f4 (embed γ) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hinv 67) hD4 (by positivity) (by positivity)
  have hsum_f4_sub : Summable (fun γ : gammaSL2Z => f4 (embed γ)) :=
    hf4_sum.comp_injective hembed_inj
  have hsum_phi : Summable (fun γ : gammaSL2Z => phi 142 1 (g0Mat * γ.1)) :=
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_all hsum_f4_sub).of_norm
  have hsplit : (∑' γ : gammaSL2Z, phi 142 1 (g0Mat * γ.1)) =
      (∑ γ ∈ S4Set, phi 142 1 (g0Mat * γ.1)) +
        ∑' γ : gammaSL2Z, if γ ∈ S4Set then 0 else phi 142 1 (g0Mat * γ.1) := by
    rw [← hsum_phi.sum_add_tsum_compl (s := S4Set)]; congr 1
    let g_tail : gammaSL2Z → ℂ := fun γ => if γ ∈ S4Set then 0 else phi 142 1 (g0Mat * γ.1)
    have hsupp : Function.support g_tail ⊆ (S4Set : Set gammaSL2Z)ᶜ := by
      intro x hx hmem
      exact hx (if_pos (Finset.mem_coe.mp hmem))
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    exact tsum_congr fun ⟨γ, hγ⟩ => (if_neg (by simpa using hγ)).symm
  have hmain_gt : (3 / 100 : ℝ) < ‖∑ γ ∈ S4Set, phi 142 1 (g0Mat * γ.1)‖ := by
    rw [Finset.sum_congr rfl hmain_val, Finset.sum_const, hS4_card, nsmul_eq_mul,
      norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hbern : (99 / 100 : ℝ) ≤ ((r + r⁻¹) / 2)⁻¹ ^ 142 := by
      have h1 : ((r + r⁻¹) / 2)⁻¹ = 1 + (-1 / 20201) := by norm_num [r]
      rw [h1]; linarith [one_add_mul_le_pow (show (-2 : ℝ) ≤ -1 / 20201 by norm_num) 142]
    have hfrac : (201 / 20201 : ℝ) = (r - r⁻¹) / (r + r⁻¹) := by norm_num [r]
    have h4 : ‖((4 : ℕ) : ℂ)‖ = 4 := by norm_num
    rw [h4, ← hfrac]; nlinarith
  have htail_lt : ‖∑' γ : gammaSL2Z, if γ ∈ S4Set then 0 else phi 142 1 (g0Mat * γ.1)‖ < 2 / 100 := by
    have hdom_tail : ∀ γ : gammaSL2Z,
        ‖if γ ∈ S4Set then (0 : ℂ) else phi 142 1 (g0Mat * γ.1)‖ ≤ (5 / 6 : ℝ) ^ 67 * f4 (embed γ) :=
      fun γ => by
        by_cases h : γ ∈ S4Set
        · simp only [h, ↓reduceIte, norm_zero]; positivity
        · simp only [h, ↓reduceIte]; exact hnorm_tail γ h
    have hsum_tail_norm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom_tail (hsum_f4_sub.mul_left _)
    have hpow67 : (5 / 6 : ℝ) ^ 67 * 7 ^ 4 < 2 / 100 := by
      have h7 : (5 / 6 : ℝ) ^ 7 ≤ 2 / 7 := by norm_num
      have h4 : (5 / 6 : ℝ) ^ 4 ≤ 1 / 2 := by norm_num
      have hsplit67 : (5 / 6 : ℝ) ^ 67 = ((5 / 6 : ℝ) ^ 7) ^ 9 * (5 / 6 : ℝ) ^ 4 := by ring
      rw [hsplit67]
      have hle : ((5 / 6 : ℝ) ^ 7) ^ 9 * (5 / 6 : ℝ) ^ 4 ≤ (2 / 7 : ℝ) ^ 9 * (1 / 2) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) h7 9) h4 (by positivity) (by positivity)
      have hnum : (2 / 7 : ℝ) ^ 9 * (1 / 2) * 7 ^ 4 < 2 / 100 := by norm_num
      nlinarith
    calc ‖∑' γ : gammaSL2Z, if γ ∈ S4Set then 0 else phi 142 1 (g0Mat * γ.1)‖
        ≤ ∑' γ : gammaSL2Z, ‖if γ ∈ S4Set then (0 : ℂ) else phi 142 1 (g0Mat * γ.1)‖ :=
          norm_tsum_le_tsum_norm hsum_tail_norm
      _ ≤ ∑' γ : gammaSL2Z, (5 / 6 : ℝ) ^ 67 * f4 (embed γ) :=
          hsum_tail_norm.tsum_le_tsum hdom_tail (hsum_f4_sub.mul_left _)
      _ = (5 / 6 : ℝ) ^ 67 * ∑' γ : gammaSL2Z, f4 (embed γ) := tsum_mul_left
      _ ≤ (5 / 6 : ℝ) ^ 67 * ∑' p : ℤ × ℤ × ℤ × ℤ, f4 p :=
          mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj hf4_sum (fun _ => by positivity) hembed_inj) (by positivity)
      _ ≤ (5 / 6 : ℝ) ^ 67 * 7 ^ 4 := mul_le_mul_of_nonneg_left hf4_tsum (by positivity)
      _ < 2 / 100 := hpow67
  intro hzero
  rw [hsplit] at hzero
  have hnorm_eq : ‖∑ γ ∈ S4Set, phi 142 1 (g0Mat * γ.1)‖ =
      ‖∑' γ : gammaSL2Z, if γ ∈ S4Set then 0 else phi 142 1 (g0Mat * γ.1)‖ := by
    rw [eq_neg_of_add_eq_zero_left hzero, norm_neg]
  linarith

end OMA.P_mo_278649

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278649.main) := by
  intro h
  have hiff := h OMA.P_mo_278649.gammaSL2Z OMA.P_mo_278649.gamma_isLattice 142 1 (by omega)
  obtain ⟨g, hg⟩ := hiff.mpr OMA.P_mo_278649.right_avg_ne_zero
  exact hg (OMA.P_mo_278649.left_avg_eq_zero g)
