import OMAStatements.S_mo_402305

open MeasureTheory Set Filter Topology
open scoped ENNReal
open OMA.S_mo_402305

namespace OMA.P_mo_402305

/-! ### Part 1: Counterexample definitions and basic geometry of the 2D unit disk -/

private abbrev Ω : Set (Fin 2 → ℝ) := euclideanBall 2 1

private noncomputable def δ (t : ℝ) : ℝ :=
  (3 / 2 : ℝ) * (1 - t) ^ (2 / 3 : ℝ)

private noncomputable def φ₀ (x : Fin 2 → ℝ) : ℝ :=
  (x 0 + 5 / 2) ^ (-1 / 8 : ℝ)

private def fZero (_ : Fin 2 → ℝ) (_ : ℝ) : ℝ := 0

private noncomputable def VField : Fin 2 → (Fin 2 → ℝ) → ℝ → ℝ :=
  ![fun _ t => (1 - t) ^ (-1 / 3 : ℝ), fun _ _ => 0]

private noncomputable def φSol (x : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  ((x 0 + 1) + δ t) ^ (-1 / 8 : ℝ)

private noncomputable def gφSol : Fin 2 → (Fin 2 → ℝ) → ℝ → ℝ :=
  ![fun x t => -(1 / 8 : ℝ) * ((x 0 + 1) + δ t) ^ (-9 / 8 : ℝ), fun _ _ => 0]

private noncomputable def dtφSol (x : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  (1 / 8 : ℝ) * (1 - t) ^ (-1 / 3 : ℝ) * ((x 0 + 1) + δ t) ^ (-9 / 8 : ℝ)

private def openBox : Set (Fin 2 → ℝ) :=
  Set.pi Set.univ (fun _ : Fin 2 => Set.Ioo (-1 : ℝ) 1)

private def closedBox : Set (Fin 2 → ℝ) :=
  Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (-1 : ℝ) 1)

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  revert i; decide

private lemma mem_Ω_iff {x : Fin 2 → ℝ} : x ∈ Ω ↔ x 0 ^ 2 + x 1 ^ 2 < 1 := by
  simp [Ω, euclideanBall, Fin.sum_univ_two]

private lemma isOpen_Ω : IsOpen Ω := by
  have hcont : Continuous (fun x : Fin 2 → ℝ => x 0 ^ 2 + x 1 ^ 2) :=
    ((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)
  have heq : Ω = (fun x : Fin 2 → ℝ => x 0 ^ 2 + x 1 ^ 2) ⁻¹' Set.Iio 1 := by
    ext x; exact mem_Ω_iff
  rw [heq]
  exact isOpen_Iio.preimage hcont

private lemma measurableSet_Ω : MeasurableSet Ω := isOpen_Ω.measurableSet

private lemma Ω_subset_openBox : Ω ⊆ openBox := by
  intro x hx i _
  rw [mem_Ω_iff] at hx
  rcases fin2_cases i with rfl | rfl
  · constructor <;> nlinarith [sq_nonneg (x 1)]
  · constructor <;> nlinarith [sq_nonneg (x 0)]

private lemma openBox_subset_closedBox : openBox ⊆ closedBox := by
  intro x hx i hi
  exact Set.Ioo_subset_Icc_self (hx i hi)

private lemma Ω_subset_closedBox : Ω ⊆ closedBox :=
  Ω_subset_openBox.trans openBox_subset_closedBox

private lemma isCompact_closedBox : IsCompact closedBox :=
  isCompact_univ_pi fun _ => isCompact_Icc

private lemma mem_rect2_iff {I J : Set ℝ} {x : Fin 2 → ℝ} :
    x ∈ Set.pi Set.univ ![I, J] ↔ x 0 ∈ I ∧ x 1 ∈ J := by
  simp only [Set.mem_univ_pi]
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1⟩
  · rintro ⟨h0, h1⟩ i
    rcases fin2_cases i with rfl | rfl
    · simpa using h0
    · simpa using h1

private lemma volume_rect2 (I J : Set ℝ) :
    volume (Set.pi Set.univ ![I, J]) = volume I * volume J := by
  change (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) (Set.pi Set.univ ![I, J]) = _
  rw [Measure.pi_pi, Fin.prod_univ_two]
  simp

private lemma openBox_eq_rect :
    openBox = Set.pi Set.univ ![Set.Ioo (-1 : ℝ) 1, Set.Ioo (-1 : ℝ) 1] := by
  ext x
  rw [mem_rect2_iff]
  simp only [openBox, Set.mem_univ_pi]
  constructor
  · intro h; exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ i
    rcases fin2_cases i with rfl | rfl
    · exact h0
    · exact h1

private lemma volume_openBox : volume openBox = 4 := by
  rw [openBox_eq_rect, volume_rect2, Real.volume_Ioo]
  norm_num

private lemma volume_Ω_lt_top : volume Ω < ⊤ :=
  lt_of_le_of_lt (measure_mono Ω_subset_openBox) (by rw [volume_openBox]; exact ENNReal.ofNat_lt_top)

private lemma volume_Ω_prod_Ioo_lt_top {T : ℝ} : volume (Ω ×ˢ Set.Ioo 0 T) < ⊤ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top volume_Ω_lt_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)

private lemma volume_restrict_prod {α β : Type*} [MeasureSpace α] [MeasureSpace β]
    [SFinite (volume : Measure α)] [SFinite (volume : Measure β)]
    (s : Set α) (t : Set β) :
    (volume : Measure (α × β)).restrict (s ×ˢ t) =
      (volume.restrict s).prod (volume.restrict t) := by
  rw [Measure.volume_eq_prod]
  first | exact Measure.prod_restrict s t | exact (Measure.prod_restrict s t).symm

private lemma δ_pos {t : ℝ} (ht : t < 1) : 0 < δ t := by
  unfold δ
  positivity

private lemma δ_zero : δ 0 = 3 / 2 := by
  simp [δ]

private lemma δ_ge_rpow {t : ℝ} (ht : t < 1) : (1 - t) ^ (2 / 3 : ℝ) ≤ δ t := by
  have hpos : 0 ≤ (1 - t) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
  unfold δ
  linarith

private lemma δ_anti {s t : ℝ} (hs : s ≤ t) (ht : t < 1) : δ t ≤ δ s := by
  unfold δ
  gcongr

private lemma base_pos_of_mem_closedBox {x : Fin 2 → ℝ} (hx : x ∈ closedBox) {t : ℝ} (ht : t < 1) :
    0 < (x 0 + 1) + δ t := by
  have hx0 : -1 ≤ x 0 := (hx 0 (Set.mem_univ 0)).1
  linarith [δ_pos ht]

private lemma φSol_zero (x : Fin 2 → ℝ) : φSol x 0 = φ₀ x := by
  simp only [φSol, φ₀, δ_zero]
  congr 1; ring

private lemma hasDerivAt_δ {t : ℝ} (ht : t < 1) :
    HasDerivAt δ (-(1 - t) ^ (-1 / 3 : ℝ)) t := by
  have h1t : 0 < 1 - t := by linarith
  have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
    ((hasDerivAt_id t).const_sub (1 : ℝ)).congr_deriv (by ring)
  have hrp : HasDerivAt (fun u : ℝ => u ^ (2 / 3 : ℝ))
      ((2 / 3 : ℝ) * (1 - t) ^ ((2 / 3 : ℝ) - 1)) (1 - t) :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt h1t))
  have hcomp : HasDerivAt δ ((3 / 2 : ℝ) * (((2 / 3 : ℝ) * (1 - t) ^ ((2 / 3 : ℝ) - 1)) * (-1))) t :=
    (hrp.comp t hlin).const_mul (3 / 2 : ℝ)
  refine hcomp.congr_deriv ?_
  have hexp : (2 / 3 : ℝ) - 1 = -1 / 3 := by norm_num
  rw [hexp]; ring

private lemma hasDerivAt_φSol_x0 {x₀ x₁ t : ℝ} (hx₀ : -1 ≤ x₀) (ht : t < 1) :
    HasDerivAt (fun u : ℝ => φSol ![u, x₁] t) (gφSol 0 ![x₀, x₁] t) x₀ := by
  have hpos : 0 < (x₀ + 1) + δ t := by linarith [δ_pos ht]
  have hfn : (fun u : ℝ => φSol ![u, x₁] t) = fun u : ℝ => ((u + 1) + δ t) ^ (-1 / 8 : ℝ) := by
    funext u; simp [φSol]
  rw [hfn]
  have hlin : HasDerivAt (fun u : ℝ => (u + 1) + δ t) 1 x₀ :=
    ((hasDerivAt_id x₀).add_const (1 : ℝ)).add_const (δ t)
  have hrp : HasDerivAt (fun z : ℝ => z ^ (-1 / 8 : ℝ))
      ((-1 / 8 : ℝ) * ((x₀ + 1) + δ t) ^ ((-1 / 8 : ℝ) - 1)) ((x₀ + 1) + δ t) :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hpos))
  refine (hrp.comp x₀ hlin).congr_deriv ?_
  simp only [gφSol, Matrix.cons_val_zero]
  have hexp : (-1 / 8 : ℝ) - 1 = -9 / 8 := by norm_num
  rw [hexp]; ring

private lemma hasDerivAt_φSol_t {x : Fin 2 → ℝ} (hx₀ : -1 ≤ x 0) {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s : ℝ => φSol x s) (dtφSol x t) t := by
  have hpos : 0 < (x 0 + 1) + δ t := by linarith [δ_pos ht]
  have hinner : HasDerivAt (fun s : ℝ => (x 0 + 1) + δ s) (-(1 - t) ^ (-1 / 3 : ℝ)) t :=
    (hasDerivAt_δ ht).const_add (x 0 + 1)
  have hrp : HasDerivAt (fun z : ℝ => z ^ (-1 / 8 : ℝ))
      ((-1 / 8 : ℝ) * ((x 0 + 1) + δ t) ^ ((-1 / 8 : ℝ) - 1)) ((x 0 + 1) + δ t) :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hpos))
  refine (hrp.comp t hinner).congr_deriv ?_
  simp only [dtφSol]
  have hexp : (-1 / 8 : ℝ) - 1 = -9 / 8 := by norm_num
  rw [hexp]; ring

private lemma sum_V_mul_gφ (x : Fin 2 → ℝ) (s : ℝ) :
    (∑ i : Fin 2, VField i x s * gφSol i x s) = -dtφSol x s := by
  simp only [Fin.sum_univ_two, VField, gφSol, dtφSol, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, add_zero]
  ring

/-! ### Part 2: 2D box integrals and smooth spatial integration by parts on `Ω` -/

private lemma preimage_finTwoArrow_symm_rect (I J : Set ℝ) :
    (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).symm ⁻¹'
      (Set.pi Set.univ ![I, J]) = I ×ˢ J := by
  ext ⟨a, b⟩
  rw [Set.mem_preimage, MeasurableEquiv.finTwoArrow_symm_apply, mem_rect2_iff]
  simp

private lemma setIntegral_rect {I J : Set ℝ} {F : (Fin 2 → ℝ) → ℝ}
    (hF : IntegrableOn F (Set.pi Set.univ ![I, J]) volume) :
    (∫ x in Set.pi Set.univ ![I, J], F x) =
      ∫ a in I, ∫ b in J, F ![a, b] := by
  have hmp : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).symm
      volume volume := (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  have h1 : (∫ x in Set.pi Set.univ ![I, J], F x) =
      ∫ p in I ×ˢ J, F ![p.1, p.2] := by
    rw [← preimage_finTwoArrow_symm_rect I J]
    have hpre := hmp.setIntegral_preimage_emb (MeasurableEquiv.finTwoArrow.symm.measurableEmbedding)
      F (Set.pi Set.univ ![I, J])
    simpa [MeasurableEquiv.finTwoArrow_symm_apply] using hpre.symm
  rw [h1, volume_restrict_prod]
  have hF' : Integrable (fun p : ℝ × ℝ => F ![p.1, p.2])
      ((volume.restrict I).prod (volume.restrict J)) := by
    rw [← volume_restrict_prod, ← preimage_finTwoArrow_symm_rect I J]
    have := (hmp.integrableOn_comp_preimage (MeasurableEquiv.finTwoArrow.symm.measurableEmbedding)).mpr hF
    simpa [IntegrableOn, Function.comp_def, MeasurableEquiv.finTwoArrow_symm_apply] using this
  exact MeasureTheory.integral_prod _ hF'

private lemma setLIntegral_rect {I J : Set ℝ} {F : (Fin 2 → ℝ) → ℝ≥0∞}
    (hF : AEMeasurable F (volume.restrict (Set.pi Set.univ ![I, J]))) :
    (∫⁻ x in Set.pi Set.univ ![I, J], F x) =
      ∫⁻ a in I, ∫⁻ b in J, F ![a, b] := by
  have hmp : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).symm
      volume volume := (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  have h1 : (∫⁻ x in Set.pi Set.univ ![I, J], F x) =
      ∫⁻ p in I ×ˢ J, F ![p.1, p.2] := by
    rw [← preimage_finTwoArrow_symm_rect I J]
    have hpre := hmp.setLIntegral_comp_preimage_emb
      (MeasurableEquiv.finTwoArrow.symm.measurableEmbedding) F (Set.pi Set.univ ![I, J])
    simpa [MeasurableEquiv.finTwoArrow_symm_apply] using hpre.symm
  rw [h1, volume_restrict_prod]
  have hF' : AEMeasurable (fun p : ℝ × ℝ => F ![p.1, p.2])
      ((volume.restrict I).prod (volume.restrict J)) := by
    rw [← volume_restrict_prod]
    have hpre_meas := hmp.restrict_preimage_emb (MeasurableEquiv.finTwoArrow.symm.measurableEmbedding)
      (Set.pi Set.univ ![I, J])
    rw [preimage_finTwoArrow_symm_rect] at hpre_meas
    simpa [Function.comp_def, MeasurableEquiv.finTwoArrow_symm_apply] using
      hF.comp_quasiMeasurePreserving hpre_meas.quasiMeasurePreserving
  exact MeasureTheory.lintegral_prod _ hF'

private lemma memLp_two_of_continuousOn_closedBox {u : (Fin 2 → ℝ) → ℝ}
    (hu : ContinuousOn u closedBox) : MemLp u 2 (volume.restrict Ω) := by
  obtain ⟨C, hC⟩ := isCompact_closedBox.exists_bound_of_continuousOn hu
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [volume_Ω_lt_top]⟩
  refine MemLp.of_bound
    ((hu.mono Ω_subset_closedBox).aestronglyMeasurable measurableSet_Ω) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ω] with x hx
  exact hC x (Ω_subset_closedBox hx)

private lemma fderiv_eq_zero_of_not_mem_Ω {ψ : (Fin 2 → ℝ) → ℝ}
    (hsupp : tsupport ψ ⊆ Ω) {x : Fin 2 → ℝ} (hx : x ∉ Ω) :
    fderiv ℝ ψ x = 0 := by
  have hopen : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport ψ).isOpen_compl
  have hmem : x ∈ (tsupport ψ)ᶜ := fun h => hx (hsupp h)
  have hev : ψ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hopen.mem_nhds hmem] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [hev.fderiv_eq]
  simp

private lemma hasDerivAt_coord0 (ψ : (Fin 2 → ℝ) → ℝ) (hψ : Differentiable ℝ ψ) (x₀ x₁ : ℝ) :
    HasDerivAt (fun t : ℝ => ψ ![t, x₁]) (fderiv ℝ ψ ![x₀, x₁] (Pi.single 0 1)) x₀ := by
  have hpath : HasDerivAt (fun t : ℝ => (![t, x₁] : Fin 2 → ℝ)) (Pi.single 0 1) x₀ := by
    rw [hasDerivAt_pi]
    intro i
    rcases fin2_cases i with rfl | rfl
    · exact (hasDerivAt_id x₀).congr_deriv (by simp)
    · exact (hasDerivAt_const x₀ x₁).congr_deriv (by simp)
  exact (hψ ![x₀, x₁]).hasFDerivAt.comp_hasDerivAt x₀ hpath

private lemma hasDerivAt_coord1 (ψ : (Fin 2 → ℝ) → ℝ) (hψ : Differentiable ℝ ψ) (x₀ x₁ : ℝ) :
    HasDerivAt (fun t : ℝ => ψ ![x₀, t]) (fderiv ℝ ψ ![x₀, x₁] (Pi.single 1 1)) x₁ := by
  have hpath : HasDerivAt (fun t : ℝ => (![x₀, t] : Fin 2 → ℝ)) (Pi.single 1 1) x₁ := by
    rw [hasDerivAt_pi]
    intro i
    rcases fin2_cases i with rfl | rfl
    · exact (hasDerivAt_const x₁ x₀).congr_deriv (by simp)
    · exact (hasDerivAt_id x₁).congr_deriv (by simp)
  exact (hψ ![x₀, x₁]).hasFDerivAt.comp_hasDerivAt x₁ hpath

/-- Any function `u` that is `C¹` on the closed square `[-1, 1]²` has weak gradient `![g₀, g₁]`
on the unit disk `Ω ⊂ [-1, 1]²`. -/
private lemma isWeakGrad_of_C1_on_closedBox {u g₀ g₁ : (Fin 2 → ℝ) → ℝ}
    (hu : ContinuousOn u closedBox)
    (hg₀ : ContinuousOn g₀ closedBox)
    (hg₁ : ContinuousOn g₁ closedBox)
    (hd₀ : ∀ x₀ ∈ Set.Icc (-1 : ℝ) 1, ∀ x₁ ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ => u ![t, x₁]) (g₀ ![x₀, x₁]) x₀)
    (hd₁ : ∀ x₀ ∈ Set.Ioo (-1 : ℝ) 1, ∀ x₁ ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ => u ![x₀, t]) (g₁ ![x₀, x₁]) x₁) :
    IsWeakGrad Ω u ![g₀, g₁] := by
  refine ⟨memLp_two_of_continuousOn_closedBox hu, ?_, ?_⟩
  · intro i
    rcases fin2_cases i with rfl | rfl
    · exact memLp_two_of_continuousOn_closedBox hg₀
    · exact memLp_two_of_continuousOn_closedBox hg₁
  · intro ψ hψ_cd _ hsupp i
    have hψ_diff : Differentiable ℝ ψ := hψ_cd.differentiable (by simp)
    have hψ_cont : Continuous ψ := hψ_cd.continuous
    have hfderiv_cont : Continuous (fun x => fderiv ℝ ψ x (Pi.single i 1)) :=
      (hψ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hψ_zero : ∀ x, x ∉ Ω → ψ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp h))
    have hLHS_eq : (∫ x in Ω, u x * fderiv ℝ ψ x (Pi.single i 1)) =
        ∫ x in openBox, u x * fderiv ℝ ψ x (Pi.single i 1) := by
      symm
      apply MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet Ω_subset_openBox
      filter_upwards with x hx
      rw [fderiv_eq_zero_of_not_mem_Ω hsupp hx.2, zero_apply, mul_zero]
    have hRHS_eq : (∫ x in Ω, ![g₀, g₁] i x * ψ x) =
        ∫ x in openBox, ![g₀, g₁] i x * ψ x := by
      symm
      apply MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet Ω_subset_openBox
      filter_upwards with x hx
      rw [hψ_zero x hx.2, mul_zero]
    rw [hLHS_eq, hRHS_eq, openBox_eq_rect]
    have hIntL : IntegrableOn (fun x => u x * fderiv ℝ ψ x (Pi.single i 1))
        (Set.pi Set.univ ![Set.Ioo (-1 : ℝ) 1, Set.Ioo (-1 : ℝ) 1]) volume := by
      rw [← openBox_eq_rect]
      have hcont : ContinuousOn (fun x => u x * fderiv ℝ ψ x (Pi.single i 1)) closedBox :=
        hu.mul hfderiv_cont.continuousOn
      exact (hcont.integrableOn_compact isCompact_closedBox).mono_set openBox_subset_closedBox
    have hIntR : IntegrableOn (fun x => ![g₀, g₁] i x * ψ x)
        (Set.pi Set.univ ![Set.Ioo (-1 : ℝ) 1, Set.Ioo (-1 : ℝ) 1]) volume := by
      rw [← openBox_eq_rect]
      have hg_cont : ContinuousOn (![g₀, g₁] i) closedBox := by
        rcases fin2_cases i with rfl | rfl <;> assumption
      exact ((hg_cont.mul hψ_cont.continuousOn).integrableOn_compact isCompact_closedBox).mono_set
        openBox_subset_closedBox
    rw [setIntegral_rect hIntL, setIntegral_rect hIntR]
    rcases fin2_cases i with rfl | rfl
    · -- i = 0: swap so `x₀` is the inner integral, then apply 1D IBP on `(-1)..1`
      simp only [Matrix.cons_val_zero]
      have hIntL_prod : Integrable (fun p : ℝ × ℝ => u ![p.1, p.2] * fderiv ℝ ψ ![p.1, p.2] (Pi.single 0 1))
          ((volume.restrict (Set.Ioo (-1 : ℝ) 1)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 1))) := by
        have hmp := (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
        rw [← volume_restrict_prod, ← preimage_finTwoArrow_symm_rect]
        simpa [IntegrableOn, Function.comp_def, MeasurableEquiv.finTwoArrow_symm_apply] using
          (hmp.integrableOn_comp_preimage (MeasurableEquiv.finTwoArrow.symm.measurableEmbedding)).mpr hIntL
      have hIntR_prod : Integrable (fun p : ℝ × ℝ => g₀ ![p.1, p.2] * ψ ![p.1, p.2])
          ((volume.restrict (Set.Ioo (-1 : ℝ) 1)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 1))) := by
        have hmp := (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
        rw [← volume_restrict_prod, ← preimage_finTwoArrow_symm_rect]
        simpa [IntegrableOn, Function.comp_def, MeasurableEquiv.finTwoArrow_symm_apply] using
          (hmp.integrableOn_comp_preimage (MeasurableEquiv.finTwoArrow.symm.measurableEmbedding)).mpr hIntR
      have hLswap : (∫ a in Set.Ioo (-1 : ℝ) 1, ∫ b in Set.Ioo (-1 : ℝ) 1,
          u ![a, b] * fderiv ℝ ψ ![a, b] (Pi.single 0 1)) =
          ∫ b in Set.Ioo (-1 : ℝ) 1, ∫ a in Set.Ioo (-1 : ℝ) 1,
          u ![a, b] * fderiv ℝ ψ ![a, b] (Pi.single 0 1) :=
        MeasureTheory.integral_integral_swap hIntL_prod
      have hRswap : (∫ a in Set.Ioo (-1 : ℝ) 1, ∫ b in Set.Ioo (-1 : ℝ) 1,
          g₀ ![a, b] * ψ ![a, b]) =
          ∫ b in Set.Ioo (-1 : ℝ) 1, ∫ a in Set.Ioo (-1 : ℝ) 1,
          g₀ ![a, b] * ψ ![a, b] :=
        MeasureTheory.integral_integral_swap hIntR_prod
      rw [hLswap, hRswap, ← MeasureTheory.integral_neg]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
      intro x₁ hx₁
      have hpath_mem : ∀ t ∈ Set.Icc (-1 : ℝ) 1, (![t, x₁] : Fin 2 → ℝ) ∈ closedBox := by
        intro t ht j _
        rcases fin2_cases j with rfl | rfl
        · simpa using ht
        · simpa using Set.Ioo_subset_Icc_self hx₁
      have hpath_cont : Continuous (fun t : ℝ => (![t, x₁] : Fin 2 → ℝ)) :=
        continuous_pi fun j => by
          rcases fin2_cases j with rfl | rfl
          · exact continuous_id
          · exact continuous_const
      have h1 : ContinuousOn (fun t : ℝ => u ![t, x₁] * fderiv ℝ ψ ![t, x₁] (Pi.single 0 1)) (Set.Icc (-1) 1) :=
        (hu.comp hpath_cont.continuousOn hpath_mem).mul (hfderiv_cont.comp hpath_cont).continuousOn
      have h2 : ContinuousOn (fun t : ℝ => g₀ ![t, x₁] * ψ ![t, x₁]) (Set.Icc (-1) 1) :=
        (hg₀.comp hpath_cont.continuousOn hpath_mem).mul (hψ_cont.comp hpath_cont).continuousOn
      have hftc : (∫ t in (-1 : ℝ)..1,
          (g₀ ![t, x₁] * ψ ![t, x₁] + u ![t, x₁] * fderiv ℝ ψ ![t, x₁] (Pi.single 0 1))) =
          u ![1, x₁] * ψ ![1, x₁] - u ![-1, x₁] * ψ ![-1, x₁] := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => u ![t, x₁] * ψ ![t, x₁])
        · intro t ht
          rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
          exact (hd₀ t ht x₁ hx₁).mul (hasDerivAt_coord0 ψ hψ_diff t x₁)
        · exact (h2.add h1).intervalIntegrable_of_Icc (by norm_num)
      have hend1 : ψ ![1, x₁] = 0 := hψ_zero _ (by rw [mem_Ω_iff]; simp; nlinarith [sq_nonneg x₁])
      have hend2 : ψ ![-1, x₁] = 0 := hψ_zero _ (by rw [mem_Ω_iff]; simp; nlinarith [sq_nonneg x₁])
      rw [hend1, hend2, mul_zero, mul_zero, sub_self,
          intervalIntegral.integral_add (h2.intervalIntegrable_of_Icc (by norm_num))
            (h1.intervalIntegrable_of_Icc (by norm_num))] at hftc
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          MeasureTheory.integral_Ioc_eq_integral_Ioo,
          MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
      linarith
    · -- i = 1: `x₁` is already the inner integral!
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← MeasureTheory.integral_neg]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
      intro x₀ hx₀
      have hpath_mem : ∀ t ∈ Set.Icc (-1 : ℝ) 1, (![x₀, t] : Fin 2 → ℝ) ∈ closedBox := by
        intro t ht j _
        rcases fin2_cases j with rfl | rfl
        · simpa using Set.Ioo_subset_Icc_self hx₀
        · simpa using ht
      have hpath_cont : Continuous (fun t : ℝ => (![x₀, t] : Fin 2 → ℝ)) :=
        continuous_pi fun j => by
          rcases fin2_cases j with rfl | rfl
          · exact continuous_const
          · exact continuous_id
      have h1 : ContinuousOn (fun t : ℝ => u ![x₀, t] * fderiv ℝ ψ ![x₀, t] (Pi.single 1 1)) (Set.Icc (-1) 1) :=
        (hu.comp hpath_cont.continuousOn hpath_mem).mul (hfderiv_cont.comp hpath_cont).continuousOn
      have h2 : ContinuousOn (fun t : ℝ => g₁ ![x₀, t] * ψ ![x₀, t]) (Set.Icc (-1) 1) :=
        (hg₁.comp hpath_cont.continuousOn hpath_mem).mul (hψ_cont.comp hpath_cont).continuousOn
      have hftc : (∫ t in (-1 : ℝ)..1,
          (g₁ ![x₀, t] * ψ ![x₀, t] + u ![x₀, t] * fderiv ℝ ψ ![x₀, t] (Pi.single 1 1))) =
          u ![x₀, 1] * ψ ![x₀, 1] - u ![x₀, -1] * ψ ![x₀, -1] := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => u ![x₀, t] * ψ ![x₀, t])
        · intro t ht
          rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
          exact (hd₁ x₀ hx₀ t ht).mul (hasDerivAt_coord1 ψ hψ_diff x₀ t)
        · exact (h2.add h1).intervalIntegrable_of_Icc (by norm_num)
      have hend1 : ψ ![x₀, 1] = 0 := hψ_zero _ (by rw [mem_Ω_iff]; simp; nlinarith [sq_nonneg x₀])
      have hend2 : ψ ![x₀, -1] = 0 := hψ_zero _ (by rw [mem_Ω_iff]; simp; nlinarith [sq_nonneg x₀])
      rw [hend1, hend2, mul_zero, mul_zero, sub_self,
          intervalIntegral.integral_add (h2.intervalIntegrable_of_Icc (by norm_num))
            (h1.intervalIntegrable_of_Icc (by norm_num))] at hftc
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          MeasureTheory.integral_Ioc_eq_integral_Ioo,
          MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
      linarith

/-! ### Part 3: 1D `rpow` `lintegral` bound and `InH1` / `InL2H1` verification -/

private lemma lintegral_one_sub_rpow_le {p : ℝ} (hp : -1 < p) :
    (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ p)) ≤ ENNReal.ofReal (1 / (p + 1)) := by
  let f : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal ((1 - t) ^ p)
  let seq : ℕ → ℝ → ℝ≥0∞ := fun n => Set.indicator (Set.Ioc (0 : ℝ) (1 - 1 / ((n : ℝ) + 2))) f
  have hmono : Monotone seq := by
    intro m n hmn t
    dsimp only [seq]
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) (1 - 1 / ((m : ℝ) + 2))
    · have hle : 1 - 1 / ((m : ℝ) + 2) ≤ 1 - 1 / ((n : ℝ) + 2) := by gcongr
      have ht' : t ∈ Set.Ioc (0 : ℝ) (1 - 1 / ((n : ℝ) + 2)) := ⟨ht.1, ht.2.trans hle⟩
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht']
    · rw [Set.indicator_of_notMem ht]; exact bot_le
  have hmeas : ∀ n : ℕ, Measurable (seq n) := fun n =>
    (ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).pow_const p)).indicator
      measurableSet_Ioc
  have hsup : (⨆ n : ℕ, seq n) = Set.indicator (Set.Ioo (0 : ℝ) 1) f := by
    ext t
    rw [iSup_apply]
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht]
      apply le_antisymm
      · refine iSup_le fun n => ?_
        dsimp only [seq]
        by_cases htn : t ∈ Set.Ioc (0 : ℝ) (1 - 1 / ((n : ℝ) + 2))
        · rw [Set.indicator_of_mem htn]
        · rw [Set.indicator_of_notMem htn]; exact bot_le
      · obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < 1 - t by linarith [ht.2])
        have hlt : 1 / ((N : ℝ) + 2) < 1 - t := by
          have : 1 / ((N : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) := by gcongr; linarith
          exact this.trans_lt hN
        have hmem : t ∈ Set.Ioc (0 : ℝ) (1 - 1 / ((N : ℝ) + 2)) := ⟨ht.1, by linarith⟩
        exact le_iSup_of_le N (by dsimp only [seq]; rw [Set.indicator_of_mem hmem])
    · rw [Set.indicator_of_notMem ht]
      refine le_antisymm (iSup_le fun n => ?_) bot_le
      dsimp only [seq]
      have hnot : t ∉ Set.Ioc (0 : ℝ) (1 - 1 / ((n : ℝ) + 2)) := by
        intro hmem; apply ht
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        exact ⟨hmem.1, by linarith [hmem.2]⟩
      rw [Set.indicator_of_notMem hnot]
  rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo, ← hsup]
  simp_rw [iSup_apply]
  rw [MeasureTheory.lintegral_iSup hmeas hmono]
  refine iSup_le fun n => ?_
  dsimp only [seq]
  rw [MeasureTheory.lintegral_indicator measurableSet_Ioc]
  let b : ℝ := 1 - 1 / ((n : ℝ) + 2)
  have hb0 : 0 ≤ b := by
    have : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    dsimp [b]; linarith
  have hb1 : b < 1 := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    dsimp [b]; linarith
  have hcont : ContinuousOn (fun t : ℝ => (1 - t) ^ p) (Set.Icc 0 b) := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_const.sub continuousAt_id).rpow_const
      (Or.inl (show (1 : ℝ) - t ≠ 0 by linarith [ht.2]))
  have hint : IntegrableOn (fun t : ℝ => (1 - t) ^ p) (Set.Ioc 0 b) volume :=
    (hcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact Real.rpow_nonneg (by linarith [ht.2]) _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← intervalIntegral.integral_of_le hb0]
  have hp1 : 0 < p + 1 := by linarith
  have hftc : (∫ t in (0 : ℝ)..b, (1 - t) ^ p) =
      -((1 - b) ^ (p + 1) / (p + 1)) - -((1 - 0) ^ (p + 1) / (p + 1)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => -((1 - t) ^ (p + 1) / (p + 1)))
    · intro t ht
      rw [Set.uIcc_of_le hb0] at ht
      have h1t : 0 < 1 - t := by linarith [ht.2]
      have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
        ((hasDerivAt_id t).const_sub (1 : ℝ)).congr_deriv (by ring)
      have hrp : HasDerivAt (fun u : ℝ => u ^ (p + 1)) ((p + 1) * (1 - t) ^ ((p + 1) - 1)) (1 - t) :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt h1t))
      refine (((hrp.comp t hlin).div_const (p + 1)).neg).congr_deriv ?_
      have hsub : (p + 1) - 1 = p := by ring
      rw [hsub]
      field_simp [ne_of_gt hp1]
    · exact hcont.intervalIntegrable_of_Icc hb0
  rw [hftc, sub_zero, Real.one_rpow]
  have hnn : 0 ≤ (1 - b) ^ (p + 1) / (p + 1) :=
    div_nonneg (Real.rpow_nonneg (by linarith) _) (le_of_lt hp1)
  linarith

private lemma enorm_sq_eq_ofReal (r : ℝ) : (‖r‖ₑ) ^ (2 : ℝ) = ENNReal.ofReal (r ^ 2) := by
  have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h2, ENNReal.rpow_natCast, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg r), sq_abs]

private lemma memLp_two_of_lintegral_sq_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℝ} (hm : AEStronglyMeasurable F μ)
    (hfin : (∫⁻ a, ENNReal.ofReal (F a ^ 2) ∂μ) < ⊤) : MemLp F 2 μ := by
  refine ⟨hm, ?_⟩
  rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hEq : (∫⁻ a, ‖F a‖ₑ ^ (2 : ℝ) ∂μ) = ∫⁻ a, ENNReal.ofReal (F a ^ 2) ∂μ := by
    congr 1; funext a; exact enorm_sq_eq_ofReal (F a)
  rw [hEq]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne

private lemma inH1_φ₀ : InH1 Ω φ₀ := by
  refine ⟨![fun x => -(1 / 8 : ℝ) * (x 0 + 5 / 2) ^ (-9 / 8 : ℝ), fun _ => 0], ?_⟩
  have hcont_base : ContinuousOn (fun x : Fin 2 → ℝ => x 0 + 5 / 2) closedBox :=
    ((continuous_apply 0).add continuous_const).continuousOn
  have hpos_base : ∀ x ∈ closedBox, (x 0 + 5 / 2) ≠ 0 := fun x hx => by
    have : -1 ≤ x 0 := (hx 0 (Set.mem_univ 0)).1; linarith
  have hφ₀_cont : ContinuousOn φ₀ closedBox :=
    hcont_base.rpow_const fun x hx => Or.inl (hpos_base x hx)
  have hg₀_cont : ContinuousOn (fun x : Fin 2 → ℝ => -(1 / 8 : ℝ) * (x 0 + 5 / 2) ^ (-9 / 8 : ℝ)) closedBox :=
    continuousOn_const.mul (hcont_base.rpow_const fun x hx => Or.inl (hpos_base x hx))
  refine isWeakGrad_of_C1_on_closedBox hφ₀_cont hg₀_cont continuousOn_const ?_ ?_
  · intro x₀ hx₀ x₁ _
    have hpos : 0 < x₀ + 5 / 2 := by linarith [hx₀.1]
    have hfn : (fun t : ℝ => φ₀ ![t, x₁]) = fun t : ℝ => (t + 5 / 2) ^ (-1 / 8 : ℝ) := by
      funext t; simp [φ₀]
    rw [hfn]
    have hlin : HasDerivAt (fun t : ℝ => t + 5 / 2) 1 x₀ :=
      (hasDerivAt_id x₀).add_const (5 / 2 : ℝ)
    have hrp : HasDerivAt (fun z : ℝ => z ^ (-1 / 8 : ℝ))
        ((-1 / 8 : ℝ) * (x₀ + 5 / 2) ^ ((-1 / 8 : ℝ) - 1)) (x₀ + 5 / 2) :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hpos))
    refine (hrp.comp x₀ hlin).congr_deriv ?_
    have hexp : (-1 / 8 : ℝ) - 1 = -9 / 8 := by norm_num
    simp only [Matrix.cons_val_zero, hexp]; ring
  · intro x₀ _ x₁ _
    have hfn : (fun t : ℝ => φ₀ ![x₀, t]) = fun _ => (x₀ + 5 / 2) ^ (-1 / 8 : ℝ) := by
      funext t; simp [φ₀]
    rw [hfn]
    exact hasDerivAt_const x₁ ((x₀ + 5 / 2) ^ (-1 / 8 : ℝ))

private lemma zero_grad_eq :
    (fun (_ : Fin 2) (_ : Fin 2 → ℝ) => (0 : ℝ)) = ![fun _ => 0, fun _ => 0] := by
  ext i x; rcases fin2_cases i with rfl | rfl <;> rfl

private lemma inL2H1_fZero : InL2H1 Ω 1 fZero := by
  refine ⟨fun _ _ _ => 0, MemLp.zero, fun _ => MemLp.zero, ?_⟩
  filter_upwards with _
  rw [zero_grad_eq]
  refine isWeakGrad_of_C1_on_closedBox continuousOn_const continuousOn_const continuousOn_const
    (fun _ _ _ _ => hasDerivAt_const _ _) (fun _ _ _ _ => hasDerivAt_const _ _)

private lemma inL2H1_VField (i : Fin 2) : InL2H1 Ω 1 (VField i) := by
  refine ⟨fun _ _ _ => 0, ?_, fun _ => MemLp.zero, ?_⟩
  · rcases fin2_cases i with rfl | rfl
    · have hcont : ContinuousOn (Function.uncurry (VField 0)) (Ω ×ˢ Set.Ioo 0 1) := by
        intro p hp
        refine ContinuousAt.continuousWithinAt ?_
        exact (continuousAt_const.sub continuousAt_snd).rpow_const
          (Or.inl (show (1 : ℝ) - p.2 ≠ 0 by linarith [hp.2.2]))
      refine memLp_two_of_lintegral_sq_lt_top
        (hcont.aestronglyMeasurable (measurableSet_Ω.prod measurableSet_Ioo)) ?_
      rw [volume_restrict_prod]
      dsimp only [Function.uncurry]
      have hmeas : AEMeasurable (fun p : (Fin 2 → ℝ) × ℝ => ENNReal.ofReal ((VField 0 p.1 p.2) ^ 2))
          ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 1))) :=
        (ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_snd).pow_const _ |>.pow_const 2)).aemeasurable
      rw [MeasureTheory.lintegral_prod _ hmeas]
      have hinner : ∀ x : Fin 2 → ℝ,
          (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((VField 0 x t) ^ 2)) ≤ ENNReal.ofReal 3 := by
        intro x
        have heq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (VField 0 x t) ^ 2 = (1 - t) ^ (-2 / 3 : ℝ) := by
          intro t ht
          simp only [VField, Matrix.cons_val_zero]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [ht.2])]
          norm_num
        rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo (fun t ht => by rw [heq t ht])]
        exact (lintegral_one_sub_rpow_le (p := -2 / 3) (by norm_num)).trans (by norm_num)
      calc (∫⁻ x in Ω, ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((VField 0 x t) ^ 2))
          ≤ ∫⁻ _ in Ω, ENNReal.ofReal 3 := MeasureTheory.lintegral_mono hinner
        _ = ENNReal.ofReal 3 * volume Ω := by simp [MeasureTheory.lintegral_const]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top volume_Ω_lt_top
    · exact MemLp.zero
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
    rw [zero_grad_eq]
    rcases fin2_cases i with rfl | rfl
    · refine isWeakGrad_of_C1_on_closedBox continuousOn_const continuousOn_const continuousOn_const
        (fun x₀ _ _ _ => hasDerivAt_const x₀ _) (fun _ _ x₁ _ => hasDerivAt_const x₁ _)
    · refine isWeakGrad_of_C1_on_closedBox continuousOn_const continuousOn_const continuousOn_const
        (fun x₀ _ _ _ => hasDerivAt_const x₀ _) (fun _ _ x₁ _ => hasDerivAt_const x₁ _)

private lemma continuousOn_δ_Ioo : ContinuousOn δ (Set.Ioo 0 1) := by
  intro t ht
  refine ContinuousAt.continuousWithinAt ?_
  exact continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).rpow_const
    (Or.inl (show (1 : ℝ) - t ≠ 0 by linarith [ht.2])))

private lemma memLp_φSol :
    MemLp (Function.uncurry φSol) 2 (volume.restrict (Ω ×ˢ Set.Ioo (0 : ℝ) 1)) := by
  have hbase_cont : ContinuousOn (fun p : (Fin 2 → ℝ) × ℝ => (p.1 0 + 1) + δ p.2)
      (Ω ×ˢ Set.Ioo 0 1) :=
    (((continuous_apply 0).comp continuous_fst).add continuous_const).continuousOn.add
      (continuousOn_δ_Ioo.comp continuous_snd.continuousOn fun _ hp => hp.2)
  have hbase_pos : ∀ p ∈ Ω ×ˢ Set.Ioo (0 : ℝ) 1, 0 < (p.1 0 + 1) + δ p.2 := fun p hp =>
    base_pos_of_mem_closedBox (Ω_subset_closedBox hp.1) hp.2.2
  have hcont : ContinuousOn (Function.uncurry φSol) (Ω ×ˢ Set.Ioo 0 1) :=
    hbase_cont.rpow_const fun p hp => Or.inl (ne_of_gt (hbase_pos p hp))
  refine memLp_two_of_lintegral_sq_lt_top
    (hcont.aestronglyMeasurable (measurableSet_Ω.prod measurableSet_Ioo)) ?_
  rw [volume_restrict_prod]
  dsimp only [Function.uncurry]
  have hmeas : AEMeasurable (fun p : (Fin 2 → ℝ) × ℝ => ENNReal.ofReal ((φSol p.1 p.2) ^ 2))
      ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 1))) := by
    have hm := (hcont.aestronglyMeasurable (μ := volume) (measurableSet_Ω.prod measurableSet_Ioo)).aemeasurable
    rw [volume_restrict_prod] at hm
    exact (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).comp_aemeasurable hm
  rw [MeasureTheory.lintegral_prod _ hmeas]
  have hinner : ∀ x ∈ Ω,
      (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((φSol x t) ^ 2)) ≤ ENNReal.ofReal (6 / 5) := by
    intro x hx
    have hle : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (φSol x t) ^ 2 ≤ (1 - t) ^ (-1 / 6 : ℝ) := by
      intro t ht
      have hx0 : 0 ≤ x 0 + 1 := by linarith [(Ω_subset_closedBox hx 0 (Set.mem_univ 0)).1]
      have h1t : 0 < 1 - t := by linarith [ht.2]
      have hbase : (1 - t) ^ (2 / 3 : ℝ) ≤ (x 0 + 1) + δ t := by
        linarith [δ_ge_rpow ht.2]
      have hsq : (φSol x t) ^ 2 = ((x 0 + 1) + δ t) ^ (-1 / 4 : ℝ) := by
        unfold φSol
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [Real.rpow_pos_of_pos h1t (2 / 3 : ℝ)])]
        norm_num
      rw [hsq]
      have hstep := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos h1t (2 / 3 : ℝ)) hbase (by norm_num : (-1 / 4 : ℝ) ≤ 0)
      rw [← Real.rpow_mul (le_of_lt h1t)] at hstep
      simpa [show (2 / 3 : ℝ) * (-1 / 4 : ℝ) = -1 / 6 by norm_num] using hstep
    calc (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((φSol x t) ^ 2))
        ≤ ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ (-1 / 6 : ℝ)) :=
          MeasureTheory.setLIntegral_mono' measurableSet_Ioo
            (fun t ht => ENNReal.ofReal_le_ofReal (hle t ht))
      _ ≤ ENNReal.ofReal (1 / (-1 / 6 + 1 : ℝ)) := lintegral_one_sub_rpow_le (by norm_num)
      _ = ENNReal.ofReal (6 / 5) := by norm_num
  calc (∫⁻ x in Ω, ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((φSol x t) ^ 2))
      ≤ ∫⁻ _ in Ω, ENNReal.ofReal (6 / 5) :=
        MeasureTheory.setLIntegral_mono' measurableSet_Ω hinner
    _ = ENNReal.ofReal (6 / 5) * volume Ω := by simp [MeasureTheory.lintegral_const]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top volume_Ω_lt_top

private lemma memLp_gφSol0 :
    MemLp (Function.uncurry (gφSol 0)) 2 (volume.restrict (Ω ×ˢ Set.Ioo (0 : ℝ) 1)) := by
  have hbase_cont : ContinuousOn (fun p : (Fin 2 → ℝ) × ℝ => (p.1 0 + 1) + δ p.2)
      (Ω ×ˢ Set.Ioo 0 1) :=
    (((continuous_apply 0).comp continuous_fst).add continuous_const).continuousOn.add
      (continuousOn_δ_Ioo.comp continuous_snd.continuousOn fun _ hp => hp.2)
  have hbase_pos : ∀ p ∈ Ω ×ˢ Set.Ioo (0 : ℝ) 1, 0 < (p.1 0 + 1) + δ p.2 := fun p hp =>
    base_pos_of_mem_closedBox (Ω_subset_closedBox hp.1) hp.2.2
  have hcont : ContinuousOn (Function.uncurry (gφSol 0)) (Ω ×ˢ Set.Ioo 0 1) :=
    continuousOn_const.mul (hbase_cont.rpow_const fun p hp => Or.inl (ne_of_gt (hbase_pos p hp)))
  refine memLp_two_of_lintegral_sq_lt_top
    (hcont.aestronglyMeasurable (measurableSet_Ω.prod measurableSet_Ioo)) ?_
  have hmono_set : (∫⁻ p in Ω ×ˢ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((gφSol 0 p.1 p.2) ^ 2)) ≤
      ∫⁻ p in openBox ×ˢ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((gφSol 0 p.1 p.2) ^ 2) :=
    MeasureTheory.lintegral_mono_set (Set.prod_mono Ω_subset_openBox Subset.rfl)
  dsimp only [Function.uncurry]
  refine lt_of_le_of_lt hmono_set ?_
  rw [volume_restrict_prod]
  have hmeas_g : Measurable (fun p : (Fin 2 → ℝ) × ℝ => ENNReal.ofReal ((gφSol 0 p.1 p.2) ^ 2)) := by
    have heq : (fun p : (Fin 2 → ℝ) × ℝ => ENNReal.ofReal ((gφSol 0 p.1 p.2) ^ 2)) =
        fun p => ENNReal.ofReal ((-(1 / 8 : ℝ) * ((p.1 0 + 1) + δ p.2) ^ (-9 / 8 : ℝ)) ^ 2) := by
      funext p; simp [gφSol]
    rw [heq]
    have hδ_m : Measurable δ :=
      measurable_const.mul ((measurable_const.sub measurable_id).pow_const _)
    have hb_m : Measurable (fun p : (Fin 2 → ℝ) × ℝ => (p.1 0 + 1) + δ p.2) :=
      (((measurable_pi_apply 0).comp measurable_fst).add measurable_const).add
        (hδ_m.comp measurable_snd)
    exact ENNReal.measurable_ofReal.comp ((measurable_const.mul (hb_m.pow_const _)).pow_const 2)
  rw [MeasureTheory.lintegral_prod_symm _ hmeas_g.aemeasurable]
  have hslice : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (∫⁻ x in openBox, ENNReal.ofReal ((gφSol 0 x t) ^ 2)) ≤
        ENNReal.ofReal ((1 / 40 : ℝ) * (1 - t) ^ (-5 / 6 : ℝ)) := by
    intro t ht
    have hmeas_gt : Measurable (fun x : Fin 2 → ℝ => ENNReal.ofReal ((gφSol 0 x t) ^ 2)) := by
      have heq : (fun x : Fin 2 → ℝ => ENNReal.ofReal ((gφSol 0 x t) ^ 2)) =
          fun x => ENNReal.ofReal ((-(1 / 8 : ℝ) * ((x 0 + 1) + δ t) ^ (-9 / 8 : ℝ)) ^ 2) := by
        funext x; simp [gφSol]
      rw [heq]
      exact ENNReal.measurable_ofReal.comp
        ((measurable_const.mul ((((measurable_pi_apply 0).add measurable_const).add measurable_const).pow_const _)).pow_const 2)
    rw [openBox_eq_rect, setLIntegral_rect hmeas_gt.aemeasurable]
    have hconst : ∀ a : ℝ,
        (∫⁻ b in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal ((gφSol 0 ![a, b] t) ^ 2)) =
          ENNReal.ofReal (2 : ℝ) * ENNReal.ofReal ((gφSol 0 ![a, 0] t) ^ 2) := by
      intro a
      have heq : (fun b : ℝ => ENNReal.ofReal ((gφSol 0 ![a, b] t) ^ 2)) =
          fun _ => ENNReal.ofReal ((gφSol 0 ![a, 0] t) ^ 2) := by
        funext b; simp [gφSol]
      rw [heq, MeasureTheory.lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      norm_num; rw [mul_comm]
    have hmeas_1d : Measurable (fun a : ℝ => ENNReal.ofReal ((gφSol 0 ![a, 0] t) ^ 2)) := by
      have heq : (fun a : ℝ => ENNReal.ofReal ((gφSol 0 ![a, 0] t) ^ 2)) =
          fun a => ENNReal.ofReal ((-(1 / 8 : ℝ) * ((a + 1) + δ t) ^ (-9 / 8 : ℝ)) ^ 2) := by
        funext a; simp [gφSol]
      rw [heq]
      exact ENNReal.measurable_ofReal.comp
        ((measurable_const.mul (((measurable_id.add measurable_const).add measurable_const).pow_const _)).pow_const 2)
    simp_rw [hconst]
    rw [MeasureTheory.lintegral_const_mul _ hmeas_1d]
    have h1d_cont : ContinuousOn (fun a : ℝ => (gφSol 0 ![a, 0] t) ^ 2) (Set.Icc (-1) 1) := by
      intro a ha
      refine ContinuousAt.continuousWithinAt ?_
      have hpos : 0 < (a + 1) + δ t := by linarith [ha.1, δ_pos ht.2]
      have hb : ContinuousAt (fun u : ℝ => (u + 1) + δ t) a :=
        (continuousAt_id.add continuousAt_const).add continuousAt_const
      exact (continuousAt_const.mul (hb.rpow_const (Or.inl (ne_of_gt hpos)))).pow 2
    have h1d_int : IntegrableOn (fun a : ℝ => (gφSol 0 ![a, 0] t) ^ 2) (Set.Ioo (-1) 1) volume :=
      (h1d_cont.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal h1d_int
      (ae_of_all _ fun a => sq_nonneg _), ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    have hftc : (∫ a in (-1 : ℝ)..1, (gφSol 0 ![a, 0] t) ^ 2) =
        -(1 / 80 : ℝ) * ((1 + 1) + δ t) ^ (-5 / 4 : ℝ) -
          (-(1 / 80 : ℝ) * ((-1 + 1) + δ t) ^ (-5 / 4 : ℝ)) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun a : ℝ => -(1 / 80 : ℝ) * ((a + 1) + δ t) ^ (-5 / 4 : ℝ))
      · intro a ha
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ha
        have hpos : 0 < (a + 1) + δ t := by linarith [ha.1, δ_pos ht.2]
        have hlin : HasDerivAt (fun u : ℝ => (u + 1) + δ t) 1 a :=
          ((hasDerivAt_id a).add_const (1 : ℝ)).add_const (δ t)
        have hrp : HasDerivAt (fun z : ℝ => z ^ (-5 / 4 : ℝ))
            ((-5 / 4 : ℝ) * ((a + 1) + δ t) ^ ((-5 / 4 : ℝ) - 1)) ((a + 1) + δ t) :=
          Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hpos))
        refine ((hrp.comp a hlin).const_mul (-(1 / 80 : ℝ))).congr_deriv ?_
        simp only [gφSol, Matrix.cons_val_zero]
        have hsq : (((a + 1) + δ t) ^ (-9 / 8 : ℝ)) ^ 2 = ((a + 1) + δ t) ^ (-9 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hpos)]; norm_num
        have hexp : (-5 / 4 : ℝ) - 1 = -9 / 4 := by norm_num
        rw [mul_pow, hsq, hexp]; ring
      · exact h1d_cont.intervalIntegrable_of_Icc (by norm_num)
    rw [hftc]
    have hnn : 0 ≤ ((1 + 1) + δ t) ^ (-5 / 4 : ℝ) := Real.rpow_nonneg (by linarith [δ_pos ht.2]) _
    have hδ_ub : (δ t) ^ (-5 / 4 : ℝ) ≤ (1 - t) ^ (-5 / 6 : ℝ) := by
      have h1t : 0 < 1 - t := by linarith [ht.2]
      have hstep := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos h1t (2 / 3 : ℝ))
        (δ_ge_rpow ht.2) (by norm_num : (-5 / 4 : ℝ) ≤ 0)
      rw [← Real.rpow_mul (le_of_lt h1t)] at hstep
      simpa [show (2 / 3 : ℝ) * (-5 / 4 : ℝ) = -5 / 6 by norm_num] using hstep
    simp only [neg_add_cancel, zero_add]
    nlinarith
  calc (∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ x in openBox, ENNReal.ofReal ((gφSol 0 x t) ^ 2))
      ≤ ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 / 40 : ℝ) * (1 - t) ^ (-5 / 6 : ℝ)) :=
        MeasureTheory.setLIntegral_mono' measurableSet_Ioo hslice
    _ = ENNReal.ofReal (1 / 40) * ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ (-5 / 6 : ℝ)) := by
        simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 40)]
        exact MeasureTheory.lintegral_const_mul _
          (ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).pow_const _))
    _ ≤ ENNReal.ofReal (1 / 40) * ENNReal.ofReal (1 / (-5 / 6 + 1 : ℝ)) := by
        gcongr; exact lintegral_one_sub_rpow_le (by norm_num)
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma hasL2H1Grad_φSol : HasL2H1Grad Ω 1 φSol gφSol := by
  refine ⟨memLp_φSol, ?_, ?_⟩
  · intro i
    rcases fin2_cases i with rfl | rfl
    · exact memLp_gφSol0
    · exact MemLp.zero
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hbase : ContinuousOn (fun x : Fin 2 → ℝ => (x 0 + 1) + δ s) closedBox :=
      (((continuous_apply 0).add continuous_const).add continuous_const).continuousOn
    have hpos : ∀ x ∈ closedBox, (x 0 + 1) + δ s ≠ 0 := fun x hx =>
      ne_of_gt (base_pos_of_mem_closedBox hx hs.2)
    have hφ_c : ContinuousOn (fun x => φSol x s) closedBox :=
      hbase.rpow_const fun x hx => Or.inl (hpos x hx)
    have hg0_c : ContinuousOn (fun x => gφSol 0 x s) closedBox :=
      continuousOn_const.mul (hbase.rpow_const fun x hx => Or.inl (hpos x hx))
    have hEq_g : (fun i x => gφSol i x s) = ![fun x => gφSol 0 x s, fun _ => 0] := by
      ext i x; rcases fin2_cases i with rfl | rfl <;> rfl
    rw [hEq_g]
    refine isWeakGrad_of_C1_on_closedBox hφ_c hg0_c continuousOn_const ?_ ?_
    · intro x₀ hx₀ x₁ _
      exact hasDerivAt_φSol_x0 hx₀.1 hs.2
    · intro x₀ _ x₁ _
      have hfn : (fun t : ℝ => φSol ![x₀, t] s) = fun _ => ((x₀ + 1) + δ s) ^ (-1 / 8 : ℝ) := by
        funext t; simp [φSol]
      rw [hfn]
      exact hasDerivAt_const x₁ (((x₀ + 1) + δ s) ^ (-1 / 8 : ℝ))

/-! ### Part 4: Integrated variational identity (equation (2)) -/

private lemma satisfiesIntegratedVarForm_φSol :
    SatisfiesIntegratedVarForm Ω 1 φ₀ fZero VField φSol gφSol := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  intro v ⟨gv, hv_lp, _, _⟩
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [volume_Ω_lt_top]⟩
  have hv_int : IntegrableOn v Ω volume := hv_lp.integrable one_le_two
  simp only [fZero, zero_mul, MeasureTheory.integral_zero, add_zero, sum_V_mul_gφ, neg_mul]
  let M : ℝ := (1 / 8 : ℝ) * (1 - t) ^ (-1 / 3 : ℝ) * (δ t) ^ (-9 / 8 : ℝ)
  have hM_nonneg : 0 ≤ M := by
    have : 0 < 1 - t := by linarith [ht.2]
    have : 0 < δ t := δ_pos ht.2
    positivity
  have hdt_bound : ∀ p ∈ Ω ×ˢ Set.Ioo (0 : ℝ) t, ‖dtφSol p.1 p.2‖ ≤ M := by
    intro p hp
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h1s : 1 - t ≤ 1 - p.2 := by linarith [hp.2.2]
    have hbase_le : δ t ≤ (p.1 0 + 1) + δ p.2 := by
      have hx0 : 0 ≤ p.1 0 + 1 := by linarith [(Ω_subset_closedBox hp.1 0 (Set.mem_univ 0)).1]
      linarith [δ_anti (le_of_lt hp.2.2) ht.2]
    have hnn : 0 ≤ dtφSol p.1 p.2 := by
      unfold dtφSol
      have : 0 ≤ 1 - p.2 := by linarith [hp.2.2, ht.2]
      have : 0 ≤ (p.1 0 + 1) + δ p.2 := by linarith [δ_pos ht.2]
      positivity
    rw [Real.norm_of_nonneg hnn]
    unfold dtφSol M
    have h1 : (1 - p.2) ^ (-1 / 3 : ℝ) ≤ (1 - t) ^ (-1 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos h1t h1s (by norm_num)
    have h2 : ((p.1 0 + 1) + δ p.2) ^ (-9 / 8 : ℝ) ≤ (δ t) ^ (-9 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (δ_pos ht.2) hbase_le (by norm_num)
    have hmul : (1 - p.2) ^ (-1 / 3 : ℝ) * ((p.1 0 + 1) + δ p.2) ^ (-9 / 8 : ℝ) ≤
        (1 - t) ^ (-1 / 3 : ℝ) * (δ t) ^ (-9 / 8 : ℝ) :=
      mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith [δ_pos ht.2]) _) (Real.rpow_nonneg (le_of_lt h1t) _)
    linarith
  have hdt_meas : Measurable (fun p : (Fin 2 → ℝ) × ℝ => dtφSol p.1 p.2) := by
    have hδ_m : Measurable δ := measurable_const.mul ((measurable_const.sub measurable_id).pow_const _)
    have hb_m : Measurable (fun p : (Fin 2 → ℝ) × ℝ => (p.1 0 + 1) + δ p.2) :=
      (((measurable_pi_apply 0).comp measurable_fst).add measurable_const).add (hδ_m.comp measurable_snd)
    exact (measurable_const.mul ((measurable_const.sub measurable_snd).pow_const _)).mul
      (hb_m.pow_const _)
  have hint_prod : Integrable (fun p : (Fin 2 → ℝ) × ℝ => dtφSol p.1 p.2 * v p.1)
      ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 t))) := by
    have hdom : Integrable (fun p : (Fin 2 → ℝ) × ℝ => M * ‖v p.1‖)
        ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 t))) := by
      have h1 : Integrable (fun x : Fin 2 → ℝ => M * ‖v x‖) (volume.restrict Ω) :=
        hv_int.norm.const_mul M
      have h2 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioo 0 t)) :=
        integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
      simpa using h1.mul_prod h2
    refine hdom.mono' ?_ ?_
    · exact hdt_meas.aestronglyMeasurable.mul
        (hv_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
    · rw [← volume_restrict_prod]
      filter_upwards [ae_restrict_mem (measurableSet_Ω.prod measurableSet_Ioo)] with p hp
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hdt_bound p hp) (norm_nonneg _)
  have hswap : -(∫ s in Set.Ioo (0 : ℝ) t, ∫ x in Ω, -(dtφSol x s * v x)) =
      ∫ x in Ω, (∫ s in Set.Ioo (0 : ℝ) t, dtφSol x s) * v x := by
    simp_rw [MeasureTheory.integral_neg, neg_neg]
    have hsw : (∫ s in Set.Ioo (0 : ℝ) t, ∫ x in Ω, dtφSol x s * v x) =
        ∫ x in Ω, ∫ s in Set.Ioo (0 : ℝ) t, dtφSol x s * v x :=
      MeasureTheory.integral_integral_swap hint_prod.swap
    rw [hsw]
    congr 1; funext x
    exact MeasureTheory.integral_mul_const (v x) (fun s => dtφSol x s)
  rw [hswap]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ω
  intro x hx
  dsimp only
  congr 1
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (le_of_lt ht.1)]
  have hcont_s : ContinuousOn (fun s : ℝ => dtφSol x s) (Set.Icc 0 t) := by
    intro s hs
    refine ContinuousAt.continuousWithinAt ?_
    have h1s : (1 : ℝ) - s ≠ 0 := by linarith [hs.2, ht.2]
    have hδs : ContinuousAt δ s :=
      continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl h1s))
    have hb_pos : 0 < (x 0 + 1) + δ s :=
      base_pos_of_mem_closedBox (Ω_subset_closedBox hx) (by linarith [hs.2, ht.2])
    exact (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl h1s))).mul
      ((continuousAt_const.add hδs).rpow_const (Or.inl (ne_of_gt hb_pos)))
  have hftc : (∫ s in (0 : ℝ)..t, dtφSol x s) = φSol x t - φSol x 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro s hs
      rw [Set.uIcc_of_le (le_of_lt ht.1)] at hs
      exact hasDerivAt_φSol_t (Ω_subset_closedBox hx 0 (Set.mem_univ 0)).1 (by linarith [hs.2, ht.2])
    · exact hcont_s.intervalIntegrable_of_Icc (le_of_lt ht.1)
  rw [hftc, φSol_zero]

/-! ### Part 5: Disproof of `InH1L2 Ω 1 φSol` via rank-1 smooth bumps and Cauchy–Schwarz -/

private noncomputable def bumpT (s : ℝ) (hs : 0 < s) : ContDiffBump (1 - 3 / 2 * s ^ 12) :=
  ⟨1 / 2 * s ^ 12, s ^ 12, by positivity, by have := pow_pos hs 12; linarith⟩

private noncomputable def bumpX0 (s : ℝ) (hs : 0 < s) : ContDiffBump (-1 + 2 * s ^ 8) :=
  ⟨1 / 2 * s ^ 8, s ^ 8, by positivity, by have := pow_pos hs 8; linarith⟩

private noncomputable def bumpX1 (s : ℝ) (hs : 0 < s) : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2 * s ^ 4, s ^ 4, by positivity, by have := pow_pos hs 4; linarith⟩

private noncomputable def bumpW (s : ℝ) (hs : 0 < s) (x : Fin 2 → ℝ) : ℝ :=
  bumpX0 s hs (x 0) * bumpX1 s hs (x 1)

private def outerBoxX (s : ℝ) : Set (Fin 2 → ℝ) :=
  Set.pi Set.univ ![Set.Icc (-1 + s ^ 8) (-1 + 3 * s ^ 8), Set.Icc (-(s ^ 4)) (s ^ 4)]

private def innerBoxX (s : ℝ) : Set (Fin 2 → ℝ) :=
  Set.pi Set.univ ![Set.Ioo (-1 + 3 / 2 * s ^ 8) (-1 + 5 / 2 * s ^ 8),
    Set.Ioo (-(1 / 2) * s ^ 4) (1 / 2 * s ^ 4)]

private def innerIntT (s : ℝ) : Set ℝ :=
  Set.Ioo (1 - 2 * s ^ 12) (1 - s ^ 12)

private lemma outerBoxX_isCompact (s : ℝ) : IsCompact (outerBoxX s) :=
  isCompact_univ_pi fun i => by rcases fin2_cases i with rfl | rfl <;> exact isCompact_Icc

private lemma outerBoxX_subset_Ω {s : ℝ} (hs : 0 < s) (hs_le : s ≤ 1 / 2) :
    outerBoxX s ⊆ Ω := by
  have hs8_pos : 0 < s ^ 8 := pow_pos hs 8
  have hs8_le : s ^ 8 ≤ 1 / 256 := by
    have : s ^ 8 ≤ (1 / 2 : ℝ) ^ 8 := pow_le_pow_left₀ (le_of_lt hs) hs_le 8
    linarith [show (1 / 2 : ℝ) ^ 8 = 1 / 256 by norm_num]
  intro x hx
  rw [mem_Ω_iff]
  rw [outerBoxX, mem_rect2_iff] at hx
  have hsq0 : x 0 ^ 2 ≤ (-1 + s ^ 8) ^ 2 := by nlinarith [hx.1.1, hx.1.2]
  have hsq1 : x 1 ^ 2 ≤ s ^ 8 := by
    have : x 1 ^ 2 ≤ (s ^ 4) ^ 2 := by nlinarith [hx.2.1, hx.2.2]
    have h48 : (s ^ 4) ^ 2 = s ^ 8 := by ring
    linarith
  nlinarith

private lemma tsupport_bumpT_subset {s : ℝ} (hs : 0 < s) :
    tsupport (bumpT s hs : ℝ → ℝ) ⊆ Set.Icc (1 - 5 / 2 * s ^ 12) (1 - 1 / 2 * s ^ 12) := by
  intro t ht
  rw [(bumpT s hs).tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
  change -(s ^ 12) ≤ t - (1 - 3 / 2 * s ^ 12) ∧ t - (1 - 3 / 2 * s ^ 12) ≤ s ^ 12 at ht
  constructor <;> linarith [ht.1, ht.2]

private lemma tsupport_bumpT_subset_Ioo {s : ℝ} (hs : 0 < s) (hs_le : s ≤ 1 / 2) :
    tsupport (bumpT s hs : ℝ → ℝ) ⊆ Set.Ioo (0 : ℝ) 1 := by
  have hs12_pos : 0 < s ^ 12 := pow_pos hs 12
  have hs12_le : s ^ 12 ≤ 1 / 4096 := by
    have : s ^ 12 ≤ (1 / 2 : ℝ) ^ 12 := pow_le_pow_left₀ (le_of_lt hs) hs_le 12
    linarith [show (1 / 2 : ℝ) ^ 12 = 1 / 4096 by norm_num]
  exact (tsupport_bumpT_subset hs).trans fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma support_bumpW_subset {s : ℝ} (hs : 0 < s) :
    Function.support (bumpW s hs) ⊆ outerBoxX s := by
  intro x hx
  rw [outerBoxX, mem_rect2_iff]
  have hne0 : bumpX0 s hs (x 0) ≠ 0 := left_ne_zero_of_mul hx
  have hne1 : bumpX1 s hs (x 1) ≠ 0 := right_ne_zero_of_mul hx
  have hm0 : x 0 ∈ tsupport (bumpX0 s hs : ℝ → ℝ) := subset_tsupport _ hne0
  have hm1 : x 1 ∈ tsupport (bumpX1 s hs : ℝ → ℝ) := subset_tsupport _ hne1
  rw [(bumpX0 s hs).tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at hm0
  rw [(bumpX1 s hs).tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at hm1
  change -(s ^ 8) ≤ x 0 - (-1 + 2 * s ^ 8) ∧ x 0 - (-1 + 2 * s ^ 8) ≤ s ^ 8 at hm0
  change -(s ^ 4) ≤ x 1 - 0 ∧ x 1 - 0 ≤ s ^ 4 at hm1
  exact ⟨⟨by linarith [hm0.1], by linarith [hm0.2]⟩, ⟨by linarith [hm1.1], by linarith [hm1.2]⟩⟩

private lemma tsupport_bumpW_subset {s : ℝ} (hs : 0 < s) :
    tsupport (bumpW s hs) ⊆ outerBoxX s :=
  closure_minimal (support_bumpW_subset hs) (outerBoxX_isCompact s).isClosed

private lemma bumpW_contDiff {s : ℝ} (hs : 0 < s) : ContDiff ℝ (⊤ : ℕ∞) (bumpW s hs) :=
  ((bumpX0 s hs).contDiff.comp (contDiff_apply ℝ ℝ 0)).mul
    ((bumpX1 s hs).contDiff.comp (contDiff_apply ℝ ℝ 1))

private lemma bumpW_hasCompactSupport {s : ℝ} (hs : 0 < s) : HasCompactSupport (bumpW s hs) :=
  HasCompactSupport.of_support_subset_isCompact (outerBoxX_isCompact s) (support_bumpW_subset hs)

private lemma bumpT_zero_of_not_mem {s : ℝ} (hs : 0 < s) {t : ℝ}
    (ht : t ∉ Set.Ioo (1 - 5 / 2 * s ^ 12) (1 - 1 / 2 * s ^ 12)) :
    (bumpT s hs : ℝ → ℝ) t = 0 := by
  by_cases hmem : t ∈ Metric.ball (1 - 3 / 2 * s ^ 12) (s ^ 12)
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hmem
    exact (ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩).elim
  · exact (bumpT s hs).zero_of_le_dist (by
      change s ^ 12 ≤ _
      exact not_lt.mp (by simpa [Metric.mem_ball] using hmem))

private lemma deriv_bumpT_zero_of_not_mem {s : ℝ} (hs : 0 < s) {t : ℝ}
    (ht : t ∉ Set.Icc (1 - 5 / 2 * s ^ 12) (1 - 1 / 2 * s ^ 12)) :
    deriv (bumpT s hs : ℝ → ℝ) t = 0 := by
  have hopen : IsOpen (tsupport (bumpT s hs : ℝ → ℝ))ᶜ := (isClosed_tsupport _).isOpen_compl
  have hmem : t ∈ (tsupport (bumpT s hs : ℝ → ℝ))ᶜ := fun h => ht (tsupport_bumpT_subset hs h)
  have hev : (bumpT s hs : ℝ → ℝ) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
    filter_upwards [hopen.mem_nhds hmem] with u hu
    exact image_eq_zero_of_notMem_tsupport hu
  rw [hev.deriv_eq]
  exact deriv_const t (0 : ℝ)

private lemma bump_integrable_and_ibp {s : ℝ} (hs : 0 < s) (hs_le : s ≤ 1 / 2) :
    Integrable (fun p : (Fin 2 → ℝ) × ℝ => dtφSol p.1 p.2 * (bumpT s hs : ℝ → ℝ) p.2 * bumpW s hs p.1)
      ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 1))) ∧
    (∫ t in Set.Ioo (0 : ℝ) 1, ∫ x in Ω, φSol x t * deriv (bumpT s hs : ℝ → ℝ) t * bumpW s hs x) =
      -(∫ t in Set.Ioo (0 : ℝ) 1, ∫ x in Ω, dtφSol x t * (bumpT s hs : ℝ → ℝ) t * bumpW s hs x) := by
  have hs12_pos : 0 < s ^ 12 := pow_pos hs 12
  have hs12_le : s ^ 12 ≤ 1 / 4096 := by
    have : s ^ 12 ≤ (1 / 2 : ℝ) ^ 12 := pow_le_pow_left₀ (le_of_lt hs) hs_le 12
    linarith [show (1 / 2 : ℝ) ^ 12 = 1 / 4096 by norm_num]
  let ψ : ℝ → ℝ := bumpT s hs
  let w : (Fin 2 → ℝ) → ℝ := bumpW s hs
  let a_t : ℝ := 1 - 5 / 2 * s ^ 12
  let b_t : ℝ := 1 - 1 / 2 * s ^ 12
  have ha_pos : 0 < a_t := by dsimp [a_t]; linarith
  have hab : a_t < b_t := by dsimp [a_t, b_t]; linarith
  have hb_lt1 : b_t < 1 := by dsimp [b_t]; linarith
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := (bumpT s hs).contDiff
  have hdψ_cont : Continuous (deriv ψ) := hψ_cd.continuous_deriv (by simp)
  have hw_cont : Continuous w := (bumpW_contDiff hs).continuous
  have hδ_c : ContinuousOn δ (Set.Icc a_t b_t) := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    exact continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).rpow_const
      (Or.inl (show (1 : ℝ) - t ≠ 0 by linarith [ht.2, hb_lt1])))
  have hb_c : ContinuousOn (fun p : (Fin 2 → ℝ) × ℝ => (p.1 0 + 1) + δ p.2)
      (closedBox ×ˢ Set.Icc a_t b_t) :=
    (((continuous_apply 0).comp continuous_fst).add continuous_const).continuousOn.add
      (hδ_c.comp continuous_snd.continuousOn fun _ hp => hp.2)
  have hφ_box_cont : ContinuousOn (Function.uncurry φSol) (closedBox ×ˢ Set.Icc a_t b_t) :=
    hb_c.rpow_const fun p hp =>
      Or.inl (ne_of_gt (base_pos_of_mem_closedBox hp.1 (lt_of_le_of_lt hp.2.2 hb_lt1)))
  have hdt_box_cont : ContinuousOn (Function.uncurry dtφSol) (closedBox ×ˢ Set.Icc a_t b_t) := by
    have h1_c : ContinuousOn (fun p : (Fin 2 → ℝ) × ℝ => (1 - p.2) ^ (-1 / 3 : ℝ))
        (closedBox ×ˢ Set.Icc a_t b_t) := by
      intro p hp
      refine ContinuousAt.continuousWithinAt ?_
      exact (continuousAt_const.sub continuousAt_snd).rpow_const
        (Or.inl (show (1 : ℝ) - p.2 ≠ 0 by linarith [hp.2.2, hb_lt1]))
    exact (continuousOn_const.mul h1_c).mul
      (hb_c.rpow_const fun p hp =>
        Or.inl (ne_of_gt (base_pos_of_mem_closedBox hp.1 (lt_of_le_of_lt hp.2.2 hb_lt1))))
  have hIcc_sub : Set.Icc a_t b_t ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨lt_of_lt_of_le ha_pos ht.1, lt_of_le_of_lt ht.2 hb_lt1⟩
  have hEq_dom : (Ω ×ˢ Set.Ioo (0 : ℝ) 1) =
      (Ω ×ˢ Set.Icc a_t b_t) ∪ ((Ω ×ˢ Set.Ioo (0 : ℝ) 1) \ (Ω ×ˢ Set.Icc a_t b_t)) :=
    (Set.union_sdiff_cancel (Set.prod_mono Subset.rfl hIcc_sub)).symm
  have hint_φdψ : Integrable (fun p : (Fin 2 → ℝ) × ℝ => φSol p.1 p.2 * deriv ψ p.2 * w p.1)
      ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 1))) := by
    have hsub_int : IntegrableOn (fun p : (Fin 2 → ℝ) × ℝ => φSol p.1 p.2 * deriv ψ p.2 * w p.1)
        (Ω ×ˢ Set.Icc a_t b_t) volume := by
      have hcont_all : ContinuousOn (fun p : (Fin 2 → ℝ) × ℝ => φSol p.1 p.2 * deriv ψ p.2 * w p.1)
          (closedBox ×ˢ Set.Icc a_t b_t) :=
        (hφ_box_cont.mul (hdψ_cont.comp continuous_snd).continuousOn).mul
          (hw_cont.comp continuous_fst).continuousOn
      exact (hcont_all.integrableOn_compact (isCompact_closedBox.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ω_subset_closedBox Subset.rfl)
    rw [← volume_restrict_prod]
    change IntegrableOn _ (Ω ×ˢ Set.Ioo (0 : ℝ) 1) volume
    rw [hEq_dom]
    refine hsub_int.union ?_
    rw [MeasureTheory.integrableOn_iff_comap_subtypeVal
      ((measurableSet_Ω.prod measurableSet_Ioo).diff (measurableSet_Ω.prod measurableSet_Icc))]
    refine (MeasureTheory.integrable_zero _ _ _).congr (ae_of_all _ fun ⟨p, hp⟩ => ?_)
    have ht : p.2 ∉ Set.Icc a_t b_t := fun h => hp.2 ⟨hp.1.1, h⟩
    dsimp only [Function.comp_def, ψ]
    rw [deriv_bumpT_zero_of_not_mem hs ht, mul_zero, zero_mul]
    rfl
  have hint_dtψ : Integrable (fun p : (Fin 2 → ℝ) × ℝ => dtφSol p.1 p.2 * ψ p.2 * w p.1)
      ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 1))) := by
    have hsub_int : IntegrableOn (fun p : (Fin 2 → ℝ) × ℝ => dtφSol p.1 p.2 * ψ p.2 * w p.1)
        (Ω ×ˢ Set.Icc a_t b_t) volume := by
      have hcont_all : ContinuousOn (fun p : (Fin 2 → ℝ) × ℝ => dtφSol p.1 p.2 * ψ p.2 * w p.1)
          (closedBox ×ˢ Set.Icc a_t b_t) :=
        (hdt_box_cont.mul (hψ_cd.continuous.comp continuous_snd).continuousOn).mul
          (hw_cont.comp continuous_fst).continuousOn
      exact (hcont_all.integrableOn_compact (isCompact_closedBox.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ω_subset_closedBox Subset.rfl)
    rw [← volume_restrict_prod]
    change IntegrableOn _ (Ω ×ˢ Set.Ioo (0 : ℝ) 1) volume
    rw [hEq_dom]
    refine hsub_int.union ?_
    rw [MeasureTheory.integrableOn_iff_comap_subtypeVal
      ((measurableSet_Ω.prod measurableSet_Ioo).diff (measurableSet_Ω.prod measurableSet_Icc))]
    refine (MeasureTheory.integrable_zero _ _ _).congr (ae_of_all _ fun ⟨p, hp⟩ => ?_)
    have ht : p.2 ∉ Set.Icc a_t b_t := fun h => hp.2 ⟨hp.1.1, h⟩
    dsimp only [Function.comp_def, ψ]
    rw [bumpT_zero_of_not_mem hs (fun h => ht (Set.Ioo_subset_Icc_self h)), mul_zero, zero_mul]
    rfl
  refine ⟨hint_dtψ, ?_⟩
  have hLswap : (∫ t in Set.Ioo (0 : ℝ) 1, ∫ x in Ω, φSol x t * deriv ψ t * w x) =
      ∫ x in Ω, ∫ t in Set.Ioo (0 : ℝ) 1, φSol x t * deriv ψ t * w x :=
    MeasureTheory.integral_integral_swap hint_φdψ.swap
  have hRswap : (∫ t in Set.Ioo (0 : ℝ) 1, ∫ x in Ω, dtφSol x t * ψ t * w x) =
      ∫ x in Ω, ∫ t in Set.Ioo (0 : ℝ) 1, dtφSol x t * ψ t * w x :=
    MeasureTheory.integral_integral_swap hint_dtψ.swap
  rw [hLswap, hRswap, ← MeasureTheory.integral_neg]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ω
  intro x hx
  have h1 : (∫ t in Set.Ioo (0 : ℝ) 1, φSol x t * deriv ψ t * w x) =
      (∫ t in Set.Icc a_t b_t, φSol x t * deriv ψ t) * w x := by
    rw [MeasureTheory.integral_mul_const]
    congr 1
    apply MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      measurableSet_Ioo.nullMeasurableSet hIcc_sub
    filter_upwards with t ht
    rw [deriv_bumpT_zero_of_not_mem hs ht.2, mul_zero]
  have h2 : (∫ t in Set.Ioo (0 : ℝ) 1, dtφSol x t * ψ t * w x) =
      (∫ t in Set.Icc a_t b_t, dtφSol x t * ψ t) * w x := by
    rw [MeasureTheory.integral_mul_const]
    congr 1
    apply MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      measurableSet_Ioo.nullMeasurableSet hIcc_sub
    filter_upwards with t ht
    dsimp only [ψ]
    rw [bumpT_zero_of_not_mem hs (fun h => ht.2 (Set.Ioo_subset_Icc_self h)), mul_zero]
  dsimp only
  rw [h1, h2, ← neg_mul]
  congr 1
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (le_of_lt hab),
      ← intervalIntegral.integral_of_le (le_of_lt hab)]
  have hc1 : ContinuousOn (fun t : ℝ => φSol x t * deriv ψ t) (Set.Icc a_t b_t) :=
    (hφ_box_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht => ⟨Ω_subset_closedBox hx, ht⟩).mul hdψ_cont.continuousOn
  have hc2 : ContinuousOn (fun t : ℝ => dtφSol x t * ψ t) (Set.Icc a_t b_t) :=
    (hdt_box_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht => ⟨Ω_subset_closedBox hx, ht⟩).mul hψ_cd.continuous.continuousOn
  have hftc : (∫ t in a_t..b_t, (dtφSol x t * ψ t + φSol x t * deriv ψ t)) =
      φSol x b_t * ψ b_t - φSol x a_t * ψ a_t := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => φSol x t * ψ t)
    · intro t ht
      rw [Set.uIcc_of_le (le_of_lt hab)] at ht
      exact (hasDerivAt_φSol_t (Ω_subset_closedBox hx 0 (Set.mem_univ 0)).1
        (lt_of_le_of_lt ht.2 hb_lt1)).mul (hψ_cd.differentiable (by simp) t).hasDerivAt
    · exact (hc2.add hc1).intervalIntegrable_of_Icc (le_of_lt hab)
  have hψ_a : ψ a_t = 0 := bumpT_zero_of_not_mem hs (fun h => lt_irrefl _ h.1)
  have hψ_b : ψ b_t = 0 := bumpT_zero_of_not_mem hs (fun h => lt_irrefl _ h.2)
  rw [hψ_b, hψ_a, mul_zero, mul_zero, sub_self,
      intervalIntegral.integral_add (hc2.intervalIntegrable_of_Icc (le_of_lt hab))
        (hc1.intervalIntegrable_of_Icc (le_of_lt hab))] at hftc
  linarith

private lemma bump_lhs_lb {s : ℝ} (hs : 0 < s) (hs_le : s ≤ 1 / 2)
    (hint_dtψ : Integrable (fun p : (Fin 2 → ℝ) × ℝ => dtφSol p.1 p.2 * (bumpT s hs : ℝ → ℝ) p.2 * bumpW s hs p.1)
      ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 1)))) :
    (1 / 256 : ℝ) * s ^ 11 ≤
      ∫ t in Set.Ioo (0 : ℝ) 1, ∫ x in Ω, dtφSol x t * (bumpT s hs : ℝ → ℝ) t * bumpW s hs x := by
  have hs12_pos : 0 < s ^ 12 := pow_pos hs 12
  have hs8_pos : 0 < s ^ 8 := pow_pos hs 8
  have hs4_pos : 0 < s ^ 4 := pow_pos hs 4
  have hs12_le : s ^ 12 ≤ 1 / 4096 := by
    have : s ^ 12 ≤ (1 / 2 : ℝ) ^ 12 := pow_le_pow_left₀ (le_of_lt hs) hs_le 12
    linarith [show (1 / 2 : ℝ) ^ 12 = 1 / 4096 by norm_num]
  have hinnerX_sub_Ω : innerBoxX s ⊆ Ω := by
    have hsub : innerBoxX s ⊆ outerBoxX s := by
      intro x hx
      rw [innerBoxX, mem_rect2_iff] at hx
      rw [outerBoxX, mem_rect2_iff]
      exact ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩,
             ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
    exact hsub.trans (outerBoxX_subset_Ω hs hs_le)
  have hinnerT_sub : innerIntT s ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hvol_innerX : volume (innerBoxX s) = ENNReal.ofReal (s ^ 12) := by
    rw [innerBoxX, volume_rect2, Real.volume_Ioo, Real.volume_Ioo,
        ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  have hvol_innerT : volume (innerIntT s) = ENNReal.ofReal (s ^ 12) := by
    rw [innerIntT, Real.volume_Ioo]; congr 1; ring
  have hprod_eq : (∫ t in Set.Ioo (0 : ℝ) 1, ∫ x in Ω, dtφSol x t * (bumpT s hs : ℝ → ℝ) t * bumpW s hs x) =
      ∫ p in Ω ×ˢ Set.Ioo (0 : ℝ) 1, dtφSol p.1 p.2 * (bumpT s hs : ℝ → ℝ) p.2 * bumpW s hs p.1 := by
    rw [volume_restrict_prod, MeasureTheory.integral_prod_symm _ hint_dtψ]
  rw [hprod_eq]
  have hnn : ∀ p ∈ Ω ×ˢ Set.Ioo (0 : ℝ) 1,
      0 ≤ dtφSol p.1 p.2 * (bumpT s hs : ℝ → ℝ) p.2 * bumpW s hs p.1 := by
    intro p hp
    have hdt_nn : 0 ≤ dtφSol p.1 p.2 := by
      unfold dtφSol
      have : 0 ≤ 1 - p.2 := by linarith [hp.2.2]
      have : 0 ≤ (p.1 0 + 1) + δ p.2 := le_of_lt (base_pos_of_mem_closedBox (Ω_subset_closedBox hp.1) hp.2.2)
      positivity
    have hψ_nn : 0 ≤ (bumpT s hs : ℝ → ℝ) p.2 := (bumpT s hs).nonneg
    have hw_nn : 0 ≤ bumpW s hs p.1 := mul_nonneg (bumpX0 s hs).nonneg (bumpX1 s hs).nonneg
    positivity
  have hlb_on : ∀ p ∈ innerBoxX s ×ˢ innerIntT s,
      (1 / 256 : ℝ) * s⁻¹ ^ 13 ≤ dtφSol p.1 p.2 * (bumpT s hs : ℝ → ℝ) p.2 * bumpW s hs p.1 := by
    intro p hp
    have hx : p.1 0 ∈ Set.Ioo (-1 + 3 / 2 * s ^ 8) (-1 + 5 / 2 * s ^ 8) ∧
        p.1 1 ∈ Set.Ioo (-(1 / 2) * s ^ 4) (1 / 2 * s ^ 4) := mem_rect2_iff.mp hp.1
    have ht : 1 - 2 * s ^ 12 < p.2 ∧ p.2 < 1 - s ^ 12 := hp.2
    have hψ1 : (bumpT s hs : ℝ → ℝ) p.2 = 1 := (bumpT s hs).one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      change -(1 / 2 * s ^ 12) ≤ p.2 - (1 - 3 / 2 * s ^ 12) ∧ p.2 - (1 - 3 / 2 * s ^ 12) ≤ 1 / 2 * s ^ 12
      constructor <;> linarith [ht.1, ht.2])
    have hb0_1 : (bumpX0 s hs : ℝ → ℝ) (p.1 0) = 1 := (bumpX0 s hs).one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      change -(1 / 2 * s ^ 8) ≤ p.1 0 - (-1 + 2 * s ^ 8) ∧ p.1 0 - (-1 + 2 * s ^ 8) ≤ 1 / 2 * s ^ 8
      constructor <;> linarith [hx.1.1, hx.1.2])
    have hb1_1 : (bumpX1 s hs : ℝ → ℝ) (p.1 1) = 1 := (bumpX1 s hs).one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      change -(1 / 2 * s ^ 4) ≤ p.1 1 - 0 ∧ p.1 1 - 0 ≤ 1 / 2 * s ^ 4
      constructor <;> linarith [hx.2.1, hx.2.2])
    have hw1 : bumpW s hs p.1 = 1 := by simp [bumpW, hb0_1, hb1_1]
    rw [hψ1, hw1, mul_one, mul_one]
    have h1t_pos : 0 < 1 - p.2 := by linarith [ht.2]
    have h1t_le : 1 - p.2 ≤ 2 * s ^ 12 := by linarith [ht.1]
    have hterm1 : (1 / 2 : ℝ) * s⁻¹ ^ 4 ≤ (1 - p.2) ^ (-1 / 3 : ℝ) := by
      have hstep := Real.rpow_le_rpow_of_nonpos h1t_pos h1t_le (by norm_num : (-1 / 3 : ℝ) ≤ 0)
      have h2_le : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
        have h3 : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) ≤ (2 : ℝ) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 / 3 : ℝ),
          sq_nonneg ((2 : ℝ) ^ (1 / 3 : ℝ) - 2)]
      have hcalc : (2 * s ^ 12) ^ (-1 / 3 : ℝ) = (2 : ℝ) ^ (-1 / 3 : ℝ) * s⁻¹ ^ 4 := by
        rw [Real.mul_rpow (by norm_num) (le_of_lt hs12_pos), ← Real.rpow_natCast s 12,
            ← Real.rpow_mul (le_of_lt hs)]
        congr 1
        have hexp : ((12 : ℕ) : ℝ) * (-1 / 3 : ℝ) = -((4 : ℕ) : ℝ) := by norm_num
        rw [hexp, Real.rpow_neg (le_of_lt hs), Real.rpow_natCast, inv_pow]
      have h2inv : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-1 / 3 : ℝ) := by
        have hneg : (-1 / 3 : ℝ) = -(1 / 3 : ℝ) := by norm_num
        rw [hneg, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) h2_le
      rw [hcalc] at hstep
      have : (1 / 2 : ℝ) * s⁻¹ ^ 4 ≤ (2 : ℝ) ^ (-1 / 3 : ℝ) * s⁻¹ ^ 4 := by gcongr
      linarith
    have hδ_le : δ p.2 ≤ 3 * s ^ 8 := by
      have h2_le : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
        have h3 : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) ≤ (2 : ℝ) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 / 3 : ℝ),
          sq_nonneg ((2 : ℝ) ^ (2 / 3 : ℝ) - 2)]
      have hstep := Real.rpow_le_rpow (le_of_lt h1t_pos) h1t_le (by norm_num : (0 : ℝ) ≤ 2 / 3)
      have hcalc : (2 * s ^ 12) ^ (2 / 3 : ℝ) = (2 : ℝ) ^ (2 / 3 : ℝ) * s ^ 8 := by
        rw [Real.mul_rpow (by norm_num) (le_of_lt hs12_pos), ← Real.rpow_natCast s 12,
            ← Real.rpow_mul (le_of_lt hs)]
        congr 1
        have hexp : ((12 : ℕ) : ℝ) * (2 / 3 : ℝ) = ((8 : ℕ) : ℝ) := by norm_num
        rw [hexp, Real.rpow_natCast]
      rw [hcalc] at hstep
      unfold δ
      nlinarith
    have hbase_le : (p.1 0 + 1) + δ p.2 ≤ 8 * s ^ 8 := by linarith [hx.1.2]
    have hterm2 : (1 / 16 : ℝ) * s⁻¹ ^ 9 ≤ ((p.1 0 + 1) + δ p.2) ^ (-9 / 8 : ℝ) := by
      have hb_pos : 0 < (p.1 0 + 1) + δ p.2 :=
        base_pos_of_mem_closedBox (Ω_subset_closedBox (hinnerX_sub_Ω hp.1)) (hinnerT_sub hp.2).2
      have hstep := Real.rpow_le_rpow_of_nonpos hb_pos hbase_le (by norm_num : (-9 / 8 : ℝ) ≤ 0)
      have h8_le : (8 : ℝ) ^ (9 / 8 : ℝ) ≤ 16 := by
        have h8 : ((8 : ℝ) ^ (9 / 8 : ℝ)) ^ (8 : ℕ) ≤ (16 : ℝ) ^ (8 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        by_contra hgt; push Not at hgt
        have : (16 : ℝ) ^ (8 : ℕ) < ((8 : ℝ) ^ (9 / 8 : ℝ)) ^ (8 : ℕ) :=
          pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
        linarith
      have hcalc : (8 * s ^ 8) ^ (-9 / 8 : ℝ) = (8 : ℝ) ^ (-9 / 8 : ℝ) * s⁻¹ ^ 9 := by
        rw [Real.mul_rpow (by norm_num) (le_of_lt hs8_pos), ← Real.rpow_natCast s 8,
            ← Real.rpow_mul (le_of_lt hs)]
        congr 1
        have hexp : ((8 : ℕ) : ℝ) * (-9 / 8 : ℝ) = -((9 : ℕ) : ℝ) := by norm_num
        rw [hexp, Real.rpow_neg (le_of_lt hs), Real.rpow_natCast, inv_pow]
      have h8inv : (1 / 16 : ℝ) ≤ (8 : ℝ) ^ (-9 / 8 : ℝ) := by
        have hneg : (-9 / 8 : ℝ) = -(9 / 8 : ℝ) := by norm_num
        rw [hneg, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8), one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) h8_le
      rw [hcalc] at hstep
      have : (1 / 16 : ℝ) * s⁻¹ ^ 9 ≤ (8 : ℝ) ^ (-9 / 8 : ℝ) * s⁻¹ ^ 9 := by gcongr
      linarith
    unfold dtφSol
    have hmul := mul_le_mul hterm1 hterm2 (by positivity) (Real.rpow_nonneg (le_of_lt h1t_pos) _)
    have hpow_eq : s⁻¹ ^ 4 * s⁻¹ ^ 9 = s⁻¹ ^ 13 := by ring
    nlinarith [hpow_eq]
  have hint_dt_on : IntegrableOn (fun p : (Fin 2 → ℝ) × ℝ => dtφSol p.1 p.2 * (bumpT s hs : ℝ → ℝ) p.2 * bumpW s hs p.1)
      (Ω ×ˢ Set.Ioo (0 : ℝ) 1) volume := by
    rw [IntegrableOn, volume_restrict_prod]
    exact hint_dtψ
  have hmono1 : (∫ p in innerBoxX s ×ˢ innerIntT s, dtφSol p.1 p.2 * (bumpT s hs : ℝ → ℝ) p.2 * bumpW s hs p.1) ≤
      ∫ p in Ω ×ˢ Set.Ioo (0 : ℝ) 1, dtφSol p.1 p.2 * (bumpT s hs : ℝ → ℝ) p.2 * bumpW s hs p.1 :=
    MeasureTheory.setIntegral_mono_set hint_dt_on
      (ae_restrict_of_forall_mem (measurableSet_Ω.prod measurableSet_Ioo) hnn)
      (LE.le.eventuallyLE (Set.prod_mono hinnerX_sub_Ω hinnerT_sub))
  have hinner_meas : MeasurableSet (innerBoxX s ×ˢ innerIntT s) :=
    (MeasurableSet.univ_pi fun i => by rcases fin2_cases i with rfl | rfl <;> exact measurableSet_Ioo).prod measurableSet_Ioo
  have hvol_inner : volume (innerBoxX s ×ˢ innerIntT s) = ENNReal.ofReal (s ^ 24) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, hvol_innerX, hvol_innerT,
        ← ENNReal.ofReal_mul (le_of_lt hs12_pos)]
    congr 1; ring
  have hconst_int : IntegrableOn (fun _ : (Fin 2 → ℝ) × ℝ => (1 / 256 : ℝ) * s⁻¹ ^ 13)
      (innerBoxX s ×ˢ innerIntT s) volume :=
    integrableOn_const (by rw [hvol_inner]; exact ENNReal.ofReal_lt_top.ne)
  have hmono2 : (∫ _ in innerBoxX s ×ˢ innerIntT s, (1 / 256 : ℝ) * s⁻¹ ^ 13) ≤
      ∫ p in innerBoxX s ×ˢ innerIntT s, dtφSol p.1 p.2 * (bumpT s hs : ℝ → ℝ) p.2 * bumpW s hs p.1 :=
    MeasureTheory.setIntegral_mono_on hconst_int
      (hint_dt_on.mono_set (Set.prod_mono hinnerX_sub_Ω hinnerT_sub)) hinner_meas hlb_on
  have hconst_val : (∫ _ in innerBoxX s ×ˢ innerIntT s, (1 / 256 : ℝ) * s⁻¹ ^ 13) =
      (1 / 256 : ℝ) * s ^ 11 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, hvol_inner,
        ENNReal.toReal_ofReal (by positivity)]
    have hs0 : s ≠ 0 := ne_of_gt hs
    field_simp [hs0]
  linarith

private lemma bump_rhs_ub {g : (Fin 2 → ℝ) → ℝ → ℝ}
    (hg_lp : MemLp (Function.uncurry g) 2 (volume.restrict (Ω ×ˢ Set.Ioo (0 : ℝ) 1)))
    {s : ℝ} (hs : 0 < s) :
    (∫ t in Set.Ioo (0 : ℝ) 1, ∫ x in Ω, g x t * (bumpT s hs : ℝ → ℝ) t * bumpW s hs x) ≤
      (eLpNorm (Function.uncurry g) 2 (volume.restrict (Ω ×ˢ Set.Ioo (0 : ℝ) 1))).toReal * (3 * s ^ 12) := by
  let μ := volume.restrict (Ω ×ˢ Set.Ioo (0 : ℝ) 1)
  let ψw : (Fin 2 → ℝ) × ℝ → ℝ := fun p => (bumpT s hs : ℝ → ℝ) p.2 * bumpW s hs p.1
  let a_t : ℝ := 1 - 5 / 2 * s ^ 12
  let b_t : ℝ := 1 - 1 / 2 * s ^ 12
  have hs12_pos : 0 < s ^ 12 := pow_pos hs 12
  have hs8_pos : 0 < s ^ 8 := pow_pos hs 8
  have hs4_pos : 0 < s ^ 4 := pow_pos hs 4
  have hψw_le1 : ∀ p, ‖ψw p‖ ≤ 1 := by
    intro p
    have hnn : 0 ≤ ψw p :=
      mul_nonneg (bumpT s hs).nonneg (mul_nonneg (bumpX0 s hs).nonneg (bumpX1 s hs).nonneg)
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_one₀ (bumpT s hs).le_one (mul_nonneg (bumpX0 s hs).nonneg (bumpX1 s hs).nonneg)
      (mul_le_one₀ (bumpX0 s hs).le_one (bumpX1 s hs).nonneg (bumpX1 s hs).le_one)
  have hψw_cont : Continuous ψw :=
    ((bumpT s hs).continuous.comp continuous_snd).mul
      ((bumpW_contDiff hs).continuous.comp continuous_fst)
  have hψw_lp : MemLp ψw 2 μ := by
    have : IsFiniteMeasure μ := ⟨by simp [μ, volume_Ω_prod_Ioo_lt_top]⟩
    exact MemLp.of_bound hψw_cont.aestronglyMeasurable 1 (ae_of_all _ hψw_le1)
  have hψw_eLp : eLpNorm ψw 2 μ ≤ ENNReal.ofReal (3 * s ^ 12) := by
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, one_div]
    have hvol_outerX : volume (outerBoxX s) = ENNReal.ofReal (4 * s ^ 12) := by
      rw [outerBoxX, volume_rect2, Real.volume_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_mul (by linarith)]
      congr 1; ring
    have hvol_outerT : volume (Set.Icc a_t b_t) = ENNReal.ofReal (2 * s ^ 12) := by
      rw [Real.volume_Icc]; congr 1; dsimp [a_t, b_t]; ring
    have hvol_outer : volume (outerBoxX s ×ˢ Set.Icc a_t b_t) = ENNReal.ofReal (8 * s ^ 24) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, hvol_outerX, hvol_outerT,
          ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hlint_le : (∫⁻ p, ‖ψw p‖ₑ ^ (2 : ℝ) ∂μ) ≤ ENNReal.ofReal (9 * s ^ 24) := by
      have hpt : ∀ p, ‖ψw p‖ₑ ^ (2 : ℝ) ≤
          Set.indicator (outerBoxX s ×ˢ Set.Icc a_t b_t) (fun _ => (1 : ℝ≥0∞)) p := by
        intro p
        by_cases hp : p ∈ outerBoxX s ×ˢ Set.Icc a_t b_t
        · rw [Set.indicator_of_mem hp, enorm_sq_eq_ofReal]
          have h1 : ψw p ^ 2 ≤ 1 := by
            have := hψw_le1 p
            rw [Real.norm_eq_abs] at this
            nlinarith [sq_abs (ψw p), abs_nonneg (ψw p)]
          exact (ENNReal.ofReal_le_ofReal h1).trans (by simp)
        · rw [Set.indicator_of_notMem hp]
          have h0 : ψw p = 0 := by
            by_cases hx : p.1 ∈ outerBoxX s
            · have ht : p.2 ∉ Set.Icc a_t b_t := fun h => hp ⟨hx, h⟩
              simp [ψw, bumpT_zero_of_not_mem hs (fun h => ht (Set.Ioo_subset_Icc_self h))]
            · have hw0 : bumpW s hs p.1 = 0 := by
                by_contra hne; exact hx (support_bumpW_subset hs hne)
              simp [ψw, hw0]
          simp [h0]
      calc (∫⁻ p, ‖ψw p‖ₑ ^ (2 : ℝ) ∂μ)
          ≤ ∫⁻ p, Set.indicator (outerBoxX s ×ˢ Set.Icc a_t b_t) (fun _ => (1 : ℝ≥0∞)) p ∂μ :=
            MeasureTheory.lintegral_mono hpt
        _ = μ (outerBoxX s ×ˢ Set.Icc a_t b_t) := by
            rw [MeasureTheory.lintegral_indicator ((outerBoxX_isCompact s).isClosed.measurableSet.prod measurableSet_Icc),
                MeasureTheory.lintegral_const, one_mul, Measure.restrict_apply_univ]
        _ ≤ volume (outerBoxX s ×ˢ Set.Icc a_t b_t) := Measure.restrict_le_self _
        _ = ENNReal.ofReal (8 * s ^ 24) := hvol_outer
        _ ≤ ENNReal.ofReal (9 * s ^ 24) := ENNReal.ofReal_le_ofReal (by nlinarith [pow_pos hs 24])
    calc (∫⁻ p, ‖ψw p‖ₑ ^ (2 : ℝ) ∂μ) ^ (2⁻¹ : ℝ)
        ≤ (ENNReal.ofReal (9 * s ^ 24)) ^ (2⁻¹ : ℝ) := ENNReal.rpow_le_rpow hlint_le (by norm_num)
      _ = ENNReal.ofReal ((9 * s ^ 24) ^ (2⁻¹ : ℝ)) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)
      _ = ENNReal.ofReal (3 * s ^ 12) := by
          congr 1
          have h9 : 9 * s ^ 24 = (3 * s ^ 12) ^ (2 : ℕ) := by ring
          rw [h9, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
  have hint_gψw : Integrable (fun p : (Fin 2 → ℝ) × ℝ => g p.1 p.2 * ψw p) μ :=
    hg_lp.integrable_mul hψw_lp
  have hprod_g : (∫ t in Set.Ioo (0 : ℝ) 1, ∫ x in Ω, g x t * (bumpT s hs : ℝ → ℝ) t * bumpW s hs x) =
      ∫ p, g p.1 p.2 * ψw p ∂μ := by
    have hEq_fn : (fun p : (Fin 2 → ℝ) × ℝ => g p.1 p.2 * (bumpT s hs : ℝ → ℝ) p.2 * bumpW s hs p.1) =
        fun p => g p.1 p.2 * ψw p := by funext p; simp [ψw, mul_assoc]
    have hint' : Integrable (fun p : (Fin 2 → ℝ) × ℝ => g p.1 p.2 * (bumpT s hs : ℝ → ℝ) p.2 * bumpW s hs p.1)
        ((volume.restrict Ω).prod (volume.restrict (Set.Ioo 0 1))) := by
      rw [hEq_fn, ← volume_restrict_prod]
      exact hint_gψw
    rw [← MeasureTheory.integral_prod_symm _ hint', hEq_fn, ← volume_restrict_prod]
  rw [hprod_g]
  have hholder : (∫⁻ p, ‖g p.1 p.2 * ψw p‖ₑ ∂μ) ≤
      eLpNorm (Function.uncurry g) 2 μ * eLpNorm ψw 2 μ := by
    have hEq_en : (fun p : (Fin 2 → ℝ) × ℝ => ‖g p.1 p.2 * ψw p‖ₑ) =
        fun p => ‖Function.uncurry g p‖ₑ * ‖ψw p‖ₑ := by
      funext p; simp [Function.uncurry, enorm_mul]
    rw [hEq_en, MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
        MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, one_div]
    simpa [Pi.mul_apply, one_div] using ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      hg_lp.aestronglyMeasurable.enorm
      hψw_lp.aestronglyMeasurable.enorm
  have hle_norm : (∫ p, g p.1 p.2 * ψw p ∂μ) ≤ ‖∫ p, g p.1 p.2 * ψw p ∂μ‖ := le_abs_self _
  have hnorm_le : ‖∫ p, g p.1 p.2 * ψw p ∂μ‖ ≤
      (eLpNorm (Function.uncurry g) 2 μ * eLpNorm ψw 2 μ).toReal := by
    have h1 : ENNReal.ofReal ‖∫ p, g p.1 p.2 * ψw p ∂μ‖ ≤ ∫⁻ p, ‖g p.1 p.2 * ψw p‖ₑ ∂μ := by
      rw [Real.norm_eq_abs, ← Real.enorm_eq_ofReal_abs]
      exact MeasureTheory.enorm_integral_le_lintegral_enorm _
    have h2 := h1.trans hholder
    have hfin : eLpNorm (Function.uncurry g) 2 μ * eLpNorm ψw 2 μ ≠ ⊤ :=
      ENNReal.mul_ne_top hg_lp.eLpNorm_lt_top.ne hψw_lp.eLpNorm_lt_top.ne
    have h3 := ENNReal.toReal_mono hfin h2
    simpa [ENNReal.toReal_ofReal (norm_nonneg _)] using h3
  have hprod_toReal : (eLpNorm (Function.uncurry g) 2 μ * eLpNorm ψw 2 μ).toReal ≤
      (eLpNorm (Function.uncurry g) 2 μ).toReal * (3 * s ^ 12) := by
    rw [ENNReal.toReal_mul]
    have h2 : (eLpNorm ψw 2 μ).toReal ≤ 3 * s ^ 12 := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hψw_eLp
      rw [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 3 * s ^ 12)] at this
      exact this
    exact mul_le_mul_of_nonneg_left h2 ENNReal.toReal_nonneg
  linarith

private lemma not_inH1L2_φSol : ¬ InH1L2 Ω 1 φSol := by
  rintro ⟨g, _, hg_lp, hweak⟩
  let Cg : ℝ := (eLpNorm (Function.uncurry g) 2 (volume.restrict (Ω ×ˢ Set.Ioo (0 : ℝ) 1))).toReal
  have hCg_nn : 0 ≤ Cg := ENNReal.toReal_nonneg
  have hkey : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → (1 / 256 : ℝ) ≤ 3 * Cg * s := by
    intro s hs hs_le
    have hweak_sw := hweak (bumpT s hs) (bumpW s hs)
      (bumpT s hs).contDiff (bumpT s hs).hasCompactSupport (tsupport_bumpT_subset_Ioo hs hs_le)
      (bumpW_contDiff hs) (bumpW_hasCompactSupport hs)
      ((tsupport_bumpW_subset hs).trans (outerBoxX_subset_Ω hs hs_le))
    obtain ⟨hint_dtψ, hIBP⟩ := bump_integrable_and_ibp hs hs_le
    have hLHS := bump_lhs_lb hs hs_le hint_dtψ
    have hRHS := bump_rhs_ub hg_lp hs
    have hcomb : (1 / 256 : ℝ) * s ^ 11 ≤ 3 * Cg * s ^ 12 := by linarith
    have hs11_pos : 0 < s ^ 11 := pow_pos hs 11
    have h12 : s ^ 12 = s ^ 11 * s := by ring
    rw [h12] at hcomb
    nlinarith
  let s₀ : ℝ := min (1 / 2 : ℝ) (1 / (1000 * (Cg + 1)))
  have hs₀_pos : 0 < s₀ := lt_min (by norm_num) (by positivity)
  have hs₀_le1 : s₀ ≤ 1 / 2 := min_le_left _ _
  have hs₀_le2 : s₀ ≤ 1 / (1000 * (Cg + 1)) := min_le_right _ _
  have hbad := hkey s₀ hs₀_pos hs₀_le1
  have h3 : 3 * Cg * s₀ ≤ 3 / 1000 := by
    have h1 : 3 * Cg * s₀ ≤ 3 * Cg * (1 / (1000 * (Cg + 1))) :=
      mul_le_mul_of_nonneg_left hs₀_le2 (by linarith)
    have h2 : Cg / (Cg + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have h3' : 3 * Cg * (1 / (1000 * (Cg + 1))) = (3 / 1000) * (Cg / (Cg + 1)) := by
      have hpos : Cg + 1 ≠ 0 := by linarith
      field_simp [hpos]
    linarith [h1, h3', mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 3 / 1000)]
  linarith

private theorem disproof_proof : ¬ (type_of% @OMA.S_mo_402305.main) := by
  intro hmain
  have h := hmain 2 (by omega) 1 1 zero_lt_one zero_lt_one φ₀ fZero VField φSol gφSol
    inH1_φ₀ inL2H1_fZero inL2H1_VField hasL2H1Grad_φSol satisfiesIntegratedVarForm_φSol
  exact not_inH1L2_φSol h

end OMA.P_mo_402305

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402305.main) :=
  OMA.P_mo_402305.disproof_proof
