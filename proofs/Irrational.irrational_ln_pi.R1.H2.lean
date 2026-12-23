import OMAReductions.R_Irrational_irrational_ln_pi_R1

/-!
# Proof of `Irrational.irrational_ln_pi.R1.H2`

Proves that if `trdeg ℚ ℚ(a, i*b, 1, -1) ≥ 2`, then `a` and `b` are algebraically independent over `ℚ`.
-/

-- Step Irrational.irrational_ln_pi.R1.H2: hypothesis H2 of reduction Irrational.irrational_ln_pi.R1
-- Credit: @josephabickel

theorem OMA.solution : OMA.R_Irrational_irrational_ln_pi_R1.H2 := by
  intro a b htr
  let E : IntermediateField ℚ ℂ :=
    IntermediateField.adjoin ℚ ({(a : ℂ), Complex.I * (b : ℂ), 1, -1} : Set ℂ)
  let F : IntermediateField ℚ ℂ :=
    IntermediateField.adjoin ℚ ({(a : ℂ), (b : ℂ), Complex.I} : Set ℂ)
  have haF : (a : ℂ) ∈ F := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hbF : (b : ℂ) ∈ F := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hiF : Complex.I ∈ F := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hEF : E ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact haF
    · exact F.mul_mem hiF hbF
    · exact F.one_mem
    · exact F.neg_mem F.one_mem
  have htr_F : (2 : Cardinal) ≤ Algebra.trdeg ℚ F :=
    htr.trans (trdeg_le_of_injective (IntermediateField.inclusion hEF)
      (IntermediateField.inclusion hEF).injective)
  let aF : F := ⟨(a : ℂ), haF⟩
  let bF : F := ⟨(b : ℂ), hbF⟩
  let iF : F := ⟨Complex.I, hiF⟩
  let x : Fin 2 → F := ![aF, bF]
  let K : IntermediateField ℚ F := IntermediateField.adjoin ℚ (Set.range x)
  have haK : aF ∈ K := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hbK : bF ∈ K := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
  have hiF_int : IsIntegral K iF := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_add_C 1 (by norm_num)
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one]
      apply Subtype.ext
      change Complex.I ^ 2 + 1 = 0
      simp [Complex.I_sq]
  have htop : IntermediateField.adjoin K ({iF} : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    let L : IntermediateField ℚ ℂ :=
      ((IntermediateField.adjoin K ({iF} : Set F)).restrictScalars ℚ).map F.val
    have hFL : F ≤ L := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨aF, IntermediateField.algebraMap_mem _ (⟨aF, haK⟩ : K), rfl⟩
      · exact ⟨bF, IntermediateField.algebraMap_mem _ (⟨bF, hbK⟩ : K), rfl⟩
      · exact ⟨iF, IntermediateField.subset_adjoin K _ (Set.mem_singleton iF), rfl⟩
    obtain ⟨w, hw, hwy⟩ := hFL y.2
    have : w = y := Subtype.ext hwy
    rwa [← this]
  have hK_alg_F : Algebra.IsAlgebraic K F := by
    have h1 : Algebra.IsAlgebraic K (IntermediateField.adjoin K ({iF} : Set F)) :=
      IntermediateField.isAlgebraic_adjoin_simple hiF_int
    rw [htop] at h1
    refine ⟨fun y => ?_⟩
    obtain ⟨p, hp0, hp⟩ := h1.isAlgebraic ⟨y, trivial⟩
    refine ⟨p, hp0, ?_⟩
    have hval : (((Polynomial.aeval (⟨y, trivial⟩ : (⊤ : IntermediateField K F)) p) :
        (⊤ : IntermediateField K F)) : F) = 0 := by
      rw [hp]; rfl
    have hmap := Polynomial.aeval_algHom_apply (⊤ : IntermediateField K F).val (⟨y, trivial⟩ : (⊤ : IntermediateField K F)) p
    exact hmap.trans hval
  have hA_alg_F : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) F :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp hK_alg_F
  have hcard : Cardinal.mk (Fin 2) ≤ Algebra.trdeg ℚ F := by
    simpa using htr_F
  have htb : IsTranscendenceBasis ℚ x :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ x hcard
  have hx_indep : AlgebraicIndependent ℚ x := htb.1
  have hC_indep : AlgebraicIndependent ℚ (fun i : Fin 2 => (F.val (x i) : ℂ)) :=
    hx_indep.map' F.val.injective
  let φ : ℝ →ₐ[ℚ] ℂ :=
    { Complex.ofRealHom with
      commutes' := fun q => by simp }
  have hcomp : (fun i : Fin 2 => (F.val (x i) : ℂ)) = φ ∘ ![a, b] := by
    ext i; fin_cases i <;> rfl
  rw [hcomp] at hC_indep
  exact AlgebraicIndependent.of_comp φ hC_indep
