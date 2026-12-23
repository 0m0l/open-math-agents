-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2409_03687_R1
import Mathlib

/- Complete proof of OMA.R_arxiv_2409_03687_R1.H1 (the Diaconis-Shahshahani theorem
for the first trace moment of Haar-random unitary matrices):

For every k ≥ 1 and every n ≥ k, and for the Haar probability measure μ_n on U(n),
  ∫_{U ∈ U(n)} ‖trace(U^*)‖^(2k) dμ_n(U) = k!.

Proof outline:
1. Construct the Haar probability measure on compact U(n).
2. Realize the k-th tensor power representation ρ(X)_{I,J} = ∏_m X_{I_m, J_m} on
   N = Fin k → Fin n, and the Reynolds averaging projection
     P(A) = ∫_{U ∈ U(n)} ρ(U) A ρ(U)^* dμ_n(U).
   Its trace equals ∫ ‖trace(U^*)‖^(2k) dμ_n(U), while idempotence gives
   trace(P) = finrank(range P) = finrank(commutant of ρ(U(n))).
3. Zariski density via SVD (from the spectral theorem for X^* X) and univariate
   polynomial rigidity shows that any matrix commuting with ρ(U) for all U ∈ U(n)
   commutes with ρ(X) for all X ∈ M_n(ℂ).
4. Polarization shows span(range ρ) equals the centralizer of the permutation
   operators Π_σ (σ ∈ S_k).
5. The finite-dimensional bicommutant theorem for the *-subalgebra R = span{Π_σ}
   (using orthogonal projection onto R under the Frobenius inner product) shows
   R'' = R, so the commutant of ρ(U(n)) equals R.
6. For n ≥ k, the k! permutation operators Π_σ are linearly independent, so
   finrank(R) = k!. -/

open Filter MeasureTheory
open scoped Topology Matrix

namespace OMA.Proof_arxiv_2409_03687_R1_H1

abbrev UGroup (n : ℕ) := OMA.S_arxiv_2409_03687.UGroup n

abbrev Idx (k n : ℕ) := Fin k → Fin n

/-! ### Part 1: Compactness and Haar probability measure on U(n) -/

private lemma compact_uGroup (n : ℕ) : CompactSpace (UGroup n) := by
  have hclosed : IsClosed
      (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
    have hset : (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) =
        {A : Matrix (Fin n) (Fin n) ℂ | A * star A = 1} := by
      ext A
      exact Matrix.mem_unitaryGroup_iff
    rw [hset]
    exact isClosed_eq (continuous_id.mul continuous_star) continuous_const
  have hsub : (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) ⊆
      Set.pi Set.univ (fun _ : Fin n =>
        Set.pi Set.univ (fun _ : Fin n => Metric.closedBall (0 : ℂ) 1)) := by
    intro A hA i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hmul : star A * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hA
    have hjj : (star A * A) j j = 1 := by simp [hmul]
    have hsum : ∑ r : Fin n, ‖A r j‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hjj
      simp only [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hle : ‖A i j‖ ^ 2 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun r _ => sq_nonneg ‖A r j‖) (Finset.mem_univ i)
    nlinarith [norm_nonneg (A i j)]
  have hbox : IsCompact
      (Set.pi Set.univ (fun _ : Fin n =>
        Set.pi Set.univ (fun _ : Fin n => Metric.closedBall (0 : ℂ) 1)) :
        Set (Matrix (Fin n) (Fin n) ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  exact isCompact_iff_compactSpace.mp (hbox.of_isClosed_subset hclosed hsub)

private noncomputable def haarProb (n : ℕ) : @Measure (UGroup n) (borel _) :=
  letI : MeasurableSpace (UGroup n) := borel _
  haveI : BorelSpace (UGroup n) := ⟨rfl⟩
  haveI : CompactSpace (UGroup n) := compact_uGroup n
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp [Set.univ_nonempty]⟩

private lemma haarProb_isProbability (n : ℕ) :
    @IsProbabilityMeasure (UGroup n) (borel _) (haarProb n) := by
  let _ : MeasurableSpace (UGroup n) := borel _
  have : BorelSpace (UGroup n) := ⟨rfl⟩
  have : CompactSpace (UGroup n) := compact_uGroup n
  let K₀ : TopologicalSpace.PositiveCompacts (UGroup n) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp [Set.univ_nonempty]⟩
  exact ⟨by simpa [haarProb, K₀] using Measure.haarMeasure_self (K₀ := K₀)⟩

private lemma haarProb_isMulLeftInvariant (n : ℕ) :
    @Measure.IsMulLeftInvariant (UGroup n) (borel _) _ (haarProb n) := by
  let _ : MeasurableSpace (UGroup n) := borel _
  have : BorelSpace (UGroup n) := ⟨rfl⟩
  have : CompactSpace (UGroup n) := compact_uGroup n
  have : (haarProb n).IsHaarMeasure := by
    unfold haarProb
    exact Measure.isHaarMeasure_haarMeasure _
  exact Measure.IsHaarMeasure.toIsMulLeftInvariant

/-! ### Part 2: Tensor power representation and permutation operators -/

private def tensorPow (k : ℕ) {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Idx k n) (Idx k n) ℂ :=
  fun I J => ∏ m : Fin k, X (I m) (J m)

private lemma tensorPow_one (k n : ℕ) :
    tensorPow k (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext I J
  simp only [tensorPow, Matrix.one_apply]
  by_cases h : I = J
  · subst h
    simp
  · rw [if_neg h]
    have hex : ∃ m : Fin k, I m ≠ J m := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨m, hm⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ m) (if_neg hm)

private lemma tensorPow_mul (k : ℕ) {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    tensorPow k (X * Y) = tensorPow k X * tensorPow k Y := by
  ext I J
  simp only [tensorPow, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [Finset.prod_mul_distrib]

private lemma tensorPow_conjTranspose (k : ℕ) {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    tensorPow k Xᴴ = (tensorPow k X)ᴴ := by
  ext I J
  simp [tensorPow, Matrix.conjTranspose_apply]

private lemma tensorPow_unitary_mul_conjTranspose (k : ℕ) {n : ℕ} (U : UGroup n) :
    tensorPow k U.val * (tensorPow k U.val)ᴴ = 1 := by
  rw [← tensorPow_conjTranspose, ← tensorPow_mul]
  have hU : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  rw [hU, tensorPow_one]

private lemma tensorPow_conjTranspose_mul_unitary (k : ℕ) {n : ℕ} (U : UGroup n) :
    (tensorPow k U.val)ᴴ * tensorPow k U.val = 1 := by
  rw [← tensorPow_conjTranspose, ← tensorPow_mul]
  have hU : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  rw [hU, tensorPow_one]

private lemma trace_tensorPow (k : ℕ) {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    (tensorPow k X).trace = X.trace ^ k := by
  have h := Fintype.prod_sum (fun (_ : Fin k) (r : Fin n) => X r r)
  simpa [Matrix.trace, Matrix.diag, tensorPow] using h.symm

private lemma continuous_tensorPow_entry (k : ℕ) {n : ℕ} (I J : Idx k n) :
    Continuous (fun U : UGroup n => tensorPow k U.val I J) := by
  unfold tensorPow
  refine continuous_finsetProd Finset.univ fun m _ => ?_
  exact (continuous_apply (J m)).comp ((continuous_apply (I m)).comp continuous_subtype_val)

private def permMat (k n : ℕ) (σ : Equiv.Perm (Fin k)) :
    Matrix (Idx k n) (Idx k n) ℂ :=
  fun I J => if I ∘ σ = J then 1 else 0

private lemma permMat_one (k n : ℕ) :
    permMat k n 1 = 1 := by
  ext I J
  simp [permMat, Matrix.one_apply]

private lemma permMat_mul (k n : ℕ) (σ τ : Equiv.Perm (Fin k)) :
    permMat k n (σ * τ) = permMat k n σ * permMat k n τ := by
  ext I J
  simp only [permMat, Matrix.mul_apply]
  rw [Finset.sum_eq_single (I ∘ σ)]
  · simp only [↓reduceIte, one_mul]
    rfl
  · intro K _ hK
    rw [if_neg (Ne.symm hK), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma permMat_conjTranspose (k n : ℕ) (σ : Equiv.Perm (Fin k)) :
    (permMat k n σ)ᴴ = permMat k n σ⁻¹ := by
  ext I J
  simp only [Matrix.conjTranspose_apply, permMat]
  have hiff : J ∘ σ = I ↔ I ∘ ⇑(σ⁻¹) = J := by
    constructor
    · intro h
      funext m
      have := congrFun h (σ⁻¹ m)
      simpa using this.symm
    · intro h
      funext m
      have := congrFun h (σ m)
      simpa using this.symm
  by_cases h : J ∘ σ = I
  · rw [if_pos h, if_pos (hiff.mp h), star_one]
  · rw [if_neg h, if_neg (mt hiff.mpr h), star_zero]

private lemma permMat_mul_apply (k n : ℕ) (σ : Equiv.Perm (Fin k))
    (A : Matrix (Idx k n) (Idx k n) ℂ) (I J : Idx k n) :
    (permMat k n σ * A) I J = A (I ∘ σ) J := by
  simp only [Matrix.mul_apply, permMat]
  rw [Finset.sum_eq_single (I ∘ σ)]
  · simp
  · intro K _ hK
    rw [if_neg (Ne.symm hK), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma mul_permMat_apply (k n : ℕ) (σ : Equiv.Perm (Fin k))
    (A : Matrix (Idx k n) (Idx k n) ℂ) (I J : Idx k n) :
    (A * permMat k n σ) I J = A I (J ∘ ⇑(σ⁻¹)) := by
  simp only [Matrix.mul_apply, permMat]
  rw [Finset.sum_eq_single (J ∘ ⇑(σ⁻¹))]
  · have heq : (J ∘ ⇑(σ⁻¹)) ∘ σ = J := by
      funext m
      simp
    rw [if_pos heq, mul_one]
  · intro K _ hK
    have hne : K ∘ σ ≠ J := by
      intro heq
      apply hK
      funext m
      have := congrFun heq (σ⁻¹ m)
      simpa using this
    rw [if_neg hne, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma permMat_comm_tensorPow (k n : ℕ) (σ : Equiv.Perm (Fin k))
    (X : Matrix (Fin n) (Fin n) ℂ) :
    permMat k n σ * tensorPow k X = tensorPow k X * permMat k n σ := by
  ext I J
  rw [permMat_mul_apply, mul_permMat_apply]
  simp only [tensorPow, Function.comp_apply]
  symm
  rw [← Equiv.prod_comp σ]
  refine Finset.prod_congr rfl fun m _ => ?_
  simp

private lemma linearIndependent_permMat {k n : ℕ} (hkn : k ≤ n) :
    LinearIndependent ℂ (permMat k n) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc τ
  let I₀ : Idx k n := fun m => ⟨m.val, lt_of_lt_of_le m.isLt hkn⟩
  have hI₀_inj : Function.Injective I₀ := fun a b hab =>
    Fin.ext (by simpa [I₀] using congrArg Fin.val hab)
  have hev : (∑ σ : Equiv.Perm (Fin k), c σ • permMat k n σ) I₀ (I₀ ∘ τ) = 0 := by
    rw [hc]
    rfl
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, permMat] at hev
  rw [Finset.sum_eq_single τ] at hev
  · simpa using hev
  · intro σ _ hσ
    have hne : I₀ ∘ σ ≠ I₀ ∘ τ := by
      intro heq
      exact hσ (Equiv.ext fun m => hI₀_inj (congrFun heq m))
    rw [if_neg hne, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### Part 3: Reynolds averaging projection and trace computation -/

private def commutant (k n : ℕ) : Submodule ℂ (Matrix (Idx k n) (Idx k n) ℂ) where
  carrier := {A | ∀ U : UGroup n, tensorPow k U.val * A = A * tensorPow k U.val}
  add_mem' ha hb U := by rw [mul_add, add_mul, ha U, hb U]
  zero_mem' U := by simp
  smul_mem' c A hA U := by rw [Matrix.mul_smul, Matrix.smul_mul, hA U]

private lemma integrable_conj_entry (k : ℕ) {n : ℕ}
    (μ : @Measure (UGroup n) (borel _))
    (hprob : @IsProbabilityMeasure (UGroup n) (borel _) μ)
    (A : Matrix (Idx k n) (Idx k n) ℂ) (I J : Idx k n) :
    letI : MeasurableSpace (UGroup n) := borel _
    Integrable (fun U : UGroup n => (tensorPow k U.val * A * (tensorPow k U.val)ᴴ) I J) μ := by
  let _ : MeasurableSpace (UGroup n) := borel _
  have : BorelSpace (UGroup n) := ⟨rfl⟩
  have : CompactSpace (UGroup n) := compact_uGroup n
  have : IsProbabilityMeasure μ := hprob
  have hcont : Continuous
      (fun U : UGroup n => (tensorPow k U.val * A * (tensorPow k U.val)ᴴ) I J) := by
    have hform :
        (fun U : UGroup n => (tensorPow k U.val * A * (tensorPow k U.val)ᴴ) I J) =
        fun U => ∑ K : Idx k n, (∑ L : Idx k n, tensorPow k U.val I L * A L K) *
          star (tensorPow k U.val J K) := by
      funext U
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hform]
    refine continuous_finsetSum Finset.univ fun K _ => ?_
    refine Continuous.mul ?_ (continuous_star.comp (continuous_tensorPow_entry k J K))
    refine continuous_finsetSum Finset.univ fun L _ => ?_
    exact (continuous_tensorPow_entry k I L).mul continuous_const
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private noncomputable def reynoldsProj (k : ℕ) {n : ℕ}
    (μ : @Measure (UGroup n) (borel _))
    (hprob : @IsProbabilityMeasure (UGroup n) (borel _) μ) :
    Matrix (Idx k n) (Idx k n) ℂ →ₗ[ℂ] Matrix (Idx k n) (Idx k n) ℂ where
  toFun A I J :=
    letI : MeasurableSpace (UGroup n) := borel _
    ∫ U : UGroup n, (tensorPow k U.val * A * (tensorPow k U.val)ᴴ) I J ∂μ
  map_add' A B := by
    let _ : MeasurableSpace (UGroup n) := borel _
    ext I J
    simp only [Matrix.add_apply, mul_add, add_mul]
    exact integral_add (integrable_conj_entry k μ hprob A I J)
      (integrable_conj_entry k μ hprob B I J)
  map_smul' c A := by
    let _ : MeasurableSpace (UGroup n) := borel _
    ext I J
    simp only [Matrix.smul_apply, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_eq_mul]
    exact integral_const_mul c _

private lemma reynoldsProj_mem_commutant (k : ℕ) {n : ℕ}
    (μ : @Measure (UGroup n) (borel _))
    (hprob : @IsProbabilityMeasure (UGroup n) (borel _) μ)
    (hinv : @Measure.IsMulLeftInvariant (UGroup n) (borel _) _ μ)
    (A : Matrix (Idx k n) (Idx k n) ℂ) :
    reynoldsProj k μ hprob A ∈ commutant k n := by
  let _ : MeasurableSpace (UGroup n) := borel _
  have : BorelSpace (UGroup n) := ⟨rfl⟩
  have : CompactSpace (UGroup n) := compact_uGroup n
  have : IsProbabilityMeasure μ := hprob
  have : μ.IsMulLeftInvariant := hinv
  have : MeasurableMul (UGroup n) :=
    ⟨fun g => (continuous_const.mul continuous_id).measurable,
     fun g => (continuous_id.mul continuous_const).measurable⟩
  intro V
  have hconj : tensorPow k V.val * reynoldsProj k μ hprob A * (tensorPow k V.val)ᴴ =
      reynoldsProj k μ hprob A := by
    ext I J
    have hR : ∀ M a b, reynoldsProj k μ hprob M a b =
        ∫ U : UGroup n, (tensorPow k U.val * M * (tensorPow k U.val)ᴴ) a b ∂μ :=
      fun _ _ _ => rfl
    simp only [Matrix.mul_apply]
    simp only [hR]
    have hstep1 :
        ∑ K : Idx k n,
          (∑ L : Idx k n, tensorPow k V.val I L *
            ∫ U : UGroup n, (tensorPow k U.val * A * (tensorPow k U.val)ᴴ) L K ∂μ) *
          (tensorPow k V.val)ᴴ K J =
        ∫ U : UGroup n,
          (tensorPow k V.val * (tensorPow k U.val * A * (tensorPow k U.val)ᴴ) *
            (tensorPow k V.val)ᴴ) I J ∂μ := by
      have hinner : ∀ K : Idx k n,
          (∑ L : Idx k n, tensorPow k V.val I L *
            ∫ U : UGroup n, (tensorPow k U.val * A * (tensorPow k U.val)ᴴ) L K ∂μ) *
          (tensorPow k V.val)ᴴ K J =
          ∫ U : UGroup n,
            (∑ L : Idx k n, tensorPow k V.val I L *
              (tensorPow k U.val * A * (tensorPow k U.val)ᴴ) L K) *
            (tensorPow k V.val)ᴴ K J ∂μ := by
        intro K
        rw [integral_mul_const]
        congr 1
        have hmul_in : ∀ L : Idx k n,
            tensorPow k V.val I L *
              ∫ U : UGroup n, (tensorPow k U.val * A * (tensorPow k U.val)ᴴ) L K ∂μ =
            ∫ U : UGroup n,
              tensorPow k V.val I L * (tensorPow k U.val * A * (tensorPow k U.val)ᴴ) L K ∂μ :=
          fun L => (integral_const_mul _ _).symm
        simp_rw [hmul_in]
        rw [← integral_finsetSum]
        intro L _
        exact (integrable_conj_entry k μ hprob A L K).const_mul _
      simp_rw [hinner]
      rw [← integral_finsetSum]
      · refine integral_congr_ae (Eventually.of_forall fun U => ?_)
        simp [Matrix.mul_apply]
      · intro K _
        refine Integrable.mul_const ?_ _
        refine integrable_finsetSum Finset.univ fun L _ => ?_
        exact (integrable_conj_entry k μ hprob A L K).const_mul _
    rw [hstep1]
    have hshift :
        (fun U : UGroup n =>
          (tensorPow k V.val * (tensorPow k U.val * A * (tensorPow k U.val)ᴴ) *
            (tensorPow k V.val)ᴴ) I J) =
        fun U : UGroup n =>
          (tensorPow k (V * U).val * A * (tensorPow k (V * U).val)ᴴ) I J := by
      funext U
      have hVU : tensorPow k (V * U).val = tensorPow k V.val * tensorPow k U.val :=
        tensorPow_mul k V.val U.val
      rw [hVU, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hshift]
    exact integral_mul_left_eq_self
      (fun U : UGroup n => (tensorPow k U.val * A * (tensorPow k U.val)ᴴ) I J) V
  calc
    tensorPow k V.val * reynoldsProj k μ hprob A
        = tensorPow k V.val * reynoldsProj k μ hprob A *
            ((tensorPow k V.val)ᴴ * tensorPow k V.val) := by
          rw [tensorPow_conjTranspose_mul_unitary, mul_one]
    _ = (tensorPow k V.val * reynoldsProj k μ hprob A * (tensorPow k V.val)ᴴ) *
          tensorPow k V.val := by
          simp only [Matrix.mul_assoc]
    _ = reynoldsProj k μ hprob A * tensorPow k V.val := by rw [hconj]

private lemma reynoldsProj_eq_self_of_mem_commutant (k : ℕ) {n : ℕ}
    (μ : @Measure (UGroup n) (borel _))
    (hprob : @IsProbabilityMeasure (UGroup n) (borel _) μ)
    {A : Matrix (Idx k n) (Idx k n) ℂ} (hA : A ∈ commutant k n) :
    reynoldsProj k μ hprob A = A := by
  let _ : MeasurableSpace (UGroup n) := borel _
  have : IsProbabilityMeasure μ := hprob
  ext I J
  change ∫ U : UGroup n, (tensorPow k U.val * A * (tensorPow k U.val)ᴴ) I J ∂μ = A I J
  have hconst : ∀ U : UGroup n,
      (tensorPow k U.val * A * (tensorPow k U.val)ᴴ) I J = A I J := by
    intro U
    rw [hA U, Matrix.mul_assoc, tensorPow_unitary_mul_conjTranspose, mul_one]
  simp [hconst]

private lemma reynoldsProj_comp_self (k : ℕ) {n : ℕ}
    (μ : @Measure (UGroup n) (borel _))
    (hprob : @IsProbabilityMeasure (UGroup n) (borel _) μ)
    (hinv : @Measure.IsMulLeftInvariant (UGroup n) (borel _) _ μ) :
    (reynoldsProj k μ hprob).comp (reynoldsProj k μ hprob) = reynoldsProj k μ hprob := by
  ext A I J
  exact congrFun (congrFun
    (reynoldsProj_eq_self_of_mem_commutant k μ hprob (reynoldsProj_mem_commutant k μ hprob hinv A))
    I) J

private lemma range_reynoldsProj (k : ℕ) {n : ℕ}
    (μ : @Measure (UGroup n) (borel _))
    (hprob : @IsProbabilityMeasure (UGroup n) (borel _) μ)
    (hinv : @Measure.IsMulLeftInvariant (UGroup n) (borel _) _ μ) :
    LinearMap.range (reynoldsProj k μ hprob) = commutant k n := by
  ext A
  constructor
  · rintro ⟨B, rfl⟩
    exact reynoldsProj_mem_commutant k μ hprob hinv B
  · intro hA
    exact ⟨A, reynoldsProj_eq_self_of_mem_commutant k μ hprob hA⟩

private lemma trace_reynoldsProj (k : ℕ) {n : ℕ}
    (μ : @Measure (UGroup n) (borel _))
    (hprob : @IsProbabilityMeasure (UGroup n) (borel _) μ) :
    letI : MeasurableSpace (UGroup n) := borel _
    LinearMap.trace ℂ (Matrix (Idx k n) (Idx k n) ℂ) (reynoldsProj k μ hprob) =
      ∫ U : UGroup n, (‖Matrix.trace (star U.val)‖ : ℂ) ^ (2 * k) ∂μ := by
  let _ : MeasurableSpace (UGroup n) := borel _
  have : BorelSpace (UGroup n) := ⟨rfl⟩
  have : CompactSpace (UGroup n) := compact_uGroup n
  have : IsProbabilityMeasure μ := hprob
  let b := Matrix.stdBasis ℂ (Idx k n) (Idx k n)
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag]
  have hdiag : ∀ p : Idx k n × Idx k n,
      (LinearMap.toMatrix b b (reynoldsProj k μ hprob)) p p =
      ∫ U : UGroup n, tensorPow k U.val p.1 p.1 *
        star (tensorPow k U.val p.2 p.2) ∂μ := by
    intro p
    rw [LinearMap.toMatrix_apply]
    have hbp : b p = Matrix.single p.1 p.2 (1 : ℂ) := Matrix.stdBasis_eq_single ℂ p.1 p.2
    rw [hbp]
    have hrepr : ∀ M : Matrix (Idx k n) (Idx k n) ℂ, b.repr M p = M p.1 p.2 := by
      intro M
      simp [b, Matrix.stdBasis]
    rw [hrepr]
    simp only [reynoldsProj, LinearMap.coe_mk]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single p.2]
    · rw [Finset.sum_eq_single p.1]
      · simp
      · intro L _ hL
        simp [Ne.symm hL]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro K _ hK
      have hz : ∑ L : Idx k n, tensorPow k U.val p.1 L *
          (if p.1 = L ∧ p.2 = K then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun L _ => ?_
        simp [Ne.symm hK]
      rw [hz, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp_rw [hdiag]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    rw [Fintype.sum_prod_type]
    have hfac :
        ∑ I : Idx k n, ∑ J : Idx k n,
          tensorPow k U.val I I * star (tensorPow k U.val J J) =
        (∑ I : Idx k n, tensorPow k U.val I I) *
        (∑ J : Idx k n, star (tensorPow k U.val J J)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.mul_sum]
    rw [hfac, ← star_sum]
    have htr1 : ∑ I : Idx k n, tensorPow k U.val I I = U.val.trace ^ k :=
      trace_tensorPow k U.val
    rw [htr1, star_pow, ← mul_pow]
    have hnorm : U.val.trace * star U.val.trace = (‖(star U.val).trace‖ : ℂ) ^ 2 := by
      have hst : (star U.val).trace = star U.val.trace := by
        simp [Matrix.trace, Matrix.diag]
      rw [hst, norm_star, RCLike.star_def, Complex.mul_conj']
    rw [hnorm, ← pow_mul]
    rfl
  · intro p _
    have hcont : Continuous (fun U : UGroup n =>
        tensorPow k U.val p.1 p.1 * star (tensorPow k U.val p.2 p.2)) :=
      (continuous_tensorPow_entry k p.1 p.1).mul
        (continuous_star.comp (continuous_tensorPow_entry k p.2 p.2))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma trace_of_idempotent {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (P : E →ₗ[ℂ] E) (hP : P.comp P = P) :
    LinearMap.trace ℂ E P = (Module.finrank ℂ (LinearMap.range P) : ℂ) := by
  have hPP : ∀ x : E, P (P x) = P x := fun x => LinearMap.congr_fun hP x
  have hcompl : IsCompl (LinearMap.range P) (LinearMap.ker P) := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff]
      ext x
      simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_bot]
      constructor
      · rintro ⟨⟨y, rfl⟩, hPx⟩
        rw [← hPP y, hPx]
      · rintro rfl
        exact ⟨⟨0, map_zero P⟩, map_zero P⟩
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      rw [Submodule.mem_sup]
      refine ⟨P x, ⟨x, rfl⟩, x - P x, ?_, by abel⟩
      rw [LinearMap.mem_ker, map_sub, hPP, sub_self]
  let b1 := Module.finBasis ℂ (LinearMap.range P)
  let b2 := Module.finBasis ℂ (LinearMap.ker P)
  let e := Submodule.prodEquivOfIsCompl (LinearMap.range P) (LinearMap.ker P) hcompl
  let b := (b1.prod b2).map e
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  have h1 : ∀ i : Fin (Module.finrank ℂ (LinearMap.range P)),
      LinearMap.toMatrix b b P (Sum.inl i) (Sum.inl i) = 1 := by
    intro i
    rw [LinearMap.toMatrix_apply]
    have hbi_eq : b (Sum.inl i) = (b1 i : E) := by
      simp only [b, e, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl]
      change (b1 i : E) + 0 = (b1 i : E)
      exact add_zero _
    have hbi : P (b (Sum.inl i)) = b (Sum.inl i) := by
      rw [hbi_eq]
      obtain ⟨y, hy⟩ := (b1 i).property
      rw [← hy, hPP]
    rw [hbi, b.repr_self, Finsupp.single_eq_same]
  have h2 : ∀ j : Fin (Module.finrank ℂ (LinearMap.ker P)),
      LinearMap.toMatrix b b P (Sum.inr j) (Sum.inr j) = 0 := by
    intro j
    rw [LinearMap.toMatrix_apply]
    have hbj_eq : b (Sum.inr j) = (b2 j : E) := by
      simp only [b, e, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr]
      change 0 + (b2 j : E) = (b2 j : E)
      exact zero_add _
    have hbj : P (b (Sum.inr j)) = 0 := by
      rw [hbj_eq]
      exact (b2 j).property
    rw [hbj, map_zero, Finsupp.zero_apply]
  simp [h1, h2]

/-! ### Part 4: Zariski density of U(n) in M_n(ℂ) via SVD and polynomial rigidity -/

private def IsPolyFun (f : ℂ → ℂ) : Prop :=
  ∃ p : Polynomial ℂ, ∀ z : ℂ, f z = p.eval z

private lemma isPolyFun_const (c : ℂ) : IsPolyFun (fun _ => c) :=
  ⟨Polynomial.C c, fun z => by simp⟩

private lemma isPolyFun_id : IsPolyFun (fun z => z) :=
  ⟨Polynomial.X, fun z => by simp⟩

private lemma IsPolyFun.add {f g : ℂ → ℂ} (hf : IsPolyFun f) (hg : IsPolyFun g) :
    IsPolyFun (fun z => f z + g z) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun z => by simp [hp z, hq z]⟩

private lemma IsPolyFun.sub {f g : ℂ → ℂ} (hf : IsPolyFun f) (hg : IsPolyFun g) :
    IsPolyFun (fun z => f z - g z) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p - q, fun z => by simp [hp z, hq z]⟩

private lemma IsPolyFun.mul {f g : ℂ → ℂ} (hf : IsPolyFun f) (hg : IsPolyFun g) :
    IsPolyFun (fun z => f z * g z) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun z => by simp [hp z, hq z]⟩

private lemma isPolyFun_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, IsPolyFun (f i)) : IsPolyFun (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolyFun_const 0
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z := by
      funext z
      exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

private lemma isPolyFun_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, IsPolyFun (f i)) : IsPolyFun (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolyFun_const 1
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun z => ∏ i ∈ insert a s, f i z) = fun z => f a z * ∏ i ∈ s, f i z := by
      funext z
      exact Finset.prod_insert ha
    rw [heq]
    exact h1.mul h2

private lemma isPolyFun_eq_zero_of_infinite {f : ℂ → ℂ} (hf : IsPolyFun f)
    {S : Set ℂ} (hS : S.Infinite) (h0 : ∀ z ∈ S, f z = 0) : ∀ z : ℂ, f z = 0 := by
  obtain ⟨p, hp⟩ := hf
  have hp0 : p = 0 := by
    by_contra hne
    have hsub : S ⊆ (p.roots.toFinset : Set ℂ) := by
      intro z hz
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
        Polynomial.IsRoot.def]
      rw [← hp z]
      exact h0 z hz
    exact hS ((p.roots.toFinset.finite_toSet).subset hsub)
  intro z
  rw [hp z, hp0, Polynomial.eval_zero]

private lemma unitCircle_infinite : {z : ℂ | ‖z‖ = 1}.Infinite := by
  let g : ℕ → ℂ := fun m => ((m : ℂ) + Complex.I) / ((m : ℂ) - Complex.I)
  have hden : ∀ m : ℕ, (m : ℂ) - Complex.I ≠ 0 := by
    intro m h
    have him := congrArg Complex.im h
    simp at him
  refine Set.infinite_of_injective_forall_mem (f := g) ?_ ?_
  · intro a b hab
    dsimp [g] at hab
    rw [div_eq_div_iff (hden a) (hden b)] at hab
    have hdiff : ((b : ℂ) - (a : ℂ)) * (2 * Complex.I) = 0 := by
      linear_combination hab
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hba : (b : ℂ) - (a : ℂ) = 0 := (mul_eq_zero.mp hdiff).resolve_right h2I
    have hab' : (a : ℂ) = (b : ℂ) := (sub_eq_zero.mp hba).symm
    exact Nat.cast_injective hab'
  · intro m
    change ‖((m : ℂ) + Complex.I) / ((m : ℂ) - Complex.I)‖ = 1
    rw [norm_div]
    have hconj : star ((m : ℂ) + Complex.I) = (m : ℂ) - Complex.I := by
      simp [sub_eq_add_neg]
    have hnorm_eq : ‖(m : ℂ) + Complex.I‖ = ‖(m : ℂ) - Complex.I‖ := by
      rw [← hconj, norm_star]
    rw [hnorm_eq, div_self (norm_ne_zero_iff.mpr (hden m))]

private lemma comm_unitary_imp_diag_sandwich {k n : ℕ}
    {A : Matrix (Idx k n) (Idx k n) ℂ} (hA : A ∈ commutant k n)
    (W V : UGroup n) (z : Fin n → ℂ) :
    tensorPow k (W.val * Matrix.diagonal z * V.valᴴ) * A =
      A * tensorPow k (W.val * Matrix.diagonal z * V.valᴴ) := by
  have hind : ∀ m : ℕ, m ≤ n → ∀ z : Fin n → ℂ,
      (∀ i : Fin n, m ≤ i.val → ‖z i‖ = 1) →
      tensorPow k (W.val * Matrix.diagonal z * V.valᴴ) * A =
        A * tensorPow k (W.val * Matrix.diagonal z * V.valᴴ) := by
    intro m
    induction m with
    | zero =>
      intro _ z hz
      have hdiag_u : Matrix.diagonal z ∈ Matrix.unitaryGroup (Fin n) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff]
        ext i j
        simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.diagonal_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte]
            rw [RCLike.star_def, Complex.mul_conj']
            simp [hz i (Nat.zero_le _)]
          · simp [hij, Ne.symm hij]
        · intro r _ hr
          simp [Ne.symm hr]
        · intro h
          exact absurd (Finset.mem_univ _) h
      let D : UGroup n := ⟨Matrix.diagonal z, hdiag_u⟩
      have hVinv : V.valᴴ = (V⁻¹).val := rfl
      have hprod : W.val * Matrix.diagonal z * V.valᴴ = (W * D * V⁻¹).val := by
        rw [hVinv]
        rfl
      rw [hprod]
      exact hA (W * D * V⁻¹)
    | succ m ih =>
      intro hmn z hz
      let idx : Fin n := ⟨m, Nat.lt_of_succ_le hmn⟩
      ext I J
      have hdiff0 :
          (tensorPow k (W.val * Matrix.diagonal z * V.valᴴ) * A) I J -
            (A * tensorPow k (W.val * Matrix.diagonal z * V.valᴴ)) I J = 0 := by
        let f : ℂ → ℂ := fun ζ =>
          (tensorPow k (W.val * Matrix.diagonal (Function.update z idx ζ) * V.valᴴ) * A) I J -
            (A * tensorPow k (W.val * Matrix.diagonal (Function.update z idx ζ) * V.valᴴ)) I J
        have hpoly_entry : ∀ a b : Fin n,
            IsPolyFun (fun ζ =>
              (W.val * Matrix.diagonal (Function.update z idx ζ) * V.valᴴ) a b) := by
          intro a b
          have hform :
              (fun ζ => (W.val * Matrix.diagonal (Function.update z idx ζ) * V.valᴴ) a b) =
              fun ζ => ∑ c : Fin n,
                (W.val a c * Function.update z idx ζ c) * V.valᴴ c b := by
            funext ζ
            simp only [Matrix.mul_apply, Matrix.diagonal_apply]
            refine Finset.sum_congr rfl fun c _ => ?_
            congr 1
            rw [Finset.sum_eq_single c]
            · simp
            · intro d _ hd
              simp [hd]
            · intro h
              exact absurd (Finset.mem_univ _) h
          rw [hform]
          refine isPolyFun_finset_sum Finset.univ _ fun c _ => ?_
          refine IsPolyFun.mul ?_ (isPolyFun_const _)
          refine IsPolyFun.mul (isPolyFun_const _) ?_
          by_cases hc : c = idx
          · subst hc
            simpa [Function.update_self] using isPolyFun_id
          · simpa [Function.update_of_ne hc] using isPolyFun_const (z c)
        have hpoly_tp : ∀ P Q : Idx k n,
            IsPolyFun (fun ζ =>
              tensorPow k
                (W.val * Matrix.diagonal (Function.update z idx ζ) * V.valᴴ) P Q) := by
          intro P Q
          exact isPolyFun_finset_prod Finset.univ _ fun r _ => hpoly_entry (P r) (Q r)
        have hpoly_f : IsPolyFun f := by
          have hform : f = fun ζ =>
              (∑ K : Idx k n, tensorPow k
                (W.val * Matrix.diagonal (Function.update z idx ζ) * V.valᴴ) I K * A K J) -
              (∑ K : Idx k n, A I K * tensorPow k
                (W.val * Matrix.diagonal (Function.update z idx ζ) * V.valᴴ) K J) := by
            funext ζ
            simp [f, Matrix.mul_apply]
          rw [hform]
          refine IsPolyFun.sub ?_ ?_
          · exact isPolyFun_finset_sum Finset.univ _ fun K _ =>
              (hpoly_tp I K).mul (isPolyFun_const _)
          · exact isPolyFun_finset_sum Finset.univ _ fun K _ =>
              (isPolyFun_const _).mul (hpoly_tp K J)
        have hzero : ∀ ζ ∈ {w : ℂ | ‖w‖ = 1}, f ζ = 0 := by
          intro ζ hζ
          have hz' : ∀ i : Fin n, m ≤ i.val → ‖Function.update z idx ζ i‖ = 1 := by
            intro i hi
            by_cases hix : i = idx
            · subst hix
              simpa [Function.update_self] using hζ
            · rw [Function.update_of_ne hix]
              have hne : i.val ≠ m := fun h => hix (Fin.ext h)
              exact hz i (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hi hne.symm))
          have heq := ih (Nat.le_of_succ_le hmn) (Function.update z idx ζ) hz'
          dsimp [f]
          rw [heq, sub_self]
        have hfz := isPolyFun_eq_zero_of_infinite hpoly_f unitCircle_infinite hzero (z idx)
        dsimp [f] at hfz
        simpa [Function.update_eq_self] using hfz
      exact sub_eq_zero.mp hdiff0
  exact hind n le_rfl z (fun i hi => absurd hi (not_le_of_gt i.isLt))

private lemma svd_of_det_ne_zero {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.det ≠ 0) :
    ∃ (W V : UGroup n) (s : Fin n → ℂ), X = W.val * Matrix.diagonal s * V.valᴴ := by
  have hH : (Xᴴ * X).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self X
  let V : UGroup n := hH.eigenvectorUnitary
  let d : Fin n → ℝ := hH.eigenvalues
  have hspec : Xᴴ * X = V.val * Matrix.diagonal (fun i => (d i : ℂ)) * V.valᴴ := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
    simpa [V, d, Function.comp_def] using h
  have hXV : (X * V.val)ᴴ * (X * V.val) = Matrix.diagonal (fun i => (d i : ℂ)) := by
    calc
      (X * V.val)ᴴ * (X * V.val)
          = V.valᴴ * (Xᴴ * X) * V.val := by
            rw [Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc]
      _ = V.valᴴ * (V.val * Matrix.diagonal (fun i => (d i : ℂ)) * V.valᴴ) * V.val := by
            rw [hspec]
      _ = (V.valᴴ * V.val) * Matrix.diagonal (fun i => (d i : ℂ)) * (V.valᴴ * V.val) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (d i : ℂ)) := by
            have hV : V.valᴴ * V.val = 1 := Matrix.mem_unitaryGroup_iff'.mp V.property
            rw [hV, one_mul, mul_one]
  have hd_pos : ∀ i : Fin n, 0 < d i := by
    intro i
    have hnonneg : 0 ≤ d i := by
      have hii := congrFun (congrFun hXV i) i
      simp only [Matrix.diagonal_apply_eq] at hii
      have hre := congrArg Complex.re hii
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
        Complex.ofReal_re] at hre
      rw [← hre]
      refine Finset.sum_nonneg fun r _ => ?_
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      exact sq_nonneg _
    have hVdet : V.val.det ≠ 0 := by
      intro h0
      have hV1 : V.val * V.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp V.property
      have h1 : (V.val * V.valᴴ).det = 1 := by rw [hV1, Matrix.det_one]
      rw [Matrix.det_mul, h0, zero_mul] at h1
      exact zero_ne_one h1
    have hXVdet : ((X * V.val)ᴴ * (X * V.val)).det ≠ 0 := by
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_mul]
      exact mul_ne_zero (star_ne_zero.mpr (mul_ne_zero hX hVdet)) (mul_ne_zero hX hVdet)
    rw [hXV, Matrix.det_diagonal] at hXVdet
    have hdi_ne : (d i : ℂ) ≠ 0 := fun h0 =>
      hXVdet (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have hdi_ne' : d i ≠ 0 := fun h0 => hdi_ne (by simp [h0])
    exact lt_of_le_of_ne hnonneg hdi_ne'.symm
  let s : Fin n → ℂ := fun i => (Real.sqrt (d i) : ℂ)
  let sInv : Fin n → ℂ := fun i => ((Real.sqrt (d i))⁻¹ : ℂ)
  have hs_ne : ∀ i : Fin n, Real.sqrt (d i) ≠ 0 := fun i =>
    ne_of_gt (Real.sqrt_pos.mpr (hd_pos i))
  have hW_mem : X * V.val * Matrix.diagonal sInv ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change (X * V.val * Matrix.diagonal sInv)ᴴ * (X * V.val * Matrix.diagonal sInv) = 1
    have hdiag_star : (Matrix.diagonal sInv)ᴴ = Matrix.diagonal sInv := by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp [sInv]
      · simp [hij, Ne.symm hij]
    calc
      (X * V.val * Matrix.diagonal sInv)ᴴ * (X * V.val * Matrix.diagonal sInv)
          = (Matrix.diagonal sInv)ᴴ * ((X * V.val)ᴴ * (X * V.val)) * Matrix.diagonal sInv := by
            rw [Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal sInv * Matrix.diagonal (fun i => (d i : ℂ)) * Matrix.diagonal sInv := by
            rw [hdiag_star, hXV]
      _ = 1 := by
            ext i j
            simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
            by_cases hij : i = j
            · subst hij
              simp only [↓reduceIte, sInv]
              norm_cast
              have hsq : Real.sqrt (d i) * Real.sqrt (d i) = d i :=
                Real.mul_self_sqrt (le_of_lt (hd_pos i))
              field_simp [hs_ne i]
              linarith [hsq]
            · simp [hij]
  let W : UGroup n := ⟨X * V.val * Matrix.diagonal sInv, hW_mem⟩
  refine ⟨W, V, s, ?_⟩
  have hds : Matrix.diagonal sInv * Matrix.diagonal s = 1 := by
    ext i j
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, s, sInv]
      norm_cast
      exact inv_mul_cancel₀ (hs_ne i)
    · simp [hij]
  have hV_right : V.val * V.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp V.property
  calc
    X = X * (V.val * V.valᴴ) := by rw [hV_right, mul_one]
    _ = X * V.val * 1 * V.valᴴ := by simp only [Matrix.mul_assoc, mul_one]
    _ = X * V.val * (Matrix.diagonal sInv * Matrix.diagonal s) * V.valᴴ := by rw [hds]
    _ = W.val * Matrix.diagonal s * V.valᴴ := by simp only [W, Matrix.mul_assoc]

private lemma comm_unitary_imp_comm_all {k n : ℕ}
    {A : Matrix (Idx k n) (Idx k n) ℂ} (hA : A ∈ commutant k n)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    tensorPow k X * A = A * tensorPow k X := by
  let p : Polynomial ℂ := (-X).charpoly
  have hp_ne : p ≠ 0 := (Matrix.charpoly_monic (-X)).ne_zero
  have heval_p : ∀ ζ : ℂ, p.eval ζ = (X + ζ • (1 : Matrix (Fin n) (Fin n) ℂ)).det := by
    intro ζ
    have hmap := RingHom.map_det (Polynomial.evalRingHom ζ)
      (Matrix.scalar (Fin n) Polynomial.X - (-X).map Polynomial.C)
    change p.eval ζ = _
    dsimp [p, Matrix.charpoly]
    change (Polynomial.evalRingHom ζ)
      ((Matrix.scalar (Fin n) Polynomial.X - (-X).map Polynomial.C).det) = _
    rw [hmap]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      sub_neg_eq_add]
    by_cases hij : i = j <;> simp [hij, add_comm]
  let S : Set ℂ := {ζ : ℂ | (X + ζ • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0}
  have hS_inf : S.Infinite := by
    have hsub : (p.roots.toFinset : Set ℂ)ᶜ ⊆ S := by
      intro ζ hζ
      simp only [Set.mem_compl_iff, Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def] at hζ
      simpa [S, heval_p ζ] using hζ
    exact (Set.infinite_univ.sdiff p.roots.toFinset.finite_toSet).mono
      (by simpa [Set.compl_eq_univ_sdiff] using hsub)
  ext I J
  have hdiff0 : (tensorPow k X * A) I J - (A * tensorPow k X) I J = 0 := by
    let f : ℂ → ℂ := fun ζ =>
      (tensorPow k (X + ζ • (1 : Matrix (Fin n) (Fin n) ℂ)) * A) I J -
        (A * tensorPow k (X + ζ • (1 : Matrix (Fin n) (Fin n) ℂ))) I J
    have hpoly_entry : ∀ a b : Fin n,
        IsPolyFun (fun ζ => (X + ζ • (1 : Matrix (Fin n) (Fin n) ℂ)) a b) := by
      intro a b
      have hform : (fun ζ => (X + ζ • (1 : Matrix (Fin n) (Fin n) ℂ)) a b) =
          fun ζ => X a b + ζ * (1 : Matrix (Fin n) (Fin n) ℂ) a b := by
        funext ζ
        simp [Matrix.add_apply, Matrix.smul_apply]
      rw [hform]
      exact (isPolyFun_const _).add (isPolyFun_id.mul (isPolyFun_const _))
    have hpoly_tp : ∀ P Q : Idx k n,
        IsPolyFun (fun ζ =>
          tensorPow k (X + ζ • (1 : Matrix (Fin n) (Fin n) ℂ)) P Q) := by
      intro P Q
      exact isPolyFun_finset_prod Finset.univ _ fun r _ => hpoly_entry (P r) (Q r)
    have hpoly_f : IsPolyFun f := by
      have hform : f = fun ζ =>
          (∑ K : Idx k n, tensorPow k
            (X + ζ • (1 : Matrix (Fin n) (Fin n) ℂ)) I K * A K J) -
          (∑ K : Idx k n, A I K * tensorPow k
            (X + ζ • (1 : Matrix (Fin n) (Fin n) ℂ)) K J) := by
        funext ζ
        simp [f, Matrix.mul_apply]
      rw [hform]
      refine IsPolyFun.sub ?_ ?_
      · exact isPolyFun_finset_sum Finset.univ _ fun K _ =>
          (hpoly_tp I K).mul (isPolyFun_const _)
      · exact isPolyFun_finset_sum Finset.univ _ fun K _ =>
          (isPolyFun_const _).mul (hpoly_tp K J)
    have hzero : ∀ ζ ∈ S, f ζ = 0 := by
      intro ζ hζ
      obtain ⟨W, V, s, hsvd⟩ := svd_of_det_ne_zero (X + ζ • 1) hζ
      have hcomm := comm_unitary_imp_diag_sandwich hA W V s
      rw [← hsvd] at hcomm
      dsimp [f]
      rw [hcomm, sub_self]
    have hf0 := isPolyFun_eq_zero_of_infinite hpoly_f hS_inf hzero 0
    simpa [f] using hf0
  exact sub_eq_zero.mp hdiff0

/-! ### Part 5: Polarization — span(range tensorPow) = centralizer(S_k) -/

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ U ∈ A.powerset, (-1 : ℂ) ^ (A.card - U.card) = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [if_neg (Finset.insert_ne_empty a s)]
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have h1 :
            ∑ U ∈ s.powerset, (-1 : ℂ) ^ ((insert a s).card - U.card) =
            -(∑ U ∈ s.powerset, (-1 : ℂ) ^ (s.card - U.card)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun U hU => ?_
          have hle : U.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hU)
          rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hle, pow_succ]
          ring
        have h2 :
            ∑ U ∈ s.powerset, (-1 : ℂ) ^ ((insert a s).card - (insert a U).card) =
            ∑ U ∈ s.powerset, (-1 : ℂ) ^ (s.card - U.card) := by
          refine Finset.sum_congr rfl fun U hU => ?_
          have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
          rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haU,
            Nat.succ_sub_succ]
        rw [h1, h2, neg_add_cancel]
      · intro U₁ hU₁ U₂ hU₂ heq
        have ha1 : a ∉ U₁ := fun h => ha (Finset.mem_powerset.mp hU₁ h)
        have ha2 : a ∉ U₂ := fun h => ha (Finset.mem_powerset.mp hU₂ h)
        have := congrArg (fun t => t.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    · rw [Finset.disjoint_left]
      intro U hU hUimg
      rw [Finset.mem_image] at hUimg
      obtain ⟨V, _, rfl⟩ := hUimg
      exact ha (Finset.mem_powerset.mp hU (Finset.mem_insert_self a V))

private lemma sum_superset_neg_one_pow {k : ℕ} (S : Finset (Fin k)) :
    ∑ T : Finset (Fin k), (if S ⊆ T then (-1 : ℂ) ^ (k - T.card) else 0) =
      if S = Finset.univ then 1 else 0 := by
  rw [← Finset.sum_filter]
  have hbij :
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => S ⊆ T), (-1 : ℂ) ^ (k - T.card) =
      ∑ U ∈ (Finset.univ \ S).powerset, (-1 : ℂ) ^ ((Finset.univ \ S).card - U.card) := by
    symm
    refine Finset.sum_nbij (fun U => S ∪ U) ?_ ?_ ?_ ?_
    · intro U _
      simp [Finset.subset_union_left]
    · intro U₁ hU₁ U₂ hU₂ heq
      have h1 : Disjoint S U₁ :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU₁)
      have h2 : Disjoint S U₂ :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU₂)
      have := congrArg (fun t => t \ S) heq
      simpa [Finset.union_sdiff_cancel_left h1, Finset.union_sdiff_cancel_left h2] using this
    · intro T hT
      have hST : S ⊆ T := (Finset.mem_filter.mp hT).2
      refine ⟨T \ S, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff (Finset.subset_univ T) (Finset.Subset.refl S)
      · exact Finset.union_sdiff_of_subset hST
    · intro U hU
      have hdisj : Disjoint S U :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU)
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin, Nat.sub_sub]
  rw [hbij, sum_powerset_neg_one_pow]
  have hiff : Finset.univ \ S = ∅ ↔ S = Finset.univ := by
    rw [Finset.sdiff_eq_empty_iff_subset, Finset.univ_subset_iff]
  by_cases h : S = Finset.univ
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (mt hiff.mp h), if_neg h]

private lemma polarization_identity {k n : ℕ} (X : Fin k → Matrix (Fin n) (Fin n) ℂ) :
    ∑ T : Finset (Fin k), ((-1 : ℂ) ^ (k - T.card)) • tensorPow k (∑ m ∈ T, X m) =
      fun I J => ∑ σ : Equiv.Perm (Fin k), ∏ m : Fin k, X (σ m) (I m) (J m) := by
  ext I J
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorPow]
  have hrewrite : ∀ T : Finset (Fin k),
      ∏ r : Fin k, ∑ m ∈ T, X m (I r) (J r) =
      ∑ f : Fin k → Fin k,
        if Finset.univ.image f ⊆ T then ∏ r : Fin k, X (f r) (I r) (J r) else 0 := by
    intro T
    have hprod :
        ∏ r : Fin k, ∑ m ∈ T, X m (I r) (J r) =
        ∏ r : Fin k, ∑ m : Fin k, (if m ∈ T then X m (I r) (J r) else 0) := by
      refine Finset.prod_congr rfl fun r _ => ?_
      symm
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hprod, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hsub : Finset.univ.image f ⊆ T
    · rw [if_pos hsub]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [if_pos (hsub (Finset.mem_image_of_mem f (Finset.mem_univ r)))]
    · rw [if_neg hsub]
      rw [Finset.subset_iff] at hsub
      push Not at hsub
      obtain ⟨y, hyimg, hyT⟩ := hsub
      rw [Finset.mem_image] at hyimg
      obtain ⟨r, _, rfl⟩ := hyimg
      exact Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hyT)
  have hstep_T :
      ∑ T : Finset (Fin k), (-1 : ℂ) ^ (k - T.card) * ∏ r : Fin k, ∑ m ∈ T, X m (I r) (J r) =
      ∑ T : Finset (Fin k), ∑ f : Fin k → Fin k,
        (-1 : ℂ) ^ (k - T.card) *
          (if Finset.univ.image f ⊆ T then ∏ r : Fin k, X (f r) (I r) (J r) else 0) := by
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [hrewrite T, Finset.mul_sum]
  rw [hstep_T, Finset.sum_comm]
  have hcollapse :
      ∑ f : Fin k → Fin k, ∑ T : Finset (Fin k),
        (-1 : ℂ) ^ (k - T.card) *
          (if Finset.univ.image f ⊆ T then ∏ r : Fin k, X (f r) (I r) (J r) else 0) =
      ∑ f : Fin k → Fin k,
        if Function.Bijective f then ∏ r : Fin k, X (f r) (I r) (J r) else 0 := by
    refine Finset.sum_congr rfl fun f _ => ?_
    have hpull :
        ∑ T : Finset (Fin k), (-1 : ℂ) ^ (k - T.card) *
          (if Finset.univ.image f ⊆ T then ∏ r : Fin k, X (f r) (I r) (J r) else 0) =
        (∏ r : Fin k, X (f r) (I r) (J r)) *
          ∑ T : Finset (Fin k), if Finset.univ.image f ⊆ T then (-1 : ℂ) ^ (k - T.card) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      split_ifs <;> ring
    rw [hpull, sum_superset_neg_one_pow]
    have hbij : Finset.univ.image f = Finset.univ ↔ Function.Bijective f := by
      have hsurj : Finset.univ.image f = Finset.univ ↔ Function.Surjective f := by
        rw [Finset.eq_univ_iff_forall]
        simp [Function.Surjective]
      rw [hsurj]
      exact ⟨fun hs => ⟨Finite.injective_iff_surjective.mpr hs, hs⟩, fun hb => hb.2⟩
    by_cases hf : Function.Bijective f
    · rw [if_pos (hbij.mpr hf), if_pos hf, mul_one]
    · rw [if_neg (mt hbij.mp hf), if_neg hf, mul_zero]
  rw [hcollapse, ← Finset.sum_filter]
  symm
  refine Finset.sum_nbij (fun σ : Equiv.Perm (Fin k) => (σ : Fin k → Fin k)) ?_ ?_ ?_ ?_
  · intro σ _
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩)
  · intro σ₁ _ σ₂ _ h
    exact Equiv.coe_fn_injective h
  · intro f hf
    have hfb : Function.Bijective f := (Finset.mem_filter.mp hf).2
    refine ⟨Equiv.ofBijective f hfb, Finset.mem_univ _, ?_⟩
    rfl
  · intro σ _
    rfl

private lemma mem_span_tensorPow_of_perm_comm {k n : ℕ}
    {B : Matrix (Idx k n) (Idx k n) ℂ}
    (hB : ∀ σ : Equiv.Perm (Fin k), permMat k n σ * B = B * permMat k n σ) :
    B ∈ Submodule.span ℂ (Set.range (tensorPow k (n := n))) := by
  have hBsym : ∀ (σ : Equiv.Perm (Fin k)) (I J : Idx k n), B (I ∘ σ) (J ∘ σ) = B I J := by
    intro σ I J
    have h := congrFun (congrFun (hB σ) I) (J ∘ σ)
    rw [permMat_mul_apply, mul_permMat_apply] at h
    have hcancel : (J ∘ σ) ∘ ⇑(σ⁻¹) = J := by
      funext m
      simp
    rwa [hcancel] at h
  let S : Idx k n → Idx k n → Matrix (Idx k n) (Idx k n) ℂ :=
    fun a b I J => ∑ σ : Equiv.Perm (Fin k),
      ∏ m : Fin k, (Matrix.single (a (σ m)) (b (σ m)) (1 : ℂ)) (I m) (J m)
  have hS_mem : ∀ a b : Idx k n,
      S a b ∈ Submodule.span ℂ (Set.range (tensorPow k (n := n))) := by
    intro a b
    have hpol := polarization_identity (fun m : Fin k => Matrix.single (a m) (b m) (1 : ℂ))
    rw [show S a b = _ from hpol.symm]
    refine Submodule.sum_mem _ fun T _ => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hfac_eq : (k.factorial : ℂ) • B =
      ∑ a : Idx k n, ∑ b : Idx k n, B a b • S a b := by
    ext I J
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    dsimp only [S]
    have hterm : ∀ a b : Idx k n,
        B a b * ∑ σ : Equiv.Perm (Fin k),
          ∏ m : Fin k, (Matrix.single (a (σ m)) (b (σ m)) (1 : ℂ)) (I m) (J m) =
        ∑ σ : Equiv.Perm (Fin k),
          if a ∘ σ = I ∧ b ∘ σ = J then B a b else 0 := by
      intro a b
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hprod :
          ∏ m : Fin k, (Matrix.single (a (σ m)) (b (σ m)) (1 : ℂ)) (I m) (J m) =
          if a ∘ σ = I ∧ b ∘ σ = J then 1 else 0 := by
        by_cases h : a ∘ σ = I ∧ b ∘ σ = J
        · rw [if_pos h]
          refine Finset.prod_eq_one fun m _ => ?_
          simp only [Matrix.single, Matrix.of_apply]
          exact if_pos ⟨congrFun h.1 m, congrFun h.2 m⟩
        · rw [if_neg h]
          have hex : ∃ m : Fin k, ¬ (a (σ m) = I m ∧ b (σ m) = J m) := by
            by_contra hall
            push Not at hall
            exact h ⟨funext fun m => (hall m).1, funext fun m => (hall m).2⟩
          obtain ⟨m, hm⟩ := hex
          refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
          simp only [Matrix.single, Matrix.of_apply]
          exact if_neg hm
      rw [hprod]
      split_ifs <;> simp
    have hstep_ab :
        ∑ a : Idx k n, ∑ b : Idx k n,
          B a b * ∑ σ : Equiv.Perm (Fin k),
            ∏ m : Fin k, (Matrix.single (a (σ m)) (b (σ m)) (1 : ℂ)) (I m) (J m) =
        ∑ a : Idx k n, ∑ b : Idx k n, ∑ σ : Equiv.Perm (Fin k),
          if a ∘ σ = I ∧ b ∘ σ = J then B a b else 0 :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b
    rw [hstep_ab, Finset.sum_comm]
    have hswap :
        ∑ b : Idx k n, ∑ a : Idx k n, ∑ σ : Equiv.Perm (Fin k),
          (if a ∘ σ = I ∧ b ∘ σ = J then B a b else 0) =
        ∑ σ : Equiv.Perm (Fin k), ∑ a : Idx k n, ∑ b : Idx k n,
          (if a ∘ σ = I ∧ b ∘ σ = J then B a b else 0) := by
      calc
        ∑ b : Idx k n, ∑ a : Idx k n, ∑ σ : Equiv.Perm (Fin k),
            (if a ∘ σ = I ∧ b ∘ σ = J then B a b else 0)
            = ∑ b : Idx k n, ∑ σ : Equiv.Perm (Fin k), ∑ a : Idx k n,
                (if a ∘ σ = I ∧ b ∘ σ = J then B a b else 0) := by
              refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = ∑ σ : Equiv.Perm (Fin k), ∑ b : Idx k n, ∑ a : Idx k n,
              (if a ∘ σ = I ∧ b ∘ σ = J then B a b else 0) := Finset.sum_comm
        _ = ∑ σ : Equiv.Perm (Fin k), ∑ a : Idx k n, ∑ b : Idx k n,
              (if a ∘ σ = I ∧ b ∘ σ = J then B a b else 0) := by
            refine Finset.sum_congr rfl fun σ _ => Finset.sum_comm
    rw [hswap]
    have hinner : ∀ σ : Equiv.Perm (Fin k),
        ∑ a : Idx k n, ∑ b : Idx k n,
          (if a ∘ σ = I ∧ b ∘ σ = J then B a b else 0) = B I J := by
      intro σ
      rw [Finset.sum_eq_single (I ∘ ⇑(σ⁻¹))]
      · rw [Finset.sum_eq_single (J ∘ ⇑(σ⁻¹))]
        · have h1 : (I ∘ ⇑(σ⁻¹)) ∘ σ = I := by funext m; simp
          have h2 : (J ∘ ⇑(σ⁻¹)) ∘ σ = J := by funext m; simp
          rw [if_pos ⟨h1, h2⟩, hBsym σ⁻¹ I J]
        · intro b _ hb
          have hne : b ∘ σ ≠ J := by
            intro heq
            apply hb
            funext m
            have := congrFun heq (σ⁻¹ m)
            simpa using this
          simp [hne]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_
        have hne : a ∘ σ ≠ I := by
          intro heq
          apply ha
          funext m
          have := congrFun heq (σ⁻¹ m)
          simpa using this
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    simp [Fintype.card_perm, Fintype.card_fin]
  have hmem_mul : (k.factorial : ℂ) • B ∈
      Submodule.span ℂ (Set.range (tensorPow k (n := n))) := by
    rw [hfac_eq]
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
    exact Submodule.smul_mem _ _ (hS_mem a b)
  have hkne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hB_eq : B = (k.factorial : ℂ)⁻¹ • ((k.factorial : ℂ) • B) := by
    rw [smul_smul, inv_mul_cancel₀ hkne, one_smul]
  rw [hB_eq]
  exact Submodule.smul_mem _ _ hmem_mul

/-! ### Part 6: Finite-dimensional bicommutant theorem for R = span{Π_σ} -/

private def permSpan (k n : ℕ) : Submodule ℂ (Matrix (Idx k n) (Idx k n) ℂ) :=
  Submodule.span ℂ (Set.range (permMat k n))

private lemma one_mem_permSpan (k n : ℕ) : (1 : Matrix (Idx k n) (Idx k n) ℂ) ∈ permSpan k n := by
  rw [← permMat_one k n]
  exact Submodule.subset_span ⟨1, rfl⟩

private lemma mul_mem_permSpan {k n : ℕ} {X Y : Matrix (Idx k n) (Idx k n) ℂ}
    (hX : X ∈ permSpan k n) (hY : Y ∈ permSpan k n) : X * Y ∈ permSpan k n := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ, rfl⟩ := hx
    induction hY using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨τ, rfl⟩ := hy
      rw [← permMat_mul]
      exact Submodule.subset_span ⟨σ * τ, rfl⟩
    | zero => simp
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c y _ ih => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c ih
  | zero => simp
  | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c x _ ih => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c ih

private lemma conjTranspose_mem_permSpan {k n : ℕ} {X : Matrix (Idx k n) (Idx k n) ℂ}
    (hX : X ∈ permSpan k n) : Xᴴ ∈ permSpan k n := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ, rfl⟩ := hx
    rw [permMat_conjTranspose]
    exact Submodule.subset_span ⟨σ⁻¹, rfl⟩
  | zero => simp
  | add x₁ x₂ _ _ ih₁ ih₂ => rw [Matrix.conjTranspose_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c x _ ih => rw [Matrix.conjTranspose_smul]; exact Submodule.smul_mem _ (star c) ih

private noncomputable def matToEuclid (k n : ℕ) :
    Matrix (Idx k n) (Idx k n) ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (Idx k n × Idx k n) :=
  { toFun := fun M => (EuclideanSpace.equiv (Idx k n × Idx k n) ℂ).symm (fun p => M p.1 p.2)
    invFun := fun v I J => (EuclideanSpace.equiv (Idx k n × Idx k n) ℂ v) (I, J)
    left_inv := fun M => by ext I J; simp
    right_inv := fun v => by
      apply (EuclideanSpace.equiv (Idx k n × Idx k n) ℂ).injective
      ext p
      simp
    map_add' := fun M N => by
      apply (EuclideanSpace.equiv (Idx k n × Idx k n) ℂ).injective
      ext p
      simp
    map_smul' := fun c M => by
      apply (EuclideanSpace.equiv (Idx k n × Idx k n) ℂ).injective
      ext p
      simp }

private lemma inner_matToEuclid {k n : ℕ} (X Y : Matrix (Idx k n) (Idx k n) ℂ) :
    @inner ℂ _ _ (matToEuclid k n X) (matToEuclid k n Y) = (Xᴴ * Y).trace := by
  rw [PiLp.inner_apply]
  have hterm : ∀ p : Idx k n × Idx k n,
      inner ℂ ((matToEuclid k n X).ofLp p) ((matToEuclid k n Y).ofLp p) =
      star (X p.1 p.2) * Y p.1 p.2 := by
    intro p
    change inner ℂ (X p.1 p.2) (Y p.1 p.2) = star (X p.1 p.2) * Y p.1 p.2
    simp [RCLike.inner_apply, mul_comm]
  simp_rw [hterm, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]

private lemma commutant_eq_permSpan (k n : ℕ) : commutant k n = permSpan k n := by
  apply le_antisymm
  · intro A hA
    have hA_all : ∀ X : Matrix (Fin n) (Fin n) ℂ, tensorPow k X * A = A * tensorPow k X :=
      comm_unitary_imp_comm_all hA
    have hA_sym : ∀ B : Matrix (Idx k n) (Idx k n) ℂ,
        (∀ σ : Equiv.Perm (Fin k), permMat k n σ * B = B * permMat k n σ) → B * A = A * B := by
      intro B hB
      have hBmem := mem_span_tensorPow_of_perm_comm hB
      clear hB
      induction hBmem using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨X, rfl⟩ := hx
        exact hA_all X
      | zero => simp
      | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul, mul_add, ih₁, ih₂]
      | smul c x _ ih => rw [Matrix.smul_mul, Matrix.mul_smul, ih]
    let e := matToEuclid k n
    let W : Submodule ℂ (EuclideanSpace ℂ (Idx k n × Idx k n)) :=
      Submodule.map e.toLinearMap (permSpan k n)
    have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
    let Q : Matrix (Idx k n) (Idx k n) ℂ →ₗ[ℂ] Matrix (Idx k n) (Idx k n) ℂ :=
      e.symm.toLinearMap.comp ((W.starProjection.toLinearMap).comp e.toLinearMap)
    have hQ_mem : ∀ Y, Q Y ∈ permSpan k n := by
      intro Y
      have hW : W.starProjection (e Y) ∈ W := Submodule.starProjection_apply_mem W (e Y)
      obtain ⟨Z, hZ, hZe⟩ := hW
      have hQZ : Q Y = Z := by
        dsimp [Q]
        rw [← hZe]
        exact e.symm_apply_apply Z
      rwa [hQZ]
    have hQ_self : ∀ X ∈ permSpan k n, Q X = X := by
      intro X hX
      have hXe : e X ∈ W := Submodule.mem_map_of_mem hX
      have hp : W.starProjection (e X) = e X :=
        (Submodule.starProjection_eq_self_iff (K := W)).mpr hXe
      dsimp [Q]
      rw [hp, e.symm_apply_apply]
    have hQ_orth : ∀ Y, ∀ Z ∈ permSpan k n, ((Y - Q Y)ᴴ * Z).trace = 0 := by
      intro Y Z hZ
      have horth : e Y - W.starProjection (e Y) ∈ Wᗮ :=
        Submodule.sub_starProjection_mem_orthogonal (K := W) (e Y)
      have hZe : e Z ∈ W := Submodule.mem_map_of_mem hZ
      have hinner0 : @inner ℂ _ _ (e Y - W.starProjection (e Y)) (e Z) = 0 := by
        rw [Submodule.mem_orthogonal'] at horth
        exact horth (e Z) hZe
      have hesub : e (Y - Q Y) = e Y - W.starProjection (e Y) := by
        rw [map_sub]
        dsimp [Q]
        rw [e.apply_symm_apply]
      rw [← inner_matToEuclid, hesub, hinner0]
    have hQ_unique : ∀ Y Y₀ : Matrix (Idx k n) (Idx k n) ℂ,
        Y₀ ∈ permSpan k n → (∀ Z ∈ permSpan k n, ((Y - Y₀)ᴴ * Z).trace = 0) → Q Y = Y₀ := by
      intro Y Y₀ hY₀ horth
      have hdiff_mem : Q Y - Y₀ ∈ permSpan k n := Submodule.sub_mem _ (hQ_mem Y) hY₀
      have h1 := hQ_orth Y (Q Y - Y₀) hdiff_mem
      have h2 := horth (Q Y - Y₀) hdiff_mem
      have htr0 : ((Q Y - Y₀)ᴴ * (Q Y - Y₀)).trace = 0 := by
        have heq : Q Y - Y₀ = (Y - Y₀) - (Y - Q Y) := by abel
        calc
          ((Q Y - Y₀)ᴴ * (Q Y - Y₀)).trace
              = (((Y - Y₀) - (Y - Q Y))ᴴ * (Q Y - Y₀)).trace := by rw [← heq]
          _ = ((Y - Y₀)ᴴ * (Q Y - Y₀)).trace - ((Y - Q Y)ᴴ * (Q Y - Y₀)).trace := by
                rw [Matrix.conjTranspose_sub, sub_mul, Matrix.trace_sub]
          _ = 0 := by rw [h2, h1, sub_self]
      have hinner0 : @inner ℂ _ _ (e (Q Y - Y₀)) (e (Q Y - Y₀)) = 0 := by
        rw [inner_matToEuclid, htr0]
      have he0 : e (Q Y - Y₀) = 0 := inner_self_eq_zero.mp hinner0
      exact sub_eq_zero.mp (e.injective (he0.trans (map_zero e).symm))
    have hQ_left : ∀ X ∈ permSpan k n, ∀ Y : Matrix (Idx k n) (Idx k n) ℂ,
        Q (X * Y) = X * Q Y := by
      intro X hX Y
      refine hQ_unique (X * Y) (X * Q Y) (mul_mem_permSpan hX (hQ_mem Y)) fun Z hZ => ?_
      have heq : (X * Y - X * Q Y)ᴴ * Z = (Y - Q Y)ᴴ * (Xᴴ * Z) := by
        rw [← mul_sub, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [heq]
      exact hQ_orth Y (Xᴴ * Z) (mul_mem_permSpan (conjTranspose_mem_permSpan hX) hZ)
    let B : Idx k n → Idx k n → Matrix (Idx k n) (Idx k n) ℂ :=
      fun J K I₁ I₂ => Q (Matrix.single I₂ K 1) I₁ J
    have hQY_eq : ∀ (Y : Matrix (Idx k n) (Idx k n) ℂ) (I₁ J : Idx k n),
        Q Y I₁ J = ∑ K : Idx k n, (B J K * Y) I₁ K := by
      intro Y I₁ J
      have hY_decomp : Y = ∑ I₂ : Idx k n, ∑ K : Idx k n, Y I₂ K • Matrix.single I₂ K (1 : ℂ) := by
        ext a b
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro K _ hK; simp [hK]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro I₂ _ hI₂
          refine Finset.sum_eq_zero fun K _ => ?_
          simp [hI₂]
        · intro h; exact absurd (Finset.mem_univ _) h
      conv_lhs => rw [hY_decomp]
      simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun K _ => ?_
      simp only [B]
      refine Finset.sum_congr rfl fun I₂ _ => mul_comm _ _
    have hB_comm : ∀ (J K : Idx k n) (σ : Equiv.Perm (Fin k)),
        permMat k n σ * B J K = B J K * permMat k n σ := by
      intro J K σ
      ext I₁ I₂
      have hXmem : permMat k n σ ∈ permSpan k n :=
        Submodule.subset_span ⟨σ, rfl⟩
      have hmul_single :
          permMat k n σ * Matrix.single I₂ K (1 : ℂ) =
          ∑ I₃ : Idx k n, permMat k n σ I₃ I₂ • Matrix.single I₃ K (1 : ℂ) := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.single, Matrix.of_apply]
        rw [Finset.sum_eq_single I₂]
        · rw [Finset.sum_eq_single a]
          · by_cases hb : K = b <;> simp [hb]
          · intro I₃ _ hI₃; simp [hI₃]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro L _ hL; simp [Ne.symm hL]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hQeq := congrFun (congrFun (hQ_left (permMat k n σ) hXmem (Matrix.single I₂ K 1)) I₁) J
      rw [hmul_single, map_sum] at hQeq
      simp only [map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply] at hQeq
      symm
      change ∑ I₃ : Idx k n, B J K I₁ I₃ * permMat k n σ I₃ I₂ =
        ∑ I₃ : Idx k n, permMat k n σ I₁ I₃ * B J K I₃ I₂
      calc
        ∑ I₃ : Idx k n, B J K I₁ I₃ * permMat k n σ I₃ I₂
            = ∑ I₃ : Idx k n, permMat k n σ I₃ I₂ * Q (Matrix.single I₃ K 1) I₁ J := by
              refine Finset.sum_congr rfl fun I₃ _ => mul_comm _ _
        _ = ∑ I₃ : Idx k n, permMat k n σ I₁ I₃ * Q (Matrix.single I₂ K 1) I₃ J := hQeq
        _ = ∑ I₃ : Idx k n, permMat k n σ I₁ I₃ * B J K I₃ I₂ := rfl
    have hQA : Q A = A := by
      have hQ_A_mul : ∀ Y : Matrix (Idx k n) (Idx k n) ℂ, Q (A * Y) = A * Q Y := by
        intro Y
        ext I₁ J
        rw [hQY_eq (A * Y) I₁ J]
        have hcomm_BA : ∀ K : Idx k n, B J K * A = A * B J K := fun K =>
          hA_sym (B J K) (hB_comm J K)
        have hstep :
            ∑ K : Idx k n, (B J K * (A * Y)) I₁ K =
            ∑ K : Idx k n, (A * (B J K * Y)) I₁ K := by
          refine Finset.sum_congr rfl fun K _ => ?_
          rw [← Matrix.mul_assoc, hcomm_BA K, Matrix.mul_assoc]
        rw [hstep]
        simp only [Matrix.mul_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I₃ _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        symm
        simpa [Matrix.mul_apply] using hQY_eq Y I₃ J
      calc
        Q A = Q (A * 1) := by rw [mul_one]
        _ = A * Q 1 := hQ_A_mul 1
        _ = A * 1 := by rw [hQ_self 1 (one_mem_permSpan k n)]
        _ = A := mul_one A
    rw [← hQA]
    exact hQ_mem A
  · intro A hA
    induction hA using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨σ, rfl⟩ := hx
      intro U
      exact (permMat_comm_tensorPow k n σ U.val).symm
    | zero => exact Submodule.zero_mem _
    | add x₁ x₂ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
    | smul c x _ ih => exact Submodule.smul_mem _ c ih

/-! ### Part 7: Main Diaconis-Shahshahani identity -/

private theorem diaconis_shahshahani {n k : ℕ} (hkn : k ≤ n)
    (μ : @Measure (UGroup n) (borel _))
    (hprob : @IsProbabilityMeasure (UGroup n) (borel _) μ)
    (hinv : @Measure.IsMulLeftInvariant (UGroup n) (borel _) _ μ) :
    letI : MeasurableSpace (UGroup n) := borel _
    ∫ U : UGroup n, (‖Matrix.trace (star U.val)‖ : ℂ) ^ (2 * k) ∂μ = (k.factorial : ℂ) := by
  let _ : MeasurableSpace (UGroup n) := borel _
  rw [← trace_reynoldsProj k μ hprob]
  rw [trace_of_idempotent (reynoldsProj k μ hprob) (reynoldsProj_comp_self k μ hprob hinv)]
  rw [range_reynoldsProj k μ hprob hinv, commutant_eq_permSpan]
  have hrank : Module.finrank ℂ (permSpan k n) = k.factorial := by
    unfold permSpan
    rw [finrank_span_eq_card (linearIndependent_permMat hkn)]
    simp [Fintype.card_perm, Fintype.card_fin]
  rw [hrank]

end OMA.Proof_arxiv_2409_03687_R1_H1

theorem OMA.solution : OMA.R_arxiv_2409_03687_R1.H1 := by
  let _ : ∀ n, MeasurableSpace (OMA.S_arxiv_2409_03687.UGroup n) := fun _ => borel _
  refine ⟨OMA.Proof_arxiv_2409_03687_R1_H1.haarProb,
    OMA.Proof_arxiv_2409_03687_R1_H1.haarProb_isProbability,
    OMA.Proof_arxiv_2409_03687_R1_H1.haarProb_isMulLeftInvariant, ?_⟩
  intro k _
  constructor
  · refine Eventually.of_forall fun n => ?_
    have : BorelSpace (OMA.S_arxiv_2409_03687.UGroup n) := ⟨rfl⟩
    have : CompactSpace (OMA.S_arxiv_2409_03687.UGroup n) :=
      OMA.Proof_arxiv_2409_03687_R1_H1.compact_uGroup n
    have : IsProbabilityMeasure (OMA.Proof_arxiv_2409_03687_R1_H1.haarProb n) :=
      OMA.Proof_arxiv_2409_03687_R1_H1.haarProb_isProbability n
    have hcont : Continuous (fun U : OMA.S_arxiv_2409_03687.UGroup n =>
        (‖Matrix.trace (star U.val)‖ : ℂ) ^ (2 * k)) := by
      have htr : Continuous (fun U : OMA.S_arxiv_2409_03687.UGroup n =>
          Matrix.trace (star U.val)) := by
        have hform :
            (fun U : OMA.S_arxiv_2409_03687.UGroup n => Matrix.trace (star U.val)) =
            fun U => ∑ i : Fin n, star (U.val i i) := by
          funext U
          simp [Matrix.trace, Matrix.diag]
        rw [hform]
        refine continuous_finsetSum Finset.univ fun i _ => ?_
        exact continuous_star.comp ((continuous_apply i).comp
          ((continuous_apply i).comp continuous_subtype_val))
      exact (Complex.continuous_ofReal.comp (continuous_norm.comp htr)).pow (2 * k)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (OMA.Proof_arxiv_2409_03687_R1_H1.diaconis_shahshahani hn
      (OMA.Proof_arxiv_2409_03687_R1_H1.haarProb n)
      (OMA.Proof_arxiv_2409_03687_R1_H1.haarProb_isProbability n)
      (OMA.Proof_arxiv_2409_03687_R1_H1.haarProb_isMulLeftInvariant n)).symm
