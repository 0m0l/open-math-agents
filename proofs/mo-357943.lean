import OMAStatements.S_mo_357943
namespace OMA.S_mo_357943
open MeasureTheory Finset

private lemma uniform_moments {d : ℕ} (hd : 0 < d) (μ : Measure (Sphere d))
    [IsProbabilityMeasure μ] (hμ : orthInvariant μ) : ∀ i j : Fin d, (∫ v : Sphere d, v.val i * v.val j ∂μ) =
      if i=j then 1/(d:ℝ) else 0 := by
  classical
  have cont (i j : Fin d) : Continuous (fun v : Sphere d => v.val i * v.val j) :=
    ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).mul
      ((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val)
  have inv (U : E d ≃ₗᵢ[ℝ] E d) (i j : Fin d) :
      (∫ v : Sphere d, (U v.val) i * (U v.val) j ∂μ) =
        ∫ v : Sphere d, v.val i * v.val j ∂μ := by
    have h := integral_map (hμ U).measurable.aemeasurable
      ((cont i j).aestronglyMeasurable (μ := Measure.map (sphereAction U) μ))
    rw [(hμ U).map_eq] at h
    exact h.symm
  have diag (i j : Fin d) : (∫ v : Sphere d, v.val j * v.val j ∂μ) =
      ∫ v : Sphere d, v.val i * v.val i ∂μ := by
    have h := inv (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)) i i
    change (∫ v : Sphere d, v.val ((Equiv.swap i j).symm i) *
      v.val ((Equiv.swap i j).symm i) ∂μ) = _ at h
    simpa using h
  intro i j
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    have hs (v : Sphere d) : ∑ k, v.val k * v.val k = 1 := by
      have h : ‖v.val‖ = 1 := by simp
      simp [← sq, ← EuclideanSpace.real_norm_sq_eq, h]
    have hsum := calc
      (d : ℝ) * (∫ v : Sphere d, v.val i * v.val i ∂μ)
          = ∑ _ : Fin d, ∫ v : Sphere d, v.val i * v.val i ∂μ := by simp
      _ = ∑ k : Fin d, ∫ v : Sphere d, v.val k * v.val k ∂μ :=
        Finset.sum_congr rfl fun k _ => (diag i k).symm
      _ = ∫ v : Sphere d, ∑ k : Fin d, v.val k * v.val k ∂μ := by
        rw [integral_finsetSum]
        intro k _
        exact (cont k k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      _ = 1 := by simp_rw [hs]; simp
    apply (eq_div_iff (by exact_mod_cast hd.ne' : (d : ℝ) ≠ 0)).2
    rwa [mul_comm]
  · rw [if_neg hij]
    let φ (k : Fin d) : ℝ ≃ₗᵢ[ℝ] ℝ :=
      if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
    have h := inv (LinearIsometryEquiv.piLpCongrRight 2 φ) i j
    change (∫ v : Sphere d, φ i (v.val i) * φ j (v.val j) ∂μ) = _ at h
    simp [φ, Ne.symm hij, integral_neg] at h
    linarith

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped NNReal

private lemma angular_bounds (d : ℕ) (μ : Measure (E d)) [IsProbabilityMeasure μ] :
    (angular μ).PosSemidef ∧ (angular μ).trace ≤ 1 := by
  have hd (x : E d) : ‖direction x‖ ≤ 1 := by
    change ‖NormedSpace.normalize x‖ ≤ 1
    by_cases hx : x=0
    · simp [hx]
    · exact (NormedSpace.norm_normalize hx).le
  have hc (x : E d) (i : Fin d) : ‖direction x i‖ ≤ 1 :=
    (PiLp.norm_apply_le (direction x) i).trans (hd x)
  have hm : Measurable (@direction d) := by unfold direction; fun_prop
  have int (i j : Fin d) : Integrable (fun x : E d => direction x i * direction x j) μ := by
    have m (k : Fin d) := (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) k).measurable.comp hm
    refine ⟨((m i).mul (m j)).aestronglyMeasurable,HasFiniteIntegral.of_bounded (C:=1)
      (Filter.Eventually.of_forall fun x => ?_)⟩
    rw [norm_mul]
    simpa using mul_le_mul (hc x i) (hc x j) (norm_nonneg _) zero_le_one
  constructor
  · refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
    · exact Matrix.IsHermitian.ext fun i j => by simp [angular,mul_comm]
    · intro v
      have intv (i j : Fin d) :
          Integrable (fun x : E d => v i * (direction x i * direction x j) * v j) μ :=
        ((int i j).const_mul _).mul_const _
      have eq : star v ⬝ᵥ angular μ *ᵥ v =
          ∫ x : E d, (∑ i, v i * direction x i)^2 ∂μ := by
        simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,Pi.star_apply,star_trivial]
        simp only [sq,Finset.sum_mul,Finset.mul_sum]
        rw [integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro i _
          rw [integral_finsetSum]
          · apply Finset.sum_congr rfl
            intro j _
            unfold angular
            rw [← integral_mul_const,← integral_const_mul]
            apply integral_congr_ae
            filter_upwards with x
            ring
          · intro j _
            convert intv i j using 1
            ext x
            ring
        · intro i _
          apply integrable_finsetSum Finset.univ
          intro j _
          apply (intv i j).congr
          filter_upwards with x
          ring
      rw [eq]
      exact integral_nonneg fun x => sq_nonneg _
  · unfold Matrix.trace
    change (∑ i, ∫ x : E d, direction x i * direction x i ∂μ) ≤ 1
    rw [← integral_finsetSum Finset.univ (fun i _ => int i i)]
    calc
      _ ≤ ∫ _ : E d, (1:ℝ) ∂μ := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => Finset.sum_nonneg fun i _ => mul_self_nonneg (direction x i)) (integrable_const _)
        · apply Filter.Eventually.of_forall
          intro x
          simp only [← sq,← EuclideanSpace.real_norm_sq_eq]
          nlinarith [hd x,norm_nonneg (direction x)]
      _ = 1 := by simp
private noncomputable def atomic {d : ℕ} {ι : Type*} [Fintype ι] (w : ι → ℝ) (a : ι → E d) :
    Measure (E d) := ∑ i, ENNReal.ofReal (w i) • Measure.dirac (a i)

private lemma atomic_prob {d : ℕ} {ι : Type*} [Fintype ι] (w : ι → ℝ) (a : ι → E d)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i=1) : IsProbabilityMeasure (atomic w a) := by
  constructor
  simp only [atomic,Measure.finsetSum_apply,Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i),hs,ENNReal.ofReal_one]

private lemma atomic_integral {d : ℕ} {ι : Type*} [Fintype ι] (w : ι → ℝ) (a : ι → E d)
    (hw : ∀ i, 0 ≤ w i) (g : E d → ℝ) : (∫ x, g x ∂atomic w a) = ∑ i, w i * g (a i) := by
  unfold atomic
  rw [integral_finsetSum_measure]
  · simp [integral_smul_measure,ENNReal.toReal_ofReal (hw _)]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma atomic_ae {d : ℕ} {ι : Type*} [Fintype ι] (w : ι → ℝ) (a : ι → E d)
    (P : E d → Prop) (h : ∀ i, P (a i)) : ∀ᵐ x ∂atomic w a, P x := by
  unfold atomic
  rw [ae_finsetSum_measure_iff]
  intro i _
  exact Measure.ae_smul_measure (by simpa using h i) _

private lemma atom_subgaussian {d : ℕ} {ι : Type*} [Fintype ι] (w : ι → ℝ) (a : ι → E d)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i=1) (σ : ℝ≥0)
    (hb : ∀ i, ‖a i‖ ≤ σ) (hz : ∀ v : E d, ∑ i, w i * inner ℝ v (a i) = 0) :
    subgaussian (atomic w a) σ := by
  let := atomic_prob w a hw hs
  intro v hv
  have hm : Measurable (fun x : E d => inner ℝ v x) := continuous_const.inner continuous_id |>.measurable
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hm.aemeasurable
    (b := (σ:ℝ)) (a := -(σ:ℝ)) (atomic_ae w a _ fun i => by
      apply abs_le.mp
      exact (abs_real_inner_le_norm _ _).trans (by simpa [hv] using hb i))
    ((atomic_integral w a hw _).trans (hz v))
  convert h using 2
  apply NNReal.eq
  change (σ:ℝ) = ‖(σ:ℝ) - -(σ:ℝ)‖ / 2
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [σ.coe_nonneg])]
  ring
private lemma realize (d : ℕ) (M : Mat d) (hM : M.PosSemidef) (htr : M.trace ≤ 1)
    (σ : ℝ≥0) (hσ : 0<σ) : ∃ μ : Measure (E d), IsProbabilityMeasure μ ∧
      subgaussian μ σ ∧ angular μ = M ∧
      ∃ S : Finset (E d), S.card ≤ 2*d+1 ∧ μ (S : Set (E d))ᶜ = 0 := by
  classical
  let V := hM.1.eigenvectorBasis
  let ev := hM.1.eigenvalues
  have hV (i : Fin d) : ‖V i‖ = 1 := V.orthonormal.norm_eq_one i
  have ht : M.trace = ∑ i, ev i := hM.1.trace_eq_sum_eigenvalues
  have hspectral (i j : Fin d) : M i j = ∑ k, (V k i * ev k) * V k j := by
    have H := congrArg (fun N : Mat d => N i j) hM.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply,Matrix.mul_apply] at H
    simpa only [Matrix.mul_diagonal,
      Matrix.star_apply, star_trivial, Matrix.IsHermitian.eigenvectorUnitary_apply,
      Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq] using H
  let w : Option (Fin d × Bool) → ℝ
    | none => 1 - M.trace
    | some (i,_) => ev i / 2
  let a : Option (Fin d × Bool) → E d
    | none => 0
    | some (i,b) => if b then (σ:ℝ) • V i else -((σ:ℝ) • V i)
  have hp : 0 < (σ:ℝ) := hσ
  have hw : ∀ i, 0 ≤ w i := by
    rintro (_|⟨i,b⟩)
    · exact sub_nonneg.mpr htr
    · exact div_nonneg (hM.eigenvalues_nonneg i) (by norm_num)
  have hsum : ∑ i, w i = 1 := by
    simp only [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,w]
    simp only [show ∀ t : ℝ, t/2+t/2=t by intro t; ring]
    linarith
  have hbound : ∀ i, ‖a i‖ ≤ σ := by
    rintro (_|⟨i,b⟩)
    · simp [a]
    · cases b <;> simp [a,norm_smul,hV,Real.norm_eq_abs,abs_of_pos hp]
  have hz (v : E d) : ∑ i, w i * inner ℝ v (a i) = 0 := by
    simp [Fintype.sum_option,Fintype.sum_prod_type,w,a]
  have hdir (i : Fin d) : direction ((σ:ℝ) • V i) = V i := by
    change NormedSpace.normalize _ = _
    rw [NormedSpace.normalize_smul_of_pos hp,NormedSpace.normalize_eq_self_of_norm_eq_one (hV i)]
  have hdir' (i : Fin d) : direction (-((σ:ℝ) • V i)) = -(V i) := by
    change NormedSpace.normalize _ = _
    rw [NormedSpace.normalize_neg]
    exact congrArg Neg.neg (hdir i)
  refine ⟨atomic w a, atomic_prob w a hw hsum, atom_subgaussian w a hw hsum σ hbound hz, ?_, ?_⟩
  · ext i j
    rw [angular,atomic_integral w a hw, hspectral]
    simp only [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,w,a,
      Bool.false_eq_true,if_false,if_true,hdir,hdir',PiLp.neg_apply]
    have h0 : direction (0:E d)=0 := by simp [direction]
    simp only [h0,PiLp.zero_apply,mul_zero,zero_add]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · let S := Finset.univ.image a
    refine ⟨S, ?_, ?_⟩
    · calc
        _ ≤ Finset.univ.card := Finset.card_image_le
        _ = 2*d+1 := by simp [Fintype.card_option,mul_comm]
    · exact ae_iff.mp (atomic_ae w a (fun x => x ∈ S) fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))
end OMA.S_mo_357943

open OMA.S_mo_357943 in
theorem OMA.solution : type_of% @OMA.S_mo_357943.main := by
  refine ⟨angular_bounds, realize, ?_⟩
  intro d hd ν _ hν
  exact uniform_moments hd ν hν
