import OMAStatements.S_mo_306800
import Mathlib

open MeasureTheory Measure Set Metric
open scoped ENNReal

namespace W28d

lemma radial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f ‖x‖ ∂μ = (Module.finrank ℝ E) * μ (ball 0 1) *
      ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (y ^ (Module.finrank ℝ E - 1)) * f y := by
  calc ∫⁻ x, f ‖x‖ ∂μ = ∫⁻ x, f ‖x‖ ∂(μ.restrict {0}ᶜ) := by
        rw [restrict_compl_singleton]
    _ = ∫⁻ x : ({0}ᶜ : Set E), f ‖x.1‖ ∂(μ.comap Subtype.val) :=
        (lintegral_subtype_comap (measurableSet_singleton _).compl _).symm
    _ = ∫⁻ p, f p.2.1 ∂(μ.toSphere.prod (volumeIoiPow (Module.finrank ℝ E - 1))) := by
        rw [← (μ.measurePreserving_homeomorphUnitSphereProd).lintegral_comp_emb
          (Homeomorph.measurableEmbedding _)]
        simp
    _ = μ.toSphere univ * ∫⁻ t, f t.1 ∂(volumeIoiPow (Module.finrank ℝ E - 1)) := by
        rw [lintegral_prod _ (by fun_prop)]
        simp [lintegral_const, mul_comm]
    _ = _ := by
        rw [toSphere_apply_univ, volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _
          (by fun_prop) (by fun_prop)]
        congr 1
        exact lintegral_subtype_comap measurableSet_Ioi
          (fun y : ℝ => ENNReal.ofReal (y ^ (Module.finrank ℝ E - 1)) * f y)

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
  [MeasurableSpace K] [BorelSpace K]

lemma univ_of_ne {α : Type*} [Subsingleton α] (s : Set α) (hs : s.Nonempty) : s = univ := by
  obtain ⟨y, hy⟩ := hs
  exact Set.eq_univ_of_forall (fun x => by rwa [Subsingleton.elim x y])

lemma volume_univ_of_subsingleton [Subsingleton K] : (volume : Measure K) univ = 1 := by
  have h := (stdOrthonormalBasis ℝ K).volume_parallelepiped
  have hne : (parallelepiped (stdOrthonormalBasis ℝ K)).Nonempty :=
    (Set.nonempty_Icc.2 zero_le_one).image _
  rwa [univ_of_ne _ hne] at h

lemma ballvol (ρ : ℝ) (hρ : 0 ≤ ρ) :
    volume {w : K | ‖w‖ ^ 2 ≤ ρ} = ENNReal.ofReal (Real.sqrt ρ) ^ Module.finrank ℝ K *
      ENNReal.ofReal (OMA.S_mo_306800.unitBallVolume (Module.finrank ℝ K)) := by
  have hset : {w : K | ‖w‖ ^ 2 ≤ ρ} = closedBall 0 (Real.sqrt ρ) := by
    ext w
    simp only [Set.mem_ofPred_eq, mem_closedBall, dist_zero_right]
    rw [Real.le_sqrt (norm_nonneg _) hρ]
  rw [hset]
  rcases subsingleton_or_nontrivial K with hK | hK
  · have h0 : Module.finrank ℝ K = 0 := Module.finrank_zero_of_subsingleton
    rw [h0, univ_of_ne _ ⟨0, mem_closedBall_self (Real.sqrt_nonneg _)⟩,
      volume_univ_of_subsingleton]
    simp [OMA.S_mo_306800.unitBallVolume]
  · rw [InnerProductSpace.volume_closedBall]
    rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma S_mp (W : Submodule ℝ E) :
    MeasurePreserving (fun p : W × Wᗮ => (p.1 : E) + (p.2 : E)) (volume.prod volume) volume := by
  have h1 := WithLp.volume_preserving_toLp W Wᗮ
  have h2 := (W.orthogonalDecomposition).symm.measurePreserving
  convert h2.comp h1 using 1
  all_goals rfl

lemma proj_sum (W : Submodule ℝ E) (p : W × Wᗮ) :
    Wᗮ.orthogonalProjectionOnto ((p.1 : E) + (p.2 : E)) = p.2 := by
  simp

lemma norm_sum_sq (W : Submodule ℝ E) (p : W × Wᗮ) :
    ‖(p.1 : E) + (p.2 : E)‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_real
    (Submodule.inner_right_of_mem_orthogonal p.1.2 p.2.2)
  simp only [sq]
  rw [h]
  rfl

lemma V_nonneg (d : ℕ) : 0 ≤ OMA.S_mo_306800.unitBallVolume d :=
  div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.Gamma_pos_of_pos (by positivity)).le

lemma inner_lemma (W : Submodule ℝ E) (k m : ℕ) (hk : Module.finrank ℝ W = k)
    (hm : Module.finrank ℝ Wᗮ = m) (hm1 : 1 ≤ m) (r : ℝ) (hr : 0 < r)
    (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ y : E, (closedBall (0:E) r).indicator
        (fun y => h (‖(Wᗮ.orthogonalProjectionOnto y : E)‖ ^ 2)) y
      = ∫⁻ q in Ioc 0 r, h (q ^ 2) * ENNReal.ofReal ((m : ℝ) * OMA.S_mo_306800.unitBallVolume m *
          OMA.S_mo_306800.unitBallVolume k * q ^ (m - 1) * Real.rpow (r ^ 2 - q ^ 2) ((k : ℝ) / 2)) := by
  set F : E → ℝ≥0∞ := fun y => (closedBall (0:E) r).indicator
        (fun y => h (‖(Wᗮ.orthogonalProjectionOnto y : E)‖ ^ 2)) y with hF_def
  have hF : Measurable F := by
    apply Measurable.indicator _ measurableSet_closedBall
    exact hh.comp ((continuous_norm.comp (continuous_subtype_val.comp
      (Wᗮ.orthogonalProjectionOnto).continuous)).pow 2).measurable
  set G : W × Wᗮ → ℝ≥0∞ := fun p =>
    {p : W × Wᗮ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ r ^ 2}.indicator (fun p => h (‖p.2‖ ^ 2)) p with hG_def
  have hpt : ∀ p : W × Wᗮ, F ((p.1 : E) + p.2) = G p := by
    intro p
    simp only [hF_def, hG_def, Set.indicator, mem_closedBall, dist_zero_right, Set.mem_ofPred_eq,
      proj_sum]
    have e : ‖(p.1 : E) + p.2‖ ≤ r ↔ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ r ^ 2 := by
      rw [← norm_sum_sq, sq_le_sq₀ (norm_nonneg _) hr.le]
    by_cases hc : ‖(p.1 : E) + p.2‖ ≤ r
    · rw [if_pos hc, if_pos (e.1 hc)]
      rfl
    · rw [if_neg hc, if_neg (fun h' => hc (e.2 h'))]
  have hGm : Measurable G := by
    apply Measurable.indicator _ (measurableSet_le (by fun_prop) (by fun_prop))
    exact hh.comp (by fun_prop)
  set Gr : ℝ → ℝ≥0∞ := fun t => h (t ^ 2) *
    (if t ^ 2 ≤ r ^ 2 then ENNReal.ofReal (Real.sqrt (r ^ 2 - t ^ 2)) ^ k *
      ENNReal.ofReal (OMA.S_mo_306800.unitBallVolume k) else 0) with hGr_def
  have hGrm : Measurable Gr := by
    apply (hh.comp (measurable_id.pow_const 2)).mul
    apply Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) _ measurable_const
    fun_prop
  have hinner : ∀ u : Wᗮ, ∫⁻ w : W, G (w, u) = Gr ‖u‖ := by
    intro u
    have e1 : (fun w : W => G (w, u)) = {w : W | ‖w‖ ^ 2 ≤ r ^ 2 - ‖u‖ ^ 2}.indicator
        (fun _ => h (‖u‖ ^ 2)) := by
      funext w
      simp only [hG_def, Set.indicator, Set.mem_ofPred_eq]
      have : ‖w‖ ^ 2 + ‖u‖ ^ 2 ≤ r ^ 2 ↔ ‖w‖ ^ 2 ≤ r ^ 2 - ‖u‖ ^ 2 := by
        constructor <;> intro h' <;> linarith
      by_cases hc : ‖w‖ ^ 2 + ‖u‖ ^ 2 ≤ r ^ 2
      · rw [if_pos hc, if_pos (this.1 hc)]
      · rw [if_neg hc, if_neg (fun h' => hc (this.2 h'))]
    rw [e1, lintegral_indicator_const (measurableSet_le (by fun_prop) (by fun_prop))]
    simp only [hGr_def]
    by_cases hu : ‖u‖ ^ 2 ≤ r ^ 2
    · rw [if_pos hu, ballvol _ (by linarith), hk]
    · rw [if_neg hu]
      have : {w : W | ‖w‖ ^ 2 ≤ r ^ 2 - ‖u‖ ^ 2} = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have := sq_nonneg ‖w‖
        linarith [not_le.1 hu]
      rw [this, measure_empty]
  have hnt : Nontrivial Wᗮ := Module.nontrivial_of_finrank_pos (by rw [hm]; omega)
  have hball : (volume : Measure Wᗮ) (ball 0 1) =
      ENNReal.ofReal (OMA.S_mo_306800.unitBallVolume m) := by
    rw [InnerProductSpace.volume_ball, hm]
    simp [OMA.S_mo_306800.unitBallVolume]
  calc ∫⁻ y, F y = ∫⁻ p : W × Wᗮ, F ((p.1 : E) + (p.2 : E)) ∂(volume.prod volume) :=
        ((S_mp W).lintegral_comp hF).symm
    _ = ∫⁻ p : W × Wᗮ, G p ∂(volume.prod volume) := lintegral_congr hpt
    _ = ∫⁻ u, ∫⁻ w, G (w, u) := lintegral_prod_symm _ hGm.aemeasurable
    _ = ∫⁻ u : Wᗮ, Gr ‖u‖ := lintegral_congr hinner
    _ = (m : ℝ≥0∞) * ENNReal.ofReal (OMA.S_mo_306800.unitBallVolume m) *
          ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (m - 1)) * Gr t := by
        rw [radial (volume : Measure Wᗮ) Gr hGrm, hm, hball]
    _ = _ := by
        have hmeas : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (m - 1)) * Gr t) := by
          apply Measurable.mul _ hGrm
          fun_prop
        rw [← lintegral_const_mul _ hmeas, ← Set.Ioc_union_Ioi_eq_Ioi hr.le,
          lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)]
        have h2 : ∫⁻ t in Ioi r, (m : ℝ≥0∞) * ENNReal.ofReal (OMA.S_mo_306800.unitBallVolume m) *
            (ENNReal.ofReal (t ^ (m - 1)) * Gr t) = 0 := by
          rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ≥0∞))]
          · simp
          · intro t ht
            have ht' : ¬ t ^ 2 ≤ r ^ 2 := by
              have : r < t := ht
              nlinarith
            simp only [hGr_def, if_neg ht', mul_zero]
        rw [h2, add_zero]
        apply setLIntegral_congr_fun measurableSet_Ioc
        intro t ht
        have ht0 : 0 < t := ht.1
        have htr : t ^ 2 ≤ r ^ 2 := by nlinarith [ht.2]
        simp only [hGr_def, if_pos htr]
        have hs : ENNReal.ofReal (Real.sqrt (r ^ 2 - t ^ 2)) ^ k =
            ENNReal.ofReal (Real.rpow (r ^ 2 - t ^ 2) ((k : ℝ) / 2)) := by
          rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
            ← Real.rpow_mul (by linarith)]
          congr 2
          ring
        rw [hs]
        have hVm := V_nonneg m
        have hVk := V_nonneg k
        have hR : 0 ≤ Real.rpow (r ^ 2 - t ^ 2) ((k : ℝ) / 2) :=
          Real.rpow_nonneg (by linarith) _
        have htp : 0 ≤ t ^ (m - 1) := pow_nonneg ht0.le _
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
        ring

def gr {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (k : ℕ) (x : Fin k → F) :
    Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => inner ℝ (x i) (x j)

lemma gr_comb {k : ℕ} (v : Fin k → E) (A : Matrix (Fin k) (Fin k) ℝ) :
    gr k (fun j => ∑ i, A i j • v i) = A.transpose * gr k v * A := by
  ext j l
  simp only [gr, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, sum_inner,
    inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro p _
  ring

lemma det_gr_comb {k : ℕ} (v : Fin k → E) (A : Matrix (Fin k) (Fin k) ℝ) :
    (gr k (fun j => ∑ i, A i j • v i)).det = A.det ^ 2 * (gr k v).det := by
  rw [gr_comb, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

lemma det_gr_snoc_perp {k : ℕ} (x' : Fin k → E) (u : E) (hu : ∀ i, inner ℝ u (x' i) = 0) :
    (gr (k + 1) (Fin.snoc x' u)).det = (gr k x').det * ‖u‖ ^ 2 := by
  rw [Matrix.det_succ_row _ (Fin.last k), Fin.sum_univ_castSucc]
  have h1 : ∀ j : Fin k, (gr (k + 1) (Fin.snoc x' u)) (Fin.last k) (Fin.castSucc j) = 0 := by
    intro j
    simp [gr, hu]
  simp only [h1, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
  have h2 : (gr (k + 1) (Fin.snoc x' u)).submatrix (Fin.last k).succAbove
      (Fin.last k).succAbove = gr k x' := by
    ext i j
    simp [gr]
  rw [h2]
  simp only [gr, Matrix.of_apply, Fin.snoc_last, real_inner_self_eq_norm_sq]
  have : ((-1 : ℝ) ^ ((Fin.last k : ℕ) + (Fin.last k : ℕ))) = 1 := by
    rw [← two_mul, pow_mul]
    simp
  rw [this]
  ring

lemma det_gr_snoc {k : ℕ} (x' : Fin k → E) (y : E) :
    (gr (k + 1) (Fin.snoc x' y)).det = (gr k x').det *
      ‖((Submodule.span ℝ (Set.range x'))ᗮ.orthogonalProjectionOnto y : E)‖ ^ 2 := by
  set W := Submodule.span ℝ (Set.range x') with hW
  set u : E := (Wᗮ.orthogonalProjectionOnto y : E) with hu_def
  set w : E := (W.orthogonalProjectionOnto y : E) with hw_def
  have hyw : y = w + u := by
    rw [hw_def, hu_def]
    simp
  have hwmem : w ∈ W := (W.orthogonalProjectionOnto y).2
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hwmem
  have hperp : ∀ i, inner ℝ u (x' i) = 0 := by
    intro i
    have hx : x' i ∈ W := Submodule.subset_span (Set.mem_range_self i)
    exact Submodule.inner_left_of_mem_orthogonal hx (Wᗮ.orthogonalProjectionOnto y).2
  set c' : Fin (k + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) c 0 with hc'
  set A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun i j =>
    (if i = j then 1 else 0) + (if j = Fin.last k then c' i else 0) with hA
  have hsnoc : (Fin.snoc x' y : Fin (k + 1) → E) =
      fun j => ∑ i, A i j • (Fin.snoc x' u : Fin (k + 1) → E) i := by
    funext j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [hA, add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.snoc_last]
      rw [Fin.sum_univ_castSucc]
      simp [hc', ← hc, hyw]
      abel
    · have hne : Fin.castSucc j' ≠ Fin.last k := Fin.castSucc_ne_last j'
      simp only [hA, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, if_neg hne,
        add_zero, Fin.snoc_castSucc]
  have hAdet : A.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · apply Finset.prod_eq_one
      intro i _
      simp only [hA, if_true]
      by_cases hi : i = Fin.last k
      · subst hi
        simp [hc']
      · simp [hi]
    · intro i j hij
      have hij' : j < i := hij
      have h1 : i ≠ j := ne_of_gt hij'
      have h2 : j ≠ Fin.last k := by
        intro h
        rw [h] at hij'
        exact absurd hij' (not_lt.2 (Fin.le_last i))
      simp [hA, h1, h2]
  rw [hsnoc, det_gr_comb, hAdet, one_pow, one_mul, det_gr_snoc_perp x' u hperp]

lemma split_last {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] (k : ℕ)
    (f : (Fin (k + 1) → X) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂(Measure.pi fun _ => μ) =
      ∫⁻ x', ∫⁻ y, f (Fin.snoc x' y) ∂μ ∂(Measure.pi fun _ => μ) := by
  have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) (Fin.last k)
  rw [← mp.symm.lintegral_comp hf, lintegral_prod_symm
    (fun a => f ((MeasurableEquiv.piFinSuccAbove (fun _ => X) (Fin.last k)).symm a))
    (hf.comp (MeasurableEquiv.measurable _)).aemeasurable]
  congr 1
  funext x'
  congr 1
  funext y
  congr 1
  simp [MeasurableEquiv.piFinSuccAbove]
  rfl

lemma snoc_mem_pi {X : Type*} {k : ℕ} (S : Set X) (x' : Fin k → X) (y : X) :
    (Fin.snoc x' y : Fin (k + 1) → X) ∈ Set.pi univ (fun _ => S) ↔
      x' ∈ Set.pi univ (fun _ => S) ∧ y ∈ S := by
  simp only [Set.mem_univ_pi]
  rw [Fin.forall_fin_succ']
  simp

noncomputable def wt (n : ℕ) (r : ℝ) (j : ℕ) (q : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (OMA.S_mo_306800.successiveOrthogonalComponentWeight n j r q)

lemma wt_meas (n : ℕ) (r : ℝ) (j : ℕ) : Measurable (wt n r j) := by
  unfold wt OMA.S_mo_306800.successiveOrthogonalComponentWeight
  apply ENNReal.measurable_ofReal.comp
  apply Measurable.mul
  · fun_prop
  · exact (Real.continuous_rpow_const (by positivity)).measurable.comp (by fun_prop)

lemma inner_step (n k : ℕ) (hk : k + 1 ≤ n) (r : ℝ) (hr : 0 < r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hW : Module.finrank ℝ W = k)
    (D : ℝ) (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ y : EuclideanSpace ℝ (Fin n), (closedBall (0 : EuclideanSpace ℝ (Fin n)) r).indicator
        (fun y => φ (D * ‖(Wᗮ.orthogonalProjectionOnto y : EuclideanSpace ℝ (Fin n))‖ ^ 2)) y
      = ∫⁻ t in Icc 0 r, φ (D * t ^ 2) * wt n r (k + 1) t := by
  have hm : Module.finrank ℝ Wᗮ = n - k := by
    have := Submodule.finrank_add_finrank_orthogonal W
    rw [finrank_euclideanSpace_fin] at this
    omega
  rw [inner_lemma W k (n - k) hW hm (by omega) r hr (fun t => φ (D * t)) (hφ.comp (by fun_prop)),
    setLIntegral_congr Ioc_ae_eq_Icc]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t _
  have e1 : n - (k + 1) + 1 = n - k := by omega
  have e2 : k + 1 - 1 = k := by omega
  have e3 : n - (k + 1) = n - k - 1 := by omega
  have e4 : n - k - 1 + 1 = n - k := by omega
  simp only [wt, OMA.S_mo_306800.successiveOrthogonalComponentWeight, e1, e2, e3, e4]

def BallSet (n k : ℕ) (r : ℝ) : Set (Fin k → EuclideanSpace ℝ (Fin n)) :=
  Set.pi univ (fun _ => closedBall (0 : EuclideanSpace ℝ (Fin n)) r)

def QSet (k : ℕ) (r : ℝ) : Set (Fin k → ℝ) := Set.pi univ (fun _ => Icc (0:ℝ) r)

lemma exists_W (n k : ℕ) (hk : k ≤ n) :
    ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ W = k := by
  let v : Fin k → EuclideanSpace ℝ (Fin n) :=
    fun i => (EuclideanSpace.basisFun (Fin n) ℝ) (Fin.castLE hk i)
  have hv : LinearIndependent ℝ v :=
    ((EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.comp _
      (Fin.castLE_injective hk)).linearIndependent
  exact ⟨Submodule.span ℝ (Set.range v), by rw [finrank_span_eq_card hv, Fintype.card_fin]⟩

lemma inner_any (n k : ℕ) (hk : k + 1 ≤ n) (r : ℝ) (hr : 0 < r)
    (x' : Fin k → EuclideanSpace ℝ (Fin n)) (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ y : EuclideanSpace ℝ (Fin n), (closedBall (0 : EuclideanSpace ℝ (Fin n)) r).indicator
        (fun y => φ ((gr k x').det * ‖((Submodule.span ℝ (Set.range x'))ᗮ.orthogonalProjectionOnto y :
          EuclideanSpace ℝ (Fin n))‖ ^ 2)) y
      = ∫⁻ t in Icc 0 r, φ ((gr k x').det * t ^ 2) * wt n r (k + 1) t := by
  by_cases hind : LinearIndependent ℝ x'
  · apply inner_step n k hk r hr _ _ _ φ hφ
    rw [finrank_span_eq_card hind, Fintype.card_fin]
  · have hD : (gr k x').det = 0 := by
      by_contra hne
      exact hind (Matrix.linearIndependent_of_det_gram_ne_zero hne)
    obtain ⟨W₀, hW₀⟩ := exists_W n k (by omega)
    have := inner_step n k hk r hr W₀ hW₀ 0 φ hφ
    rw [hD]
    simp only [zero_mul] at this ⊢
    exact this

lemma lint_fin_zero {X : Type*} [MeasureSpace X] [SigmaFinite (volume : Measure X)]
    (f : (Fin 0 → X) → ℝ≥0∞) (c : ℝ≥0∞) (hf : ∀ x, f x = c) : ∫⁻ x, f x = c := by
  rw [lintegral_congr hf, lintegral_const, volume_pi, Measure.pi_univ]
  simp

theorem MG (n : ℕ) (r : ℝ) (hr : 0 < r) : ∀ k, k ≤ n → ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
    ∫⁻ x : Fin k → EuclideanSpace ℝ (Fin n),
        (BallSet n k r).indicator (fun x => φ (gr k x).det) x
    = ∫⁻ q : Fin k → ℝ,
        (QSet k r).indicator (fun q => φ ((∏ i, q i) ^ 2) * ∏ i, wt n r (i.1 + 1) (q i)) q := by
  intro k
  induction k with
  | zero =>
    intro _ φ _
    rw [lint_fin_zero _ (φ 1), lint_fin_zero _ (φ 1)]
    · intro q
      rw [Set.indicator_of_mem (by simp [QSet])]
      simp
    · intro x
      rw [Set.indicator_of_mem (by simp [BallSet])]
      simp [gr, Matrix.det_isEmpty]
  | succ k ih =>
    intro hk φ hφ
    have hk' : k ≤ n := by omega
    set Ψ : ℝ → ℝ≥0∞ := fun s => ∫⁻ t in Icc 0 r, φ (s * t ^ 2) * wt n r (k + 1) t with hΨ
    have hΨm : Measurable Ψ := by
      have : Measurable (fun p : ℝ × ℝ => φ (p.1 * p.2 ^ 2) * wt n r (k + 1) p.2) :=
        (hφ.comp (by fun_prop)).mul ((wt_meas n r (k + 1)).comp measurable_snd)
      exact this.lintegral_prod_right'
    have hLHS : ∫⁻ x : Fin (k + 1) → EuclideanSpace ℝ (Fin n),
          (BallSet n (k + 1) r).indicator (fun x => φ (gr (k + 1) x).det) x
        = ∫⁻ x' : Fin k → EuclideanSpace ℝ (Fin n),
          (BallSet n k r).indicator (fun x => Ψ (gr k x).det) x' := by
      have hmeasL : Measurable (fun x : Fin (k + 1) → EuclideanSpace ℝ (Fin n) =>
          (BallSet n (k + 1) r).indicator (fun x => φ (gr (k + 1) x).det) x) := by
        apply Measurable.indicator _ (MeasurableSet.univ_pi (fun _ => measurableSet_closedBall))
        apply hφ.comp
        apply Continuous.measurable
        apply Continuous.matrix_det
        apply continuous_matrix
        intro i j
        simp only [gr, Matrix.of_apply]
        fun_prop
      calc ∫⁻ x : Fin (k + 1) → EuclideanSpace ℝ (Fin n),
            (BallSet n (k + 1) r).indicator (fun x => φ (gr (k + 1) x).det) x
          = ∫⁻ x' : Fin k → EuclideanSpace ℝ (Fin n), ∫⁻ y : EuclideanSpace ℝ (Fin n),
            (BallSet n (k + 1) r).indicator (fun x => φ (gr (k + 1) x).det) (Fin.snoc x' y) :=
            split_last volume k _ hmeasL
        _ = _ := by
          apply lintegral_congr
          intro x'
          by_cases hx : x' ∈ BallSet n k r
          · rw [Set.indicator_of_mem hx]
            have e : ∀ y, (BallSet n (k + 1) r).indicator (fun x => φ (gr (k + 1) x).det)
                (Fin.snoc x' y) = (closedBall (0 : EuclideanSpace ℝ (Fin n)) r).indicator
                (fun y => φ ((gr k x').det * ‖((Submodule.span ℝ (Set.range x'))ᗮ.orthogonalProjectionOnto y :
                  EuclideanSpace ℝ (Fin n))‖ ^ 2)) y := by
              intro y
              by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r
              · have hs : (Fin.snoc x' y : Fin (k + 1) → EuclideanSpace ℝ (Fin n)) ∈
                    BallSet n (k + 1) r := (snoc_mem_pi _ x' y).2 ⟨hx, hy⟩
                simp only [Set.indicator_of_mem hy, Set.indicator_of_mem hs, det_gr_snoc]
              · have hs : (Fin.snoc x' y : Fin (k + 1) → EuclideanSpace ℝ (Fin n)) ∉
                    BallSet n (k + 1) r := fun h => hy ((snoc_mem_pi _ x' y).1 h).2
                simp only [Set.indicator_of_notMem hy, Set.indicator_of_notMem hs]
            rw [lintegral_congr e]
            exact inner_any n k hk r hr x' φ hφ
          · rw [Set.indicator_of_notMem hx]
            have e : ∀ y, (BallSet n (k + 1) r).indicator (fun x => φ (gr (k + 1) x).det)
                (Fin.snoc x' y) = 0 := by
              intro y
              have hs : (Fin.snoc x' y : Fin (k + 1) → EuclideanSpace ℝ (Fin n)) ∉
                  BallSet n (k + 1) r := fun h => hx ((snoc_mem_pi _ x' y).1 h).1
              exact Set.indicator_of_notMem hs _
            rw [lintegral_congr e, lintegral_zero]
    have hRHS : ∫⁻ q : Fin (k + 1) → ℝ, (QSet (k + 1) r).indicator
          (fun q => φ ((∏ i, q i) ^ 2) * ∏ i, wt n r (i.1 + 1) (q i)) q
        = ∫⁻ q' : Fin k → ℝ, (QSet k r).indicator
          (fun q => Ψ ((∏ i, q i) ^ 2) * ∏ i, wt n r (i.1 + 1) (q i)) q' := by
      have hmeasR : Measurable (fun q : Fin (k + 1) → ℝ => (QSet (k + 1) r).indicator
          (fun q => φ ((∏ i, q i) ^ 2) * ∏ i, wt n r (i.1 + 1) (q i)) q) := by
        apply Measurable.indicator _ (MeasurableSet.univ_pi (fun _ => measurableSet_Icc))
        apply Measurable.mul
        · apply hφ.comp
          apply Measurable.pow_const
          apply Finset.measurable_prod
          intro i _
          exact measurable_pi_apply i
        · apply Finset.measurable_prod
          intro i _
          exact (wt_meas n r _).comp (measurable_pi_apply i)
      calc ∫⁻ q : Fin (k + 1) → ℝ, (QSet (k + 1) r).indicator
            (fun q => φ ((∏ i, q i) ^ 2) * ∏ i, wt n r (i.1 + 1) (q i)) q
          = ∫⁻ q' : Fin k → ℝ, ∫⁻ t : ℝ, (QSet (k + 1) r).indicator
            (fun q => φ ((∏ i, q i) ^ 2) * ∏ i, wt n r (i.1 + 1) (q i)) (Fin.snoc q' t) :=
            split_last volume k _ hmeasR
        _ = _ := by
          apply lintegral_congr
          intro q'
          by_cases hq : q' ∈ QSet k r
          · rw [Set.indicator_of_mem hq]
            have e : ∀ t, (QSet (k + 1) r).indicator
                (fun q => φ ((∏ i, q i) ^ 2) * ∏ i, wt n r (i.1 + 1) (q i)) (Fin.snoc q' t)
                = (∏ i, wt n r (i.1 + 1) (q' i)) * (Icc (0:ℝ) r).indicator
                  (fun t => φ ((∏ i, q' i) ^ 2 * t ^ 2) * wt n r (k + 1) t) t := by
              intro t
              by_cases ht : t ∈ Icc (0:ℝ) r
              · have hs : (Fin.snoc q' t : Fin (k + 1) → ℝ) ∈ QSet (k + 1) r :=
                  (snoc_mem_pi _ q' t).2 ⟨hq, ht⟩
                simp only [Set.indicator_of_mem ht, Set.indicator_of_mem hs,
                  Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
                  Fin.val_last, mul_pow]
                ring
              · have hs : (Fin.snoc q' t : Fin (k + 1) → ℝ) ∉ QSet (k + 1) r :=
                  fun h => ht ((snoc_mem_pi _ q' t).1 h).2
                simp only [Set.indicator_of_notMem ht, Set.indicator_of_notMem hs, mul_zero]
            rw [lintegral_congr e, lintegral_const_mul' (∏ i, wt n r (i.1 + 1) (q' i)) _
              (ENNReal.prod_ne_top (fun i _ => ENNReal.ofReal_ne_top)),
              lintegral_indicator measurableSet_Icc]
            simp only [hΨ]
            exact mul_comm _ _
          · rw [Set.indicator_of_notMem hq]
            have e : ∀ t, (QSet (k + 1) r).indicator
                (fun q => φ ((∏ i, q i) ^ 2) * ∏ i, wt n r (i.1 + 1) (q i)) (Fin.snoc q' t)
                = 0 := by
              intro t
              have hs : (Fin.snoc q' t : Fin (k + 1) → ℝ) ∉ QSet (k + 1) r :=
                fun h => hq ((snoc_mem_pi _ q' t).1 h).1
              exact Set.indicator_of_notMem hs _
            rw [lintegral_congr e, lintegral_zero]
    rw [hLHS, hRHS]
    exact ih hk' Ψ hΨm

lemma w_meas (n : ℕ) (r : ℝ) (j : ℕ) :
    Measurable (OMA.S_mo_306800.successiveOrthogonalComponentWeight n j r) := by
  unfold OMA.S_mo_306800.successiveOrthogonalComponentWeight
  apply Measurable.mul
  · fun_prop
  · exact (Real.continuous_rpow_const (by positivity)).measurable.comp (by fun_prop)

lemma w_nonneg (n j : ℕ) (r t : ℝ) (ht0 : 0 ≤ t) (htr : t ≤ r) :
    0 ≤ OMA.S_mo_306800.successiveOrthogonalComponentWeight n j r t := by
  unfold OMA.S_mo_306800.successiveOrthogonalComponentWeight
  have h1 := V_nonneg (n - j + 1)
  have h2 := V_nonneg (j - 1)
  have h3 : 0 ≤ t ^ (n - j) := pow_nonneg ht0 _
  have h4 : 0 ≤ Real.rpow (r ^ 2 - t ^ 2) (((j - 1 : ℕ) : ℝ) / 2) :=
    Real.rpow_nonneg (by nlinarith) _
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h1) h2) h3) h4

end W28d

theorem OMA.solution : type_of% @OMA.S_mo_306800.main := by
  intro n k r B _ hkn hr hB
  set φ : ℝ → ℝ≥0∞ := (Set.Iio (B ^ 2)).indicator 1 with hφ_def
  have hφ : Measurable φ := measurable_one.indicator measurableSet_Iio
  have key := W28d.MG n r hr k hkn φ hφ
  set S1 : Set (Fin k → EuclideanSpace ℝ (Fin n)) :=
    {x | (∀ i : Fin k, ‖x i‖ ≤ r) ∧ (W28d.gr k x).det < B ^ 2} with hS1
  set S2 : Set (Fin k → ℝ) :=
    {q | (∀ i : Fin k, 0 ≤ q i ∧ q i ≤ r) ∧ (∏ i : Fin k, q i) < B} with hS2
  have hcont : Continuous (fun x : Fin k → EuclideanSpace ℝ (Fin n) => (W28d.gr k x).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    simp only [W28d.gr, Matrix.of_apply]
    fun_prop
  have hS1m : MeasurableSet S1 := by
    have e : S1 = (⋂ i : Fin k, {x : Fin k → EuclideanSpace ℝ (Fin n) | ‖x i‖ ≤ r}) ∩
        {x | (W28d.gr k x).det < B ^ 2} := by
      ext x
      simp only [hS1, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [e]
    exact (MeasurableSet.iInter fun i => measurableSet_le
      ((continuous_apply i).norm.measurable) measurable_const).inter
      (measurableSet_lt hcont.measurable measurable_const)
  have hprod : Measurable (fun q : Fin k → ℝ => ∏ i, q i) := by
    apply Finset.measurable_prod
    intro i _
    exact measurable_pi_apply i
  have hS2m : MeasurableSet S2 := by
    have e : S2 = (⋂ i : Fin k, ({q : Fin k → ℝ | 0 ≤ q i} ∩ {q | q i ≤ r})) ∩
        {q | (∏ i : Fin k, q i) < B} := by
      ext q
      simp only [hS2, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [e]
    exact (MeasurableSet.iInter fun i =>
      (measurableSet_le measurable_const (measurable_pi_apply i)).inter
      (measurableSet_le (measurable_pi_apply i) measurable_const)).inter
      (measurableSet_lt hprod measurable_const)
  have hL : ∀ x, (W28d.BallSet n k r).indicator (fun x => φ (W28d.gr k x).det) x =
      S1.indicator 1 x := by
    intro x
    by_cases h1 : ∀ i : Fin k, ‖x i‖ ≤ r
    · have hx : x ∈ W28d.BallSet n k r := by simpa [W28d.BallSet] using h1
      by_cases h2 : (W28d.gr k x).det < B ^ 2
      · have hx2 : x ∈ S1 := ⟨h1, h2⟩
        have h3 : (W28d.gr k x).det ∈ Set.Iio (B ^ 2) := h2
        simp only [hφ_def, Set.indicator_of_mem hx, Set.indicator_of_mem hx2,
          Set.indicator_of_mem h3, Pi.one_apply]
      · have hx2 : x ∉ S1 := fun h => h2 h.2
        have h3 : (W28d.gr k x).det ∉ Set.Iio (B ^ 2) := h2
        simp only [hφ_def, Set.indicator_of_mem hx, Set.indicator_of_notMem hx2,
          Set.indicator_of_notMem h3]
    · have hx : x ∉ W28d.BallSet n k r := by simpa [W28d.BallSet] using h1
      have hx2 : x ∉ S1 := fun h => h1 h.1
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx2]
  have hR : ∀ q : Fin k → ℝ, (W28d.QSet k r).indicator
      (fun q => φ ((∏ i, q i) ^ 2) * ∏ i, W28d.wt n r (i.1 + 1) (q i)) q
      = S2.indicator (fun q => ∏ i, W28d.wt n r (i.1 + 1) (q i)) q := by
    intro q
    by_cases h1 : ∀ i : Fin k, 0 ≤ q i ∧ q i ≤ r
    · have hq : q ∈ W28d.QSet k r := by
        simp only [W28d.QSet, Set.mem_univ_pi, Set.mem_Icc]
        exact h1
      have hp : 0 ≤ ∏ i, q i := Finset.prod_nonneg (fun i _ => (h1 i).1)
      by_cases h2 : (∏ i : Fin k, q i) < B
      · have hq2 : q ∈ S2 := ⟨h1, h2⟩
        have h3 : (∏ i, q i) ^ 2 ∈ Set.Iio (B ^ 2) := by
          show (∏ i, q i) ^ 2 < B ^ 2
          nlinarith
        simp only [hφ_def, Set.indicator_of_mem hq, Set.indicator_of_mem hq2,
          Set.indicator_of_mem h3, Pi.one_apply, one_mul]
      · have hq2 : q ∉ S2 := fun h => h2 h.2
        have h3 : (∏ i, q i) ^ 2 ∉ Set.Iio (B ^ 2) := by
          show ¬ (∏ i, q i) ^ 2 < B ^ 2
          intro h
          apply h2
          nlinarith
        simp only [hφ_def, Set.indicator_of_mem hq, Set.indicator_of_notMem hq2,
          Set.indicator_of_notMem h3, zero_mul]
    · have hq : q ∉ W28d.QSet k r := by
        simp only [W28d.QSet, Set.mem_univ_pi, Set.mem_Icc]
        exact h1
      have hq2 : q ∉ S2 := fun h => h1 h.1
      rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq2]
  have hmain : volume S1 = ∫⁻ q in S2, ENNReal.ofReal
      (∏ i : Fin k, OMA.S_mo_306800.successiveOrthogonalComponentWeight n (i.1 + 1) r (q i)) := by
    calc volume S1 = ∫⁻ x, S1.indicator 1 x := (lintegral_indicator_one hS1m).symm
      _ = ∫⁻ x, (W28d.BallSet n k r).indicator (fun x => φ (W28d.gr k x).det) x :=
          lintegral_congr (fun x => (hL x).symm)
      _ = ∫⁻ q : Fin k → ℝ, (W28d.QSet k r).indicator
          (fun q => φ ((∏ i, q i) ^ 2) * ∏ i, W28d.wt n r (i.1 + 1) (q i)) q := key
      _ = ∫⁻ q, S2.indicator (fun q => ∏ i, W28d.wt n r (i.1 + 1) (q i)) q := lintegral_congr hR
      _ = ∫⁻ q in S2, ∏ i, W28d.wt n r (i.1 + 1) (q i) := lintegral_indicator hS2m _
      _ = _ := by
        apply setLIntegral_congr_fun hS2m
        intro q hq
        dsimp only
        rw [ENNReal.ofReal_prod_of_nonneg]
        · rfl
        · intro i _
          exact W28d.w_nonneg _ _ _ _ (hq.1 i).1 (hq.1 i).2
  have eL : OMA.S_mo_306800.boundedParallelotopeVolume n k r B = (volume S1).toReal := rfl
  have eR : OMA.S_mo_306800.successiveOrthogonalIntegral n k r B = ∫ q in S2,
      (∏ i : Fin k, OMA.S_mo_306800.successiveOrthogonalComponentWeight n (i.1 + 1) r (q i)) :=
    rfl
  rw [eL, eR, integral_eq_lintegral_of_nonneg_ae, hmain]
  · filter_upwards [ae_restrict_mem hS2m] with q hq
    exact Finset.prod_nonneg (fun i _ => W28d.w_nonneg _ _ _ _ (hq.1 i).1 (hq.1 i).2)
  · apply Measurable.aestronglyMeasurable
    apply Finset.measurable_prod
    intro i _
    exact (W28d.w_meas n r (i.1 + 1)).comp (measurable_pi_apply i)
