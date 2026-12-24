import OMAStatements.S_mo_472595

open OMA.S_mo_472595
open Matrix MeasureTheory Set
open scoped Matrix.Norms.Elementwise

namespace OMA.P_mo_472595

variable {d m : ℕ}

private theorem energy_pos {x : Vec d} (hx : x ≠ 0) : 0 < energy x := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
    (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))

private theorem unit_energy (i : Fin d) : energy (Pi.single i 1 : Vec d) = 1 := by
  classical
  simp [energy, Pi.single_apply, apply_ite (fun a : ℝ => a ^ 2)]

private theorem quad_unit (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    quad A (Pi.single i 1) = A i i := by
  classical
  simp [quad, Matrix.mulVec_single, single_dotProduct]

private theorem coeff_bound {S : Matrix (Fin d) (Fin m) ℝ} {C : ℝ}
    (h : ∀ y : Vec d, quad (S * Sᵀ) y ≤ C * energy y) (i : Fin d) (j : Fin m) :
    |S i j| ≤ Real.sqrt C := by
  have hrow := h (Pi.single i 1)
  rw [quad_unit, unit_energy, mul_one, Matrix.mul_apply] at hrow
  have hs : (S i j) ^ 2 ≤ C := le_trans
    (Finset.single_le_sum (f := fun k : Fin m => (S i k) ^ 2)
      (fun k _ => sq_nonneg (S i k)) (Finset.mem_univ j)) (by
        simpa only [Matrix.transpose_apply, pow_two] using hrow)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hs

private theorem cov_entry_bound {S : Matrix (Fin d) (Fin m) ℝ} {C : ℝ} (hC : 0 < C)
    (h : ∀ i j, |S i j| ≤ Real.sqrt C) (i j : Fin d) :
    |(S * Sᵀ) i j| ≤ (m : ℝ) * C := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ k : Fin m, |S i k * S j k| ≤ ∑ _k : Fin m, C := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul, ← Real.sq_sqrt hC.le, pow_two]
      exact mul_le_mul (h i k) (h j k) (abs_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by simp

private theorem cov_entry_diff {S R : Matrix (Fin d) (Fin m) ℝ} {C D : ℝ}
    (hS : ∀ i j, |S i j| ≤ Real.sqrt C) (hR : ∀ i j, |R i j| ≤ Real.sqrt C)
    (hSR : ∀ i j, |S i j - R i j| ≤ D) (i j : Fin d) :
    |(S * Sᵀ) i j - (R * Rᵀ) i j| ≤ (m : ℝ) * (2 * Real.sqrt C * D) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ k : Fin m, |S i k * S j k - R i k * R j k| ≤
        ∑ _k : Fin m, 2 * Real.sqrt C * D := by
      apply Finset.sum_le_sum
      intro k _
      rw [show S i k * S j k - R i k * R j k =
        (S i k - R i k) * S j k + R i k * (S j k - R j k) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, show 2 * Real.sqrt C * D =
        D * Real.sqrt C + Real.sqrt C * D by ring]
      exact add_le_add
        (mul_le_mul (hSR i k) (hS j k) (abs_nonneg _) (abs_nonneg _ |>.trans (hSR i k)))
        (mul_le_mul (hR i k) (hSR j k) (abs_nonneg _) (Real.sqrt_nonneg _))
    _ = _ := by simp

private noncomputable def avg (t : ℝ) (g : ℝ → ℝ) : ℝ :=
  t⁻¹ * ∫ s in (0 : ℝ)..t, g s

private theorem int_of_bound {t B : ℝ} (ht : 0 < t) {g : ℝ → ℝ}
    (hg : Measurable g) (h : ∀ s ∈ Icc 0 t, |g s| ≤ B) :
    IntervalIntegrable g volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
  exact (integrableOn_const (C := B) (hs := measure_Ioc_lt_top.ne)).mono'
    hg.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).2
      (ae_of_all _ fun s hs => by simpa [Real.norm_eq_abs] using h s ⟨hs.1.le, hs.2⟩))

private theorem avg_le {t B : ℝ} (ht : 0 < t) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 t) (h : ∀ s ∈ Icc 0 t, g s ≤ B) :
    avg t g ≤ B := by
  calc
    avg t g ≤ t⁻¹ * (∫ _ in (0 : ℝ)..t, B) :=
      mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_on ht.le hg intervalIntegrable_const h)
        (inv_nonneg.mpr ht.le)
    _ = B := by simp [intervalIntegral.integral_const, ht.ne']

private theorem le_avg {t B : ℝ} (ht : 0 < t) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 t) (h : ∀ s ∈ Icc 0 t, B ≤ g s) :
    B ≤ avg t g := by
  calc
    B = t⁻¹ * (∫ _ in (0 : ℝ)..t, B) := by
      simp [intervalIntegral.integral_const, ht.ne']
    _ ≤ avg t g :=
      mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_on ht.le intervalIntegrable_const hg h)
        (inv_nonneg.mpr ht.le)

private theorem abs_avg_le {t B : ℝ} (ht : 0 < t) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 t) (h : ∀ s ∈ Icc 0 t, |g s| ≤ B) :
    |avg t g| ≤ B := by
  rw [avg, abs_mul, abs_of_pos (inv_pos.mpr ht)]
  exact (mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs ht.le)
    (inv_nonneg.mpr ht.le)).trans (avg_le ht hg.abs h)

private theorem avg_sum {ι : Type} (t : ℝ) (g : ι → ℝ → ℝ) (s : Finset ι)
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume 0 t) :
    avg t (fun r => ∑ i ∈ s, g i r) = ∑ i ∈ s, avg t (g i) := by
  simp only [avg, intervalIntegral.integral_finsetSum hg, Finset.mul_sum]

private theorem avg_const_mul (t c : ℝ) (g : ℝ → ℝ) :
    avg t (fun s => c * g s) = c * avg t g := by
  simp only [avg, intervalIntegral.integral_const_mul, mul_left_comm]

private theorem avg_sub (t : ℝ) {g h : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 t) (hh : IntervalIntegrable h volume 0 t) :
    avg t (fun s => g s - h s) = avg t g - avg t h := by
  simp only [avg, intervalIntegral.integral_sub hg hh, mul_sub]

private theorem intervalIntegrable_pointwise_sum {ι : Type} {t : ℝ}
    (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume 0 t) :
    IntervalIntegrable (fun r => ∑ i ∈ s, g i r) volume 0 t := by
  have heq : (fun r => ∑ i ∈ s, g i r) = ∑ i ∈ s, g i := by
    funext r
    simp only [Finset.sum_apply]
  rw [heq]
  exact IntervalIntegrable.sum s hg

private theorem quad_avg (t : ℝ) (a : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (ha : ∀ i j, IntervalIntegrable (fun s => a s i j) volume 0 t) (y : Vec d) :
    quad (fun i j => avg t (fun s => a s i j)) y =
      avg t (fun s => quad (a s) y) := by
  have hrow (i : Fin d) :
      IntervalIntegrable (fun s => ∑ j, a s i j * y j) volume 0 t := by
    exact intervalIntegrable_pointwise_sum Finset.univ _ (fun j _ => (ha i j).mul_const (y j))
  simp only [quad, dotProduct, Matrix.mulVec]
  symm
  calc
    avg t (fun s => ∑ i, y i * ∑ j, a s i j * y j) =
        ∑ i, avg t (fun s => y i * ∑ j, a s i j * y j) :=
      avg_sum t _ Finset.univ (fun i _ => (hrow i).const_mul (y i))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [avg_const_mul]
      congr 1
      calc
        avg t (fun s => ∑ j, a s i j * y j) = ∑ j, avg t (fun s => a s i j * y j) :=
          avg_sum t _ Finset.univ (fun j _ => (ha i j).mul_const (y j))
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          rw [show (fun s => a s i j * y j) = (fun s => y j * a s i j) from
            funext fun s => mul_comm _ _, avg_const_mul, mul_comm]

/-- A compact set of covariance matrices with a common ellipticity bound. -/
private def CovSet (d : ℕ) (L c : ℝ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {A | ‖A‖ ≤ L ∧ Aᵀ = A ∧ ∀ y : Vec d, c * energy y ≤ quad A y}

private theorem covariance_estimates
    (σ : ℝ × Vec d → Matrix (Fin d) (Fin m) ℝ) (hσ : ∀ i j, Measurable (fun p => σ p i j))
    {C T t β : ℝ} (hC : 0 < C) (ht : 0 < t) (htT : t ≤ T)
    (hell : ∀ s ∈ Icc 0 T, ∀ x y : Vec d,
      C⁻¹ * energy y ≤ quad (σ (s, x) * (σ (s, x))ᵀ) y ∧
      quad (σ (s, x) * (σ (s, x))ᵀ) y ≤ C * energy y)
    (hspace : ∀ s ∈ Icc 0 T, ∀ x y,
      ‖σ (s, x) - σ (s, y)‖ ≤ C * lengthE (x - y) ^ β) :
    (∀ x, averageCov σ t x ∈ CovSet d ((m : ℝ) * C) C⁻¹) ∧
    (∀ x y, ‖averageCov σ t x - averageCov σ t y‖ ≤
      ((m : ℝ) * (2 * Real.sqrt C * C)) * lengthE (x - y) ^ β) := by
  let a (s : ℝ) (x : Vec d) := σ (s, x) * (σ (s, x))ᵀ
  have ha (x : Vec d) (i j : Fin d) : Measurable (fun s => a s x i j) := by
    have hs (i j) : Measurable (fun s : ℝ => σ (s, x) i j) := (hσ i j).comp (by fun_prop)
    simp only [a, Matrix.mul_apply, Matrix.transpose_apply]
    fun_prop
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := fun s hs => ⟨hs.1, hs.2.trans htT⟩
  have hcoeff (s : ℝ) (hs : s ∈ Icc 0 t) (x : Vec d) (i : Fin d) (j : Fin m) :
      |σ (s, x) i j| ≤ Real.sqrt C :=
    coeff_bound (fun y => (hell s (hsub hs) x y).2) i j
  have hbound (x : Vec d) (i j : Fin d) (s : ℝ) (hs : s ∈ Icc 0 t) :
      |a s x i j| ≤ (m : ℝ) * C :=
    cov_entry_bound hC (hcoeff s hs x) i j
  have hint (x : Vec d) (i j : Fin d) :
      IntervalIntegrable (fun s => a s x i j) volume 0 t :=
    int_of_bound ht (ha x i j) (hbound x i j)
  constructor
  · intro x
    refine ⟨(Matrix.norm_le_iff (by positivity)).2 (fun i j => ?_), ?_, ?_⟩
    · change |avg t (fun s => a s x i j)| ≤ (m : ℝ) * C
      exact abs_avg_le ht (hint x i j) (hbound x i j)
    · ext i j
      change avg t (fun s => a s x j i) = avg t (fun s => a s x i j)
      congr 1
      funext s
      simp [a, Matrix.mul_apply, mul_comm]
    · intro y
      change C⁻¹ * energy y ≤ quad (fun i j => avg t (fun s => a s x i j)) y
      rw [quad_avg t (fun s => a s x) (hint x) y]
      apply le_avg ht
      · simp only [quad, dotProduct, Matrix.mulVec]
        have hrow (i : Fin d) :
            IntervalIntegrable (fun s => ∑ j, a s x i j * y j) volume 0 t := by
          exact intervalIntegrable_pointwise_sum Finset.univ _ (fun j _ => (hint x i j).mul_const (y j))
        exact intervalIntegrable_pointwise_sum Finset.univ _ (fun i _ => (hrow i).const_mul (y i))
      · exact fun s hs => (hell s (hsub hs) x y).1
  · intro x y
    apply (Matrix.norm_le_iff (mul_nonneg (by positivity)
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _))).2
    intro i j
    rw [Real.norm_eq_abs]
    change |avg t (fun s => a s x i j) - avg t (fun s => a s y i j)| ≤ _
    rw [← avg_sub t (hint x i j) (hint y i j)]
    apply abs_avg_le ht ((hint x i j).sub (hint y i j))
    intro s hs
    have h := cov_entry_diff (hcoeff s hs x) (hcoeff s hs y)
      (D := C * lengthE (x - y) ^ β) (fun k l => by
        exact (Matrix.norm_entry_le_entrywise_sup_norm (σ (s, x) - σ (s, y)) (i := k) (j := l)).trans
          (hspace s (hsub hs) x y)) i j
    exact h.trans_eq (by unfold lengthE; ring)

private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

private theorem contDiff_quad : ContDiff ℝ 1 (fun p : Mat d × Vec d => quad p.1 p.2) := by
  unfold quad dotProduct Matrix.mulVec
  apply ContDiff.sum
  intro i _
  apply ContDiff.mul
  · exact (contDiff_apply ℝ ℝ i).comp contDiff_snd
  · apply ContDiff.sum
    intro j _
    have hA : ContDiff ℝ 1 (fun p : Mat d × Vec d => p.1 i j) :=
      ((contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ _ i)).comp contDiff_fst
    have hx : ContDiff ℝ 1 (fun p : Mat d × Vec d => p.2 j) :=
      (contDiff_apply ℝ ℝ j).comp contDiff_snd
    exact hA.mul hx

private theorem covSet_compact (L c : ℝ) : IsCompact (CovSet d L c) := by
  have hclosed : IsClosed {A : Mat d | Aᵀ = A ∧ ∀ y : Vec d, c * energy y ≤ quad A y} := by
    have heq : IsClosed {A : Mat d | Aᵀ = A} :=
      isClosed_eq (continuous_id.matrix_transpose) continuous_id
    have hquad (y : Vec d) : Continuous (fun A : Mat d => quad A y) :=
      contDiff_quad.continuous.comp (continuous_id.prodMk continuous_const)
    have hq : IsClosed (⋂ y : Vec d, {A : Mat d | c * energy y ≤ quad A y}) :=
      isClosed_iInter (fun y => isClosed_le continuous_const (hquad y))
    have hequal : {A : Mat d | Aᵀ = A ∧ ∀ y : Vec d, c * energy y ≤ quad A y} =
        {A : Mat d | Aᵀ = A} ∩ ⋂ y : Vec d, {A : Mat d | c * energy y ≤ quad A y} := by
      ext A
      simp
    rw [hequal]
    exact heq.inter hq
  have hequal : CovSet d L c = Metric.closedBall (0 : Mat d) L ∩
      {A : Mat d | Aᵀ = A ∧ ∀ y : Vec d, c * energy y ≤ quad A y} := by
    ext A
    simp [CovSet, Metric.mem_closedBall, dist_zero_right]
  rw [hequal]
  exact (isCompact_closedBall _ _).inter_right hclosed

private theorem covSet_posDef {L c : ℝ} (hc : 0 < c) {A : Mat d}
    (hA : A ∈ CovSet d L c) : A.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · exact (Matrix.conjTranspose_eq_transpose_of_trivial A).trans hA.2.1
  · intro x hx
    have hab := hA.2.2 x
    have hpos := mul_pos hc (energy_pos hx)
    simpa [quad, star_trivial] using hpos.trans_le hab

private theorem contDiff_det_of {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Mat d} (hF : ∀ i j, ContDiff ℝ 1 (fun x => F x i j)) :
    ContDiff ℝ 1 (fun x => (F x).det) := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  apply ContDiff.sum
  intro e _
  exact contDiff_const.mul (contDiff_prod (t := Finset.univ) (fun i _ => hF (e i) i))

private theorem contDiff_det : ContDiff ℝ 1 (fun A : Mat d => A.det) :=
  contDiff_det_of fun i j => (contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ _ i)

private theorem contDiff_adjugate_entry (i j : Fin d) :
    ContDiff ℝ 1 (fun A : Mat d => A.adjugate i j) := by
  simp only [Matrix.adjugate_apply]
  apply contDiff_det_of
  intro k l
  by_cases h : k = j
  · subst k
    simp only [Matrix.updateRow_self]
    exact contDiff_const
  · simp only [Matrix.updateRow_ne h]
    exact (contDiff_apply ℝ ℝ l).comp (contDiff_apply ℝ _ k)

private theorem contDiffAt_inv_matrix {A : Mat d} (hA : A.det ≠ 0) :
    ContDiffAt ℝ 1 (fun B : Mat d => B⁻¹) A := by
  have hinv (i j : Fin d) : ContDiffAt ℝ 1 (fun B : Mat d => B⁻¹ i j) A := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    exact (contDiff_det.contDiffAt.inv hA).mul (contDiff_adjugate_entry i j).contDiffAt
  exact (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => hinv i j)

private noncomputable def prefactor (A : Mat d) : ℝ :=
  ((2 * Real.pi) ^ d * A.det).sqrt⁻¹

private theorem prefactor_smooth {A : Mat d} (hA : A.PosDef) :
    ContDiffAt ℝ 1 (fun B : Mat d => prefactor B) A := by
  have h : 0 < (2 * Real.pi) ^ d * A.det := mul_pos (by positivity) hA.det_pos
  exact (((contDiff_const.mul contDiff_det).contDiffAt.sqrt h.ne').inv
    (Real.sqrt_pos_of_pos h).ne')

private theorem lipschitz_of_smoothOnCompact {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hS : IsCompact S) {g : E → ℝ}
    (hg : ∀ x ∈ S, ContDiffAt ℝ 1 g x) : ∃ K, LipschitzOnWith K g S := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
  intro x hx
  obtain ⟨K, t, ht, hf⟩ := (hg x hx).exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hf⟩

private theorem quad_smul (A : Mat d) (r : ℝ) (z : Vec d) :
    quad A (r • z) = r ^ 2 * quad A z := by
  rw [quad, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, quad]
  simp only [smul_eq_mul]
  ring

/-- Estimate the inverse quadratic forms on the unit sphere, then use homogeneity. -/
private theorem inverse_quad_estimates [Nonempty (Fin d)] {L c : ℝ} (hc : 0 < c)
    (hn : (CovSet d L c).Nonempty) :
    ∃ b k : ℝ, 0 < b ∧ 0 ≤ k ∧
      (∀ A ∈ CovSet d L c, ∀ z : Vec d, b * ‖z‖ ^ 2 ≤ quad A⁻¹ z) ∧
      ∀ A ∈ CovSet d L c, ∀ B ∈ CovSet d L c, ∀ z : Vec d,
        |quad A⁻¹ z - quad B⁻¹ z| ≤ k * ‖A - B‖ * ‖z‖ ^ 2 := by
  let U : Set (Vec d) := Metric.sphere 0 1
  let S := (CovSet d L c) ×ˢ U
  let Q (p : Mat d × Vec d) := quad p.1⁻¹ p.2
  have hS : IsCompact S := (covSet_compact L c).prod (isCompact_sphere _ _)
  have hQ (p) (hp : p ∈ S) : ContDiffAt ℝ 1 Q p := by
    have hi := contDiffAt_inv_matrix (covSet_posDef hc hp.1).det_pos.ne'
    exact contDiff_quad.contDiffAt.comp p
      ((hi.comp p contDiffAt_fst).prodMk contDiffAt_snd)
  have hQpos (p) (hp : p ∈ S) : 0 < Q p := by
    have hp2 : ‖p.2‖ = 1 := by simpa [U, Metric.mem_sphere, dist_zero_right] using hp.2
    have hne : p.2 ≠ 0 := by intro h; simp [h] at hp2
    simpa [Q, quad, star_trivial] using (covSet_posDef hc hp.1).inv.dotProduct_mulVec_pos hne
  have hUn : U.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty (Fin d)›
    refine ⟨Pi.single i 1, ?_⟩
    simp [U, Pi.norm_single]
  obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn (hn.prod hUn)
    (fun q hq => (hQ q hq).continuousAt.continuousWithinAt)
  obtain ⟨k, hk⟩ := lipschitz_of_smoothOnCompact hS hQ
  refine ⟨Q p, k, hQpos p hp, k.2, ?_, ?_⟩
  · intro A hA z
    by_cases hz : z = 0
    · simp [hz, quad, dotProduct]
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let u := ‖z‖⁻¹ • z
    have hu : u ∈ U := by
      simp [U, u, norm_smul, hzpos.ne']
    have hz' : z = ‖z‖ • u := by simp [u, smul_smul, hzpos.ne']
    have h := mul_le_mul_of_nonneg_left (hmin (show (A, u) ∈ S from ⟨hA, hu⟩))
      (sq_nonneg ‖z‖)
    change ‖z‖ ^ 2 * Q p ≤ ‖z‖ ^ 2 * quad A⁻¹ u at h
    rw [hz', quad_smul]
    simpa [← hz', mul_comm] using h
  · intro A hA B hB z
    by_cases hz : z = 0
    · simp [hz, quad, dotProduct]
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let u := ‖z‖⁻¹ • z
    have hu : u ∈ U := by
      simp [U, u, norm_smul, hzpos.ne']
    have hz' : z = ‖z‖ • u := by simp [u, smul_smul, hzpos.ne']
    have h := hk.dist_le_mul (A, u) (show (A, u) ∈ S from ⟨hA, hu⟩)
      (B, u) (show (B, u) ∈ S from ⟨hB, hu⟩)
    rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm] at h
    change |quad A⁻¹ u - quad B⁻¹ u| ≤ (k : ℝ) * ‖A - B‖ at h
    have hA' : quad A⁻¹ z = ‖z‖ ^ 2 * quad A⁻¹ u := by
      conv_lhs => rw [hz']
      exact quad_smul A⁻¹ ‖z‖ u
    have hB' : quad B⁻¹ z = ‖z‖ ^ 2 * quad B⁻¹ u := by
      conv_lhs => rw [hz']
      exact quad_smul B⁻¹ ‖z‖ u
    rw [hA', hB', ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    simpa only [mul_comm (‖z‖ ^ 2)] using mul_le_mul_of_nonneg_left h (sq_nonneg ‖z‖)

private theorem abs_exp_sub_le {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a - b| := by
  have h : LipschitzOnWith 1 Real.exp (Iic 0) := by
    apply Convex.lipschitzOnWith_of_nnnorm_deriv_le (𝕜 := ℝ)
      (fun x _ => Real.differentiable_exp x) _ (convex_Iic 0)
    intro x hx
    rw [← NNReal.coe_le_coe]
    simpa [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)] using Real.exp_le_one_iff.mpr hx
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using h.dist_le_mul a ha b hb

private theorem exp_tail (c : ℝ) {r : ℝ} (hc : 0 < c) :
    Real.exp (-2 * c * r) * r ≤ (1 / c) * Real.exp (-c * r) := by
  have hu : c * r ≤ Real.exp (c * r) := by linarith [Real.add_one_le_exp (c * r)]
  have hh := mul_le_mul_of_nonneg_right hu (Real.exp_nonneg (-c * r))
  rw [← Real.exp_add, show c * r + -c * r = 0 by ring, Real.exp_zero] at hh
  have hcr : Real.exp (-c * r) * r ≤ 1 / c := by
    apply (le_div_iff₀ hc).2
    nlinarith only [hh]
  rw [show -2 * c * r = -c * r + -c * r by ring, Real.exp_add]
  calc
    Real.exp (-c * r) * Real.exp (-c * r) * r =
        (Real.exp (-c * r) * r) * Real.exp (-c * r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcr (Real.exp_nonneg _)

private theorem weighted_exp_diff {b p q r D : ℝ} (hb : 0 < b)
    (hp : b * r ≤ p) (hq : b * r ≤ q) (hD : 0 ≤ D)
    (hpq : |p - q| ≤ D * r) :
    |Real.exp (-p / 2) - Real.exp (-q / 2)| ≤ (2 / b * D) * Real.exp (-(b / 4) * r) := by
  have he := abs_exp_sub_le (a := -p / 2 + b * r / 2) (b := -q / 2 + b * r / 2)
    (by linarith) (by linarith)
  have hrw (s : ℝ) : Real.exp (-s / 2) =
      Real.exp (-(b * r) / 2) * Real.exp (-s / 2 + b * r / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hrw p, hrw q, ← mul_sub, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  rw [show -p / 2 + b * r / 2 - (-q / 2 + b * r / 2) = -(p - q) / 2 by ring,
    abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at he
  calc
    _ ≤ Real.exp (-(b * r) / 2) * (|p - q| / 2) :=
      mul_le_mul_of_nonneg_left he (Real.exp_nonneg _)
    _ ≤ Real.exp (-(b * r) / 2) * (D * r / 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpq (by norm_num)) (Real.exp_nonneg _)
    _ = (D / 2) * (Real.exp (-2 * (b / 4) * r) * r) := by
      rw [show -(b * r) / 2 = -2 * (b / 4) * r by ring]
      ring
    _ ≤ (D / 2) * ((1 / (b / 4)) * Real.exp (-(b / 4) * r)) :=
      mul_le_mul_of_nonneg_left (exp_tail (b / 4) (by positivity)) (by positivity)
    _ = _ := by ring

private theorem energy_le (z : Vec d) : energy z ≤ (d : ℝ) * ‖z‖ ^ 2 := by
  unfold energy
  calc
    ∑ i : Fin d, (z i) ^ 2 ≤ ∑ _i : Fin d, ‖z‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 (norm_le_pi_norm z i)
    _ = _ := by simp

private theorem tail_integrable (hd : 0 < d) {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : Vec d => Real.exp (-b * ‖z‖ ^ 2)) := by
  let c := b / (d : ℝ)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hc : 0 < c := div_pos hb hd'
  have hprod : Integrable (fun z : Vec d => ∏ i, Real.exp (-c * (z i) ^ 2)) :=
    Integrable.fintype_prod (μ := fun _ : Fin d => volume)
      (fun _ => integrable_exp_neg_mul_sq hc)
  refine hprod.mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  simp only [← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left (energy_le z) hc.le
  have heq : c * ((d : ℝ) * ‖z‖ ^ 2) = b * ‖z‖ ^ 2 := by
    dsimp [c]
    field_simp
  rw [heq] at h
  simpa only [neg_mul, energy] using neg_le_neg h

/-- A single integrable Gaussian envelope bounds the kernels and their covariance differences. -/
private theorem gaussian_estimates (hd : 0 < d) {L c : ℝ} (hc : 0 < c)
    (hn : (CovSet d L c).Nonempty) :
    ∃ E : Vec d → ℝ, ∃ B D : ℝ, Integrable E ∧ (∀ z, 0 ≤ E z) ∧ 0 ≤ B ∧ 0 ≤ D ∧
      (∀ A ∈ CovSet d L c, ∀ z, |gaussian A z| ≤ B * E z) ∧
      ∀ A ∈ CovSet d L c, ∀ A' ∈ CovSet d L c, ∀ z,
        |gaussian A z - gaussian A' z| ≤ D * ‖A - A'‖ * E z := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨b, k, hb, hk, hq, hqd⟩ := inverse_quad_estimates hc hn
  have hK : IsCompact (CovSet d L c) := covSet_compact _ _
  have hs (A) (hA : A ∈ CovSet d L c) : ContDiffAt ℝ 1 prefactor A :=
    prefactor_smooth (covSet_posDef hc hA)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (fun A hA => (hs A hA).continuousAt.continuousWithinAt)
  obtain ⟨K, hL⟩ := lipschitz_of_smoothOnCompact hK hs
  obtain ⟨A₀, hA₀⟩ := hn
  have hB0 := (norm_nonneg (prefactor A₀)).trans (hB A₀ hA₀)
  let E (z : Vec d) := Real.exp (-(b / 4) * ‖z‖ ^ 2)
  refine ⟨E, B, K + B * (2 / b * k), tail_integrable hd (by positivity),
    fun z => Real.exp_nonneg _, hB0, by positivity, ?_, ?_⟩
  · intro A hA z
    have he : Real.exp (-quad A⁻¹ z / 2) ≤ E z := by
      apply Real.exp_le_exp.mpr
      nlinarith [hq A hA z, mul_nonneg hb.le (sq_nonneg ‖z‖)]
    change |prefactor A * Real.exp (-quad A⁻¹ z / 2)| ≤ _
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hB A hA) he (Real.exp_nonneg _) hB0
  · intro A hA A' hA' z
    let e := Real.exp (-quad A⁻¹ z / 2)
    let e' := Real.exp (-quad A'⁻¹ z / 2)
    have he : e ≤ E z := by
      apply Real.exp_le_exp.mpr
      nlinarith [hq A hA z, mul_nonneg hb.le (sq_nonneg ‖z‖)]
    have hexp : |e - e'| ≤ (2 / b * (k * ‖A - A'‖)) * E z :=
      weighted_exp_diff hb (hq A hA z) (hq A' hA' z)
        (mul_nonneg hk (norm_nonneg _)) (hqd A hA A' hA' z)
    have hP := hL.dist_le_mul A hA A' hA'
    rw [Real.dist_eq, dist_eq_norm] at hP
    change |prefactor A * e - prefactor A' * e'| ≤ _
    rw [show prefactor A * e - prefactor A' * e' =
      (prefactor A - prefactor A') * e + prefactor A' * (e - e') by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ ((K : ℝ) * ‖A - A'‖) * E z +
          B * ((2 / b * (k * ‖A - A'‖)) * E z) :=
        add_le_add (mul_le_mul hP he (Real.exp_nonneg _) (by positivity))
          (mul_le_mul (hB A' hA') hexp (abs_nonneg _) hB0)
      _ = _ := by ring

private theorem measurable_average_entry
    (σ : ℝ × Vec d → Matrix (Fin d) (Fin m) ℝ)
    (hσ : ∀ i j, Measurable (fun p => σ p i j)) {t : ℝ} (ht : 0 ≤ t) (i j : Fin d) :
    Measurable (fun x => averageCov σ t x i j) := by
  let a (p : ℝ × Vec d) := (σ p * (σ p)ᵀ) i j
  have ha : Measurable a := by
    simp only [a, Matrix.mul_apply, Matrix.transpose_apply]
    fun_prop
  simp only [averageCov, intervalIntegral.integral_of_le ht]
  exact measurable_const.mul (ha.stronglyMeasurable.integral_prod_left'
    (μ := volume.restrict (Ioc 0 t))).measurable

private theorem measurable_gaussian {X : Type} [MeasurableSpace X]
    (A : X → Mat d) (z : X → Vec d) (hA : ∀ i j, Measurable (fun x => A x i j))
    (hz : Measurable z) : Measurable (fun x => gaussian (A x) (z x)) := by
  have hAm : Measurable (fun x => (show Fin d → Fin d → ℝ from A x)) :=
    measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (hA i))
  have hd : Measurable (fun x => (A x).det) :=
    (show Continuous (fun B : Fin d → Fin d → ℝ => (show Mat d from B).det) from
      continuous_id.matrix_det).measurable.comp hAm
  have hadj (i j : Fin d) : Measurable (fun x => (A x).adjugate i j) :=
    (show Continuous (fun B : Fin d → Fin d → ℝ => (show Mat d from B).adjugate i j) from
      continuous_id.matrix_adjugate.matrix_elem _ _).measurable.comp hAm
  have hinv (i j : Fin d) : Measurable (fun x => (A x)⁻¹ i j) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    exact hd.inv.mul (hadj i j)
  have hze (i : Fin d) : Measurable (fun x => z x i) := (measurable_pi_apply i).comp hz
  have hp : Measurable (fun x => ((2 * Real.pi) ^ d * (A x).det).sqrt⁻¹) :=
    (measurable_const.mul hd).sqrt.inv
  have hq : Measurable (fun x => quad (A x)⁻¹ (z x)) := by
    unfold quad dotProduct Matrix.mulVec
    exact Finset.measurable_sum _ (fun i _ => (hze i).mul
      (Finset.measurable_sum _ (fun j _ => (hinv i j).mul (hze j))))
  exact hp.mul (hq.neg.div_const 2).exp

private theorem uniform_density_bound (d m : ℕ) (hd : 0 < d)
    {T α β : ℝ} (hT : 0 < T) (hαβ : α < β)
    (σ : ℝ × Vec d → Matrix (Fin d) (Fin m) ℝ)
    (hσ : ∀ i j, Measurable (fun p => σ p i j))
    (C : ℝ) (hC : 0 < C)
    (hell : ∀ s ∈ Icc 0 T, ∀ x y : Vec d,
      C⁻¹ * energy y ≤ quad (σ (s, x) * (σ (s, x))ᵀ) y ∧
      quad (σ (s, x) * (σ (s, x))ᵀ) y ≤ C * energy y)
    (hspace : ∀ s ∈ Icc 0 T, ∀ x y,
      ‖σ (s, x) - σ (s, y)‖ ≤ C * lengthE (x - y) ^ β)
    (f : Vec d → ℝ) (hf : Measurable f) (M H : ℝ) (hM : ∀ x, |f x| ≤ M)
    (hH : ∀ x y, |f x - f y| ≤ H * lengthE (x - y) ^ α) :
    ∃ K : ℝ, ∀ t ∈ Icc 0 T, ∀ x y : Vec d,
      0 < lengthE (x - y) → lengthE (x - y) ≤ 1 →
      |density σ f t x - density σ f t y| ≤ K * lengthE (x - y) ^ α := by
  let L := (m : ℝ) * (2 * Real.sqrt C * C)
  let S := CovSet d ((m : ℝ) * C) C⁻¹
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0)
  have hSn : S.Nonempty := ⟨averageCov σ T 0,
    (covariance_estimates σ hσ hC hT le_rfl hell hspace).1 0⟩
  obtain ⟨E, B, D, hE, he0, hB, hD, hGauss, hGaussDiff⟩ :=
    gaussian_estimates hd (inv_pos.mpr hC) hSn
  let K₁ := H * B + M * D * L
  refine ⟨max H (K₁ * ∫ z, E z), ?_⟩
  intro t ht x y hxy hxy'
  let r := lengthE (x - y) ^ α
  have hr : 0 ≤ r := (Real.rpow_pos_of_pos hxy α).le
  by_cases ht0 : t = 0
  · simp only [ht0, density]
    exact (hH x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr)
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  obtain ⟨hCov, hCovDiff⟩ := covariance_estimates σ hσ hC htpos ht.2 hell hspace
  -- Use the same displacement at both evaluation points.
  let w (x z : Vec d) := x - Real.sqrt t • z
  let g (x z : Vec d) := f (w x z) * gaussian (averageCov σ t (w x z)) z
  have hg (u : Vec d) : Integrable (g u) := by
    have hw : Measurable (w u) := by dsimp [w]; fun_prop
    have hG := measurable_gaussian (fun z => averageCov σ t (w u z)) id
      (fun i j => (measurable_average_entry σ hσ ht.1 i j).comp hw) measurable_id
    refine (hE.const_mul (M * B)).mono' ((hf.comp hw).mul hG).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    simp only [g, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hM _) (hGauss _ (hCov _) z) (abs_nonneg _) hM0).trans_eq (by ring)
  have hdiff (z : Vec d) : |g x z - g y z| ≤ (K₁ * r) * E z := by
    let u := w x z
    let v := w y z
    let a := gaussian (averageCov σ t u) z
    let b := gaussian (averageCov σ t v) z
    have huv : u - v = x - y := sub_sub_sub_cancel_right _ _ _
    have hfuv : |f u - f v| ≤ H * r := by simpa only [huv] using hH u v
    have hAuv : ‖averageCov σ t u - averageCov σ t v‖ ≤ L * r := by
      apply (hCovDiff u v).trans
      rw [huv]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hxy hxy' hαβ.le) hL
    have hab : |a - b| ≤ D * (L * r) * E z :=
      (hGaussDiff _ (hCov u) _ (hCov v) z).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAuv hD) (he0 z))
    change |f u * a - f v * b| ≤ _
    rw [show f u * a - f v * b = (f u - f v) * a + f v * (a - b) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (H * r) * (B * E z) + M * (D * (L * r) * E z) :=
        add_le_add (mul_le_mul hfuv (hGauss _ (hCov u) z)
          (abs_nonneg _) ((abs_nonneg _).trans hfuv))
          (mul_le_mul (hM _) hab (abs_nonneg _) hM0)
      _ = _ := by dsimp [K₁]; ring
  simp only [density, ht0, if_false]
  change |(∫ z, g x z) - (∫ z, g y z)| ≤ _
  rw [← integral_sub (hg x) (hg y)]
  calc
    _ ≤ ∫ z, (K₁ * r) * E z := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le (f := fun z => g x z - g y z)
        (hE.const_mul (K₁ * r)) (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hdiff z)
    _ = (K₁ * ∫ z, E z) * r := by rw [integral_const_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hr

end OMA.P_mo_472595

theorem OMA.solution : type_of% @OMA.S_mo_472595.main := by
  intro d m hd hm T α β hT hα hαβ hβ σ hσ C hC hell hspace f hf hfint hfnonneg hfmass M H hM hH
  exact OMA.P_mo_472595.uniform_density_bound d m hd hT hαβ σ hσ C hC hell hspace f hf M H hM hH
