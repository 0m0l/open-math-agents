import OMAStatements.S_mo_306296

namespace OMA_mo_306296

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators InnerProductSpace Matrix MatrixOrder

private lemma cfc_sqrt_diagonal {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    CFC.sqrt (Matrix.diagonal d) = Matrix.diagonal (fun i => Real.sqrt (d i)) := by
  have hS : (Matrix.diagonal d).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i => (hd i).le
  have hR : (Matrix.diagonal (fun i => Real.sqrt (d i))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i => Real.sqrt_nonneg _
  have hmul : Matrix.diagonal (fun i => Real.sqrt (d i)) *
      Matrix.diagonal (fun i => Real.sqrt (d i)) = Matrix.diagonal d := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hd i).le
  exact (CFC.sqrt_eq_iff (Matrix.diagonal d) (Matrix.diagonal (fun i => Real.sqrt (d i)))
    (ha := hS.nonneg) (hb := hR.nonneg)).mpr hmul

private lemma norm_inv_smul_sub_lt_iff {n : ℕ} {x q : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hq : ‖q‖ = 1) {b : ℝ} (hb : 0 < b) (hb2 : b < Real.sqrt 2) :
    ‖‖x‖⁻¹ • x - q‖ < b ↔
      0 < inner ℝ x q ∧ (1 - b ^ 2 / 2) ^ 2 * ‖x‖ ^ 2 < (inner ℝ x q) ^ 2 := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm_u : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
  have hsq : ‖‖x‖⁻¹ • x - q‖ ^ 2 = 2 - 2 * (inner ℝ x q / ‖x‖) := by
    rw [norm_sub_sq_real, hnorm_u, hq, inner_smul_left]
    simp only [conj_trivial]
    ring
  have hc_pos : 0 < 1 - b ^ 2 / 2 := by
    have hb_sq : b ^ 2 < 2 := by
      have h1 : b ^ 2 < (Real.sqrt 2) ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) hb2
      rw [Real.sq_sqrt zero_le_two] at h1
      exact h1
    linarith
  constructor
  · intro hlt
    have hlt2 : ‖‖x‖⁻¹ • x - q‖ ^ 2 < b ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (‖x‖⁻¹ • x - q)]) hlt
    rw [hsq] at hlt2
    have hdiv : 1 - b ^ 2 / 2 < inner ℝ x q / ‖x‖ := by linarith
    have hmul : (1 - b ^ 2 / 2) * ‖x‖ < inner ℝ x q := (lt_div_iff₀ hxn).mp hdiv
    have hpos : 0 < inner ℝ x q := lt_trans (mul_pos hc_pos hxn) hmul
    refine ⟨hpos, ?_⟩
    have hsq2 : ((1 - b ^ 2 / 2) * ‖x‖) ^ 2 < (inner ℝ x q) ^ 2 :=
      sq_lt_sq' (by linarith [mul_pos hc_pos hxn]) hmul
    simpa [mul_pow] using hsq2
  · rintro ⟨hpos, hsq2⟩
    have hmul : (1 - b ^ 2 / 2) * ‖x‖ < inner ℝ x q := by
      have h1 : ((1 - b ^ 2 / 2) * ‖x‖) ^ 2 < (inner ℝ x q) ^ 2 := by
        simpa [mul_pow] using hsq2
      nlinarith [mul_pos hc_pos hxn]
    have hdiv : 1 - b ^ 2 / 2 < inner ℝ x q / ‖x‖ := (lt_div_iff₀ hxn).mpr hmul
    have hlt2 : ‖‖x‖⁻¹ • x - q‖ ^ 2 < b ^ 2 := by
      rw [hsq]
      linarith
    nlinarith [norm_nonneg (‖x‖⁻¹ • x - q)]

private lemma doubleCone_eq_union {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (hq : ‖q‖ = 1)
    {b : ℝ} (hb : 0 < b) (hb2 : b < Real.sqrt 2) :
    {x : EuclideanSpace ℝ (Fin n) | (1 - b ^ 2 / 2) ^ 2 * ‖x‖ ^ 2 < (inner ℝ x q) ^ 2} =
      {x | x ≠ 0 ∧ ‖‖x‖⁻¹ • x - q‖ < b} ∪
        ((fun x => -x) ⁻¹' {x | x ≠ 0 ∧ ‖‖x‖⁻¹ • x - q‖ < b}) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage]
  constructor
  · intro h
    have hx : x ≠ 0 := by
      intro h0
      rw [h0] at h
      simp at h
    rcases lt_trichotomy (inner ℝ x q) 0 with hneg | hzero | hpos
    · right
      refine ⟨neg_ne_zero.mpr hx, ?_⟩
      rw [norm_inv_smul_sub_lt_iff (neg_ne_zero.mpr hx) hq hb hb2]
      simp only [inner_neg_left, norm_neg, neg_sq]
      exact ⟨by linarith, h⟩
    · rw [hzero, zero_pow two_ne_zero] at h
      have hnn : 0 ≤ (1 - b ^ 2 / 2) ^ 2 * ‖x‖ ^ 2 := by positivity
      linarith
    · left
      refine ⟨hx, ?_⟩
      exact (norm_inv_smul_sub_lt_iff hx hq hb hb2).mpr ⟨hpos, h⟩
  · rintro (⟨hx, hlt⟩ | ⟨hx, hlt⟩)
    · exact ((norm_inv_smul_sub_lt_iff hx hq hb hb2).mp hlt).2
    · have h := ((norm_inv_smul_sub_lt_iff hx hq hb hb2).mp hlt).2
      simpa [inner_neg_left, norm_neg, neg_sq] using h

private lemma cap_disjoint_neg {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (hq : ‖q‖ = 1)
    {b : ℝ} (hb : 0 < b) (hb2 : b < Real.sqrt 2) :
    Disjoint {x : EuclideanSpace ℝ (Fin n) | x ≠ 0 ∧ ‖‖x‖⁻¹ • x - q‖ < b}
      ((fun x => -x) ⁻¹' {x : EuclideanSpace ℝ (Fin n) | x ≠ 0 ∧ ‖‖x‖⁻¹ • x - q‖ < b}) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have h1 := ((norm_inv_smul_sub_lt_iff hx1.1 hq hb hb2).mp hx1.2).1
  have h2 := ((norm_inv_smul_sub_lt_iff hx2.1 hq hb hb2).mp hx2.2).1
  rw [inner_neg_left] at h2
  linarith

private lemma measurableSet_cap {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin n) | x ≠ 0 ∧ ‖‖x‖⁻¹ • x - q‖ < b} := by
  have h1 : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | x ≠ 0} :=
    (isClosed_singleton (x := (0 : EuclideanSpace ℝ (Fin n)))).isOpen_compl.measurableSet
  have h2 : Measurable (fun x : EuclideanSpace ℝ (Fin n) => ‖‖x‖⁻¹ • x - q‖) := by
    fun_prop
  exact h1.inter (measurableSet_lt h2 measurable_const)

private lemma multivariateGaussian_zero_neg {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    (multivariateGaussian 0 S).map (fun x => -x) = multivariateGaussian 0 S := by
  unfold multivariateGaussian
  have hneg : (stdGaussian (EuclideanSpace ℝ (Fin n))).map
      (LinearIsometryEquiv.neg ℝ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) =
      stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    stdGaussian_map (LinearIsometryEquiv.neg ℝ)
  have hcomp : (fun x : EuclideanSpace ℝ (Fin n) => -x) ∘
      (fun x => (0 : EuclideanSpace ℝ (Fin n)) + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x) =
      (fun x => (0 : EuclideanSpace ℝ (Fin n)) + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x) ∘
      (fun x => -x) := by
    funext x
    simp
  rw [Measure.map_map (by fun_prop) (by fun_prop), hcomp,
    ← Measure.map_map (by fun_prop) (by fun_prop)]
  have hneg' : (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun x => -x) =
      stdGaussian (EuclideanSpace ℝ (Fin n)) := hneg
  rw [hneg']

private lemma cap_measure_double {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (hq : ‖q‖ = 1) {b : ℝ} (hb : 0 < b) (hb2 : b < Real.sqrt 2) :
    multivariateGaussian 0 S
      {x | (1 - b ^ 2 / 2) ^ 2 * ‖x‖ ^ 2 < (inner ℝ x q) ^ 2} =
      2 * multivariateGaussian 0 S {x | x ≠ 0 ∧ ‖‖x‖⁻¹ • x - q‖ < b} := by
  set C := {x : EuclideanSpace ℝ (Fin n) | x ≠ 0 ∧ ‖‖x‖⁻¹ • x - q‖ < b}
  have hmeas : MeasurableSet C := measurableSet_cap q b
  have hmeas_neg : MeasurableSet ((fun x => -x) ⁻¹' C) := hmeas.preimage measurable_neg
  rw [doubleCone_eq_union q hq hb hb2,
    measure_union (cap_disjoint_neg q hq hb hb2) hmeas_neg]
  have hsymm : multivariateGaussian 0 S ((fun x => -x) ⁻¹' C) = multivariateGaussian 0 S C := by
    have hmap := multivariateGaussian_zero_neg S
    have h1 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) => μ C) hmap
    rw [Measure.map_apply measurable_neg hmeas] at h1
    exact h1
  rw [hsymm, two_mul]

private lemma quadForm_eq_eigen {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (σ : Equiv.Perm (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n, z i * M i j * z j) =
      ∑ k : Fin n, hM.eigenvalues (σ k) *
        ((hM.eigenvectorBasis.reindex σ.symm).repr z k) ^ 2 := by
  set B := hM.eigenvectorBasis.reindex σ.symm
  have hMz : Matrix.toEuclideanCLM (𝕜 := ℝ) M z =
      ∑ k : Fin n, (hM.eigenvalues (σ k) * B.repr z k) • B k := by
    have hz : z = ∑ k : Fin n, B.repr z k • B k := (B.sum_repr z).symm
    conv_lhs => rw [hz]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
    have heig : Matrix.toEuclideanCLM (𝕜 := ℝ) M (B k) = hM.eigenvalues (σ k) • B k := by
      have h1 : B k = hM.eigenvectorBasis (σ k) := by
        simp [B]
      rw [h1]
      apply PiLp.ext
      intro i
      change (M *ᵥ WithLp.ofLp (hM.eigenvectorBasis (σ k))) i =
        hM.eigenvalues (σ k) * (hM.eigenvectorBasis (σ k)) i
      have hmv := Matrix.IsHermitian.mulVec_eigenvectorBasis hM (σ k)
      exact congrFun hmv i
    rw [heig, smul_smul, mul_comm]
  have hinner_lhs : inner ℝ z (Matrix.toEuclideanCLM (𝕜 := ℝ) M z) =
      ∑ i : Fin n, ∑ j : Fin n, z i * M i j * z j := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (M *ᵥ WithLp.ofLp z) i * z i = ∑ j : Fin n, z i * M i j * z j
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hinner_rhs : inner ℝ z (Matrix.toEuclideanCLM (𝕜 := ℝ) M z) =
      ∑ k : Fin n, hM.eigenvalues (σ k) * (B.repr z k) ^ 2 := by
    rw [hMz, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_right]
    have hrep : inner ℝ z (B k) = B.repr z k := by
      rw [real_inner_comm]
      exact (B.repr_apply_apply z k).symm
    rw [hrep]
    ring
  exact hinner_lhs.symm.trans hinner_rhs

private lemma eigenvalue_bound_top {n : ℕ} (d : Fin (n + 1) → ℝ) (hd_anti : Antitone d)
    (hd_pos : ∀ i, 0 < d i) (q : EuclideanSpace ℝ (Fin (n + 1))) (hq : ‖q‖ = 1)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (v : EuclideanSpace ℝ (Fin (n + 1))) (hv : ‖v‖ = 1) :
    (∑ i : Fin (n + 1), v i * (Real.sqrt (d i) * q i)) ^ 2 -
      c ^ 2 * ∑ i : Fin (n + 1), d i * (v i) ^ 2 ≤ (1 - c ^ 2) * d 0 := by
  have hcs : (∑ i : Fin (n + 1), v i * (Real.sqrt (d i) * q i)) ^ 2 ≤
      (∑ i : Fin (n + 1), d i * (v i) ^ 2) * (∑ i : Fin (n + 1), (q i) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (n + 1)))
      (fun i => Real.sqrt (d i) * v i) (fun i => q i)
    have hlhs : ∑ i : Fin (n + 1), (Real.sqrt (d i) * v i) * q i =
        ∑ i : Fin (n + 1), v i * (Real.sqrt (d i) * q i) :=
      Finset.sum_congr rfl fun i _ => by ring
    have hrhs : ∑ i : Fin (n + 1), (Real.sqrt (d i) * v i) ^ 2 =
        ∑ i : Fin (n + 1), d i * (v i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hd_pos i).le]
    rw [hlhs, hrhs] at h
    exact h
  have hq_sq : ∑ i : Fin (n + 1), (q i) ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq q
    rw [hq] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1.symm
  have hv_sq : ∑ i : Fin (n + 1), (v i) ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq v
    rw [hv] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1.symm
  rw [hq_sq, mul_one] at hcs
  have hd_le : ∑ i : Fin (n + 1), d i * (v i) ^ 2 ≤ d 0 := by
    calc
      ∑ i : Fin (n + 1), d i * (v i) ^ 2
          ≤ ∑ i : Fin (n + 1), d 0 * (v i) ^ 2 :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (hd_anti (Fin.zero_le i)) (sq_nonneg _)
      _ = d 0 * ∑ i : Fin (n + 1), (v i) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = d 0 := by rw [hv_sq, mul_one]
  have h1mc : 0 ≤ 1 - c ^ 2 := by nlinarith
  nlinarith

private lemma finrank_span_orthonormal_filter {n : ℕ}
    (B : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (S : Finset (Fin n)) :
    Module.finrank ℝ (Submodule.span ℝ (B '' (S : Set (Fin n)))) = S.card := by
  have hli : LinearIndependent ℝ (fun i : S => B i.1) :=
    B.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
  have hrange : Set.range (fun i : S => B i.1) = B '' (S : Set (Fin n)) := by
    ext x
    simp
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe]

private theorem main_proof : type_of% @OMA.S_mo_306296.main := by
  intro n d hd_anti hd_pos q hq b hb hb2
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let c : ℝ := 1 - b ^ 2 / 2
  have hc0 : 0 < c := by
    have h1 : b ^ 2 < 2 := by
      have h2 : b ^ 2 < (Real.sqrt 2) ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) hb2
      rw [Real.sq_sqrt zero_le_two] at h2
      exact h2
    dsimp only [c]; linarith
  have hc1 : c < 1 := by dsimp only [c]; nlinarith
  -- Step 1: reduce to double-cone comparison (factor of 2)
  have hgoal_double :
      multivariateGaussian 0 (Matrix.diagonal d)
        {x : E | c ^ 2 * ‖x‖ ^ 2 < (inner ℝ x q) ^ 2} ≤
      multivariateGaussian 0 (Matrix.diagonal d)
        {x : E | c ^ 2 * ‖x‖ ^ 2 < (inner ℝ x (EuclideanSpace.single 0 1)) ^ 2} →
      multivariateGaussian 0 (Matrix.diagonal d)
        {x : E | x ≠ 0 ∧ ‖‖x‖⁻¹ • x - q‖ < b} ≤
      multivariateGaussian 0 (Matrix.diagonal d)
        {x : E | x ≠ 0 ∧ ‖‖x‖⁻¹ • x - EuclideanSpace.single 0 1‖ < b} := by
    intro hle
    have hq_dbl := cap_measure_double (Matrix.diagonal d) q hq hb hb2
    have he0_norm : ‖(EuclideanSpace.single 0 (1 : ℝ) : E)‖ = 1 := by simp
    have he0_dbl := cap_measure_double (Matrix.diagonal d) (EuclideanSpace.single 0 1)
      he0_norm hb hb2
    rw [hq_dbl, he0_dbl] at hle
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp hle
  change multivariateGaussian 0 (Matrix.diagonal d)
      {x : E | x ≠ 0 ∧ ‖‖x‖⁻¹ • x - q‖ < b} ≤
    multivariateGaussian 0 (Matrix.diagonal d)
      {x : E | x ≠ 0 ∧ ‖‖x‖⁻¹ • x - EuclideanSpace.single 0 1‖ < b}
  apply hgoal_double
  -- Step 2: pull back along D^{1/2} to stdGaussian
  set Dsqrt : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.diagonal (fun i => Real.sqrt (d i))
  set L : E →L[ℝ] E := Matrix.toEuclideanCLM (𝕜 := ℝ) Dsqrt
  have hgauss_eq : multivariateGaussian 0 (Matrix.diagonal d) = (stdGaussian E).map L := by
    unfold multivariateGaussian
    rw [cfc_sqrt_diagonal d hd_pos]
    congr 1
    funext x
    simp [L, Dsqrt]
  -- Define the symmetric matrix M for q
  set u : E := L q
  have hu_apply : ∀ i : Fin (n + 1), u i = Real.sqrt (d i) * q i := by
    intro i
    change (Dsqrt *ᵥ WithLp.ofLp q) i = Real.sqrt (d i) * q i
    simp [Dsqrt, Matrix.mulVec_diagonal]
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j => u i * u j - c ^ 2 * (if i = j then d i else 0)
  have hM_herm : M.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, M, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; ring
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
      ring
  have hquad_M : ∀ z : E,
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), z i * M i j * z j) =
        (inner ℝ (L z) q) ^ 2 - c ^ 2 * ‖L z‖ ^ 2 := by
    intro z
    have hLz : ∀ i : Fin (n + 1), (L z) i = Real.sqrt (d i) * z i := by
      intro i
      change (Dsqrt *ᵥ WithLp.ofLp z) i = Real.sqrt (d i) * z i
      simp [Dsqrt, Matrix.mulVec_diagonal]
    have hinner : inner ℝ (L z) q = ∑ i : Fin (n + 1), z i * u i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [RCLike.inner_apply, conj_trivial, hLz, hu_apply]
      ring
    have hnorm : ‖L z‖ ^ 2 = ∑ i : Fin (n + 1), d i * (z i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs, hLz, mul_pow, Real.sq_sqrt (hd_pos i).le]
    rw [hinner, hnorm]
    have h1 : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), z i * M i j * z j) =
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (z i * u i) * (z j * u j)) -
        c ^ 2 * (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          z i * (if i = j then d i else 0) * z j) := by
      simp only [M, Matrix.of_apply, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    have hsq : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (z i * u i) * (z j * u j)) =
        (∑ i : Fin (n + 1), z i * u i) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hdiag : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        z i * (if i = j then d i else 0) * z j) = ∑ i : Fin (n + 1), d i * (z i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hji
        simp [Ne.symm hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsq, hdiag]
  -- Sort eigenvalues of M in decreasing (antitone) order
  let σ : Equiv.Perm (Fin (n + 1)) :=
    Tuple.sort (fun i : Fin (n + 1) => OrderDual.toDual (hM_herm.eigenvalues i))
  set μ : Fin (n + 1) → ℝ := fun k => hM_herm.eigenvalues (σ k)
  have hμ_anti : Antitone μ := fun i j hij =>
    Tuple.monotone_sort (fun k : Fin (n + 1) => OrderDual.toDual (hM_herm.eigenvalues k)) hij
  set B : OrthonormalBasis (Fin (n + 1)) ℝ E := hM_herm.eigenvectorBasis.reindex σ.symm
  -- Target eigenvalues μ₀ of M_{e_0} in decreasing order
  let τ : Equiv.Perm (Fin (n + 1)) :=
    { toFun := fun k => if h : k.val = 0 then 0 else ⟨n + 1 - k.val, by omega⟩
      invFun := fun k => if h : k.val = 0 then 0 else ⟨n + 1 - k.val, by omega⟩
      left_inv := fun k => by
        by_cases hk : k.val = 0
        · simp [hk, Fin.ext_iff]
        · have hne : n + 1 - k.val ≠ 0 := by omega
          simp only [hk, ↓reduceDIte, hne]
          ext; dsimp only; omega
      right_inv := fun k => by
        by_cases hk : k.val = 0
        · simp [hk, Fin.ext_iff]
        · have hne : n + 1 - k.val ≠ 0 := by omega
          simp only [hk, ↓reduceDIte, hne]
          ext; dsimp only; omega }
  let μ₀ : Fin (n + 1) → ℝ :=
    fun k => if k.val = 0 then (1 - c ^ 2) * d 0 else -(c ^ 2) * d (τ k)
  -- Key eigenvalue inequality: μ k ≤ μ₀ k for all k
  have hμ_le : ∀ k : Fin (n + 1), μ k ≤ μ₀ k := by
    intro k
    by_cases hk0 : k.val = 0
    · have hk_eq : k = 0 := Fin.ext hk0
      subst hk_eq
      simp only [μ₀, Fin.val_zero, ↓reduceIte]
      set v := B 0
      have hv_norm : ‖v‖ = 1 := B.orthonormal.1 0
      have hqv : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), v i * M i j * v j) = μ 0 := by
        rw [quadForm_eq_eigen hM_herm σ v]
        rw [Finset.sum_eq_single 0]
        · have hrep : B.repr v 0 = 1 := by
            simp [v, B.repr_self]
          rw [hrep]; ring
        · intro j _ hj0
          have hrep : B.repr v j = 0 := by
            simp [v, B.repr_self, hj0]
          rw [hrep]; ring
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      rw [← hqv, hquad_M v]
      have hLz : ∀ i : Fin (n + 1), (L v) i = Real.sqrt (d i) * v i := by
        intro i
        change (Dsqrt *ᵥ WithLp.ofLp v) i = Real.sqrt (d i) * v i
        simp [Dsqrt, Matrix.mulVec_diagonal]
      have hinner : inner ℝ (L v) q = ∑ i : Fin (n + 1), v i * (Real.sqrt (d i) * q i) := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [RCLike.inner_apply, conj_trivial, hLz]
        ring
      have hnorm : ‖L v‖ ^ 2 = ∑ i : Fin (n + 1), d i * (v i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.norm_eq_abs, sq_abs, hLz, mul_pow, Real.sq_sqrt (hd_pos i).le]
      rw [hinner, hnorm]
      exact eigenvalue_bound_top d hd_anti hd_pos q hq hc0 hc1 v hv_norm
    · simp only [μ₀, hk0, ↓reduceIte]
      set r : ℕ := n + 1 - k.val
      have hr_le : r ≤ n := by omega
      have hτk : τ k = ⟨r, by omega⟩ := by
        have hk_ne : k ≠ 0 := fun h => hk0 (congrArg Fin.val h)
        simp [τ, hk_ne, r]
      rw [hτk]
      set S1 : Finset (Fin (n + 1)) := Finset.univ.filter fun j : Fin (n + 1) => j.val ≤ k.val
      set E1 : Submodule ℝ E := Submodule.span ℝ (B '' (S1 : Set (Fin (n + 1))))
      have hS1_card : S1.card = k.val + 1 := by
        have hbij : S1 = (Finset.range (k.val + 1)).attach.image
            (fun x => (⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin (n + 1))) := by
          ext j
          simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
          constructor
          · intro hj
            exact ⟨j.val, by omega, Fin.ext rfl⟩
          · rintro ⟨m, hm, rfl⟩
            dsimp only
            omega
        rw [hbij, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_range]
        · intro a b hab
          exact Subtype.ext (congrArg Fin.val hab)
      have hE1_dim : Module.finrank ℝ E1 = k.val + 1 := by
        rw [finrank_span_orthonormal_filter B S1, hS1_card]
      set S2 : Finset (Fin (n + 1)) := Finset.univ.filter fun j : Fin (n + 1) => j.val ≤ r
      set eStd := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
      set W2 : Submodule ℝ E := Submodule.span ℝ (eStd '' (S2 : Set (Fin (n + 1))))
      have hS2_card : S2.card = r + 1 := by
        have hbij : S2 = (Finset.range (r + 1)).attach.image
            (fun x => (⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin (n + 1))) := by
          ext j
          simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
          constructor
          · intro hj
            exact ⟨j.val, by omega, Fin.ext rfl⟩
          · rintro ⟨m, hm, rfl⟩
            dsimp only
            omega
        rw [hbij, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_range]
        · intro a b hab
          exact Subtype.ext (congrArg Fin.val hab)
      have hW2_dim : Module.finrank ℝ W2 = r + 1 := by
        rw [finrank_span_orthonormal_filter eStd S2, hS2_card]
      let H : Submodule ℝ E := LinearMap.ker (innerSL ℝ u).toLinearMap
      have hH_dim : n ≤ Module.finrank ℝ H := by
        have h1 := LinearMap.finrank_range_add_finrank_ker (innerSL ℝ u).toLinearMap
        have hE_dim : Module.finrank ℝ E = n + 1 := by simp [E]
        have hR_le : Module.finrank ℝ (LinearMap.range (innerSL ℝ u).toLinearMap) ≤ 1 := by
          have := Submodule.finrank_le (LinearMap.range (innerSL ℝ u).toLinearMap)
          simpa using this
        dsimp only [H]
        omega
      let V2 : Submodule ℝ E := W2 ⊓ H
      have hV2_dim : r ≤ Module.finrank ℝ V2 := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq W2 H
        have h2 : Module.finrank ℝ (W2 ⊔ H : Submodule ℝ E) ≤ n + 1 := by
          have := Submodule.finrank_le (W2 ⊔ H : Submodule ℝ E)
          simpa [E] using this
        dsimp only [V2]
        omega
      have hinter_pos : 0 < Module.finrank ℝ (E1 ⊓ V2 : Submodule ℝ E) := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq E1 V2
        have h2 : Module.finrank ℝ (E1 ⊔ V2 : Submodule ℝ E) ≤ n + 1 := by
          have := Submodule.finrank_le (E1 ⊔ V2 : Submodule ℝ E)
          simpa [E] using this
        omega
      have hne_bot : (E1 ⊓ V2 : Submodule ℝ E) ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hinter_pos
        exact lt_irrefl 0 hinter_pos
      rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨v, ⟨hvE1, hvW2, hvH⟩, hv_ne⟩
      have hv_norm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
      -- Lower bound from v ∈ E1
      have hv_lower : μ k * ‖v‖ ^ 2 ≤
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), v i * M i j * v j := by
        rw [quadForm_eq_eigen hM_herm σ v]
        have hzero_out : ∀ j : Fin (n + 1), ¬ j.val ≤ k.val → B.repr v j = 0 := by
          intro j hj
          have hmem_orth : v ∈ (Submodule.span ℝ {B j})ᗮ := by
            have hle : E1 ≤ (Submodule.span ℝ {B j})ᗮ := by
              rw [Submodule.span_le]
              rintro _ ⟨i, hi, rfl⟩
              rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
              have hij : i ≠ j := by
                intro heq
                subst heq
                exact hj (Finset.mem_filter.mp hi).2
              exact B.orthonormal.2 hij
            exact hle hvE1
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem_orth
          rw [B.repr_apply_apply]
          exact hmem_orth
        have hnorm_B : ∑ j : Fin (n + 1), (B.repr v j) ^ 2 = ‖v‖ ^ 2 := by
          have h1 := EuclideanSpace.norm_sq_eq (B.repr v)
          rw [LinearIsometryEquiv.norm_map] at h1
          simpa [Real.norm_eq_abs, sq_abs] using h1.symm
        rw [← hnorm_B, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : j.val ≤ k.val
        · exact mul_le_mul_of_nonneg_right (hμ_anti hj) (sq_nonneg _)
        · rw [hzero_out j hj]; simp
      -- Upper bound from v ∈ W2 ∩ H
      have hv_upper : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), v i * M i j * v j) ≤
          -(c ^ 2) * d ⟨r, by omega⟩ * ‖v‖ ^ 2 := by
        rw [hquad_M v]
        have hinner0 : inner ℝ (L v) q = 0 := by
          have h1 : inner ℝ u v = 0 := hvH
          have h2 : inner ℝ (L v) q = inner ℝ u v := by
            rw [PiLp.inner_apply, PiLp.inner_apply]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hLv : (L v) i = Real.sqrt (d i) * v i := by
              change (Dsqrt *ᵥ WithLp.ofLp v) i = Real.sqrt (d i) * v i
              simp [Dsqrt, Matrix.mulVec_diagonal]
            simp only [RCLike.inner_apply, conj_trivial, hLv, hu_apply]
            ring
          rw [h2, h1]
        have hzero_out : ∀ j : Fin (n + 1), ¬ j.val ≤ r → v j = 0 := by
          intro j hj
          have hmem_orth : v ∈ (Submodule.span ℝ {eStd j})ᗮ := by
            have hle : W2 ≤ (Submodule.span ℝ {eStd j})ᗮ := by
              rw [Submodule.span_le]
              rintro _ ⟨i, hi, rfl⟩
              rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
              have hij : i ≠ j := by
                intro heq
                subst heq
                exact hj (Finset.mem_filter.mp hi).2
              exact eStd.orthonormal.2 hij
            exact hle hvW2
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem_orth
          have hrep : eStd.repr v j = v j := rfl
          rw [← hrep, eStd.repr_apply_apply]
          exact hmem_orth
        have hnorm_Lv : ‖L v‖ ^ 2 = ∑ j : Fin (n + 1), d j * (v j) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hLv : (L v) j = Real.sqrt (d j) * v j := by
            change (Dsqrt *ᵥ WithLp.ofLp v) j = Real.sqrt (d j) * v j
            simp [Dsqrt, Matrix.mulVec_diagonal]
          rw [Real.norm_eq_abs, sq_abs, hLv, mul_pow, Real.sq_sqrt (hd_pos j).le]
        have hnorm_v : ‖v‖ ^ 2 = ∑ j : Fin (n + 1), (v j) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]
        have hd_ge : d ⟨r, by omega⟩ * ‖v‖ ^ 2 ≤ ‖L v‖ ^ 2 := by
          rw [hnorm_v, hnorm_Lv, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hj : j.val ≤ r
          · exact mul_le_mul_of_nonneg_right (hd_anti hj) (sq_nonneg _)
          · rw [hzero_out j hj]; simp
        rw [hinner0, zero_pow two_ne_zero, zero_sub]
        nlinarith [sq_nonneg c]
      nlinarith
  -- Step 3: Compare measures via orthogonal invariance of stdGaussian!
  have hmeas_q : MeasurableSet {x : E | c ^ 2 * ‖x‖ ^ 2 < (inner ℝ x q) ^ 2} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have hmeas_e0 : MeasurableSet {x : E | c ^ 2 * ‖x‖ ^ 2 < (inner ℝ x (EuclideanSpace.single 0 1)) ^ 2} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  rw [hgauss_eq, Measure.map_apply L.continuous.measurable hmeas_q,
    Measure.map_apply L.continuous.measurable hmeas_e0]
  -- Pull back LHS along B.repr : E ≃ₗᵢ[ℝ] E
  set S_μ : Set E := {w : E | 0 < ∑ k : Fin (n + 1), μ k * (w k) ^ 2}
  set S_μ₀ : Set E := {w : E | 0 < ∑ k : Fin (n + 1), μ₀ k * (w k) ^ 2}
  have hmeas_Sμ : MeasurableSet S_μ :=
    measurableSet_lt measurable_const
      (continuous_finsetSum _ fun k _ =>
        continuous_const.mul ((EuclideanSpace.proj k).continuous.pow 2)).measurable
  have hmeas_Sμ₀ : MeasurableSet S_μ₀ :=
    measurableSet_lt measurable_const
      (continuous_finsetSum _ fun k _ =>
        continuous_const.mul ((EuclideanSpace.proj k).continuous.pow 2)).measurable
  have hpre_q : L ⁻¹' {x : E | c ^ 2 * ‖x‖ ^ 2 < (inner ℝ x q) ^ 2} = B.repr ⁻¹' S_μ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_μ]
    rw [← sub_pos, ← hquad_M z, quadForm_eq_eigen hM_herm σ z]
    rfl
  -- Pull back RHS along τ-permutation isometry Pτ : E ≃ₗᵢ[ℝ] E
  let Pτ : E ≃ₗᵢ[ℝ] E := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).reindex τ.symm |>.repr
  have hPτ_apply : ∀ (z : E) (k : Fin (n + 1)), Pτ z k = z (τ k) := by
    intro z k
    dsimp only [Pτ]
    rw [OrthonormalBasis.repr_apply_apply]
    simp only [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    rw [← (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).repr_apply_apply]
    rfl
  have hpre_e0 : L ⁻¹' {x : E | c ^ 2 * ‖x‖ ^ 2 < (inner ℝ x (EuclideanSpace.single 0 1)) ^ 2} =
      Pτ ⁻¹' S_μ₀ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_μ₀]
    have hLz : ∀ i : Fin (n + 1), (L z) i = Real.sqrt (d i) * z i := by
      intro i
      change (Dsqrt *ᵥ WithLp.ofLp z) i = Real.sqrt (d i) * z i
      simp [Dsqrt, Matrix.mulVec_diagonal]
    have hinner0 : inner ℝ (L z) (EuclideanSpace.single 0 (1 : ℝ)) = Real.sqrt (d 0) * z 0 := by
      rw [PiLp.inner_apply, Finset.sum_eq_single 0]
      · simp [hLz]
      · intro j _ hj0
        simp [hj0]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    have hnorm : ‖L z‖ ^ 2 = ∑ i : Fin (n + 1), d i * (z i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs, hLz, mul_pow, Real.sq_sqrt (hd_pos i).le]
    rw [hinner0, hnorm, mul_pow, Real.sq_sqrt (hd_pos 0).le]
    have hsum_eq : ∑ k : Fin (n + 1), μ₀ k * (Pτ z k) ^ 2 =
        d 0 * (z 0) ^ 2 - c ^ 2 * ∑ i : Fin (n + 1), d i * (z i) ^ 2 := by
      have hsplit : ∑ k : Fin (n + 1), μ₀ k * (Pτ z k) ^ 2 =
          μ₀ 0 * (Pτ z 0) ^ 2 + ∑ k ∈ Finset.univ.erase 0, μ₀ k * (Pτ z k) ^ 2 :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm
      rw [hsplit]
      have h0_term : μ₀ 0 * (Pτ z 0) ^ 2 = (1 - c ^ 2) * d 0 * (z 0) ^ 2 := by
        simp [μ₀, hPτ_apply, τ]
      have hrest : ∑ k ∈ Finset.univ.erase 0, μ₀ k * (Pτ z k) ^ 2 =
          -(c ^ 2) * ∑ i ∈ Finset.univ.erase 0, d i * (z i) ^ 2 := by
        have h1 : ∑ k ∈ Finset.univ.erase 0, μ₀ k * (Pτ z k) ^ 2 =
            ∑ k ∈ Finset.univ.erase 0, -(c ^ 2) * (d (τ k) * (z (τ k)) ^ 2) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk0 : k.val ≠ 0 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
          simp only [μ₀, hk0, ↓reduceIte, hPτ_apply]
          ring
        rw [h1, ← Finset.mul_sum]
        congr 1
        refine Finset.sum_bij (fun k _ => τ k) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_erase] at hk ⊢
          refine ⟨?_, Finset.mem_univ _⟩
          intro h0
          apply hk.1
          have hτ0 : τ 0 = 0 := by simp [τ]
          exact τ.injective (h0.trans hτ0.symm)
        · intro a _ b _ hab
          exact τ.injective hab
        · intro i hi
          refine ⟨τ.symm i, ?_, τ.apply_symm_apply i⟩
          rw [Finset.mem_erase] at hi ⊢
          refine ⟨?_, Finset.mem_univ _⟩
          intro h0
          apply hi.1
          have hτ0 : τ 0 = 0 := by simp [τ]
          calc
            i = τ (τ.symm i) := (τ.apply_symm_apply i).symm
            _ = τ 0 := by rw [h0]
            _ = 0 := hτ0
        · intro k _; rfl
      have hfull : ∑ i : Fin (n + 1), d i * (z i) ^ 2 =
          d 0 * (z 0) ^ 2 + ∑ i ∈ Finset.univ.erase 0, d i * (z i) ^ 2 :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm
      rw [h0_term, hrest, hfull]
      ring
    rw [hsum_eq, sub_pos]
  rw [hpre_q, hpre_e0]
  have hinv_B : stdGaussian E (B.repr ⁻¹' S_μ) = stdGaussian E S_μ := by
    have h1 := congrArg (fun μ : Measure E => μ S_μ) (stdGaussian_map B.repr)
    rw [Measure.map_apply B.repr.continuous.measurable hmeas_Sμ] at h1
    exact h1
  have hinv_Pτ : stdGaussian E (Pτ ⁻¹' S_μ₀) = stdGaussian E S_μ₀ := by
    have h1 := congrArg (fun μ : Measure E => μ S_μ₀) (stdGaussian_map Pτ)
    rw [Measure.map_apply Pτ.continuous.measurable hmeas_Sμ₀] at h1
    exact h1
  rw [hinv_B, hinv_Pτ]
  refine measure_mono fun w hw => ?_
  have hle_sum : ∑ k : Fin (n + 1), μ k * (w k) ^ 2 ≤
      ∑ k : Fin (n + 1), μ₀ k * (w k) ^ 2 :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hμ_le k) (sq_nonneg _)
  exact lt_of_lt_of_le hw hle_sum

end OMA_mo_306296

theorem OMA.solution : type_of% @OMA.S_mo_306296.main := OMA_mo_306296.main_proof
