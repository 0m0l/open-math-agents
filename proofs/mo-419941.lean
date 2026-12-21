import OMAStatements.S_mo_419941

open Matrix MvPolynomial MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace OMA.S_mo_419941_Helper

open OMA.S_mo_419941

private abbrev EV {n : ℕ} (M : Mat n) : P n →+* ℂ :=
  MvPolynomial.eval (fun ij => M ij.1 ij.2)

private instance haarProb (n : ℕ) : IsProbabilityMeasure (normalizedHaar n) :=
  ⟨by
    change Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (G n))
      ((⊤ : TopologicalSpace.PositiveCompacts (G n)) : Set (G n)) = 1
    exact Measure.haarMeasure_self⟩

private instance haarLeft (n : ℕ) : (normalizedHaar n).IsMulLeftInvariant := by
  unfold normalizedHaar
  infer_instance

private lemma cont_entry {n : ℕ} (i j : Fin n) :
    Continuous (fun U : G n => (U : Mat n) i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

private lemma cont_eval {n : ℕ} (p : P n) :
    Continuous (fun U : G n => EV (U : Mat n) p) := by
  simp only [EV, MvPolynomial.eval_eq']
  refine continuous_finsetSum _ fun a _ => continuous_const.mul ?_
  exact continuous_finsetProd _ fun ij _ => (cont_entry ij.1 ij.2).pow _

private lemma det_star_mul {n : ℕ} (U : G n) :
    star (U : Mat n).det * (U : Mat n).det = 1 := by
  have h := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff'.mp U.prop)
  simpa only [Matrix.det_mul, Matrix.det_one, Matrix.star_eq_conjTranspose,
    Matrix.det_conjTranspose] using h

private lemma det_pow_star_mul {n : ℕ} (U : G n) (m : ℕ) :
    star ((U : Mat n).det ^ m) * (U : Mat n).det ^ m = 1 := by
  rw [star_pow, ← mul_pow, det_star_mul, one_pow]

private lemma det_norm {n : ℕ} (U : G n) : ‖(U : Mat n).det‖ = 1 := by
  have h := congrArg (fun z : ℂ => ‖z‖) (det_star_mul U)
  simp only [norm_mul, norm_star, norm_one] at h
  nlinarith [norm_nonneg (U : Mat n).det]

private lemma cont_det_star {n m : ℕ} :
    Continuous (fun U : G n => star ((U : Mat n).det ^ m)) :=
  continuous_star.comp ((continuous_subtype_val (p := fun U : Mat n =>
    U ∈ Matrix.unitaryGroup (Fin n) ℂ)).matrix_det.pow m)

private lemma eval_generic {n : ℕ} (M : Mat n) :
    (EV M).mapMatrix (generic n) = M := by
  ext i j
  simp [generic, EV]

private lemma eval_constM {n : ℕ} (M A : Mat n) :
    (EV M).mapMatrix (constM A) = A := by
  ext i j
  simp [constM, EV]

private lemma eval_det {n m : ℕ} (M : Mat n) : EV M (detP n m) = M.det ^ m := by
  rw [detP, map_pow, (EV M).map_det, eval_generic]

private lemma eval_trace {n : ℕ} (M A B : Mat n) :
    EV M (trPoly A B) = (A * M * B * M.adjugate).trace := by
  change (EV M).toAddMonoidHom _ = _
  rw [trPoly, AddMonoidHom.map_trace]
  change ((EV M).mapMatrix (_ * _ * _ * _)).trace = _
  simp only [map_mul, (EV M).map_adjugate, eval_generic, eval_constM]

private lemma adj_unitary {n : ℕ} (U : G n) :
    (U : Mat n).adjugate = (U : Mat n).det • star (U : Mat n) := by
  calc
    (U : Mat n).adjugate = star (U : Mat n) * ((U : Mat n) * (U : Mat n).adjugate) := by
      rw [← mul_assoc, Matrix.mem_unitaryGroup_iff'.mp U.prop, one_mul]
    _ = _ := by rw [Matrix.mul_adjugate, Matrix.mul_smul, mul_one]

private lemma eval_num {n : ℕ} (A B C D : Mat n) (U : G n) (m : ℕ) :
    EV (U : Mat n) (numerator A B C D m) =
      (U : Mat n).det ^ m * sharedTrace A B C D U ^ m := by
  simp only [numerator, map_pow, map_add, eval_trace, adj_unitary, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, ← mul_add, mul_pow, sharedTrace]

private lemma trace_pow {n : ℕ} (A B C D : Mat n) (U : G n) (m : ℕ) :
    sharedTrace A B C D U ^ m =
      star ((U : Mat n).det ^ m) * EV (U : Mat n) (numerator A B C D m) := by
  rw [eval_num, ← mul_assoc, det_pow_star_mul, one_mul]

private lemma cont_trace {n : ℕ} (A B C D : Mat n) :
    Continuous (sharedTrace A B C D) := by
  have h : sharedTrace A B C D = fun U : G n =>
      star ((U : Mat n).det ^ 1) * EV (U : Mat n) (numerator A B C D 1) := by
    funext U
    simpa only [pow_one] using trace_pow A B C D U 1
  rw [h]
  exact cont_det_star.mul (cont_eval _)

private lemma norm_eval_le {n : ℕ} (U : G n) (p : P n) :
    ‖EV (U : Mat n) p‖ ≤ ∑ a ∈ p.support, ‖coeff a p‖ := by
  simp only [EV, MvPolynomial.eval_eq']
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  refine Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun ij _ => ?_)
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (entry_norm_bound_of_unitary U.prop ij.1 ij.2)

private lemma norm_trace_le {n : ℕ} (A B C D : Mat n) (U : G n) :
    ‖sharedTrace A B C D U‖ ≤ sizeBound A B C D := by
  have h := trace_pow A B C D U 1
  simp only [pow_one] at h
  rw [h, norm_mul, norm_star, det_norm, one_mul]
  exact norm_eval_le U _

private lemma infinite_circle : Set.Infinite {z : ℂ | ‖z‖ = 1} := by
  let f : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * Complex.I)
  have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hf : Set.InjOn f (Set.Ioo 0 1) := by
    intro x hx y hy he
    have him (t : ℝ) : ((t : ℂ) * Complex.I).im = t := by simp [Complex.mul_im]
    have hx₀ := hx.1
    have hx₁ := hx.2
    have hy₀ := hy.1
    have hy₁ := hy.2
    have h := Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (x := (x : ℂ) * Complex.I) (y := (y : ℂ) * Complex.I)
      (by rw [him]; linarith) (by rw [him]; linarith)
      (by rw [him]; linarith) (by rw [him]; linarith) he
    simpa only [him] using congrArg Complex.im h
  refine ((Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).image hf).mono ?_
  rintro _ ⟨t, _, rfl⟩
  exact Complex.norm_exp_ofReal_mul_I t

private lemma diag_unitary {n : ℕ} (x : Fin n → ℂ) (hx : ∀ i, ‖x i‖ = 1) :
    Matrix.diagonal x ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  have h : (fun i => x i * star (x i)) = fun _ : Fin n => (1 : ℂ) := by
    funext i
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hx i]
    simp
  change Matrix.diagonal (fun i => x i * star (x i)) = 1
  rw [h, Matrix.diagonal_one]

set_option maxHeartbeats 1500000 in
private lemma zero_hermitian {n : ℕ} (p : P n)
    (hu : ∀ U : G n, EV (U : Mat n) p = 0)
    (H : Mat n) (hH : H.IsHermitian) : EV H p = 0 := by
  let V : G n := hH.eigenvectorUnitary
  let W : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) :=
    MvPolynomial.C.mapMatrix (V : Mat n) * Matrix.diagonal (fun i => X i) *
      MvPolynomial.C.mapMatrix (star (V : Mat n))
  let q : MvPolynomial (Fin n) ℂ := eval₂Hom C (fun ij => W ij.1 ij.2) p
  have hev (x : Fin n → ℂ) :
      MvPolynomial.eval x q = EV ((V : Mat n) * Matrix.diagonal x * star (V : Mat n)) p := by
    change ((MvPolynomial.eval x).comp (eval₂Hom C (fun ij => W ij.1 ij.2))) p = _
    rw [MvPolynomial.comp_eval₂Hom]
    have hC : (MvPolynomial.eval x).comp C = RingHom.id ℂ := by ext z; simp
    rw [hC]
    have hW : (MvPolynomial.eval x).mapMatrix W =
        (V : Mat n) * Matrix.diagonal x * star (V : Mat n) := by
      have hd : (MvPolynomial.eval x).mapMatrix (Matrix.diagonal fun i => X i) =
          Matrix.diagonal x := by
        ext i j
        by_cases hij : i = j <;> simp [hij]
      have hc (A : Mat n) : (MvPolynomial.eval x).mapMatrix (C.mapMatrix A) = A := by
        ext i j
        simp
      simp only [W, map_mul, hd, hc]
    change EV ((MvPolynomial.eval x).mapMatrix W) p = _
    rw [hW]
  have hq : q = 0 := by
    apply MvPolynomial.funext_set (s := fun _ => {z : ℂ | ‖z‖ = 1})
    · exact fun _ => infinite_circle
    · intro x hx
      rw [hev, map_zero]
      let U : G n := ⟨Matrix.diagonal x, diag_unitary x (fun i => hx i (Set.mem_univ i))⟩
      have hcoe : ((V * U * star V : G n) : Mat n) =
          (V : Mat n) * Matrix.diagonal x * star (V : Mat n) := rfl
      rw [← hcoe]
      exact hu (V * U * star V)
  have hspec : H = (V : Mat n) * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
      star (V : Mat n) := by
    simpa only [V, Unitary.conjStarAlgAut_apply, Unitary.coe_star, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hH.spectral_theorem
  calc
    EV H p = EV ((V : Mat n) * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
        star (V : Mat n)) p := congrArg (fun M => EV M p) hspec
    _ = _ := by rw [← hev, hq, map_zero]

private lemma zero_unitary {n : ℕ} (p : P n)
    (hu : ∀ U : G n, EV (U : Mat n) p = 0) : p = 0 := by
  apply MvPolynomial.funext_set (s := fun _ => Set.univ)
  · exact fun _ => Set.infinite_univ
  · intro x _
    rw [map_zero]
    let M : Mat n := fun i j => x (i,j)
    change EV M p = 0
    let H : Mat n := (1 / 2 : ℂ) • (M + Mᴴ)
    let K : Mat n := (-(Complex.I / 2)) • (M - Mᴴ)
    have hH : H.IsHermitian := by
      change Hᴴ = H
      simp [H, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, add_comm]
    have hK : K.IsHermitian := by
      have hs : star (-(Complex.I / 2)) = Complex.I / 2 := by
        simp only [Complex.star_def, map_neg, map_div₀, Complex.conj_I, map_ofNat,
          neg_div, neg_neg]
      change ((-(Complex.I / 2)) • (M - Mᴴ))ᴴ = (-(Complex.I / 2)) • (M - Mᴴ)
      rw [Matrix.conjTranspose_smul, hs, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_conjTranspose, ← neg_sub M Mᴴ, smul_neg, neg_smul]
    let Q : Polynomial ℂ := eval₂Hom Polynomial.C (fun ij =>
      Polynomial.C (H ij.1 ij.2) + Polynomial.X * Polynomial.C (K ij.1 ij.2)) p
    have hQ (t : ℂ) : Q.eval t = EV (H + t • K) p := by
      change ((Polynomial.evalRingHom t).comp (eval₂Hom Polynomial.C _)) p = _
      rw [MvPolynomial.comp_eval₂Hom]
      have hc : (Polynomial.evalRingHom t).comp (Polynomial.C : ℂ →+* Polynomial ℂ) =
          RingHom.id ℂ := by ext c; simp
      rw [hc]
      have he (ij : Fin n × Fin n) :
          (Polynomial.evalRingHom t)
              (Polynomial.C (H ij.1 ij.2) + Polynomial.X * Polynomial.C (K ij.1 ij.2)) =
            (H + t • K) ij.1 ij.2 := by
        change Polynomial.eval t
          (Polynomial.C (H ij.1 ij.2) + Polynomial.X * Polynomial.C (K ij.1 ij.2)) = _
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      simp only [he]
      rfl
    have hz : Q = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine (Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_
      rintro _ ⟨t, rfl⟩
      change Q.eval (t : ℂ) = 0
      rw [hQ]
      apply zero_hermitian p hu
      change (H + (t : ℂ) • K)ᴴ = H + (t : ℂ) • K
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH.eq, hK.eq,
        Complex.star_def, Complex.conj_ofReal]
    have hM : H + Complex.I • K = M := by
      ext i j
      simp only [H, K, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination ((Mᴴ i j - M i j) / 2) * Complex.I_mul_I
    rw [← hM, ← hQ, hz, Polynomial.eval_zero]

private lemma hom_det_rows {n : ℕ} (M : Matrix (Fin n) (Fin n) (P n))
    (d : Fin n → ℕ) (h : ∀ i j, (M i j).IsHomogeneous (d i)) :
    M.det.IsHomogeneous (∑ i, d i) := by
  rw [Matrix.det_apply]
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have hs : ((Equiv.Perm.sign σ : ℤ) : P n).IsHomogeneous 0 := by
    rw [← map_intCast (MvPolynomial.C : ℂ →+* P n)]
    exact MvPolynomial.isHomogeneous_C _ _
  have hp := IsHomogeneous.prod Finset.univ (fun i => M (σ i) i) (fun i => d (σ i))
    (fun i _ => h (σ i) i)
  simpa only [Nat.zero_add, Equiv.sum_comp] using hs.mul hp

private lemma hom_detP (n m : ℕ) : (detP n m).IsHomogeneous (n * m) := by
  have h : (generic n).det.IsHomogeneous n := by
    simpa using hom_det_rows (generic n) (fun _ => 1)
      (fun i j => MvPolynomial.isHomogeneous_X ℂ (i,j))
  exact h.pow m

private lemma hom_adj {n : ℕ} (i j : Fin n) :
    ((generic n).adjugate i j).IsHomogeneous (n - 1) := by
  rw [Matrix.adjugate_apply]
  have h := hom_det_rows ((generic n).updateRow j (Pi.single i 1))
    (fun k => if k = j then 0 else 1) ?_
  · have hs : (∑ k : Fin n, if k = j then 0 else 1) = n - 1 := by
      simp [Finset.sum_ite, Finset.filter_ne']
    rwa [hs] at h
  · intro k l
    by_cases hk : k = j
    · subst k
      simp only [Matrix.updateRow_self]
      by_cases hl : l = i
      · subst l
        simpa using (isHomogeneous_one _ _ : (1 : P n).IsHomogeneous 0)
      · simpa [Pi.single_eq_of_ne hl] using (isHomogeneous_zero _ _ 0 : (0 : P n).IsHomogeneous 0)
    · simpa [Matrix.updateRow_apply, hk, generic] using
        (MvPolynomial.isHomogeneous_X ℂ (k,l))

private lemma hom_mul_mat {n a b : ℕ} {M N : Matrix (Fin n) (Fin n) (P n)}
    (hM : ∀ i j, (M i j).IsHomogeneous a) (hN : ∀ i j, (N i j).IsHomogeneous b)
    (i j : Fin n) : ((M * N) i j).IsHomogeneous (a + b) := by
  rw [Matrix.mul_apply]
  exact IsHomogeneous.sum _ _ _ fun k _ => (hM i k).mul (hN k j)

private lemma hom_tracePoly {n : ℕ} (A B : Mat n) : (trPoly A B).IsHomogeneous n := by
  have hc (M : Mat n) (i j : Fin n) : (constM M i j).IsHomogeneous 0 :=
    isHomogeneous_C _ _
  have hg (i j : Fin n) : (generic n i j).IsHomogeneous 1 := isHomogeneous_X ℂ _
  unfold trPoly Matrix.trace
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  have hi := hom_mul_mat (hom_mul_mat (hom_mul_mat (hc A) hg) (hc B)) hom_adj i i
  have hn : (0 + 1 + 0) + (n - 1) = n := by have := i.isLt; omega
  rw [hn] at hi
  exact hi

private lemma hom_num {n : ℕ} (A B C D : Mat n) (m : ℕ) :
    (numerator A B C D m).IsHomogeneous (n * m) :=
  ((hom_tracePoly A B).add (hom_tracePoly C D)).pow m

private abbrev Exps (n : ℕ) := (Fin n × Fin n) →₀ ℕ

private def layer (n d : ℕ) : Finset (Exps n) :=
  Finset.univ.finsuppAntidiag d

private lemma mem_layer {n d : ℕ} (a : Exps n) :
    a ∈ layer n d ↔ a.degree = d := by
  simp [layer, Finsupp.degree_eq_sum]

private lemma support_layer {n d : ℕ} {p : P n} (hp : p.IsHomogeneous d) :
    p.support ⊆ layer n d := fun a ha =>
  (mem_layer a).mpr (by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.mp ha))

private lemma expand_layer {n d : ℕ} {p : P n} (hp : p.IsHomogeneous d) :
    p = ∑ a ∈ layer n d, coeff a p • monomial a 1 := by
  calc
    p = ∑ a ∈ p.support, monomial a (coeff a p) := p.as_sum
    _ = ∑ a ∈ layer n d, monomial a (coeff a p) := by
      refine Finset.sum_subset (support_layer hp) fun a _ ha => ?_
      simp [MvPolynomial.notMem_support_iff.mp ha]
    _ = _ := by simp [MvPolynomial.smul_monomial]

private def phi (n m : ℕ) : P n →ₗ[ℂ] ℂ where
  toFun p := ∫ U : G n, star ((U : Mat n).det ^ m) * EV (U : Mat n) p ∂normalizedHaar n
  map_add' p q := by
    simp only [map_add, mul_add]
    apply integral_add
    all_goals
      exact (cont_det_star.mul (cont_eval _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  map_smul' c p := by
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
      RingHom.id_apply, smul_eq_mul]
    simp_rw [mul_left_comm (star _)]
    exact integral_const_mul c _

private lemma phi_det (n m : ℕ) : phi n m (detP n m) = 1 := by
  change (∫ U : G n, star ((U : Mat n).det ^ m) * EV (U : Mat n) (detP n m)
    ∂normalizedHaar n) = 1
  simp only [eval_det, det_pow_star_mul, integral_const, probReal_univ, one_smul]

private def kernel {n : ℕ} (d : ℕ) (M : Mat n) : P n :=
  (∑ ij : Fin n × Fin n, C (M ij.1 ij.2) * X ij) ^ d

private lemma hom_kernel {n : ℕ} (d : ℕ) (M : Mat n) :
    (kernel d M).IsHomogeneous d := by
  have h : (∑ ij : Fin n × Fin n, C (M ij.1 ij.2) * X ij : P n).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun ij _ =>
      (isHomogeneous_C _ (M ij.1 ij.2)).mul (isHomogeneous_X ℂ ij)
  simpa [kernel] using h.pow d

private lemma coeff_kernel {n d : ℕ} (M : Mat n) {a : Exps n} (ha : a ∈ layer n d) :
    coeff a (kernel d M) =
      (a.multinomial : ℂ) * a.prod (fun ij k => M ij.1 ij.2 ^ k) := by
  have ha' : a.sum (fun _ k => k) = d := (mem_layer a).mp ha
  unfold kernel
  simpa only [MvPolynomial.smul_eq_C_mul, if_pos ha'] using
    (MvPolynomial.coeff_linearCombination_X_pow_of_fintype
      (fun ij : Fin n × Fin n => M ij.1 ij.2) a d)

private lemma eval_kernel {n : ℕ} (d : ℕ) (M N : Mat n) :
    EV N (kernel d M) = (Mᵀ * N).trace ^ d := by
  simp only [kernel, map_pow, map_sum, map_mul, EV, eval_C, eval_X, Fintype.sum_prod_type,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

private lemma phi_kernel_unitary {n : ℕ} (m : ℕ) (U : G n) :
    phi n m (kernel (n * m) (U : Mat n)) =
      (U : Mat n).det ^ m * phi n m (kernel (n * m) (1 : Mat n)) := by
  let V : G n := ⟨(U : Mat n)ᵀ, Matrix.transpose_mem_unitaryGroup_iff.mpr U.prop⟩
  let f : G n → ℂ := fun W => star ((W : Mat n).det ^ m) *
    EV (W : Mat n) (kernel (n * m) (1 : Mat n))
  have hd : (V : Mat n).det = (U : Mat n).det := Matrix.det_transpose _
  rw [← hd]
  change (∫ W : G n, star ((W : Mat n).det ^ m) *
    EV (W : Mat n) (kernel (n * m) (U : Mat n)) ∂normalizedHaar n) =
    (V : Mat n).det ^ m * ∫ W : G n, f W ∂normalizedHaar n
  rw [← integral_mul_left_eq_self (μ := normalizedHaar n) f V, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  have hvw : ((V * W : G n) : Mat n) = (V : Mat n) * (W : Mat n) := rfl
  have hv : (V : Mat n).det ^ m * star ((V : Mat n).det ^ m) = 1 := by
    rw [mul_comm, det_pow_star_mul]
  simp only [f, hvw, eval_kernel, Matrix.transpose_one, one_mul, Matrix.det_mul,
    mul_pow, star_mul']
  change _ * (((V : Mat n) * (W : Mat n)).trace ^ (n * m)) = _
  calc
    _ = ((V : Mat n).det ^ m * star ((V : Mat n).det ^ m)) *
        (star ((W : Mat n).det ^ m) * ((V : Mat n) * (W : Mat n)).trace ^ (n * m)) := by
          rw [hv, one_mul]
    _ = _ := by ring

private def representative (n m : ℕ) : P n :=
  ∑ a ∈ layer n (n * m), monomial a ((a.multinomial : ℂ) * phi n m (monomial a 1))

private lemma coeff_representative {n m : ℕ} {a : Exps n} (ha : a ∈ layer n (n * m)) :
    coeff a (representative n m) = (a.multinomial : ℂ) * phi n m (monomial a 1) := by
  simp [representative, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, ha]

private lemma eval_representative {n m : ℕ} (M : Mat n) :
    EV M (representative n m) = phi n m (kernel (n * m) M) := by
  conv_rhs => rw [expand_layer (hom_kernel (n * m) M)]
  simp only [representative, map_sum, map_smul, smul_eq_mul, EV, eval_monomial]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [coeff_kernel M ha]
  ring

private lemma representative_eq (n m : ℕ) :
    representative n m = C (phi n m (kernel (n * m) (1 : Mat n))) * detP n m := by
  apply sub_eq_zero.mp
  apply zero_unitary
  intro U
  rw [map_sub, map_mul, eval_det, eval_representative, phi_kernel_unitary]
  simp [EV, mul_comm]

private lemma multinomial_ne {n : ℕ} (a : Exps n) : (a.multinomial : ℂ) ≠ 0 := by
  exact Nat.cast_ne_zero.mpr (by
    rw [Finsupp.multinomial_eq]
    exact (Nat.multinomial_pos a.support a).ne')

private lemma phi_eq_contraction {n m : ℕ} {p : P n} (hp : p.IsHomogeneous (n * m)) :
    phi n m p = phi n m (kernel (n * m) (1 : Mat n)) * contraction (detP n m) p := by
  let c := phi n m (kernel (n * m) (1 : Mat n))
  have hc (a : Exps n) (ha : a ∈ layer n (n * m)) :
      phi n m (monomial a 1) = c * coeff a (detP n m) / (a.multinomial : ℂ) := by
    have h := coeff_representative (m := m) ha
    rw [representative_eq, coeff_C_mul] at h
    apply (eq_div_iff (multinomial_ne a)).mpr
    rw [mul_comm, ← h]
  conv_lhs => rw [expand_layer hp]
  simp only [map_sum, map_smul, smul_eq_mul]
  unfold contraction
  rw [Finset.sum_subset (support_layer (hom_detP n m)), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [hc a ha]
    ring
  · intro a _ ha
    simp [MvPolynomial.notMem_support_iff.mp ha]

private lemma exact_moment {n m : ℕ} {p : P n} (hp : p.IsHomogeneous (n * m)) :
    contraction (detP n m) (detP n m) ≠ 0 ∧
      contraction (detP n m) p / contraction (detP n m) (detP n m) = phi n m p := by
  let c := phi n m (kernel (n * m) (1 : Mat n))
  have hc : c * contraction (detP n m) (detP n m) = 1 :=
    (phi_eq_contraction (hom_detP n m)).symm.trans (phi_det n m)
  have hn : contraction (detP n m) (detP n m) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hc
    exact zero_ne_one hc
  refine ⟨hn, (div_eq_iff hn).mpr ?_⟩
  rw [phi_eq_contraction hp]
  change _ = (c * contraction (detP n m) p) * contraction (detP n m) (detP n m)
  rw [mul_right_comm, hc, one_mul]

private lemma moments {n : ℕ} (A B C D : Mat n) (m : ℕ) :
    contraction (detP n m) (detP n m) ≠ 0 ∧
      moment A B C D m = ∫ U, sharedTrace A B C D U ^ m ∂normalizedHaar n := by
  obtain ⟨hn, hm⟩ := exact_moment (hom_num A B C D m)
  refine ⟨hn, hm.trans ?_⟩
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun U => (trace_pow A B C D U m).symm

private lemma exp_series_complex (z : ℂ) :
    HasSum (fun m : ℕ => z ^ m / (m.factorial : ℂ)) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp z

private lemma exp_series_real (x : ℝ) :
    HasSum (fun m : ℕ => x ^ m / (m.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma series_tail {f : ℕ → ℂ} {g : ℕ → ℝ} {a : ℂ} {b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (hfg : ∀ i, ‖f i‖ ≤ g i) (L : ℕ) :
    ‖a - ∑ i ∈ Finset.range L, f i‖ ≤ b - ∑ i ∈ Finset.range L, g i := by
  have hf' : a - ∑ i ∈ Finset.range L, f i = ∑' k : ℕ, f (k + L) := by
    rw [← hf.tsum_eq, ← hf.summable.sum_add_tsum_nat_add L, add_sub_cancel_left]
  have hg' : b - ∑ i ∈ Finset.range L, g i = ∑' k : ℕ, g (k + L) := by
    rw [← hg.tsum_eq, ← hg.summable.sum_add_tsum_nat_add L, add_sub_cancel_left]
  have hs : Summable (fun k : ℕ => g (k + L)) :=
    (summable_nat_add_iff L).mpr hg.summable
  have hn : Summable (fun k : ℕ => ‖f (k + L)‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hfg (k + L))
  rw [hf', hg']
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum (fun k => hfg (k + L)) hs)

private lemma full_result : type_of% @OMA.S_mo_419941.main := by
  intro n A B C D
  refine ⟨moments A B C D, ?_⟩
  let F : ℕ → G n → ℂ := fun m U =>
    sharedTrace A B C D U ^ m / (m.factorial : ℂ)
  let b : ℕ → ℝ := fun m => sizeBound A B C D ^ m / (m.factorial : ℝ)
  let E : G n → ℂ := fun U => Complex.exp (sharedTrace A B C D U)
  have hc (m : ℕ) : Continuous (F m) := (cont_trace A B C D |>.pow m).div_const _
  have hb (m : ℕ) (U : G n) : ‖F m U‖ ≤ b m := by
    simp only [F, b, norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (norm_trace_le A B C D U) m) (Nat.cast_nonneg _)
  have hB : HasSum b (Real.exp (sizeBound A B C D)) := exp_series_real _
  have hI : HasSum (fun m => ∫ U, F m U ∂normalizedHaar n)
      (∫ U, E U ∂normalizedHaar n) := by
    apply hasSum_integral_of_dominated_convergence (fun m _ => b m)
      (fun m => (hc m).aestronglyMeasurable)
      (fun m => Filter.Eventually.of_forall (hb m))
      (Filter.Eventually.of_forall fun _ => hB.summable)
    · exact integrable_const _
    · exact Filter.Eventually.of_forall fun U => exp_series_complex (sharedTrace A B C D U)
  have hF (m : ℕ) :
      (∫ U, F m U ∂normalizedHaar n) = moment A B C D m / (m.factorial : ℂ) := by
    simp only [F, integral_div, (moments A B C D m).2]
  simp_rw [hF] at hI
  refine ⟨hI, series_tail hI hB ?_⟩
  intro m
  rw [← hF]
  simpa only [probReal_univ, mul_one, one_mul] using
    (norm_integral_le_of_norm_le_const
      (μ := normalizedHaar n) (Filter.Eventually.of_forall (hb m)))

end OMA.S_mo_419941_Helper

theorem OMA.solution : type_of% @OMA.S_mo_419941.main :=
  OMA.S_mo_419941_Helper.full_result
