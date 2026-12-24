import OMAStatements.S_mo_269642

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace OMA.S_mo_269642

lemma quad_expand {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (μ : ℝ) (z : EuclideanSpace ℝ ι) :
    inner ℝ z (Matrix.toEuclideanLin A z) - μ * inner ℝ z z =
      ∑ i, (hA.eigenvalues i - μ) * (inner ℝ (hA.eigenvectorBasis i) z) ^ 2 := by
  set b := hA.eigenvectorBasis
  have hb : ∀ i, Matrix.toEuclideanLin A (b i) = hA.eigenvalues i • b i := by
    intro i
    rw [Matrix.toEuclideanLin_apply, hA.mulVec_eigenvectorBasis]
    rfl
  have hz := b.sum_repr' z
  have hAz : Matrix.toEuclideanLin A z = ∑ i, (inner ℝ (b i) z * hA.eigenvalues i) • b i := by
    conv_lhs => rw [← hz]
    simp [map_sum, map_smul, hb, smul_smul]
  have h1 : inner ℝ z (Matrix.toEuclideanLin A z) = ∑ i, hA.eigenvalues i * (inner ℝ (b i) z) ^ 2 := by
    rw [hAz, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right, real_inner_comm]; ring
  have h2 : inner ℝ z z = ∑ i, (inner ℝ (b i) z) ^ 2 := by
    nth_rewrite 1 [← hz]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left]; ring
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring


lemma count_le {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (r : ℕ)
    (f : EuclideanSpace ℝ ι →ₗ[ℝ] (Fin r → ℝ))
    (hf : ∀ z, f z = 0 → Matrix.toEuclideanLin A z = Matrix.toEuclideanLin B z) (t : ℝ) :
    (Finset.univ.filter fun i => hA.eigenvalues i ≤ t).card ≤
      (Finset.univ.filter fun i => hB.eigenvalues i ≤ t).card + r := by
  classical
  let S1 := {i // t < hA.eigenvalues i}
  let S2 := {i // hB.eigenvalues i ≤ t}
  let g : EuclideanSpace ℝ ι →ₗ[ℝ] ((S1 → ℝ) × (S2 → ℝ)) × (Fin r → ℝ) :=
    LinearMap.prod (LinearMap.prod
      (LinearMap.pi fun i : S1 => innerₛₗ ℝ (hA.eigenvectorBasis i.1))
      (LinearMap.pi fun i : S2 => innerₛₗ ℝ (hB.eigenvectorBasis i.1))) f
  have hinj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have h1 : ∀ i : S1, inner ℝ (hA.eigenvectorBasis i.1) z = 0 := fun i => by
      have := congrArg (fun p => p.1.1 i) hz; simpa [g] using this
    have h2 : ∀ i : S2, inner ℝ (hB.eigenvectorBasis i.1) z = 0 := fun i => by
      have := congrArg (fun p => p.1.2 i) hz; simpa [g] using this
    have h3 : f z = 0 := by
      have := congrArg (fun p => p.2) hz; simpa [g] using this
    by_contra hne
    have eA := quad_expand hA t z
    have eB := quad_expand hB t z
    rw [hf z h3] at eA
    have hle : ∑ i, (hA.eigenvalues i - t) * (inner ℝ (hA.eigenvectorBasis i) z) ^ 2 ≤ 0 := by
      apply Finset.sum_nonpos; intro i _
      by_cases hi : t < hA.eigenvalues i
      · rw [h1 ⟨i, hi⟩]; simp
      · push Not at hi
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    have hpos : 0 < ∑ i, (hB.eigenvalues i - t) * (inner ℝ (hB.eigenvectorBasis i) z) ^ 2 := by
      have : ∃ i, inner ℝ (hB.eigenvectorBasis i) z ≠ 0 := by
        by_contra hc; push Not at hc
        apply hne
        rw [← (hB.eigenvectorBasis).sum_repr' z]; simp [hc]
      obtain ⟨j, hj⟩ := this
      have hjt : t < hB.eigenvalues j := by
        by_contra hc; push Not at hc; exact hj (h2 ⟨j, hc⟩)
      apply Finset.sum_pos' (fun i _ => ?_) ⟨j, Finset.mem_univ _, mul_pos (by linarith) (by positivity)⟩
      by_cases hi : hB.eigenvalues i ≤ t
      · rw [h2 ⟨i, hi⟩]; simp
      · push Not at hi; exact mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, finrank_euclideanSpace,
    Fintype.card_fin, S1, S2, Fintype.card_subtype] at this
  have h4 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => hA.eigenvalues i ≤ t)
  simp only [not_le, Finset.card_univ] at h4
  omega

lemma diff_entry {m n : ℕ} (X : Block m n) (i : Fin m) (j : Fin n) :
    X i j - doubleCenter X i j = (∑ l, X i l) / n +
      ((∑ k, X k j) / m - (∑ k, ∑ l, X k l) / ((m : ℝ) * n)) := by
  simp only [doubleCenter]; ring

lemma rank_part {m n : ℕ} (X : Block m n) : (X - doubleCenter X).rank ≤ 2 := by
  let U : Matrix (Fin m) (Fin 2) ℝ := Matrix.of fun i k => ![(∑ l, X i l) / n, 1] k
  let V : Matrix (Fin 2) (Fin n) ℝ := Matrix.of fun k j =>
    ![1, (∑ k, X k j) / m - (∑ k, ∑ l, X k l) / ((m : ℝ) * n)] k
  have h : X - doubleCenter X = U * V := by
    ext i j
    rw [Matrix.sub_apply, diff_entry, Matrix.mul_apply, Fin.sum_univ_two]
    simp [U, V]
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

lemma roots_count {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (t : ℝ) {inst : DecidablePred fun a : ℝ => a ≤ t} :
    (A.charpoly.roots.filter fun a => a ≤ t).card =
      (Finset.univ.filter fun i => hA.eigenvalues i ≤ t).card := by
  rw [hA.roots_charpoly_eq_eigenvalues, Multiset.filter_map, Multiset.card_map]
  simp [Finset.card, Finset.filter_val]

lemma adj_herm {m n : ℕ} {C : Block m m} {D : Block n n} (hC : C.transpose = C)
    (hD : D.transpose = D) (X : Block m n) : (adjacency C D X).IsHermitian := by
  unfold adjacency
  apply Matrix.IsHermitian.fromBlocks
  · simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hC
  · simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  · simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hD

lemma count_adj {m n : ℕ} {C : Block m m} {D : Block n n} (hC : C.transpose = C)
    (hD : D.transpose = D) (X1 X2 : Block m n) (u : Fin m → ℝ) (w : Fin n → ℝ)
    (hdiff : ∀ i j, X1 i j - X2 i j = u i + w j) (t : ℝ) :
    (Finset.univ.filter fun i => (adj_herm hC hD X1).eigenvalues i ≤ t).card ≤
      (Finset.univ.filter fun i => (adj_herm hC hD X2).eigenvalues i ≤ t).card + 4 := by
  classical
  let M : Matrix (Fin 4) (Fin m ⊕ Fin n) ℝ := Matrix.of
    ![Sum.elim 0 1, Sum.elim 0 w, Sum.elim u 0, Sum.elim 1 0]
  let f : EuclideanSpace ℝ (Fin m ⊕ Fin n) →ₗ[ℝ] (Fin 4 → ℝ) :=
    (Matrix.toLin' M).comp (WithLp.linearEquiv 2 ℝ _).toLinearMap
  apply count_le _ _ 4 f _ t
  intro z hz
  set x : Fin m → ℝ := fun i => z (Sum.inl i)
  set y : Fin n → ℝ := fun j => z (Sum.inr j)
  have e0 := congrFun hz 0
  have e1 := congrFun hz 1
  have e2 := congrFun hz 2
  have e3 := congrFun hz 3
  simp [f, M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at e0 e1 e2 e3
  rw [Matrix.toEuclideanLin_apply, Matrix.toEuclideanLin_apply]
  congr 1
  unfold adjacency
  rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
  congr 1
  · funext i
    simp only [Pi.add_apply]
    congr 1
    have : Matrix.mulVec X1 (z.ofLp ∘ Sum.inr) i - Matrix.mulVec X2 (z.ofLp ∘ Sum.inr) i =
        u i * ∑ j, y j + ∑ j, w j * y j := by
      simp only [Matrix.mulVec, dotProduct, Function.comp]
      rw [← Finset.sum_sub_distrib]
      simp_rw [← sub_mul, hdiff, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      rfl
    have h0 : ∑ j, y j = 0 := by simpa [y] using e0
    have h1 : ∑ j, w j * y j = 0 := by simpa [y] using e1
    rw [h0, h1] at this
    linarith
  · funext j
    simp only [Pi.add_apply]
    congr 1
    have : Matrix.mulVec (Matrix.transpose X1) (z.ofLp ∘ Sum.inl) j - Matrix.mulVec (Matrix.transpose X2) (z.ofLp ∘ Sum.inl) j =
        ∑ i, u i * x i + w j * ∑ i, x i := by
      simp only [Matrix.mulVec, dotProduct, Function.comp, Matrix.transpose_apply]
      rw [← Finset.sum_sub_distrib]
      simp_rw [← sub_mul, hdiff, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      rfl
    have h2 : ∑ i, u i * x i = 0 := by simpa [x] using e2
    have h3 : ∑ i, x i = 0 := by simpa [x] using e3
    rw [h2, h3] at this
    linarith

lemma part2 (m n : ℕ) (X : Block m n) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (X - doubleCenter X).rank ≤ 2 ∧
      ∀ (C : Block m m) (D : Block n n), C.transpose = C → D.transpose = D →
        ∀ t : ℝ, |spectralCDF C D X t - spectralCDF C D (doubleCenter X) t| ≤
          4 / ((m : ℝ) + n) := by
  refine ⟨rank_part X, fun C D hC hD t => ?_⟩
  classical
  set u : Fin m → ℝ := fun i => (∑ l, X i l) / n
  set w : Fin n → ℝ := fun j => (∑ k, X k j) / m - (∑ k, ∑ l, X k l) / ((m : ℝ) * n)
  have h1 := count_adj hC hD X (doubleCenter X) u w (fun i j => diff_entry X i j) t
  have h2 := count_adj hC hD (doubleCenter X) X (-u) (-w)
    (fun i j => by have := diff_entry X i j; simp only [Pi.neg_apply, u, w]; linarith) t
  unfold spectralCDF
  rw [roots_count (adj_herm hC hD X), roots_count (adj_herm hC hD (doubleCenter X))]
  have hN : (0:ℝ) < m + n := by positivity
  rw [← sub_div, abs_div, abs_of_pos hN]
  apply div_le_div_of_nonneg_right _ hN.le
  have h1' := (Nat.cast_le (α := ℝ)).mpr h1
  have h2' := (Nat.cast_le (α := ℝ)).mpr h2
  push_cast at h1' h2'
  rw [abs_le]; constructor <;> linarith

lemma alg {m n : ℕ} (s : Block m n) (τ β γ d : ℝ) (hrow : ∀ i, ∑ j, s i j = 0)
    (hcol : ∀ j, ∑ i, s i j = 0) :
    ∑ i, ∑ j, ∑ k, ∑ l, s i j * s k l * (τ * (if i = k ∧ j = l then 1 else 0) +
      β * (if i = k then 1 else 0) + γ * (if j = l then 1 else 0) + d) =
      τ * ∑ i, ∑ j, s i j ^ 2 := by
  have e : ∀ i j k l, s i j * s k l * (τ * (if i = k ∧ j = l then 1 else 0) +
      β * (if i = k then 1 else 0) + γ * (if j = l then 1 else 0) + d) =
      τ * (if i = k ∧ j = l then s i j * s k l else 0) +
      β * (if i = k then s i j * s k l else 0) + γ * (if j = l then s i j * s k l else 0) +
      d * (s i j * s k l) := by
    intro i j k l; split_ifs <;> ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h2 : ∑ x : Fin m, ∑ x_1 : Fin n, ∑ x_2 : Fin n, s x x_1 * s x x_2 = 0 := by
    simp [← Finset.mul_sum, hrow]
  have h3 : ∑ x : Fin m, ∑ x_1 : Fin n, ∑ x_2 : Fin m, s x x_1 * s x_2 x_1 = 0 := by
    simp [← Finset.mul_sum, hcol]
  have h4 : ∑ i : Fin m, ∑ i_1 : Fin n, s i i_1 * ∑ i : Fin m, ∑ i_2 : Fin n, s i i_2 = 0 := by
    simp [hrow]
  simp [ite_and, sq, h2, h3, h4]

local instance matrixMeasurable' (m n : ℕ) : MeasurableSpace (Block m n) := matrixMeasurable m n

noncomputable def Zs {m n : ℕ} (s X : Block m n) : ℝ := ∑ i, ∑ j, s i j * X i j

lemma meas_vec {m n : ℕ} : Measurable (vectorize : Block m n → EuclideanSpace ℝ (Fin m × Fin n)) := by
  unfold vectorize; fun_prop

lemma meas_Zs {m n : ℕ} (s : Block m n) : Measurable (Zs s) := by
  unfold Zs; fun_prop

lemma inner_vec {m n : ℕ} (s X : Block m n) :
    inner ℝ (vectorize s) (vectorize X) = Zs s X := by
  simp [vectorize, Zs, PiLp.inner_apply, Fintype.sum_prod_type, mul_comm]

lemma memLp_coord {m n : ℕ} (μ : Measure (Block m n)) (hG : IsGaussian (μ.map vectorize))
    (i : Fin m) (j : Fin n) : MemLp (fun X : Block m n => X i j) 2 μ := by
  have h := IsGaussian.memLp_dual (μ.map vectorize) (EuclideanSpace.proj (i, j)) 2 (by simp)
  rw [memLp_map_measure_iff (by fun_prop) meas_vec.aemeasurable] at h
  exact h

lemma var_Zs {m n : ℕ} (μ : Measure (Block m n)) [IsProbabilityMeasure μ]
    (hG : IsGaussian (μ.map vectorize)) (a b c d : ℝ)
    (hcov : ∀ (i k : Fin m) (j l : Fin n),
      covariance (fun X => X i j) (fun X => X k l) μ =
        if i = k then (if j = l then a else b) else (if j = l then c else d))
    (s : Block m n) (hrow : ∀ i, ∑ j, s i j = 0) (hcol : ∀ j, ∑ i, s i j = 0) :
    Var[Zs s; μ] = (a - b - c + d) * ∑ i, ∑ j, s i j ^ 2 := by
  have hZ : Zs s = fun X => ∑ p : Fin m × Fin n, s p.1 p.2 * X p.1 p.2 := by
    funext X; simp [Zs, Fintype.sum_prod_type]
  have h1 : Var[fun X : Block m n => ∑ p : Fin m × Fin n, s p.1 p.2 * X p.1 p.2; μ] =
      ∑ p : Fin m × Fin n, ∑ q : Fin m × Fin n,
        cov[fun X : Block m n => s p.1 p.2 * X p.1 p.2,
          fun X : Block m n => s q.1 q.2 * X q.1 q.2; μ] :=
    variance_fun_sum (fun p => (memLp_coord μ hG p.1 p.2).const_mul (s p.1 p.2))
  have h2 : ∀ p q : Fin m × Fin n, cov[fun X : Block m n => s p.1 p.2 * X p.1 p.2,
      fun X : Block m n => s q.1 q.2 * X q.1 q.2; μ] =
      s p.1 p.2 * s q.1 q.2 * cov[fun X : Block m n => X p.1 p.2,
        fun X : Block m n => X q.1 q.2; μ] := by
    intro p q
    rw [covariance_const_mul_left (X := fun X : Block m n => X p.1 p.2),
      covariance_const_mul_right (Y := fun X : Block m n => X q.1 q.2)]
    ring
  rw [hZ, h1]
  simp_rw [h2, hcov]
  rw [← alg s (a - b - c + d) (b - d) (c - d) d hrow hcol]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> first | (exfalso; tauto) | ring1

lemma int_Zs {m n : ℕ} (μ : Measure (Block m n)) [IsProbabilityMeasure μ]
    (hG : IsGaussian (μ.map vectorize)) (mean : ℝ) (hmean : ∀ i j, (∫ X, X i j ∂μ) = mean)
    (s : Block m n) (hrow : ∀ i, ∑ j, s i j = 0) : ∫ X, Zs s X ∂μ = 0 := by
  have hI : ∀ i j, Integrable (fun X : Block m n => X i j) μ := fun i j =>
    (memLp_coord μ hG i j).integrable (by norm_num)
  have e : ∀ i, ∫ X, ∑ j, s i j * X i j ∂μ = ∑ j, s i j * mean := by
    intro i
    rw [integral_finsetSum (f := fun j (X : Block m n) => s i j * X i j) _
      (fun j _ => (hI i j).const_mul _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul (f := fun X : Block m n => X i j), hmean]
  unfold Zs
  rw [integral_finsetSum (f := fun i (X : Block m n) => ∑ j, s i j * X i j) _
    (fun i _ => integrable_finsetSum _ (fun j _ => (hI i j).const_mul _))]
  simp_rw [e, ← Finset.sum_mul, hrow]
  simp

lemma law_mu {m n : ℕ} (μ : Measure (Block m n)) [IsProbabilityMeasure μ]
    (hG : IsGaussian (μ.map vectorize)) (mean : ℝ) (hmean : ∀ i j, (∫ X, X i j ∂μ) = mean)
    (s : Block m n) (hrow : ∀ i, ∑ j, s i j = 0) :
    μ.map (Zs s) = gaussianReal 0 (Var[Zs s; μ]).toNNReal := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin m × Fin n)) := innerSL ℝ (vectorize s)
  have hcomp : Zs s = L ∘ vectorize := funext fun X => by simp [L, inner_vec]
  have h := IsGaussian.map_eq_gaussianReal (μ := μ.map vectorize) L
  rw [Measure.map_map (by fun_prop) meas_vec] at h
  rw [hcomp, h]
  congr 1
  · rw [integral_map meas_vec.aemeasurable (by fun_prop)]
    have := int_Zs μ hG mean hmean s hrow
    rw [hcomp] at this
    exact this
  · rw [variance_map (by fun_prop) meas_vec.aemeasurable]

lemma law_nu {m n : ℕ} (v : ℝ) (hv : 0 ≤ v) (s : Block m n) :
    (independentLaw m n v).map (Zs s) =
      gaussianReal 0 (v * ∑ i, ∑ j, s i j ^ 2).toNNReal := by
  have hV : 0 ≤ v * ∑ i, ∑ j, s i j ^ 2 := mul_nonneg hv (by positivity)
  have : IsProbabilityMeasure (independentLaw m n v) :=
    (inferInstance : IsProbabilityMeasure (Measure.pi (fun _ : Fin m =>
      Measure.pi fun _ : Fin n => gaussianReal 0 v.toNNReal) : Measure (Fin m → Fin n → ℝ)))
  have := Measure.isProbabilityMeasure_map (μ := independentLaw m n v) (meas_Zs s).aemeasurable
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_apply_real, integral_map (meas_Zs s).aemeasurable (by fun_prop),
    charFun_gaussianReal]
  have e : ∀ X : Block m n, Complex.exp (u * (Zs s X : ℝ) * Complex.I) =
      ∏ i, ∏ j, Complex.exp (u * ((s i j * X i j : ℝ) : ℂ) * Complex.I) := by
    intro X
    simp only [Zs, ← Complex.exp_sum]
    congr 1; push_cast; simp [Finset.mul_sum, Finset.sum_mul]
  simp_rw [e]
  have e2 : ∀ i, ∫ r : Fin n → ℝ, ∏ j, Complex.exp (u * ((s i j * r j : ℝ) : ℂ) * Complex.I)
      ∂(Measure.pi fun _ : Fin n => gaussianReal 0 v.toNNReal) =
      ∏ j, Complex.exp (-(v * (u * s i j) ^ 2 / 2) : ℝ) := by
    intro i
    rw [integral_fintype_prod_eq_prod
      (f := fun j (x : ℝ) => Complex.exp (u * ((s i j * x : ℝ) : ℂ) * Complex.I))]
    refine Finset.prod_congr rfl fun j _ => ?_
    have := charFun_gaussianReal (μ := 0) (v := v.toNNReal) (u * s i j)
    rw [charFun_apply_real] at this
    simp only [Real.coe_toNNReal v hv] at this
    calc ∫ x : ℝ, Complex.exp (u * ((s i j * x : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 v.toNNReal
        = ∫ x : ℝ, Complex.exp (((u * s i j : ℝ) : ℂ) * (x : ℂ) * Complex.I)
            ∂gaussianReal 0 v.toNNReal := by
          congr 1; funext x; push_cast; ring_nf
      _ = _ := this
      _ = _ := by congr 1; push_cast; ring
  have key : ∫ x : Fin m → Fin n → ℝ, ∏ i, ∏ j, Complex.exp (u * ((s i j * x i j : ℝ) : ℂ) * Complex.I)
      ∂(Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n => gaussianReal 0 v.toNNReal) =
      ∏ i, ∏ j, Complex.exp (-(v * (u * s i j) ^ 2 / 2) : ℝ) := by
    rw [integral_fintype_prod_eq_prod
      (f := fun i (r : Fin n → ℝ) => ∏ j, Complex.exp (u * ((s i j * r j : ℝ) : ℂ) * Complex.I))]
    exact Finset.prod_congr rfl fun i _ => e2 i
  unfold independentLaw
  refine (key : _).trans ?_
  simp_rw [← Complex.exp_sum]
  congr 1
  rw [Real.coe_toNNReal _ hV]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  rw [mul_zero, zero_mul, zero_sub, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma dc_expand {m n : ℕ} (X T : Block m n) :
    ∑ i, ∑ j, doubleCenter X i j * T i j =
      ∑ i, ∑ j, X i j * T i j - (∑ i, (∑ j, X i j) * (∑ j, T i j)) / n
        - (∑ j, (∑ i, X i j) * (∑ i, T i j)) / m
        + (∑ i, ∑ j, X i j) * (∑ i, ∑ j, T i j) / ((m : ℝ) * n) := by
  simp only [doubleCenter, sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have e1 : ∑ i, ∑ j, (∑ l, X i l) / (n : ℝ) * T i j = (∑ i, (∑ j, X i j) * (∑ j, T i j)) / n := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]; ring
  have e2 : ∑ i, ∑ j, (∑ k, X k j) / (m : ℝ) * T i j = (∑ j, (∑ i, X i j) * (∑ i, T i j)) / m := by
    rw [Finset.sum_comm, Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]; ring
  have e3 : ∑ i, ∑ j, (∑ k, ∑ l, X k l) / ((m : ℝ) * n) * T i j =
      (∑ i, ∑ j, X i j) * (∑ i, ∑ j, T i j) / ((m : ℝ) * n) := by
    simp_rw [← Finset.mul_sum]; ring
  rw [e1, e2, e3]

lemma dc_symm {m n : ℕ} (X T : Block m n) :
    Zs (doubleCenter X) T = Zs (doubleCenter T) X := by
  unfold Zs
  rw [dc_expand, dc_expand]
  simp only [mul_comm]

lemma inner_dc {m n : ℕ} (X : Block m n) (t : EuclideanSpace ℝ (Fin m × Fin n)) :
    inner ℝ (vectorize (doubleCenter X)) t = Zs (doubleCenter (fun i j => t (i, j))) X := by
  exact (inner_vec (doubleCenter X) (fun i j => t (i, j))).trans (dc_symm _ _)

lemma dc_row {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (T : Block m n) (i : Fin m) :
    ∑ j, doubleCenter T i j = 0 := by
  simp only [doubleCenter, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
  rw [Finset.sum_comm (f := fun x y => T y x)]
  field_simp
  ring

lemma dc_col {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (T : Block m n) (j : Fin n) :
    ∑ i, doubleCenter T i j = 0 := by
  simp only [doubleCenter, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
  field_simp
  ring

def unvec {m n : ℕ} (v : EuclideanSpace ℝ (Fin m × Fin n)) : Block m n := fun i j => v (i, j)

lemma meas_unvec {m n : ℕ} : Measurable (unvec : EuclideanSpace ℝ (Fin m × Fin n) → Block m n) := by
  unfold unvec; fun_prop

lemma meas_dc {m n : ℕ} : Measurable (doubleCenter : Block m n → Block m n) := by
  unfold doubleCenter; fun_prop

lemma charFun_dc {m n : ℕ} (ρ : Measure (Block m n)) (t : EuclideanSpace ℝ (Fin m × Fin n)) :
    charFun (ρ.map (vectorize ∘ doubleCenter)) t =
      charFun (ρ.map (Zs (doubleCenter (unvec t)))) 1 := by
  rw [charFun_apply, charFun_apply_real, integral_map (meas_vec.comp meas_dc).aemeasurable (by fun_prop),
    integral_map (meas_Zs _).aemeasurable (by fun_prop)]
  congr 1; funext X
  simp only [Function.comp_apply, inner_dc, Complex.ofReal_one, one_mul]
  rfl

lemma part1 (m n : ℕ) (μ : Measure (Block m n)) [IsProbabilityMeasure μ]
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hG : IsGaussian (μ.map vectorize))
    (mean a b c d : ℝ) (hmean : ∀ i j, (∫ X, X i j ∂μ) = mean)
    (hcov : ∀ (i k : Fin m) (j l : Fin n),
      covariance (fun X => X i j) (fun X => X k l) μ =
        if i = k then (if j = l then a else b) else (if j = l then c else d)) :
    0 ≤ a - b - c + d ∧
      μ.map doubleCenter = (independentLaw m n (a - b - c + d)).map doubleCenter := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hτ : 0 ≤ a - b - c + d := by
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    let j0 : Fin n := ⟨0, by omega⟩
    let j1 : Fin n := ⟨1, by omega⟩
    have hi : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have hj : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
    let f : Fin m → ℝ := fun i => (if i = i0 then 1 else 0) - (if i = i1 then 1 else 0)
    let g : Fin n → ℝ := fun j => (if j = j0 then 1 else 0) - (if j = j1 then 1 else 0)
    let s : Block m n := fun i j => f i * g j
    have hf : ∑ i, f i = 0 := by simp [f, Finset.sum_sub_distrib]
    have hg : ∑ j, g j = 0 := by simp [g, Finset.sum_sub_distrib]
    have hrow : ∀ i, ∑ j, s i j = 0 := fun i => by
      simp only [s]; rw [← Finset.mul_sum, hg, mul_zero]
    have hcol : ∀ j, ∑ i, s i j = 0 := fun j => by
      simp only [s]; rw [← Finset.sum_mul, hf, zero_mul]
    have hS : 0 < ∑ i, ∑ j, s i j ^ 2 := by
      have h00 : s i0 j0 = 1 := by simp [s, f, g, hi, hj]
      have : s i0 j0 ^ 2 ≤ ∑ i, ∑ j, s i j ^ 2 := by
        calc s i0 j0 ^ 2 ≤ ∑ j, s i0 j ^ 2 :=
              Finset.single_le_sum (f := fun j => s i0 j ^ 2) (fun j _ => sq_nonneg _)
                (Finset.mem_univ j0)
          _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ j, s i j ^ 2)
                (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i0)
      rw [h00] at this; linarith
    have hv := var_Zs μ hG a b c d hcov s hrow hcol
    have := variance_nonneg (Zs s) μ
    by_contra hneg
    push Not at hneg
    have : (a - b - c + d) * ∑ i, ∑ j, s i j ^ 2 < 0 := mul_neg_of_neg_of_pos hneg hS
    linarith
  refine ⟨hτ, ?_⟩
  set ν := independentLaw m n (a - b - c + d)
  have : IsProbabilityMeasure ν :=
    (inferInstance : IsProbabilityMeasure (Measure.pi (fun _ : Fin m =>
      Measure.pi fun _ : Fin n => gaussianReal 0 (a - b - c + d).toNNReal) :
        Measure (Fin m → Fin n → ℝ)))
  have hΦ : Measurable (vectorize ∘ doubleCenter : Block m n → _) := meas_vec.comp meas_dc
  have := Measure.isProbabilityMeasure_map (μ := μ) hΦ.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := ν) hΦ.aemeasurable
  have key : μ.map (vectorize ∘ doubleCenter) = ν.map (vectorize ∘ doubleCenter) := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_dc, charFun_dc]
    congr 1
    rw [law_mu μ hG mean hmean _ (dc_row hm0 hn0 _), law_nu _ hτ,
      var_Zs μ hG a b c d hcov _ (dc_row hm0 hn0 _) (dc_col hm0 hn0 _)]
  have hcomp : (doubleCenter : Block m n → Block m n) = unvec ∘ (vectorize ∘ doubleCenter) := rfl
  rw [hcomp, ← Measure.map_map meas_unvec hΦ, ← Measure.map_map meas_unvec hΦ, key]

end OMA.S_mo_269642

theorem OMA.solution : type_of% @OMA.S_mo_269642.main := by
  refine ⟨fun m n μ _ hm hn hG mean variance sameRow sameColumn disjoint hmean hcov =>
    OMA.S_mo_269642.part1 m n μ hm hn hG mean variance sameRow sameColumn disjoint hmean hcov,
    fun m n X hm hn => OMA.S_mo_269642.part2 m n X hm hn⟩


