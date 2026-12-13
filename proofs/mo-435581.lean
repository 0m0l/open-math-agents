import OMAStatements.S_mo_435581
import Mathlib

namespace MO435581Proof

open OMA.S_mo_435581 Filter Topology MeasureTheory Matrix
open scoped BigOperators RealInnerProductSpace Polynomial

/-! ### Section 1: Spectral and Courant–Fischer utilities -/

private def quadForm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, v i * A i j * v j

private def normSq {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, (v i) ^ 2

private lemma normSq_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ normSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma normSq_pos_of_ne_zero {m : ℕ} {v : EuclideanSpace ℝ (Fin m)} (hv : v ≠ 0) :
    0 < normSq v.ofLp := by
  have hnorm : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have heq : ‖v‖ ^ 2 = normSq v.ofLp := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [normSq, Real.norm_eq_abs, sq_abs]
  linarith

private lemma inner_toEuclideanLin_eq_quadForm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    ⟪v, Matrix.toEuclideanLin A v⟫ = quadForm A v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.toLpLin_apply, Matrix.mulVec, quadForm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma spectral_expand {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℝ (Fin m)) :
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    let b := hT.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin m))
    normSq v.ofLp = ∑ i : Fin (Fintype.card (Fin m)), (⟪b i, v⟫) ^ 2 ∧
    quadForm A v.ofLp =
      ∑ i : Fin (Fintype.card (Fin m)), hA.eigenvalues₀ i * (⟪b i, v⟫) ^ 2 := by
  intro hT b
  have hv : v = ∑ i, ⟪b i, v⟫ • b i := (b.sum_repr' v).symm
  have hnorm : normSq v.ofLp = ∑ i, (⟪b i, v⟫) ^ 2 := by
    have h1 : ‖v‖ ^ 2 = normSq v.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [normSq, Real.norm_eq_abs, sq_abs]
    rw [← h1]
    have h2 : ‖b.repr v‖ ^ 2 = ‖v‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
    rw [← h2, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs, OrthonormalBasis.repr_apply_apply]
  have hquad : quadForm A v.ofLp = ∑ i, hA.eigenvalues₀ i * (⟪b i, v⟫) ^ 2 := by
    rw [← inner_toEuclideanLin_eq_quadForm]
    conv_lhs => rw [hv]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    rw [Finset.sum_eq_single i]
    · rw [map_smul, hT.apply_eigenvectorBasis, inner_smul_left, inner_smul_right,
        inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
      simp only [conj_trivial, one_pow, mul_one]
      change ⟪b i, v⟫ * (⟪b i, v⟫ * (hA.eigenvalues₀ i)) = hA.eigenvalues₀ i * ⟪b i, v⟫ ^ 2
      ring
    · intro k _ hki
      rw [map_smul, hT.apply_eigenvectorBasis, inner_smul_left, inner_smul_right,
        inner_smul_right, b.orthonormal.2 hki.symm]
      simp
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  exact ⟨hnorm, hquad⟩

private lemma exists_ne_zero_ker_of_finrank_lt {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (L : V →ₗ[ℝ] W) (hlt : Module.finrank ℝ W < Module.finrank ℝ V) :
    ∃ v : V, v ≠ 0 ∧ L v = 0 := by
  have hker : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ W :=
      Submodule.finrank_le _
    omega
  have hne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨v, hv_ne, hv_mem⟩

private lemma le_eigenvalues₀_of_subspace {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (j : Fin (Fintype.card (Fin m)))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin m))) (hdim : j.val < Module.finrank ℝ V)
    {c : ℝ} (hbound : ∀ v ∈ V, c * normSq v.ofLp ≤ quadForm A v.ofLp) :
    c ≤ hA.eigenvalues₀ j := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hT.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin m))
  let L : V →ₗ[ℝ] (Fin j.val → ℝ) :=
    { toFun := fun v k => ⟪b ⟨k.val, lt_trans k.isLt j.isLt⟩, v.1⟫
      map_add' := fun x y => by ext k; simp [inner_add_right]
      map_smul' := fun r x => by ext k; simp [inner_smul_right] }
  have hlt : Module.finrank ℝ (Fin j.val → ℝ) < Module.finrank ℝ V := by
    simpa [Module.finrank_pi] using hdim
  obtain ⟨⟨v, hvV⟩, hv_ne_sub, hLv⟩ := exists_ne_zero_ker_of_finrank_lt L hlt
  have hv_ne : v ≠ 0 := fun h => hv_ne_sub (Subtype.ext h)
  have hzero : ∀ i : Fin (Fintype.card (Fin m)), i < j → ⟪b i, v⟫ = 0 := by
    intro i hi
    have := congr_fun hLv ⟨i.val, hi⟩
    simpa [L] using this
  obtain ⟨hnorm, hquad⟩ := spectral_expand hA v
  have hle : quadForm A v.ofLp ≤ hA.eigenvalues₀ j * normSq v.ofLp := by
    rw [hquad, hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hij : i < j
    · have hz : ⟪b i, v⟫ = 0 := hzero i hij
      change hA.eigenvalues₀ i * ⟪b i, v⟫ ^ 2 ≤ hA.eigenvalues₀ j * ⟪b i, v⟫ ^ 2
      rw [hz]
      simp
    · have hji : j ≤ i := not_lt.mp hij
      exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hji) (sq_nonneg _)
  have hc := hbound v hvV
  have hpos : 0 < normSq v.ofLp := normSq_pos_of_ne_zero hv_ne
  nlinarith

private lemma eigenvalues₀_le_of_ker {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (j : Fin (Fintype.card (Fin m)))
    {r : ℕ} (hr : r ≤ j.val)
    (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] (Fin r → ℝ))
    {c : ℝ} (hbound : ∀ v : EuclideanSpace ℝ (Fin m), L v = 0 → quadForm A v.ofLp ≤ c * normSq v.ofLp) :
    hA.eigenvalues₀ j ≤ c := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hT.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin m))
  let f : Fin (j.val + 1) → EuclideanSpace ℝ (Fin m) :=
    fun k => b ⟨k.val, Nat.lt_of_lt_of_le k.isLt j.isLt⟩
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℝ (Set.range f)
  have hli : LinearIndependent ℝ f := by
    have hinj : Function.Injective (fun k : Fin (j.val + 1) =>
        (⟨k.val, Nat.lt_of_lt_of_le k.isLt j.isLt⟩ : Fin (Fintype.card (Fin m)))) := by
      intro x y hxy
      exact Fin.ext (by simpa [Fin.ext_iff] using hxy)
    exact b.toBasis.linearIndependent.comp _ hinj
  have hdimV : Module.finrank ℝ V = j.val + 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hlt : Module.finrank ℝ (Fin r → ℝ) < Module.finrank ℝ V := by
    rw [Module.finrank_pi, Fintype.card_fin, hdimV]
    omega
  obtain ⟨⟨v, hvV⟩, hv_ne_sub, hLv⟩ :=
    exists_ne_zero_ker_of_finrank_lt (L.comp V.subtype) hlt
  have hv_ne : v ≠ 0 := fun h => hv_ne_sub (Subtype.ext h)
  have hzero : ∀ i : Fin (Fintype.card (Fin m)), j < i → ⟪b i, v⟫ = 0 := by
    intro i hi
    refine Submodule.span_induction (p := fun w _ => ⟪b i, w⟫ = 0) ?_ ?_ ?_ ?_ hvV
    · rintro _ ⟨k, rfl⟩
      have hne : i ≠ ⟨k.val, Nat.lt_of_lt_of_le k.isLt j.isLt⟩ := by
        intro heq
        have : i.val = k.val := congr_arg Fin.val heq
        omega
      exact b.orthonormal.2 hne
    · simp
    · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
    · intro a x _ hx; rw [inner_smul_right, hx, mul_zero]
  obtain ⟨hnorm, hquad⟩ := spectral_expand hA v
  have hge : hA.eigenvalues₀ j * normSq v.ofLp ≤ quadForm A v.ofLp := by
    rw [hquad, hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hji : j < i
    · have hz : ⟪b i, v⟫ = 0 := hzero i hji
      change hA.eigenvalues₀ j * ⟪b i, v⟫ ^ 2 ≤ hA.eigenvalues₀ i * ⟪b i, v⟫ ^ 2
      rw [hz]
      simp
    · have hij : i ≤ j := not_lt.mp hji
      exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hij) (sq_nonneg _)
  have hc := hbound v hLv
  have hpos : 0 < normSq v.ofLp := normSq_pos_of_ne_zero hv_ne
  nlinarith

private lemma sum_eigenvalues₀_eq_trace {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) :
    ∑ i : Fin (Fintype.card (Fin m)), hA.eigenvalues₀ i = A.trace := by
  rw [hA.trace_eq_sum_eigenvalues]
  simp only [Matrix.IsHermitian.eigenvalues, RCLike.ofReal_real_eq_id, id_eq]
  exact (Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))).symm
    hA.eigenvalues₀).symm

/-! ### Section 2: Exponential integral representation and Part 1 -/

private lemma integral_Ioi_exp_neg_mul {c a : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => Real.exp (-c * t)) (Set.Ioi a) volume ∧
    ∫ t in Set.Ioi a, Real.exp (-c * t) = Real.exp (-c * a) / c := by
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-c * t)) (Set.Ioi a) volume :=
    integrableOn_exp_mul_Ioi (by linarith) a
  refine ⟨hint, ?_⟩
  have hderiv : ∀ x ∈ Set.Ici a,
      HasDerivAt (fun t : ℝ => -Real.exp (-c * t) / c) (Real.exp (-c * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -c * t) (-c) x := by
      simpa using (hasDerivAt_id x).const_mul (-c)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-c * t)) (Real.exp (-c * x) * (-c)) x :=
      h1.exp
    have h3 : HasDerivAt (fun t : ℝ => -Real.exp (-c * t) / c)
        (-(Real.exp (-c * x) * (-c)) / c) x := (h2.neg).div_const c
    have hsimp : -(Real.exp (-c * x) * (-c)) / c = Real.exp (-c * x) := by
      field_simp [ne_of_gt hc]
    rwa [hsimp] at h3
  have htend : Tendsto (fun t : ℝ => -Real.exp (-c * t) / c) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ => -c * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    have hexp : Tendsto (fun t : ℝ => Real.exp (-c * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hmul
    simpa using (hexp.neg).div_const c
  have heval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [heval]
  ring

private lemma integral_Ioc_exp_neg_mul {c a b : ℝ} (hc : 0 < c) (hab : a ≤ b) :
    ∫ t in Set.Ioc a b, Real.exp (-c * t) = (Real.exp (-c * a) - Real.exp (-c * b)) / c := by
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => -Real.exp (-c * t) / c) (Real.exp (-c * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -c * t) (-c) x := by
      simpa using (hasDerivAt_id x).const_mul (-c)
    have h2 := ((h1.exp).neg).div_const c
    have hsimp : -(Real.exp (-c * x) * (-c)) / c = Real.exp (-c * x) := by
      field_simp [ne_of_gt hc]
    rwa [hsimp] at h2
  have hint : IntervalIntegrable (fun t : ℝ => Real.exp (-c * t)) volume a b :=
    (Continuous.intervalIntegrable (by fun_prop) a b)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma quadForm_cauchy_eq_integral {m : ℕ} (y : Fin m → ℝ) (hy : ∀ i, 0 < y i)
    (v : Fin m → ℝ) :
    quadForm (fun i j => 1 / (y i + y j)) v =
      ∫ t in Set.Ioi (0 : ℝ), (∑ i : Fin m, v i * Real.exp (-y i * t)) ^ 2 := by
  have hexpand : ∀ t : ℝ,
      (∑ i : Fin m, v i * Real.exp (-y i * t)) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, v i * v j * Real.exp (-(y i + y j) * t) := by
    intro t
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hexp : Real.exp (-y i * t) * Real.exp (-y j * t) = Real.exp (-(y i + y j) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      v i * Real.exp (-y i * t) * (v j * Real.exp (-y j * t))
          = v i * v j * (Real.exp (-y i * t) * Real.exp (-y j * t)) := by ring
      _ = v i * v j * Real.exp (-(y i + y j) * t) := by rw [hexp]
  simp_rw [hexpand]
  have hint_ij : ∀ i j : Fin m,
      IntegrableOn (fun t : ℝ => v i * v j * Real.exp (-(y i + y j) * t)) (Set.Ioi 0) volume :=
    fun i j => (integral_Ioi_exp_neg_mul (add_pos (hy i) (hy j))).1.const_mul (v i * v j)
  rw [MeasureTheory.integral_finsetSum _ (fun i _ =>
    MeasureTheory.integrable_finsetSum _ (fun j _ => hint_ij i j))]
  simp only [quadForm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_finsetSum _ (fun j _ => hint_ij i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MeasureTheory.integral_const_mul, (integral_Ioi_exp_neg_mul (add_pos (hy i) (hy j))).2]
  simp only [mul_zero, Real.exp_zero]
  ring

private lemma quadForm_cauchy_nonneg {m : ℕ} (y : Fin m → ℝ) (hy : ∀ i, 0 < y i)
    (v : Fin m → ℝ) :
    0 ≤ quadForm (fun i j => 1 / (y i + y j)) v := by
  rw [quadForm_cauchy_eq_integral y hy v]
  exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _

private lemma sectionMatrix_isHermitian (x : ℕ → ℝ) (N : ℕ) :
    (sectionMatrix x N).IsHermitian := by
  ext i j
  simp [sectionMatrix, Matrix.conjTranspose_apply, add_comm]

private lemma sectionEigen_nonneg (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) (N j : ℕ) :
    0 ≤ sectionEigen x N j := by
  unfold sectionEigen
  split_ifs with h
  · let hA := sectionMatrix_isHermitian x N
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    let b := hT.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin (N + 1)))
    let idx : Fin (Fintype.card (Fin (N + 1))) := ⟨j, by simpa using Nat.lt_succ_of_le h⟩
    let hv := b idx
    have hq : 0 ≤ quadForm (sectionMatrix x N) hv.ofLp :=
      quadForm_cauchy_nonneg (fun i : Fin (N + 1) => x i.val) (fun i => hx i.val) hv.ofLp
    have hsp := (spectral_expand hA hv).2
    have horth : ∀ i : Fin (Fintype.card (Fin (N + 1))),
        ⟪b i, hv⟫ = if i = idx then 1 else 0 := by
      intro i
      dsimp only [hv]
      split_ifs with heq
      · subst heq
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 idx]
        norm_num
      · exact b.orthonormal.2 heq
    have hval : quadForm (sectionMatrix x N) hv.ofLp = hA.eigenvalues₀ idx := by
      rw [hsp]
      change (∑ i : Fin (Fintype.card (Fin (N + 1))), hA.eigenvalues₀ i * ⟪b i, hv⟫ ^ 2) =
        hA.eigenvalues₀ idx
      simp [horth]
    change 0 ≤ hA.eigenvalues₀ idx
    linarith [hval, hq]
  · exact le_rfl

private lemma sectionEigen_step_mono (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) (N j : ℕ) :
    sectionEigen x N j ≤ sectionEigen x (N + 1) j := by
  by_cases hj : j ≤ N
  · have hj' : j ≤ N + 1 := Nat.le_succ_of_le hj
    unfold sectionEigen
    rw [dif_pos hj, dif_pos hj']
    let hA := sectionMatrix_isHermitian x N
    let hA' := sectionMatrix_isHermitian x (N + 1)
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    let b := hT.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin (N + 1)))
    let pad : EuclideanSpace ℝ (Fin (N + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (N + 2)) :=
      { toFun := fun v => WithLp.toLp 2 (fun i : Fin (N + 2) =>
          if h : i.val < N + 1 then v.ofLp ⟨i.val, h⟩ else 0)
        map_add' := fun u v => by
          ext i; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp
        map_smul' := fun r u => by
          ext i; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> simp }
    have hpad_inj : Function.Injective pad := by
      intro u v huv
      ext i
      have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin (N + 2)) => w.ofLp i.castSucc) huv
      have hlt : i.castSucc.val < N + 1 := i.isLt
      simp only [pad, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hlt] at h1
      exact h1
    have hpad_norm : ∀ u : EuclideanSpace ℝ (Fin (N + 1)), normSq (pad u).ofLp = normSq u.ofLp := by
      intro u
      unfold normSq
      rw [Fin.sum_univ_castSucc]
      have hlast : (pad u).ofLp (Fin.last (N + 1)) = 0 := by
        simp [pad]
      rw [hlast]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hval : (pad u).ofLp i.castSucc = u.ofLp i := by
        simp only [pad, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_castSucc, dif_pos i.isLt]
      rw [hval]
    have hpad_quad : ∀ u : EuclideanSpace ℝ (Fin (N + 1)),
        quadForm (sectionMatrix x (N + 1)) (pad u).ofLp = quadForm (sectionMatrix x N) u.ofLp := by
      intro u
      unfold quadForm
      rw [Fin.sum_univ_castSucc]
      have hlast : (pad u).ofLp (Fin.last (N + 1)) = 0 := by simp [pad]
      rw [hlast]
      simp only [zero_mul, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_castSucc, hlast]
      simp only [mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hi : (pad u).ofLp i.castSucc = u.ofLp i := by
        simp only [pad, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_castSucc, dif_pos i.isLt]
      have hk : (pad u).ofLp k.castSucc = u.ofLp k := by
        simp only [pad, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_castSucc, dif_pos k.isLt]
      rw [hi, hk]
      rfl
    let f : Fin (j + 1) → EuclideanSpace ℝ (Fin (N + 1)) :=
      fun k => b ⟨k.val, by simpa using Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_succ hj)⟩
    let V0 : Submodule ℝ (EuclideanSpace ℝ (Fin (N + 1))) := Submodule.span ℝ (Set.range f)
    have hli : LinearIndependent ℝ f := by
      have hinj : Function.Injective (fun k : Fin (j + 1) =>
          (⟨k.val, by simpa using Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_succ hj)⟩ :
            Fin (Fintype.card (Fin (N + 1))))) := by
        intro a c hac; exact Fin.ext (by simpa [Fin.ext_iff] using hac)
      exact b.toBasis.linearIndependent.comp _ hinj
    have hdimV0 : Module.finrank ℝ V0 = j + 1 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin (N + 2))) := V0.map pad
    have hdimV : j < Module.finrank ℝ V := by
      have hdim_eq : Module.finrank ℝ V = Module.finrank ℝ V0 :=
        (Submodule.equivMapOfInjective pad hpad_inj V0).finrank_eq.symm
      rw [hdim_eq, hdimV0]
      omega
    refine le_eigenvalues₀_of_subspace hA' ⟨j, by simpa using Nat.lt_succ_of_le hj'⟩ V hdimV ?_
    rintro _ ⟨u, huV0, rfl⟩
    rw [hpad_norm, hpad_quad]
    have hzero : ∀ i : Fin (Fintype.card (Fin (N + 1))),
        ⟨j, by simpa using Nat.lt_succ_of_le hj⟩ < i → ⟪b i, u⟫ = 0 := by
      intro i hi
      refine Submodule.span_induction (p := fun w _ => ⟪b i, w⟫ = 0) ?_ ?_ ?_ ?_ huV0
      · rintro _ ⟨k, rfl⟩
        have hne : i ≠ ⟨k.val, by simpa using Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_succ hj)⟩ := by
          intro heq
          have : i.val = k.val := congr_arg Fin.val heq
          have hlt : j < i.val := hi
          omega
        exact b.orthonormal.2 hne
      · simp
      · intro a c _ _ ha hc; rw [inner_add_right, ha, hc, add_zero]
      · intro r a _ ha; rw [inner_smul_right, ha, mul_zero]
    obtain ⟨hnorm, hquad⟩ := spectral_expand hA u
    rw [hquad, hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hji : (⟨j, by simpa using Nat.lt_succ_of_le hj⟩ : Fin (Fintype.card (Fin (N + 1)))) < i
    · have hz : ⟪b i, u⟫ = 0 := hzero i hji
      change hA.eigenvalues₀ ⟨j, _⟩ * ⟪b i, u⟫ ^ 2 ≤ hA.eigenvalues₀ i * ⟪b i, u⟫ ^ 2
      rw [hz]
      simp
    · have hij : i ≤ ⟨j, by simpa using Nat.lt_succ_of_le hj⟩ := not_lt.mp hji
      exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hij) (sq_nonneg _)
  · have hzero : sectionEigen x N j = 0 := by unfold sectionEigen; rw [dif_neg hj]
    rw [hzero]
    exact sectionEigen_nonneg x hx (N + 1) j

private lemma sectionEigen_monotone (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) (j : ℕ) :
    Monotone (fun N => sectionEigen x N j) :=
  monotone_nat_of_le_succ fun N => sectionEigen_step_mono x hx N j

private lemma sum_sectionEigen_eq_trace (x : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), sectionEigen x N j =
      ∑ i ∈ Finset.range (N + 1), 1 / (2 * x i) := by
  let hA := sectionMatrix_isHermitian x N
  have h1 : ∑ j ∈ Finset.range (N + 1), sectionEigen x N j =
      ∑ i : Fin (Fintype.card (Fin (N + 1))), hA.eigenvalues₀ i := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => sectionEigen x N j) (N + 1)]
    let e : Fin (N + 1) ≃ Fin (Fintype.card (Fin (N + 1))) :=
      Fintype.equivOfCardEq (by simp)
    refine Finset.sum_equiv (Fin.castOrderIso (Fintype.card_fin (N + 1)).symm).toEquiv
      (by simp) ?_
    intro k _
    have hkle : k.val ≤ N := Nat.lt_succ_iff.mp k.isLt
    simp only [sectionEigen, dif_pos hkle]
    rfl
  rw [h1, sum_eigenvalues₀_eq_trace hA, Matrix.trace]
  rw [← Fin.sum_univ_eq_sum_range (fun i => 1 / (2 * x i)) (N + 1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag, sectionMatrix]
  ring

private lemma sum_sectionEigen_le_tsum (x : ℕ → ℝ) (hx : ∀ i, 0 < x i)
    (hsum : Summable (fun i => 1 / x i)) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), sectionEigen x N j ≤ (1 / 2) * ∑' i, 1 / x i := by
  rw [sum_sectionEigen_eq_trace]
  have hrew : ∑ i ∈ Finset.range (N + 1), 1 / (2 * x i) =
      (1 / 2) * ∑ i ∈ Finset.range (N + 1), 1 / x i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hrew]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact hsum.sum_le_tsum (Finset.range (N + 1)) fun i _ => div_nonneg zero_le_one (le_of_lt (hx i))

private lemma sectionEigen_le_tsum (x : ℕ → ℝ) (hx : ∀ i, 0 < x i)
    (hsum : Summable (fun i => 1 / x i)) (N j : ℕ) :
    sectionEigen x N j ≤ (1 / 2) * ∑' i, 1 / x i := by
  by_cases hj : j ≤ N
  · have hmem : j ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have h1 : sectionEigen x N j ≤ ∑ k ∈ Finset.range (N + 1), sectionEigen x N k :=
      Finset.single_le_sum (fun k _ => sectionEigen_nonneg x hx N k) hmem
    exact le_trans h1 (sum_sectionEigen_le_tsum x hx hsum N)
  · have hzero : sectionEigen x N j = 0 := by unfold sectionEigen; rw [dif_neg hj]
    rw [hzero]
    have hts : 0 ≤ ∑' i, 1 / x i := tsum_nonneg fun i => div_nonneg zero_le_one (le_of_lt (hx i))
    positivity

private lemma part1 (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) (_hmono : StrictMono x)
    (hsum : Summable (fun i => 1 / x i)) :
    (∀ j, Tendsto (fun N => sectionEigen x N j) atTop (𝓝 (limitingEigen x j))) ∧
    Summable (limitingEigen x) := by
  have hbdd : ∀ j, BddAbove (Set.range fun N => sectionEigen x N j) := by
    intro j
    refine ⟨(1 / 2) * ∑' i, 1 / x i, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact sectionEigen_le_tsum x hx hsum N j
  have htend : ∀ j, Tendsto (fun N => sectionEigen x N j) atTop (𝓝 (limitingEigen x j)) := by
    intro j
    exact tendsto_atTop_ciSup (sectionEigen_monotone x hx j) (hbdd j)
  refine ⟨htend, ?_⟩
  have hnonneg : ∀ j, 0 ≤ limitingEigen x j := fun j =>
    le_trans (sectionEigen_nonneg x hx 0 j) (le_ciSup (hbdd j) 0)
  refine summable_of_sum_range_le hnonneg (c := (1 / 2) * ∑' i, 1 / x i) ?_
  intro M
  have hsum_tend : Tendsto (fun N => ∑ j ∈ Finset.range M, sectionEigen x N j) atTop
      (𝓝 (∑ j ∈ Finset.range M, limitingEigen x j)) :=
    tendsto_finsetSum _ fun j _ => htend j
  refine le_of_tendsto hsum_tend ?_
  filter_upwards [Filter.eventually_ge_atTop M] with N hNM
  have hsub : Finset.range M ⊆ Finset.range (N + 1) :=
    Finset.range_mono (Nat.le_succ_of_le hNM)
  have hle1 : ∑ j ∈ Finset.range M, sectionEigen x N j ≤
      ∑ j ∈ Finset.range (N + 1), sectionEigen x N j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => sectionEigen_nonneg x hx N k
  exact le_trans hle1 (sum_sectionEigen_le_tsum x hx hsum N)

/-! ### Section 3: Part 2A — Exponential upper bound for `squareNodes` -/

private lemma squareNodes_pos (n : ℕ) : 0 < squareNodes n := by
  unfold squareNodes
  positivity

private lemma squareNodes_strictMono : StrictMono squareNodes := by
  intro a b hab
  unfold squareNodes
  have h : (a : ℝ) + 1 < (b : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right hab 1
  nlinarith

private lemma squareNodes_summable : Summable (fun i => 1 / squareNodes i) := by
  have h2 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hshift := h2.comp_injective Nat.succ_injective
  simpa [squareNodes, Function.comp_def, Nat.cast_succ] using hshift

private lemma sum_inv_two_sq_le_one (N : ℕ) :
    ∑ k : Fin (N + 1), 1 / (2 * squareNodes k.val) ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => 1 / (2 * squareNodes k))]
  have hterm : ∀ k : ℕ, 1 / (2 * squareNodes k) ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
    intro k
    unfold squareNodes
    have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hsub : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) = 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      field_simp [ne_of_gt h1, ne_of_gt h2]
      ring
    rw [hsub]
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith
  have htel : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
      1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  calc
    ∑ k ∈ Finset.range (N + 1), 1 / (2 * squareNodes k)
        ≤ ∑ k ∈ Finset.range (N + 1), (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) :=
          Finset.sum_le_sum fun k _ => hterm k
    _ = 1 - 1 / (((N + 1 : ℕ) : ℝ) + 1) := htel (N + 1)
    _ ≤ 1 := by
          have : 0 ≤ 1 / (((N + 1 : ℕ) : ℝ) + 1) := by positivity
          linarith

private lemma sum_inv_two_sq_tail_le (N L : ℕ) (hL : 1 ≤ L) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => L < k.val + 1),
      1 / (2 * squareNodes k.val) ≤ 1 / (2 * (L : ℝ)) := by
  have hsub : (Finset.univ.filter (fun k : Fin (N + 1) => L < k.val + 1)).sum
      (fun k => 1 / (2 * squareNodes k.val)) ≤
      ∑ k ∈ Finset.Ico L (N + 1), 1 / (2 * squareNodes k) := by
    have h1 : ∀ k : Fin (N + 1), L < k.val + 1 → k.val ∈ Finset.Ico L (N + 1) := by
      intro k hk; exact Finset.mem_Ico.mpr ⟨by omega, k.isLt⟩
    have hsum1 : ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => L < k.val + 1),
        1 / (2 * squareNodes k.val) =
        ∑ k ∈ (Finset.univ.filter (fun k : Fin (N + 1) => L < k.val + 1)).image Fin.val,
          1 / (2 * squareNodes k) := by
      rw [Finset.sum_image]
      intro a _ b _ hab; exact Fin.ext hab
    rw [hsum1]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => by
      have := squareNodes_pos k; positivity)
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    exact h1 k (Finset.mem_filter.mp hk).2
  refine le_trans hsub ?_
  by_cases hLN : L ≤ N + 1
  · have hterm : ∀ k ∈ Finset.Ico L (N + 1),
        1 / (2 * squareNodes k) ≤ (1 / 2) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
      intro k hk
      have hkL : 1 ≤ k := le_trans hL (Finset.mem_Ico.mp hk).1
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      unfold squareNodes
      have hsub2 : 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
        field_simp [ne_of_gt hkpos, ne_of_gt hk1pos]
        ring
      rw [hsub2]
      have hrew : (1 / 2 : ℝ) * (1 / ((k : ℝ) * ((k : ℝ) + 1))) =
          1 / (2 * ((k : ℝ) * ((k : ℝ) + 1))) := by field_simp
      rw [hrew]
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith
    calc
      ∑ k ∈ Finset.Ico L (N + 1), 1 / (2 * squareNodes k)
          ≤ ∑ k ∈ Finset.Ico L (N + 1), (1 / 2 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) :=
            Finset.sum_le_sum hterm
      _ = (1 / 2 : ℝ) * ∑ k ∈ Finset.Ico L (N + 1), (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
            rw [← Finset.mul_sum]
      _ = (1 / 2 : ℝ) * (1 / (L : ℝ) - 1 / ((N + 1 : ℕ) : ℝ)) := by
            congr 1
            have htel : ∀ d : ℕ,
                ∑ k ∈ Finset.Ico L (L + d), (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) =
                  1 / (L : ℝ) - 1 / ((L + d : ℕ) : ℝ) := by
              intro d
              induction d with
              | zero => simp
              | succ d ih =>
                rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right L d), ih]
                push_cast
                ring
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hLN
            rw [hd, htel d]
      _ ≤ 1 / (2 * (L : ℝ)) := by
            have : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
            have : (1 / 2 : ℝ) * (1 / (L : ℝ)) = 1 / (2 * (L : ℝ)) := by ring
            linarith
  · have hempty : Finset.Ico L (N + 1) = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    positivity

private lemma exp_neg_taylor_rem_bound :
    ∀ (d : ℕ) (u : ℝ), 0 ≤ u →
      |Real.exp (-u) - ∑ p ∈ Finset.range d, (-u) ^ p / (p.factorial : ℝ)| ≤
        u ^ d / (d.factorial : ℝ) := by
  intro d
  induction d with
  | zero =>
    intro u hu
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith)
  | succ d ih =>
    intro u hu
    let R : ℕ → ℝ → ℝ := fun k x =>
      Real.exp (-x) - ∑ p ∈ Finset.range k, (-x) ^ p / (p.factorial : ℝ)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) u, HasDerivAt (R (d + 1)) (-R d x) x := by
      intro x _
      have hexp : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_id x).neg.exp
      have hsum : HasDerivAt (fun y : ℝ => ∑ p ∈ Finset.range (d + 1), (-y) ^ p / (p.factorial : ℝ))
          (∑ p ∈ Finset.range d, -((-x) ^ p / (p.factorial : ℝ))) x := by
        have hfun_eq : (fun y : ℝ => ∑ p ∈ Finset.range (d + 1), (-y) ^ p / (p.factorial : ℝ)) =
            (fun y : ℝ => (∑ p ∈ Finset.range d, (-y) ^ (p + 1) / ((p + 1).factorial : ℝ)) + 1) := by
          ext y; rw [Finset.sum_range_succ']; simp
        rw [hfun_eq]
        have hterm : ∀ p ∈ Finset.range d,
            HasDerivAt (fun y : ℝ => (-y) ^ (p + 1) / ((p + 1).factorial : ℝ))
              (-((-x) ^ p / (p.factorial : ℝ))) x := by
          intro p _
          have hp1 : HasDerivAt (fun y : ℝ => (-y) ^ (p + 1))
              (((p + 1 : ℕ) : ℝ) * (-x) ^ p * (-1)) x :=
            ((hasDerivAt_id x).neg).pow (p + 1)
          have hp2 := hp1.div_const ((p + 1).factorial : ℝ)
          have hsimp : (((p + 1 : ℕ) : ℝ) * (-x) ^ p * (-1)) / ((p + 1).factorial : ℝ) =
              -((-x) ^ p / (p.factorial : ℝ)) := by
            rw [Nat.factorial_succ]
            push_cast
            have hne1 : ((p : ℝ) + 1) ≠ 0 := by positivity
            have hne2 : (p.factorial : ℝ) ≠ 0 := by positivity
            field_simp [hne1, hne2]
          rwa [hsimp] at hp2
        have hadd := (HasDerivAt.fun_sum hterm).add_const (1 : ℝ)
        simpa only [add_zero] using hadd
      have hsub := hexp.sub hsum
      have heq_d : -Real.exp (-x) - ∑ p ∈ Finset.range d, -((-x) ^ p / (p.factorial : ℝ)) = -R d x := by
        dsimp only [R]
        rw [Finset.sum_neg_distrib]
        ring
      rwa [heq_d] at hsub
    have hcont : Continuous (fun y : ℝ => -R d y) := by
      unfold R
      fun_prop
    have hR0 : R (d + 1) 0 = 0 := by
      simp [R, Finset.sum_range_succ']
    have hint : ∫ y in (0 : ℝ)..u, (-R d y) = R (d + 1) u := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 u), hR0,
        sub_zero]
    have habs : |R (d + 1) u| ≤ ∫ y in (0 : ℝ)..u, y ^ d / (d.factorial : ℝ) := by
      rw [← hint]
      have h1 : |∫ y in (0 : ℝ)..u, (-R d y)| ≤ ∫ y in (0 : ℝ)..u, |-R d y| :=
        intervalIntegral.abs_integral_le_integral_abs hu
      refine le_trans h1 ?_
      refine intervalIntegral.integral_mono_on hu (hcont.abs.intervalIntegrable 0 u)
        ((by fun_prop : Continuous fun y : ℝ => y ^ d / (d.factorial : ℝ)).intervalIntegrable 0 u) ?_
      intro y hy
      rw [abs_neg]
      exact ih y hy.1
    have hpow : ∫ y in (0 : ℝ)..u, y ^ d / (d.factorial : ℝ) = u ^ (d + 1) / ((d + 1).factorial : ℝ) := by
      rw [intervalIntegral.integral_div, integral_pow]
      rw [zero_pow (Nat.succ_ne_zero d), sub_zero, Nat.factorial_succ]
      push_cast
      have hne1 : ((d : ℝ) + 1) ≠ 0 := by positivity
      have hne2 : (d.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hne1, hne2]
    exact le_trans habs (le_of_eq hpow)

private lemma taylor_tail_exp_bound (M : ℕ) :
    ((M : ℝ) ^ (4 * M)) / ((4 * M).factorial : ℝ) ≤ Real.exp (-(M : ℝ)) := by
  by_cases hM : M = 0
  · subst hM; simp
  · let d : ℕ := 4 * M
    have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
    have hfact : (d : ℝ) ^ d / (d.factorial : ℝ) ≤ Real.exp (d : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hdpos) (d + 1)
      have hmem : d ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_self d)
      have hle : (d : ℝ) ^ d / (d.factorial : ℝ) ≤
          ∑ i ∈ Finset.range (d + 1), (d : ℝ) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i => (d : ℝ) ^ i / (i.factorial : ℝ))
          (fun _ _ => by positivity) hmem
      exact le_trans hle hsum
    have hMd : (M : ℝ) = (1 / 4 : ℝ) * (d : ℝ) := by
      dsimp [d]; push_cast; ring
    have hstep : (M : ℝ) ^ d / (d.factorial : ℝ) ≤ (Real.exp 1 / 4) ^ d := by
      calc
        (M : ℝ) ^ d / (d.factorial : ℝ)
            = (1 / 4 : ℝ) ^ d * ((d : ℝ) ^ d / (d.factorial : ℝ)) := by
              rw [hMd, mul_pow]; ring
        _ ≤ (1 / 4 : ℝ) ^ d * Real.exp (d : ℝ) :=
              mul_le_mul_of_nonneg_left hfact (by positivity)
        _ = (Real.exp 1 / 4) ^ d := by
              rw [show Real.exp (d : ℝ) = (Real.exp 1) ^ d by
                rw [← Real.exp_nat_mul, mul_one]]
              rw [div_pow, div_pow, one_pow, div_eq_mul_inv, div_eq_mul_inv]
              ring
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he4 : (Real.exp 1 / 4) ^ 4 ≤ Real.exp (-1) := by
      rw [Real.exp_neg]
      have h1 : (Real.exp 1 / 4) ^ 4 < (3 / 4 : ℝ) ^ 4 := by
        gcongr
      have h2 : (3 / 4 : ℝ) ^ 4 ≤ 1 / 3 := by norm_num
      have h3 : (1 / 3 : ℝ) ≤ (Real.exp 1)⁻¹ := by
        rw [one_div]
        exact inv_anti₀ (Real.exp_pos 1) (le_of_lt he1)
      linarith
    calc
      (M : ℝ) ^ d / (d.factorial : ℝ) ≤ (Real.exp 1 / 4) ^ (4 * M) := hstep
      _ = ((Real.exp 1 / 4) ^ 4) ^ M := by rw [pow_mul]
      _ ≤ (Real.exp (-1)) ^ M := pow_le_pow_left₀ (by positivity) he4 M
      _ = Real.exp (-(M : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring

private lemma poly_le_exp_linear (s : ℝ) (hs : 2000 ≤ s) :
    (s ^ 2 + s) * Real.exp (-s / 10) ≤ 1 / 2 := by
  have hx : 0 ≤ s / 10 := by linarith
  have hexp := Real.sum_le_exp_of_nonneg hx 5
  have hsum : ∑ i ∈ Finset.range 5, (s / 10) ^ i / (i.factorial : ℝ) =
      1 + s / 10 + (s / 10) ^ 2 / 2 + (s / 10) ^ 3 / 6 + (s / 10) ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hexp
  have hdom : 2 * (s ^ 2 + s) ≤ Real.exp (s / 10) := by
    have hs2 : 2000 * s ≤ s ^ 2 := by nlinarith
    have hs4 : 4000000 * s ^ 2 ≤ s ^ 4 := by nlinarith
    have h4 : 2 * (s ^ 2 + s) ≤ (s / 10) ^ 4 / 24 := by
      have : (s / 10) ^ 4 / 24 = s ^ 4 / 240000 := by ring
      rw [this]
      linarith
    have hnonneg : 0 ≤ 1 + s / 10 + (s / 10) ^ 2 / 2 + (s / 10) ^ 3 / 6 := by positivity
    linarith
  have hpos : 0 < Real.exp (s / 10) := Real.exp_pos _
  rw [show -s / 10 = -(s / 10) by ring, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
  linarith

private noncomputable def expSum {N : ℕ} (v : Fin (N + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin (N + 1), v k * Real.exp (-squareNodes k.val * t)

private lemma expSum_sq_integrableOn {N : ℕ} (v : Fin (N + 1) → ℝ) :
    IntegrableOn (fun t => (expSum v t) ^ 2) (Set.Ioi (0 : ℝ)) volume := by
  have hexp : ∀ t : ℝ, (expSum v t) ^ 2 =
      ∑ i : Fin (N + 1), ∑ k : Fin (N + 1),
        v i * v k * Real.exp (-(squareNodes i.val + squareNodes k.val) * t) := by
    intro t
    simp only [expSum, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    calc
      v i * Real.exp (-squareNodes i.val * t) * (v k * Real.exp (-squareNodes k.val * t))
          = v i * v k * (Real.exp (-squareNodes i.val * t) * Real.exp (-squareNodes k.val * t)) := by
            ring
      _ = v i * v k * Real.exp (-(squareNodes i.val + squareNodes k.val) * t) := by
            rw [← Real.exp_add]; congr 2; ring
  simp_rw [hexp]
  exact MeasureTheory.integrable_finsetSum _ fun i _ =>
    MeasureTheory.integrable_finsetSum _ fun k _ =>
      (integral_Ioi_exp_neg_mul
        (add_pos (squareNodes_pos i.val) (squareNodes_pos k.val))).1.const_mul _

private lemma bound_Ioi_T {N : ℕ} (v : Fin (N + 1) → ℝ) {T : ℝ} (hT : 0 < T) :
    ∫ t in Set.Ioi T, (expSum v t) ^ 2 ≤ normSq v * Real.exp (-2 * T) := by
  have hpt : ∀ t ∈ Set.Ioi T,
      (expSum v t) ^ 2 ≤ normSq v * ∑ k : Fin (N + 1), Real.exp (-2 * squareNodes k.val * t) := by
    intro t _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k : Fin (N + 1) => v k)
      (fun k : Fin (N + 1) => Real.exp (-squareNodes k.val * t))
    refine le_trans hcs (mul_le_mul_of_nonneg_left ?_ (normSq_nonneg _))
    refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hint_k : ∀ k : Fin (N + 1),
      IntegrableOn (fun t : ℝ => Real.exp (-2 * squareNodes k.val * t)) (Set.Ioi T) volume := by
    intro k
    have hpos : 0 < 2 * squareNodes k.val := by have := squareNodes_pos k.val; positivity
    have h := (integral_Ioi_exp_neg_mul (a := T) hpos).1
    have hrew : (fun t : ℝ => Real.exp (-2 * squareNodes k.val * t)) =
        (fun t : ℝ => Real.exp (-(2 * squareNodes k.val) * t)) := by ext t; congr 1; ring
    rwa [hrew]
  have hint_rhs : IntegrableOn
      (fun t => normSq v * ∑ k : Fin (N + 1), Real.exp (-2 * squareNodes k.val * t))
      (Set.Ioi T) volume :=
    (MeasureTheory.integrable_finsetSum _ fun k _ => hint_k k).const_mul _
  have hle := MeasureTheory.setIntegral_mono_on
    ((expSum_sq_integrableOn v).mono_set (Set.Ioi_subset_Ioi (le_of_lt hT)))
    hint_rhs measurableSet_Ioi hpt
  refine le_trans hle ?_
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ fun k _ => hint_k k]
  refine mul_le_mul_of_nonneg_left ?_ (normSq_nonneg _)
  have hterm : ∀ k : Fin (N + 1),
      ∫ t in Set.Ioi T, Real.exp (-2 * squareNodes k.val * t) ≤
        Real.exp (-2 * T) * (1 / (2 * squareNodes k.val)) := by
    intro k
    have hpos : 0 < 2 * squareNodes k.val := by have := squareNodes_pos k.val; positivity
    have hval := (integral_Ioi_exp_neg_mul (a := T) hpos).2
    have hrew : (fun t : ℝ => Real.exp (-2 * squareNodes k.val * t)) =
        (fun t : ℝ => Real.exp (-(2 * squareNodes k.val) * t)) := by ext t; congr 1; ring
    rw [hrew, hval, div_eq_mul_inv, one_div]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsq1 : (1 : ℝ) ≤ squareNodes k.val := by
      unfold squareNodes
      have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
      nlinarith
    nlinarith
  calc
    ∑ k : Fin (N + 1), ∫ t in Set.Ioi T, Real.exp (-2 * squareNodes k.val * t)
        ≤ ∑ k : Fin (N + 1), Real.exp (-2 * T) * (1 / (2 * squareNodes k.val)) :=
          Finset.sum_le_sum fun k _ => hterm k
    _ = Real.exp (-2 * T) * ∑ k : Fin (N + 1), 1 / (2 * squareNodes k.val) := by
          rw [← Finset.mul_sum]
    _ ≤ Real.exp (-2 * T) * 1 :=
          mul_le_mul_of_nonneg_left (sum_inv_two_sq_le_one N) (by positivity)
    _ = Real.exp (-2 * T) := mul_one _

private lemma bound_Ioc_delta {N : ℕ} (v : Fin (N + 1) → ℝ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∫ t in Set.Ioc (0 : ℝ) δ, (expSum v t) ^ 2 ≤ normSq v * (2 * Real.sqrt δ) := by
  have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) δ,
      (expSum v t) ^ 2 ≤ normSq v * ∑ k : Fin (N + 1), Real.exp (-2 * squareNodes k.val * t) := by
    intro t _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k : Fin (N + 1) => v k)
      (fun k : Fin (N + 1) => Real.exp (-squareNodes k.val * t))
    refine le_trans hcs (mul_le_mul_of_nonneg_left ?_ (normSq_nonneg _))
    refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hint_rhs : IntegrableOn
      (fun t => normSq v * ∑ k : Fin (N + 1), Real.exp (-2 * squareNodes k.val * t))
      (Set.Ioc 0 δ) volume :=
    Continuous.integrableOn_Ioc (by fun_prop)
  have hle := MeasureTheory.setIntegral_mono_on
    ((expSum_sq_integrableOn v).mono_set Set.Ioc_subset_Ioi_self) hint_rhs measurableSet_Ioc hpt
  refine le_trans hle ?_
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ fun k _ =>
    Continuous.integrableOn_Ioc (by fun_prop)]
  refine mul_le_mul_of_nonneg_left ?_ (normSq_nonneg _)
  set L0 : ℕ := Nat.floor (1 / Real.sqrt δ)
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hsqrt_lt : Real.sqrt δ < 1 := by
    have := Real.sqrt_lt_sqrt (le_of_lt hδ0) hδ1
    rwa [Real.sqrt_one] at this
  have hL0_ge : 1 ≤ L0 := by
    have h1 : (1 : ℝ) ≤ 1 / Real.sqrt δ := (one_le_div hsqrt_pos).mpr (le_of_lt hsqrt_lt)
    exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr h1).ne'
  have hL0_le : (L0 : ℝ) ≤ 1 / Real.sqrt δ := Nat.floor_le (by positivity)
  have hL0_gt : 1 / Real.sqrt δ < (L0 : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsplit_k := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin (N + 1) => k.val + 1 ≤ L0)
    (fun k => ∫ t in Set.Ioc (0 : ℝ) δ, Real.exp (-2 * squareNodes k.val * t))).symm
  rw [hsplit_k]
  have hsmall : ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => k.val + 1 ≤ L0),
      ∫ t in Set.Ioc (0 : ℝ) δ, Real.exp (-2 * squareNodes k.val * t) ≤ Real.sqrt δ := by
    have hterm : ∀ k : Fin (N + 1),
        ∫ t in Set.Ioc (0 : ℝ) δ, Real.exp (-2 * squareNodes k.val * t) ≤ δ := by
      intro k
      have h1 : ∀ t ∈ Set.Ioc (0 : ℝ) δ, Real.exp (-2 * squareNodes k.val * t) ≤ 1 := by
        intro t ht
        exact Real.exp_le_one_iff.mpr (by nlinarith [ht.1, squareNodes_pos k.val])
      have hle1 := MeasureTheory.setIntegral_mono_on
        (Continuous.integrableOn_Ioc (μ := volume) (by fun_prop))
        (integrableOn_const (μ := volume) (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc h1
      simp only [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
        Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (le_of_lt hδ0), mul_one] at hle1
      exact hle1
    have hcard : (Finset.univ.filter (fun k : Fin (N + 1) => k.val + 1 ≤ L0)).card ≤ L0 := by
      have himg : ((Finset.univ.filter (fun k : Fin (N + 1) => k.val + 1 ≤ L0)).image Fin.val) ⊆
          Finset.range L0 := by
        intro n hn
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
        have := (Finset.mem_filter.mp hk).2
        exact Finset.mem_range.mpr (by omega)
      calc
        (Finset.univ.filter (fun k : Fin (N + 1) => k.val + 1 ≤ L0)).card
            = ((Finset.univ.filter (fun k : Fin (N + 1) => k.val + 1 ≤ L0)).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.range L0).card := Finset.card_le_card himg
        _ = L0 := Finset.card_range L0
    calc
      ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => k.val + 1 ≤ L0),
          ∫ t in Set.Ioc (0 : ℝ) δ, Real.exp (-2 * squareNodes k.val * t)
          ≤ ∑ _k ∈ Finset.univ.filter (fun k : Fin (N + 1) => k.val + 1 ≤ L0), δ :=
            Finset.sum_le_sum fun k _ => hterm k
      _ = ((Finset.univ.filter (fun k : Fin (N + 1) => k.val + 1 ≤ L0)).card : ℝ) * δ := by simp
      _ ≤ (L0 : ℝ) * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (le_of_lt hδ0)
      _ ≤ (1 / Real.sqrt δ) * δ := mul_le_mul_of_nonneg_right hL0_le (le_of_lt hδ0)
      _ = Real.sqrt δ := by
            rw [one_div_mul_eq_div, div_eq_iff (ne_of_gt hsqrt_pos), Real.mul_self_sqrt (le_of_lt hδ0)]
  have hlarge : ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => ¬ k.val + 1 ≤ L0),
      ∫ t in Set.Ioc (0 : ℝ) δ, Real.exp (-2 * squareNodes k.val * t) ≤ Real.sqrt δ := by
    have hterm : ∀ k : Fin (N + 1),
        ∫ t in Set.Ioc (0 : ℝ) δ, Real.exp (-2 * squareNodes k.val * t) ≤
          1 / (2 * squareNodes k.val) := by
      intro k
      have hpos : 0 < 2 * squareNodes k.val := by have := squareNodes_pos k.val; positivity
      have hrew : (fun t : ℝ => Real.exp (-2 * squareNodes k.val * t)) =
          (fun t : ℝ => Real.exp (-(2 * squareNodes k.val) * t)) := by ext t; congr 1; ring
      rw [hrew, integral_Ioc_exp_neg_mul hpos (le_of_lt hδ0)]
      simp only [mul_zero, Real.exp_zero]
      have hpos_exp : 0 ≤ Real.exp (-(2 * squareNodes k.val) * δ) := by positivity
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos)
    have hfilt : Finset.univ.filter (fun k : Fin (N + 1) => ¬ k.val + 1 ≤ L0) =
        Finset.univ.filter (fun k : Fin (N + 1) => L0 < k.val + 1) := by
      ext k; simp
    rw [hfilt]
    have htail := sum_inv_two_sq_tail_le N L0 hL0_ge
    have hL0_inv : 1 / (2 * (L0 : ℝ)) ≤ Real.sqrt δ := by
      have h2L : (L0 : ℝ) + 1 ≤ 2 * (L0 : ℝ) := by
        have : (1 : ℝ) ≤ (L0 : ℝ) := by exact_mod_cast hL0_ge
        linarith
      have hinv : 1 / Real.sqrt δ < 2 * (L0 : ℝ) := lt_of_lt_of_le hL0_gt h2L
      rw [div_le_iff₀ (by positivity)]
      have := (div_lt_iff₀ hsqrt_pos).mp hinv
      linarith
    exact le_trans (Finset.sum_le_sum fun k _ => hterm k) (le_trans htail hL0_inv)
  linarith

private lemma bound_dyadic_interval {N M : ℕ} (v : Fin (N + 1) → ℝ) {rm T : ℝ}
    (hrm_pos : 0 < rm) (hrm_le_T : rm ≤ T)
    (hvanish : ∀ p : Fin (4 * M),
      ∑ k : Fin (N + 1),
        (if squareNodes k.val * rm < (M : ℝ) then
          v k * Real.exp (-squareNodes k.val * rm) * (squareNodes k.val) ^ p.val
        else 0) = 0) :
    ∫ t in Set.Ioc rm (2 * rm), (expSum v t) ^ 2 ≤
      normSq v * (2 * Real.exp (-2 * (M : ℝ)) +
        2 * Real.sqrt ((M : ℝ) * T) * Real.exp (-2 * (M : ℝ))) := by
  let S_low : Finset (Fin (N + 1)) :=
    Finset.univ.filter (fun k => squareNodes k.val * rm < (M : ℝ))
  let S_high : Finset (Fin (N + 1)) :=
    Finset.univ.filter (fun k => ¬ squareNodes k.val * rm < (M : ℝ))
  let f_low : ℝ → ℝ := fun t => ∑ k ∈ S_low, v k * Real.exp (-squareNodes k.val * t)
  let f_high : ℝ → ℝ := fun t => ∑ k ∈ S_high, v k * Real.exp (-squareNodes k.val * t)
  have hsplit_f : ∀ t, expSum v t = f_low t + f_high t := fun t =>
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin (N + 1) => squareNodes k.val * rm < (M : ℝ))
      (fun k => v k * Real.exp (-squareNodes k.val * t))).symm
  have hpt2 : ∀ t ∈ Set.Ioc rm (2 * rm),
      (expSum v t) ^ 2 ≤ 2 * (f_low t) ^ 2 + 2 * (f_high t) ^ 2 := by
    intro t _
    rw [hsplit_f t]
    nlinarith [sq_nonneg (f_low t - f_high t)]
  have hint_low : IntegrableOn (fun t => 2 * (f_low t) ^ 2) (Set.Ioc rm (2 * rm)) volume :=
    Continuous.integrableOn_Ioc (by fun_prop)
  have hint_high : IntegrableOn (fun t => 2 * (f_high t) ^ 2) (Set.Ioc rm (2 * rm)) volume :=
    Continuous.integrableOn_Ioc (by fun_prop)
  have hle_split := MeasureTheory.setIntegral_mono_on
    ((expSum_sq_integrableOn v).mono_set fun _ hx => lt_trans hrm_pos hx.1)
    (hint_low.add hint_high) measurableSet_Ioc hpt2
  change ∫ t in Set.Ioc rm (2 * rm), (expSum v t) ^ 2 ≤
    ∫ t in Set.Ioc rm (2 * rm), (2 * (f_low t) ^ 2 + 2 * (f_high t) ^ 2) at hle_split
  rw [MeasureTheory.integral_add hint_low hint_high,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hle_split
  -- High part
  have hhigh : ∫ t in Set.Ioc rm (2 * rm), (f_high t) ^ 2 ≤
      normSq v * Real.exp (-2 * (M : ℝ)) := by
    have hpt_h : ∀ t ∈ Set.Ioc rm (2 * rm),
        (f_high t) ^ 2 ≤ normSq v * ∑ k ∈ S_high, Real.exp (-2 * squareNodes k.val * t) := by
      intro t _
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_high
        (fun k : Fin (N + 1) => v k)
        (fun k : Fin (N + 1) => Real.exp (-squareNodes k.val * t))
      have hsub_v : ∑ k ∈ S_high, (v k) ^ 2 ≤ normSq v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      have hsq_exp : ∑ k ∈ S_high, Real.exp (-squareNodes k.val * t) ^ 2 =
          ∑ k ∈ S_high, Real.exp (-2 * squareNodes k.val * t) :=
        Finset.sum_congr rfl fun k _ => by rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hsq_exp] at hcs
      exact le_trans hcs (mul_le_mul_of_nonneg_right hsub_v
        (Finset.sum_nonneg fun _ _ => by positivity))
    have hle_h := MeasureTheory.setIntegral_mono_on
      (Continuous.integrableOn_Ioc (μ := volume) (by fun_prop))
      (Continuous.integrableOn_Ioc (μ := volume) (by fun_prop)) measurableSet_Ioc hpt_h
    refine le_trans hle_h ?_
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ fun _ _ =>
      Continuous.integrableOn_Ioc (by fun_prop)]
    refine mul_le_mul_of_nonneg_left ?_ (normSq_nonneg _)
    have hterm_h : ∀ k ∈ S_high,
        ∫ t in Set.Ioc rm (2 * rm), Real.exp (-2 * squareNodes k.val * t) ≤
          Real.exp (-2 * (M : ℝ)) * (1 / (2 * squareNodes k.val)) := by
      intro k hk
      have hkM : (M : ℝ) ≤ squareNodes k.val * rm := not_lt.mp (Finset.mem_filter.mp hk).2
      have hpos : 0 < 2 * squareNodes k.val := by have := squareNodes_pos k.val; positivity
      have hrew : (fun t : ℝ => Real.exp (-2 * squareNodes k.val * t)) =
          (fun t : ℝ => Real.exp (-(2 * squareNodes k.val) * t)) := by ext t; congr 1; ring
      rw [hrew, integral_Ioc_exp_neg_mul hpos (by linarith)]
      have hnum : Real.exp (-(2 * squareNodes k.val) * rm) -
          Real.exp (-(2 * squareNodes k.val) * (2 * rm)) ≤ Real.exp (-2 * (M : ℝ)) := by
        have h1 : Real.exp (-(2 * squareNodes k.val) * rm) ≤ Real.exp (-2 * (M : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : 0 ≤ Real.exp (-(2 * squareNodes k.val) * (2 * rm)) := by positivity
        linarith
      rw [div_eq_mul_inv, one_div]
      exact mul_le_mul_of_nonneg_right hnum (by positivity)
    calc
      ∑ k ∈ S_high, ∫ t in Set.Ioc rm (2 * rm), Real.exp (-2 * squareNodes k.val * t)
          ≤ ∑ k ∈ S_high, Real.exp (-2 * (M : ℝ)) * (1 / (2 * squareNodes k.val)) :=
            Finset.sum_le_sum hterm_h
      _ = Real.exp (-2 * (M : ℝ)) * ∑ k ∈ S_high, 1 / (2 * squareNodes k.val) := by
            rw [← Finset.mul_sum]
      _ ≤ Real.exp (-2 * (M : ℝ)) * ∑ k : Fin (N + 1), 1 / (2 * squareNodes k.val) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun k _ _ => by have := squareNodes_pos k.val; positivity) (by positivity)
      _ ≤ Real.exp (-2 * (M : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left (sum_inv_two_sq_le_one N) (by positivity)
      _ = Real.exp (-2 * (M : ℝ)) := mul_one _
  -- Low part
  have hlow : ∫ t in Set.Ioc rm (2 * rm), (f_low t) ^ 2 ≤
      normSq v * (Real.sqrt ((M : ℝ) * T) * Real.exp (-2 * (M : ℝ))) := by
    have hcard_low : (S_low.card : ℝ) ≤ Real.sqrt ((M : ℝ) / rm) := by
      set U : ℕ := Nat.floor (Real.sqrt ((M : ℝ) / rm))
      have himg : (S_low.image Fin.val) ⊆ Finset.range U := by
        intro n hn
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
        have hklt : ((k.val : ℝ) + 1) ^ 2 * rm < (M : ℝ) := (Finset.mem_filter.mp hk).2
        have hsq : ((k.val : ℝ) + 1) ^ 2 < (M : ℝ) / rm := (lt_div_iff₀ hrm_pos).mpr hklt
        have hle_sqrt : (k.val : ℝ) + 1 ≤ Real.sqrt ((M : ℝ) / rm) := by
          have := Real.sqrt_lt_sqrt (by positivity) hsq
          rw [Real.sqrt_sq (by positivity)] at this
          exact le_of_lt this
        have hnat : k.val + 1 ≤ U := Nat.le_floor (by exact_mod_cast hle_sqrt)
        exact Finset.mem_range.mpr (by omega)
      have hcard_nat : S_low.card ≤ U := by
        calc
          S_low.card = (S_low.image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.range U).card := Finset.card_le_card himg
          _ = U := Finset.card_range U
      exact le_trans (by exact_mod_cast hcard_nat) (Nat.floor_le (by positivity))
    have hpt_l : ∀ t ∈ Set.Ioc rm (2 * rm),
        (f_low t) ^ 2 ≤ normSq v * ((S_low.card : ℝ) * Real.exp (-2 * (M : ℝ))) := by
      intro t ht
      set st : ℝ := t - rm
      have hst_nonneg : 0 ≤ st := by linarith [ht.1]
      have hst_le : st ≤ rm := by linarith [ht.2]
      have hpoly_zero :
          ∑ k ∈ S_low, v k * Real.exp (-squareNodes k.val * rm) *
            (∑ p ∈ Finset.range (4 * M), (-(squareNodes k.val * st)) ^ p / (p.factorial : ℝ)) = 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hp_lt : p < 4 * M := Finset.mem_range.mp hp
        have hcoeff :
            ∑ k ∈ S_low,
              v k * Real.exp (-squareNodes k.val * rm) *
                ((-(squareNodes k.val * st)) ^ p / (p.factorial : ℝ)) =
            ((-st) ^ p / (p.factorial : ℝ)) *
              ∑ k : Fin (N + 1),
                (if squareNodes k.val * rm < (M : ℝ) then
                  v k * Real.exp (-squareNodes k.val * rm) * (squareNodes k.val) ^ p
                else 0) := by
          rw [← Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hneg : -(squareNodes k.val * st) = squareNodes k.val * (-st) := by ring
          rw [hneg, mul_pow]
          ring
        rw [hcoeff, hvanish ⟨p, hp_lt⟩, mul_zero]
      have hflow_eq : f_low t =
          ∑ k ∈ S_low, v k * (Real.exp (-squareNodes k.val * rm) *
            (Real.exp (-(squareNodes k.val * st)) -
              ∑ p ∈ Finset.range (4 * M), (-(squareNodes k.val * st)) ^ p / (p.factorial : ℝ))) := by
        have h1 : f_low t = f_low t - 0 := by ring
        rw [h1, ← hpoly_zero]
        simp only [f_low, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hexp : Real.exp (-squareNodes k.val * t) =
            Real.exp (-squareNodes k.val * rm) * Real.exp (-(squareNodes k.val * st)) := by
          rw [← Real.exp_add]; congr 1; dsimp [st]; ring
        rw [hexp]
        ring
      rw [hflow_eq]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_low
        (fun k : Fin (N + 1) => v k)
        (fun k : Fin (N + 1) => Real.exp (-squareNodes k.val * rm) *
          (Real.exp (-(squareNodes k.val * st)) -
            ∑ p ∈ Finset.range (4 * M), (-(squareNodes k.val * st)) ^ p / (p.factorial : ℝ)))
      have hsub_v : ∑ k ∈ S_low, (v k) ^ 2 ≤ normSq v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      have hrem_sq : ∑ k ∈ S_low,
          (Real.exp (-squareNodes k.val * rm) *
            (Real.exp (-(squareNodes k.val * st)) -
              ∑ p ∈ Finset.range (4 * M), (-(squareNodes k.val * st)) ^ p / (p.factorial : ℝ))) ^ 2 ≤
          (S_low.card : ℝ) * Real.exp (-2 * (M : ℝ)) := by
        have hterm : ∀ k ∈ S_low,
            (Real.exp (-squareNodes k.val * rm) *
              (Real.exp (-(squareNodes k.val * st)) -
                ∑ p ∈ Finset.range (4 * M), (-(squareNodes k.val * st)) ^ p / (p.factorial : ℝ))) ^ 2 ≤
            Real.exp (-2 * (M : ℝ)) := by
          intro k hk
          have hklt : squareNodes k.val * rm < (M : ℝ) := (Finset.mem_filter.mp hk).2
          have hu_nonneg : 0 ≤ squareNodes k.val * st :=
            mul_nonneg (le_of_lt (squareNodes_pos k.val)) hst_nonneg
          have hu_le : squareNodes k.val * st ≤ (M : ℝ) :=
            le_trans (mul_le_mul_of_nonneg_left hst_le (le_of_lt (squareNodes_pos k.val)))
              (le_of_lt hklt)
          have hrem := exp_neg_taylor_rem_bound (4 * M) (squareNodes k.val * st) hu_nonneg
          have hpow_le : (squareNodes k.val * st) ^ (4 * M) / ((4 * M).factorial : ℝ) ≤
              (M : ℝ) ^ (4 * M) / ((4 * M).factorial : ℝ) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ hu_nonneg hu_le (4 * M)) (by positivity)
          have habs_le : |Real.exp (-(squareNodes k.val * st)) -
              ∑ p ∈ Finset.range (4 * M), (-(squareNodes k.val * st)) ^ p / (p.factorial : ℝ)| ≤
              Real.exp (-(M : ℝ)) := le_trans (le_trans hrem hpow_le) (taylor_tail_exp_bound M)
          have hexp_le1 : Real.exp (-squareNodes k.val * rm) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [squareNodes_pos k.val, hrm_pos])
          have hprod_le : |Real.exp (-squareNodes k.val * rm) *
              (Real.exp (-(squareNodes k.val * st)) -
                ∑ p ∈ Finset.range (4 * M), (-(squareNodes k.val * st)) ^ p / (p.factorial : ℝ))| ≤
              Real.exp (-(M : ℝ)) := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            calc
              Real.exp (-squareNodes k.val * rm) * _ ≤ 1 * Real.exp (-(M : ℝ)) :=
                mul_le_mul hexp_le1 habs_le (abs_nonneg _) zero_le_one
              _ = Real.exp (-(M : ℝ)) := one_mul _
          have hsq2 : (Real.exp (-squareNodes k.val * rm) *
              (Real.exp (-(squareNodes k.val * st)) -
                ∑ p ∈ Finset.range (4 * M), (-(squareNodes k.val * st)) ^ p / (p.factorial : ℝ))) ^ 2 ≤
              (Real.exp (-(M : ℝ))) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hprod_le 2
          have hexp2 : (Real.exp (-(M : ℝ))) ^ 2 = Real.exp (-2 * (M : ℝ)) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          rwa [hexp2] at hsq2
        calc
          ∑ k ∈ S_low, _ ≤ ∑ _k ∈ S_low, Real.exp (-2 * (M : ℝ)) := Finset.sum_le_sum hterm
          _ = (S_low.card : ℝ) * Real.exp (-2 * (M : ℝ)) := by simp
      exact le_trans hcs (mul_le_mul hsub_v hrem_sq
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (normSq_nonneg _))
    have hle_l := MeasureTheory.setIntegral_mono_on
      (Continuous.integrableOn_Ioc (μ := volume) (by fun_prop))
      (integrableOn_const (μ := volume) (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpt_l
    simp only [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
      Real.volume_Ioc, show 2 * rm - rm = rm by ring,
      ENNReal.toReal_ofReal (le_of_lt hrm_pos)] at hle_l
    refine le_trans hle_l ?_
    have hrm_card : rm * (S_low.card : ℝ) ≤ Real.sqrt ((M : ℝ) * T) := by
      calc
        rm * (S_low.card : ℝ) ≤ rm * Real.sqrt ((M : ℝ) / rm) :=
          mul_le_mul_of_nonneg_left hcard_low (le_of_lt hrm_pos)
        _ = Real.sqrt ((M : ℝ) * rm) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
          have hne : Real.sqrt rm ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrm_pos)
          field_simp [hne]
          rw [Real.sq_sqrt (le_of_lt hrm_pos)]
          ring
        _ ≤ Real.sqrt ((M : ℝ) * T) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hrm_le_T (by positivity))
    have hrew : rm * (normSq v * ((S_low.card : ℝ) * Real.exp (-2 * (M : ℝ)))) =
        normSq v * ((rm * (S_low.card : ℝ)) * Real.exp (-2 * (M : ℝ))) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hrm_card (by positivity)) (normSq_nonneg _)
  linarith

private lemma upper_bound_total_const {s : ℝ} (hs : 2000 ≤ s)
    {M K : ℕ} (hM_le : (M : ℝ) ≤ s / 10) (hM_gt : s / 10 - 1 < (M : ℝ))
    (hK_le : (K : ℝ) ≤ s / 5) (hK_gt : s / 5 - 1 < (K : ℝ)) :
    let δ : ℝ := s / (2 : ℝ) ^ K
    2 * Real.sqrt δ +
      (K : ℝ) * (2 * Real.exp (-2 * (M : ℝ)) +
        2 * Real.sqrt ((M : ℝ) * s) * Real.exp (-2 * (M : ℝ))) +
      Real.exp (-2 * s) ≤
    Real.exp (-(1 / 20 : ℝ) * s) := by
  intro δ
  have hs_pos : 0 < s := by linarith
  have ht1 : Real.exp (-2 * s) ≤ (1 / 4 : ℝ) * Real.exp (-(1 / 20 : ℝ) * s) := by
    have h1 : Real.exp (-(39 / 20 : ℝ) * s) ≤ 1 / 4 := by
      have h2 : (4 : ℝ) ≤ Real.exp ((39 / 20 : ℝ) * s) := by
        linarith [Real.add_one_le_exp ((39 / 20 : ℝ) * s)]
      rw [show -(39 / 20 : ℝ) * s = -((39 / 20 : ℝ) * s) by ring, Real.exp_neg,
        show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) h2
    have hmul : Real.exp (-2 * s) =
        Real.exp (-(39 / 20 : ℝ) * s) * Real.exp (-(1 / 20 : ℝ) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have ht2 : 2 * Real.sqrt δ ≤ (1 / 4 : ℝ) * Real.exp (-(1 / 20 : ℝ) * s) := by
    have hlog : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hsqrt_δ : Real.sqrt δ = Real.sqrt s * Real.exp (-(K : ℝ) * Real.log 2 / 2) := by
      have h2K : (2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 2) := by
        rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
      have hsqrt_exp : Real.sqrt (Real.exp ((K : ℝ) * Real.log 2)) =
          Real.exp ((K : ℝ) * Real.log 2 / 2) :=
        (Real.exp_half ((K : ℝ) * Real.log 2)).symm
      dsimp [δ]
      rw [Real.sqrt_div (le_of_lt hs_pos), h2K, hsqrt_exp, div_eq_mul_inv, ← Real.exp_neg]
      congr 2; ring
    rw [hsqrt_δ]
    have hexp_split : Real.exp (-(K : ℝ) * Real.log 2 / 2) ≤
        Real.exp (-(1 / 100 : ℝ) * s) * Real.exp (-(1 / 20 : ℝ) * s) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith
    have hlin : 2 * Real.sqrt s * Real.exp (-(1 / 100 : ℝ) * s) ≤ 1 / 4 := by
      have hsqrt_le : Real.sqrt s ≤ s := by
        calc Real.sqrt s ≤ Real.sqrt (s ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = s := Real.sqrt_sq (le_of_lt hs_pos)
      have hexp_ge : 8 * s ≤ Real.exp ((1 / 100 : ℝ) * s) := by
        set u : ℝ := (1 / 100 : ℝ) * s
        have hu_ge : 20 ≤ u := by dsimp [u]; linarith
        have hsum6 := Real.sum_le_exp_of_nonneg (show 0 ≤ u by linarith) 6
        have hterm5 : u ^ 5 / ((5 : ℕ).factorial : ℝ) ≤
            ∑ i ∈ Finset.range 6, u ^ i / (i.factorial : ℝ) :=
          Finset.single_le_sum (f := fun i => u ^ i / (i.factorial : ℝ))
            (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))
        have hu4 : (20 : ℝ) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hu_ge 4
        have hu5 : (20 : ℝ) ^ 4 * u ≤ u ^ 5 := by
          rw [show u ^ 5 = u ^ 4 * u by ring]
          exact mul_le_mul_of_nonneg_right hu4 (by linarith)
        have h8s : 8 * s ≤ u ^ 5 / ((5 : ℕ).factorial : ℝ) := by
          have hfac5 : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
          rw [hfac5]
          have h8u : 8 * s = 800 * u := by dsimp [u]; ring
          rw [h8u]
          linarith
        exact le_trans h8s (le_trans hterm5 hsum6)
      have hinv : Real.exp (-(1 / 100 : ℝ) * s) ≤ 1 / (8 * s) := by
        have h1 : (Real.exp ((1 / 100 : ℝ) * s))⁻¹ ≤ (8 * s)⁻¹ :=
          inv_anti₀ (by positivity) hexp_ge
        rw [show -(1 / 100 : ℝ) * s = -((1 / 100 : ℝ) * s) by ring, Real.exp_neg, one_div]
        simpa only [one_div] using h1
      calc
        2 * Real.sqrt s * Real.exp (-(1 / 100 : ℝ) * s)
            ≤ 2 * s * (1 / (8 * s)) :=
              mul_le_mul (by linarith) hinv (by positivity) (by positivity)
        _ = 1 / 4 := by field_simp [ne_of_gt hs_pos]; ring
    calc
      2 * (Real.sqrt s * Real.exp (-(K : ℝ) * Real.log 2 / 2))
          ≤ 2 * (Real.sqrt s * (Real.exp (-(1 / 100 : ℝ) * s) *
              Real.exp (-(1 / 20 : ℝ) * s))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_split (by positivity)) (by norm_num)
      _ = (2 * Real.sqrt s * Real.exp (-(1 / 100 : ℝ) * s)) *
            Real.exp (-(1 / 20 : ℝ) * s) := by ring
      _ ≤ (1 / 4 : ℝ) * Real.exp (-(1 / 20 : ℝ) * s) :=
            mul_le_mul_of_nonneg_right hlin (by positivity)
  have ht3 :
      (K : ℝ) * (2 * Real.exp (-2 * (M : ℝ)) +
        2 * Real.sqrt ((M : ℝ) * s) * Real.exp (-2 * (M : ℝ))) ≤
      (1 / 2 : ℝ) * Real.exp (-(1 / 20 : ℝ) * s) := by
    have hsqrtMT : Real.sqrt ((M : ℝ) * s) ≤ s := by
      calc Real.sqrt ((M : ℝ) * s) ≤ Real.sqrt (s ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = s := Real.sqrt_sq (le_of_lt hs_pos)
    have hpref : (K : ℝ) * (2 + 2 * Real.sqrt ((M : ℝ) * s)) ≤ s ^ 2 + s := by nlinarith
    have hexp2M : Real.exp (-2 * (M : ℝ)) ≤
        Real.exp (-s / 10) * Real.exp (-(1 / 20 : ℝ) * s) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      linarith
    have hpoly := poly_le_exp_linear s hs
    calc
      (K : ℝ) * (2 * Real.exp (-2 * (M : ℝ)) +
          2 * Real.sqrt ((M : ℝ) * s) * Real.exp (-2 * (M : ℝ)))
          = ((K : ℝ) * (2 + 2 * Real.sqrt ((M : ℝ) * s))) * Real.exp (-2 * (M : ℝ)) := by ring
      _ ≤ (s ^ 2 + s) * (Real.exp (-s / 10) * Real.exp (-(1 / 20 : ℝ) * s)) :=
            mul_le_mul hpref hexp2M (by positivity) (by positivity)
      _ = ((s ^ 2 + s) * Real.exp (-s / 10)) * Real.exp (-(1 / 20 : ℝ) * s) := by ring
      _ ≤ (1 / 2 : ℝ) * Real.exp (-(1 / 20 : ℝ) * s) :=
            mul_le_mul_of_nonneg_right hpoly (by positivity)
  linarith

private lemma upper_bound_squareNodes :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ j : ℕ in atTop,
      limitingEigen squareNodes j ≤ Real.exp (-a * Real.sqrt (j : ℝ)) := by
  refine ⟨1 / 20, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (4000000 : ℕ)] with j hj
  set s : ℝ := Real.sqrt (j : ℝ)
  have hs_ge : 2000 ≤ s := by
    have h4 : (2000 : ℝ) ^ 2 ≤ (j : ℝ) := by
      have : (4000000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith
    have := Real.sqrt_le_sqrt h4
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hs_pos : 0 < s := by linarith
  have hs_sq : s ^ 2 = (j : ℝ) := Real.sq_sqrt (by positivity)
  set M : ℕ := Nat.floor (s / 10)
  set d : ℕ := 4 * M
  set K : ℕ := Nat.floor (s / 5)
  have hM_le : (M : ℝ) ≤ s / 10 := Nat.floor_le (by positivity)
  have hM_gt : s / 10 - 1 < (M : ℝ) := by linarith [Nat.lt_floor_add_one (s / 10)]
  have hK_le : (K : ℝ) ≤ s / 5 := Nat.floor_le (by positivity)
  have hK_gt : s / 5 - 1 < (K : ℝ) := by linarith [Nat.lt_floor_add_one (s / 5)]
  have hKd_le : K * d ≤ j := by
    have hreal : ((K * d : ℕ) : ℝ) ≤ (j : ℝ) := by
      push_cast [d]
      have h1 : (K : ℝ) * (4 * (M : ℝ)) ≤ (s / 5) * (4 * (s / 10)) := by nlinarith
      nlinarith [hs_sq]
    exact_mod_cast hreal
  set δ : ℝ := s / (2 : ℝ) ^ K
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_one : δ < 1 := by
    have h2K : s < (2 : ℝ) ^ K := by
      have hlog : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      have hexpK : (2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 2) := by
        rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
      rw [hexpK]
      have harg : s / 10 ≤ (K : ℝ) * Real.log 2 := by nlinarith
      have hlin := Real.sum_le_exp_of_nonneg (show 0 ≤ s / 10 by positivity) 3
      have hsum3 : ∑ i ∈ Finset.range 3, (s / 10) ^ i / (i.factorial : ℝ) =
          1 + s / 10 + (s / 10) ^ 2 / 2 := by
        simp [Finset.sum_range_succ, Nat.factorial]
      rw [hsum3] at hlin
      have : s < Real.exp (s / 10) := by nlinarith
      exact lt_of_lt_of_le this (Real.exp_le_exp.mpr harg)
    exact (div_lt_one (by positivity)).mpr h2K
  have hsec : ∀ N : ℕ, sectionEigen squareNodes N j ≤ Real.exp (-(1 / 20 : ℝ) * s) := by
    intro N
    by_cases hjN : j ≤ N
    · unfold sectionEigen
      rw [dif_pos hjN]
      let hA := sectionMatrix_isHermitian squareNodes N
      let r : ℕ → ℝ := fun m => δ * (2 : ℝ) ^ m
      let L : EuclideanSpace ℝ (Fin (N + 1)) →ₗ[ℝ] (Fin (K * d) → ℝ) :=
        { toFun := fun v idx =>
            let mp := finProdFinEquiv.symm idx
            ∑ k : Fin (N + 1),
              if squareNodes k.val * r mp.1.val < (M : ℝ) then
                v.ofLp k * Real.exp (-squareNodes k.val * r mp.1.val) *
                  (squareNodes k.val) ^ mp.2.val
              else 0
          map_add' := fun u w => by
            ext idx
            simp only [WithLp.ofLp_add, Pi.add_apply, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs <;> ring
          map_smul' := fun c u => by
            ext idx
            simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs <;> ring }
      refine eigenvalues₀_le_of_ker hA ⟨j, by simpa using Nat.lt_succ_of_le hjN⟩ hKd_le L ?_
      intro v hLv
      have hLv_mp : ∀ (m : Fin K) (p : Fin d),
          ∑ k : Fin (N + 1),
            (if squareNodes k.val * r m.val < (M : ℝ) then
              v.ofLp k * Real.exp (-squareNodes k.val * r m.val) * (squareNodes k.val) ^ p.val
            else 0) = 0 := by
        intro m p
        have h1 := congr_fun hLv (finProdFinEquiv (m, p))
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply] at h1
        exact h1
      have hquad : quadForm (sectionMatrix squareNodes N) v.ofLp =
          ∫ t in Set.Ioi (0 : ℝ), (expSum v.ofLp t) ^ 2 :=
        quadForm_cauchy_eq_integral (fun i : Fin (N + 1) => squareNodes i.val)
          (fun i => squareNodes_pos i.val) v.ofLp
      rw [hquad]
      have hf2_int := expSum_sq_integrableOn v.ofLp
      have hsplit_tail : ∀ m : ℕ,
          ∫ t in Set.Ioi (r 0), (expSum v.ofLp t) ^ 2 =
            (∑ i ∈ Finset.range m, ∫ t in Set.Ioc (r i) (r (i + 1)), (expSum v.ofLp t) ^ 2) +
              ∫ t in Set.Ioi (r m), (expSum v.ofLp t) ^ 2 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, add_assoc, ih]
          congr 1
          have hrm_pos : 0 < r m := by dsimp [r]; positivity
          have hrm_le : r m ≤ r (m + 1) := by dsimp [r]; rw [pow_succ]; linarith
          have hunion : Set.Ioi (r m) = Set.Ioc (r m) (r (m + 1)) ∪ Set.Ioi (r (m + 1)) :=
            (Set.Ioc_union_Ioi_eq_Ioi hrm_le).symm
          have hdisj : Disjoint (Set.Ioc (r m) (r (m + 1))) (Set.Ioi (r (m + 1))) :=
            Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2
          rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
            (hf2_int.mono_set fun _ hx => lt_trans hrm_pos hx.1)
            (hf2_int.mono_set fun _ hx => lt_trans (lt_of_lt_of_le hrm_pos hrm_le) hx)]
      have hsplit0 : ∫ t in Set.Ioi (0 : ℝ), (expSum v.ofLp t) ^ 2 =
          (∫ t in Set.Ioc (0 : ℝ) δ, (expSum v.ofLp t) ^ 2) +
            ∫ t in Set.Ioi δ, (expSum v.ofLp t) ^ 2 := by
        have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) δ ∪ Set.Ioi δ :=
          (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hδ_pos)).symm
        have hdisj : Disjoint (Set.Ioc (0 : ℝ) δ) (Set.Ioi δ) :=
          Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2
        rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
          (hf2_int.mono_set Set.Ioc_subset_Ioi_self)
          (hf2_int.mono_set (Set.Ioi_subset_Ioi (le_of_lt hδ_pos)))]
      have hr0 : r 0 = δ := by simp [r]
      have hrK : r K = s := by
        dsimp [r, δ]
        field_simp [ne_of_gt (show (0 : ℝ) < (2 : ℝ) ^ K by positivity)]
      have hsplit_all :
          ∫ t in Set.Ioi (0 : ℝ), (expSum v.ofLp t) ^ 2 =
            (∫ t in Set.Ioc (0 : ℝ) δ, (expSum v.ofLp t) ^ 2) +
              ((∑ i ∈ Finset.range K, ∫ t in Set.Ioc (r i) (r (i + 1)), (expSum v.ofLp t) ^ 2) +
                ∫ t in Set.Ioi s, (expSum v.ofLp t) ^ 2) := by
        rw [hsplit0]
        congr 1
        rw [← hr0, hsplit_tail K, hrK]
      rw [hsplit_all]
      have hB1 := bound_Ioi_T v.ofLp hs_pos
      have hB2 := bound_Ioc_delta v.ofLp hδ_pos hδ_lt_one
      have hB3_sum :
          ∑ m ∈ Finset.range K, ∫ t in Set.Ioc (r m) (r (m + 1)), (expSum v.ofLp t) ^ 2 ≤
            normSq v.ofLp * ((K : ℝ) * (2 * Real.exp (-2 * (M : ℝ)) +
              2 * Real.sqrt ((M : ℝ) * s) * Real.exp (-2 * (M : ℝ)))) := by
        have hB3 : ∀ m ∈ Finset.range K,
            ∫ t in Set.Ioc (r m) (r (m + 1)), (expSum v.ofLp t) ^ 2 ≤
              normSq v.ofLp * (2 * Real.exp (-2 * (M : ℝ)) +
                2 * Real.sqrt ((M : ℝ) * s) * Real.exp (-2 * (M : ℝ))) := by
          intro m hm
          have hmK : m < K := Finset.mem_range.mp hm
          have hrm1 : r (m + 1) = 2 * r m := by dsimp [r]; rw [pow_succ]; ring
          have hrm_pos : 0 < r m := by dsimp [r]; positivity
          have hrm_le : r m ≤ s := by
            rw [← hrK]; dsimp [r]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (le_of_lt hmK))
              (le_of_lt hδ_pos)
          rw [hrm1]
          exact bound_dyadic_interval v.ofLp hrm_pos hrm_le (hLv_mp ⟨m, hmK⟩)
        calc
          ∑ m ∈ Finset.range K, ∫ t in Set.Ioc (r m) (r (m + 1)), (expSum v.ofLp t) ^ 2
              ≤ ∑ _m ∈ Finset.range K, normSq v.ofLp * (2 * Real.exp (-2 * (M : ℝ)) +
                  2 * Real.sqrt ((M : ℝ) * s) * Real.exp (-2 * (M : ℝ))) :=
                Finset.sum_le_sum hB3
          _ = normSq v.ofLp * ((K : ℝ) * (2 * Real.exp (-2 * (M : ℝ)) +
                2 * Real.sqrt ((M : ℝ) * s) * Real.exp (-2 * (M : ℝ)))) := by
                simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have htot := upper_bound_total_const hs_ge hM_le hM_gt hK_le hK_gt
      calc
        (∫ t in Set.Ioc (0 : ℝ) δ, (expSum v.ofLp t) ^ 2) +
            ((∑ i ∈ Finset.range K, ∫ t in Set.Ioc (r i) (r (i + 1)), (expSum v.ofLp t) ^ 2) +
              ∫ t in Set.Ioi s, (expSum v.ofLp t) ^ 2)
            ≤ normSq v.ofLp * (2 * Real.sqrt δ) +
                (normSq v.ofLp * ((K : ℝ) * (2 * Real.exp (-2 * (M : ℝ)) +
                  2 * Real.sqrt ((M : ℝ) * s) * Real.exp (-2 * (M : ℝ)))) +
                  normSq v.ofLp * Real.exp (-2 * s)) := by linarith
        _ = normSq v.ofLp * (2 * Real.sqrt δ +
              (K : ℝ) * (2 * Real.exp (-2 * (M : ℝ)) +
                2 * Real.sqrt ((M : ℝ) * s) * Real.exp (-2 * (M : ℝ))) +
              Real.exp (-2 * s)) := by ring
        _ ≤ normSq v.ofLp * Real.exp (-(1 / 20 : ℝ) * s) :=
              mul_le_mul_of_nonneg_left htot (normSq_nonneg _)
        _ = Real.exp (-(1 / 20 : ℝ) * s) * normSq v.ofLp := by ring
    · have hzero : sectionEigen squareNodes N j = 0 := by unfold sectionEigen; rw [dif_neg hjN]
      rw [hzero]
      positivity
  unfold limitingEigen
  exact ciSup_le hsec

/-! ### Section 4: Part 2B — Exact Cauchy inverse and exponential lower bound -/

private lemma cauchy_inverse_mul {m : ℕ} (y : Fin m → ℝ) (hy : ∀ i, 0 < y i)
    (hinj : Function.Injective y) :
    let M : Matrix (Fin m) (Fin m) ℝ := fun p q => 1 / (y p + y q)
    let c : Fin m → ℝ := fun p =>
      (∏ k : Fin m, (y p + y k)) / (∏ k ∈ Finset.univ.erase p, (y p - y k))
    let B : Matrix (Fin m) (Fin m) ℝ := fun p q => c p * c q / (y p + y q)
    M * B = 1 := by
  intro M c B
  have hden_ne : ∀ p : Fin m, (∏ k ∈ Finset.univ.erase p, (y p - y k)) ≠ 0 := by
    intro p
    refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
    have hne : k ≠ p := (Finset.mem_erase.mp hk).1
    exact sub_ne_zero.mpr (fun h => hne (hinj h.symm))
  have hadd_pos : ∀ p q : Fin m, 0 < y p + y q := fun p q => add_pos (hy p) (hy q)
  have hadd_ne : ∀ p q : Fin m, y p + y q ≠ 0 := fun p q => ne_of_gt (hadd_pos p q)
  have hnum_ne : ∀ p : Fin m, (∏ k : Fin m, (y p + y k)) ≠ 0 := fun p =>
    Finset.prod_ne_zero_iff.mpr fun k _ => hadd_ne p k
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply]
  -- Lagrange interpolation of F_p(X) = ∏_{k ≠ p} (X + y k) at nodes y : Fin m → ℝ
  let Fp : ℝ[X] := ∏ k ∈ Finset.univ.erase p, (Polynomial.X + Polynomial.C (y k))
  have hdeg : Fp.degree < (Finset.univ : Finset (Fin m)).card := by
    have hdeg1 : Fp.degree ≤ (Finset.univ.erase p).card := by
      calc
        Fp.degree ≤ ∑ k ∈ Finset.univ.erase p, (Polynomial.X + Polynomial.C (y k)).degree :=
          Polynomial.degree_prod_le _ _
        _ = ∑ _k ∈ Finset.univ.erase p, (1 : WithBot ℕ) :=
          Finset.sum_congr rfl fun k _ => Polynomial.degree_X_add_C (y k)
        _ = (Finset.univ.erase p).card := by simp
    have hcard : (Finset.univ.erase p).card < (Finset.univ : Finset (Fin m)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ p)]
      have : 0 < (Finset.univ : Finset (Fin m)).card := Finset.card_pos.mpr ⟨p, Finset.mem_univ p⟩
      omega
    exact lt_of_le_of_lt hdeg1 (Nat.cast_lt.mpr hcard)
  have hinterp := Lagrange.eq_interpolate (s := (Finset.univ : Finset (Fin m))) (v := y)
    (fun a _ b _ h => hinj h) hdeg
  have heval := congr_arg (Polynomial.eval (-y q)) hinterp
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at heval
  -- Compute LHS = Fp.eval (-y q)
  have hlhs : Fp.eval (-y q) = ∏ k ∈ Finset.univ.erase p, (-y q + y k) := by
    simp [Fp, Polynomial.eval_prod]
  -- Compute each summand on RHS
  have hrhs_term : ∀ r : Fin m,
      (Polynomial.C (Fp.eval (y r)) * Lagrange.basis Finset.univ y r).eval (-y q) =
        ((-1 : ℝ) ^ (m - 1) * ∏ k : Fin m, (y q + y k)) * (c r / ((y p + y r) * (y r + y q))) := by
    intro r
    have hFp_yr : Fp.eval (y r) = (∏ k : Fin m, (y r + y k)) / (y r + y p) := by
      simp only [Fp, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin m))
        (fun k => y r + y k) (Finset.mem_univ p)
      rw [eq_div_iff (hadd_ne r p), mul_comm]
      exact hsplit
    have hbasis_eval :
        ∏ k ∈ Finset.univ.erase r, (Lagrange.basisDivisor (y r) (y k)).eval (-y q) =
          ((-1 : ℝ) ^ (m - 1) * ((∏ k : Fin m, (y q + y k)) / (y q + y r))) /
            (∏ k ∈ Finset.univ.erase r, (y r - y k)) := by
      have hbd : ∀ k ∈ Finset.univ.erase r,
          (Lagrange.basisDivisor (y r) (y k)).eval (-y q) =
            ((-1 : ℝ) * (y q + y k)) / (y r - y k) := by
        intro k _
        simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_sub, Polynomial.eval_X]
        ring
      rw [Finset.prod_congr rfl hbd, Finset.prod_div_distrib, Finset.prod_mul_distrib,
        Finset.prod_const]
      have hcard_er : (Finset.univ.erase r : Finset (Fin m)).card = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]
      rw [hcard_er]
      have hprod_yq : ∏ k ∈ Finset.univ.erase r, (y q + y k) =
          (∏ k : Fin m, (y q + y k)) / (y q + y r) := by
        have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin m))
          (fun k => y q + y k) (Finset.mem_univ r)
        rw [eq_div_iff (hadd_ne q r), mul_comm]
        exact hsplit
      rw [hprod_yq]
    rw [Polynomial.eval_mul, Polynomial.eval_C, hFp_yr, Lagrange.basis, Polynomial.eval_prod,
      hbasis_eval]
    dsimp only [c]
    have h1 : y r + y p = y p + y r := add_comm _ _
    have h2 : y q + y r = y r + y q := add_comm _ _
    rw [h1, h2]
    have hd := hden_ne r
    have ha1 := hadd_ne p r
    have ha2 := hadd_ne r q
    field_simp [hd, ha1, ha2]
  simp_rw [hrhs_term] at heval
  rw [← Finset.mul_sum, hlhs] at heval
  have hpref_ne : (-1 : ℝ) ^ (m - 1) * ∏ k : Fin m, (y q + y k) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (hnum_ne q)
  have hsum_eq :
      ∑ r : Fin m, M p r * B r q =
        c q * ∑ r : Fin m, c r / ((y p + y r) * (y r + y q)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [M, B]
    field_simp [hadd_ne p r, hadd_ne r q]
  rw [hsum_eq]
  split_ifs with hpq
  · subst hpq
    have hneg_prod : ∏ k ∈ Finset.univ.erase p, (-y p + y k) =
        (-1 : ℝ) ^ (m - 1) * ∏ k ∈ Finset.univ.erase p, (y p - y k) := by
      have h1 : ∀ k ∈ Finset.univ.erase p, (-y p + y k) = (-1 : ℝ) * (y p - y k) := fun k _ => by ring
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_fin]
    rw [hneg_prod] at heval
    have hsum_val :
        ∑ r : Fin m, c r / ((y p + y r) * (y r + y p)) =
          (∏ k ∈ Finset.univ.erase p, (y p - y k)) / (∏ k : Fin m, (y p + y k)) := by
      have hmul : ((-1 : ℝ) ^ (m - 1) * ∏ k : Fin m, (y p + y k)) *
          (∑ r : Fin m, c r / ((y p + y r) * (y r + y p))) =
          ((-1 : ℝ) ^ (m - 1) * ∏ k : Fin m, (y p + y k)) *
            ((∏ k ∈ Finset.univ.erase p, (y p - y k)) / (∏ k : Fin m, (y p + y k))) := by
        rw [← heval]
        field_simp [hnum_ne p]
      exact mul_left_cancel₀ hpref_ne hmul
    rw [hsum_val]
    dsimp only [c]
    field_simp [hden_ne p, hnum_ne p]
  · have hzero_lhs : ∏ k ∈ Finset.univ.erase p, (-y q + y k) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hpq, Finset.mem_univ q⟩) ?_
      ring
    rw [hzero_lhs] at heval
    have hsum_zero : ∑ r : Fin m, c r / ((y p + y r) * (y r + y q)) = 0 := by
      have := (mul_eq_zero.mp heval.symm).resolve_left hpref_ne
      exact this
    rw [hsum_zero, mul_zero]

private lemma prod_le_prod_of_subset_one_le {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    {f : ι → ℝ} (hst : s ⊆ t) (hf : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have h1 : 1 ≤ ∏ i ∈ t \ s, f i :=
    Finset.one_le_prod fun i hi => hf i (Finset.mem_sdiff.mp hi).1
  have h0 : 0 ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg fun i hi => le_trans zero_le_one (hf i (hst hi))
  nlinarith

private lemma cauchy_quadForm_lower_bound {m : ℕ} (y : Fin m → ℝ) (hy : ∀ i, 0 < y i)
    (hinj : Function.Injective y) :
    let M : Matrix (Fin m) (Fin m) ℝ := fun p q => 1 / (y p + y q)
    let T : ℝ := ∑ p : Fin m,
      (2 * y p) * ∏ k ∈ Finset.univ.erase p, ((y p + y k) / (y p - y k)) ^ 2
    0 < T → ∀ v : Fin m → ℝ, (1 / T) * normSq v ≤ quadForm M v := by
  intro M T hTpos v
  let c : Fin m → ℝ := fun p =>
    (∏ k : Fin m, (y p + y k)) / (∏ k ∈ Finset.univ.erase p, (y p - y k))
  let B : Matrix (Fin m) (Fin m) ℝ := fun p q => c p * c q / (y p + y q)
  have hMB : M * B = 1 := cauchy_inverse_mul y hy hinj
  have hMt : Mᵀ = M := by
    ext a b
    rw [Matrix.transpose_apply]
    dsimp only [M]
    rw [add_comm]
  have hBt : Bᵀ = B := by
    ext a b
    rw [Matrix.transpose_apply]
    dsimp only [B]
    rw [add_comm, mul_comm]
  have hBM : B * M = 1 := by
    have := congr_arg Matrix.transpose hMB
    simpa only [Matrix.transpose_mul, Matrix.transpose_one, hMt, hBt] using this
  have hM : M.IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply, star_trivial]
    dsimp only [M]
    rw [add_comm]
  have hB_trace : B.trace = T := by
    simp only [Matrix.trace, Matrix.diag, B, T]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [c]
    have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin m))
      (fun k => y p + y k) (Finset.mem_univ p)
    have hden_ne : (∏ k ∈ Finset.univ.erase p, (y p - y k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k hk =>
        sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hk).1 (hinj h.symm)
    have hyp : y p ≠ 0 := ne_of_gt (hy p)
    rw [← hsplit, Finset.prod_pow, Finset.prod_div_distrib]
    field_simp [hden_ne, hyp]
    ring
  -- Every eigenvalue of M is > 0
  have heig_pos : ∀ i : Fin m, 0 < hM.eigenvalues i := by
    intro i
    let u := hM.eigenvectorBasis i
    have hq := quadForm_cauchy_nonneg y hy u.ofLp
    have hmul : M *ᵥ u.ofLp = hM.eigenvalues i • u.ofLp := hM.mulVec_eigenvectorBasis i
    have hne : hM.eigenvalues i ≠ 0 := by
      intro hz
      have hMu : M *ᵥ u.ofLp = 0 := by rw [hmul, hz, zero_smul]
      have hu0 : u.ofLp = 0 := by
        calc
          u.ofLp = (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ u.ofLp := (Matrix.one_mulVec _).symm
          _ = (B * M) *ᵥ u.ofLp := by rw [hBM]
          _ = B *ᵥ (M *ᵥ u.ofLp) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hMu, Matrix.mulVec_zero]
      have hu_norm : ‖u‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i
      have : u = 0 := by ext k; exact congr_fun hu0 k
      rw [this, norm_zero] at hu_norm
      norm_num at hu_norm
    have hge : 0 ≤ hM.eigenvalues i := by
      have h1 : quadForm M u.ofLp = ⟪u, Matrix.toEuclideanLin M u⟫ :=
        (inner_toEuclideanLin_eq_quadForm M u).symm
      have h2 : Matrix.toEuclideanLin M u = hM.eigenvalues i • u := by
        ext k
        simpa [Matrix.toLpLin_apply] using congr_fun hmul k
      rw [h2, inner_smul_right, real_inner_self_eq_norm_sq,
        hM.eigenvectorBasis.orthonormal.1 i] at h1
      simp only [one_pow, mul_one] at h1
      linarith
    exact lt_of_le_of_ne hge (Ne.symm hne)
  -- Express B = U * diag(λ⁻¹) * star U using eigenvectorUnitary so trace B = ∑ λ_i⁻¹
  have hsum_inv : ∑ i : Fin m, (hM.eigenvalues i)⁻¹ = B.trace := by
    let U : Matrix (Fin m) (Fin m) ℝ := hM.eigenvectorUnitary.1
    let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal hM.eigenvalues
    let Dinv : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun i => (hM.eigenvalues i)⁻¹)
    have hU_mul : U * star U = 1 := hM.eigenvectorUnitary.2.2
    have hU_mul' : star U * U = 1 := hM.eigenvectorUnitary.2.1
    have hspec : M = U * D * star U := by
      simpa only [U, D, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp]
        using hM.spectral_theorem
    have hDD : D * Dinv = 1 := by
      ext i j
      simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hij
      · exact mul_inv_cancel₀ (ne_of_gt (heig_pos i))
      · rfl
    have hB_eq : B = U * Dinv * star U := by
      have hM_mul : M * (U * Dinv * star U) = 1 := by
        calc
          M * (U * Dinv * star U)
              = U * D * (star U * U) * Dinv * star U := by rw [hspec]; simp only [Matrix.mul_assoc]
          _ = U * (D * Dinv) * star U := by rw [hU_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * star U := by rw [hDD, Matrix.mul_one]
          _ = 1 := hU_mul
      calc
        B = B * 1 := (Matrix.mul_one B).symm
        _ = B * (M * (U * Dinv * star U)) := by rw [hM_mul]
        _ = (B * M) * (U * Dinv * star U) := (Matrix.mul_assoc B M (U * Dinv * star U)).symm
        _ = U * Dinv * star U := by rw [hBM, Matrix.one_mul]
    rw [hB_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_mul', Matrix.one_mul]
    simp [Dinv, Matrix.trace]
  -- Hence every eigenvalue₀ i ≥ 1 / T
  have heig0_ge : ∀ i : Fin (Fintype.card (Fin m)), 1 / T ≤ hM.eigenvalues₀ i := by
    intro i
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
    have hval : hM.eigenvalues (e i) = hM.eigenvalues₀ i := by
      simp [Matrix.IsHermitian.eigenvalues, e]
    have hpos : 0 < hM.eigenvalues₀ i := by rw [← hval]; exact heig_pos (e i)
    have hinv_le : (hM.eigenvalues₀ i)⁻¹ ≤ T := by
      rw [← hB_trace, ← hsum_inv, ← hval]
      exact Finset.single_le_sum (fun k _ => inv_nonneg.mpr (le_of_lt (heig_pos k)))
        (Finset.mem_univ (e i))
    rw [one_div]
    have := inv_anti₀ (inv_pos.mpr hpos) hinv_le
    rwa [inv_inv] at this
  -- Conclude via spectral expansion
  let w : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v
  obtain ⟨hnorm, hquad⟩ := spectral_expand hM w
  have hwv : w.ofLp = v := rfl
  rw [← hwv, hquad, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (heig0_ge i) (sq_nonneg _)

private lemma exp_neg_le_one_sub_half {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    Real.exp (-w) ≤ 1 - w / 2 := by
  have h1 : 1 + w ≤ Real.exp w := by linarith [Real.add_one_le_exp w]
  have h2 : (1 + w) * (1 - w / 2) ≤ 1 + w / 2 := by nlinarith
  have h3 : 1 ≤ (1 + w) * (1 - w / 2) := by nlinarith
  have h4 : (1 + w)⁻¹ ≤ 1 - w / 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have h5 : Real.exp (-w) ≤ (1 + w)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) h1
  linarith

private lemma lower_bound_squareNodes :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ j : ℕ in atTop,
      Real.exp (-b * Real.sqrt (j : ℝ)) ≤ limitingEigen squareNodes j := by
  refine ⟨110, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (10000 : ℕ)] with j hj
  set s : ℝ := Real.sqrt (j : ℝ)
  have hs_ge : 100 ≤ s := by
    have h4 : (100 : ℝ) ^ 2 ≤ (j : ℝ) := by
      have : (10000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith
    have := Real.sqrt_le_sqrt h4
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hs_pos : 0 < s := by linarith
  have hs_sq : s ^ 2 = (j : ℝ) := Real.sq_sqrt (by positivity)
  set α : ℝ := 1 / (2 * s)
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 := by
    dsimp [α]
    rw [div_le_one (by positivity)]
    linarith
  -- Choose strictly increasing indices n p ≈ 10 * s * exp(p / (2 s))
  let n : Fin (j + 1) → ℕ := fun p => Nat.floor (10 * s * Real.exp ((p.val : ℝ) / (2 * s)))
  let y : Fin (j + 1) → ℝ := fun p => squareNodes (n p)
  have hy_pos : ∀ p, 0 < y p := fun p => squareNodes_pos (n p)
  have hn_bounds : ∀ p : Fin (j + 1),
      10 * s * Real.exp ((p.val : ℝ) / (2 * s)) < (n p : ℝ) + 1 ∧
      (n p : ℝ) + 1 ≤ (10 * s + 1) * Real.exp ((p.val : ℝ) / (2 * s)) := by
    intro p
    have h1 := Nat.lt_floor_add_one (10 * s * Real.exp ((p.val : ℝ) / (2 * s)))
    have h2 := Nat.floor_le (show 0 ≤ 10 * s * Real.exp ((p.val : ℝ) / (2 * s)) by positivity)
    have hexp1 : 1 ≤ Real.exp ((p.val : ℝ) / (2 * s)) :=
      Real.one_le_exp (by positivity)
    exact ⟨h1, by nlinarith⟩
  -- Separation bound for p < q
  have hy_ratio : ∀ p q : Fin (j + 1), p < q →
      Real.exp (α * ((q.val - p.val : ℕ) : ℝ)) ≤ y q / y p := by
    intro p q hpq
    have hdp : 1 ≤ q.val - p.val := Nat.sub_pos_of_lt hpq
    have hd_real : (1 : ℝ) ≤ ((q.val - p.val : ℕ) : ℝ) := by exact_mod_cast hdp
    have hsub_cast : ((q.val - p.val : ℕ) : ℝ) = (q.val : ℝ) - (p.val : ℝ) :=
      Nat.cast_sub (le_of_lt hpq)
    have h1 : 10 * s / (10 * s + 1) * Real.exp (((q.val - p.val : ℕ) : ℝ) / (2 * s)) ≤
        ((n q : ℝ) + 1) / ((n p : ℝ) + 1) := by
      have hq1 := (hn_bounds q).1
      have hp2 := (hn_bounds p).2
      have hquot : Real.exp (((q.val - p.val : ℕ) : ℝ) / (2 * s)) =
          Real.exp ((q.val : ℝ) / (2 * s)) / Real.exp ((p.val : ℝ) / (2 * s)) := by
        rw [← Real.exp_sub, hsub_cast]; congr 1; ring
      rw [hquot]
      have hpos1 : 0 < (10 * s + 1) * Real.exp ((p.val : ℝ) / (2 * s)) := by positivity
      have hpos2 : 0 < (n p : ℝ) + 1 := by positivity
      rw [div_mul_div_comm]
      exact div_le_div₀ (by positivity) (le_of_lt hq1) hpos2 hp2
    have h10s : Real.exp (-(1 / (10 * s))) ≤ 10 * s / (10 * s + 1) := by
      have hle : 1 + 1 / (10 * s) ≤ Real.exp (1 / (10 * s)) := by
        linarith [Real.add_one_le_exp (1 / (10 * s))]
      have hrew : 10 * s / (10 * s + 1) = (1 + 1 / (10 * s))⁻¹ := by
        field_simp [ne_of_gt hs_pos]
      rw [hrew, Real.exp_neg]
      exact inv_anti₀ (by positivity) hle
    have hroot : Real.exp (α * ((q.val - p.val : ℕ) : ℝ) / 2) ≤
        ((n q : ℝ) + 1) / ((n p : ℝ) + 1) := by
      refine le_trans ?_ h1
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h10s (by positivity))
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      dsimp [α]
      have hmul : (1 / (2 * s)) * ((q.val - p.val : ℕ) : ℝ) / 2 =
          ((q.val - p.val : ℕ) : ℝ) / (4 * s) := by ring
      rw [hmul]
      have hdiff : ((q.val - p.val : ℕ) : ℝ) / (2 * s) - ((q.val - p.val : ℕ) : ℝ) / (4 * s) =
          ((q.val - p.val : ℕ) : ℝ) / (4 * s) := by ring
      have : 1 / (10 * s) ≤ ((q.val - p.val : ℕ) : ℝ) / (4 * s) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have hsq : (Real.exp (α * ((q.val - p.val : ℕ) : ℝ) / 2)) ^ 2 ≤
        (((n q : ℝ) + 1) / ((n p : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hroot 2
    have hlhs : (Real.exp (α * ((q.val - p.val : ℕ) : ℝ) / 2)) ^ 2 =
        Real.exp (α * ((q.val - p.val : ℕ) : ℝ)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hrhs : (((n q : ℝ) + 1) / ((n p : ℝ) + 1)) ^ 2 = y q / y p := by
      simp [y, squareNodes, div_pow]
    rwa [hlhs, hrhs] at hsq
  have hy_strict : StrictMono y := by
    intro p q hpq
    have hgt1 : 1 < Real.exp (α * ((q.val - p.val : ℕ) : ℝ)) := by
      rw [Real.one_lt_exp_iff]
      have hdp : 0 < q.val - p.val := Nat.sub_pos_of_lt hpq
      have : (0 : ℝ) < ((q.val - p.val : ℕ) : ℝ) := by exact_mod_cast hdp
      positivity
    have hratio := lt_of_lt_of_le hgt1 (hy_ratio p q hpq)
    exact (one_lt_div (hy_pos p)).mp hratio
  have hn_strict : StrictMono n := by
    intro p q hpq
    have hlt := hy_strict hpq
    by_contra hge
    have hle : n q ≤ n p := not_lt.mp hge
    exact not_lt.mpr (squareNodes_strictMono.monotone hle) hlt
  -- Bound the geometric product P = ∏_{d=1}^j (1 + exp(-α d)) / (1 - exp(-α d)) ≤ exp(24 * s)
  have hP_bound :
      ∏ d ∈ Finset.Icc 1 j,
        ((1 + Real.exp (-α * (d : ℝ))) / (1 - Real.exp (-α * (d : ℝ)))) ≤
      Real.exp (24 * s) := by
    set L : ℕ := Nat.floor (2 * s)
    have hL_le : (L : ℝ) ≤ 2 * s := Nat.floor_le (by positivity)
    have hL_gt : 2 * s - 1 < (L : ℝ) := by linarith [Nat.lt_floor_add_one (2 * s)]
    have hL_ge_s : s ≤ (L : ℝ) := by linarith
    have hL_pos : 1 ≤ L := by
      have : (1 : ℝ) < (L : ℝ) := by linarith
      exact_mod_cast le_of_lt this
    have hsplit := (Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 j)
      (fun d : ℕ => d ≤ L)
      (fun d : ℕ => (1 + Real.exp (-α * (d : ℝ))) / (1 - Real.exp (-α * (d : ℝ))))).symm
    rw [hsplit]
    -- Small d ≤ L
    have hsmall :
        ∏ d ∈ (Finset.Icc 1 j).filter (fun d => d ≤ L),
          ((1 + Real.exp (-α * (d : ℝ))) / (1 - Real.exp (-α * (d : ℝ)))) ≤
        Real.exp (8 * s) := by
      have hterm : ∀ d ∈ (Finset.Icc 1 j).filter (fun d => d ≤ L),
          (1 + Real.exp (-α * (d : ℝ))) / (1 - Real.exp (-α * (d : ℝ))) ≤ 8 * s / (d : ℝ) := by
        intro d hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        have hdL : d ≤ L := (Finset.mem_filter.mp hd).2
        have hw0 : 0 ≤ α * (d : ℝ) := by positivity
        have hw1 : α * (d : ℝ) ≤ 1 := by
          dsimp [α]
          have : (d : ℝ) ≤ 2 * s := le_trans (by exact_mod_cast hdL) hL_le
          rw [show 1 / (2 * s) * (d : ℝ) = (d : ℝ) / (2 * s) by ring]
          exact (div_le_one (by positivity)).mpr this
        have hexp_le := exp_neg_le_one_sub_half hw0 hw1
        have hden : (α * (d : ℝ)) / 2 ≤ 1 - Real.exp (-α * (d : ℝ)) := by
          rw [show -α * (d : ℝ) = -(α * (d : ℝ)) by ring]; linarith
        have hnum : 1 + Real.exp (-α * (d : ℝ)) ≤ 2 := by
          have : Real.exp (-α * (d : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          linarith
        have hden_pos : 0 < (α * (d : ℝ)) / 2 := by
          have : (0 : ℝ) < (d : ℝ) := by positivity
          positivity
        calc
          (1 + Real.exp (-α * (d : ℝ))) / (1 - Real.exp (-α * (d : ℝ)))
              ≤ 2 / ((α * (d : ℝ)) / 2) :=
                div_le_div₀ (by norm_num) hnum hden_pos hden
          _ = 8 * s / (d : ℝ) := by dsimp [α]; field_simp [ne_of_gt hs_pos]; ring
      have hsub : (Finset.Icc 1 j).filter (fun d => d ≤ L) ⊆ Finset.Icc 1 L := by
        intro d hd
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1,
          (Finset.mem_filter.mp hd).2⟩
      have hge1 : ∀ d ∈ Finset.Icc 1 L, (1 : ℝ) ≤ 8 * s / (d : ℝ) := by
        intro d hd
        have hd1 : (0 : ℝ) < (d : ℝ) := by
          have := (Finset.mem_Icc.mp hd).1; positivity
        have hd2 : (d : ℝ) ≤ 2 * s := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hd).2) hL_le
        rw [one_le_div hd1]
        linarith
      have hprod_le :
          ∏ d ∈ (Finset.Icc 1 j).filter (fun d => d ≤ L),
            ((1 + Real.exp (-α * (d : ℝ))) / (1 - Real.exp (-α * (d : ℝ)))) ≤
          ∏ d ∈ Finset.Icc 1 L, (8 * s / (d : ℝ)) := by
        calc
          ∏ d ∈ (Finset.Icc 1 j).filter (fun d => d ≤ L), _
              ≤ ∏ d ∈ (Finset.Icc 1 j).filter (fun d => d ≤ L), (8 * s / (d : ℝ)) :=
                Finset.prod_le_prod (fun d hd => by
                  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
                  have hpos : 0 < 1 - Real.exp (-α * (d : ℝ)) := by
                    have : Real.exp (-α * (d : ℝ)) < 1 :=
                      Real.exp_lt_one_iff.mpr (by
                        have : (0 : ℝ) < (d : ℝ) := by positivity
                        nlinarith)
                    linarith
                  positivity) hterm
          _ ≤ ∏ d ∈ Finset.Icc 1 L, (8 * s / (d : ℝ)) :=
                prod_le_prod_of_subset_one_le hsub hge1
      have hprod_eq : ∏ d ∈ Finset.Icc 1 L, (8 * s / (d : ℝ)) = (8 * s) ^ L / (L.factorial : ℝ) := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
        congr 1
        have hfac : ∀ k : ℕ, ∏ d ∈ Finset.Icc 1 k, (d : ℝ) = (k.factorial : ℝ) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.prod_Icc_succ_top (Nat.succ_pos k), ih, Nat.factorial_succ]
            push_cast; ring
        exact hfac L
      have hfact_L : (L : ℝ) ^ L / (L.factorial : ℝ) ≤ Real.exp (L : ℝ) := by
        have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ (L : ℝ) by positivity) (L + 1)
        exact le_trans (Finset.single_le_sum (f := fun i => (L : ℝ) ^ i / (i.factorial : ℝ))
          (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self L))) hsum
      have he3 : (8 : ℝ) ≤ Real.exp 3 := by
        have h2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have h3 : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) (le_of_lt h2) 3
        rw [← Real.exp_nat_mul] at h3
        norm_num at h3
        exact h3
      have h8sL : 8 * s / (L : ℝ) ≤ Real.exp 3 := by
        have : 8 * s / (L : ℝ) ≤ 8 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        linarith
      calc
        ∏ d ∈ (Finset.Icc 1 j).filter (fun d => d ≤ L), _
            ≤ (8 * s) ^ L / (L.factorial : ℝ) := by rw [← hprod_eq]; exact hprod_le
        _ = (8 * s / (L : ℝ)) ^ L * ((L : ℝ) ^ L / (L.factorial : ℝ)) := by
              rw [div_pow]; field_simp [ne_of_gt (show (0 : ℝ) < (L : ℝ) by positivity)]
        _ ≤ (Real.exp 3) ^ L * Real.exp (L : ℝ) :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) h8sL L) hfact_L (by positivity) (by positivity)
        _ = Real.exp (4 * (L : ℝ)) := by
              rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (8 * s) := Real.exp_le_exp.mpr (by linarith)
    -- Large d > L
    have hlarge :
        ∏ d ∈ (Finset.Icc 1 j).filter (fun d => ¬ d ≤ L),
          ((1 + Real.exp (-α * (d : ℝ))) / (1 - Real.exp (-α * (d : ℝ)))) ≤
        Real.exp (16 * s) := by
      have hterm : ∀ d ∈ (Finset.Icc 1 j).filter (fun d => ¬ d ≤ L),
          (1 + Real.exp (-α * (d : ℝ))) / (1 - Real.exp (-α * (d : ℝ))) ≤
            Real.exp (4 * Real.exp (-α * (d : ℝ))) := by
        intro d hd
        have hdL : L < d := not_le.mp (Finset.mem_filter.mp hd).2
        have hL1 : (L : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hdL
        have hαd : 1 ≤ α * (d : ℝ) := by
          dsimp [α]
          rw [show 1 / (2 * s) * (d : ℝ) = (d : ℝ) / (2 * s) by ring, one_le_div (by positivity)]
          linarith
        set u : ℝ := Real.exp (-α * (d : ℝ))
        have hu_pos : 0 < u := Real.exp_pos _
        have hu_le : u ≤ 1 / 2 := by
          have he1 : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
          have h1 : u ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
          rw [Real.exp_neg] at h1
          have h2 : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he1
          linarith
        have hfrac : (1 + u) / (1 - u) ≤ 1 + 4 * u := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        exact le_trans hfrac (by linarith [Real.add_one_le_exp (4 * u)])
      have hprod1 :
          ∏ d ∈ (Finset.Icc 1 j).filter (fun d => ¬ d ≤ L),
            ((1 + Real.exp (-α * (d : ℝ))) / (1 - Real.exp (-α * (d : ℝ)))) ≤
          Real.exp (∑ d ∈ (Finset.Icc 1 j).filter (fun d => ¬ d ≤ L),
            4 * Real.exp (-α * (d : ℝ))) := by
        rw [Real.exp_sum]
        refine Finset.prod_le_prod (fun d hd => ?_) hterm
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        have hpos : 0 < 1 - Real.exp (-α * (d : ℝ)) := by
          have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
          have : Real.exp (-α * (d : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
          linarith
        positivity
      refine le_trans hprod1 (Real.exp_le_exp.mpr ?_)
      have hsum_sub :
          ∑ d ∈ (Finset.Icc 1 j).filter (fun d => ¬ d ≤ L), 4 * Real.exp (-α * (d : ℝ)) ≤
            4 * ∑ d ∈ Finset.range (j + 1), (Real.exp (-α)) ^ d := by
        rw [Finset.mul_sum]
        have hsub2 : (Finset.Icc 1 j).filter (fun d => ¬ d ≤ L) ⊆ Finset.range (j + 1) := by
          intro d hd
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2)
        have heq_pow : ∀ d : ℕ, 4 * Real.exp (-α * (d : ℝ)) = 4 * (Real.exp (-α)) ^ d := by
          intro d; rw [← Real.exp_nat_mul]; congr 2; ring
        simp_rw [heq_pow]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => by positivity
      have hgeom : ∑ d ∈ Finset.range (j + 1), (Real.exp (-α)) ^ d ≤ 1 / (1 - Real.exp (-α)) := by
        have hlt1 : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        rw [geom_sum_eq (ne_of_lt hlt1)]
        have hneg_num : ((Real.exp (-α)) ^ (j + 1) - 1) / (Real.exp (-α) - 1) =
            (1 - (Real.exp (-α)) ^ (j + 1)) / (1 - Real.exp (-α)) := by
          have hne1 : Real.exp (-α) - 1 ≠ 0 := by linarith
          have hne2 : 1 - Real.exp (-α) ≠ 0 := by linarith
          field_simp [hne1, hne2]
          ring
        rw [hneg_num]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (le_of_lt (Real.exp_pos (-α))) (j + 1)])
          (by linarith)
      have hden_α : 1 / (1 - Real.exp (-α)) ≤ 4 * s := by
        have h1 := exp_neg_le_one_sub_half (le_of_lt hα_pos) hα_le
        have h2 : α / 2 ≤ 1 - Real.exp (-α) := by linarith
        calc
          1 / (1 - Real.exp (-α)) ≤ 1 / (α / 2) :=
            one_div_le_one_div_of_le (by positivity) h2
          _ = 4 * s := by dsimp [α]; field_simp [ne_of_gt hs_pos]; ring
      linarith
    calc
      (∏ d ∈ (Finset.Icc 1 j).filter (fun d => d ≤ L), _) *
          (∏ d ∈ (Finset.Icc 1 j).filter (fun d => ¬ d ≤ L), _)
          ≤ Real.exp (8 * s) * Real.exp (16 * s) :=
            mul_le_mul hsmall hlarge (Finset.prod_nonneg fun d hd => by
              have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
              have hpos : 0 < 1 - Real.exp (-α * (d : ℝ)) := by
                have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
                have : Real.exp (-α * (d : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
                linarith
              positivity) (by positivity)
      _ = Real.exp (24 * s) := by rw [← Real.exp_add]; congr 1; ring
  -- Bound T = ∑ p, 2 * y p * ∏_{k ≠ p} ((y p + y k) / (y p - y k))^2 ≤ exp(110 * s)
  set T : ℝ := ∑ p : Fin (j + 1),
    (2 * y p) * ∏ k ∈ Finset.univ.erase p, ((y p + y k) / (y p - y k)) ^ 2
  have hT_pos : 0 < T := by
    refine Finset.sum_pos (fun p _ => ?_) Finset.univ_nonempty
    refine mul_pos (by linarith [hy_pos p]) ?_
    refine Finset.prod_pos fun k hk => sq_pos_of_ne_zero ?_
    have hne : k ≠ p := (Finset.mem_erase.mp hk).1
    exact div_ne_zero (ne_of_gt (add_pos (hy_pos p) (hy_pos k)))
      (sub_ne_zero.mpr fun h => hne (hy_strict.injective h.symm))
  have hT_le : T ≤ Real.exp (110 * s) := by
    -- Bound each factor ((y p + y k) / (y p - y k))^2
    have hprod_p : ∀ p : Fin (j + 1),
        ∏ k ∈ Finset.univ.erase p, ((y p + y k) / (y p - y k)) ^ 2 ≤ Real.exp (96 * s) := by
      intro p
      have hfactor : ∀ k ∈ Finset.univ.erase p,
          ((y p + y k) / (y p - y k)) ^ 2 ≤
            ((1 + Real.exp (-α * (Int.natAbs ((k.val : ℤ) - (p.val : ℤ)) : ℝ))) /
              (1 - Real.exp (-α * (Int.natAbs ((k.val : ℤ) - (p.val : ℤ)) : ℝ)))) ^ 2 := by
        intro k hk
        have hne : k ≠ p := (Finset.mem_erase.mp hk).1
        have hmono_ratio : ∀ u v : ℝ, 0 < u → u ≤ v → v < 1 →
            (1 + u) / (1 - u) ≤ (1 + v) / (1 - v) := by
          intro u v _ huv hv1
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith
        rcases lt_or_gt_of_ne hne with hkp | hpk
        · -- k < p
          have hd : Int.natAbs ((k.val : ℤ) - (p.val : ℤ)) = p.val - k.val := by omega
          rw [hd]
          have hr := hy_ratio k p hkp
          have hu_le : y k / y p ≤ Real.exp (-α * ((p.val - k.val : ℕ) : ℝ)) := by
            rw [show -α * ((p.val - k.val : ℕ) : ℝ) = -(α * ((p.val - k.val : ℕ) : ℝ)) by ring,
              Real.exp_neg]
            have := inv_anti₀ (Real.exp_pos _) hr
            rwa [inv_div] at this
          have hv1 : Real.exp (-α * ((p.val - k.val : ℕ) : ℝ)) < 1 := by
            rw [Real.exp_lt_one_iff]
            have : (0 : ℝ) < ((p.val - k.val : ℕ) : ℝ) := by
              exact_mod_cast Nat.sub_pos_of_lt hkp
            nlinarith
          have hrew : (y p + y k) / (y p - y k) = (1 + y k / y p) / (1 - y k / y p) := by
            field_simp [ne_of_gt (hy_pos p)]
          rw [hrew]
          exact pow_le_pow_left₀ (by
            have : y k / y p < 1 := lt_of_le_of_lt hu_le hv1
            have : 0 < y k / y p := div_pos (hy_pos k) (hy_pos p)
            positivity) (hmono_ratio _ _ (div_pos (hy_pos k) (hy_pos p)) hu_le hv1) 2
        · -- p < k
          have hd : Int.natAbs ((k.val : ℤ) - (p.val : ℤ)) = k.val - p.val := by omega
          rw [hd]
          have hr := hy_ratio p k hpk
          have hu_le : y p / y k ≤ Real.exp (-α * ((k.val - p.val : ℕ) : ℝ)) := by
            rw [show -α * ((k.val - p.val : ℕ) : ℝ) = -(α * ((k.val - p.val : ℕ) : ℝ)) by ring,
              Real.exp_neg]
            have := inv_anti₀ (Real.exp_pos _) hr
            rwa [inv_div] at this
          have hv1 : Real.exp (-α * ((k.val - p.val : ℕ) : ℝ)) < 1 := by
            rw [Real.exp_lt_one_iff]
            have : (0 : ℝ) < ((k.val - p.val : ℕ) : ℝ) := by
              exact_mod_cast Nat.sub_pos_of_lt hpk
            nlinarith
          have hrew : ((y p + y k) / (y p - y k)) ^ 2 = ((1 + y p / y k) / (1 - y p / y k)) ^ 2 := by
            have h1 : (y p + y k) / (y p - y k) = -((1 + y p / y k) / (1 - y p / y k)) := by
              have hne1 : y p - y k ≠ 0 := ne_of_lt (sub_neg.mpr (hy_strict hpk))
              have hne2 : 1 - y p / y k ≠ 0 := by
                have : y p / y k < 1 := lt_of_le_of_lt hu_le hv1; linarith
              have hne3 : y k - y p ≠ 0 := ne_of_gt (sub_pos.mpr (hy_strict hpk))
              rw [div_eq_iff hne1]
              have hsimp : (1 + y p / y k) / (1 - y p / y k) = (y k + y p) / (y k - y p) := by
                field_simp [ne_of_gt (hy_pos k), hne2, hne3]
              rw [hsimp]
              field_simp [hne3]
              ring
            rw [h1, neg_sq]
          rw [hrew]
          exact pow_le_pow_left₀ (by
            have : y p / y k < 1 := lt_of_le_of_lt hu_le hv1
            have : 0 < y p / y k := div_pos (hy_pos p) (hy_pos k)
            positivity) (hmono_ratio _ _ (div_pos (hy_pos p) (hy_pos k)) hu_le hv1) 2
      have hsplit_er : Finset.univ.erase p =
          (Finset.univ.filter (fun k : Fin (j + 1) => k < p)) ∪
          (Finset.univ.filter (fun k : Fin (j + 1) => p < k)) := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and]
        exact ne_iff_lt_or_gt
      have hdisj_er : Disjoint
          (Finset.univ.filter (fun k : Fin (j + 1) => k < p))
          (Finset.univ.filter (fun k : Fin (j + 1) => p < k)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_lt.mpr (le_of_lt h1) h2
      let g : ℕ → ℝ := fun d =>
        ((1 + Real.exp (-α * (d : ℝ))) / (1 - Real.exp (-α * (d : ℝ)))) ^ 2
      have hg_ge1 : ∀ d ∈ Finset.Icc 1 j, 1 ≤ g d := by
        intro d hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
        have hu0 : 0 < Real.exp (-α * (d : ℝ)) := Real.exp_pos _
        have hu1 : Real.exp (-α * (d : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
        have h1 : 1 ≤ (1 + Real.exp (-α * (d : ℝ))) / (1 - Real.exp (-α * (d : ℝ))) := by
          rw [one_le_div (by linarith)]; linarith
        dsimp [g]; nlinarith
      have hle_split :
          ∏ k ∈ Finset.univ.erase p, ((y p + y k) / (y p - y k)) ^ 2 ≤
            (∏ k ∈ Finset.univ.filter (fun k : Fin (j + 1) => k < p),
              g (Int.natAbs ((k.val : ℤ) - (p.val : ℤ)))) *
            (∏ k ∈ Finset.univ.filter (fun k : Fin (j + 1) => p < k),
              g (Int.natAbs ((k.val : ℤ) - (p.val : ℤ)))) := by
        have h1 := Finset.prod_le_prod (fun _ _ => sq_nonneg _) hfactor
        refine le_trans h1 ?_
        rw [hsplit_er, Finset.prod_union hdisj_er]
      have hleft :
          ∏ k ∈ Finset.univ.filter (fun k : Fin (j + 1) => k < p),
            g (Int.natAbs ((k.val : ℤ) - (p.val : ℤ))) ≤
          ∏ d ∈ Finset.Icc 1 j, g d := by
        let φ : Fin (j + 1) → ℕ := fun k => p.val - k.val
        have hrew : ∀ k ∈ Finset.univ.filter (fun k : Fin (j + 1) => k < p),
            g (Int.natAbs ((k.val : ℤ) - (p.val : ℤ))) = g (φ k) := by
          intro k hk
          have hkp : k.val < p.val := (Finset.mem_filter.mp hk).2
          congr 1; dsimp [φ]; omega
        rw [Finset.prod_congr rfl hrew]
        have hinj_φ : Set.InjOn φ ↑(Finset.univ.filter (fun k : Fin (j + 1) => k < p)) := by
          intro a ha b hb hab
          have ha' : a.val < p.val := (Finset.mem_filter.mp ha).2
          have hb' : b.val < p.val := (Finset.mem_filter.mp hb).2
          dsimp [φ] at hab
          exact Fin.ext (by omega)
        rw [← Finset.prod_image hinj_φ]
        refine prod_le_prod_of_subset_one_le ?_ hg_ge1
        intro d hd
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
        have hkp : k.val < p.val := (Finset.mem_filter.mp hk).2
        have hpj : p.val ≤ j := Nat.lt_succ_iff.mp p.isLt
        exact Finset.mem_Icc.mpr ⟨by dsimp [φ]; omega, by dsimp [φ]; omega⟩
      have hright :
          ∏ k ∈ Finset.univ.filter (fun k : Fin (j + 1) => p < k),
            g (Int.natAbs ((k.val : ℤ) - (p.val : ℤ))) ≤
          ∏ d ∈ Finset.Icc 1 j, g d := by
        let φ : Fin (j + 1) → ℕ := fun k => k.val - p.val
        have hrew : ∀ k ∈ Finset.univ.filter (fun k : Fin (j + 1) => p < k),
            g (Int.natAbs ((k.val : ℤ) - (p.val : ℤ))) = g (φ k) := by
          intro k hk
          have hpk : p.val < k.val := (Finset.mem_filter.mp hk).2
          congr 1; dsimp [φ]; omega
        rw [Finset.prod_congr rfl hrew]
        have hinj_φ : Set.InjOn φ ↑(Finset.univ.filter (fun k : Fin (j + 1) => p < k)) := by
          intro a ha b hb hab
          have ha' : p.val < a.val := (Finset.mem_filter.mp ha).2
          have hb' : p.val < b.val := (Finset.mem_filter.mp hb).2
          dsimp [φ] at hab
          exact Fin.ext (by omega)
        rw [← Finset.prod_image hinj_φ]
        refine prod_le_prod_of_subset_one_le ?_ hg_ge1
        intro d hd
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
        have hpk : p.val < k.val := (Finset.mem_filter.mp hk).2
        have hkj : k.val ≤ j := Nat.lt_succ_iff.mp k.isLt
        exact Finset.mem_Icc.mpr ⟨by dsimp [φ]; omega, by dsimp [φ]; omega⟩
      have hprod_g : ∏ d ∈ Finset.Icc 1 j, g d ≤ Real.exp (48 * s) := by
        have hsq : ∏ d ∈ Finset.Icc 1 j, g d =
            (∏ d ∈ Finset.Icc 1 j,
              ((1 + Real.exp (-α * (d : ℝ))) / (1 - Real.exp (-α * (d : ℝ))))) ^ 2 := by
          simp [g, Finset.prod_pow]
        rw [hsq]
        calc
          _ ≤ (Real.exp (24 * s)) ^ 2 :=
            pow_le_pow_left₀ (Finset.prod_nonneg fun d hd => by
              have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
              have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
              have : Real.exp (-α * (d : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
              positivity) hP_bound 2
          _ = Real.exp (48 * s) := by rw [sq, ← Real.exp_add]; congr 1; ring
      calc
        ∏ k ∈ Finset.univ.erase p, ((y p + y k) / (y p - y k)) ^ 2
            ≤ (∏ d ∈ Finset.Icc 1 j, g d) * (∏ d ∈ Finset.Icc 1 j, g d) :=
              le_trans hle_split (mul_le_mul hleft hright
                (Finset.prod_nonneg fun _ _ => sq_nonneg _)
                (Finset.prod_nonneg fun _ _ => sq_nonneg _))
        _ ≤ Real.exp (48 * s) * Real.exp (48 * s) :=
              mul_le_mul hprod_g hprod_g (Finset.prod_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = Real.exp (96 * s) := by rw [← Real.exp_add]; congr 1; ring
    -- Bound y p ≤ (11 * s)^2 * exp(s)
    have hyp_le : ∀ p : Fin (j + 1), y p ≤ (11 * s) ^ 2 * Real.exp s := by
      intro p
      have hp2 := (hn_bounds p).2
      have h10 : 10 * s + 1 ≤ 11 * s := by linarith
      have hp_le_j : (p.val : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp p.isLt
      have hexp_le : Real.exp ((p.val : ℝ) / (2 * s)) ≤ Real.exp (s / 2) := by
        refine Real.exp_le_exp.mpr ?_
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hs_sq]
      have hroot : (n p : ℝ) + 1 ≤ (11 * s) * Real.exp (s / 2) :=
        le_trans hp2 (mul_le_mul h10 hexp_le (by positivity) (by positivity))
      have hsq := pow_le_pow_left₀ (by positivity) hroot 2
      have hrhs : ((11 * s) * Real.exp (s / 2)) ^ 2 = (11 * s) ^ 2 * Real.exp s := by
        rw [mul_pow, sq (Real.exp (s / 2)), ← Real.exp_add]; congr 2; ring
      simpa [y, squareNodes, hrhs] using hsq
    have hpoly_exp : ((j + 1 : ℕ) : ℝ) * (2 * (11 * s) ^ 2) ≤ Real.exp (13 * s) := by
      have hj1 : ((j + 1 : ℕ) : ℝ) = s ^ 2 + 1 := by push_cast; linarith [hs_sq]
      rw [hj1]
      have h5 := Real.sum_le_exp_of_nonneg (show 0 ≤ 13 * s by positivity) 5
      have hsum5 : ∑ i ∈ Finset.range 5, (13 * s) ^ i / (i.factorial : ℝ) =
          1 + 13 * s + (13 * s) ^ 2 / 2 + (13 * s) ^ 3 / 6 + (13 * s) ^ 4 / 24 := by
        simp [Finset.sum_range_succ, Nat.factorial]
      rw [hsum5] at h5
      nlinarith
    calc
      T ≤ ∑ _p : Fin (j + 1), (2 * ((11 * s) ^ 2 * Real.exp s)) * Real.exp (96 * s) :=
            Finset.sum_le_sum fun p _ =>
              mul_le_mul (by linarith [hyp_le p]) (hprod_p p)
                (Finset.prod_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = (((j + 1 : ℕ) : ℝ) * (2 * (11 * s) ^ 2)) * (Real.exp s * Real.exp (96 * s)) := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      _ ≤ Real.exp (13 * s) * (Real.exp s * Real.exp (96 * s)) :=
            mul_le_mul_of_nonneg_right hpoly_exp (by positivity)
      _ = Real.exp (110 * s) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  -- Embed Fin (j + 1) → Fin (N + 1) where N = n ⟨j, Nat.lt_succ_self j⟩
  set N : ℕ := n ⟨j, Nat.lt_succ_self j⟩
  have hn_le_N : ∀ p : Fin (j + 1), n p ≤ N := fun p =>
    hn_strict.monotone (show p ≤ ⟨j, Nat.lt_succ_self j⟩ from Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp p.isLt))
  have hj_le_N : j ≤ N := by
    have : ∀ k : ℕ, (hk : k < j + 1) → k ≤ n ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hlt : n ⟨k, Nat.lt_of_succ_lt hk⟩ < n ⟨k + 1, hk⟩ :=
          hn_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
        have := ih (Nat.lt_of_succ_lt hk)
        omega
    exact this j (Nat.lt_succ_self j)
  let emb : Fin (j + 1) ↪ Fin (N + 1) :=
    ⟨fun p => ⟨n p, Nat.lt_succ_of_le (hn_le_N p)⟩,
      fun a b h => hn_strict.injective (congr_arg Fin.val h)⟩
  let ι : EuclideanSpace ℝ (Fin (j + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin (N + 1) =>
        if h : ∃ p : Fin (j + 1), emb p = i then v.ofLp h.choose else 0)
      map_add' := fun u v => by
        ext i; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun r u => by
        ext i; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  have hι_apply : ∀ (v : EuclideanSpace ℝ (Fin (j + 1))) (p : Fin (j + 1)),
      (ι v).ofLp (emb p) = v.ofLp p := by
    intro v p
    have hex : ∃ q : Fin (j + 1), emb q = emb p := ⟨p, rfl⟩
    simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hex]
    exact congr_arg v.ofLp (emb.injective hex.choose_spec)
  have hι_zero : ∀ (v : EuclideanSpace ℝ (Fin (j + 1))) (i : Fin (N + 1)),
      i ∉ Finset.univ.map emb → (ι v).ofLp i = 0 := by
    intro v i hi
    have hnex : ¬ ∃ q : Fin (j + 1), emb q = i := by
      rintro ⟨q, rfl⟩
      exact hi (Finset.mem_map.mpr ⟨q, Finset.mem_univ q, rfl⟩)
    simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, dif_neg hnex]
  have hι_inj : Function.Injective ι := by
    intro u v huv
    ext p
    have := congr_arg (fun w : EuclideanSpace ℝ (Fin (N + 1)) => w.ofLp (emb p)) huv
    rwa [hι_apply, hι_apply] at this
  have hι_norm : ∀ v : EuclideanSpace ℝ (Fin (j + 1)), normSq (ι v).ofLp = normSq v.ofLp := by
    intro v
    simp only [normSq]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))
      (fun i _ hi => by rw [hι_zero v i hi]; ring)]
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun p _ => by rw [hι_apply]
  have hι_quad : ∀ v : EuclideanSpace ℝ (Fin (j + 1)),
      quadForm (sectionMatrix squareNodes N) (ι v).ofLp =
        quadForm (fun p q => 1 / (y p + y q)) v.ofLp := by
    intro v
    simp only [quadForm]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))
      (fun i _ hi => Finset.sum_eq_zero fun k _ => by rw [hι_zero v i hi]; ring)]
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))
      (fun k _ hk => by rw [hι_zero v k hk]; ring)]
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hι_apply, hι_apply]
    rfl
  have hsec_ge : 1 / T ≤ sectionEigen squareNodes N j := by
    unfold sectionEigen
    rw [dif_pos hj_le_N]
    let hA := sectionMatrix_isHermitian squareNodes N
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin (N + 1))) := LinearMap.range ι
    have hdimV : j < Module.finrank ℝ V := by
      have h1 : Module.finrank ℝ V = Module.finrank ℝ (EuclideanSpace ℝ (Fin (j + 1))) :=
        LinearMap.finrank_range_of_inj hι_inj
      rw [h1, finrank_euclideanSpace_fin]
      omega
    refine le_eigenvalues₀_of_subspace hA ⟨j, by simpa using Nat.lt_succ_of_le hj_le_N⟩ V hdimV ?_
    rintro _ ⟨v, rfl⟩
    rw [hι_norm, hι_quad]
    exact cauchy_quadForm_lower_bound y hy_pos hy_strict.injective hT_pos v.ofLp
  have hbdd : BddAbove (Set.range fun M => sectionEigen squareNodes M j) := by
    refine ⟨(1 / 2) * ∑' i, 1 / squareNodes i, ?_⟩
    rintro _ ⟨M, rfl⟩
    exact sectionEigen_le_tsum squareNodes squareNodes_pos squareNodes_summable M j
  have hlim_ge : 1 / T ≤ limitingEigen squareNodes j :=
    le_trans hsec_ge (le_ciSup hbdd N)
  have hexp_le : Real.exp (-110 * s) ≤ 1 / T := by
    rw [show -110 * s = -(110 * s) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ hT_pos hT_le
  exact le_trans hexp_le hlim_ge

theorem main :
    (∀ x : ℕ → ℝ, (∀ i, 0 < x i) → StrictMono x → Summable (fun i => 1 / x i) →
      (∀ j, Tendsto (fun N => sectionEigen x N j) atTop (𝓝 (limitingEigen x j))) ∧
      Summable (limitingEigen x)) ∧
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ j : ℕ in atTop,
      Real.exp (-b * Real.sqrt (j : ℝ)) ≤ limitingEigen squareNodes j ∧
      limitingEigen squareNodes j ≤ Real.exp (-a * Real.sqrt (j : ℝ))) := by
  refine ⟨fun x hx hm hs => part1 x hx hm hs, ?_⟩
  obtain ⟨a, ha, hup⟩ := upper_bound_squareNodes
  obtain ⟨b, hb, hlo⟩ := lower_bound_squareNodes
  refine ⟨a, b, ha, hb, ?_⟩
  filter_upwards [hlo, hup] with j h1 h2
  exact ⟨h1, h2⟩

end MO435581Proof

theorem OMA.solution : type_of% @OMA.S_mo_435581.main :=
  MO435581Proof.main
