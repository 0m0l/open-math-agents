import OMAStatements.S_mo_435581
import Mathlib.LinearAlgebra.Lagrange

-- Problem: Spectrum of large Hilbert matrices
-- Upstream: formal-conjectures statements/mo-435581.lean:0 (declaration OMA.S_mo_435581.main)
-- Credit: @conwaypc98-netizen (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA_mo_435581

open Filter Topology BigOperators Matrix
open OMA.S_mo_435581

/-! ### Step 1: Positive semidefiniteness of Cauchy matrices -/

private lemma exp_ratio_tendsto (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ =>
      (1 / ((n : ℝ) + 1)) / (1 - Real.exp (-c * (1 / ((n : ℝ) + 1)))))
      atTop (𝓝 (1 / c)) := by
  have hzero : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hupper : Tendsto (fun n : ℕ => (1 + c * (1 / ((n : ℝ) + 1))) / c) atTop (𝓝 (1 / c)) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := c)).mul hzero)).div_const c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
  · intro n
    set h : ℝ := 1 / ((n : ℝ) + 1)
    have hh : 0 < h := by positivity
    have hu : 0 < c * h := mul_pos hc hh
    have hexp_lt : Real.exp (-c * h) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith
    have hden_pos : 0 < 1 - Real.exp (-c * h) := sub_pos.mpr hexp_lt
    have h1 : 1 - c * h ≤ Real.exp (-c * h) := by
      have := Real.add_one_le_exp (-c * h)
      linarith
    have hden_le : 1 - Real.exp (-c * h) ≤ c * h := by linarith
    rw [div_le_div_iff₀ hc hden_pos]
    nlinarith
  · intro n
    set h : ℝ := 1 / ((n : ℝ) + 1)
    have hh : 0 < h := by positivity
    have hu : 0 < c * h := mul_pos hc hh
    have hexp_lt : Real.exp (-c * h) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith
    have hden_pos : 0 < 1 - Real.exp (-c * h) := sub_pos.mpr hexp_lt
    have h1 : 1 + c * h ≤ Real.exp (c * h) := by
      have := Real.add_one_le_exp (c * h)
      linarith
    have h1pos : 0 < 1 + c * h := by linarith
    have hexp_le : Real.exp (-c * h) ≤ (1 + c * h)⁻¹ := by
      rw [show -c * h = -(c * h) by ring, Real.exp_neg]
      exact inv_anti₀ h1pos h1
    have hden_ge : c * h / (1 + c * h) ≤ 1 - Real.exp (-c * h) := by
      have hsub : 1 - (1 + c * h)⁻¹ = c * h / (1 + c * h) := by
        field_simp
        ring
      linarith
    rw [div_le_div_iff₀ hden_pos hc]
    have hmul : c * h ≤ (1 - Real.exp (-c * h)) * (1 + c * h) := by
      rwa [div_le_iff₀ h1pos] at hden_ge
    nlinarith

private lemma cauchy_quad_nonneg {ι : Type*} [Fintype ι] (y : ι → ℝ) (hy : ∀ i, 0 < y i)
    (v : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * (1 / (y i + y j)) * v j := by
  have hstep : ∀ h : ℝ, 0 < h →
      0 ≤ ∑ i, ∑ j, v i * (h / (1 - Real.exp (-(y i + y j) * h))) * v j := by
    intro h hh
    have hK : ∀ K : ℕ, 0 ≤ ∑ i, ∑ j,
        v i * (h * (1 - Real.exp (-(y i + y j) * h) ^ K) /
          (1 - Real.exp (-(y i + y j) * h))) * v j := by
      intro K
      have hnonneg : 0 ≤ h * ∑ k ∈ Finset.range K,
          (∑ i, v i * Real.exp (-(y i) * (k : ℝ) * h)) ^ 2 :=
        mul_nonneg hh.le (Finset.sum_nonneg fun k _ => sq_nonneg _)
      have heq : h * ∑ k ∈ Finset.range K, (∑ i, v i * Real.exp (-(y i) * (k : ℝ) * h)) ^ 2 =
          ∑ i, ∑ j, v i * (h * (1 - Real.exp (-(y i + y j) * h) ^ K) /
            (1 - Real.exp (-(y i + y j) * h))) * v j := by
        have hexpand : ∀ k : ℕ,
            (∑ i, v i * Real.exp (-(y i) * (k : ℝ) * h)) ^ 2 =
              ∑ i, ∑ j, v i * v j * (Real.exp (-(y i + y j) * h)) ^ k := by
          intro k
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [← Real.exp_nat_mul]
          have hexp : Real.exp (-(y i) * (k : ℝ) * h) * Real.exp (-(y j) * (k : ℝ) * h) =
              Real.exp ((k : ℝ) * (-(y i + y j) * h)) := by
            rw [← Real.exp_add]
            congr 1
            ring
          calc (v i * Real.exp (-(y i) * (k : ℝ) * h)) * (v j * Real.exp (-(y j) * (k : ℝ) * h))
              = v i * v j * (Real.exp (-(y i) * (k : ℝ) * h) * Real.exp (-(y j) * (k : ℝ) * h)) := by
                ring
            _ = v i * v j * Real.exp ((k : ℝ) * (-(y i + y j) * h)) := by rw [hexp]
        simp_rw [hexpand]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := Finset.range K)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum]
        set r : ℝ := Real.exp (-(y i + y j) * h)
        have hr_lt : r < 1 := by
          rw [Real.exp_lt_one_iff]
          nlinarith [hy i, hy j]
        have hr_ne : r ≠ 1 := ne_of_lt hr_lt
        rw [geom_sum_eq hr_ne]
        have h1mr : 1 - r ≠ 0 := sub_ne_zero.mpr hr_ne.symm
        have hrm1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr_ne
        field_simp
        ring
      linarith
    have htend : Tendsto (fun K : ℕ => ∑ i, ∑ j,
        v i * (h * (1 - Real.exp (-(y i + y j) * h) ^ K) /
          (1 - Real.exp (-(y i + y j) * h))) * v j)
        atTop (𝓝 (∑ i, ∑ j, v i * (h / (1 - Real.exp (-(y i + y j) * h))) * v j)) := by
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      have hr0 : 0 ≤ Real.exp (-(y i + y j) * h) := (Real.exp_pos _).le
      have hr1 : Real.exp (-(y i + y j) * h) < 1 := by
        rw [Real.exp_lt_one_iff]
        nlinarith [hy i, hy j]
      have hpow : Tendsto (fun K : ℕ => Real.exp (-(y i + y j) * h) ^ K) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
      have hmid : Tendsto (fun K : ℕ => h * (1 - Real.exp (-(y i + y j) * h) ^ K) /
          (1 - Real.exp (-(y i + y j) * h))) atTop (𝓝 (h / (1 - Real.exp (-(y i + y j) * h)))) := by
        simpa using (((tendsto_const_nhds (x := h)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow)).div_const
            (1 - Real.exp (-(y i + y j) * h)))
      exact (tendsto_const_nhds.mul hmid).mul tendsto_const_nhds
    exact ge_of_tendsto htend (Eventually.of_forall hK)
  have htend2 : Tendsto (fun n : ℕ => ∑ i, ∑ j,
      v i * ((1 / ((n : ℝ) + 1)) / (1 - Real.exp (-(y i + y j) * (1 / ((n : ℝ) + 1))))) * v j)
      atTop (𝓝 (∑ i, ∑ j, v i * (1 / (y i + y j)) * v j)) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    have hlim := exp_ratio_tendsto (y i + y j) (add_pos (hy i) (hy j))
    exact (tendsto_const_nhds.mul hlim).mul tendsto_const_nhds
  exact ge_of_tendsto htend2 (Eventually.of_forall fun n => hstep (1 / ((n : ℝ) + 1)) (by positivity))

/-! ### Step 2: Courant-Fischer Min-Max and Spectral Corollaries -/

private lemma inner_toEuclideanLin_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    inner ℝ x (Matrix.toEuclideanLin M x) =
      ∑ i, ∑ j, x.ofLp i * M i j * x.ofLp j := by
  rw [PiLp.inner_apply]
  simp_rw [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply,
    conj_trivial, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma norm_sq_euclidean {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ i, (x.ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_toEuclideanLin_spectral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (x : EuclideanSpace ℝ ι) :
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
    let b := hT.eigenvectorBasis finrank_euclideanSpace
    inner ℝ x (Matrix.toEuclideanLin M x) =
      ∑ k, hM.eigenvalues₀ k * (b.repr x k) ^ 2 := by
  intro hT b
  have hx : x = ∑ k, (b.repr x k) • b k := (b.sum_repr x).symm
  have hTx : Matrix.toEuclideanLin M x =
      ∑ k, (b.repr x k * hM.eigenvalues₀ k) • b k := by
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hT.apply_eigenvectorBasis finrank_euclideanSpace k, smul_smul]
    rfl
  calc inner ℝ x (Matrix.toEuclideanLin M x)
      = inner ℝ (∑ k, (b.repr x k) • b k)
          (∑ l, (b.repr x l * hM.eigenvalues₀ l) • b l) := by
        rw [hTx]; congr 1
    _ = ∑ k, hM.eigenvalues₀ k * (b.repr x k) ^ 2 := by
        rw [sum_inner]
        have hortho := orthonormal_iff_ite.mp b.orthonormal
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [inner_sum]
        simp_rw [real_inner_smul_left, real_inner_smul_right, hortho]
        simp [sq]
        ring

private lemma norm_sq_eq_sum_repr_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (x : EuclideanSpace ℝ ι) :
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
    let b := hT.eigenvectorBasis finrank_euclideanSpace
    ‖x‖ ^ 2 = ∑ k, (b.repr x k) ^ 2 := by
  intro hT b
  have := b.repr.norm_map x
  rw [← this, norm_sq_euclidean]

private lemma repr_eq_zero_of_mem_span_image {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ ι))
    (S : Finset (Fin m)) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ Submodule.span ℝ (b '' (S : Set (Fin m))))
    {k : Fin m} (hk : k ∉ S) :
    b.repr x k = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨l, hl, rfl⟩
    rw [b.repr_apply_apply, orthonormal_iff_ite.mp b.orthonormal]
    have hne : k ≠ l := fun h => hk (h ▸ hl)
    simp [hne]
  · simp
  · intro u v _ _ hu hv
    simp [hu, hv]
  · intro a u _ hu
    simp [hu]

private lemma eigenvalues₀_le_of_subspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (j : Fin (Fintype.card ι)) (C : ℝ)
    (W : Submodule ℝ (EuclideanSpace ℝ ι))
    (hWdim : Fintype.card ι - j.val ≤ Module.finrank ℝ W)
    (hW : ∀ x ∈ W, inner ℝ x (Matrix.toEuclideanLin M x) ≤ C * ‖x‖ ^ 2) :
    hM.eigenvalues₀ j ≤ C := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let S : Finset (Fin (Fintype.card ι)) := Finset.Iic j
  let U : Submodule ℝ (EuclideanSpace ℝ ι) := Submodule.span ℝ (b '' (S : Set _))
  have hUdim : Module.finrank ℝ U = j.val + 1 := by
    have hlin : LinearIndependent ℝ (fun k : S => b k.val) :=
      b.toBasis.linearIndependent.comp (fun k : S => k.val) Subtype.val_injective
    have himg : b '' (S : Set _) = Set.range (fun k : S => b k.val) := by
      ext y; simp
    rw [show U = Submodule.span ℝ (Set.range (fun k : S => b k.val)) by rw [← himg]]
    rw [finrank_span_eq_card hlin, Fintype.card_coe]
    simp [S]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hsup : Module.finrank ℝ (U ⊔ W : Submodule ℝ (EuclideanSpace ℝ ι)) ≤ Fintype.card ι := by
    calc Module.finrank ℝ (U ⊔ W : Submodule ℝ (EuclideanSpace ℝ ι))
        ≤ Module.finrank ℝ (EuclideanSpace ℝ ι) := Submodule.finrank_le _
      _ = Fintype.card ι := finrank_euclideanSpace
  have hinf_pos : 0 < Module.finrank ℝ (U ⊓ W : Submodule ℝ (EuclideanSpace ℝ ι)) := by
    have hjlt : j.val < Fintype.card ι := j.isLt
    omega
  have hinf_ne : (U ⊓ W : Submodule ℝ (EuclideanSpace ℝ ι)) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf_pos
    exact lt_irrefl 0 hinf_pos
  obtain ⟨x, hxUW, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
  obtain ⟨hxU, hxW⟩ := Submodule.mem_inf.mp hxUW
  have hlow : hM.eigenvalues₀ j * ‖x‖ ^ 2 ≤ inner ℝ x (Matrix.toEuclideanLin M x) := by
    rw [inner_toEuclideanLin_spectral hM x, norm_sq_eq_sum_repr_sq hM x, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k ∈ S
    · have hkj : k ≤ j := Finset.mem_Iic.mp hk
      exact mul_le_mul_of_nonneg_right (hM.eigenvalues₀_antitone hkj) (sq_nonneg _)
    · have hzero := repr_eq_zero_of_mem_span_image b S hxU hk
      change hM.eigenvalues₀ j * (b.repr x k) ^ 2 ≤ hM.eigenvalues₀ k * (b.repr x k) ^ 2
      rw [hzero]
      simp
  have hup := hW x hxW
  have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxne)
  nlinarith

private lemma le_eigenvalues₀_of_subspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (j : Fin (Fintype.card ι)) (C : ℝ)
    (U : Submodule ℝ (EuclideanSpace ℝ ι))
    (hUdim : j.val + 1 ≤ Module.finrank ℝ U)
    (hU : ∀ x ∈ U, C * ‖x‖ ^ 2 ≤ inner ℝ x (Matrix.toEuclideanLin M x)) :
    C ≤ hM.eigenvalues₀ j := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let S : Finset (Fin (Fintype.card ι)) := Finset.Ici j
  let W : Submodule ℝ (EuclideanSpace ℝ ι) := Submodule.span ℝ (b '' (S : Set _))
  have hWdim : Module.finrank ℝ W = Fintype.card ι - j.val := by
    have hlin : LinearIndependent ℝ (fun k : S => b k.val) :=
      b.toBasis.linearIndependent.comp (fun k : S => k.val) Subtype.val_injective
    have himg : b '' (S : Set _) = Set.range (fun k : S => b k.val) := by
      ext y; simp
    rw [show W = Submodule.span ℝ (Set.range (fun k : S => b k.val)) by rw [← himg]]
    rw [finrank_span_eq_card hlin, Fintype.card_coe]
    simp [S]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hsup : Module.finrank ℝ (U ⊔ W : Submodule ℝ (EuclideanSpace ℝ ι)) ≤ Fintype.card ι := by
    calc Module.finrank ℝ (U ⊔ W : Submodule ℝ (EuclideanSpace ℝ ι))
        ≤ Module.finrank ℝ (EuclideanSpace ℝ ι) := Submodule.finrank_le _
      _ = Fintype.card ι := finrank_euclideanSpace
  have hinf_pos : 0 < Module.finrank ℝ (U ⊓ W : Submodule ℝ (EuclideanSpace ℝ ι)) := by
    have hjlt : j.val < Fintype.card ι := j.isLt
    omega
  have hinf_ne : (U ⊓ W : Submodule ℝ (EuclideanSpace ℝ ι)) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf_pos
    exact lt_irrefl 0 hinf_pos
  obtain ⟨x, hxUW, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
  obtain ⟨hxU, hxW⟩ := Submodule.mem_inf.mp hxUW
  have hup : inner ℝ x (Matrix.toEuclideanLin M x) ≤ hM.eigenvalues₀ j * ‖x‖ ^ 2 := by
    rw [inner_toEuclideanLin_spectral hM x, norm_sq_eq_sum_repr_sq hM x, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k ∈ S
    · have hjk : j ≤ k := Finset.mem_Ici.mp hk
      exact mul_le_mul_of_nonneg_right (hM.eigenvalues₀_antitone hjk) (sq_nonneg _)
    · have hzero := repr_eq_zero_of_mem_span_image b S hxW hk
      change hM.eigenvalues₀ k * (b.repr x k) ^ 2 ≤ hM.eigenvalues₀ j * (b.repr x k) ^ 2
      rw [hzero]
      simp
  have hlow := hU x hxU
  have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxne)
  nlinarith

private lemma eigenvalues₀_nonneg_of_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (hpsd : ∀ v : ι → ℝ, 0 ≤ ∑ i, ∑ j, v i * M i j * v j)
    (j : Fin (Fintype.card ι)) :
    0 ≤ hM.eigenvalues₀ j := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  have h1 : inner ℝ (b j) (Matrix.toEuclideanLin M (b j)) = hM.eigenvalues₀ j := by
    rw [hT.apply_eigenvectorBasis finrank_euclideanSpace j, real_inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal]
    simp
    rfl
  rw [← h1, inner_toEuclideanLin_eq]
  exact hpsd (b j).ofLp

private lemma eigenvalues₀_submatrix_le {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (e : ι₁ ↪ ι₂) {M : Matrix ι₂ ι₂ ℝ} (hM : M.IsHermitian)
    {C : Matrix ι₁ ι₁ ℝ} (hC : C.IsHermitian)
    (hCM : ∀ a b, C a b = M (e a) (e b))
    (j : ℕ) (hj₁ : j < Fintype.card ι₁) (hj₂ : j < Fintype.card ι₂) :
    hC.eigenvalues₀ ⟨j, hj₁⟩ ≤ hM.eigenvalues₀ ⟨j, hj₂⟩ := by
  classical
  let pad : EuclideanSpace ℝ ι₁ →ₗ[ℝ] EuclideanSpace ℝ ι₂ :=
    { toFun := fun x => WithLp.toLp 2 (fun i₂ =>
        if h : ∃ a, e a = i₂ then x.ofLp h.choose else 0)
      map_add' := fun x y => by
        ext i₂
        by_cases h : ∃ a, e a = i₂ <;> simp [h]
      map_smul' := fun c x => by
        ext i₂
        by_cases h : ∃ a, e a = i₂ <;> simp [h] }
  have hpad_apply : ∀ x a, (pad x).ofLp (e a) = x.ofLp a := by
    intro x a
    have h : ∃ a', e a' = e a := ⟨a, rfl⟩
    simp only [pad, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, dif_pos h]
    exact congr_arg x.ofLp (e.injective h.choose_spec)
  have hpad_zero : ∀ x i₂, (∀ a, e a ≠ i₂) → (pad x).ofLp i₂ = 0 := by
    intro x i₂ hi
    have h : ¬ ∃ a, e a = i₂ := fun ⟨a, ha⟩ => hi a ha
    simp [pad, h]
  have hpad_inj : Function.Injective pad := by
    intro x y hxy
    ext a
    have := congr_arg (fun z : EuclideanSpace ℝ ι₂ => z.ofLp (e a)) hxy
    simpa [hpad_apply] using this
  have hpad_norm : ∀ x : EuclideanSpace ℝ ι₁, ‖pad x‖ ^ 2 = ‖x‖ ^ 2 := by
    intro x
    rw [norm_sq_euclidean, norm_sq_euclidean]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
    · rw [Finset.sum_image (fun a _ b _ hab => e.injective hab)]
      refine Finset.sum_congr rfl fun a _ => by rw [hpad_apply]
    · intro i₂ _ hi₂
      have hne : ∀ a, e a ≠ i₂ := fun a ha => hi₂ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
      simp [hpad_zero x i₂ hne]
  have hpad_quad : ∀ x : EuclideanSpace ℝ ι₁,
      inner ℝ (pad x) (Matrix.toEuclideanLin M (pad x)) =
        inner ℝ x (Matrix.toEuclideanLin C x) := by
    intro x
    rw [inner_toEuclideanLin_eq, inner_toEuclideanLin_eq]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
    · rw [Finset.sum_image (fun a _ b _ hab => e.injective hab)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
      · rw [Finset.sum_image (fun b₁ _ b₂ _ hab => e.injective hab)]
        refine Finset.sum_congr rfl fun b _ => by rw [hpad_apply, hpad_apply, hCM]
      · intro i₂ _ hi₂
        have hne : ∀ b, e b ≠ i₂ := fun b hb => hi₂ (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb⟩)
        simp [hpad_zero x i₂ hne]
    · intro i₂ _ hi₂
      have hne : ∀ a, e a ≠ i₂ := fun a ha => hi₂ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
      simp [hpad_zero x i₂ hne]
  let hTC := Matrix.isSymmetric_toEuclideanLin_iff.mpr hC
  let bC := hTC.eigenvectorBasis finrank_euclideanSpace
  let S : Finset (Fin (Fintype.card ι₁)) := Finset.Iic ⟨j, hj₁⟩
  let U₁ : Submodule ℝ (EuclideanSpace ℝ ι₁) := Submodule.span ℝ (bC '' (S : Set _))
  have hU₁dim : Module.finrank ℝ U₁ = j + 1 := by
    have hlin : LinearIndependent ℝ (fun k : S => bC k.val) :=
      bC.toBasis.linearIndependent.comp (fun k : S => k.val) Subtype.val_injective
    have himg : bC '' (S : Set _) = Set.range (fun k : S => bC k.val) := by
      ext y; simp
    rw [show U₁ = Submodule.span ℝ (Set.range (fun k : S => bC k.val)) by rw [← himg]]
    rw [finrank_span_eq_card hlin, Fintype.card_coe]
    simp [S]
  let U : Submodule ℝ (EuclideanSpace ℝ ι₂) := U₁.map pad
  have hUdim : Module.finrank ℝ U = j + 1 := by
    rw [← hU₁dim]
    exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective pad hpad_inj U₁).symm
  refine le_eigenvalues₀_of_subspace hM ⟨j, hj₂⟩ (hC.eigenvalues₀ ⟨j, hj₁⟩) U (le_of_eq hUdim.symm) ?_
  rintro _ ⟨x, hxU₁, rfl⟩
  rw [hpad_norm, hpad_quad, inner_toEuclideanLin_spectral hC x, norm_sq_eq_sum_repr_sq hC x,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : k ∈ S
  · have hkj : k ≤ ⟨j, hj₁⟩ := Finset.mem_Iic.mp hk
    exact mul_le_mul_of_nonneg_right (hC.eigenvalues₀_antitone hkj) (sq_nonneg _)
  · have hzero := repr_eq_zero_of_mem_span_image bC S hxU₁ hk
    change hC.eigenvalues₀ ⟨j, hj₁⟩ * (bC.repr x k) ^ 2 ≤ hC.eigenvalues₀ k * (bC.repr x k) ^ 2
    rw [hzero]
    simp

private lemma eigenvalues₀_le_frobenius_of_low_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (j : Fin (Fintype.card ι))
    {κ : Type*} [Fintype κ] (hk : Fintype.card κ ≤ j.val)
    (u v : κ → ι → ℝ) :
    hM.eigenvalues₀ j ≤
      Real.sqrt (∑ a, ∑ b, (M a b - ∑ r : κ, u r a * v r b) ^ 2) := by
  let L : EuclideanSpace ℝ ι →ₗ[ℝ] (κ → ℝ) :=
    { toFun := fun x r => ∑ b, v r b * x.ofLp b
      map_add' := fun x y => by
        ext r; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext r; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring }
  let W := LinearMap.ker L
  have hWdim : Fintype.card ι - j.val ≤ Module.finrank ℝ W := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    rw [finrank_euclideanSpace] at hrk
    have hrange : Module.finrank ℝ (LinearMap.range L) ≤ Fintype.card κ := by
      calc Module.finrank ℝ (LinearMap.range L)
          ≤ Module.finrank ℝ (κ → ℝ) := Submodule.finrank_le _
        _ = Fintype.card κ := Module.finrank_pi ℝ
    dsimp only [W]
    omega
  refine eigenvalues₀_le_of_subspace hM j _ W hWdim ?_
  intro x hxW
  have hLx : ∀ r : κ, ∑ b, v r b * x.ofLp b = 0 := fun r =>
    congr_fun (LinearMap.mem_ker.mp hxW) r
  set E : Matrix ι ι ℝ := fun a b => M a b - ∑ r : κ, u r a * v r b
  have hquad : inner ℝ x (Matrix.toEuclideanLin M x) =
      ∑ a, ∑ b, x.ofLp a * E a b * x.ofLp b := by
    rw [inner_toEuclideanLin_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hzero : ∑ b, x.ofLp a * (∑ r : κ, u r a * v r b) * x.ofLp b = 0 := by
      have : ∀ b, x.ofLp a * (∑ r : κ, u r a * v r b) * x.ofLp b =
          ∑ r : κ, (x.ofLp a * u r a) * (v r b * x.ofLp b) := by
        intro b
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
      simp_rw [this]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [← Finset.mul_sum, hLx r, mul_zero]
    have hdiff : ∑ b, x.ofLp a * E a b * x.ofLp b =
        (∑ b, x.ofLp a * M a b * x.ofLp b) -
          ∑ b, x.ofLp a * (∑ r : κ, u r a * v r b) * x.ofLp b := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => by simp [E]; ring
    linarith
  rw [hquad]
  have hcs : (∑ a, ∑ b, x.ofLp a * E a b * x.ofLp b) ^ 2 ≤
      (∑ a, ∑ b, (E a b) ^ 2) * (‖x‖ ^ 2) ^ 2 := by
    have h1 : (∑ p : ι × ι, E p.1 p.2 * (x.ofLp p.1 * x.ofLp p.2)) ^ 2 ≤
        (∑ p : ι × ι, (E p.1 p.2) ^ 2) * (∑ p : ι × ι, (x.ofLp p.1 * x.ofLp p.2) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hL : ∑ p : ι × ι, E p.1 p.2 * (x.ofLp p.1 * x.ofLp p.2) =
        ∑ a, ∑ b, x.ofLp a * E a b * x.ofLp b := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hE : ∑ p : ι × ι, (E p.1 p.2) ^ 2 = ∑ a, ∑ b, (E a b) ^ 2 :=
      Fintype.sum_prod_type _
    have hX : ∑ p : ι × ι, (x.ofLp p.1 * x.ofLp p.2) ^ 2 = (‖x‖ ^ 2) ^ 2 := by
      rw [Fintype.sum_prod_type, norm_sq_euclidean, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hL, hE, hX] at h1
    exact h1
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_mul (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _),
    Real.sqrt_sq (sq_nonneg _)] at hsqrt
  exact le_trans (le_abs_self _) (by rwa [Real.sqrt_sq_eq_abs] at hsqrt)

private lemma inv_trace_le_eigenvalues₀ {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {C A : Matrix ι ι ℝ} (hC : C.IsHermitian)
    (hpsd : ∀ v : ι → ℝ, 0 ≤ ∑ i, ∑ j, v i * C i j * v j)
    (hAC : A * C = 1) (j : Fin (Fintype.card ι)) :
    (∑ r, A r r)⁻¹ ≤ hC.eigenvalues₀ j := by
  have hCsym : ∀ i k, C i k = C k i := by
    intro i k
    have := congr_fun (congr_fun hC i) k
    simpa [Matrix.conjTranspose_apply] using this.symm
  have hACentry : ∀ r u, ∑ w, A r w * C w u = if r = u then 1 else 0 := by
    intro r u
    have := congr_fun (congr_fun hAC r) u
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hquad_bound : ∀ v : ι → ℝ, ∀ r : ι,
      (v r) ^ 2 ≤ A r r * (∑ i, ∑ k, v i * C i k * v k) := by
    intro v r
    set Q := ∑ i, ∑ k, v i * C i k * v k
    have hQ : 0 ≤ Q := hpsd v
    have hpoly : ∀ t : ℝ, 0 ≤ A r r - 2 * t * v r + t ^ 2 * Q := by
      intro t
      have h0 := hpsd (fun i => A r i - t * v i)
      have hexp : ∑ i, ∑ k, (A r i - t * v i) * C i k * (A r k - t * v k) =
          A r r - 2 * t * v r + t ^ 2 * Q := by
        have hAA : ∑ i, ∑ k, A r i * C i k * A r k = A r r := by
          calc ∑ i, ∑ k, A r i * C i k * A r k
              = ∑ k, (∑ i, A r i * C i k) * A r k := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
            _ = ∑ k, (if r = k then 1 else 0) * A r k := by
                refine Finset.sum_congr rfl fun k _ => by rw [hACentry r k]
            _ = A r r := by simp
        have hAv : ∑ i, ∑ k, A r i * C i k * v k = v r := by
          calc ∑ i, ∑ k, A r i * C i k * v k
              = ∑ k, (∑ i, A r i * C i k) * v k := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
            _ = ∑ k, (if r = k then 1 else 0) * v k := by
                refine Finset.sum_congr rfl fun k _ => by rw [hACentry r k]
            _ = v r := by simp
        have hvA : ∑ i, ∑ k, v i * C i k * A r k = v r := by
          calc ∑ i, ∑ k, v i * C i k * A r k
              = ∑ i, ∑ k, A r k * C k i * v i := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
                rw [hCsym i k]; ring
            _ = ∑ k, ∑ i, A r k * C k i * v i := Finset.sum_comm
            _ = v r := hAv
        have hsplit : ∑ i, ∑ k, (A r i - t * v i) * C i k * (A r k - t * v k) =
            (∑ i, ∑ k, A r i * C i k * A r k) -
              t * (∑ i, ∑ k, A r i * C i k * v k) -
              t * (∑ i, ∑ k, v i * C i k * A r k) +
              t ^ 2 * (∑ i, ∑ k, v i * C i k * v k) := by
          calc ∑ i, ∑ k, (A r i - t * v i) * C i k * (A r k - t * v k)
              = ∑ i, ∑ k, (A r i * C i k * A r k - t * (A r i * C i k * v k) -
                  t * (v i * C i k * A r k) + t ^ 2 * (v i * C i k * v k)) :=
                Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
            _ = _ := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hsplit, hAA, hAv, hvA]
        ring
      linarith
    rcases eq_or_lt_of_le hQ with hQ0 | hQpos
    · rw [← hQ0] at hpoly ⊢
      have hvr : v r = 0 := by
        by_contra hne
        have h := hpoly ((A r r + 1) / (2 * v r))
        have hsimp : 2 * ((A r r + 1) / (2 * v r)) * v r = A r r + 1 := by
          field_simp
        nlinarith
      simp [hvr]
    · have h := hpoly (v r / Q)
      have hQne : Q ≠ 0 := ne_of_gt hQpos
      have hsimp : A r r - 2 * (v r / Q) * v r + (v r / Q) ^ 2 * Q =
          A r r - (v r) ^ 2 / Q := by
        field_simp
        ring
      rw [hsimp] at h
      have hle : (v r) ^ 2 / Q ≤ A r r := by linarith
      rwa [div_le_iff₀ hQpos] at hle
  have htr_pos : 0 < ∑ r, A r r := by
    have hnonneg : ∀ r : ι, 0 < A r r := by
      intro r
      let er : ι → ℝ := Pi.single r 1
      have h := hquad_bound er r
      have her : er r = 1 := by simp [er]
      rw [her, one_pow] at h
      have hQ : 0 ≤ ∑ i, ∑ k, er i * C i k * er k := hpsd er
      nlinarith
    exact Finset.sum_pos (fun r _ => hnonneg r) Finset.univ_nonempty
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hC
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  have hsum : ∑ r, ((b j).ofLp r) ^ 2 ≤
      (∑ r, A r r) * (∑ i, ∑ k, (b j).ofLp i * C i k * (b j).ofLp k) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun r _ => hquad_bound (b j).ofLp r
  have hnorm1 : ∑ r, ((b j).ofLp r) ^ 2 = 1 := by
    rw [← norm_sq_euclidean, b.orthonormal.1 j, one_pow]
  have hquad_eig : ∑ i, ∑ k, (b j).ofLp i * C i k * (b j).ofLp k = hC.eigenvalues₀ j := by
    rw [← inner_toEuclideanLin_eq, hT.apply_eigenvectorBasis finrank_euclideanSpace j,
      real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
    simp
    rfl
  rw [hnorm1, hquad_eig] at hsum
  rw [inv_le_iff_one_le_mul₀ htr_pos, mul_comm]
  exact hsum

/-! ### Step 3: Part 1 (Convergence and Summability) -/

private lemma sectionMatrix_isHermitian (x : ℕ → ℝ) (N : ℕ) :
    (sectionMatrix x N).IsHermitian := by
  ext i j
  simp [sectionMatrix, Matrix.conjTranspose_apply, add_comm]

private lemma sectionEigen_eq_of_le (x : ℕ → ℝ) (N j : ℕ) (h : j ≤ N) :
    sectionEigen x N j =
      (sectionMatrix_isHermitian x N).eigenvalues₀ ⟨j, by simpa using Nat.lt_succ_of_le h⟩ := by
  simp [sectionEigen, h]

private lemma sectionEigen_nonneg (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) (N j : ℕ) :
    0 ≤ sectionEigen x N j := by
  by_cases h : j ≤ N
  · rw [sectionEigen_eq_of_le x N j h]
    exact eigenvalues₀_nonneg_of_psd _ (cauchy_quad_nonneg (fun i : Fin (N + 1) => x i.val)
      (fun i => hx i.val)) _
  · simp [sectionEigen, h]

private lemma sectionEigen_monotone (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) (j : ℕ) :
    Monotone (fun N => sectionEigen x N j) := by
  refine monotone_nat_of_le_succ fun N => ?_
  by_cases h : j ≤ N
  · have h' : j ≤ N + 1 := Nat.le_succ_of_le h
    rw [sectionEigen_eq_of_le x N j h, sectionEigen_eq_of_le x (N + 1) j h']
    exact eigenvalues₀_submatrix_le Fin.castSuccEmb
      (sectionMatrix_isHermitian x (N + 1)) (sectionMatrix_isHermitian x N)
      (fun a b => rfl) j (by simpa using Nat.lt_succ_of_le h)
      (by simpa using Nat.lt_succ_of_le h')
  · simp only [sectionEigen, h, ↓reduceDIte]
    exact sectionEigen_nonneg x hx (N + 1) j

private lemma sum_sectionEigen_eq_trace (x : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), sectionEigen x N j =
      (1 / 2 : ℝ) * ∑ i ∈ Finset.range (N + 1), 1 / x i := by
  have hM := sectionMatrix_isHermitian x N
  have htr : (sectionMatrix x N).trace = ∑ i : Fin (N + 1), hM.eigenvalues i := by
    simpa using hM.trace_eq_sum_eigenvalues
  have hsum_eig : ∑ i : Fin (N + 1), hM.eigenvalues i =
      ∑ j ∈ Finset.range (N + 1), sectionEigen x N j := by
    have h1 : ∑ i : Fin (N + 1), hM.eigenvalues i =
        ∑ k : Fin (Fintype.card (Fin (N + 1))), hM.eigenvalues₀ k := by
      unfold Matrix.IsHermitian.eigenvalues
      exact Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm hM.eigenvalues₀
    rw [h1]
    refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
    · intro k _
      exact Finset.mem_range.mpr (by simpa using k.isLt)
    · intro k₁ _ k₂ _ h
      exact Fin.ext h
    · intro j hj
      exact ⟨⟨j, by simpa using Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩
    · intro k _
      have hk : k.val ≤ N := Nat.lt_succ_iff.mp (by simpa using k.isLt)
      rw [sectionEigen_eq_of_le x N k.val hk]
  rw [← hsum_eig, ← htr, Matrix.trace]
  simp only [Matrix.diag_apply, sectionMatrix, Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => 1 / (x i + x i)) (N + 1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma sum_sectionEigen_le (x : ℕ → ℝ) (hx : ∀ i, 0 < x i)
    (hsum : Summable (fun i => 1 / x i)) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), sectionEigen x N j ≤ (1 / 2 : ℝ) * ∑' i, 1 / x i := by
  rw [sum_sectionEigen_eq_trace]
  gcongr
  exact hsum.sum_le_tsum (Finset.range (N + 1)) (fun i _ => div_nonneg zero_le_one (hx i).le)

private lemma sectionEigen_le_tsum (x : ℕ → ℝ) (hx : ∀ i, 0 < x i)
    (hsum : Summable (fun i => 1 / x i)) (N j : ℕ) :
    sectionEigen x N j ≤ (1 / 2 : ℝ) * ∑' i, 1 / x i := by
  by_cases h : j ≤ N
  · calc sectionEigen x N j
        ≤ ∑ k ∈ Finset.range (N + 1), sectionEigen x N k :=
          Finset.single_le_sum (fun k _ => sectionEigen_nonneg x hx N k)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
      _ ≤ (1 / 2 : ℝ) * ∑' i, 1 / x i := sum_sectionEigen_le x hx hsum N
  · simp only [sectionEigen, h, ↓reduceDIte]
    exact mul_nonneg (by norm_num) (tsum_nonneg fun i => div_nonneg zero_le_one (hx i).le)

private lemma part1 (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) (hsum : Summable (fun i => 1 / x i)) :
    (∀ j, Tendsto (fun N => sectionEigen x N j) atTop (𝓝 (limitingEigen x j))) ∧
      Summable (limitingEigen x) := by
  have hbdd : ∀ j, BddAbove (Set.range (fun N => sectionEigen x N j)) := fun j =>
    ⟨(1 / 2 : ℝ) * ∑' i, 1 / x i, by rintro _ ⟨N, rfl⟩; exact sectionEigen_le_tsum x hx hsum N j⟩
  have htend : ∀ j, Tendsto (fun N => sectionEigen x N j) atTop (𝓝 (limitingEigen x j)) := fun j =>
    tendsto_atTop_ciSup (sectionEigen_monotone x hx j) (hbdd j)
  refine ⟨htend, ?_⟩
  refine summable_of_sum_range_le (c := (1 / 2 : ℝ) * ∑' i, 1 / x i) ?_ ?_
  · intro j
    exact ge_of_tendsto (htend j) (Eventually.of_forall fun N => sectionEigen_nonneg x hx N j)
  · intro K
    have hlim : Tendsto (fun N => ∑ j ∈ Finset.range K, sectionEigen x N j) atTop
        (𝓝 (∑ j ∈ Finset.range K, limitingEigen x j)) :=
      tendsto_finsetSum _ fun j _ => htend j
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop K] with N hNK
    calc ∑ j ∈ Finset.range K, sectionEigen x N j
        ≤ ∑ j ∈ Finset.range (N + 1), sectionEigen x N j :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (by omega))
            (fun j _ _ => sectionEigen_nonneg x hx N j)
      _ ≤ (1 / 2 : ℝ) * ∑' i, 1 / x i := sum_sectionEigen_le x hx hsum N

/-! ### Step 4: Part 2 Upper Bound -/

private lemma geom_remainder_identity (a b : ℝ) (hab : a + b ≠ 0) (hb : b ≠ 0) (D : ℕ) :
    1 / (a + b) - ∑ r ∈ Finset.range D, (-1 : ℝ) ^ r * a ^ r / b ^ (r + 1) =
      (-a / b) ^ D / (a + b) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih]
    have hpow : (-a / b) ^ D = (-1 : ℝ) ^ D * a ^ D / b ^ D := by
      rw [neg_div, neg_eq_neg_one_mul, mul_pow, div_pow]
      ring
    rw [pow_succ, pow_succ, hpow]
    field_simp
    ring

private lemma telescoping_inv_sum (a b : ℕ) (_ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) = 1 / (a : ℝ) - 1 / (b : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    push_cast
    ring

private lemma sum_inv_squareNodes_sq_le (i N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), 1 / (squareNodes i + squareNodes k) ^ 2 ≤
      2 / ((i : ℝ) + 1) ^ 3 := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (fun k => k ≤ i)]
  have h1 : ∑ k ∈ (Finset.range (N + 1)).filter (fun k => k ≤ i),
      1 / (squareNodes i + squareNodes k) ^ 2 ≤ 1 / ((i : ℝ) + 1) ^ 3 := by
    have hle : ∀ k ∈ (Finset.range (N + 1)).filter (fun k => k ≤ i),
        1 / (squareNodes i + squareNodes k) ^ 2 ≤ 1 / ((i : ℝ) + 1) ^ 4 := by
      intro k _
      have hi : 0 < ((i : ℝ) + 1) ^ 2 := by positivity
      have hk : 0 ≤ squareNodes k := by unfold squareNodes; positivity
      have hsq : ((i : ℝ) + 1) ^ 4 ≤ (squareNodes i + squareNodes k) ^ 2 := by
        unfold squareNodes
        nlinarith
      exact one_div_le_one_div_of_le (by positivity) hsq
    calc ∑ k ∈ (Finset.range (N + 1)).filter (fun k => k ≤ i),
            1 / (squareNodes i + squareNodes k) ^ 2
        ≤ ∑ _k ∈ (Finset.range (N + 1)).filter (fun k => k ≤ i), 1 / ((i : ℝ) + 1) ^ 4 :=
          Finset.sum_le_sum hle
      _ = (((Finset.range (N + 1)).filter (fun k => k ≤ i)).card : ℝ) * (1 / ((i : ℝ) + 1) ^ 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((i + 1 : ℕ) : ℝ) * (1 / ((i : ℝ) + 1) ^ 4) := by
          gcongr
          have hsub : (Finset.range (N + 1)).filter (fun k => k ≤ i) ⊆ Finset.range (i + 1) := by
            intro k hk
            rw [Finset.mem_filter] at hk
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk.2)
          exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
      _ = 1 / ((i : ℝ) + 1) ^ 3 := by
          push_cast
          field_simp
  have h2 : ∑ k ∈ (Finset.range (N + 1)).filter (fun k => ¬ k ≤ i),
      1 / (squareNodes i + squareNodes k) ^ 2 ≤ 1 / ((i : ℝ) + 1) ^ 3 := by
    by_cases hNi : N ≤ i
    · have hempty : (Finset.range (N + 1)).filter (fun k => ¬ k ≤ i) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and,
          not_not]
        intro hk
        omega
      rw [hempty, Finset.sum_empty]
      positivity
    · push Not at hNi
      have hset : (Finset.range (N + 1)).filter (fun k => ¬ k ≤ i) = Finset.Ico (i + 1) (N + 1) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [hset]
      have hle : ∀ k ∈ Finset.Ico (i + 1) (N + 1),
          1 / (squareNodes i + squareNodes k) ^ 2 ≤
            (1 / ((i : ℝ) + 1) ^ 2) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        have hk_pos : (0 : ℝ) < k := by
          have : 1 ≤ k := by omega
          exact_mod_cast this
        have hdiff : 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
          field_simp
          ring
        rw [hdiff, one_div_mul_one_div]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hik : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk.1
        have h1' : ((i : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
        have h2' : (k : ℝ) * ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
        have h3' : ((i : ℝ) + 1) ^ 2 * ((k : ℝ) * ((k : ℝ) + 1)) ≤ ((k : ℝ) + 1) ^ 4 := by
          have := mul_le_mul h1' h2' (by positivity) (by positivity)
          linarith
        have h4' : ((k : ℝ) + 1) ^ 4 ≤ (squareNodes i + squareNodes k) ^ 2 := by
          unfold squareNodes
          nlinarith [sq_nonneg ((i : ℝ) + 1)]
        linarith
      calc ∑ k ∈ Finset.Ico (i + 1) (N + 1), 1 / (squareNodes i + squareNodes k) ^ 2
          ≤ ∑ k ∈ Finset.Ico (i + 1) (N + 1),
              (1 / ((i : ℝ) + 1) ^ 2) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) :=
            Finset.sum_le_sum hle
        _ = (1 / ((i : ℝ) + 1) ^ 2) *
              ∑ k ∈ Finset.Ico (i + 1) (N + 1), (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
            rw [← Finset.mul_sum]
        _ = (1 / ((i : ℝ) + 1) ^ 2) * (1 / ((i + 1 : ℕ) : ℝ) - 1 / ((N + 1 : ℕ) : ℝ)) := by
            rw [telescoping_inv_sum (i + 1) (N + 1) (by omega) (by omega)]
        _ ≤ (1 / ((i : ℝ) + 1) ^ 2) * (1 / ((i : ℝ) + 1)) := by
            push_cast
            have : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
            nlinarith [show (0 : ℝ) ≤ 1 / ((i : ℝ) + 1) ^ 2 by positivity]
        _ = 1 / ((i : ℝ) + 1) ^ 3 := by field_simp
  have hsum2 : 1 / ((i : ℝ) + 1) ^ 3 + 1 / ((i : ℝ) + 1) ^ 3 = 2 / ((i : ℝ) + 1) ^ 3 := by ring
  linarith

private lemma sum_two_div_cube_le_four (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), 2 / ((i : ℝ) + 1) ^ 3 ≤ 4 := by
  have hsplit : Finset.range (N + 1) = insert 0 (Finset.Ico 1 (N + 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h0 : (2 : ℝ) / ((0 : ℕ) + 1 : ℝ) ^ 3 = 2 := by norm_num
  rw [h0]
  have htail : ∑ i ∈ Finset.Ico 1 (N + 1), 2 / ((i : ℝ) + 1) ^ 3 ≤ 2 := by
    have hle : ∀ i ∈ Finset.Ico 1 (N + 1),
        2 / ((i : ℝ) + 1) ^ 3 ≤ 2 * (1 / (i : ℝ) - 1 / ((i : ℝ) + 1)) := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi.1
      have hdiff : 1 / (i : ℝ) - 1 / ((i : ℝ) + 1) = 1 / ((i : ℝ) * ((i : ℝ) + 1)) := by
        field_simp; ring
      rw [hdiff, mul_one_div]
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have hsq : (i : ℝ) * ((i : ℝ) + 1) ≤ ((i : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith [sq_nonneg ((i : ℝ) + 1)]
    calc ∑ i ∈ Finset.Ico 1 (N + 1), 2 / ((i : ℝ) + 1) ^ 3
        ≤ ∑ i ∈ Finset.Ico 1 (N + 1), 2 * (1 / (i : ℝ) - 1 / ((i : ℝ) + 1)) :=
          Finset.sum_le_sum hle
      _ = 2 * ∑ i ∈ Finset.Ico 1 (N + 1), (1 / (i : ℝ) - 1 / ((i : ℝ) + 1)) := by
          rw [← Finset.mul_sum]
      _ = 2 * (1 / (1 : ℝ) - 1 / ((N + 1 : ℕ) : ℝ)) := by
          rw [telescoping_inv_sum 1 (N + 1) (le_refl 1) (by omega)]
          norm_num
      _ ≤ 2 := by
          have : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
          linarith
  linarith

private lemma sum_two_div_cube_tail_le (M0 N : ℕ) (hM0 : 2 ≤ M0) :
    ∑ i ∈ (Finset.range (N + 1)).filter (fun i => M0 ≤ i + 1), 2 / ((i : ℝ) + 1) ^ 3 ≤
      4 / (M0 : ℝ) ^ 2 := by
  by_cases hN : N + 1 ≤ M0 - 1
  · have hempty : (Finset.range (N + 1)).filter (fun i => M0 ≤ i + 1) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.sum_empty]
    positivity
  · push Not at hN
    have hset : (Finset.range (N + 1)).filter (fun i => M0 ≤ i + 1) =
        Finset.Ico (M0 - 1) (N + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hset]
    have hle : ∀ i ∈ Finset.Ico (M0 - 1) (N + 1),
        2 / ((i : ℝ) + 1) ^ 3 ≤ (2 / (M0 : ℝ)) * (1 / (i : ℝ) - 1 / ((i : ℝ) + 1)) := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      have hi1 : 1 ≤ i := by omega
      have hi1r : (1 : ℝ) ≤ i := by exact_mod_cast hi1
      have hM0i : (M0 : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast (show M0 ≤ i + 1 by omega)
      have hM0pos : (0 : ℝ) < M0 := by positivity
      have hdiff : 1 / (i : ℝ) - 1 / ((i : ℝ) + 1) = 1 / ((i : ℝ) * ((i : ℝ) + 1)) := by
        field_simp; ring
      rw [hdiff, div_mul_div_comm, mul_one]
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have h1 : (M0 : ℝ) * (i : ℝ) ≤ ((i : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith
    calc ∑ i ∈ Finset.Ico (M0 - 1) (N + 1), 2 / ((i : ℝ) + 1) ^ 3
        ≤ ∑ i ∈ Finset.Ico (M0 - 1) (N + 1),
            (2 / (M0 : ℝ)) * (1 / (i : ℝ) - 1 / ((i : ℝ) + 1)) :=
          Finset.sum_le_sum hle
      _ = (2 / (M0 : ℝ)) * ∑ i ∈ Finset.Ico (M0 - 1) (N + 1),
            (1 / (i : ℝ) - 1 / ((i : ℝ) + 1)) := by
          rw [← Finset.mul_sum]
      _ = (2 / (M0 : ℝ)) * (1 / ((M0 - 1 : ℕ) : ℝ) - 1 / ((N + 1 : ℕ) : ℝ)) := by
          rw [telescoping_inv_sum (M0 - 1) (N + 1) (by omega) (by omega)]
      _ ≤ (2 / (M0 : ℝ)) * (1 / ((M0 - 1 : ℕ) : ℝ)) := by
          have : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
          have : (0 : ℝ) ≤ 2 / (M0 : ℝ) := by positivity
          nlinarith
      _ ≤ 4 / (M0 : ℝ) ^ 2 := by
          have hM0r : (2 : ℝ) ≤ (M0 : ℝ) := by exact_mod_cast hM0
          have hcast : ((M0 - 1 : ℕ) : ℝ) = (M0 : ℝ) - 1 := by
            rw [Nat.cast_sub (show 1 ≤ M0 by omega)]
            push_cast
            rfl
          rw [hcast, div_mul_div_comm, mul_one]
          rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
          nlinarith

private lemma sectionEigen_squareNodes_upper (j N : ℕ) (hj : 4 ≤ j) :
    let L := Nat.sqrt j / 2
    sectionEigen squareNodes N j ≤ 2 * (3 / 5 : ℝ) ^ L + 2 / (2 : ℝ) ^ L := by
  intro L
  have hLpos : 1 ≤ L := by
    have : 2 ≤ Nat.sqrt j := by
      rw [Nat.le_sqrt]
      omega
    omega
  by_cases hjN : j ≤ N
  · rw [sectionEigen_eq_of_le squareNodes N j hjN]
    have hLL : L * L ≤ j := by
      calc L * L ≤ Nat.sqrt j * Nat.sqrt j := Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.div_le_self _ _)
        _ ≤ j := Nat.sqrt_le j
    let u0 : ℕ → ℝ := fun s => (5 / 2 : ℝ) * (4 : ℝ) ^ s
    let u : Fin L × Fin L → Fin (N + 1) → ℝ := fun ⟨s, r⟩ i =>
      if 2 ^ s.val ≤ i.val + 1 ∧ i.val + 1 < 2 ^ (s.val + 1) then
        (-1 : ℝ) ^ r.val * (squareNodes i.val - u0 s.val) ^ r.val
      else 0
    let v : Fin L × Fin L → Fin (N + 1) → ℝ := fun ⟨s, r⟩ k =>
      1 / (u0 s.val + squareNodes k.val) ^ (r.val + 1)
    have hcard : Fintype.card (Fin L × Fin L) ≤ j := by
      simpa [Fintype.card_prod] using hLL
    have hspec := eigenvalues₀_le_frobenius_of_low_rank
      (sectionMatrix_isHermitian squareNodes N)
      ⟨j, by simpa using Nat.lt_succ_of_le hjN⟩ hcard u v
    refine hspec.trans ?_
    set E : Fin (N + 1) → Fin (N + 1) → ℝ := fun i k =>
      sectionMatrix squareNodes N i k - ∑ p : Fin L × Fin L, u p i * v p k
    have hE_small : ∀ i k : Fin (N + 1), i.val + 1 < 2 ^ L →
        (E i k) ^ 2 ≤ (3 / 5 : ℝ) ^ (2 * L) * (1 / (squareNodes i.val + squareNodes k.val) ^ 2) := by
      intro i k hiL
      set s0 := Nat.log 2 (i.val + 1)
      have hs0_lo : 2 ^ s0 ≤ i.val + 1 := Nat.pow_log_le_self 2 (by omega)
      have hs0_hi : i.val + 1 < 2 ^ (s0 + 1) := Nat.lt_pow_succ_log_self (by norm_num) (i.val + 1)
      have hs0_lt : s0 < L := by
        have : 2 ^ s0 < 2 ^ L := lt_of_le_of_lt hs0_lo hiL
        exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp this
      have hR_eq : ∑ p : Fin L × Fin L, u p i * v p k =
          ∑ r ∈ Finset.range L,
            (-1 : ℝ) ^ r * (squareNodes i.val - u0 s0) ^ r /
              (u0 s0 + squareNodes k.val) ^ (r + 1) := by
        rw [Fintype.sum_prod_type]
        have hsingle : ∀ s : Fin L, s ≠ ⟨s0, hs0_lt⟩ →
            ∑ r : Fin L, u (s, r) i * v (s, r) k = 0 := by
          intro s hne
          refine Finset.sum_eq_zero fun r _ => ?_
          have hnot : ¬ (2 ^ s.val ≤ i.val + 1 ∧ i.val + 1 < 2 ^ (s.val + 1)) := by
            rintro ⟨hlo, hhi⟩
            have hlt_or : s.val < s0 ∨ s0 < s.val := lt_or_gt_of_ne (fun h => hne (Fin.ext h))
            rcases hlt_or with hlt | hgt
            · have : 2 ^ (s.val + 1) ≤ 2 ^ s0 := Nat.pow_le_pow_right (by norm_num) hlt
              omega
            · have : 2 ^ (s0 + 1) ≤ 2 ^ s.val := Nat.pow_le_pow_right (by norm_num) hgt
              omega
          simp [u, hnot]
        rw [Finset.sum_eq_single ⟨s0, hs0_lt⟩ (fun s _ hne => hsingle s hne) (by simp)]
        simp only [u, v, hs0_lo, hs0_hi, and_self, ↓reduceIte, mul_one_div]
        exact Fin.sum_univ_eq_sum_range
          (fun r => (-1 : ℝ) ^ r * (squareNodes i.val - u0 s0) ^ r /
            (u0 s0 + squareNodes k.val) ^ (r + 1)) L
      have hEeq : E i k =
          (-(squareNodes i.val - u0 s0) / (u0 s0 + squareNodes k.val)) ^ L /
            (squareNodes i.val + squareNodes k.val) := by
        simp only [E, sectionMatrix, hR_eq]
        have ha : squareNodes i.val - u0 s0 + (u0 s0 + squareNodes k.val) =
            squareNodes i.val + squareNodes k.val := by ring
        have hab_pos : 0 < squareNodes i.val + squareNodes k.val := by
          unfold squareNodes; positivity
        have hb_pos : 0 < u0 s0 + squareNodes k.val := by
          unfold squareNodes u0; positivity
        have hid := geom_remainder_identity (squareNodes i.val - u0 s0)
          (u0 s0 + squareNodes k.val) (by rw [ha]; exact ne_of_gt hab_pos)
          (ne_of_gt hb_pos) L
        rwa [ha] at hid
      rw [hEeq, div_pow]
      have hratio : |-(squareNodes i.val - u0 s0) / (u0 s0 + squareNodes k.val)| ≤ 3 / 5 := by
        have hlo_r : (2 : ℝ) ^ s0 ≤ (i.val : ℝ) + 1 := by exact_mod_cast hs0_lo
        have hhi_r : (i.val : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ s0 := by
          have : i.val + 1 ≤ 2 ^ (s0 + 1) := le_of_lt hs0_hi
          have h' : ((i.val + 1 : ℕ) : ℝ) ≤ ((2 ^ (s0 + 1) : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at h'
          rw [pow_succ] at h'
          linarith
        have h4s : ((2 : ℝ) ^ s0) ^ 2 = (4 : ℝ) ^ s0 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have hx_lo : (4 : ℝ) ^ s0 ≤ squareNodes i.val := by
          unfold squareNodes
          nlinarith [h4s, show (0 : ℝ) ≤ (2 : ℝ) ^ s0 by positivity]
        have hx_hi : squareNodes i.val ≤ 4 * (4 : ℝ) ^ s0 := by
          unfold squareNodes
          nlinarith [h4s, show (0 : ℝ) ≤ (2 : ℝ) ^ s0 by positivity]
        have hnum : |-(squareNodes i.val - u0 s0)| ≤ (3 / 2 : ℝ) * (4 : ℝ) ^ s0 := by
          rw [abs_neg, abs_le]
          simp only [u0]
          constructor <;> linarith
        have hden : (5 / 2 : ℝ) * (4 : ℝ) ^ s0 ≤ u0 s0 + squareNodes k.val := by
          simp only [u0]; unfold squareNodes; linarith [sq_nonneg ((k.val : ℝ) + 1)]
        have hden_pos : 0 < u0 s0 + squareNodes k.val := by
          have : (0 : ℝ) < (4 : ℝ) ^ s0 := by positivity
          linarith
        rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
        nlinarith [show (0 : ℝ) < (4 : ℝ) ^ s0 by positivity]
      have hpow_le : ((-(squareNodes i.val - u0 s0) / (u0 s0 + squareNodes k.val)) ^ L) ^ 2 ≤
          (3 / 5 : ℝ) ^ (2 * L) := by
        rw [← pow_mul, mul_comm L 2, pow_mul, ← sq_abs, pow_mul]
        have h1 : (|-(squareNodes i.val - u0 s0) / (u0 s0 + squareNodes k.val)|) ^ 2 ≤
            (3 / 5 : ℝ) ^ 2 := by
          nlinarith [abs_nonneg (-(squareNodes i.val - u0 s0) / (u0 s0 + squareNodes k.val))]
        exact pow_le_pow_left₀ (sq_nonneg _) h1 L
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hpow_le (sq_nonneg _)
    have hE_large : ∀ i k : Fin (N + 1), 2 ^ L ≤ i.val + 1 →
        (E i k) ^ 2 = 1 / (squareNodes i.val + squareNodes k.val) ^ 2 := by
      intro i k hiL
      have hR0 : ∑ p : Fin L × Fin L, u p i * v p k = 0 := by
        refine Finset.sum_eq_zero fun ⟨s, r⟩ _ => ?_
        have hnot : ¬ (2 ^ s.val ≤ i.val + 1 ∧ i.val + 1 < 2 ^ (s.val + 1)) := by
          rintro ⟨_, hhi⟩
          have : 2 ^ (s.val + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) s.isLt
          omega
        simp [u, hnot]
      simp [E, sectionMatrix, hR0]
    have hrow : ∀ i : Fin (N + 1), ∑ k : Fin (N + 1), (E i k) ^ 2 ≤
        (if i.val + 1 < 2 ^ L then (3 / 5 : ℝ) ^ (2 * L) else 1) *
          (2 / ((i.val : ℝ) + 1) ^ 3) := by
      intro i
      by_cases hiL : i.val + 1 < 2 ^ L
      · simp only [hiL, ↓reduceIte]
        calc ∑ k : Fin (N + 1), (E i k) ^ 2
            ≤ ∑ k : Fin (N + 1),
                (3 / 5 : ℝ) ^ (2 * L) * (1 / (squareNodes i.val + squareNodes k.val) ^ 2) :=
              Finset.sum_le_sum fun k _ => hE_small i k hiL
          _ = (3 / 5 : ℝ) ^ (2 * L) *
                ∑ k ∈ Finset.range (N + 1), 1 / (squareNodes i.val + squareNodes k) ^ 2 := by
              rw [← Finset.mul_sum,
                Fin.sum_univ_eq_sum_range (fun k => 1 / (squareNodes i.val + squareNodes k) ^ 2) (N + 1)]
          _ ≤ (3 / 5 : ℝ) ^ (2 * L) * (2 / ((i.val : ℝ) + 1) ^ 3) := by
              gcongr
              exact sum_inv_squareNodes_sq_le i.val N
      · simp only [hiL, ↓reduceIte, one_mul]
        have hiL' : 2 ^ L ≤ i.val + 1 := Nat.le_of_not_lt hiL
        calc ∑ k : Fin (N + 1), (E i k) ^ 2
            = ∑ k ∈ Finset.range (N + 1), 1 / (squareNodes i.val + squareNodes k) ^ 2 := by
              simp_rw [hE_large i _ hiL']
              exact Fin.sum_univ_eq_sum_range
                (fun k => 1 / (squareNodes i.val + squareNodes k) ^ 2) (N + 1)
          _ ≤ 2 / ((i.val : ℝ) + 1) ^ 3 := sum_inv_squareNodes_sq_le i.val N
    have htot : ∑ i : Fin (N + 1), ∑ k : Fin (N + 1), (E i k) ^ 2 ≤
        4 * (3 / 5 : ℝ) ^ (2 * L) + 4 / ((2 : ℝ) ^ L) ^ 2 := by
      calc ∑ i : Fin (N + 1), ∑ k : Fin (N + 1), (E i k) ^ 2
          ≤ ∑ i : Fin (N + 1),
              (if i.val + 1 < 2 ^ L then (3 / 5 : ℝ) ^ (2 * L) else 1) *
                (2 / ((i.val : ℝ) + 1) ^ 3) :=
            Finset.sum_le_sum fun i _ => hrow i
        _ = ∑ i ∈ Finset.range (N + 1),
              (if i + 1 < 2 ^ L then (3 / 5 : ℝ) ^ (2 * L) else 1) *
                (2 / ((i : ℝ) + 1) ^ 3) :=
            Fin.sum_univ_eq_sum_range
              (fun i => (if i + 1 < 2 ^ L then (3 / 5 : ℝ) ^ (2 * L) else 1) *
                (2 / ((i : ℝ) + 1) ^ 3)) (N + 1)
        _ ≤ ∑ i ∈ Finset.range (N + 1),
              ((3 / 5 : ℝ) ^ (2 * L) * (2 / ((i : ℝ) + 1) ^ 3) +
                (if 2 ^ L ≤ i + 1 then 2 / ((i : ℝ) + 1) ^ 3 else 0)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases h : i + 1 < 2 ^ L
            · have h' : ¬ (2 ^ L ≤ i + 1) := by omega
              simp [h, h']
            · have h' : 2 ^ L ≤ i + 1 := by omega
              simp only [h, h', ↓reduceIte, one_mul]
              have : (0 : ℝ) ≤ (3 / 5 : ℝ) ^ (2 * L) * (2 / ((i : ℝ) + 1) ^ 3) := by positivity
              linarith
        _ = (3 / 5 : ℝ) ^ (2 * L) * (∑ i ∈ Finset.range (N + 1), 2 / ((i : ℝ) + 1) ^ 3) +
              ∑ i ∈ (Finset.range (N + 1)).filter (fun i => 2 ^ L ≤ i + 1),
                2 / ((i : ℝ) + 1) ^ 3 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_filter]
        _ ≤ (3 / 5 : ℝ) ^ (2 * L) * 4 + 4 / ((2 ^ L : ℕ) : ℝ) ^ 2 := by
            gcongr
            · exact sum_two_div_cube_le_four N
            · exact sum_two_div_cube_tail_le (2 ^ L) N
                (by calc 2 = 2 ^ 1 := by norm_num
                      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hLpos)
        _ = 4 * (3 / 5 : ℝ) ^ (2 * L) + 4 / ((2 : ℝ) ^ L) ^ 2 := by
            push_cast; ring
    have hsq_bound : 4 * (3 / 5 : ℝ) ^ (2 * L) + 4 / ((2 : ℝ) ^ L) ^ 2 ≤
        (2 * (3 / 5 : ℝ) ^ L + 2 / (2 : ℝ) ^ L) ^ 2 := by
      have hpow : (3 / 5 : ℝ) ^ (2 * L) = ((3 / 5 : ℝ) ^ L) ^ 2 := by
        rw [mul_comm, pow_mul]
      rw [hpow]
      have hcross : 0 ≤ 2 * (2 * (3 / 5 : ℝ) ^ L) * (2 / (2 : ℝ) ^ L) := by positivity
      linarith [show (2 * (3 / 5 : ℝ) ^ L + 2 / (2 : ℝ) ^ L) ^ 2 =
        4 * ((3 / 5 : ℝ) ^ L) ^ 2 + 2 * (2 * (3 / 5 : ℝ) ^ L) * (2 / (2 : ℝ) ^ L) +
          4 / ((2 : ℝ) ^ L) ^ 2 by ring]
    rw [Real.sqrt_le_left (by positivity)]
    exact htot.trans hsq_bound
  · simp only [sectionEigen, hjN, ↓reduceDIte]
    positivity

private lemma part2_upper :
    ∀ᶠ j : ℕ in atTop,
      limitingEigen squareNodes j ≤ Real.exp (-(1 / 20 : ℝ) * Real.sqrt (j : ℝ)) := by
  filter_upwards [eventually_ge_atTop 10000] with j hj
  set L := Nat.sqrt j / 2
  have hlim_le : limitingEigen squareNodes j ≤ 2 * (3 / 5 : ℝ) ^ L + 2 / (2 : ℝ) ^ L := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨N, rfl⟩
    exact sectionEigen_squareNodes_upper j N (by omega)
  have h35 : (3 / 5 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 4 : ℝ))
    linarith
  have h12 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 4 : ℝ))
    linarith
  have hterm1 : (3 / 5 : ℝ) ^ L ≤ Real.exp (-(L : ℝ) / 4) := by
    calc (3 / 5 : ℝ) ^ L ≤ (Real.exp (-(1 / 4 : ℝ))) ^ L := pow_le_pow_left₀ (by norm_num) h35 L
      _ = Real.exp ((L : ℝ) * (-(1 / 4 : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-(L : ℝ) / 4) := by congr 1; ring
  have hterm2 : 1 / (2 : ℝ) ^ L ≤ Real.exp (-(L : ℝ) / 4) := by
    rw [one_div, ← inv_pow]
    calc ((2 : ℝ)⁻¹) ^ L ≤ (Real.exp (-(1 / 4 : ℝ))) ^ L :=
          pow_le_pow_left₀ (by norm_num) (by norm_num at h12 ⊢; exact h12) L
      _ = Real.exp ((L : ℝ) * (-(1 / 4 : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-(L : ℝ) / 4) := by congr 1; ring
  have h4exp : (4 : ℝ) ≤ Real.exp 2 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hsqrt_ge : (100 : ℝ) ≤ Real.sqrt (j : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (10000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hL_ge : (2 / 5 : ℝ) * Real.sqrt (j : ℝ) ≤ (L : ℝ) := by
    have hnat_lt : (j : ℝ) < ((Nat.sqrt j + 1 : ℕ) : ℝ) ^ 2 := by
      rw [sq]
      exact_mod_cast Nat.lt_succ_sqrt j
    have hsqrt_lt : Real.sqrt (j : ℝ) < (Nat.sqrt j : ℝ) + 1 := by
      rw [Real.sqrt_lt' (by positivity)]
      simpa [Nat.cast_add, Nat.cast_one] using hnat_lt
    have hdiv : Nat.sqrt j ≤ 2 * L + 1 := by omega
    have hdiv_r : (Nat.sqrt j : ℝ) ≤ 2 * (L : ℝ) + 1 := by exact_mod_cast hdiv
    linarith
  calc limitingEigen squareNodes j
      ≤ 2 * (3 / 5 : ℝ) ^ L + 2 / (2 : ℝ) ^ L := hlim_le
    _ ≤ 2 * Real.exp (-(L : ℝ) / 4) + 2 * Real.exp (-(L : ℝ) / 4) := by
        have : 2 / (2 : ℝ) ^ L = 2 * (1 / (2 : ℝ) ^ L) := by ring
        rw [this]
        gcongr
    _ = 4 * Real.exp (-(L : ℝ) / 4) := by ring
    _ ≤ Real.exp 2 * Real.exp (-(L : ℝ) / 4) := by gcongr
    _ = Real.exp (2 - (L : ℝ) / 4) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(1 / 20 : ℝ) * Real.sqrt (j : ℝ)) := by
        apply Real.exp_le_exp.mpr
        linarith

/-! ### Step 5: Part 2 Lower Bound -/

private lemma cauchy_explicit_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) (hy : ∀ i, 0 < y i) (hinj : Function.Injective y) :
    ∃ A : Matrix ι ι ℝ,
      A * Matrix.of (fun r u => 1 / (y r + y u)) = 1 ∧
      ∀ r, A r r = 2 * y r * ∏ u ∈ Finset.univ.erase r, ((y r + y u) / (y r - y u)) ^ 2 := by
  let s : Finset ι := Finset.univ
  let v : ι → ℝ := fun u => -y u
  have hvs : Set.InjOn v (s : Set ι) := fun a _ b _ hab =>
    hinj (neg_inj.mp hab)
  let P : ι → Polynomial ℝ := fun r => Lagrange.nodal (s.erase r) y
  let K : ι → ℝ := fun r =>
    Polynomial.eval (y r) (Lagrange.nodal s v) / Polynomial.eval (y r) (P r)
  let A : Matrix ι ι ℝ := fun r u =>
    K r * Lagrange.nodalWeight s v u * Polynomial.eval (v u) (P r)
  refine ⟨A, ?_, ?_⟩
  · ext r w
    simp only [Matrix.mul_apply, Matrix.one_apply]
    have hdeg : (P r).degree < s.card := by
      have hcard_erase : (s.erase r).card = s.card - 1 := Finset.card_erase_of_mem (Finset.mem_univ r)
      have hpos : 0 < s.card := Finset.card_pos.mpr ⟨r, Finset.mem_univ r⟩
      rw [Lagrange.degree_nodal, hcard_erase]
      exact_mod_cast Nat.sub_lt hpos Nat.zero_lt_one
    have hinterp : P r = Lagrange.interpolate s v (fun u => Polynomial.eval (v u) (P r)) :=
      Lagrange.eq_interpolate hvs hdeg
    have hnot : ∀ u ∈ s, y w ≠ v u := by
      intro u _ heq
      have : y w + y u = 0 := by linarith [show y w = -y u from heq]
      linarith [hy w, hy u]
    have heval := Lagrange.eval_interpolate_not_at_node
      (s := s) (v := v) (fun u => Polynomial.eval (v u) (P r)) hnot
    rw [← hinterp] at heval
    have hnodal_ne : Polynomial.eval (y w) (Lagrange.nodal s v) ≠ 0 := by
      rw [Lagrange.eval_nodal, Finset.prod_ne_zero_iff]
      intro u _
      simp only [v, sub_neg_eq_add]
      exact ne_of_gt (add_pos (hy w) (hy u))
    have hPr_ne : Polynomial.eval (y r) (P r) ≠ 0 := by
      rw [Lagrange.eval_nodal, Finset.prod_ne_zero_iff]
      intro u hu
      have hne : r ≠ u := (Finset.mem_erase.mp hu).1.symm
      exact sub_ne_zero.mpr (fun h => hne (hinj h))
    have hsum : ∑ u : ι, A r u * (1 / (y u + y w)) =
        K r * (Polynomial.eval (y w) (P r) / Polynomial.eval (y w) (Lagrange.nodal s v)) := by
      have h1 : ∑ u ∈ s, A r u * (1 / (y u + y w)) =
          K r * ∑ u ∈ s, Lagrange.nodalWeight s v u * (y w - v u)⁻¹ *
            Polynomial.eval (v u) (P r) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [A, v, sub_neg_eq_add, one_div]
        rw [add_comm (y u) (y w)]
        ring
      have h2 : ∑ u ∈ s, Lagrange.nodalWeight s v u * (y w - v u)⁻¹ *
          Polynomial.eval (v u) (P r) =
          Polynomial.eval (y w) (P r) / Polynomial.eval (y w) (Lagrange.nodal s v) := by
        rw [eq_div_iff hnodal_ne, mul_comm]
        exact heval.symm
      exact h1.trans (congr_arg (K r * ·) h2)
    simp only [Matrix.of_apply]
    rw [hsum]
    by_cases hrw : r = w
    · subst hrw
      simp only [↓reduceIte, K]
      field_simp
    · simp only [hrw, ↓reduceIte]
      have hPw : Polynomial.eval (y w) (P r) = 0 := by
        rw [Lagrange.eval_nodal]
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hrw, Finset.mem_univ w⟩) ?_
        ring
      simp [hPw]
  · intro r
    simp only [A, K]
    have h1 : Polynomial.eval (y r) (Lagrange.nodal s v) =
        2 * y r * ∏ u ∈ s.erase r, (y r + y u) := by
      rw [Lagrange.eval_nodal, ← Finset.mul_prod_erase s _ (Finset.mem_univ r)]
      simp only [v, sub_neg_eq_add]
      congr 1
      ring
    have h2 : Polynomial.eval (y r) (P r) = ∏ u ∈ s.erase r, (y r - y u) :=
      Lagrange.eval_nodal
    have h3 : Lagrange.nodalWeight s v r * Polynomial.eval (v r) (P r) =
        ∏ u ∈ s.erase r, ((y r + y u) / (y r - y u)) := by
      rw [Lagrange.nodalWeight, Lagrange.eval_nodal, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u hu => ?_
      have hne : y r - y u ≠ 0 :=
        sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hu).1.symm (hinj h))
      have hne' : -y r + y u ≠ 0 := by intro h; exact hne (by linarith)
      simp only [v, sub_neg_eq_add]
      field_simp [hne, hne']
      ring
    have h4 : (∏ u ∈ s.erase r, (y r + y u)) / (∏ u ∈ s.erase r, (y r - y u)) =
        ∏ u ∈ s.erase r, ((y r + y u) / (y r - y u)) :=
      (Finset.prod_div_distrib ..).symm
    rw [h1, h2, mul_assoc, h3, mul_div_assoc, h4, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun u _ => by ring

private lemma prod_le_prod_of_subset_of_one_le_real {α : Type*} [DecidableEq α]
    {s t : Finset α} {f : α → ℝ} (hst : s ⊆ t) (hf : ∀ a ∈ t, 1 ≤ f a) :
    ∏ a ∈ s, f a ≤ ∏ a ∈ t, f a := by
  rw [← Finset.prod_sdiff hst]
  have hone : ∀ u : Finset α, (∀ a ∈ u, 1 ≤ f a) → 1 ≤ ∏ a ∈ u, f a := by
    intro u
    induction u using Finset.induction_on with
    | empty => intro _; simp
    | insert a u ha ih =>
      intro hu
      rw [Finset.prod_insert ha]
      have hfa : 1 ≤ f a := hu a (Finset.mem_insert_self _ _)
      have hfu : 1 ≤ ∏ b ∈ u, f b := ih fun b hb => hu b (Finset.mem_insert_of_mem hb)
      nlinarith
  have h1 : 1 ≤ ∏ a ∈ t \ s, f a := hone (t \ s) fun a ha => hf a (Finset.mem_sdiff.mp ha).1
  have h2 : 0 ≤ ∏ a ∈ s, f a :=
    Finset.prod_nonneg fun a ha => by linarith [hf a (hst ha)]
  nlinarith

private lemma prod_ratio_bound (j : ℕ) (hj : 100 ≤ j) :
    let s : ℝ := Real.sqrt (j : ℝ)
    ∏ d ∈ Finset.Icc 1 j,
      ((1 + Real.exp (-(d : ℝ) / (2 * s))) / (1 - Real.exp (-(d : ℝ) / (2 * s)))) ≤
      Real.exp (24 * s) := by
  intro s
  have hs : 10 ≤ s := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (100 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hs_pos : 0 < s := by linarith
  set M := ⌊2 * s⌋₊
  have hM_le : (M : ℝ) ≤ 2 * s := Nat.floor_le (by positivity)
  have hM_lt : 2 * s < (M : ℝ) + 1 := Nat.lt_floor_add_one (2 * s)
  have hM_ge20 : 20 ≤ M := by
    rw [Nat.le_floor_iff (by positivity)]
    push_cast
    linarith
  have hM_ge_s : s ≤ (M : ℝ) := by linarith
  have hexp_le_one_sub_half : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → Real.exp (-u) ≤ 1 - u / 2 := by
    intro u hu0 hu1
    have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    rw [Real.exp_neg]
    have h2 : (Real.exp u)⁻¹ ≤ (1 + u)⁻¹ := inv_anti₀ (by linarith) h1
    have h3 : (1 + u)⁻¹ ≤ 1 - u / 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      have : (1 - u / 2) * (1 + u) = 1 + u * (1 - u) / 2 := by ring
      nlinarith
    exact h2.trans h3
  have hfactor_ge_one : ∀ d : ℕ, 1 ≤ d →
      1 ≤ (1 + Real.exp (-(d : ℝ) / (2 * s))) / (1 - Real.exp (-(d : ℝ) / (2 * s))) := by
    intro d hd
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hexp_pos : 0 < Real.exp (-(d : ℝ) / (2 * s)) := Real.exp_pos _
    have hexp_lt : Real.exp (-(d : ℝ) / (2 * s)) < 1 := by
      rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
    rw [one_le_div (by linarith)]
    linarith
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 j) (fun d => d ≤ M)]
  have hsmall : ∏ d ∈ (Finset.Icc 1 j).filter (fun d => d ≤ M),
      ((1 + Real.exp (-(d : ℝ) / (2 * s))) / (1 - Real.exp (-(d : ℝ) / (2 * s)))) ≤
      Real.exp (8 * s) := by
    have hle : ∀ d ∈ (Finset.Icc 1 j).filter (fun d => d ≤ M),
        (1 + Real.exp (-(d : ℝ) / (2 * s))) / (1 - Real.exp (-(d : ℝ) / (2 * s))) ≤
          8 * s / (d : ℝ) := by
      intro d hd
      rw [Finset.mem_filter, Finset.mem_Icc] at hd
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd.1.1
      have hu0 : 0 ≤ (d : ℝ) / (2 * s) := by positivity
      have hu1 : (d : ℝ) / (2 * s) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact (Nat.cast_le.mpr hd.2).trans hM_le
      have hexp_le := hexp_le_one_sub_half ((d : ℝ) / (2 * s)) hu0 hu1
      have hneg : -(d : ℝ) / (2 * s) = -((d : ℝ) / (2 * s)) := by ring
      rw [hneg]
      have hdiv : (d : ℝ) / (2 * s) / 2 = (d : ℝ) / (4 * s) := by ring
      have hden : (d : ℝ) / (4 * s) ≤ 1 - Real.exp (-((d : ℝ) / (2 * s))) := by linarith
      have hden_pos : 0 < 1 - Real.exp (-((d : ℝ) / (2 * s))) := by
        have : (0 : ℝ) < (d : ℝ) / (4 * s) := by positivity
        linarith
      have hnum : 1 + Real.exp (-((d : ℝ) / (2 * s))) ≤ 2 := by
        have : Real.exp (-((d : ℝ) / (2 * s))) ≤ 1 := by linarith
        linarith
      calc (1 + Real.exp (-((d : ℝ) / (2 * s)))) / (1 - Real.exp (-((d : ℝ) / (2 * s))))
          ≤ 2 / ((d : ℝ) / (4 * s)) := by
            exact div_le_div₀ (by norm_num) hnum (by positivity) hden
        _ = 8 * s / (d : ℝ) := by field_simp; ring
    have hsub : (Finset.Icc 1 j).filter (fun d => d ≤ M) ⊆ Finset.Icc 1 M := by
      intro d hd
      rw [Finset.mem_filter, Finset.mem_Icc] at hd
      exact Finset.mem_Icc.mpr ⟨hd.1.1, hd.2⟩
    calc ∏ d ∈ (Finset.Icc 1 j).filter (fun d => d ≤ M),
            ((1 + Real.exp (-(d : ℝ) / (2 * s))) / (1 - Real.exp (-(d : ℝ) / (2 * s))))
        ≤ ∏ d ∈ (Finset.Icc 1 j).filter (fun d => d ≤ M), (8 * s / (d : ℝ)) :=
          Finset.prod_le_prod (fun d hd => by
            have := hfactor_ge_one d (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; linarith) hle
      _ ≤ ∏ d ∈ Finset.Icc 1 M, (8 * s / (d : ℝ)) := by
          refine prod_le_prod_of_subset_of_one_le_real hsub ?_
          intro d hd
          rw [Finset.mem_Icc] at hd
          have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd.1
          rw [one_le_div hd_pos]
          have : (d : ℝ) ≤ (M : ℝ) := by exact_mod_cast hd.2
          linarith
      _ = (8 * s) ^ M / (M.factorial : ℝ) := by
          rw [Finset.prod_div_distrib, Finset.prod_const]
          have hcard : (Finset.Icc 1 M).card = M := by simp
          rw [hcard]
          congr 1
          have hfact : ∀ n : ℕ, ∏ d ∈ Finset.Icc 1 n, (d : ℝ) = (n.factorial : ℝ) := by
            intro n
            induction n with
            | zero => simp
            | succ n ih =>
              rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ]
              push_cast
              ring
          exact hfact M
      _ = (8 * s / (M : ℝ)) ^ M * ((M : ℝ) ^ M / (M.factorial : ℝ)) := by
          have hMne : (M : ℝ) ≠ 0 := by positivity
          rw [div_pow]
          field_simp
      _ ≤ 8 ^ M * Real.exp (M : ℝ) := by
          gcongr
          · rw [div_le_iff₀ (by positivity)]
            linarith
          · exact Real.pow_div_factorial_le_exp (M : ℝ) (Nat.cast_nonneg M) M
      _ ≤ Real.exp (3 * (M : ℝ)) * Real.exp (M : ℝ) := by
          gcongr
          have h8 : (8 : ℝ) ≤ Real.exp 3 := by
            have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            calc (8 : ℝ) = 2 ^ 3 := by norm_num
              _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
              _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
          calc (8 : ℝ) ^ M ≤ (Real.exp 3) ^ M := pow_le_pow_left₀ (by norm_num) h8 M
            _ = Real.exp (3 * (M : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ = Real.exp (4 * (M : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (8 * s) := Real.exp_le_exp.mpr (by linarith)
  have hlarge : ∏ d ∈ (Finset.Icc 1 j).filter (fun d => ¬ d ≤ M),
      ((1 + Real.exp (-(d : ℝ) / (2 * s))) / (1 - Real.exp (-(d : ℝ) / (2 * s)))) ≤
      Real.exp (16 * s) := by
    have hle : ∀ d ∈ (Finset.Icc 1 j).filter (fun d => ¬ d ≤ M),
        (1 + Real.exp (-(d : ℝ) / (2 * s))) / (1 - Real.exp (-(d : ℝ) / (2 * s))) ≤
          Real.exp (4 * Real.exp (-(d : ℝ) / (2 * s))) := by
      intro d hd
      rw [Finset.mem_filter] at hd
      have hd_gt : M + 1 ≤ d := by omega
      have hu1 : (1 : ℝ) ≤ (d : ℝ) / (2 * s) := by
        rw [one_le_div (by positivity)]
        have : (M : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hd_gt
        linarith
      have hexp_half : Real.exp (-(d : ℝ) / (2 * s)) ≤ 1 / 2 := by
        have h1 : Real.exp (-(d : ℝ) / (2 * s)) ≤ Real.exp (-1) :=
          Real.exp_le_exp.mpr (by linarith [show -(d : ℝ) / (2 * s) = -((d : ℝ) / (2 * s)) by ring])
        have h2 : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
        exact h1.trans h2
      have hden_ge : (1 / 2 : ℝ) ≤ 1 - Real.exp (-(d : ℝ) / (2 * s)) := by linarith
      have hstep : (1 + Real.exp (-(d : ℝ) / (2 * s))) / (1 - Real.exp (-(d : ℝ) / (2 * s))) ≤
          1 + 4 * Real.exp (-(d : ℝ) / (2 * s)) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [Real.exp_pos (-(d : ℝ) / (2 * s))]
      exact hstep.trans (by linarith [Real.add_one_le_exp (4 * Real.exp (-(d : ℝ) / (2 * s)))])
    calc ∏ d ∈ (Finset.Icc 1 j).filter (fun d => ¬ d ≤ M),
            ((1 + Real.exp (-(d : ℝ) / (2 * s))) / (1 - Real.exp (-(d : ℝ) / (2 * s))))
        ≤ ∏ d ∈ (Finset.Icc 1 j).filter (fun d => ¬ d ≤ M),
            Real.exp (4 * Real.exp (-(d : ℝ) / (2 * s))) :=
          Finset.prod_le_prod (fun d hd => by
            have := hfactor_ge_one d (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; linarith) hle
      _ = Real.exp (∑ d ∈ (Finset.Icc 1 j).filter (fun d => ¬ d ≤ M),
            4 * Real.exp (-(d : ℝ) / (2 * s))) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (16 * s) := by
          apply Real.exp_le_exp.mpr
          set r : ℝ := Real.exp (-(1 / (2 * s)))
          have hr_lt : r < 1 := by
            rw [Real.exp_lt_one_iff]; exact neg_lt_zero.mpr (by positivity)
          have hr_pos : 0 < r := Real.exp_pos _
          have hr_le : r ≤ 1 - 1 / (4 * s) := by
            have h1 := hexp_le_one_sub_half (1 / (2 * s)) (by positivity)
              (by rw [div_le_one (by positivity)]; linarith)
            have hdiv : 1 / (2 * s) / 2 = 1 / (4 * s) := by ring
            linarith
          have hsub : (Finset.Icc 1 j).filter (fun d => ¬ d ≤ M) ⊆ Finset.range (j + 1) := by
            intro d hd
            rw [Finset.mem_filter, Finset.mem_Icc] at hd
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le hd.1.2)
          calc ∑ d ∈ (Finset.Icc 1 j).filter (fun d => ¬ d ≤ M),
                  4 * Real.exp (-(d : ℝ) / (2 * s))
              ≤ ∑ d ∈ Finset.range (j + 1), 4 * Real.exp (-(d : ℝ) / (2 * s)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)
            _ = 4 * ∑ d ∈ Finset.range (j + 1), r ^ d := by
                rw [← Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun d _ => ?_
                rw [← Real.exp_nat_mul]
                congr 1; ring
            _ = 4 * ((r ^ (j + 1) - 1) / (r - 1)) := by
                rw [geom_sum_eq (ne_of_lt hr_lt)]
            _ ≤ 4 * (1 / (1 - r)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                have h1 : (r ^ (j + 1) - 1) / (r - 1) = (1 - r ^ (j + 1)) / (1 - r) := by
                  have : r - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hr_lt)
                  have : 1 - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr_lt)
                  field_simp; ring
                rw [h1]
                refine div_le_div_of_nonneg_right ?_ (by linarith)
                linarith [pow_nonneg hr_pos.le (j + 1)]
            _ ≤ 4 * (4 * s) := by
                gcongr
                rw [div_le_iff₀ (by linarith)]
                have : 1 / (4 * s) ≤ 1 - r := by linarith
                have hmul := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * s)
                field_simp at hmul
                linarith
            _ = 16 * s := by ring
  calc (∏ d ∈ (Finset.Icc 1 j).filter (fun d => d ≤ M),
          ((1 + Real.exp (-(d : ℝ) / (2 * s))) / (1 - Real.exp (-(d : ℝ) / (2 * s))))) *
        (∏ d ∈ (Finset.Icc 1 j).filter (fun d => ¬ d ≤ M),
          ((1 + Real.exp (-(d : ℝ) / (2 * s))) / (1 - Real.exp (-(d : ℝ) / (2 * s)))))
      ≤ Real.exp (8 * s) * Real.exp (16 * s) := by
        exact mul_le_mul hsmall hlarge
          (Finset.prod_nonneg fun d hd => by
            have := hfactor_ge_one d (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; linarith)
          (Real.exp_pos _).le
    _ = Real.exp (24 * s) := by rw [← Real.exp_add]; congr 1; ring

private lemma part2_lower :
    ∀ᶠ j : ℕ in atTop,
      Real.exp (-(103 : ℝ) * Real.sqrt (j : ℝ)) ≤ limitingEigen squareNodes j := by
  have hsq_sum : Summable (fun i => 1 / squareNodes i) := by
    have hbase : ∀ K : ℕ, ∑ i ∈ Finset.range K, 1 / squareNodes i ≤ 2 := by
      intro K
      cases K with
      | zero => simp
      | succ K =>
        have hsplit : Finset.range (K + 1) = insert 0 (Finset.Ico 1 (K + 1)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have h0 : 1 / squareNodes 0 = 1 := by unfold squareNodes; norm_num
        rw [h0]
        have htail : ∑ i ∈ Finset.Ico 1 (K + 1), 1 / squareNodes i ≤ 1 := by
          calc ∑ i ∈ Finset.Ico 1 (K + 1), 1 / squareNodes i
              ≤ ∑ i ∈ Finset.Ico 1 (K + 1), (1 / (i : ℝ) - 1 / ((i : ℝ) + 1)) := by
                refine Finset.sum_le_sum fun i hi => ?_
                rw [Finset.mem_Ico] at hi
                have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi.1
                have hdiff : 1 / (i : ℝ) - 1 / ((i : ℝ) + 1) = 1 / ((i : ℝ) * ((i : ℝ) + 1)) := by
                  field_simp; ring
                rw [hdiff]
                unfold squareNodes
                refine one_div_le_one_div_of_le (by positivity) ?_
                nlinarith
            _ = 1 / (1 : ℝ) - 1 / ((K + 1 : ℕ) : ℝ) := by
                simpa using telescoping_inv_sum 1 (K + 1) (le_refl 1) (by omega)
            _ ≤ 1 := by
                have : (0 : ℝ) ≤ 1 / ((K + 1 : ℕ) : ℝ) := by positivity
                linarith
        linarith
    exact summable_of_sum_range_le (fun i => by unfold squareNodes; positivity) hbase
  filter_upwards [eventually_ge_atTop 100] with j hj
  set s : ℝ := Real.sqrt (j : ℝ)
  have hs : 10 ≤ s := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (100 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hs_pos : 0 < s := by linarith
  have hs_sq : s ^ 2 = (j : ℝ) := Real.sq_sqrt (by positivity)
  set q : ℝ := 1 + 1 / s
  have hq_ge : 1 ≤ q := by simp only [q]; linarith [show (0 : ℝ) ≤ 1 / s by positivity]
  let m : Fin (j + 1) → ℕ := fun r => ⌈2 * s * q ^ r.val⌉₊
  have hm_lo : ∀ r : Fin (j + 1), 2 * s * q ^ r.val ≤ (m r : ℝ) := fun r =>
    Nat.le_ceil _
  have hm_hi : ∀ r : Fin (j + 1), (m r : ℝ) < 2 * s * q ^ r.val + 1 := fun r =>
    Nat.ceil_lt_add_one (by positivity)
  have hm_pos : ∀ r : Fin (j + 1), 1 ≤ m r := by
    intro r
    have h1 : (1 : ℝ) ≤ (m r : ℝ) := by
      have : (1 : ℝ) ≤ q ^ r.val := one_le_pow₀ hq_ge
      nlinarith [hm_lo r]
    exact_mod_cast h1
  have hm_le3 : ∀ r : Fin (j + 1), (m r : ℝ) ≤ 3 * s * q ^ r.val := by
    intro r
    have : (1 : ℝ) ≤ q ^ r.val := one_le_pow₀ hq_ge
    nlinarith [hm_hi r]
  set ρ : ℝ := 1 + 1 / (3 * s)
  have hρ_pos : 0 < ρ := by positivity
  have hm_step : ∀ (r : ℕ) (hr : r + 1 < j + 1),
      ρ * (m ⟨r, by omega⟩ : ℝ) ≤ (m ⟨r + 1, hr⟩ : ℝ) := by
    intro r hr
    have hlo := hm_lo ⟨r + 1, hr⟩
    have hhi := hm_hi ⟨r, by omega⟩
    have hle3 := hm_le3 ⟨r, by omega⟩
    have hq1 : (1 : ℝ) ≤ q ^ r := one_le_pow₀ hq_ge
    have hdiff : 2 * s * q ^ (r + 1) - (2 * s * q ^ r + 1) = 2 * q ^ r - 1 := by
      rw [pow_succ]
      simp only [q]
      field_simp
      ring
    have hge1 : q ^ r ≤ (m ⟨r + 1, hr⟩ : ℝ) - (m ⟨r, by omega⟩ : ℝ) := by linarith
    have hge2 : (m ⟨r, by omega⟩ : ℝ) / (3 * s) ≤ q ^ r := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have : ρ * (m ⟨r, by omega⟩ : ℝ) = (m ⟨r, by omega⟩ : ℝ) + (m ⟨r, by omega⟩ : ℝ) / (3 * s) := by
      simp only [ρ]; ring
    linarith
  have hm_strict : StrictMono m := by
    refine Fin.strictMono_iff_lt_succ.mpr fun r => ?_
    have hst := hm_step r.val (by omega)
    have hpos : (0 : ℝ) < (m ⟨r.val, by omega⟩ : ℝ) := by exact_mod_cast hm_pos ⟨r.val, by omega⟩
    have hlt_r : (m ⟨r.val, by omega⟩ : ℝ) < (m ⟨r.val + 1, by omega⟩ : ℝ) := by
      have : (m ⟨r.val, by omega⟩ : ℝ) < ρ * (m ⟨r.val, by omega⟩ : ℝ) := by
        simp only [ρ]
        nlinarith [show (0 : ℝ) < 1 / (3 * s) by positivity]
      linarith
    exact_mod_cast hlt_r
  have hm_ge_succ : ∀ r : Fin (j + 1), r.val + 1 ≤ m r := by
    intro r
    rcases r with ⟨r, hr⟩
    induction r with
    | zero => exact hm_pos ⟨0, hr⟩
    | succ k ih =>
      have h1 := ih (by omega)
      have h2 : m ⟨k, by omega⟩ < m ⟨k + 1, hr⟩ := hm_strict (by simp [Fin.lt_def])
      dsimp only at h1 ⊢
      omega
  have hm_pow : ∀ r u : Fin (j + 1), r.val ≤ u.val →
      ρ ^ (u.val - r.val) * (m r : ℝ) ≤ (m u : ℝ) := by
    intro r u hru
    rcases r with ⟨r, hr⟩
    rcases u with ⟨u, hu⟩
    dsimp only at hru ⊢
    induction u, hru using Nat.le_induction with
    | base => simp
    | succ k hkr ih =>
      have hsub : k + 1 - r = (k - r) + 1 := by omega
      rw [hsub, pow_succ, mul_comm (ρ ^ (k - r)) ρ, mul_assoc]
      calc ρ * (ρ ^ (k - r) * (m ⟨r, hr⟩ : ℝ))
          ≤ ρ * (m ⟨k, by omega⟩ : ℝ) := by gcongr; exact ih (by omega)
        _ ≤ (m ⟨k + 1, hu⟩ : ℝ) := hm_step k hu
  let y : Fin (j + 1) → ℝ := fun r => ((m r : ℝ)) ^ 2
  have hy_pos : ∀ r, 0 < y r := fun r => by
    have : (0 : ℝ) < m r := by exact_mod_cast hm_pos r
    exact sq_pos_of_pos this
  have hy_strict : StrictMono y := fun a b hab => by
    have hlt : (m a : ℝ) < (m b : ℝ) := by exact_mod_cast hm_strict hab
    have ha : (0 : ℝ) < m a := by exact_mod_cast hm_pos a
    dsimp only [y]
    nlinarith
  have hρ2_exp : Real.exp (1 / (2 * s)) ≤ ρ ^ 2 := by
    have h1 : 1 - 1 / (2 * s) ≤ Real.exp (-(1 / (2 * s))) := by
      linarith [Real.add_one_le_exp (-(1 / (2 * s)))]
    have hpos1 : 0 < 1 - 1 / (2 * s) := by
      have : 1 / (2 * s) ≤ 1 / 20 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have h2 : Real.exp (1 / (2 * s)) ≤ (1 - 1 / (2 * s))⁻¹ := by
      have := inv_anti₀ hpos1 h1
      rwa [← Real.exp_neg, neg_neg] at this
    have h3 : (1 - 1 / (2 * s))⁻¹ ≤ 1 + 2 / (3 * s) := by
      rw [inv_le_iff_one_le_mul₀ hpos1]
      have hcalc : (1 - 1 / (2 * s)) * (1 + 2 / (3 * s)) =
          1 + (s - 2) / (6 * s ^ 2) := by field_simp; ring
      rw [mul_comm, hcalc]
      have : (0 : ℝ) ≤ (s - 2) / (6 * s ^ 2) := div_nonneg (by linarith) (by positivity)
      linarith
    have h4 : 1 + 2 / (3 * s) ≤ ρ ^ 2 := by
      simp only [ρ]
      have hsq : (1 + 1 / (3 * s)) ^ 2 = 1 + 2 / (3 * s) + (1 / (3 * s)) ^ 2 := by ring
      linarith [sq_nonneg (1 / (3 * s))]
    exact h2.trans (h3.trans h4)
  have hy_max : ∀ r : Fin (j + 1), y r ≤ 9 * s ^ 2 * Real.exp (2 * s) := by
    intro r
    have hq_exp : q ^ r.val ≤ Real.exp s := by
      calc q ^ r.val ≤ q ^ j := pow_le_pow_right₀ hq_ge (Nat.lt_succ_iff.mp r.isLt)
        _ ≤ (Real.exp (1 / s)) ^ j := by
            refine pow_le_pow_left₀ (by positivity) ?_ j
            simp only [q]
            linarith [Real.add_one_le_exp (1 / s)]
        _ = Real.exp ((j : ℝ) * (1 / s)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp s := by
            congr 1
            rw [← hs_sq]
            field_simp
    have hmr : (m r : ℝ) ≤ 3 * s * Real.exp s :=
      (hm_le3 r).trans (by gcongr)
    calc y r = ((m r : ℝ)) ^ 2 := rfl
      _ ≤ (3 * s * Real.exp s) ^ 2 := pow_le_pow_left₀ (by positivity) hmr 2
      _ = 9 * s ^ 2 * (Real.exp s) ^ 2 := by ring
      _ = 9 * s ^ 2 * Real.exp (2 * s) := by
          simp only [← Real.exp_nat_mul, Nat.cast_ofNat]
  let N0 : ℕ := m ⟨j, Nat.lt_succ_self j⟩
  have hjN0 : j ≤ N0 := by
    have h1 := hm_ge_succ ⟨j, Nat.lt_succ_self j⟩
    dsimp only [N0] at h1 ⊢
    omega
  let e : Fin (j + 1) ↪ Fin (N0 + 1) :=
    { toFun := fun r => ⟨m r - 1, by
        have hle : m r ≤ N0 := hm_strict.le_iff_le.mpr (Fin.le_def.mpr (Nat.lt_succ_iff.mp r.isLt))
        have hpos := hm_pos r
        omega⟩
      inj' := fun a b hab => by
        have hval : m a - 1 = m b - 1 := congr_arg Fin.val hab
        have ha := hm_pos a
        have hb := hm_pos b
        exact hm_strict.injective (by omega) }
  let C : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ := fun r u => 1 / (y r + y u)
  have hC : C.IsHermitian := by
    ext r u
    change C u r = C r u
    simp only [C, add_comm]
  have hCM : ∀ r u, C r u = sectionMatrix squareNodes N0 (e r) (e u) := by
    intro r u
    have hnode : ∀ a : Fin (j + 1), squareNodes (e a).val = y a := by
      intro a
      have heval : (e a).val = m a - 1 := rfl
      rw [heval]
      simp only [squareNodes, y]
      have ha := hm_pos a
      have : ((m a - 1 : ℕ) : ℝ) + 1 = (m a : ℝ) := by
        rw [Nat.cast_sub ha]; push_cast; ring
      rw [this]
    simp only [C, sectionMatrix, hnode]
  have hinterlace : hC.eigenvalues₀ ⟨j, by simp⟩ ≤ limitingEigen squareNodes j := by
    have h1 := eigenvalues₀_submatrix_le e (sectionMatrix_isHermitian squareNodes N0) hC hCM
      j (by simp) (by simpa using Nat.lt_succ_of_le hjN0)
    rw [← sectionEigen_eq_of_le squareNodes N0 j hjN0] at h1
    have hbdd : BddAbove (Set.range (fun N => sectionEigen squareNodes N j)) :=
      ⟨(1 / 2 : ℝ) * ∑' i, 1 / squareNodes i, by
        rintro _ ⟨N, rfl⟩
        exact sectionEigen_le_tsum squareNodes (fun i => by unfold squareNodes; positivity)
          hsq_sum N j⟩
    exact h1.trans (le_csSup hbdd ⟨N0, rfl⟩)
  obtain ⟨A, hAC, hArr⟩ := cauchy_explicit_inverse y hy_pos hy_strict.injective
  have hinv_le : (∑ r, A r r)⁻¹ ≤ hC.eigenvalues₀ ⟨j, by simp⟩ :=
    inv_trace_le_eigenvalues₀ hC (cauchy_quad_nonneg y hy_pos) hAC ⟨j, by simp⟩
  have hArr_bound : ∀ r : Fin (j + 1), A r r ≤ 18 * s ^ 2 * Real.exp (98 * s) := by
    intro r
    rw [hArr r]
    set f : ℕ → ℝ := fun d =>
      ((1 + Real.exp (-(d : ℝ) / (2 * s))) / (1 - Real.exp (-(d : ℝ) / (2 * s)))) ^ 2
    have hf_ge1 : ∀ d : ℕ, 1 ≤ d → 1 ≤ f d := by
      intro d hd
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
      have hexp_pos : 0 < Real.exp (-(d : ℝ) / (2 * s)) := Real.exp_pos _
      have hexp_lt : Real.exp (-(d : ℝ) / (2 * s)) < 1 := by
        rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
      have h1 : 1 ≤ (1 + Real.exp (-(d : ℝ) / (2 * s))) / (1 - Real.exp (-(d : ℝ) / (2 * s))) := by
        rw [one_le_div (by linarith)]; linarith
      dsimp only [f]; nlinarith
    have hratio_le : ∀ u : Fin (j + 1), u ≠ r →
        ((y r + y u) / (y r - y u)) ^ 2 ≤
          f (if r.val < u.val then u.val - r.val else r.val - u.val) := by
      intro u hur
      set d := if r.val < u.val then u.val - r.val else r.val - u.val
      have hd_pos : 1 ≤ d := by
        have hne : r.val ≠ u.val := fun h => hur (Fin.ext h.symm)
        by_cases hlt : r.val < u.val <;> simp only [d, hlt, ↓reduceIte] <;> omega
      have ht_bound : min (y r) (y u) / max (y r) (y u) ≤ Real.exp (-(d : ℝ) / (2 * s)) := by
        have hexp_d : Real.exp ((d : ℝ) / (2 * s)) ≤ (ρ ^ 2) ^ d := by
          calc Real.exp ((d : ℝ) / (2 * s))
              = Real.exp ((d : ℝ) * (1 / (2 * s))) := by congr 1; ring
            _ = (Real.exp (1 / (2 * s))) ^ d := Real.exp_nat_mul _ _
            _ ≤ (ρ ^ 2) ^ d := pow_le_pow_left₀ (Real.exp_pos _).le hρ2_exp d
        have hratio_ge : (ρ ^ 2) ^ d ≤ max (y r) (y u) / min (y r) (y u) := by
          by_cases hlt : r.val < u.val
          · have hylt : y r < y u := hy_strict hlt
            rw [min_eq_left hylt.le, max_eq_right hylt.le, le_div_iff₀ (hy_pos r)]
            have hm1 := hm_pow r u (le_of_lt hlt)
            have hd_eq : d = u.val - r.val := by simp [d, hlt]
            rw [hd_eq]
            have hsq := pow_le_pow_left₀ (by positivity) hm1 2
            rw [mul_pow, ← pow_mul, mul_comm (u.val - r.val) 2, pow_mul] at hsq
            exact hsq
          · have hgt : u.val < r.val := by
              have hne : r.val ≠ u.val := fun h => hur (Fin.ext h.symm)
              omega
            have hylt : y u < y r := hy_strict hgt
            rw [min_eq_right hylt.le, max_eq_left hylt.le, le_div_iff₀ (hy_pos u)]
            have hm1 := hm_pow u r (le_of_lt hgt)
            have hd_eq : d = r.val - u.val := by simp [d, hlt]
            rw [hd_eq]
            have hsq := pow_le_pow_left₀ (by positivity) hm1 2
            rw [mul_pow, ← pow_mul, mul_comm (r.val - u.val) 2, pow_mul] at hsq
            exact hsq
        have hcomb : Real.exp ((d : ℝ) / (2 * s)) ≤ max (y r) (y u) / min (y r) (y u) :=
          hexp_d.trans hratio_ge
        have hmin_pos : 0 < min (y r) (y u) := lt_min (hy_pos r) (hy_pos u)
        have hmax_pos : 0 < max (y r) (y u) := lt_max_of_lt_left (hy_pos r)
        have hinv := inv_anti₀ (Real.exp_pos _) hcomb
        rw [inv_div, ← Real.exp_neg] at hinv
        simpa [neg_div] using hinv
      set t := min (y r) (y u) / max (y r) (y u)
      set t0 := Real.exp (-(d : ℝ) / (2 * s))
      have ht0_lt : t0 < 1 := by
        rw [Real.exp_lt_one_iff]
        have : (0 : ℝ) < d := by exact_mod_cast hd_pos
        exact div_neg_of_neg_of_pos (by linarith) (by positivity)
      have ht_pos : 0 < t := div_pos (lt_min (hy_pos r) (hy_pos u)) (lt_max_of_lt_left (hy_pos r))
      have hsq_eq : ((y r + y u) / (y r - y u)) ^ 2 = ((1 + t) / (1 - t)) ^ 2 := by
        have hne : y r - y u ≠ 0 := sub_ne_zero.mpr (fun h => hur (hy_strict.injective h.symm))
        by_cases hlt : y r ≤ y u
        · have hmin : min (y r) (y u) = y r := min_eq_left hlt
          have hmax : max (y r) (y u) = y u := max_eq_right hlt
          have hyu : y u ≠ 0 := ne_of_gt (hy_pos u)
          have htdef : t = y r / y u := by simp [t, hmin, hmax]
          rw [htdef]
          have h1 : 1 - y r / y u ≠ 0 := by
            intro h0
            have : y r = y u := by
              have : y r / y u = 1 := by linarith
              rwa [div_eq_one_iff_eq hyu] at this
            exact hne (sub_eq_zero.mpr this)
          have hne' : y u - y r ≠ 0 := sub_ne_zero.mpr (fun h => hur (hy_strict.injective h))
          have hlin : (1 + y r / y u) / (1 - y r / y u) = -((y r + y u) / (y r - y u)) := by
            field_simp [hne, hne', hyu]
            ring
          rw [hlin, neg_sq]
        · have hle : y u ≤ y r := le_of_not_ge hlt
          have hmin : min (y r) (y u) = y u := min_eq_right hle
          have hmax : max (y r) (y u) = y r := max_eq_left hle
          have hyr : y r ≠ 0 := ne_of_gt (hy_pos r)
          have htdef : t = y u / y r := by simp [t, hmin, hmax]
          rw [htdef]
          have h1 : 1 - y u / y r ≠ 0 := by
            intro h0
            have : y u = y r := by
              have : y u / y r = 1 := by linarith
              rwa [div_eq_one_iff_eq hyr] at this
            exact hne (sub_eq_zero.mpr this.symm)
          have hlin : (1 + y u / y r) / (1 - y u / y r) = (y r + y u) / (y r - y u) := by
            field_simp [hne, hyr]
          rw [hlin]
      rw [hsq_eq]
      have hmono : (1 + t) / (1 - t) ≤ (1 + t0) / (1 - t0) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      exact pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hmono 2
    have hprod_split : ∏ u ∈ Finset.univ.erase r, ((y r + y u) / (y r - y u)) ^ 2 ≤
        (∏ d ∈ Finset.Icc 1 j, f d) ^ 2 := by
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase r) (fun u => r.val < u.val)]
      have hR : ∏ u ∈ (Finset.univ.erase r).filter (fun u => r.val < u.val),
          ((y r + y u) / (y r - y u)) ^ 2 ≤ ∏ d ∈ Finset.Icc 1 j, f d := by
        calc ∏ u ∈ (Finset.univ.erase r).filter (fun u => r.val < u.val),
                ((y r + y u) / (y r - y u)) ^ 2
            ≤ ∏ u ∈ (Finset.univ.erase r).filter (fun u => r.val < u.val),
                f (u.val - r.val) := by
              refine Finset.prod_le_prod (fun _ _ => sq_nonneg _) fun u hu => ?_
              rw [Finset.mem_filter, Finset.mem_erase] at hu
              simpa [hu.2] using hratio_le u hu.1.1
          _ = ∏ d ∈ ((Finset.univ.erase r).filter (fun u => r.val < u.val)).image
                (fun u : Fin (j + 1) => u.val - r.val), f d := by
              rw [Finset.prod_image]
              intro u₁ hu₁ u₂ hu₂ heq
              dsimp only at heq
              rw [Finset.mem_coe, Finset.mem_filter] at hu₁ hu₂
              exact Fin.ext (by omega)
          _ ≤ ∏ d ∈ Finset.Icc 1 j, f d := by
              refine prod_le_prod_of_subset_of_one_le_real ?_ ?_
              · intro d hd
                rcases Finset.mem_image.mp hd with ⟨u, hu, rfl⟩
                rw [Finset.mem_filter] at hu
                exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              · intro d hd
                exact hf_ge1 d (Finset.mem_Icc.mp hd).1
      have hL : ∏ u ∈ (Finset.univ.erase r).filter (fun u => ¬ r.val < u.val),
          ((y r + y u) / (y r - y u)) ^ 2 ≤ ∏ d ∈ Finset.Icc 1 j, f d := by
        calc ∏ u ∈ (Finset.univ.erase r).filter (fun u => ¬ r.val < u.val),
                ((y r + y u) / (y r - y u)) ^ 2
            ≤ ∏ u ∈ (Finset.univ.erase r).filter (fun u => ¬ r.val < u.val),
                f (r.val - u.val) := by
              refine Finset.prod_le_prod (fun _ _ => sq_nonneg _) fun u hu => ?_
              rw [Finset.mem_filter, Finset.mem_erase] at hu
              simpa [hu.2] using hratio_le u hu.1.1
          _ = ∏ d ∈ ((Finset.univ.erase r).filter (fun u => ¬ r.val < u.val)).image
                (fun u : Fin (j + 1) => r.val - u.val), f d := by
              rw [Finset.prod_image]
              intro u₁ hu₁ u₂ hu₂ heq
              dsimp only at heq
              rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase] at hu₁ hu₂
              have hne1 : u₁.val ≠ r.val := fun h => hu₁.1.1 (Fin.ext h)
              have hne2 : u₂.val ≠ r.val := fun h => hu₂.1.1 (Fin.ext h)
              exact Fin.ext (by omega)
          _ ≤ ∏ d ∈ Finset.Icc 1 j, f d := by
              refine prod_le_prod_of_subset_of_one_le_real ?_ ?_
              · intro d hd
                rcases Finset.mem_image.mp hd with ⟨u, hu, rfl⟩
                rw [Finset.mem_filter, Finset.mem_erase] at hu
                have hne : u.val ≠ r.val := fun h => hu.1.1 (Fin.ext h)
                exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              · intro d hd
                exact hf_ge1 d (Finset.mem_Icc.mp hd).1
      rw [sq]
      exact mul_le_mul hR hL (Finset.prod_nonneg fun _ _ => sq_nonneg _)
        (Finset.prod_nonneg fun d hd => by linarith [hf_ge1 d (Finset.mem_Icc.mp hd).1])
    have hf_prod : (∏ d ∈ Finset.Icc 1 j, f d) ^ 2 ≤ Real.exp (96 * s) := by
      have h1 : ∏ d ∈ Finset.Icc 1 j, f d =
          (∏ d ∈ Finset.Icc 1 j,
            ((1 + Real.exp (-(d : ℝ) / (2 * s))) / (1 - Real.exp (-(d : ℝ) / (2 * s))))) ^ 2 := by
        rw [Finset.prod_pow]
      rw [h1, ← pow_mul]
      have hpb := prod_ratio_bound j hj
      calc (∏ d ∈ Finset.Icc 1 j,
              ((1 + Real.exp (-(d : ℝ) / (2 * s))) / (1 - Real.exp (-(d : ℝ) / (2 * s))))) ^ 4
          ≤ (Real.exp (24 * s)) ^ 4 :=
            pow_le_pow_left₀ (Finset.prod_nonneg fun d hd => by
              have hd_pos : (0 : ℝ) < d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
              have hexp_lt : Real.exp (-(d : ℝ) / (2 * s)) < 1 := by
                rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
              exact div_nonneg (by positivity) (by linarith)) hpb 4
        _ = Real.exp (96 * s) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hprod_final : ∏ u ∈ Finset.univ.erase r, ((y r + y u) / (y r - y u)) ^ 2 ≤
        Real.exp (96 * s) :=
      hprod_split.trans hf_prod
    calc 2 * y r * ∏ u ∈ Finset.univ.erase r, ((y r + y u) / (y r - y u)) ^ 2
        ≤ (2 * (9 * s ^ 2 * Real.exp (2 * s))) * Real.exp (96 * s) := by
          exact mul_le_mul (by linarith [hy_max r]) hprod_final
            (Finset.prod_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 18 * s ^ 2 * Real.exp (98 * s) := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add]
          ring_nf
  have htr_bound : ∑ r : Fin (j + 1), A r r ≤ Real.exp (103 * s) := by
    calc ∑ r : Fin (j + 1), A r r
        ≤ ∑ _r : Fin (j + 1), (18 * s ^ 2 * Real.exp (98 * s)) :=
          Finset.sum_le_sum fun r _ => hArr_bound r
      _ = ((j + 1 : ℕ) : ℝ) * (18 * s ^ 2 * Real.exp (98 * s)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (s ^ 2 + 1) * 18 * s ^ 2 * Real.exp (98 * s) := by
          push_cast; rw [← hs_sq]; ring
      _ ≤ (36 * s ^ 4) * Real.exp (98 * s) := by
          have h1 : s ^ 2 + 1 ≤ 2 * s ^ 2 := by nlinarith
          have h2 : (s ^ 2 + 1) * 18 * s ^ 2 ≤ 36 * s ^ 4 := by
            have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 18 * s ^ 2 by positivity)
            linarith
          gcongr
      _ ≤ (Real.exp s * Real.exp (4 * s)) * Real.exp (98 * s) := by
          gcongr
          · have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            calc (36 : ℝ) ≤ 2 ^ 6 := by norm_num
              _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) h1 6
              _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
              _ ≤ Real.exp s := Real.exp_le_exp.mpr (by linarith)
          · have hs1 : s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
            calc s ^ 4 ≤ (Real.exp s) ^ 4 := pow_le_pow_left₀ (by positivity) hs1 4
              _ = Real.exp (4 * s) := by rw [← Real.exp_nat_mul]; push_cast; rfl
      _ = Real.exp (103 * s) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have htr_pos : 0 < ∑ r : Fin (j + 1), A r r := by
    have : ∀ r : Fin (j + 1), 0 < A r r := by
      intro r
      rw [hArr r]
      refine mul_pos (by linarith [hy_pos r]) (Finset.prod_pos fun u hu => ?_)
      have hne : y r - y u ≠ 0 :=
        sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hu).1.symm (hy_strict.injective h))
      exact sq_pos_of_ne_zero (div_ne_zero (ne_of_gt (add_pos (hy_pos r) (hy_pos u))) hne)
    exact Finset.sum_pos (fun r _ => this r) Finset.univ_nonempty
  have hfinal : Real.exp (-(103 : ℝ) * s) ≤ (∑ r : Fin (j + 1), A r r)⁻¹ := by
    rw [show -(103 : ℝ) * s = -(103 * s) by ring, Real.exp_neg]
    exact inv_anti₀ htr_pos htr_bound
  exact hfinal.trans (hinv_le.trans hinterlace)

end OMA_mo_435581

theorem OMA.solution : type_of% @OMA.S_mo_435581.main := by
  refine ⟨fun x hx _ hsum => OMA_mo_435581.part1 x hx hsum, ?_⟩
  refine ⟨1 / 20, 103, by norm_num, by norm_num, ?_⟩
  exact OMA_mo_435581.part2_lower.and OMA_mo_435581.part2_upper
