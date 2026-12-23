import OMAStatements.S_mo_483846
import Mathlib

open scoped InnerProductSpace
open Set

namespace OMA.P483846

open OMA.S_mo_483846

section gen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem rq_bdd (T : Module.End ℝ E) :
    BddAbove (Set.range fun x : {x : E // x ≠ 0} => ⟪T x, (x : E)⟫_ℝ / ‖(x : E)‖ ^ 2) := by
  refine ⟨‖LinearMap.toContinuousLinearMap T‖, ?_⟩
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  have hx' : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
  dsimp only
  rw [div_le_iff₀ hx']
  calc ⟪T x, x⟫_ℝ ≤ ‖T x‖ * ‖x‖ := real_inner_le_norm _ _
    _ ≤ (‖LinearMap.toContinuousLinearMap T‖ * ‖x‖) * ‖x‖ := by
        gcongr
        exact (LinearMap.toContinuousLinearMap T).le_opNorm x
    _ = _ := by ring

theorem rq_le (T : Module.End ℝ E) (x : E) (hx : x ≠ 0) :
    ⟪T x, x⟫_ℝ / ‖x‖ ^ 2 ≤ largestEigenvalue T :=
  le_ciSup (f := fun x : {x : E // x ≠ 0} => ⟪T x, (x : E)⟫_ℝ / ‖(x : E)‖ ^ 2) (rq_bdd T) ⟨x, hx⟩

theorem key (Q : Module.End ℝ E) (hQ : Q.IsSymmetric) (hspec : spectrum ℝ Q ⊆ Icc 0 1) (k : ℕ)
    (hl : 0 < largestEigenvalue (Q ^ k - Q ^ (k + 1))) (x y : E) :
    ⟪(Q ^ k - Q ^ (k + 1)) x, y⟫_ℝ ≤
      largestEigenvalue (Q ^ k - Q ^ (k + 1)) / 2 * (‖x‖ * ‖y‖ + ⟪x, y⟫_ℝ) := by
  set H := Q ^ k - Q ^ (k + 1) with hHdef
  set l := largestEigenvalue H
  let b := hQ.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  let μ := hQ.eigenvalues (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  have hpow : ∀ m v i, b.repr ((Q ^ m) v) i = μ i ^ m * b.repr v i := by
    intro m
    induction m with
    | zero => intro v i; simp
    | succ m ih =>
      intro v i
      rw [pow_succ', Module.End.mul_apply, hQ.eigenvectorBasis_apply_self_apply, ih]
      simp only [μ, b, RCLike.ofReal_real_eq_id, id]
      ring
  have hH : ∀ v i, b.repr (H v) i = (μ i ^ k - μ i ^ (k + 1)) * b.repr v i := by
    intro v i
    simp only [hHdef, LinearMap.sub_apply, map_sub, PiLp.sub_apply, hpow]
    ring
  have hnn : ∀ i, 0 ≤ μ i ^ k - μ i ^ (k + 1) := by
    intro i
    have hm := hspec ((hQ.hasEigenvalue_eigenvalues rfl i).mem_spectrum)
    have e : μ i ^ k - μ i ^ (k + 1) = μ i ^ k * (1 - μ i) := by ring
    rw [e]
    exact mul_nonneg (pow_nonneg hm.1 k) (sub_nonneg.2 hm.2)
  have hle : ∀ i, μ i ^ k - μ i ^ (k + 1) ≤ l := by
    intro i
    have h1 : ‖b i‖ = 1 := b.orthonormal.1 i
    have h2 : ⟪H (b i), b i⟫_ℝ = μ i ^ k - μ i ^ (k + 1) := by
      rw [real_inner_comm, ← b.repr_apply_apply, hH, b.repr_self]
      simp
    have := rq_le H (b i) (b.orthonormal.ne_zero i)
    rwa [h1, h2, one_pow, div_one] at this
  have hK : ‖H x - (l / 2) • x‖ ≤ l / 2 * ‖x‖ := by
    have h2 : ‖H x - (l / 2) • x‖ ^ 2 ≤ (l / 2 * ‖x‖) ^ 2 := by
      rw [← b.repr.norm_map (H x - _), ← b.repr.norm_map x, EuclideanSpace.norm_sq_eq, mul_pow,
        EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, hH, smul_eq_mul, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs]
      have h3 : (μ i ^ k - μ i ^ (k + 1) - l / 2) ^ 2 ≤ (l / 2) ^ 2 := by
        nlinarith [hle i, hnn i]
      rw [show ((μ i ^ k - μ i ^ (k + 1)) * b.repr x i - l / 2 * b.repr x i) ^ 2 =
        (μ i ^ k - μ i ^ (k + 1) - l / 2) ^ 2 * b.repr x i ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (by linarith) (norm_nonneg _)) two_ne_zero).1 h2
  calc ⟪H x, y⟫_ℝ = ⟪H x - (l / 2) • x, y⟫_ℝ + l / 2 * ⟪x, y⟫_ℝ := by
        rw [inner_sub_left, real_inner_smul_left]; ring
    _ ≤ ‖H x - (l / 2) • x‖ * ‖y‖ + l / 2 * ⟪x, y⟫_ℝ := by
        gcongr; exact real_inner_le_norm _ _
    _ ≤ l / 2 * ‖x‖ * ‖y‖ + l / 2 * ⟪x, y⟫_ℝ := by gcongr
    _ = _ := by ring

end gen

section mat

variable {d : ℕ}

theorem mat_inner (F : Frobenius d) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪(unflatten F).toEuclideanLin v, v⟫_ℝ =
      ⟪F, WithLp.toLp 2 (fun p : Fin d × Fin d => v p.1 * v p.2)⟫_ℝ := by
  simp [Matrix.toLpLin_apply, PiLp.inner_apply, unflatten, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem norm_one_flat : ‖flatten (1 : Matrix (Fin d) (Fin d) ℝ)‖ = Real.sqrt d := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  rw [Fintype.sum_prod_type]
  simp [flatten, Matrix.one_apply]

theorem norm_outer (v : EuclideanSpace ℝ (Fin d)) :
    ‖(WithLp.toLp 2 (fun p : Fin d × Fin d => v p.1 * v p.2) : Frobenius d)‖ = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  have : ∑ p : Fin d × Fin d, ‖(WithLp.toLp 2 (fun p : Fin d × Fin d => v p.1 * v p.2) :
      Frobenius d) p‖ ^ 2 = (∑ i, ‖v i‖ ^ 2) * (∑ i, ‖v i‖ ^ 2) := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    simp [norm_mul, mul_pow]
  rw [this, Real.sqrt_mul_self (by positivity)]

theorem inner_one_outer (v : EuclideanSpace ℝ (Fin d)) :
    ⟪flatten (1 : Matrix (Fin d) (Fin d) ℝ),
      (WithLp.toLp 2 (fun p : Fin d × Fin d => v p.1 * v p.2) : Frobenius d)⟫_ℝ = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [PiLp.inner_apply, flatten, Fintype.sum_prod_type, Matrix.one_apply, sq]

theorem upper (Q : Module.End ℝ (Frobenius d)) (hQ : Q.IsSymmetric)
    (hspec : spectrum ℝ Q ⊆ Icc 0 1) (k : ℕ)
    (hl : 0 < largestEigenvalue (Q ^ k - Q ^ (k + 1))) :
    ratio (Q ^ k - Q ^ (k + 1)) ≤ (1 + Real.sqrt d) / 2 := by
  unfold ratio
  rw [div_le_iff₀ hl]
  unfold largestEigenvalue
  refine Real.iSup_le ?_ (by positivity)
  rintro ⟨v, hv⟩
  have hv2 : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) 2
  dsimp only
  rw [div_le_iff₀ hv2, mat_inner]
  have h := key Q hQ hspec k hl (flatten 1)
    (WithLp.toLp 2 (fun p : Fin d × Fin d => v p.1 * v p.2))
  rw [norm_one_flat, norm_outer, inner_one_outer] at h
  unfold largestEigenvalue at h
  calc _ ≤ _ := h
    _ = _ := by ring

end mat

section rk

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def rk1 (c : ℝ) (U : E) : Module.End ℝ E where
  toFun x := (c * ⟪U, x⟫_ℝ) • U
  map_add' x y := by simp only [inner_add_right, mul_add, add_smul]
  map_smul' r x := by
    simp only [inner_smul_right, smul_smul, RingHom.id_apply]
    ring_nf

theorem rk1_apply (c : ℝ) (U x : E) : rk1 c U x = (c * ⟪U, x⟫_ℝ) • U := rfl

theorem rk1_comp (c c' : ℝ) (U : E) : rk1 c U * rk1 c' U = rk1 (c * ‖U‖ ^ 2 * c') U := by
  ext x
  simp only [Module.End.mul_apply, rk1_apply, inner_smul_right, real_inner_self_eq_norm_sq]
  congr 1
  ring

theorem rk1_pow (c : ℝ) (U : E) (m : ℕ) :
    rk1 c U ^ (m + 1) = rk1 (c * (c * ‖U‖ ^ 2) ^ m) U := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ih, rk1_comp]
    congr 1
    ring

theorem rk1_sub (c c' : ℝ) (U : E) : rk1 c U - rk1 c' U = rk1 (c - c') U := by
  ext x
  simp only [LinearMap.sub_apply, rk1_apply, ← sub_smul]
  congr 1
  ring

theorem rk1_symm (c : ℝ) (U : E) : (rk1 c U).IsSymmetric := by
  intro x y
  simp only [rk1_apply, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm U x]
  ring

theorem rk1_spec (c : ℝ) (U : E) (h0 : 0 ≤ c * ‖U‖ ^ 2) (h1 : c * ‖U‖ ^ 2 ≤ 1) :
    spectrum ℝ (rk1 c U) ⊆ Icc 0 1 := by
  intro μ hμ
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have hxe : rk1 c U x = μ • x := Module.End.mem_eigenspace_iff.mp hx.1
  by_cases hU : ⟪U, x⟫_ℝ = 0
  · rw [rk1_apply, hU, mul_zero, zero_smul] at hxe
    have : μ = 0 := by
      rcases smul_eq_zero.mp hxe.symm with h | h
      · exact h
      · exact absurd h hx.2
    rw [this]
    exact ⟨le_refl _, zero_le_one⟩
  · have h2 := congrArg (fun z => ⟪U, z⟫_ℝ) hxe
    simp only [rk1_apply, inner_smul_right, real_inner_self_eq_norm_sq] at h2
    have : μ = c * ‖U‖ ^ 2 := by
      apply mul_right_cancel₀ hU
      linarith [h2]
    rw [this]
    exact ⟨h0, h1⟩

theorem rk1_lam (β : ℝ) (hβ : 0 ≤ β) (U : E) (hU : U ≠ 0) :
    largestEigenvalue (rk1 β U) = β * ‖U‖ ^ 2 := by
  apply le_antisymm
  · unfold largestEigenvalue
    refine Real.iSup_le ?_ (mul_nonneg hβ (sq_nonneg _))
    rintro ⟨x, hx⟩
    have hx2 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
    dsimp only
    rw [div_le_iff₀ hx2, rk1_apply, real_inner_smul_left]
    have := real_inner_mul_inner_self_le U x
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    nlinarith [mul_le_mul_of_nonneg_left this hβ]
  · have := rq_le (rk1 β U) U hU
    rw [rk1_apply, real_inner_smul_left, real_inner_self_eq_norm_sq] at this
    have hU2 : 0 < ‖U‖ ^ 2 := pow_pos (norm_pos_iff.mpr hU) 2
    rw [show β * ‖U‖ ^ 2 * ‖U‖ ^ 2 / ‖U‖ ^ 2 = β * ‖U‖ ^ 2 by field_simp] at this
    exact this

end rk

section ex

variable {d : ℕ}

theorem inner_flat_diag (w : Fin d → ℝ) (X : Matrix (Fin d) (Fin d) ℝ) :
    ⟪flatten (Matrix.diagonal w), flatten X⟫_ℝ = ∑ a, w a * X a a := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp [flatten, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem rk1_cp (c : ℝ) (hc : 0 ≤ c) (w : Fin d → ℝ) (hw : 0 ≤ w) :
    IsCompletelyPositive (rk1 c (flatten (Matrix.diagonal w))) := by
  intro n A hA
  have e : (Matrix.of fun i j ↦ rk1 c (flatten (Matrix.diagonal w))
      (flatten (Matrix.of fun a b ↦ A (i.1, a) (j.1, b))) (i.2, j.2) :
        Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) =
      Matrix.kronecker (c • ∑ a, w a • A.submatrix (fun i => (i, a)) (fun i => (i, a)))
        (Matrix.diagonal w) := by
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.sum_apply]
    simp only [Matrix.of_apply, rk1_apply, inner_flat_diag, PiLp.smul_apply, smul_eq_mul,
      Matrix.submatrix_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [flatten]
  rw [e]
  exact ((Matrix.posSemidef_sum _ fun a _ => (hA.submatrix _).smul (hw a)).smul hc).kronecker
    (Matrix.PosSemidef.diagonal hw)


theorem exists_part (d k : ℕ) (hd : 0 < d) (hk : 0 < k) :
    ∃ Q : Module.End ℝ (Frobenius d), Admissible Q ∧
      0 < largestEigenvalue (Q ^ k - Q ^ (k + 1)) ∧
      (1 + Real.sqrt d) / 2 = ratio (Q ^ k - Q ^ (k + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  set t := Real.sqrt d with htdef
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have htt : t * t = d := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have htd : t ≤ d := by nlinarith
  let i0 : Fin d := ⟨0, hd⟩
  let w : Fin d → ℝ := fun a => 1 + if a = i0 then t else 0
  have hw : 0 ≤ w := by
    intro a
    simp only [Pi.zero_apply, w]
    split_ifs <;> linarith
  have hwle : ∀ a, w a ≤ 1 + t := by
    intro a
    simp only [w]
    split_ifs <;> linarith
  have hsw : ∑ a, w a = d + t := by
    simp only [w, Finset.sum_add_distrib]
    simp
  have hsw2 : ∑ a, w a * w a = 2 * d + 2 * t := by
    have e : ∀ a, w a * w a = 1 + (if a = i0 then 2 * t + t * t else 0) := by
      intro a
      simp only [w]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun a _ => e a), Finset.sum_add_distrib]
    simp
    linarith
  set U := flatten (Matrix.diagonal w) with hUdef
  have hU2 : ‖U‖ ^ 2 = 2 * d + 2 * t := by
    rw [← real_inner_self_eq_norm_sq, hUdef, inner_flat_diag]
    simpa using hsw2
  have hUne : U ≠ 0 := by
    intro h
    rw [h, norm_zero] at hU2
    nlinarith
  set c : ℝ := 1 / (8 * (d : ℝ) ^ 2) with hcdef
  have hc : 0 < c := by positivity
  have hcd : c * (8 * (d : ℝ) ^ 2) = 1 := by
    rw [hcdef]; field_simp
  set σ := c * ‖U‖ ^ 2 with hσdef
  have hσ0 : 0 < σ := by rw [hσdef, hU2]; positivity
  have hσ1 : σ ≤ 1 / 2 := by
    rw [hσdef, hU2]
    nlinarith
  set β := c * σ ^ m - c * σ ^ (m + 1) with hβdef
  have hβ : 0 < β := by
    have e : β = c * σ ^ m * (1 - σ) := by rw [hβdef]; ring
    rw [e]
    have := pow_pos hσ0 m
    have h1 : 0 < 1 - σ := by linarith
    positivity
  have hH : rk1 c U ^ (m + 1) - rk1 c U ^ (m + 1 + 1) = rk1 β U := by
    rw [rk1_pow, rk1_pow, rk1_sub]
  have hlam : largestEigenvalue (rk1 β U) = β * ‖U‖ ^ 2 := rk1_lam β hβ.le U hUne
  have hlpos : 0 < β * ‖U‖ ^ 2 := by
    have := pow_pos (norm_pos_iff.mpr hUne) 2
    positivity
  have hI : ⟪U, flatten (1 : Matrix (Fin d) (Fin d) ℝ)⟫_ℝ = d + t := by
    rw [hUdef, inner_flat_diag]
    simpa using hsw
  have hsymm := rk1_symm c U
  have hspec := rk1_spec c U hσ0.le (by linarith)
  have hadm : Admissible (rk1 c U) := by
    refine ⟨hsymm, rk1_cp c hc.le w hw, hspec, ?_⟩
    have e : (1 : Matrix (Fin d) (Fin d) ℝ) - unflatten (rk1 c U (flatten 1)) =
        Matrix.diagonal (fun a => 1 - c * (d + t) * w a) := by
      ext a b
      rw [rk1_apply, hI]
      simp only [unflatten, hUdef, flatten, Matrix.sub_apply, Matrix.of_apply, PiLp.smul_apply,
        smul_eq_mul, Matrix.one_apply, Matrix.diagonal_apply]
      split_ifs <;> simp
    rw [e]
    refine Matrix.PosSemidef.diagonal fun a => ?_
    simp only [Pi.zero_apply]
    have h1 := hwle a
    have h2 : c * (d + t) * w a ≤ c * (d + t) * (1 + t) := by
      apply mul_le_mul_of_nonneg_left h1; positivity
    have h3 : (d + t) * (1 + t) ≤ 8 * (d : ℝ) ^ 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 hc.le
    nlinarith
  refine ⟨rk1 c U, hadm, ?_, ?_⟩
  · rw [hH, hlam]; exact hlpos
  · apply le_antisymm
    · unfold ratio
      rw [hH, hlam, le_div_iff₀ hlpos]
      have hA := rq_le (unflatten (rk1 β U (flatten 1))).toEuclideanLin
        (EuclideanSpace.single i0 (1 : ℝ)) (by simp)
      rw [mat_inner] at hA
      have e1 : ‖(EuclideanSpace.single i0 (1 : ℝ))‖ ^ 2 = 1 := by simp
      have e2 : ⟪rk1 β U (flatten 1), (WithLp.toLp 2 (fun p : Fin d × Fin d =>
          (EuclideanSpace.single i0 (1 : ℝ)) p.1 * (EuclideanSpace.single i0 (1 : ℝ)) p.2) :
            Frobenius d)⟫_ℝ = β * (d + t) * (1 + t) := by
        rw [PiLp.inner_apply, Fintype.sum_prod_type]
        simp only [rk1_apply, hI]
        simp [hUdef, flatten, i0, w]
      rw [e1, e2, div_one] at hA
      rw [hU2]
      nlinarith
    · have hpos : 0 < largestEigenvalue (rk1 c U ^ (m + 1) - rk1 c U ^ (m + 1 + 1)) := by
        rw [hH, hlam]; exact hlpos
      exact upper (rk1 c U) hsymm hspec (m + 1) hpos

end ex

end OMA.P483846

theorem OMA.solution : type_of% @OMA.S_mo_483846.main := by
  intro d k hd hk
  obtain ⟨Q, hQ, hpos, hr⟩ := OMA.P483846.exists_part d k hd hk
  refine ⟨⟨Q, hQ, hpos, hr⟩, ?_⟩
  rintro r ⟨Q', hQ', hpos', rfl⟩
  exact OMA.P483846.upper Q' hQ'.1 hQ'.2.2.1 k hpos'
