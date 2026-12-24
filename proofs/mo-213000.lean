import OMAStatements.S_mo_213000
import Mathlib

-- Credit: @pankajarm
-- Proof (classical, no Galois cohomology): for a coset gH in X(R) the Hermitian matrix g^H J g is
-- block diagonal; the number of positive squares of its last block is a locally constant invariant
-- on X(R) taking exactly the values 0, 2, ..., 2m; each fiber is an orbit of SU(J), which is path
-- connected (polar decomposition via the matrix functional calculus, then a Cayley-transform path
-- in the compact part).

namespace OMA.Pf_mo_213000

namespace X277P
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma eig_pos (s : Matrix ι ι ℂ) (hdet : s.det = 1) (i : ι) :
    0 < (isHermitian_conjTranspose_mul_self s).eigenvalues i := by
  have h0 := eigenvalues_conjTranspose_mul_self_nonneg s i
  rcases h0.lt_or_eq with h | h
  · exact h
  · exfalso
    have hd := (isHermitian_conjTranspose_mul_self s).det_eq_prod_eigenvalues
    rw [det_mul, det_conjTranspose, hdet, star_one, one_mul] at hd
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [← h]; simp)] at hd
    exact one_ne_zero hd

lemma prod_eig (s : Matrix ι ι ℂ) (hdet : s.det = 1) :
    ∏ i, (isHermitian_conjTranspose_mul_self s).eigenvalues i = 1 := by
  have hd := (isHermitian_conjTranspose_mul_self s).det_eq_prod_eigenvalues
  rw [det_mul, det_conjTranspose, hdet, star_one, one_mul] at hd
  have h2 : ((∏ i, (isHermitian_conjTranspose_mul_self s).eigenvalues i : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_prod]; exact hd.symm
  exact_mod_cast h2

lemma spec_pos (s : Matrix ι ι ℂ) (hdet : s.det = 1) :
    ∀ x ∈ spectrum ℝ (sᴴ * s), 0 < x := by
  intro x hx
  rw [(isHermitian_conjTranspose_mul_self s).spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact eig_pos s hdet i

noncomputable def Rt (s : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ := cfc (fun x : ℝ => x ^ (-t / 2)) (sᴴ * s)

lemma Rt_eq (s : Matrix ι ι ℂ) (t : ℝ) : Rt s t =
    (isHermitian_conjTranspose_mul_self s).eigenvectorUnitary *
      diagonal (fun i => (((isHermitian_conjTranspose_mul_self s).eigenvalues i ^ (-t / 2) : ℝ) : ℂ)) *
      star ((isHermitian_conjTranspose_mul_self s).eigenvectorUnitary : Matrix ι ι ℂ) := by
  rw [Rt, (isHermitian_conjTranspose_mul_self s).cfc_eq, IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]
  rfl

lemma Rt_cont (s : Matrix ι ι ℂ) (hdet : s.det = 1) : Continuous (Rt s) := by
  have : Rt s = fun t => _ := funext (Rt_eq s)
  rw [this]
  refine (continuous_const.matrix_mul (Continuous.matrix_diagonal ?_)).matrix_mul continuous_const
  refine continuous_pi fun i => Complex.continuous_ofReal.comp ?_
  exact continuous_const.rpow (continuous_id.neg.div_const 2) (fun _ => Or.inl (eig_pos s hdet i).ne')

lemma Rt_det (s : Matrix ι ι ℂ) (hdet : s.det = 1) (t : ℝ) : (Rt s t).det = 1 := by
  rw [Rt_eq, det_mul, det_mul, mul_comm, ← mul_assoc, ← det_mul,
    Unitary.coe_star_mul_self, det_one, one_mul, det_diagonal]
  rw [← Complex.ofReal_prod, Real.finsetProd_rpow _ _ (fun i _ => (eig_pos s hdet i).le),
    prod_eig s hdet, Real.one_rpow, Complex.ofReal_one]

lemma Rt_sa (s : Matrix ι ι ℂ) (t : ℝ) : (Rt s t)ᴴ = Rt s t := by
  have : IsSelfAdjoint (Rt s t) := cfc_predicate _ _
  exact this


lemma rpow_cont (s : Matrix ι ι ℂ) (hdet : s.det = 1) (r : ℝ) :
    ContinuousOn (fun x : ℝ => x ^ r) (spectrum ℝ (sᴴ * s)) := fun x hx =>
  (Real.continuousAt_rpow_const x r (Or.inl (spec_pos s hdet x hx).ne')).continuousWithinAt

lemma inv_cont (s : Matrix ι ι ℂ) (hdet : s.det = 1) :
    ContinuousOn (fun x : ℝ => x⁻¹) (spectrum ℝ (sᴴ * s)) := fun x hx =>
  (continuousAt_inv₀ (spec_pos s hdet x hx).ne').continuousWithinAt

lemma cfc_inv_eq (s J : Matrix ι ι ℂ) (hJJ : J * J = 1) (hs : sᴴ * J * s = J) (hdet : s.det = 1) :
    cfc (fun x : ℝ => x⁻¹) (sᴴ * s) = J * (sᴴ * s) * J := by
  have h1 : s * (J * sᴴ * J) = 1 := by
    rw [mul_eq_one_comm]
    calc J * sᴴ * J * s = J * (sᴴ * J * s) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hs, hJJ]
  have h2 : s * J * sᴴ = J := by
    calc s * J * sᴴ = s * (J * sᴴ * J) * J := by simp only [Matrix.mul_assoc, hJJ, Matrix.mul_one]
      _ = J := by rw [h1, Matrix.one_mul]
  have hQP : J * (sᴴ * s) * J * (sᴴ * s) = 1 := by
    calc J * (sᴴ * s) * J * (sᴴ * s) = J * sᴴ * (s * J * sᴴ) * s := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h2]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc sᴴ, hs, hJJ]
  have hPC : (sᴴ * s) * cfc (fun x : ℝ => x⁻¹) (sᴴ * s) = 1 := by
    have hsa : IsSelfAdjoint (sᴴ * s) := isHermitian_conjTranspose_mul_self s
    have := cfc_mul (fun x : ℝ => x) (fun x : ℝ => x⁻¹) (sᴴ * s) (by fun_prop) (inv_cont s hdet)
    rw [cfc_id' (R := ℝ) (a := sᴴ * s)] at this
    rw [← this, cfc_congr (g := fun _ => (1 : ℝ)), cfc_const_one ℝ (sᴴ * s)]
    intro x hx
    exact mul_inv_cancel₀ (spec_pos s hdet x hx).ne'
  calc cfc (fun x : ℝ => x⁻¹) (sᴴ * s) = (J * (sᴴ * s) * J * (sᴴ * s)) * cfc (fun x : ℝ => x⁻¹) (sᴴ * s) := by
        rw [hQP, Matrix.one_mul]
    _ = J * (sᴴ * s) * J := by rw [Matrix.mul_assoc _ (sᴴ * s), hPC, Matrix.mul_one]


lemma conj_cfc (s J : Matrix ι ι ℂ) (hJh : Jᴴ = J) (hJJ : J * J = 1) (f : ℝ → ℝ)
    (hf : ContinuousOn f (spectrum ℝ (sᴴ * s))) :
    J * cfc f (sᴴ * s) * J = cfc f (J * (sᴴ * s) * J) := by
  have hJu : J ∈ unitary (Matrix ι ι ℂ) := by
    rw [Unitary.mem_iff]
    have : star J = J := hJh
    rw [this]; exact ⟨hJJ, hJJ⟩
  have hstar : star J = J := hJh
  have hsa : IsSelfAdjoint (J * (sᴴ * s) * J) := by
    show (J * (sᴴ * s) * J)ᴴ = _
    simp [Matrix.conjTranspose_mul, hJh, Matrix.mul_assoc]
  have := StarAlgHomClass.map_cfc (Unitary.conjStarAlgAut ℝ (Matrix ι ι ℂ) ⟨J, hJu⟩) f (sᴴ * s) hf
    (by
      show Continuous fun x : Matrix ι ι ℂ => J * x * star J
      fun_prop)
    (isHermitian_conjTranspose_mul_self s)
    (by rw [Unitary.conjStarAlgAut_apply]; simp only [hstar]; exact hsa)
  rw [Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply] at this
  simpa only [hstar] using this

lemma JRJ (s J : Matrix ι ι ℂ) (hJh : Jᴴ = J) (hJJ : J * J = 1) (hs : sᴴ * J * s = J)
    (hdet : s.det = 1) (t : ℝ) :
    J * Rt s t * J = cfc (fun x : ℝ => x ^ (t / 2)) (sᴴ * s) := by
  have hsa : IsSelfAdjoint (sᴴ * s) := isHermitian_conjTranspose_mul_self s
  rw [Rt, conj_cfc s J hJh hJJ _ (rpow_cont s hdet _), ← cfc_inv_eq s J hJJ hs hdet,
    ← cfc_comp' (fun x : ℝ => x ^ (-t / 2)) (fun x : ℝ => x⁻¹) (sᴴ * s) _ (inv_cont s hdet)]
  · apply cfc_congr
    intro x hx
    have hx0 := spec_pos s hdet x hx
    simp only [Function.comp]
    rw [Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le]
    congr 1; ring
  · rintro _ ⟨x, hx, rfl⟩
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (inv_ne_zero (spec_pos s hdet x hx).ne'))).continuousWithinAt

lemma Rp_mul_R (s : Matrix ι ι ℂ) (hdet : s.det = 1) (t : ℝ) :
    cfc (fun x : ℝ => x ^ (t / 2)) (sᴴ * s) * Rt s t = 1 := by
  have hsa : IsSelfAdjoint (sᴴ * s) := isHermitian_conjTranspose_mul_self s
  rw [Rt, ← cfc_mul _ _ (sᴴ * s) (rpow_cont s hdet _) (rpow_cont s hdet _),
    cfc_congr (g := fun _ => (1 : ℝ)), cfc_const_one ℝ (sᴴ * s)]
  intro x hx
  have hx0 := spec_pos s hdet x hx
  simp only
  rw [← Real.rpow_add hx0]
  have : t / 2 + -t / 2 = 0 := by ring
  rw [this, Real.rpow_zero]

lemma path_mem (s J : Matrix ι ι ℂ) (hJh : Jᴴ = J) (hJJ : J * J = 1) (hs : sᴴ * J * s = J)
    (hdet : s.det = 1) (t : ℝ) :
    (s * Rt s t)ᴴ * J * (s * Rt s t) = J ∧ (s * Rt s t).det = 1 := by
  refine ⟨?_, by rw [det_mul, hdet, Rt_det s hdet, one_mul]⟩
  rw [conjTranspose_mul, Rt_sa]
  calc Rt s t * sᴴ * J * (s * Rt s t) = Rt s t * (sᴴ * J * s) * Rt s t := by
        simp only [Matrix.mul_assoc]
    _ = J * (J * Rt s t * J) * Rt s t := by
        rw [hs]; simp only [← Matrix.mul_assoc, hJJ, Matrix.one_mul]
    _ = J := by rw [JRJ s J hJh hJJ hs hdet, Matrix.mul_assoc, Rp_mul_R s hdet, Matrix.mul_one]

lemma Rt_zero (s : Matrix ι ι ℂ) : Rt s 0 = 1 := by
  have hsa : IsSelfAdjoint (sᴴ * s) := isHermitian_conjTranspose_mul_self s
  rw [Rt, cfc_congr (g := fun _ => (1 : ℝ)), cfc_const_one ℝ (sᴴ * s)]
  intro x _
  simp

lemma end_unitary (s : Matrix ι ι ℂ) (hdet : s.det = 1) :
    (s * Rt s 1)ᴴ * (s * Rt s 1) = 1 := by
  rw [conjTranspose_mul, Rt_sa]
  have hsa : IsSelfAdjoint (sᴴ * s) := isHermitian_conjTranspose_mul_self s
  calc Rt s 1 * sᴴ * (s * Rt s 1) = Rt s 1 * (sᴴ * s) * Rt s 1 := by simp only [Matrix.mul_assoc]
    _ = 1 := by
      have e1 : (sᴴ * s) * Rt s 1 = cfc (fun x : ℝ => x * x ^ (-1 / 2 : ℝ)) (sᴴ * s) := by
        rw [Rt, cfc_mul (fun x : ℝ => x) _ (sᴴ * s) (by fun_prop) (rpow_cont s hdet _),
          cfc_id' ℝ (sᴴ * s)]
      rw [Matrix.mul_assoc, e1, Rt, ← cfc_mul (fun x : ℝ => x ^ (-1 / 2 : ℝ))
        (fun x : ℝ => x * x ^ (-1 / 2 : ℝ)) (sᴴ * s) (rpow_cont s hdet _)
        ((continuousOn_id).mul (rpow_cont s hdet _)), cfc_congr (g := fun _ => (1 : ℝ)),
        cfc_const_one ℝ (sᴴ * s)]
      intro x hx
      have hx0 := spec_pos s hdet x hx
      simp only
      rw [mul_comm x, ← Real.rpow_add_one hx0.ne', ← Real.rpow_add hx0]
      norm_num

lemma polar_joined (s J : Matrix ι ι ℂ) (hJh : Jᴴ = J) (hJJ : J * J = 1) (hs : sᴴ * J * s = J)
    (hdet : s.det = 1) :
    JoinedIn {g : Matrix ι ι ℂ | gᴴ * J * g = J ∧ g.det = 1} s (s * Rt s 1) := by
  refine JoinedIn.ofLine (f := fun t => s * Rt s t)
    (continuous_const.matrix_mul (Rt_cont s hdet)).continuousOn
    (by simp only [Rt_zero, Matrix.mul_one]) rfl ?_
  rintro _ ⟨t, -, rfl⟩
  exact path_mem s J hJh hJJ hs hdet t


open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma eval_crev (M : Matrix ι ι ℂ) (c : ℂ) :
    Polynomial.eval c M.charpolyRev = (1 - c • M).det := by
  rw [charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  rcases eq_or_ne i j with hij | hij <;> simp [hij, one_apply] <;> ring

noncomputable def cay (r : ℝ) : ℂ := (1 + r * Complex.I) / (1 - r * Complex.I)

lemma one_sub_ne (r : ℝ) : (1 - r * Complex.I : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

lemma one_add_ne (r : ℝ) : (1 + r * Complex.I : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

lemma cay_star (r : ℝ) : star (cay r) * cay r = 1 := by
  have h1 := one_sub_ne r
  have h2 := one_add_ne r
  have hs1 : star (1 + r * Complex.I : ℂ) = 1 - r * Complex.I := by
    simp [Complex.ext_iff]
  have hs2 : star (1 - r * Complex.I : ℂ) = 1 + r * Complex.I := by
    simp [Complex.ext_iff]
  rw [cay, star_div₀, hs1, hs2]
  field_simp

lemma cay_inj : Function.Injective cay := by
  intro r s h
  rw [cay, cay, div_eq_div_iff (one_sub_ne r) (one_sub_ne s)] at h
  have := congrArg Complex.im h
  simp at this
  linarith

lemma cay_zero : cay 0 = 1 := by simp [cay]

lemma cay_cont : Continuous cay := by
  unfold cay
  refine Continuous.div (by fun_prop) (by fun_prop) (fun r => one_sub_ne r)

lemma exists_good (u : Matrix ι ι ℂ) : ∃ r : ℝ, (1 + cay r • u).det ≠ 0 := by
  set p := (-u).charpolyRev with hp
  have hp0 : p ≠ 0 := by
    intro h
    have := eval_charpolyRev (M := -u)
    rw [← hp, h] at this
    simp at this
  have hfin : (cay ⁻¹' (p.rootSet ℂ)).Finite := by
    exact (Polynomial.rootSet_finite p ℂ).preimage cay_inj.injOn
  obtain ⟨r, hr⟩ := hfin.infinite_compl.nonempty
  refine ⟨r, fun h => hr ?_⟩
  simp only [Set.mem_preimage]
  rw [Polynomial.mem_rootSet, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
    Algebra.algebraMap_self, Polynomial.map_id, eval_crev]
  refine ⟨hp0, ?_⟩
  simpa [smul_neg, sub_neg_eq_add] using h


def Kw (J : Matrix ι ι ℂ) : Set (Matrix ι ι ℂ) := {w | wᴴ * w = 1 ∧ J * w = w * J}

lemma dot_pres (v : Matrix ι ι ℂ) (hv : vᴴ * v = 1) (x : ι → ℂ) :
    star (v *ᵥ x) ⬝ᵥ (v *ᵥ x) = star x ⬝ᵥ x := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hv, one_mulVec]

noncomputable def Am (v : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  (((1 + t : ℝ)) : ℂ) • 1 + (((1 - t : ℝ)) : ℂ) • v
noncomputable def Nm (v : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  (((1 - t : ℝ)) : ℂ) • 1 + (((1 + t : ℝ)) : ℂ) • v

lemma dot_smul (c : ℂ) (x : ι → ℂ) : star (c • x) ⬝ᵥ (c • x) = (star c * c) * (star x ⬝ᵥ x) := by
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

lemma Am_det (v : Matrix ι ι ℂ) (hv : vᴴ * v = 1) (h1 : (1 + v).det ≠ 0) (t : ℝ)
    (ht : 0 ≤ t) : (Am v t).det ≠ 0 := by
  rcases ht.lt_or_eq with ht | ht
  · intro hd
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    rw [Am, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec] at hx
    have e1 : (((1 + t : ℝ)) : ℂ) • x = -((((1 - t : ℝ)) : ℂ) • (v *ᵥ x)) := eq_neg_of_add_eq_zero_left hx
    have e2 := congrArg (fun y => star y ⬝ᵥ y) e1
    simp only [star_neg, neg_dotProduct, dotProduct_neg, neg_neg, dot_smul, dot_pres v hv] at e2
    have e3 : ((star ((1 + t : ℝ) : ℂ) * ((1 + t : ℝ) : ℂ)) - (star ((1 - t : ℝ) : ℂ) * ((1 - t : ℝ) : ℂ)))
        * (star x ⬝ᵥ x) = 0 := by rw [sub_mul, e2, sub_self]
    have e4 : (star ((1 + t : ℝ) : ℂ) * ((1 + t : ℝ) : ℂ)) - (star ((1 - t : ℝ) : ℂ) * ((1 - t : ℝ) : ℂ))
        = ((4 * t : ℝ) : ℂ) := by
      simp only [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    rw [e4] at e3
    rcases mul_eq_zero.1 e3 with h | h
    · have : (4 * t : ℝ) = 0 := by exact_mod_cast h
      linarith
    · exact hx0 (dotProduct_star_self_eq_zero.1 h)
  · subst ht
    simpa [Am] using h1

lemma conjT_real (a : ℝ) (M : Matrix ι ι ℂ) : ((a : ℂ) • M)ᴴ = (a : ℂ) • Mᴴ := by
  rw [conjTranspose_smul]; simp [Complex.star_def]

lemma NhN (v : Matrix ι ι ℂ) (hv : vᴴ * v = 1) (t : ℝ) :
    (Nm v t)ᴴ * Nm v t = (Am v t)ᴴ * Am v t := by
  simp only [Nm, Am, conjTranspose_add, conjT_real, conjTranspose_one, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hv, smul_smul]
  push_cast
  module

lemma inv_comm (A J : Matrix ι ι ℂ) (hA : A.det ≠ 0) (h : J * A = A * J) : J * A⁻¹ = A⁻¹ * J := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  calc J * A⁻¹ = (A⁻¹ * A) * J * A⁻¹ := by rw [nonsing_inv_mul _ hu, Matrix.one_mul]
    _ = A⁻¹ * (J * A) * A⁻¹ := by rw [h]; simp only [Matrix.mul_assoc]
    _ = A⁻¹ * J := by rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]

lemma cayley_joined (J v : Matrix ι ι ℂ) (hv : vᴴ * v = 1) (hJ : J * v = v * J)
    (h1 : (1 + v).det ≠ 0) : JoinedIn (Kw J) 1 v := by
  have hdet : ∀ t ∈ unitInterval, (Am v t).det ≠ 0 := fun t ht => Am_det v hv h1 t ht.1
  refine JoinedIn.ofLine (f := fun t => Nm v t * (Am v t)⁻¹) ?_ ?_ ?_ ?_
  · refine ContinuousOn.mul (by unfold Nm; fun_prop) ?_
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.comp (g := Inv.inv) ?_ (by unfold Am; fun_prop)
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hdet t ht)
  · simp only [Nm, Am]
    norm_num
    rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h1)]
  · simp only [Nm, Am]
    norm_num
    rw [Matrix.inv_eq_left_inv (B := (1 / 2 : ℂ) • (1 : Matrix ι ι ℂ))]
    · rw [Matrix.mul_smul, Matrix.mul_one, smul_smul]; norm_num
    · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]; norm_num
  · rintro _ ⟨t, ht, rfl⟩
    have hu : IsUnit (Am v t).det := isUnit_iff_ne_zero.2 (hdet t ht)
    refine ⟨?_, ?_⟩
    · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Nm v t)ᴴ, NhN v hv,
        Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one, ← conjTranspose_mul,
        mul_nonsing_inv _ hu, conjTranspose_one]
    · have hN : J * Nm v t = Nm v t * J := by
        simp only [Nm, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.one_mul, hJ]
      have hA : J * Am v t = Am v t * J := by
        simp only [Am, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.one_mul, hJ]
      rw [← Matrix.mul_assoc, hN, Matrix.mul_assoc, inv_comm _ _ (hdet t ht) hA, Matrix.mul_assoc]


lemma phase_joined (J u : Matrix ι ι ℂ) (hu : u ∈ Kw J) (r : ℝ) :
    JoinedIn (Kw J) u (cay r • u) := by
  refine JoinedIn.ofLine (f := fun t => cay (t * r) • u) ?_ ?_ ?_ ?_
  · exact ((cay_cont.comp (continuous_id.mul continuous_const)).smul continuous_const).continuousOn
  · simp [cay_zero]
  · simp
  · rintro _ ⟨t, -, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hu.1, smul_smul, cay_star]
      simp
    · rw [Matrix.mul_smul, hu.2, Matrix.smul_mul]

lemma unitary_joined (J u : Matrix ι ι ℂ) (hu : u ∈ Kw J) : JoinedIn (Kw J) u 1 := by
  obtain ⟨r, hr⟩ := exists_good u
  have hv : cay r • u ∈ Kw J := by
    refine ⟨?_, ?_⟩
    · rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hu.1, smul_smul, cay_star]
      simp
    · rw [Matrix.mul_smul, hu.2, Matrix.smul_mul]
  exact (phase_joined J u hu r).trans (cayley_joined J _ hv.1 hv.2 hr).symm

noncomputable def Phi (i0 : ι) (w : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  diagonal (Function.update 1 i0 (w.det)⁻¹) * w

lemma det_ne_of_Kw {J w : Matrix ι ι ℂ} (hw : w ∈ Kw J) : star w.det * w.det = 1 := by
  have := congrArg det hw.1
  rwa [det_mul, det_conjTranspose, det_one] at this

lemma Phi_mem (d : ι → ℂ) (i0 : ι) (w : Matrix ι ι ℂ) (hw : w ∈ Kw (diagonal d)) :
    (Phi i0 w)ᴴ * diagonal d * Phi i0 w = diagonal d ∧ (Phi i0 w).det = 1 := by
  have hs := det_ne_of_Kw hw
  have hne : w.det ≠ 0 := by
    intro h; rw [h, mul_zero] at hs; exact zero_ne_one hs
  refine ⟨?_, ?_⟩
  · have hD : (diagonal (Function.update 1 i0 (w.det)⁻¹))ᴴ * diagonal d *
        diagonal (Function.update 1 i0 (w.det)⁻¹) = diagonal d := by
      rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1
      funext i
      by_cases hi : i = i0
      · subst hi
        simp only [Pi.star_apply, Function.update_self]
        rw [mul_comm, ← mul_assoc, star_inv₀, ← mul_inv, mul_comm w.det, hs, inv_one, one_mul]
      · simp [Function.update_of_ne hi]
    rw [Phi, conjTranspose_mul]
    calc wᴴ * (diagonal (Function.update 1 i0 (w.det)⁻¹))ᴴ * diagonal d *
          (diagonal (Function.update 1 i0 (w.det)⁻¹) * w)
        = wᴴ * ((diagonal (Function.update 1 i0 (w.det)⁻¹))ᴴ * diagonal d *
          diagonal (Function.update 1 i0 (w.det)⁻¹)) * w := by simp only [Matrix.mul_assoc]
      _ = diagonal d := by rw [hD, Matrix.mul_assoc, hw.2, ← Matrix.mul_assoc, hw.1, Matrix.one_mul]
  · rw [Phi, det_mul, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
    simp [hne]

lemma Phi_one_det (i0 : ι) (w : Matrix ι ι ℂ) (h : w.det = 1) : Phi i0 w = w := by
  rw [Phi, h, inv_one, show Function.update (1 : ι → ℂ) i0 1 = 1 from Function.update_eq_self_iff.2 rfl,
    Pi.one_def, diagonal_one, Matrix.one_mul]

lemma Phi_cont (d : ι → ℂ) (i0 : ι) : ContinuousOn (Phi i0) (Kw (diagonal d)) := by
  intro w hw
  have hne : w.det ≠ 0 := by
    have hs := det_ne_of_Kw hw
    intro h; rw [h, mul_zero] at hs; exact zero_ne_one hs
  refine ContinuousAt.continuousWithinAt ?_
  unfold Phi
  refine ContinuousAt.mul ?_ continuousAt_id
  have h1 : ContinuousAt (fun w : Matrix ι ι ℂ => (w.det)⁻¹) w :=
    (continuousAt_inv₀ hne).comp (continuous_id.matrix_det.continuousAt)
  have h2 : ContinuousAt (fun w : Matrix ι ι ℂ => Function.update (1 : ι → ℂ) i0 (w.det)⁻¹) w :=
    continuousAt_const.update i0 h1
  exact (continuous_id.matrix_diagonal).continuousAt.comp h2

lemma SU_joined (d : ι → ℂ) (hd : ∀ i, star (d i) = d i) (hdd : ∀ i, d i * d i = 1) (i0 : ι)
    (s : Matrix ι ι ℂ) (hs : sᴴ * diagonal d * s = diagonal d) (hdet : s.det = 1) :
    JoinedIn {g : Matrix ι ι ℂ | gᴴ * diagonal d * g = diagonal d ∧ g.det = 1} s 1 := by
  have hJh : (diagonal d)ᴴ = diagonal d := by
    rw [diagonal_conjTranspose]; congr 1; funext i; exact hd i
  have hJJ : diagonal d * diagonal d = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact hdd i
  have hp := polar_joined s (diagonal d) hJh hJJ hs hdet
  set u := s * Rt s 1 with hu
  have hu1 : uᴴ * u = 1 := end_unitary s hdet
  have hu2 := path_mem s (diagonal d) hJh hJJ hs hdet 1
  rw [← hu] at hu2
  have hu3 : u * uᴴ = 1 := mul_eq_one_comm.1 hu1
  have hK : u ∈ Kw (diagonal d) := by
    refine ⟨hu1, ?_⟩
    calc diagonal d * u = u * uᴴ * diagonal d * u := by rw [hu3, Matrix.one_mul]
      _ = u * (uᴴ * diagonal d * u) := by simp only [Matrix.mul_assoc]
      _ = u * diagonal d := by rw [hu2.1]
  have h2 := (unitary_joined (diagonal d) u hK).map_continuousOn (Phi_cont d i0)
  rw [Phi_one_det i0 u hu2.2, Phi_one_det i0 1 det_one] at h2
  refine hp.trans (h2.mono ?_)
  rintro _ ⟨w, hw, rfl⟩
  exact Phi_mem d i0 w hw

end X277P

namespace X277S
open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def quad (M : Matrix ι ι ℂ) (x : ι → ℂ) : ℂ := star x ⬝ᵥ (M *ᵥ x)

def PosOn (M : Matrix ι ι ℂ) (κ : Type*) [Fintype κ] : Prop :=
  ∃ A : Matrix ι κ ℂ, ∀ v : κ → ℂ, v ≠ 0 → 0 < (quad M (A *ᵥ v)).re

open Classical in
noncomputable def pos (M : Matrix ι ι ℂ) : ℕ :=
  Nat.findGreatest (fun k => PosOn M (Fin k)) (Fintype.card ι)

lemma quad_conj (M b : Matrix ι ι ℂ) (x : ι → ℂ) : quad (bᴴ * M * b) x = quad M (b *ᵥ x) := by
  rw [quad, quad, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]

lemma quad_neg (M : Matrix ι ι ℂ) (x : ι → ℂ) : quad (-M) x = -quad M x := by
  simp [quad, neg_mulVec]

lemma quad_smul (M : Matrix ι ι ℂ) (c : ℂ) (x : ι → ℂ) :
    quad M (c • x) = (star c * c) * quad M x := by
  rw [quad, quad, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]; ring

lemma PosOn.inj {M : Matrix ι ι ℂ} {κ : Type*} [Fintype κ] {A : Matrix ι κ ℂ}
    (hA : ∀ v : κ → ℂ, v ≠ 0 → 0 < (quad M (A *ᵥ v)).re) : Function.Injective (A *ᵥ ·) := by
  intro v w h
  by_contra hne
  have := hA (v - w) (sub_ne_zero.2 hne)
  simp only at h
  rw [mulVec_sub, h, sub_self, quad] at this
  simp at this

lemma PosOn.card_le {M : Matrix ι ι ℂ} {κ : Type*} [Fintype κ] (h : PosOn M κ) :
    Fintype.card κ ≤ Fintype.card ι := by
  obtain ⟨A, hA⟩ := h
  have hinj : Function.Injective (Matrix.mulVecLin A) := PosOn.inj hA
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using this

lemma PosOn_zero (M : Matrix ι ι ℂ) : PosOn M (Fin 0) :=
  ⟨0, fun v hv => absurd (Subsingleton.elim v 0) hv⟩

lemma pos_spec (M : Matrix ι ι ℂ) : PosOn M (Fin (pos M)) := by
  classical
  have := @Nat.findGreatest_spec 0 (fun k => PosOn M (Fin k)) _ (Fintype.card ι) (Nat.zero_le _)
    (PosOn_zero M)
  unfold pos
  convert this

lemma le_pos {M : Matrix ι ι ℂ} {k : ℕ} (h : PosOn M (Fin k)) : k ≤ pos M := by
  classical
  have hk : k ≤ Fintype.card ι := by simpa using h.card_le
  unfold pos
  convert @Nat.le_findGreatest k (fun k => PosOn M (Fin k)) _ _ hk h

lemma pos_le (M : Matrix ι ι ℂ) : pos M ≤ Fintype.card ι := by
  classical
  unfold pos
  convert Nat.findGreatest_le (P := fun k => PosOn M (Fin k)) (Fintype.card ι)

lemma PosOn.reindex {M : Matrix ι ι ℂ} {κ κ' : Type*} [Fintype κ] [Fintype κ'] (e : κ ≃ κ')
    (h : PosOn M κ) : PosOn M κ' := by
  obtain ⟨A, hA⟩ := h
  refine ⟨A.submatrix id e.symm, fun v hv => ?_⟩
  have : A.submatrix id e.symm *ᵥ v = A *ᵥ (v ∘ e) := by
    ext i
    simp only [mulVec, dotProduct, submatrix_apply, id, Function.comp_apply]
    rw [← Equiv.sum_comp e]; simp
  rw [this]
  apply hA
  intro h0
  apply hv
  ext j
  have := congrFun h0 (e.symm j)
  simpa using this

lemma PosOn.conj {M : Matrix ι ι ℂ} {κ : Type*} [Fintype κ] (h : PosOn M κ) (b : Matrix ι ι ℂ)
    (hb : IsUnit b.det) : PosOn (bᴴ * M * b) κ := by
  obtain ⟨A, hA⟩ := h
  refine ⟨b⁻¹ * A, fun v hv => ?_⟩
  rw [quad_conj, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hb, Matrix.one_mul]
  exact hA v hv

lemma pos_conj (M b : Matrix ι ι ℂ) (hb : IsUnit b.det) : pos (bᴴ * M * b) = pos M := by
  apply le_antisymm
  · have h := (pos_spec (bᴴ * M * b)).conj b⁻¹ (by rw [det_nonsing_inv]; exact hb.ringInverse)
    have e : (b⁻¹)ᴴ * (bᴴ * M * b) * b⁻¹ = M := by
      rw [conjTranspose_nonsing_inv]
      calc (bᴴ)⁻¹ * (bᴴ * M * b) * b⁻¹ = ((bᴴ)⁻¹ * bᴴ) * M * (b * b⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = M := by
          rw [nonsing_inv_mul _ (by rw [det_conjTranspose]; exact hb.star), mul_nonsing_inv _ hb,
            Matrix.one_mul, Matrix.mul_one]
    rw [e] at h
    exact le_pos h
  · exact le_pos ((pos_spec M).conj b hb)


lemma quad_cont {κ : Type*} [Fintype κ] (A : Matrix ι κ ℂ) :
    Continuous fun p : Matrix ι ι ℂ × (κ → ℂ) => (quad p.1 (A *ᵥ p.2)).re := by
  unfold quad
  refine Complex.continuous_re.comp ?_
  refine Continuous.dotProduct ?_ ?_
  · exact (continuous_const.matrix_mulVec continuous_snd).star
  · exact continuous_fst.matrix_mulVec (continuous_const.matrix_mulVec continuous_snd)

lemma PosOn.eventually {M : Matrix ι ι ℂ} {κ : Type*} [Fintype κ] (h : PosOn M κ) :
    ∀ᶠ M' in nhds M, PosOn M' κ := by
  obtain ⟨A, hA⟩ := h
  have hK : IsCompact (Metric.sphere (0 : κ → ℂ) 1) := isCompact_sphere 0 1
  have key : ∀ᶠ M' in nhds M, ∀ v ∈ Metric.sphere (0 : κ → ℂ) 1, 0 < (quad M' (A *ᵥ v)).re := by
    apply hK.eventually_forall_of_forall_eventually
    intro v hv
    have hv0 : v ≠ 0 := by
      intro h0; rw [h0] at hv; simp at hv
    exact ((quad_cont A).tendsto (M, v)).eventually (lt_mem_nhds (hA v hv0))
  filter_upwards [key] with M' hM'
  refine ⟨A, fun v hv => ?_⟩
  have hr : 0 < ‖v‖ := norm_pos_iff.2 hv
  set w : κ → ℂ := ((‖v‖⁻¹ : ℝ) : ℂ) • v with hw
  have hw1 : w ∈ Metric.sphere (0 : κ → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, hw, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hr), inv_mul_cancel₀ hr.ne']
  have hvw : v = ((‖v‖ : ℝ) : ℂ) • w := by
    rw [hw, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_smul]
  rw [hvw, mulVec_smul, quad_smul]
  have h2 := hM' w hw1
  have : star ((‖v‖ : ℝ) : ℂ) * ((‖v‖ : ℝ) : ℂ) = ((‖v‖ * ‖v‖ : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  rw [this, Complex.re_ofReal_mul]
  exact mul_pos (mul_pos hr hr) h2

lemma sum_le {M : Matrix ι ι ℂ} {κ1 κ2 : Type*} [Fintype κ1] [Fintype κ2] (h1 : PosOn M κ1)
    (h2 : PosOn (-M) κ2) : Fintype.card κ1 + Fintype.card κ2 ≤ Fintype.card ι := by
  obtain ⟨A, hA⟩ := h1
  obtain ⟨B, hB⟩ := h2
  set V1 := LinearMap.range (Matrix.mulVecLin A)
  set V2 := LinearMap.range (Matrix.mulVecLin B)
  have e1 : Module.finrank ℂ V1 = Fintype.card κ1 := by
    rw [LinearMap.finrank_range_of_inj (PosOn.inj hA)]; simp
  have e2 : Module.finrank ℂ V2 = Fintype.card κ2 := by
    rw [LinearMap.finrank_range_of_inj (PosOn.inj hB)]; simp
  have hbot : V1 ⊓ V2 = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨v, rfl⟩, ⟨w, hw⟩⟩
    simp only [Matrix.mulVecLin_apply] at hw ⊢
    rw [Submodule.mem_bot]
    by_contra hx
    have hv : v ≠ 0 := by rintro rfl; simp at hx
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw; exact hx hw.symm
    have p1 := hA v hv
    have p2 := hB w hw0
    rw [hw, quad_neg, Complex.neg_re] at p2
    linarith
  have := Submodule.finrank_sup_add_finrank_inf_eq V1 V2
  rw [hbot, finrank_bot, add_zero, e1, e2] at this
  rw [← this]
  have := Submodule.finrank_le (V1 ⊔ V2)
  simpa using this


lemma quad_diag_re (d : ι → ℝ) (x : ι → ℂ) :
    (quad (diagonal fun i => (d i : ℂ)) x).re = ∑ i, d i * Complex.normSq (x i) := by
  rw [quad, dotProduct, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_diagonal, Pi.star_apply]
  rw [show star (x i) * ((d i : ℂ) * x i) = (d i : ℂ) * (star (x i) * x i) by ring]
  rw [Complex.re_ofReal_mul, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

noncomputable def Esub (P : ι → Prop) : Matrix ι {i // P i} ℂ := Matrix.of fun i j => if i = j.1 then 1 else 0

lemma Esub_mulVec (P : ι → Prop) [DecidablePred P] (v : {i // P i} → ℂ) (i : ι) :
    (Esub P *ᵥ v) i = if h : P i then v ⟨i, h⟩ else 0 := by
  rw [mulVec, dotProduct]
  simp only [Esub, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro hib; apply hb; exact Subtype.ext hib.symm
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    intro hib; exact h (hib ▸ b.2)

lemma diag_PosOn (d : ι → ℝ) : PosOn (diagonal fun i => (d i : ℂ)) {i // 0 < d i} := by
  classical
  refine ⟨Esub _, fun v hv => ?_⟩
  rw [quad_diag_re]
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  apply Finset.sum_pos'
  · intro i _
    rw [Esub_mulVec]
    split_ifs with h
    · exact mul_nonneg h.le (Complex.normSq_nonneg _)
    · simp
  · refine ⟨j.1, Finset.mem_univ _, ?_⟩
    rw [Esub_mulVec, dif_pos j.2]
    exact mul_pos j.2 (Complex.normSq_pos.2 hj)

lemma pos_diag (d : ι → ℝ) (hd : ∀ i, d i ≠ 0) :
    pos (diagonal fun i => (d i : ℂ)) = Fintype.card {i // 0 < d i} := by
  classical
  have h1 := le_pos ((diag_PosOn d).reindex (Fintype.equivFin _))
  have hneg : -(diagonal fun i => (d i : ℂ)) = diagonal fun i => ((-d i : ℝ) : ℂ) := by
    ext i j; by_cases h : i = j <;> simp [diagonal_apply, h]
  have h2 : PosOn (-(diagonal fun i => (d i : ℂ))) {i // ¬ 0 < d i} := by
    rw [hneg]
    refine (diag_PosOn (fun i => -d i)).reindex (Equiv.subtypeEquivRight fun i => ?_)
    constructor
    · intro h; linarith
    · intro h; push Not at h; exact neg_pos.2 (lt_of_le_of_ne h (hd i))
  have h3 := sum_le (pos_spec (diagonal fun i => (d i : ℂ))) h2
  have h4 := Fintype.card_subtype_compl (fun i => 0 < d i)
  simp only [Fintype.card_fin] at h3
  have h5 : Fintype.card {i // 0 < d i} ≤ Fintype.card ι := Fintype.card_subtype_le _
  omega


lemma herm_diag {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * M * hM.eigenvectorUnitary =
      diagonal fun i => (hM.eigenvalues i : ℂ) := by
  have := hM.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply] at this
  simp only [Function.comp_def, Unitary.coe_star, star_star] at this
  exact this

lemma U_unit {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    IsUnit (hM.eigenvectorUnitary : Matrix ι ι ℂ).det := by
  have h := congrArg det (Unitary.coe_star_mul_self hM.eigenvectorUnitary)
  rw [det_mul, det_one] at h
  exact IsUnit.of_mul_eq_one_right _ h

lemma eig_ne {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (hdet : M.det ≠ 0) (i : ι) :
    hM.eigenvalues i ≠ 0 := by
  intro h
  apply hdet
  rw [hM.det_eq_prod_eigenvalues]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h])

lemma pos_herm {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (hdet : M.det ≠ 0) :
    pos M = Fintype.card {i // 0 < hM.eigenvalues i} := by
  rw [← pos_conj M _ (U_unit hM), herm_diag hM]
  exact pos_diag _ (eig_ne hM hdet)

lemma pos_neg_herm {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (hdet : M.det ≠ 0) :
    pos (-M) = Fintype.card {i // hM.eigenvalues i < 0} := by
  rw [← pos_conj (-M) _ (U_unit hM)]
  have : (hM.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * (-M) * hM.eigenvectorUnitary =
      diagonal fun i => ((-hM.eigenvalues i : ℝ) : ℂ) := by
    rw [Matrix.mul_neg, Matrix.neg_mul, herm_diag hM]
    ext i j; by_cases h : i = j <;> simp [diagonal_apply, h]
  rw [this, pos_diag _ (fun i => neg_ne_zero.2 (eig_ne hM hdet i))]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => neg_pos)

lemma pos_add_neg {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (hdet : M.det ≠ 0) :
    pos M + pos (-M) = Fintype.card ι := by
  rw [pos_herm hM hdet, pos_neg_herm hM hdet]
  have h := Fintype.card_subtype_compl (fun i => 0 < hM.eigenvalues i)
  have e : Fintype.card {i // ¬ 0 < hM.eigenvalues i} = Fintype.card {i // hM.eigenvalues i < 0} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun i => by
      constructor
      · intro hi; push Not at hi; exact lt_of_le_of_ne hi (eig_ne hM hdet i)
      · intro hi; push Not; exact hi.le)
  have h5 : Fintype.card {i // 0 < hM.eigenvalues i} ≤ Fintype.card ι := Fintype.card_subtype_le _
  omega

lemma prod_sign (l : ι → ℝ) (hl : ∀ i, l i ≠ 0) :
    ∏ i, l i = (-1) ^ Fintype.card {i // l i < 0} * ∏ i, |l i| := by
  classical
  have : ∀ i, l i = (if l i < 0 then -1 else 1) * |l i| := by
    intro i
    split_ifs with h
    · rw [abs_of_neg h]; ring
    · push Not at h; rw [abs_of_nonneg h, one_mul]
  conv_lhs => rw [Finset.prod_congr rfl (fun i _ => this i)]
  rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    Fintype.card_subtype]

lemma even_neg {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (hdet : M.det = 1) : Even (pos (-M)) := by
  have hd0 : M.det ≠ 0 := by rw [hdet]; exact one_ne_zero
  rw [pos_neg_herm hM hd0]
  have hp : ∏ i, hM.eigenvalues i = 1 := by
    have := hM.det_eq_prod_eigenvalues
    rw [hdet] at this
    have h2 : ((∏ i, hM.eigenvalues i : ℝ) : ℂ) = 1 := by rw [Complex.ofReal_prod]; exact this.symm
    exact_mod_cast h2
  rw [prod_sign _ (eig_ne hM hd0)] at hp
  have habs : 0 < ∏ i, |hM.eigenvalues i| :=
    Finset.prod_pos fun i _ => abs_pos.2 (eig_ne hM hd0 i)
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at hp
  linarith


lemma submatrix_conj_diag (c d : ι → ℂ) (σ : ι ≃ ι) :
    ((diagonal c).submatrix id σ)ᴴ * diagonal d * (diagonal c).submatrix id σ =
      diagonal fun j => star (c (σ j)) * d (σ j) * c (σ j) := by
  ext j k
  simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id, diagonal_apply]
  simp only [apply_ite star, star_zero, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h : j = k
  · subst h; simp
  · have : σ k ≠ σ j := fun h' => h (σ.injective h').symm
    simp [h, this]

lemma normal_form {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (hdet : M.det ≠ 0) (e : ι → ℝ)
    (he : ∀ i, e i = 1 ∨ e i = -1) (hc : Fintype.card {i // 0 < e i} = pos M) :
    ∃ b : Matrix ι ι ℂ, bᴴ * M * b = diagonal fun i => (e i : ℂ) := by
  classical
  have c1 : Fintype.card {i // 0 < e i} = Fintype.card {i // 0 < hM.eigenvalues i} :=
    hc.trans (pos_herm hM hdet)
  have c2 : Fintype.card {i // ¬ 0 < e i} = Fintype.card {i // ¬ 0 < hM.eigenvalues i} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, c1]
  set σ : ι ≃ ι := Equiv.subtypeCongr (Fintype.equivOfCardEq c1) (Fintype.equivOfCardEq c2) with hσdef
  have hσ : ∀ j, (0 < hM.eigenvalues (σ j) ↔ 0 < e j) := by
    intro j
    by_cases h : 0 < e j
    · have : σ j = (Fintype.equivOfCardEq c1 ⟨j, h⟩ : ι) := by
        rw [hσdef, Equiv.subtypeCongr, Equiv.trans_apply, Equiv.trans_apply,
          Equiv.sumCompl_symm_apply_of_pos (p := fun x => 0 < e x) h]; rfl
      rw [this]; exact ⟨fun _ => h, fun _ => (Fintype.equivOfCardEq c1 ⟨j, h⟩).2⟩
    · have : σ j = (Fintype.equivOfCardEq c2 ⟨j, h⟩ : ι) := by
        rw [hσdef, Equiv.subtypeCongr, Equiv.trans_apply, Equiv.trans_apply,
          Equiv.sumCompl_symm_apply_of_neg (p := fun x => 0 < e x) h]; rfl
      rw [this]; exact ⟨fun h' => absurd h' (Fintype.equivOfCardEq c2 ⟨j, h⟩).2, fun h' => absurd h' h⟩
  set c : ι → ℂ := fun i => (((Real.sqrt |hM.eigenvalues i|)⁻¹ : ℝ) : ℂ)
  refine ⟨(hM.eigenvectorUnitary : Matrix ι ι ℂ) * (diagonal c).submatrix id σ, ?_⟩
  rw [conjTranspose_mul]
  calc ((diagonal c).submatrix id σ)ᴴ * (↑hM.eigenvectorUnitary)ᴴ * M *
        (↑hM.eigenvectorUnitary * (diagonal c).submatrix id σ)
      = ((diagonal c).submatrix id σ)ᴴ * ((↑hM.eigenvectorUnitary)ᴴ * M * ↑hM.eigenvectorUnitary) *
        (diagonal c).submatrix id σ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [herm_diag hM, submatrix_conj_diag]
      congr 1
      funext j
      have hne := eig_ne hM hdet (σ j)
      have habs : 0 < |hM.eigenvalues (σ j)| := abs_pos.2 hne
      have hsq : Real.sqrt |hM.eigenvalues (σ j)| ^ 2 = |hM.eigenvalues (σ j)| :=
        Real.sq_sqrt habs.le
      have hs0 : Real.sqrt |hM.eigenvalues (σ j)| ≠ 0 := (Real.sqrt_pos.2 habs).ne'
      simp only [c, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      rcases he j with h1 | h1
      · have hp : 0 < hM.eigenvalues (σ j) := (hσ j).2 (by rw [h1]; norm_num)
        rw [h1, abs_of_pos hp] at *
        field_simp
        rw [hsq]
      · have hn : hM.eigenvalues (σ j) < 0 := by
          rcases lt_or_gt_of_ne hne with h | h
          · exact h
          · exfalso; have := (hσ j).1 h; rw [h1] at this; norm_num at this
        rw [h1, abs_of_neg hn] at *
        field_simp
        rw [hsq]; ring

lemma det_adjust (M : Matrix ι ι ℂ) (e : ι → ℂ) (b : Matrix ι ι ℂ)
    (hb : bᴴ * M * b = diagonal e) (hdet : M.det = (diagonal e).det) (hne : M.det ≠ 0) :
    ∃ b' : Matrix ι ι ℂ, b'.det = 1 ∧ b'ᴴ * M * b' = diagonal e := by
  have hs : star b.det * b.det = 1 := by
    have := congrArg det hb
    rw [det_mul, det_mul, det_conjTranspose, ← hdet] at this
    have h2 : (star b.det * b.det - 1) * M.det = 0 := by linear_combination this
    rcases mul_eq_zero.1 h2 with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hne
  have hb0 : b.det ≠ 0 := by intro h; rw [h, mul_zero] at hs; exact zero_ne_one hs
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
  · refine ⟨1, by simp, ?_⟩
    ext i; exact isEmptyElim i
  refine ⟨b * diagonal (Function.update 1 i0 (b.det)⁻¹), ?_, ?_⟩
  · rw [det_mul, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
    simp [hb0]
  · rw [conjTranspose_mul]
    calc (diagonal (Function.update 1 i0 b.det⁻¹))ᴴ * bᴴ * M * (b * diagonal (Function.update 1 i0 b.det⁻¹))
        = (diagonal (Function.update 1 i0 b.det⁻¹))ᴴ * (bᴴ * M * b) * diagonal (Function.update 1 i0 b.det⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal e := by
        rw [hb, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
        congr 1
        funext i
        by_cases hi : i = i0
        · subst hi
          simp only [Pi.star_apply, Function.update_self]
          have h3 : star (b.det)⁻¹ * (b.det)⁻¹ = 1 := by rw [star_inv₀, ← mul_inv, hs, inv_one]
          calc star b.det⁻¹ * e i * b.det⁻¹ = (star b.det⁻¹ * b.det⁻¹) * e i := by ring
            _ = e i := by rw [h3, one_mul]
        · simp [Function.update_of_ne hi]


lemma quad_block {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (A : Matrix V V ℂ) (B : Matrix W W ℂ) (x : V → ℂ) (y : W → ℂ) :
    quad (fromBlocks A 0 0 B) (Sum.elim x y) = quad A x + quad B y := by
  rw [quad, quad, quad, fromBlocks_mulVec]
  have : star (Sum.elim x y) = Sum.elim (star x) (star y) := by ext (i | i) <;> rfl
  simp [this, sumElim_dotProduct_sumElim]

lemma quad_re_nonneg {M : Matrix ι ι ℂ} {κ : Type*} [Fintype κ] {A : Matrix ι κ ℂ}
    (hA : ∀ v : κ → ℂ, v ≠ 0 → 0 < (quad M (A *ᵥ v)).re) (v : κ → ℂ) :
    0 ≤ (quad M (A *ᵥ v)).re := by
  by_cases hv : v = 0
  · subst hv; simp [quad]
  · exact (hA v hv).le

lemma PosOn.block {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {κ1 κ2 : Type*} [Fintype κ1] [Fintype κ2] {A : Matrix V V ℂ} {B : Matrix W W ℂ}
    (h1 : PosOn A κ1) (h2 : PosOn B κ2) : PosOn (fromBlocks A 0 0 B) (κ1 ⊕ κ2) := by
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨B1, hB1⟩ := h2
  refine ⟨fromBlocks A1 0 0 B1, fun v hv => ?_⟩
  have e : fromBlocks A1 0 0 B1 *ᵥ v = Sum.elim (A1 *ᵥ (v ∘ Sum.inl)) (B1 *ᵥ (v ∘ Sum.inr)) := by
    rw [← Sum.elim_comp_inl_inr v, fromBlocks_mulVec]
    simp
  rw [e, quad_block, Complex.add_re]
  by_cases hl : v ∘ Sum.inl = 0
  · have hr : v ∘ Sum.inr ≠ 0 := by
      intro hr; apply hv; ext (i | i)
      · exact congrFun hl i
      · exact congrFun hr i
    exact add_pos_of_nonneg_of_pos (quad_re_nonneg hA1 _) (hB1 _ hr)
  · exact add_pos_of_pos_of_nonneg (hA1 _ hl) (quad_re_nonneg hB1 _)

lemma pos_block {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {A : Matrix V V ℂ} {B : Matrix W W ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAd : A.det ≠ 0) (hBd : B.det ≠ 0) : pos (fromBlocks A 0 0 B) = pos A + pos B := by
  have p1 := le_pos (((pos_spec A).block (pos_spec B)).reindex finSumFinEquiv)
  have hneg : -fromBlocks A 0 0 B = fromBlocks (-A) 0 0 (-B) := by
    rw [fromBlocks_neg]; simp
  have p2 := le_pos (((pos_spec (-A)).block (pos_spec (-B))).reindex finSumFinEquiv)
  rw [← hneg] at p2
  have s := sum_le (pos_spec (fromBlocks A 0 0 B)) (pos_spec (-fromBlocks A 0 0 B))
  simp only [Fintype.card_fin, Fintype.card_sum] at s
  have a1 := pos_add_neg hA hAd
  have a2 := pos_add_neg hB hBd
  omega

end X277S

namespace X277M
open Matrix OMA.S_mo_213000

abbrev Idx (m : ℕ) : Type := Coord m
abbrev GC (m : ℕ) : Type := GrpC m
abbrev J (m : ℕ) : Matrix (Idx m) (Idx m) ℂ := form m
abbrev HC (m : ℕ) : Subgroup (GC m) := blockSubgroup m
abbrev XR (m : ℕ) : Set (GC m ⧸ HC m) := realLocus m
abbrev sigma (m : ℕ) (g : GC m) : GC m := cconj m g
abbrev blockDiag (m : ℕ) := blockEmb m

abbrev Mt (m : ℕ) := Matrix (Idx m) (Idx m) ℂ

def jd (m : ℕ) : Idx m → ℂ := Sum.elim (Sum.elim (fun _ => 1) (fun _ => -1)) (fun _ => -1)

lemma J_eq (m : ℕ) : J m = diagonal (jd m) := by
  ext i j
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
    simp [J, form, jd, diagonal_apply, one_apply] <;> split_ifs <;> simp

lemma sigma_coe {m : ℕ} (g : GC m) :
    ((sigma m g : GC m) : Mt m) = J m * ((g : Mt m)ᴴ)⁻¹ * J m := by
  have h : (((adjoint m g)⁻¹ : GC m) : Mt m) = ((g : Mt m)ᴴ)⁻¹ := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.inv_def]
    simp [adjoint, det_conjTranspose]
  show ((formSL m * (adjoint m g)⁻¹ * formSL m : GC m) : Mt m) = _
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, h]
  rfl

lemma jd_star (m : ℕ) (i : Idx m) : star (jd m i) = jd m i := by
  rcases i with (i | i) | i <;> simp [jd]

lemma jd_sq (m : ℕ) (i : Idx m) : jd m i * jd m i = 1 := by
  rcases i with (i | i) | i <;> simp [jd]

lemma J_h (m : ℕ) : (J m)ᴴ = J m := by
  rw [J_eq, diagonal_conjTranspose]; congr 1; funext i; exact jd_star m i

lemma J_sq (m : ℕ) : J m * J m = 1 := by
  rw [J_eq, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact jd_sq m i

lemma J_blocks (m : ℕ) : J m = fromBlocks (diagonal (Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1))) 0 0
    (diagonal fun _ => (-1 : ℂ)) := by
  rw [J_eq, fromBlocks_diagonal]; rfl

noncomputable def Mg {m : ℕ} (g : GC m) : Mt m := (g : Mt m)ᴴ * J m * g

noncomputable def MW {m : ℕ} (g : GC m) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := (Mg g).toBlocks₂₂

noncomputable def MV {m : ℕ} (g : GC m) : Matrix (Fin (2 * m) ⊕ Fin (2 * m)) (Fin (2 * m) ⊕ Fin (2 * m)) ℂ :=
  (Mg g).toBlocks₁₁

noncomputable def F {m : ℕ} (g : GC m) : ℕ := X277S.pos (MW g)

lemma Mg_mul {m : ℕ} (g h : GC m) : Mg (g * h) = (h : Mt m)ᴴ * Mg g * h := by
  simp only [Mg, Matrix.SpecialLinearGroup.coe_mul, conjTranspose_mul, Matrix.mul_assoc]

lemma Mg_herm {m : ℕ} (g : GC m) : (Mg g).IsHermitian := by
  show (Mg g)ᴴ = Mg g
  simp only [Mg, conjTranspose_mul, conjTranspose_conjTranspose, J_h, Matrix.mul_assoc]

lemma blockDiag_coe {m : ℕ} (a : SpecialLinearGroup (Fin (2 * m) ⊕ Fin (2 * m)) ℂ)
    (b : SpecialLinearGroup (Fin (2 * m)) ℂ) :
    ((blockDiag m (a, b) : GC m) : Mt m) = fromBlocks (a : Matrix _ _ ℂ) 0 0 (b : Matrix _ _ ℂ) := rfl

lemma conj_block {V W : Type*} [Fintype V] [Fintype W] (X : Matrix (V ⊕ W) (V ⊕ W) ℂ)
    (a : Matrix V V ℂ) (b : Matrix W W ℂ) :
    (fromBlocks a 0 0 b)ᴴ * X * fromBlocks a 0 0 b =
      fromBlocks (aᴴ * X.toBlocks₁₁ * a) (aᴴ * X.toBlocks₁₂ * b) (bᴴ * X.toBlocks₂₁ * a)
        (bᴴ * X.toBlocks₂₂ * b) := by
  conv_lhs => rw [← fromBlocks_toBlocks X]
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
  simp

lemma F_mul {m : ℕ} (g h : GC m) (hh : h ∈ HC m) : F (g * h) = F g := by
  obtain ⟨⟨a, b⟩, rfl⟩ := hh
  rw [F, F, MW, MW, Mg_mul, blockDiag_coe, conj_block, toBlocks_fromBlocks₂₂]
  apply X277S.pos_conj
  rw [Matrix.SpecialLinearGroup.det_coe]; exact isUnit_one

lemma F_coset {m : ℕ} (g g' : GC m) (h : (g : GC m ⧸ HC m) = g') : F g = F g' := by
  rw [QuotientGroup.eq] at h
  have : g' = g * (g⁻¹ * g') := by group
  rw [this, F_mul _ _ h]

noncomputable def kap {m : ℕ} (x : XR m) : ℕ := F (Quotient.out x.1)

lemma kap_eq {m : ℕ} (x : XR m) (g : GC m) (hg : x.1 = (g : GC m ⧸ HC m)) : kap x = F g := by
  apply F_coset
  rw [← hg]
  exact QuotientGroup.out_eq' x.1

lemma det_neg_one_fin (m : ℕ) : (diagonal fun _ : Fin (2 * m) => (-1 : ℂ)).det = 1 := by
  rw [det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]; simp

lemma det_JV (m : ℕ) : (diagonal (Sum.elim (fun _ : Fin (2 * m) => (1 : ℂ)) (fun _ : Fin (2 * m) => (-1 : ℂ)))).det = 1 := by
  rw [det_diagonal, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, one_mul]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]; simp

lemma cond_blocks {m : ℕ} (g : GC m) (hg : g⁻¹ * sigma m g ∈ HC m) :
    Mg g = fromBlocks (MV g) 0 0 (MW g) ∧ (MV g).det = 1 ∧ (MW g).det = 1 := by
  set H := g⁻¹ * sigma m g with hH
  obtain ⟨⟨a, b⟩, hab⟩ := (HC m).inv_mem hg
  have h1 : (g : Mt m) * (H : Mt m) = J m * ((g : Mt m)ᴴ)⁻¹ * J m := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, hH, mul_inv_cancel_left]; exact sigma_coe g
  have hgu : IsUnit ((g : Mt m)ᴴ).det := by
    rw [det_conjTranspose, Matrix.SpecialLinearGroup.det_coe, star_one]; exact isUnit_one
  have h2 : Mg g * (H : Mt m) = J m := by
    rw [Mg, Matrix.mul_assoc, h1]
    calc (g : Mt m)ᴴ * J m * (J m * ((g : Mt m)ᴴ)⁻¹ * J m)
        = (g : Mt m)ᴴ * (J m * J m) * ((g : Mt m)ᴴ)⁻¹ * J m := by simp only [Matrix.mul_assoc]
      _ = J m := by rw [J_sq, Matrix.mul_one, mul_nonsing_inv _ hgu, Matrix.one_mul]
  have h3 : Mg g = J m * ((H⁻¹ : GC m) : Mt m) := by
    rw [← h2, Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
  rw [← hab, blockDiag_coe, J_blocks, fromBlocks_multiply] at h3
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at h3
  have eV : MV g = diagonal (Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1)) * (a : Matrix _ _ ℂ) := by
    rw [MV, h3, toBlocks_fromBlocks₁₁]
  have eW : MW g = (diagonal fun _ => (-1 : ℂ)) * (b : Matrix _ _ ℂ) := by
    rw [MW, h3, toBlocks_fromBlocks₂₂]
  refine ⟨?_, ?_, ?_⟩
  · rw [h3, eV, eW]
  · rw [eV, det_mul, det_JV, Matrix.SpecialLinearGroup.det_coe, one_mul]
  · rw [eW, det_mul, det_neg_one_fin, Matrix.SpecialLinearGroup.det_coe, one_mul]

lemma MW_herm {m : ℕ} (g : GC m) : (MW g).IsHermitian := by
  have := Mg_herm g
  ext i j
  have h := congrFun (congrFun this (Sum.inr i)) (Sum.inr j)
  simpa [MW, toBlocks₂₂, conjTranspose_apply] using h

lemma MV_herm {m : ℕ} (g : GC m) : (MV g).IsHermitian := by
  have := Mg_herm g
  ext i j
  have h := congrFun (congrFun this (Sum.inl i)) (Sum.inl j)
  simpa [MV, toBlocks₁₁, conjTranspose_apply] using h

end X277M

namespace X277M
open Matrix OMA.S_mo_213000

lemma card_sum_sub {α β : Type*} [Fintype α] [Fintype β] (p : α ⊕ β → Prop) [DecidablePred p] :
    Fintype.card {c // p c} = Fintype.card {a // p (Sum.inl a)} + Fintype.card {b // p (Sum.inr b)} := by
  rw [Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum]

lemma card_lt (n k : ℕ) (hk : k ≤ n) : Fintype.card {i : Fin n // (i : ℕ) < k} = k := by
  rw [Fintype.card_congr (β := Fin k) ⟨fun i => ⟨i.1, i.2⟩, fun j => ⟨⟨j, by omega⟩, j.2⟩,
    fun i => rfl, fun j => rfl⟩, Fintype.card_fin]

lemma card_nlt (n k : ℕ) (hk : k ≤ n) : Fintype.card {i : Fin n // ¬ (i : ℕ) < k} = n - k := by
  rw [Fintype.card_subtype_compl, card_lt n k hk, Fintype.card_fin]

def dk (m j : ℕ) : Idx m → ℝ :=
  Sum.elim (Sum.elim (fun i => if (i : ℕ) < 2 * j then -1 else 1) (fun _ => -1))
    (fun i => if (i : ℕ) < 2 * j then 1 else -1)

noncomputable def Dj (m j : ℕ) : Mt m := diagonal fun i => (dk m j i : ℂ)

lemma dk_pm (m j : ℕ) (i : Idx m) : dk m j i = 1 ∨ dk m j i = -1 := by
  rcases i with (i | i) | i <;> simp only [dk, Sum.elim_inl, Sum.elim_inr] <;> (try split_ifs) <;> norm_num

lemma card_pos_W (m j : ℕ) (hj : j ≤ m) :
    Fintype.card {i // 0 < dk m j (Sum.inr i)} = 2 * j := by
  rw [← card_lt (2 * m) (2 * j) (by omega)]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_)
  simp only [dk, Sum.elim_inr]
  split_ifs with h <;> simp [h]

lemma card_pos_V (m j : ℕ) (hj : j ≤ m) :
    Fintype.card {i // 0 < dk m j (Sum.inl i)} = 2 * m - 2 * j := by
  rw [card_sum_sub (fun i => 0 < dk m j (Sum.inl i)), ← card_nlt (2 * m) (2 * j) (by omega)]
  have : Fintype.card {b : Fin (2 * m) // 0 < dk m j (Sum.inl (Sum.inr b))} = 0 := by
    rw [Fintype.card_eq_zero_iff]; constructor; rintro ⟨b, hb⟩; norm_num [dk] at hb
  rw [this, add_zero]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_)
  simp only [dk, Sum.elim_inl]
  split_ifs with h <;> simp [h]

lemma card_pos_all (m j : ℕ) (hj : j ≤ m) : Fintype.card {i // 0 < dk m j i} = 2 * m := by
  rw [card_sum_sub (fun i => 0 < dk m j i), card_pos_V m j hj, card_pos_W m j hj]
  omega

def jr (m : ℕ) : Idx m → ℝ := Sum.elim (Sum.elim (fun _ => 1) (fun _ => -1)) (fun _ => -1)

lemma J_real (m : ℕ) : J m = diagonal fun i => (jr m i : ℂ) := by
  rw [J_eq]; congr 1; funext i; rcases i with (i | i) | i <;> simp [jd, jr]

lemma pos_J (m : ℕ) : X277S.pos (J m) = 2 * m := by
  rw [J_real, X277S.pos_diag]
  · rw [card_sum_sub (fun i => 0 < jr m i), card_sum_sub (fun i => 0 < jr m (Sum.inl i))]
    have h1 : Fintype.card {a : Fin (2 * m) // 0 < jr m (Sum.inl (Sum.inl a))} = 2 * m := by
      rw [Fintype.card_congr (Equiv.subtypeUnivEquiv (fun i => by simp [jr] :
        ∀ a : Fin (2 * m), 0 < jr m (Sum.inl (Sum.inl a)))), Fintype.card_fin]
    have h2 : Fintype.card {a : Fin (2 * m) // 0 < jr m (Sum.inl (Sum.inr a))} = 0 := by
      rw [Fintype.card_eq_zero_iff]; constructor; rintro ⟨b, hb⟩; norm_num [jr] at hb
    have h3 : Fintype.card {a : Fin (2 * m) // 0 < jr m (Sum.inr a)} = 0 := by
      rw [Fintype.card_eq_zero_iff]; constructor; rintro ⟨b, hb⟩; norm_num [jr] at hb
    rw [h1, h2, h3]; omega
  · intro i; rcases i with (i | i) | i <;> simp [jr]

lemma det_pm {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ) (he : ∀ i, e i = 1 ∨ e i = -1)
    (hev : Even (Fintype.card ι - Fintype.card {i // 0 < e i})) :
    (diagonal fun i => (e i : ℂ)).det = 1 := by
  have hne : ∀ i, e i ≠ 0 := fun i => by rcases he i with h | h <;> rw [h] <;> norm_num
  rw [det_diagonal, ← Complex.ofReal_prod, X277S.prod_sign e hne]
  have habs : ∏ i, |e i| = 1 := Finset.prod_eq_one fun i _ => by rcases he i with h | h <;> rw [h] <;> norm_num
  have hc : Fintype.card {i // e i < 0} = Fintype.card ι - Fintype.card {i // 0 < e i} := by
    rw [← Fintype.card_subtype_compl]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    rcases he i with h | h <;> rw [h] <;> norm_num
  rw [habs, mul_one, hc, hev.neg_one_pow, Complex.ofReal_one]

lemma det_J (m : ℕ) : (J m).det = 1 := by
  rw [J_real]
  apply det_pm
  · intro i; rcases i with (i | i) | i <;> simp [jr]
  · have := pos_J m
    rw [J_real, X277S.pos_diag] at this
    · rw [this]; simp only [Fintype.card_sum, Fintype.card_fin]
      exact ⟨2 * m, by omega⟩
    · intro i; rcases i with (i | i) | i <;> simp [jr]

lemma det_Dj (m j : ℕ) (hj : j ≤ m) : (Dj m j).det = 1 := by
  apply det_pm _ (dk_pm m j)
  rw [card_pos_all m j hj]; simp only [Fintype.card_sum, Fintype.card_fin]
  exact ⟨2 * m, by omega⟩

lemma det_DV (m j : ℕ) (hj : j ≤ m) : (diagonal fun i => (dk m j (Sum.inl i) : ℂ)).det = 1 := by
  apply det_pm _ (fun i => dk_pm m j _)
  rw [card_pos_V m j hj]; simp only [Fintype.card_sum, Fintype.card_fin]
  exact ⟨m + j, by omega⟩

lemma det_DW (m j : ℕ) (hj : j ≤ m) : (diagonal fun i => (dk m j (Sum.inr i) : ℂ)).det = 1 := by
  apply det_pm _ (fun i => dk_pm m j _)
  rw [card_pos_W m j hj]; simp only [Fintype.card_fin]
  exact ⟨m - j, by omega⟩

lemma Dj_blocks (m j : ℕ) : Dj m j = fromBlocks (diagonal fun i => (dk m j (Sum.inl i) : ℂ)) 0 0
    (diagonal fun i => (dk m j (Sum.inr i) : ℂ)) := by
  rw [fromBlocks_diagonal, Dj]; congr 1; funext i; rcases i with i | i <;> rfl

end X277M

namespace X277M
open Matrix OMA.S_mo_213000

lemma mem_of_Mg_Dj {m j : ℕ} (hj : j ≤ m) (g : GC m) (hg : Mg g = Dj m j) :
    g⁻¹ * sigma m g ∈ HC m := by
  set a : Matrix (Fin (2 * m) ⊕ Fin (2 * m)) (Fin (2 * m) ⊕ Fin (2 * m)) ℂ :=
    diagonal (fun i => (dk m j (Sum.inl i) : ℂ)) * diagonal (Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1))
  set b : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
    diagonal (fun i => (dk m j (Sum.inr i) : ℂ)) * diagonal (fun _ => (-1 : ℂ))
  have ha : a.det = 1 := by rw [det_mul, det_DV m j hj, det_JV, one_mul]
  have hb : b.det = 1 := by rw [det_mul, det_DW m j hj, det_neg_one_fin, one_mul]
  refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), ?_⟩
  rw [eq_inv_mul_iff_mul_eq]
  apply Subtype.ext
  refine Eq.trans ?_ (sigma_coe g).symm
  show (g : Mt m) * fromBlocks a 0 0 b = J m * ((g : Mt m)ᴴ)⁻¹ * J m
  have hab : fromBlocks a 0 0 b = Dj m j * J m := by
    rw [Dj_blocks, J_blocks, fromBlocks_multiply]; simp [a, b]
  have hDD : Dj m j * Dj m j = 1 := by
    rw [Dj, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
    rcases dk_pm m j i with h | h <;> rw [h] <;> norm_num
  have hinv : ((g : Mt m)ᴴ)⁻¹ = J m * g * Dj m j := by
    apply Matrix.inv_eq_right_inv
    rw [← hg, Mg]
    calc (g : Mt m)ᴴ * (J m * g * ((g : Mt m)ᴴ * J m * g)) =
        ((g : Mt m)ᴴ * J m * g) * ((g : Mt m)ᴴ * J m * g) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [← Mg, hg, hDD]
  rw [hab, hinv]
  calc (g : Mt m) * (Dj m j * J m) = (J m * J m) * g * Dj m j * J m := by
        rw [J_sq, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = J m * (J m * g * Dj m j) * J m := by simp only [Matrix.mul_assoc]

lemma exists_Pj (m j : ℕ) (hj : j ≤ m) : ∃ P : GC m, Mg P = Dj m j := by
  have hJh : (J m).IsHermitian := J_h m
  have hJd : (J m).det ≠ 0 := by rw [det_J]; exact one_ne_zero
  obtain ⟨b, hb⟩ := X277S.normal_form hJh hJd (dk m j) (dk_pm m j)
    (by rw [card_pos_all m j hj, pos_J])
  obtain ⟨b', hb'1, hb'2⟩ := X277S.det_adjust (J m) _ b hb
    (by rw [det_J]; exact (det_Dj m j hj).symm) hJd
  exact ⟨⟨b', hb'1⟩, hb'2⟩

lemma MW_Dj (m j : ℕ) (g : GC m) (hg : Mg g = Dj m j) :
    MW g = diagonal fun i => (dk m j (Sum.inr i) : ℂ) := by
  rw [MW, hg, Dj_blocks, toBlocks_fromBlocks₂₂]

lemma F_Dj (m j : ℕ) (hj : j ≤ m) (g : GC m) (hg : Mg g = Dj m j) : F g = 2 * j := by
  rw [F, MW_Dj m j g hg, X277S.pos_diag, card_pos_W m j hj]
  intro i; rcases dk_pm m j (Sum.inr i) with h | h <;> rw [h] <;> norm_num

lemma XR_char {m : ℕ} (x : XR m) : ∃ g : GC m, x.1 = (g : GC m ⧸ HC m) ∧ g⁻¹ * sigma m g ∈ HC m := by
  obtain ⟨g, hc, hg⟩ := x.2
  exact ⟨g, hg.symm, hc⟩

lemma kap_props {m : ℕ} (x : XR m) : Even (kap x) ∧ kap x ≤ 2 * m := by
  obtain ⟨g, hg, hc⟩ := XR_char x
  rw [kap_eq x g hg, F]
  obtain ⟨-, -, hW⟩ := cond_blocks g hc
  have h1 := X277S.even_neg (MW_herm g) hW
  have h2 := X277S.pos_add_neg (MW_herm g) (by rw [hW]; exact one_ne_zero)
  simp only [Fintype.card_fin] at h2
  refine ⟨?_, by omega⟩
  obtain ⟨r, hr⟩ := h1
  exact ⟨m - r, by omega⟩

lemma SU_mem {m j : ℕ} (P : GC m) (hP : Mg P = Dj m j) (s : GC m) (hs : Mg s = J m) :
    Mg (s * P) = Dj m j := by
  rw [Mg_mul, hs, ← Mg, hP]

lemma fiber_surj {m j : ℕ} (hj : j ≤ m) (P : GC m) (hP : Mg P = Dj m j) (x : XR m)
    (hx : kap x = 2 * j) : ∃ s : GC m, Mg s = J m ∧ x.1 = ((s * P : GC m) : GC m ⧸ HC m) := by
  obtain ⟨g, hg, hc⟩ := XR_char x
  obtain ⟨hblk, hV, hW⟩ := cond_blocks g hc
  have hVd : (MV g).det ≠ 0 := by rw [hV]; exact one_ne_zero
  have hWd : (MW g).det ≠ 0 := by rw [hW]; exact one_ne_zero
  have hpos : X277S.pos (Mg g) = 2 * m := by
    rw [Mg, X277S.pos_conj _ _ (by rw [Matrix.SpecialLinearGroup.det_coe]; exact isUnit_one), pos_J]
  rw [hblk, X277S.pos_block (MV_herm g) (MW_herm g) hVd hWd] at hpos
  have hFW : X277S.pos (MW g) = 2 * j := by rw [← F, ← kap_eq x g hg, hx]
  obtain ⟨a0, ha0⟩ := X277S.normal_form (MV_herm g) hVd (fun i => dk m j (Sum.inl i))
    (fun i => dk_pm m j _) (by rw [card_pos_V m j hj]; omega)
  obtain ⟨a, ha1, ha2⟩ := X277S.det_adjust (MV g) _ a0 ha0 (by rw [hV, det_DV m j hj]) hVd
  obtain ⟨b0, hb0⟩ := X277S.normal_form (MW_herm g) hWd (fun i => dk m j (Sum.inr i))
    (fun i => dk_pm m j _) (by rw [card_pos_W m j hj, hFW])
  obtain ⟨b, hb1, hb2⟩ := X277S.det_adjust (MW g) _ b0 hb0 (by rw [hW, det_DW m j hj]) hWd
  set h : GC m := blockDiag m (⟨a, ha1⟩, ⟨b, hb1⟩) with hh
  have hMgh : Mg (g * h) = Dj m j := by
    rw [Mg_mul, hh]
    show (fromBlocks a 0 0 b)ᴴ * Mg g * fromBlocks a 0 0 b = Dj m j
    rw [conj_block, Dj_blocks]
    conv_lhs => rw [hblk]
    simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, Matrix.mul_zero, Matrix.zero_mul]
    rw [ha2, hb2]
  refine ⟨g * h * P⁻¹, ?_, ?_⟩
  · rw [Mg_mul, hMgh, ← hP, ← Mg_mul, mul_inv_cancel]
    simp [Mg]
  · rw [hg, inv_mul_cancel_right, QuotientGroup.eq]
    have : h ∈ HC m := ⟨_, rfl⟩
    simpa using this

end X277M

namespace X277M
open Matrix OMA.S_mo_213000

lemma Mg_cont (m : ℕ) : Continuous fun g : GC m => Mg g := by
  have hc : Continuous fun g : GC m => (g : Mt m) := continuous_subtype_val
  unfold Mg
  exact (hc.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hc

lemma MW_cont (m : ℕ) : Continuous fun g : GC m => MW g := by
  unfold MW
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact (continuous_apply (Sum.inr j)).comp ((continuous_apply (Sum.inr i)).comp (Mg_cont m))

lemma kap_lc (m : ℕ) : IsLocallyConstant (kap (m := m)) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  obtain ⟨g, hg, hc⟩ := XR_char x
  obtain ⟨-, -, hW⟩ := cond_blocks g hc
  have hpq := X277S.pos_add_neg (MW_herm g) (by rw [hW]; exact one_ne_zero)
  simp only [Fintype.card_fin] at hpq
  have e1 : ∀ᶠ g' in nhds g, X277S.PosOn (MW g') (Fin (X277S.pos (MW g))) :=
    ((MW_cont m).tendsto g).eventually (X277S.pos_spec (MW g)).eventually
  have e2 : ∀ᶠ g' in nhds g, X277S.PosOn (-MW g') (Fin (X277S.pos (-MW g))) :=
    ((MW_cont m).neg.tendsto g).eventually (X277S.pos_spec (-MW g)).eventually
  obtain ⟨O, hO, hOo, hgO⟩ := eventually_nhds_iff.1 (e1.and e2)
  have hFO : ∀ g' ∈ O, F g' = F g := by
    intro g' hg'
    have a1 := X277S.le_pos (hO g' hg').1
    have a2 := X277S.le_pos (hO g' hg').2
    have a3 := X277S.sum_le (X277S.pos_spec (MW g')) (X277S.pos_spec (-MW g'))
    simp only [Fintype.card_fin] at a3
    rw [F, F]
    omega
  refine ⟨Subtype.val ⁻¹' ((QuotientGroup.mk : GC m → GC m ⧸ HC m) '' O),
    (QuotientGroup.isOpenMap_coe O hOo).preimage continuous_subtype_val, ⟨g, hgO, hg.symm⟩, ?_⟩
  rintro x' ⟨g', hg'O, hg'⟩
  rw [kap_eq x' g' hg'.symm, kap_eq x g hg, hFO g' hg'O]

lemma SU_joined_G (m : ℕ) (hm : 0 < m) (s : GC m) (hs : Mg s = J m) :
    JoinedIn {s : GC m | Mg s = J m} s 1 := by
  have i0 : Idx m := Sum.inr ⟨0, by omega⟩
  have hs' : (s : Mt m)ᴴ * diagonal (jd m) * (s : Mt m) = diagonal (jd m) := by
    have h0 := hs
    rw [Mg, J_eq] at h0
    exact h0
  have h := X277P.SU_joined (jd m) (jd_star m) (jd_sq m) i0 (s : Mt m) hs'
    (Matrix.SpecialLinearGroup.det_coe s)
  obtain ⟨γ, hγ⟩ := h
  let γ' : Path s (1 : GC m) :=
    { toFun := fun t => ⟨γ t, (hγ t).2⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  refine ⟨γ', fun t => ?_⟩
  show Mg (γ' t) = J m
  rw [Mg, J_eq]
  exact (hγ t).1

lemma SU_pc (m : ℕ) (hm : 0 < m) : IsPathConnected {s : GC m | Mg s = J m} := by
  have h1 : (1 : GC m) ∈ {s : GC m | Mg s = J m} := by
    show Mg 1 = J m
    simp [Mg]
  exact ⟨1, h1, fun {y} hy => (SU_joined_G m hm y hy).symm⟩

lemma fiber_pre (m : ℕ) (hm : 0 < m) (j : ℕ) (hj : j ≤ m) (P : GC m) (hP : Mg P = Dj m j) :
    IsPreconnected {x : XR m | ∃ s : GC m, Mg s = J m ∧ x.1 = ((s * P : GC m) : GC m ⧸ HC m)} := by
  set Y := (fun s : GC m => ((s * P : GC m) : GC m ⧸ HC m)) '' {s : GC m | Mg s = J m}
  have hY : IsPreconnected Y := by
    refine (SU_pc m hm).isConnected.isPreconnected.image _ ?_
    exact (QuotientGroup.continuous_mk.comp (continuous_mul_const P)).continuousOn
  have heq : Subtype.val '' {x : XR m | ∃ s : GC m, Mg s = J m ∧ x.1 = ((s * P : GC m) : GC m ⧸ HC m)} = Y := by
    ext y
    constructor
    · rintro ⟨x, ⟨s, hs, hx⟩, rfl⟩
      exact ⟨s, hs, hx.symm⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨⟨_, s * P, mem_of_Mg_Dj hj _ (SU_mem P hP s hs), rfl⟩, ⟨s, hs, rfl⟩, rfl⟩
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, heq]
  exact hY

lemma range_kap (m : ℕ) : Set.range (kap (m := m)) = {n | Even n ∧ n ≤ 2 * m} := by
  ext n
  constructor
  · rintro ⟨x, rfl⟩; exact kap_props x
  · rintro ⟨⟨j, rfl⟩, hn⟩
    have hj : j ≤ m := by omega
    obtain ⟨P, hP⟩ := exists_Pj m j hj
    refine ⟨⟨_, P, mem_of_Mg_Dj hj P hP, rfl⟩, ?_⟩
    rw [kap_eq _ P rfl, F_Dj m j hj P hP]; ring

lemma card_evens (m : ℕ) : Nat.card {n | Even n ∧ n ≤ 2 * m} = m + 1 := by
  rw [← Nat.card_fin (m + 1)]
  refine Nat.card_congr
    { toFun := fun x => ⟨x.1 / 2, by have := x.2.2; omega⟩
      invFun := fun j => ⟨2 * j.1, ⟨j.1, by ring⟩, by have := j.2; omega⟩
      left_inv := fun x => by
        obtain ⟨n, ⟨r, hr⟩, hn⟩ := x
        apply Subtype.ext
        simp only
        omega
      right_inv := fun j => by
        apply Fin.ext
        simp only
        omega }

theorem final (m : ℕ) (hm : 0 < m) : Nat.card (ConnectedComponents (XR m)) = m + 1 := by
  have hlc := kap_lc m
  let f : ConnectedComponents (XR m) → ℕ := Quotient.lift kap (fun a b hab => by
    have hab' : connectedComponent a = connectedComponent b := hab
    exact hlc.apply_eq_of_isPreconnected isPreconnected_connectedComponent mem_connectedComponent
      (hab' ▸ mem_connectedComponent))
  have hf : ∀ x : XR m, f x = kap x := fun x => rfl
  have hinj : Function.Injective f := by
    intro p q hpq
    induction p using Quotient.inductionOn with
    | h a =>
    induction q using Quotient.inductionOn with
    | h b =>
    have hab : kap a = kap b := hpq
    obtain ⟨⟨j, hj2⟩, hjm⟩ := kap_props a
    have hj : j ≤ m := by omega
    obtain ⟨P, hP⟩ := exists_Pj m j hj
    have hpre := fiber_pre m hm j hj P hP
    have ha := fiber_surj hj P hP a (by rw [hj2]; ring)
    have hb := fiber_surj hj P hP b (by rw [← hab, hj2]; ring)
    have := hpre.subset_connectedComponent hb ha
    show (a : ConnectedComponents (XR m)) = b
    exact ConnectedComponents.coe_eq_coe'.2 this
  have hrange : Set.range f = Set.range (kap (m := m)) := by
    ext n
    constructor
    · rintro ⟨p, rfl⟩
      induction p using Quotient.inductionOn with
      | h a => exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
  rw [Nat.card_congr (Equiv.ofInjective f hinj), hrange, range_kap, card_evens]

end X277M

end OMA.Pf_mo_213000

theorem OMA.solution : type_of% @OMA.S_mo_213000.main :=
  fun m hm => OMA.Pf_mo_213000.X277M.final m hm
