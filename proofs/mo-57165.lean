import OMAStatements.S_mo_57165

open OMA.S_mo_57165
open scoped RealInnerProductSpace EuclideanSpace
open Matrix

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_57165.main := by
  classical
  intro n U X ν hU hX hinj hn p hp
  let A := (fderiv ℝ X p : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n+1)))
  obtain ⟨hnorm, horth⟩ := hn p hp
  have hnz : ν p ≠ 0 := by
    intro h
    simp [h] at hnorm
  have hrange : LinearMap.range A = (ℝ ∙ ν p)ᗮ := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨v, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (horth v)
    · rw [LinearMap.finrank_range_of_inj (show Function.Injective A from hinj p hp)]
      rw [Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := n) hnz]
      simp
  refine ⟨hrange, ?_⟩
  have hsmooth := (hX p hp).contDiffAt (hU.mem_nhds hp)
  have hf : DifferentiableAt ℝ (fderiv ℝ X) p :=
    (hsmooth.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd (j : Fin n) : DifferentiableAt ℝ (pd X j) p :=
    hf.clm_apply (differentiableAt_const _)
  have hdd (i j : Fin n) :
      pd (pd X j) i p =
        fderiv ℝ (fderiv ℝ X) p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    unfold pd
    rw [fderiv_clm_apply hf (differentiableAt_const _)]
    simp
  have hsym (i j : Fin n) : pd (pd X j) i p = pd (pd X i) j p := by
    rw [hdd, hdd]
    exact (hsmooth.isSymmSndFDerivAt (by simp)).eq _ _
  have hmetric (a b c : Fin n) :
      pdr (metric X a b) c p =
        ⟪pd X a p, pd (pd X b) c p⟫ + ⟪pd (pd X a) c p, pd X b p⟫ :=
    fderiv_inner_apply ℝ (hd a) (hd b) _
  intro i j
  let d := pd (pd X j) i p
  let w := gaussConn ν (pd X j) i p
  have hdnormal (l : Fin n) : ⟪ν p, pd X l p⟫ = 0 := horth _
  have hcos (l : Fin n) :
      (pdr (metric X j l) i p + pdr (metric X i l) j p -
        pdr (metric X i j) l p) / 2 = ⟪pd X l p, d⟫ := by
    rw [hmetric, hmetric, hmetric]
    rw [hsym j i, hsym l i, hsym l j]
    rw [real_inner_comm (pd X l p) (pd (pd X j) i p)]
    rw [real_inner_comm (pd X j p) (pd (pd X l) i p)]
    dsimp [d]
    ring
  have hw : w ∈ LinearMap.range A := by
    rw [hrange, Submodule.mem_orthogonal_singleton_iff_inner_right]
    change ⟪ν p, d - ⟪d, ν p⟫ • ν p⟫ = 0
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm]
    rw [real_inner_comm d (ν p)]
    ring
  obtain ⟨v, hv⟩ := hw
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let c : Fin n → ℝ := fun k => b.repr v k
  have hsum : ∑ k, c k • pd X k p = w := by
    calc
      _ = A (∑ k, c k • b k) := by
        simp [A, pd, b, EuclideanSpace.basisFun_apply]
      _ = A v := congrArg A (b.sum_repr v)
      _ = w := hv
  have hli : LinearIndependent ℝ (fun k => pd X k p) := by
    have H := b.toBasis.linearIndependent.map' A (LinearMap.ker_eq_bot.mpr (hinj p hp))
    simpa [b, A, pd, EuclideanSpace.basisFun_apply, Function.comp_def] using H
  let G : Matrix (Fin n) (Fin n) ℝ := Matrix.gram ℝ (fun k => pd X k p)
  have hG : IsUnit G.det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hli)
  let r : Fin n → ℝ := fun l => ⟪pd X l p, d⟫
  have hGc : G.mulVec c = r := by
    funext l
    change (∑ k, ⟪pd X l p, pd X k p⟫ * c k) = ⟪pd X l p, d⟫
    calc
      _ = ⟪pd X l p, ∑ k, c k • pd X k p⟫ := by
        simp [inner_sum, real_inner_smul_right, mul_comm]
      _ = ⟪pd X l p, w⟫ := by rw [hsum]
      _ = ⟪pd X l p, d⟫ := by
        change ⟪pd X l p, d - ⟪d, ν p⟫ • ν p⟫ = _
        rw [inner_sub_right, real_inner_smul_right, real_inner_comm (ν p) (pd X l p), hdnormal]
        ring
  have hc : G⁻¹.mulVec r = c := by
    rw [← hGc, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hG, Matrix.one_mulVec]
  have hcoeff (k : Fin n) : christoffel X k i j p = c k := by
    rw [← hc]
    unfold christoffel
    simp_rw [hcos]
    rfl
  simp_rw [hcoeff]
  exact hsum.symm
