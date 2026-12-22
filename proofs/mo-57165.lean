import OMAStatements.S_mo_57165

open OMA.S_mo_57165
open scoped RealInnerProductSpace

namespace OMA.S_mo_57165.Aux

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma hasD {n : ℕ} {X : E n → E (n + 1)} {p : E n} (hX : ContDiffAt ℝ 2 X p) (v : E n) :
    HasFDerivAt (fun q => fderiv ℝ X q v)
      ((ContinuousLinearMap.apply ℝ (E (n + 1)) v).comp (fderiv ℝ (fderiv ℝ X) p)) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ X) p :=
    (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact (ContinuousLinearMap.apply ℝ (E (n + 1)) v).hasFDerivAt.comp p hd.hasFDerivAt

lemma pd_pd {n : ℕ} {X : E n → E (n + 1)} {p : E n} (hX : ContDiffAt ℝ 2 X p) (i j : Fin n) :
    pd (pd X j) i p = fderiv ℝ (fderiv ℝ X) p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  unfold pd
  have := (hasD hX (EuclideanSpace.single j (1 : ℝ))).fderiv
  rw [this]
  rfl

lemma symm {n : ℕ} {X : E n → E (n + 1)} {p : E n} (hX : ContDiffAt ℝ 2 X p) (i j : Fin n) :
    pd (pd X j) i p = pd (pd X i) j p := by
  rw [pd_pd hX, pd_pd hX]
  have h : IsSymmSndFDerivAt ℝ X p := hX.isSymmSndFDerivAt (by simp)
  exact h _ _

lemma pdr_metric {n : ℕ} {X : E n → E (n + 1)} {p : E n} (hX : ContDiffAt ℝ 2 X p) (a b i : Fin n) :
    pdr (metric X a b) i p =
      ⟪pd (pd X a) i p, pd X b p⟫ + ⟪pd X a p, pd (pd X b) i p⟫ := by
  have ha := hasD hX (EuclideanSpace.single a (1 : ℝ))
  have hb := hasD hX (EuclideanSpace.single b (1 : ℝ))
  have h := ha.inner ℝ hb
  rw [pd_pd hX, pd_pd hX]
  unfold pdr metric pd
  rw [h.fderiv]
  simp [fderivInnerCLM_apply]
  rw [add_comm]

lemma koszul {n : ℕ} {X : E n → E (n + 1)} {p : E n} (hX : ContDiffAt ℝ 2 X p) (i j l : Fin n) :
    (pdr (metric X j l) i p + pdr (metric X i l) j p - pdr (metric X i j) l p) / 2 =
      ⟪pd (pd X j) i p, pd X l p⟫ := by
  rw [pdr_metric hX, pdr_metric hX, pdr_metric hX, symm hX j i, symm hX l i, symm hX l j,
    real_inner_comm (pd X j p) (pd (pd X l) i p)]
  ring

/-- vector with coordinates `w` -/
noncomputable def vec {n : ℕ} (w : Fin n → ℝ) : E n := ∑ k, w k • EuclideanSpace.single k (1 : ℝ)

lemma vec_apply {n : ℕ} (w : Fin n → ℝ) (k : Fin n) : vec w k = w k := by
  simp [vec, Pi.single_apply]

lemma vec_surj {n : ℕ} (u : E n) : u = vec (fun k => u k) := by
  ext k
  rw [vec_apply]

lemma L_vec {n : ℕ} (L : E n →L[ℝ] E (n + 1)) (w : Fin n → ℝ) :
    L (vec w) = ∑ k, w k • L (EuclideanSpace.single k (1 : ℝ)) := by
  simp [vec, map_sum]

lemma gram_unit {n : ℕ} (L : E n →L[ℝ] E (n + 1)) (hL : Function.Injective L) :
    IsUnit (Matrix.of fun a b : Fin n => ⟪L (EuclideanSpace.single a (1 : ℝ)),
      L (EuclideanSpace.single b (1 : ℝ))⟫) := by
  set G := Matrix.of fun a b : Fin n => ⟪L (EuclideanSpace.single a (1 : ℝ)),
      L (EuclideanSpace.single b (1 : ℝ))⟫ with hG
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have key : ∀ w : Fin n → ℝ, G.mulVec w = 0 → w = 0 := by
    intro w hw
    have h1 : ⟪L (vec w), L (vec w)⟫ = 0 := by
      have : ⟪L (vec w), L (vec w)⟫ = w ⬝ᵥ G.mulVec w := by
        rw [L_vec]
        simp only [dotProduct, Matrix.mulVec, inner_sum, sum_inner, real_inner_smul_left,
          real_inner_smul_right, Finset.mul_sum, hG, Matrix.of_apply]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have := real_inner_comm (L (EuclideanSpace.single a (1 : ℝ))) (L (EuclideanSpace.single b (1 : ℝ)))
        linear_combination (w a * w b) * this
      rw [this, hw]; simp
    have h2 : L (vec w) = 0 := inner_self_eq_zero.mp h1
    have h3 : vec w = 0 := hL (by rw [h2, map_zero])
    ext k
    have := congrArg (fun u : E n => u k) h3
    simpa [vec_apply] using this
  intro w1 w2 h
  have : G.mulVec (w1 - w2) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
  exact sub_eq_zero.mp (key _ this)

end OMA.S_mo_57165.Aux

open OMA.S_mo_57165.Aux

theorem OMA.solution : type_of% @OMA.S_mo_57165.main := by
  intro n U X ν hU hX hinj hν p hp
  have hXp : ContDiffAt ℝ 2 X p := (hX p hp).contDiffAt (hU.mem_nhds hp)
  obtain ⟨hν1, hν2⟩ := hν p hp
  have hν0 : ν p ≠ 0 := by
    intro h; rw [h] at hν1; simp at hν1
  have hνν : ⟪ν p, ν p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν1]; norm_num
  have part1 : LinearMap.range (fderiv ℝ X p : E n →ₗ[ℝ] E (n + 1)) = (ℝ ∙ ν p)ᗮ := by
    have hle : LinearMap.range (fderiv ℝ X p : E n →ₗ[ℝ] E (n + 1)) ≤ (ℝ ∙ ν p)ᗮ := by
      rintro _ ⟨v, rfl⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact hν2 v
    have : Fact (Module.finrank ℝ (E (n + 1)) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
    have h1 : Module.finrank ℝ (LinearMap.range (fderiv ℝ X p : E n →ₗ[ℝ] E (n + 1))) = n := by
      rw [LinearMap.finrank_range_of_inj (hinj p hp)]
      exact finrank_euclideanSpace_fin
    have h2 : Module.finrank ℝ (ℝ ∙ ν p)ᗮ = n := Submodule.finrank_orthogonal_span_singleton hν0
    exact Submodule.eq_of_le_of_finrank_eq hle (h1.trans h2.symm)
  refine ⟨part1, ?_⟩
  intro i j
  set L := fderiv ℝ X p with hL
  set T := pd (pd X j) i p with hT
  have hunit := gram_unit L (hinj p hp)
  have hunit' : IsUnit (Matrix.of fun a b => metric X a b p) := hunit
  set G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => metric X a b p with hG
  have hmem : T - ⟪T, ν p⟫ • ν p ∈ (ℝ ∙ ν p)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      hνν, real_inner_comm]
    ring
  rw [← part1] at hmem
  obtain ⟨u, hu⟩ := hmem
  have hu' : (L u) = T - ⟪T, ν p⟫ • ν p := hu
  set w : Fin n → ℝ := fun k => u k with hw
  have huw : u = vec w := vec_surj u
  have hY : T - ⟪T, ν p⟫ • ν p = ∑ k, w k • pd X k p := by
    rw [← hu', huw, L_vec]
    rfl
  have hb : ∀ l, ⟪pd X l p, T - ⟪T, ν p⟫ • ν p⟫ = ⟪T, pd X l p⟫ := by
    intro l
    have h0 : ⟪ν p, pd X l p⟫ = 0 := hν2 _
    rw [real_inner_comm, inner_sub_left, inner_smul_left, h0]
    simp [real_inner_comm]
  have hmv : G.mulVec w = fun l => ⟪T, pd X l p⟫ := by
    ext l
    rw [← hb l, hY]
    simp only [Matrix.mulVec, dotProduct, hG, Matrix.of_apply, metric, inner_sum, real_inner_smul_right]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hw' : w = (G⁻¹).mulVec (fun l => ⟪T, pd X l p⟫) := by
    rw [← hmv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det G).mp hunit'),
      Matrix.one_mulVec]
  have hgc : gaussConn ν (pd X j) i p = T - ⟪T, ν p⟫ • ν p := rfl
  rw [hgc, hY]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [hw']
  simp only [Matrix.mulVec, dotProduct, christoffel]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [koszul hXp i j l]
