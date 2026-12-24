import OMAStatements.S_mo_286737

open OMA.S_mo_286737
open scoped Manifold ContDiff

namespace OMA.P_mo_286737

/-- The model group is the additive plane, with the second axis as the
structure group and the first axis as its invariant complement. -/
scoped instance realGroupChart : ChartedSpace ℝ (Multiplicative ℝ) :=
  inferInstanceAs (ChartedSpace ℝ ℝ)

scoped instance realGroupManifold : IsManifold 𝓘(ℝ, ℝ) ∞ (Multiplicative ℝ) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, ℝ) ∞ ℝ)

private lemma smoothProduct {E F W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : E × F → W} (hf : ContDiff ℝ ∞ f) :
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, W) ∞ f := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact hf.contMDiff

scoped instance realLieGroup : LieGroup 𝓘(ℝ, ℝ) ∞ (Multiplicative ℝ) where
  contMDiff_mul := by
    change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun t : ℝ × ℝ => t.1 + t.2)
    exact smoothProduct (by fun_prop)
  contMDiff_inv := by
    change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => -t)
    exact (contDiff_id.neg).contMDiff

private def flatRight (p : ℝ × ℝ) (h : Multiplicative ℝ) : ℝ × ℝ :=
  (p.1, p.2 + h.toAdd)

/-- The Maurer–Cartan form of the additive plane, with the vertical
coordinate listed first in the Lie algebra splitting. -/
private noncomputable def flatForm (p : ℝ × ℝ) :
    TangentSpace 𝓘(ℝ, ℝ × ℝ) p ≃L[ℝ] (ℝ × ℝ) :=
  (NormedSpace.fromTangentSpace p).trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)

private noncomputable def flatCartan :
    CartanData (EM := ℝ) (EP := ℝ × ℝ) (EH := ℝ) ℝ (ℝ × ℝ) (Multiplicative ℝ) ℝ where
  proj := Prod.fst
  right := flatRight
  right_one := by intro p; simp [flatRight]
  right_mul := by intro p h k; simp [flatRight, add_assoc]
  principal := by
    intro p q
    constructor
    · intro h
      refine ⟨Multiplicative.ofAdd (q.2 - p.2), ?_, ?_⟩
      · exact Prod.ext h (by change p.2 + (q.2 - p.2) = q.2; ring)
      · intro k hk
        apply Multiplicative.toAdd.injective
        change k.toAdd = q.2 - p.2
        have hs : p.2 + k.toAdd = q.2 := congrArg Prod.snd hk
        linarith
    · rintro ⟨k, hk, _⟩
      have he := congrArg Prod.fst hk
      exact he
  proj_smooth := (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ)).contMDiff
  right_smooth := by
    change ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun ph : (ℝ × ℝ) × ℝ => (ph.1.1, ph.1.2 + ph.2))
    exact smoothProduct (by fun_prop)
  complementAction := 1
  omega := flatForm
  omega_smooth := by
    change ContMDiff (𝓘(ℝ, ℝ × ℝ).tangent) 𝓘(ℝ, ℝ × ℝ) ∞
      ((fun z : ℝ × ℝ => (z.2, z.1)) ∘
        (fun v : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) => (v.2 : ℝ × ℝ)))
    exact ((show ContDiff ℝ ∞ (fun z : ℝ × ℝ => (z.2, z.1)) by fun_prop).contMDiff).comp
      (contMDiff_snd_tangentBundle_modelSpace _ _)
  omega_equiv := by
    intro p h v
    have hconj : (fun k : Multiplicative ℝ => h⁻¹ * k * h) = id := by
      funext k
      simp [mul_comm]
    rw [hconj, mfderiv_id]
    have hr : (fun q : ℝ × ℝ => flatRight q h) =
        fun q => q + ((0 : ℝ), h.toAdd) := by
      funext q
      exact Prod.ext (add_zero _).symm rfl
    erw [hr, mfderiv_eq_fderiv, ((hasFDerivAt_id p).add_const ((0 : ℝ), h.toAdd)).fderiv]
    rfl
  omega_fund := by
    intro p a
    change flatForm p (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun t : ℝ => (p.1, p.2 + t)) 0 a) = (a, 0)
    erw [mfderiv_eq_fderiv, ((hasFDerivAt_const p.1 (0 : ℝ)).prodMk
      ((hasFDerivAt_id (0 : ℝ)).const_add p.2)).fderiv]
    rfl
  vertical := by
    intro p v
    rw [mfderiv_eq_fderiv, fderiv_fst]
    rfl

private noncomputable def expRepresentation : Representation (EH := ℝ) (Multiplicative ℝ) ℝ where
  act h := Real.exp h.toAdd • ContinuousLinearMap.id ℝ ℝ
  act_one v := by simp
  act_mul h k v := by simp [Real.exp_add, smul_eq_mul, mul_assoc]
  smooth := by
    change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun hv : ℝ × ℝ => Real.exp hv.1 * hv.2)
    exact smoothProduct (by fun_prop)

private noncomputable def tensor (p : ℝ × ℝ) : ℝ := Real.exp (-p.2)

private def gauge (x : ℝ) : ℝ × ℝ := (x, x)

private lemma tensorSmooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ tensor :=
  (show ContDiff ℝ ∞ tensor by unfold tensor; fun_prop).contMDiff

private lemma tensorEquivariant (p : ℝ × ℝ) (h : Multiplicative ℝ) :
    tensor (flatCartan.right p h) = expRepresentation.act h⁻¹ (tensor p) := by
  change Real.exp (-(p.2 + h.toAdd)) = Real.exp (-h.toAdd) * Real.exp (-p.2)
  rw [neg_add, Real.exp_add, mul_comm]

private lemma gaugeSmooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ gauge :=
  (show ContDiff ℝ ∞ gauge by unfold gauge; fun_prop).contMDiff

/-- At zero the gauge tangent is (1, 1), so its vertical coordinate is one. -/
private lemma gaugeTangent :
    (flatCartan.omega (gauge 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) gauge 0 (1 : ℝ))).1 =
      (1 : ℝ) := by
  erw [mfderiv_eq_fderiv, ((hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ))).fderiv]
  rfl

/-- The infinitesimal exponential character evaluates to one on unit input. -/
private lemma correctionAtZero :
    infinitesimal expRepresentation (1 : ℝ) (tensor (gauge 0)) = 1 := by
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => Real.exp t * Real.exp (-(0 : ℝ)))
    0 (1 : ℝ) = (1 : ℝ)
  simp only [neg_zero, Real.exp_zero, mul_one, mfderiv_eq_fderiv]
  rw [(Real.hasDerivAt_exp (0 : ℝ)).hasFDerivAt.fderiv]
  exact (ContinuousLinearMap.toSpanSingleton_apply_one ℝ (Real.exp 0)).trans Real.exp_zero

end OMA.P_mo_286737

open OMA.P_mo_286737
open scoped OMA.P_mo_286737

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286737.main) := by
  intro claim
  have agreement := claim flatCartan expRepresentation tensor tensorSmooth tensorEquivariant
    gauge gaugeSmooth (fun _ => rfl) (0 : ℝ) (1 : ℝ)
  have signs := agreement.1.symm.trans agreement.2
  erw [gaugeTangent, correctionAtZero] at signs
  have different (d : ℝ) : d + 1 ≠ d - 1 := by
    have below : d - 1 < d := sub_lt_self d zero_lt_one
    have above : d < d + 1 := lt_add_of_pos_right d zero_lt_one
    exact (below.trans above).ne.symm
  exact different _ signs
