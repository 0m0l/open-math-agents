import OMAStatements.S_mo_359235
import Mathlib
-- Credit: @pankajarm
open Topology

namespace OMA.X286W2C

noncomputable def logHomeo : (Set.Ioi (0:ℝ)) ≃ₜ ℝ where
  toFun r := Real.log r.1
  invFun x := ⟨Real.exp x, Real.exp_pos x⟩
  left_inv r := by ext; simp [Real.exp_log r.2]
  right_inv x := by simp
  continuous_toFun := by
    exact Real.continuousOn_log.comp_continuous continuous_subtype_val
      (fun r => ne_of_gt (show (0:ℝ) < r.1 from r.2))
  continuous_invFun := by fun_prop

noncomputable def Fm (p : OMA.S_mo_359235.Punctured) :
    OMA.S_mo_359235.Sphere3 × AddCircle (1 : ℝ) :=
  ((homeomorphUnitSphereProd OMA.S_mo_359235.Plane p).1,
    ((Real.log ‖p.val‖ : ℝ) : AddCircle (1:ℝ)))

theorem Fm_open : IsOpenQuotientMap Fm := by
  have h1 : IsOpenQuotientMap (fun r : Set.Ioi (0:ℝ) => ((logHomeo r : ℝ) : AddCircle (1:ℝ))) :=
    (QuotientAddGroup.isOpenQuotientMap_mk).comp logHomeo.isOpenQuotientMap
  have h2 := (IsOpenQuotientMap.id.prodMap h1).comp
    (homeomorphUnitSphereProd OMA.S_mo_359235.Plane).isOpenQuotientMap
  convert h2 using 1
  funext p
  refine Prod.ext rfl ?_
  show ((Real.log ‖p.val‖ : ℝ) : AddCircle (1:ℝ)) =
    ((Real.log ((homeomorphUnitSphereProd OMA.S_mo_359235.Plane p).2 : ℝ) : ℝ) : AddCircle (1:ℝ))
  rw [homeomorphUnitSphereProd_apply_snd_coe]

theorem Fm_eq (p q : OMA.S_mo_359235.Punctured) :
    Fm p = Fm q ↔ ∃ n : ℤ, p.val = Real.exp (n : ℝ) • q.val := by
  have hp : p.val ≠ 0 := p.2
  have hq : q.val ≠ 0 := q.2
  have np : 0 < ‖p.val‖ := norm_pos_iff.2 hp
  have nq : 0 < ‖q.val‖ := norm_pos_iff.2 hq
  have key : Fm p = Fm q ↔ (‖p.val‖⁻¹ • p.val = ‖q.val‖⁻¹ • q.val ∧
      ∃ n : ℤ, (n : ℝ) = Real.log ‖p.val‖ - Real.log ‖q.val‖) := by
    unfold Fm
    rw [Prod.mk.injEq, Subtype.ext_iff, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_fst_coe]
    apply and_congr Iff.rfl
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
    simp
  rw [key]
  constructor
  · rintro ⟨h1, n, hn⟩
    refine ⟨n, ?_⟩
    have he : Real.exp (n:ℝ) = ‖p.val‖ / ‖q.val‖ := by
      rw [hn, Real.exp_sub, Real.exp_log np, Real.exp_log nq]
    rw [he]
    have : p.val = ‖p.val‖ • (‖p.val‖⁻¹ • p.val) := by
      rw [smul_smul, mul_inv_cancel₀ np.ne', one_smul]
    conv_lhs => rw [this]
    rw [h1, smul_smul, div_eq_mul_inv]
  · rintro ⟨n, hn⟩
    have hnorm : ‖p.val‖ = Real.exp n * ‖q.val‖ := by
      rw [hn, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine ⟨?_, n, ?_⟩
    · rw [hnorm, hn, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne',
        mul_one]
    · rw [hnorm, Real.log_mul (Real.exp_pos _).ne' nq.ne', Real.log_exp]; ring

theorem fin1 : Module.finrank ℚ (ℤ →+ ℚ) = 1 := by
  let e : ℚ ≃ₗ[ℚ] (ℤ →+ ℚ) :=
    { zmultiplesAddHom ℚ with
      map_smul' := fun c x => by
        ext
        simp [zmultiplesAddHom] }
  rw [← e.finrank_eq, Module.finrank_self]

theorem solve : type_of% @OMA.S_mo_359235.main := by
  refine ⟨?_, ?_, ?_, ⟨Fm, Fm_open, Fm_eq⟩, ?_⟩
  · intro p
    by_contra h
    push Not at h
    exact p.2 (Prod.ext h.1 h.2)
  · intro p hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold OMA.S_mo_359235.chartX
      fun_prop (disch := exact hp)
    · ext <;> simp [OMA.S_mo_359235.chartX, OMA.S_mo_359235.undoX] <;> field_simp
    · intro a ha
      have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast ha
      ext <;> simp [OMA.S_mo_359235.chartX, Complex.real_smul] <;> field_simp
    · intro h2
      refine ⟨?_, ?_⟩
      · ext <;> simp [OMA.S_mo_359235.chartX, OMA.S_mo_359235.switchChart] <;> field_simp
      · unfold OMA.S_mo_359235.switchChart
        have : (OMA.S_mo_359235.chartX p).1 ≠ 0 := by
          simp [OMA.S_mo_359235.chartX, hp, h2]
        fun_prop (disch := exact this)
  · intro p hp
    refine ⟨?_, ?_⟩
    · unfold OMA.S_mo_359235.undoX
      fun_prop
    · ext <;> simp [OMA.S_mo_359235.chartX, OMA.S_mo_359235.undoX] <;> field_simp
  · rintro ⟨k, hk⟩
    rw [fin1] at hk
    omega

end OMA.X286W2C

theorem OMA.solution : type_of% @OMA.S_mo_359235.main := OMA.X286W2C.solve
