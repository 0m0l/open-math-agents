import OMAStatements.S_mo_321684
import Mathlib

noncomputable def YT (x : OMA.S_mo_321684.U) : OMA.S_mo_321684.V ≃ₗ[ℂ] OMA.S_mo_321684.V where
  toFun v := (v.1 + v.2 / x.val, v.2)
  invFun v := (v.1 - v.2 / x.val, v.2)
  map_add' v w := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add]; ring
    · simp
  map_smul' c v := by
    ext
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring
    · simp
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321684.main) := by
  intro H
  have hc1 : Continuous (fun p : OMA.S_mo_321684.U × OMA.S_mo_321684.V => YT p.1 p.2) := by
    have : Continuous (fun p : OMA.S_mo_321684.U × OMA.S_mo_321684.V =>
        ((p.2.1 + p.2.2 / p.1.val, p.2.2) : ℂ × ℂ)) :=
      (continuous_snd.fst.add (continuous_snd.snd.div (continuous_subtype_val.comp continuous_fst)
        (fun p => p.1.2))).prodMk continuous_snd.snd
    exact this
  have hc2 : Continuous (fun p : OMA.S_mo_321684.U × OMA.S_mo_321684.V => (YT p.1).symm p.2) := by
    have : Continuous (fun p : OMA.S_mo_321684.U × OMA.S_mo_321684.V =>
        ((p.2.1 - p.2.2 / p.1.val, p.2.2) : ℂ × ℂ)) :=
      (continuous_snd.fst.sub (continuous_snd.snd.div (continuous_subtype_val.comp continuous_fst)
        (fun p => p.1.2))).prodMk continuous_snd.snd
    exact this
  obtain ⟨a, b, ha, hb, h2, hT⟩ := H YT hc1 hc2
    (fun x z => by show ((z + 0 / x.val, 0) : ℂ × ℂ) = (z, 0); simp)
    (fun x v => rfl)
  let h : ℂ → ℂ := fun x => (b x 1).1 - (a x 1).1
  have hcont : Continuous h :=
    ((hb.comp (continuous_id.prodMk continuous_const)).fst).sub
      ((ha.comp (continuous_id.prodMk continuous_const)).fst)
  have heq : ∀ x : ℂ, x ≠ 0 → h x = x⁻¹ := by
    intro x hx
    have e := congrArg Prod.fst (hT ⟨x, hx⟩ 1)
    have e2 : ((a x 1).1 + (a x 1).2 / x : ℂ) = (b x 1).1 := e
    rw [(h2 x 1).1] at e2
    show (b x 1).1 - (a x 1).1 = x⁻¹
    rw [← e2]; ring
  have t1 : Filter.Tendsto h (nhdsWithin 0 {0}ᶜ) (nhds (h 0)) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have t2 : Filter.Tendsto (fun x => ‖h x‖) (nhdsWithin (0:ℂ) {0}ᶜ) Filter.atTop := by
    refine (tendsto_norm_inv_nhdsNE_zero_atTop (α := ℂ)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [heq x hx]
  exact not_tendsto_nhds_of_tendsto_atTop t2 _ t1.norm
