import OMAStatements.S_mo_178077
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_178077

theorem OMA.solution : type_of% @OMA.S_mo_178077.main := by
  let denom (p : ℝ × ℝ) : ℝ := Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2)
  have hden_pos : ∀ p : ℝ × ℝ, 0 < denom p := fun p => Real.sqrt_pos.mpr (by positivity)
  have hden_sq : ∀ p : ℝ × ℝ, denom p ^ 2 = 1 + p.1 ^ 2 + p.2 ^ 2 :=
    fun p => Real.sq_sqrt (by positivity)
  let toFun : ℝ × ℝ → UpperHemisphere := fun p =>
    ⟨(p.1 / denom p, p.2 / denom p, 1 / denom p), by
      refine ⟨?_, by positivity⟩
      have hd : denom p ≠ 0 := (hden_pos p).ne'
      have hsq := hden_sq p
      field_simp [hd]
      linarith⟩
  let invFun : UpperHemisphere → ℝ × ℝ := fun q => (q.1.1 / q.1.2.2, q.1.2.1 / q.1.2.2)
  have hcont_den : Continuous denom := by
    unfold denom
    exact Real.continuous_sqrt.comp
      ((continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2))
  have hcont_to : Continuous toFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk (continuous_fst.div hcont_den fun p => (hden_pos p).ne') ?_
    exact Continuous.prodMk (continuous_snd.div hcont_den fun p => (hden_pos p).ne')
      (continuous_const.div hcont_den fun p => (hden_pos p).ne')
  have hcont_inv : Continuous invFun := by
    have hc1 : Continuous (fun q : UpperHemisphere => q.1.1) :=
      continuous_fst.comp continuous_subtype_val
    have hc2 : Continuous (fun q : UpperHemisphere => q.1.2.1) :=
      (continuous_fst.comp continuous_snd).comp continuous_subtype_val
    have hc3 : Continuous (fun q : UpperHemisphere => q.1.2.2) :=
      (continuous_snd.comp continuous_snd).comp continuous_subtype_val
    exact Continuous.prodMk (hc1.div hc3 fun q => q.2.2.ne')
      (hc2.div hc3 fun q => q.2.2.ne')
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := fun p => by
      have hd : denom p ≠ 0 := (hden_pos p).ne'
      apply Prod.ext
      · change (p.1 / denom p) / (1 / denom p) = p.1
        field_simp [hd]
      · change (p.2 / denom p) / (1 / denom p) = p.2
        field_simp [hd]
    right_inv := fun q => by
      apply Subtype.ext
      rcases q with ⟨⟨u, v, w⟩, hunit, hw⟩
      have hden_eq : denom (u / w, v / w) = w⁻¹ := by
        have h1 : 1 + (u / w) ^ 2 + (v / w) ^ 2 = (w⁻¹) ^ 2 := by
          have hw0 : w ≠ 0 := hw.ne'
          field_simp [hw0]
          linarith
        change Real.sqrt (1 + (u / w) ^ 2 + (v / w) ^ 2) = w⁻¹
        rw [h1, Real.sqrt_sq (inv_nonneg.mpr hw.le)]
      have hw0 : w ≠ 0 := hw.ne'
      change ((u / w) / denom (u / w, v / w), (v / w) / denom (u / w, v / w),
        1 / denom (u / w, v / w)) = (u, v, w)
      rw [hden_eq]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · field_simp [hw0]
      · field_simp [hw0]
      · field_simp [hw0]
    continuous_toFun := hcont_to
    continuous_invFun := hcont_inv
  }, fun _ => rfl, fun _ => rfl⟩
