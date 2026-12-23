import OMAStatements.S_mo_307478

open OMA.S_mo_307478
open scoped Classical

private theorem scaled_discriminant (u c d : K) :
    (model u c d).Δ = -4096 * u ^ 6 * (c ^ 3 + 27 * d ^ 2) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, model]
  ring

private theorem scaled_equation (u c d x y : K) (hu : u ≠ 0) :
    u * y ^ 2 = 4 * x ^ 3 + c * x + d ↔
      (model u c d).Equation (4 * u * x) (4 * u ^ 2 * y) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  have h : 16 * u ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hu)
  rw [← mul_right_inj' h]
  simp only [model]
  ring_nf

theorem OMA.solution : type_of% @OMA.S_mo_307478.main := by
  intro A a b hA hab u c d W
  have hu : u ≠ 0 := RatFunc.algebraMap_ne_zero hA
  have hcd : c ^ 3 + 27 * d ^ 2 ≠ 0 := by
    have h : algebraMap ℂ K (a ^ 3 + 27 * b ^ 2) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap ℂ K).injective).mpr hab
    simpa only [map_add, map_mul, map_ofNat, map_pow, c, d] using h
  have hd : W.Δ ≠ 0 := by
    rw [show W = model u c d from rfl, scaled_discriminant]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hu)) hcd
  let scale := Equiv.prodCongr
    (Equiv.mulLeft₀ (4 * u) (mul_ne_zero (by norm_num) hu))
    (Equiv.mulLeft₀ (4 * u ^ 2) (mul_ne_zero (by norm_num) (pow_ne_zero _ hu)))
  have compat (p : K × K) :
      u * p.2 ^ 2 = 4 * p.1 ^ 3 + c * p.1 + d ↔
        W.Nonsingular (scale p).1 (scale p).2 :=
    (scaled_equation u c d p.1 p.2 hu).trans (W.equation_iff_nonsingular_of_Δ_ne_zero hd)
  let affine : Solutions u c d ≃ {p : K × K // W.Nonsingular p.1 p.2} :=
    scale.subtypeEquiv compat
  let e : Option (Solutions u c d) ≃ W.Point :=
    affine.optionCongr.trans W.nonsingularPointEquiv.symm
  exact ⟨hd, e.addCommGroup, e.addEquiv, rfl, fun p => ⟨(compat p.val).mp p.property, rfl⟩⟩
