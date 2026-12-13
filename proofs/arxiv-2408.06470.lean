import OMAStatements.S_arxiv_2408_06470
import Mathlib

namespace OMA.P_arxiv_2408_06470

open NormedSpace

lemma young_key (q L α e w : ℝ) (hq : 1 < q) (hα : 0 < α) (hL : 0 ≤ L) (he : 0 ≤ e)
    (hw : 0 ≤ w) :
    L * e * w ≤ α / 2 * e ^ q +
      (1 / (q / (q - 1))) * (2 / (q * α)) ^ (1 / (q - 1)) * L ^ (q / (q - 1)) *
        w ^ (q / (q - 1)) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  set d : ℝ := q * α / 2 with hd
  have hd0 : 0 < d := by positivity
  have hY := Real.young_inequality_of_nonneg (a := d ^ (1 / q) * e)
    (b := d ^ (-(1 / q)) * (L * w)) (p := q) (q := q / (q - 1))
    (by positivity) (by positivity) ((Real.holderConjugate_iff_eq_conjExponent hq).2 rfl)
  have h1 : d ^ (1 / q) * e * (d ^ (-(1 / q)) * (L * w)) = L * e * w := by
    have : d ^ (1 / q) * d ^ (-(1 / q)) = 1 := by
      rw [← Real.rpow_add hd0]; simp
    calc d ^ (1 / q) * e * (d ^ (-(1 / q)) * (L * w))
        = (d ^ (1 / q) * d ^ (-(1 / q))) * (L * e * w) := by ring
      _ = L * e * w := by rw [this, one_mul]
  have h2 : (d ^ (1 / q) * e) ^ q / q = α / 2 * e ^ q := by
    rw [Real.mul_rpow (by positivity) he, ← Real.rpow_mul hd0.le]
    rw [show 1 / q * q = 1 by field_simp, Real.rpow_one, hd]
    field_simp
  have h3 : (d ^ (-(1 / q)) * (L * w)) ^ (q / (q - 1)) / (q / (q - 1)) =
      (1 / (q / (q - 1))) * (2 / (q * α)) ^ (1 / (q - 1)) * L ^ (q / (q - 1)) *
        w ^ (q / (q - 1)) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hd0.le,
      Real.mul_rpow hL hw]
    have : (2 / (q * α)) = d⁻¹ := by rw [hd]; field_simp
    rw [this, Real.inv_rpow hd0.le, ← Real.rpow_neg hd0.le]
    rw [show -(1 / q) * (q / (q - 1)) = -(1 / (q - 1)) by field_simp]
    ring
  rw [h1, h2, h3] at hY
  exact hY

theorem solution_main : type_of% @OMA.S_arxiv_2408_06470.main := by
  intro X _ _ _ _ Xh _ K Kh S _ _ _ _ _ hKS f fh ell u uh q alpha L hu huh huhS hq hα
    _ hVIh hmon hLpos hLip q' Rh C
  have huS : u ∈ S := hKS hu
  have key : ∀ vh ∈ Kh, alpha / 2 * ‖u - uh‖ ^ q - (f u - ell) (u - uh) ≤
      (f u - ell) (vh - u) + (f uh - fh uh) (uh - vh) + C * ‖vh - u‖ ^ q' := by
    intro vh hvh
    have hm := hmon u huS uh huhS
    have hd := hVIh vh hvh
    have hl : ‖f u - f uh‖ ≤ L Rh * ‖u - uh‖ :=
      hLip Rh u huS uh huhS (le_max_left _ _) (le_max_right _ _)
    have hLR : 0 < L Rh := hLpos Rh (le_trans (norm_nonneg _) (le_max_left _ _))
    have hop : (f u - f uh) (u - vh) ≤ L Rh * ‖u - uh‖ * ‖vh - u‖ := by
      calc (f u - f uh) (u - vh) ≤ ‖(f u - f uh) (u - vh)‖ := Real.le_norm_self _
        _ ≤ ‖f u - f uh‖ * ‖u - vh‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ L Rh * ‖u - uh‖ * ‖u - vh‖ :=
            mul_le_mul_of_nonneg_right hl (norm_nonneg _)
        _ = L Rh * ‖u - uh‖ * ‖vh - u‖ := by rw [norm_sub_rev u vh]
    have hy : L Rh * ‖u - uh‖ * ‖vh - u‖ ≤ alpha / 2 * ‖u - uh‖ ^ q + C * ‖vh - u‖ ^ q' :=
      young_key q (L Rh) alpha ‖u - uh‖ ‖vh - u‖ hq hα hLR.le (norm_nonneg _) (norm_nonneg _)
    simp only [ContinuousLinearMap.sub_apply, map_sub] at hm hd hop ⊢
    linarith
  have hne : ((fun vh : X => (f u - ell) (vh - u) +
      (f uh - fh uh) (uh - vh) + C * ‖vh - u‖ ^ q') '' Kh).Nonempty := ⟨_, uh, huh, rfl⟩
  have hinf := le_csInf hne (by
    rintro b ⟨vh, hvh, rfl⟩
    exact key vh hvh)
  linarith

end OMA.P_arxiv_2408_06470

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_06470.main :=
  OMA.P_arxiv_2408_06470.solution_main
