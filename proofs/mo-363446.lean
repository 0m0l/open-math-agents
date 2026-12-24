import OMAStatements.S_mo_363446

/-!
Source: https://mathoverflow.net/questions/363446
Credit: @Kay0k1

Linear tame splitting step for the closed-one-form chart. Given
a differential d and a primitive operator K with dKd = d, graded estimates
with losses r and s give an explicit projection onto ker d with loss r+s,
and a unique complementary component in the image of Kd. This abstracts
the Hodge operator input; neither the analytic estimates on manifolds nor
the nonlinear tame chart and group operations are proved here.
-/

open OMA.S_mo_363446

theorem OMA.solution : type_of% @OMA.S_mo_363446.main := by
  intro E F _ _ _ _ d K p q A B r s hd sub mono pos bd bk
  let P := (LinearMap.id : E →ₗ[ℝ] E) - K.comp d
  have closed (x : E) : d (P x) = 0 := by
    change d (x - K (d x)) = 0
    rw [map_sub, hd, sub_self]
  have fixP (x : E) (hx : d x = 0) : P x = x := by
    change x - K (d x) = x
    rw [hx, map_zero, sub_zero]
  refine ⟨P, fun x => fixP _ (closed x), ?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact closed z
    · intro h
      exact ⟨x, fixP x h⟩
  · intro n x
    apply (sub n x (K (d x))).trans
    rw [add_mul, one_mul, mul_assoc]
    exact add_le_add (mono n (n+s+r) (by omega) x)
      ((bk n (d x)).trans (mul_le_mul_of_nonneg_left (bd (n+s) x) (pos n)))
  · intro x
    refine ⟨P x, ⟨closed x, x, (sub_add_cancel x (K (d x))).symm⟩, ?_⟩
    rintro y ⟨hy,z,hz⟩
    change y = x - K (d x)
    rw [hz, map_add, hy, zero_add, hd, add_sub_cancel_right]
