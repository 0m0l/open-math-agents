import OMAStatements.S_mo_476350

/-!
Source: https://mathoverflow.net/questions/476350
Credit: @Kay0k1

One-dimensional divergence form: differentiable flux and nonvanishing differentiable coefficient recover a second derivative with an explicit formula. Pointwise classical case only.
-/

open OMA.S_mo_476350

theorem OMA.solution : type_of% @OMA.S_mo_476350.main := by
  intro u a x f b ha h da df
  apply (df.div da ha).congr_of_eventuallyEq
  filter_upwards [h.continuousAt.eventually_ne ha] with y hy
  exact (mul_div_cancel_left₀ _ hy).symm
