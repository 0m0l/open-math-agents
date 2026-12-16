import OMAStatements.S_mo_501691
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_501691.main := by
  intro A _ _ _ x hx
  have h1 := mul_neg_geom_series x hx
  have h2 := geom_series_mul_neg x hx
  exact ⟨summable_geometric_of_norm_lt_one hx, ⟨⟨1 - x, ∑' n : ℕ, x ^ n, h1, h2⟩, rfl⟩, h1, h2⟩
