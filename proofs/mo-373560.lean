import OMAStatements.S_mo_373560
import Mathlib
namespace OMA.P_mo_373560
open OMA.S_mo_373560
theorem finrank_FT (k : Type) [Field k] (r : ℕ) :
    Module.finrank k (FreeTerm k r) = 2 * r := by
  simp [FreeTerm, Module.finrank_prod]; ring
end OMA.P_mo_373560
/-- Rank-nullity: ker a has dimension 2r₀-1, and each ker (d n) has dimension 2r - (odd) by exactness,
so every kernel is odd-dimensional, hence nonzero. -/
theorem OMA.solution : type_of% @OMA.S_mo_373560.main := by
  intro k _ r a d ha h0 hd
  have hka : Module.finrank k (LinearMap.ker a) % 2 = 1 := by
    have := LinearMap.finrank_range_add_finrank_ker a
    rw [LinearMap.range_eq_top.mpr ha, finrank_top, Module.finrank_self,
      OMA.P_mo_373560.finrank_FT] at this
    omega
  have hk : ∀ n, Module.finrank k (LinearMap.ker (d n)) % 2 = 1 := by
    intro n
    induction n with
    | zero =>
      have := LinearMap.finrank_range_add_finrank_ker (d 0)
      rw [h0, OMA.P_mo_373560.finrank_FT] at this
      omega
    | succ m ih =>
      have := LinearMap.finrank_range_add_finrank_ker (d (m+1))
      rw [hd m, OMA.P_mo_373560.finrank_FT] at this
      omega
  refine ⟨fun hinj => ?_, fun n hinj => ?_⟩
  · rw [← LinearMap.ker_eq_bot] at hinj
    rw [hinj, finrank_bot] at hka; omega
  · have := hk n
    rw [← LinearMap.ker_eq_bot] at hinj
    rw [hinj, finrank_bot] at this; omega
