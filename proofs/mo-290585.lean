import OMAStatements.S_mo_290585
import Mathlib

open Matrix Filter Topology OMA.S_mo_290585

theorem OMA.solution : type_of% @OMA.S_mo_290585.main := by
  classical
  intro n k d U W C
  have key (A : Matrix (Fin n) (Fin n) ℝ) :
      (A + Aᴴ).PosSemidef ↔ ∀ x, 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
    rw [posSemidef_iff_dotProduct_mulVec, and_iff_right (isHermitian_add_transpose_self A)]
    simp [star_trivial, add_mulVec, dotProduct_transpose_mulVec]
  simp_rw [key]
  constructor
  · intro h p x
    let e (j : Fin (k+1)) (i : Fin (d j)) : ℝ := if i = p j then 1 else 0
    let f (t : ℝ) := ∑ q : Path d, (∏ j, (e j (q j) + t)) *
      (x ⬝ᵥ ((pathMatrix U W C q) *ᵥ x))
    have hc : Continuous f := by unfold f; fun_prop
    have hn : 0 ≤ f 0 := by
      apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)))
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact h (fun j i ↦ e j i + t) (fun j i => add_pos_of_nonneg_of_pos (by dsimp [e]; split <;> norm_num) ht) x
    simpa [f, e, Fintype.prod_ite_zero, ← funext_iff] using hn
  · intro h D hD x
    exact Finset.sum_nonneg fun p _ ↦ mul_nonneg
      (Finset.prod_nonneg fun j _ ↦ (hD j (p j)).le) (h p x)

