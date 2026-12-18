import OMAStatements.S_mo_429024
import Mathlib
-- Credit: @pankajarm
namespace OMA.X217w8B

theorem L_apply {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} (X Xstar : Fin m → (H →ₗ[ℝ] H)) (u : H) :
    (∑ i : Fin m, (Xstar i).comp (X i)) u = ∑ i : Fin m, Xstar i (X i u) := by
  rw [LinearMap.sum_apply]; rfl

theorem key {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} (X Xstar : Fin m → (H →ₗ[ℝ] H))
    (hadj : ∀ i u v, inner ℝ (X i u) v = inner ℝ u (Xstar i v)) (u v : H) :
    inner ℝ ((∑ i : Fin m, (Xstar i).comp (X i)) u) v = ∑ i : Fin m, inner ℝ (X i u) (X i v) := by
  rw [L_apply, sum_inner]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [real_inner_comm, ← hadj, real_inner_comm]

end OMA.X217w8B

theorem OMA.solution : type_of% @OMA.S_mo_429024.main := by
  intro H _ _ m X Xstar hadj L
  have hk := OMA.X217w8B.key X Xstar hadj
  have h2 : ∀ u, inner ℝ (L u) u = ∑ i : Fin m, ‖X i u‖ ^ 2 := by
    intro u
    rw [hk]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact real_inner_self_eq_norm_sq _
  have h3 : ∀ u, 0 ≤ inner ℝ (L u) u := by
    intro u; rw [h2]; positivity
  refine ⟨?_, fun u => ⟨h2 u, h3 u⟩, ?_⟩
  · intro u v
    rw [hk, real_inner_comm (L v) u, hk]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact real_inner_comm _ _
  · intro lam u hu hL
    have := h3 u
    rw [hL, real_inner_smul_left, real_inner_self_eq_norm_sq] at this
    have hpos : 0 < ‖u‖ ^ 2 := by positivity
    exact nonneg_of_mul_nonneg_left this hpos
