import OMAStatements.S_mo_194847
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_194847.main := by
  intro 𝕜 E ι _ _ _ _ c A v hv hc i j hij z hz
  classical
  unfold OMA.S_mo_194847.IsETF at hv ⊢
  obtain ⟨h1, h2, h3⟩ := hv
  have hwn : ‖inner 𝕜 (v i) (v j)‖ = c := h2 i j hij
  have hw0 : inner 𝕜 (v i) (v j) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hwn
    linarith
  let u : ι → 𝕜 := fun k => if k = j then z / inner 𝕜 (v i) (v j) else 1
  have huj : u j = z / inner 𝕜 (v i) (v j) := by simp [u]
  have hu1 : ∀ k, k ≠ j → u k = 1 := by
    intro k hk
    simp [u, hk]
  have hu : ∀ k, ‖u k‖ = 1 := by
    intro k
    by_cases hk : k = j
    · rw [hk, huj, norm_div, hz, hwn]
      exact div_self (ne_of_gt hc)
    · rw [hu1 k hk, norm_one]
  refine ⟨u, hu, hu1, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k
    beta_reduce
    rw [norm_smul, hu k, h1 k, one_mul]
  · intro a b hab
    beta_reduce
    rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj, hu a, hu b,
      one_mul, one_mul]
    exact h2 a b hab
  · intro x
    rw [← h3 x]
    refine Finset.sum_congr rfl fun k _ => ?_
    beta_reduce
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, hu k, one_mul]
  · rw [hu1 i hij, huj, one_smul, inner_smul_right]
    exact div_mul_cancel₀ z hw0
