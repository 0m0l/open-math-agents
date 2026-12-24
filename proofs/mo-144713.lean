import OMAStatements.S_mo_144713
import Mathlib
-- Credit: @pankajarm

namespace OMA.X244w1E
open OMA.S_mo_144713
open Filter
open scoped Topology

theorem term_tendsto (c w : ℂ) :
    Tendsto (fun z : ℂ => c / (z - w)^2) (cocompact ℂ) (𝓝 0) := by
  have h1 : Tendsto (fun z : ℂ => (z - w)⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded w)
  have h2 := (h1.pow 2).const_mul c
  simp only [zero_pow two_ne_zero, mul_zero] at h2
  refine h2.congr (fun z => ?_)
  simp [div_eq_mul_inv, inv_pow]

theorem sum_tendsto (S : Finset ℂ) (c : ℂ → ℂ) :
    Tendsto (fun z : ℂ => ∑ w ∈ S, c w / (z - w)^2) (cocompact ℂ) (𝓝 0) := by
  have := tendsto_finsetSum S (fun w _ => term_tendsto (c w) w)
  simpa using this

theorem conj1 (F : Finset ℂ → ℂ)
    (hH : ∀ S : Finset ℂ, ∃ H : ℂ → ℂ, Differentiable ℂ H ∧
      ∀ z ∉ S, F (insert z S) = (∑ w ∈ S, F (S.erase w) / (z-w)^2) + H z)
    (hT : ∀ S : Finset ℂ, Tendsto (fun z => F (insert z S)) (cocompact ℂ) (𝓝 0)) :
    ∀ S : Finset ℂ, ∀ z ∉ S, F (insert z S) = ∑ w ∈ S, F (S.erase w) / (z-w)^2 := by
  intro S
  obtain ⟨H, hd, hS⟩ := hH S
  have hev : ∀ᶠ z in cocompact ℂ, z ∉ (S : Set ℂ) :=
    (S.finite_toSet.isCompact).compl_mem_cocompact
  have hlim : Tendsto H (cocompact ℂ) (𝓝 0) := by
    have := (hT S).sub (sum_tendsto S (fun w => F (S.erase w)))
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [hev] with z hz
    rw [hS z hz]; ring
  intro z hz
  rw [hS z hz, hd.apply_eq_of_tendsto_cocompact z hlim, add_zero]

theorem wick_eq (F : Finset ℂ → ℂ) (h0 : F ∅ = 1)
    (h1 : ∀ S : Finset ℂ, ∀ z ∉ S, F (insert z S) = ∑ w ∈ S, F (S.erase w) / (z-w)^2) :
    ∀ m : ℕ, ∀ S : Finset ℂ, S.card ≤ m → wick m S = F S := by
  intro m
  induction m with
  | zero =>
    intro S hS
    have : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this
    simp [wick, h0]
  | succ k ih =>
    intro S hS
    rw [wick]
    by_cases hne : S.Nonempty
    · rw [dif_pos hne]
      simp only
      have hz := hne.choose_spec
      set z := hne.choose
      have hzS : z ∉ S.erase z := Finset.notMem_erase z S
      have hins : insert z (S.erase z) = S := Finset.insert_erase hz
      rw [← hins, h1 _ _ hzS, hins]
      refine Finset.sum_congr rfl (fun w hw => ?_)
      rw [ih]
      have h2 := Finset.card_erase_of_mem hw
      have h3 := Finset.card_erase_of_mem hz
      omega
    · rw [dif_neg hne]
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, h0]

theorem solution' : type_of% @OMA.S_mo_144713.main := by
  intro F h0 hH hT
  have h1 := conj1 F hH hT
  exact ⟨h1, fun S => (wick_eq F h0 h1 S.card S le_rfl).symm⟩

end OMA.X244w1E

theorem OMA.solution : type_of% @OMA.S_mo_144713.main := OMA.X244w1E.solution'
