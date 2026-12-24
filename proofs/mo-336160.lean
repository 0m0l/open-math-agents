import OMAStatements.S_mo_336160
import Mathlib
-- Credit: @pankajarm

namespace OMA.X174w6A

open OMA.S_mo_336160

theorem span2 (v1 v2 : Rat × Rat × Rat) : ∃ w : Rat × Rat × Rat,
    ∀ c1 c2 : Rat,
      (c1 * v1.1 + c2 * v2.1, c1 * v1.2.1 + c2 * v2.2.1, c1 * v1.2.2 + c2 * v2.2.2) ≠ w := by
  by_contra hc
  push Not at hc
  let L : (Rat × Rat) →ₗ[Rat] (Rat × Rat × Rat) :=
    (LinearMap.fst Rat Rat Rat).smulRight v1 + (LinearMap.snd Rat Rat Rat).smulRight v2
  have hs : LinearMap.range L = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro w
    obtain ⟨c1, c2, h⟩ := hc w
    refine ⟨(c1, c2), ?_⟩
    rw [← h]
    obtain ⟨a1, a2, a3⟩ := v1
    obtain ⟨b1, b2, b3⟩ := v2
    simp [L]
  have h1 := LinearMap.finrank_range_le L
  rw [hs, finrank_top] at h1
  simp at h1

theorem sol : type_of% @OMA.S_mo_336160.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, span2, ?_⟩, ?_⟩
  · intro u s; simp only [onCone, chart0]; ring
  · intro r w; simp only [onCone, chart1]; ring
  · intro u s hs
    simp only [glue10, glue01, chart1, chart0, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> (try field_simp) <;> trivial
  · intro r w hr
    simp only [glue10, glue01, chart1, chart0, Prod.mk.injEq]
    refine ⟨⟨inv_inv r, ?_⟩, ?_, ?_, ?_⟩ <;> (try field_simp) <;> trivial
  · rintro ⟨x, y, z⟩ hp hne
    simp only [onCone] at hp
    by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := by nlinarith [sq_nonneg y]
      subst hy
      have hz : z ≠ 0 := by rintro rfl; exact hne rfl
      right
      refine ⟨hz, fun r w => ?_⟩
      simp only [chart1, Prod.mk.injEq, zero_div]
      constructor
      · rintro ⟨_, h2, h3⟩
        subst h3
        exact ⟨by simpa [hz] using h2, rfl⟩
      · rintro ⟨rfl, rfl⟩; simp
    · left
      refine ⟨hx, fun u s => ?_⟩
      simp only [chart0, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, h2, _⟩
        exact ⟨rfl, by field_simp; linarith⟩
      · rintro ⟨rfl, rfl⟩
        refine ⟨rfl, by field_simp, ?_⟩
        field_simp
        first | linear_combination hp | linear_combination -hp | linear_combination 2*hp | linear_combination -2*hp | linear_combination u*hp | linear_combination -u*hp
  · intro u s
    simp only [chart0, Prod.mk.injEq]
    constructor
    · rintro ⟨h, _⟩; exact h
    · rintro rfl; simp
  · intro r w
    simp only [chart1, Prod.mk.injEq]
    constructor
    · rintro ⟨_, _, h⟩; exact h
    · rintro rfl; simp
  · refine ⟨by simp [chart0], by simp [chart0], ?_⟩
    intro t ht u s h
    simp only [chart0, Prod.mk.injEq] at h
    obtain ⟨rfl, h2, _⟩ := h
    exact ⟨rfl, by simpa [ht] using h2⟩
  · intro v; simp [isTangent, coneGrad]
  · rintro ⟨x, y, z⟩ _ hne
    refine ⟨(z, -(2 * y), x), ?_⟩
    simp only [isTangent, coneGrad]
    intro h
    apply hne
    have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hz : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    simp [hx, hy, hz]
  · intros; omega

end OMA.X174w6A

theorem OMA.solution : type_of% @OMA.S_mo_336160.main := OMA.X174w6A.sol
