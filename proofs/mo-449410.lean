import OMAStatements.S_mo_449410
import Mathlib

namespace OMA.W2294

open OMA.S_mo_449410

theorem aux : type_of% @OMA.S_mo_449410.main := by
  intro n p q hp hq i j k hij hik hjk h
  have hpn : ∀ x y : Fin n, x ≠ y → p x - p y ≠ 0 := fun x y hxy => sub_ne_zero.2 (hp.ne hxy)
  have hqn : ∀ x y : Fin n, x ≠ y → q x - q y ≠ 0 := fun x y hxy => sub_ne_zero.2 (hq.ne hxy)
  set u : ℂ := (p i - p k) * (q j - q k) with hu
  set v : ℂ := (q i - q k) * (p j - p k) with hv
  have hu0 : u ≠ 0 := mul_ne_zero (hpn _ _ hik) (hqn _ _ hjk)
  have hv0 : v ≠ 0 := mul_ne_zero (hqn _ _ hik) (hpn _ _ hjk)
  set α : ℂ := u - v with hα
  set β : ℂ := v * q j - u * q i with hβ
  set γ : ℂ := v * p i - u * p j with hγ
  set δ : ℂ := u * p j * q i - v * p i * q j with hδ
  have hdet : α * δ - β * γ = u * v * (p i - p j) * (q i - q j) := by
    simp only [hα, hβ, hγ, hδ]; ring
  have hdet0 : α * δ - β * γ ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu0 hv0) (hpn _ _ hij)) (hqn _ _ hij)
  have key : ∀ l, α * p l * q l + β * p l + γ * q l + δ = 0 := by
    intro l
    by_cases hli : l = i
    · rw [hli]; simp only [hα, hβ, hγ, hδ]; ring
    by_cases hlj : l = j
    · rw [hlj]; simp only [hα, hβ, hγ, hδ]; ring
    by_cases hlk : l = k
    · rw [hlk]; simp only [hα, hβ, hγ, hδ, hu, hv]; ring
    have e := h l hli hlj hlk
    unfold cr at e
    rw [div_eq_div_iff (mul_ne_zero (hpn _ _ (Ne.symm hli)) (hpn _ _ hjk))
      (mul_ne_zero (hqn _ _ (Ne.symm hli)) (hqn _ _ hjk))] at e
    simp only [hα, hβ, hγ, hδ, hu, hv]
    linear_combination e
  refine ⟨-β, -δ, α, γ, ?_, fun l => ?_⟩
  · intro h0; apply hdet0; linear_combination h0
  · have hden : α * p l + γ ≠ 0 := by
      intro h0
      apply hdet0
      have h1 : β * p l + δ = 0 := by linear_combination key l - q l * h0
      linear_combination α * h1 - β * h0
    refine ⟨hden, ?_⟩
    rw [eq_div_iff hden]
    linear_combination key l

end OMA.W2294

theorem OMA.solution : type_of% @OMA.S_mo_449410.main := OMA.W2294.aux
