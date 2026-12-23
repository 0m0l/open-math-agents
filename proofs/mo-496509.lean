import OMAStatements.S_mo_496509
import Mathlib

namespace OMA496509

open OMA.S_mo_496509

def χ (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

theorem χ_add (a b : ZMod 2) : χ (a + b) = χ a * χ b := by
  fin_cases a <;> fin_cases b <;> decide

theorem two_ind (a b : ZMod 2) : 2 * (if a + b = 0 then (0 : ℤ) else 1) = 1 - χ b * χ a := by
  fin_cases a <;> fin_cases b <;> decide

theorem sgn_eq (b : ZMod 2) : (if b = 0 then (1 : ℤ) else -1) = χ b := rfl

variable {V : Type} [Fintype V] [AddCommGroup V] [Module (ZMod 2) V]

theorem char_sum (h : V →ₗ[ZMod 2] ZMod 2) (hh : h ≠ 0) : ∑ x, χ (h x) = 0 := by
  obtain ⟨x0, hx0⟩ : ∃ x0, h x0 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hh (LinearMap.ext hc)
  have h1 : h x0 = 1 := by
    have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact this _ hx0
  have hS : ∑ x, χ (h x) = ∑ x, χ (h (x + x0)) :=
    (Fintype.sum_equiv (Equiv.addRight x0) _ _ (fun x => rfl)).symm
  have hS2 : ∑ x, χ (h (x + x0)) = -∑ x, χ (h x) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [map_add, h1, χ_add]
    simp [χ]
  linarith

theorem group (m : ℕ) (l : Fin m → V →ₗ[ZMod 2] ZMod 2) (b : Fin m → ZMod 2)
    [Fintype (V →ₗ[ZMod 2] ZMod 2)] (x : V) :
    ∑ f : V →ₗ[ZMod 2] ZMod 2, signedMultiplicity l b f * χ (f x) =
      ∑ i, χ (b i) * χ (l i x) := by
  classical
  simp only [signedMultiplicity, Finset.sum_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (l i)]
  · simp [sgn_eq]
  · intro f _ hf
    simp [Ne.symm hf]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem two_weight (m : ℕ) (l : Fin m → V →ₗ[ZMod 2] ZMod 2) (b : Fin m → ZMod 2)
    [Fintype (V →ₗ[ZMod 2] ZMod 2)] (x : V) :
    2 * weight l b x = m - ∑ f : V →ₗ[ZMod 2] ZMod 2, signedMultiplicity l b f * χ (f x) := by
  rw [group, weight, Finset.mul_sum]
  simp only [two_ind]
  rw [Finset.sum_sub_distrib]
  simp

end OMA496509

open OMA.S_mo_496509 OMA496509 in
theorem OMA.solution : type_of% @OMA.S_mo_496509.main := by
  intro V _ _ _ m l₀ l₁ b₀ b₁
  classical
  have : Finite (V →ₗ[ZMod 2] ZMod 2) :=
    Finite.of_injective (fun f : V →ₗ[ZMod 2] ZMod 2 => (f : V → ZMod 2)) DFunLike.coe_injective
  letI := Fintype.ofFinite (V →ₗ[ZMod 2] ZMod 2)
  constructor
  · intro hw g
    set d : (V →ₗ[ZMod 2] ZMod 2) → ℤ := fun f => signedMultiplicity l₀ b₀ f - signedMultiplicity l₁ b₁ f
    have hd : ∀ x, ∑ f, d f * χ (f x) = 0 := by
      intro x
      have h0 := two_weight m l₀ b₀ x
      have h1 := two_weight m l₁ b₁ x
      rw [hw x] at h0
      simp only [d, sub_mul, Finset.sum_sub_distrib]
      linarith
    have key : ∑ x, χ (g x) * ∑ f, d f * χ (f x) = d g * Fintype.card V := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single g]
      · have : ∀ x, χ (g x) * (d g * χ (g x)) = d g := by
          intro x
          have : χ (g x) * χ (g x) = 1 := by
            have : ∀ a : ZMod 2, χ a * χ a = 1 := by decide
            exact this _
          calc χ (g x) * (d g * χ (g x)) = d g * (χ (g x) * χ (g x)) := by ring
            _ = d g := by rw [this, mul_one]
        simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      · intro f _ hf
        have hfg : f + g ≠ 0 := by
          intro h
          apply hf
          have : f = -g := eq_neg_of_add_eq_zero_left h
          rw [this]
          ext x
          simp only [LinearMap.neg_apply]
          have : ∀ a : ZMod 2, -a = a := by decide
          exact this _
        have hs := char_sum (f + g) hfg
        calc ∑ x, χ (g x) * (d f * χ (f x)) = d f * ∑ x, χ ((f + g) x) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro x _
              rw [LinearMap.add_apply, χ_add]
              ring
          _ = 0 := by rw [hs, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [hd, mul_zero, Finset.sum_const_zero] at key
    have hV : (Fintype.card V : ℤ) ≠ 0 := by
      have := Fintype.card_pos (α := V)
      omega
    have : d g = 0 := by
      rcases mul_eq_zero.mp key.symm with h | h
      · exact h
      · exact absurd h hV
    simp only [d] at this
    linarith
  · intro hs x
    have h0 := two_weight m l₀ b₀ x
    have h1 := two_weight m l₁ b₁ x
    simp only [hs] at h0
    linarith
