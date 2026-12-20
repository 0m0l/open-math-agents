import OMAStatements.S_mo_386220
import Mathlib

namespace OMA.MO386220

open OMA.S_mo_386220

open OMA.S_mo_386220

theorem main' : 
    (∀ m₁ m₂ : Int × Int × Int × Int, ∀ τ : Int,
      mat2Det m₂ = 1 →
      let m₁₂ := mat2Mul m₁ m₂
      (m₁₂.2.2.1 * τ + m₁₂.2.2.2 =
        m₁.2.2.1 * (m₂.1 * τ + m₂.2.1) + m₁.2.2.2 * (m₂.2.2.1 * τ + m₂.2.2.2)) ∧
      (m₁₂.2.2.1 * (m₂.2.2.1 * τ + m₂.2.2.2) =
        m₁.2.2.1 + m₂.2.2.1 * (m₁₂.2.2.1 * τ + m₁₂.2.2.2))) ∧
    ((∀ g₁ g₂ : Int × Int × Int × Int, ∀ xy : Int × Int,
        weierSubst g₁ (weierSubst g₂ xy) = weierSubst (weierComp g₁ g₂) xy) ∧
      (∀ g₁ g₂ g₃ : Int × Int × Int × Int,
        weierComp (weierComp g₁ g₂) g₃ = weierComp g₁ (weierComp g₂ g₃))) ∧
    ((∀ a₁ a₂ r s : Int,
        b2Inv (a1Trans a₁ s) (a2Trans a₁ a₂ r s) - b2Inv a₁ a₂ = 12 * r) ∧
      (∀ n : Int,
        (∃ α β : Int, ∀ a₁ a₂ r s : Int, wt2Cobound α β a₁ a₂ r s = n * r) ↔
          (12 : Int) ∣ n)) ∧
    ((∀ a₁ s : Int, a1Trans a₁ s - a₁ = 2 * s) ∧
      (∀ n : Int,
        (∃ α : Int, ∀ a₁ s : Int, wt1Cobound α a₁ s = n * s) ↔
          (2 : Int) ∣ n))
    := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩ τ h
    simp only [OMA.S_mo_386220.mat2Det, OMA.S_mo_386220.mat2Mul] at h ⊢
    constructor
    · ring
    · linear_combination c1 * h
  · rintro ⟨u1, r1, s1, t1⟩ ⟨u2, r2, s2, t2⟩ ⟨x, y⟩
    simp only [OMA.S_mo_386220.weierSubst, OMA.S_mo_386220.weierComp, Prod.mk.injEq]
    constructor <;> ring
  · rintro ⟨u1, r1, s1, t1⟩ ⟨u2, r2, s2, t2⟩ ⟨u3, r3, s3, t3⟩
    simp only [OMA.S_mo_386220.weierComp, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · intro a₁ a₂ r s
    simp only [OMA.S_mo_386220.b2Inv, OMA.S_mo_386220.a1Trans, OMA.S_mo_386220.a2Trans]
    ring
  · intro n
    constructor
    · rintro ⟨α, β, h⟩
      have h1 := h 0 0 0 1
      have h2 := h 0 0 1 0
      simp only [OMA.S_mo_386220.wt2Cobound, OMA.S_mo_386220.a1Trans,
        OMA.S_mo_386220.a2Trans] at h1 h2
      exact Dvd.intro α (by linarith)
    · rintro ⟨c, rfl⟩
      refine ⟨c, 4 * c, fun a₁ a₂ r s => ?_⟩
      simp only [OMA.S_mo_386220.wt2Cobound, OMA.S_mo_386220.a1Trans,
        OMA.S_mo_386220.a2Trans]
      ring
  · intro a₁ s
    simp only [OMA.S_mo_386220.a1Trans]
    ring
  · intro n
    constructor
    · rintro ⟨α, h⟩
      have h1 := h 0 1
      simp only [OMA.S_mo_386220.wt1Cobound, OMA.S_mo_386220.a1Trans] at h1
      exact Dvd.intro α (by linarith)
    · rintro ⟨c, rfl⟩
      refine ⟨c, fun a₁ s => ?_⟩
      simp only [OMA.S_mo_386220.wt1Cobound, OMA.S_mo_386220.a1Trans]
      ring

end OMA.MO386220

theorem OMA.solution : type_of% @OMA.S_mo_386220.main := by
  exact OMA.MO386220.main'
