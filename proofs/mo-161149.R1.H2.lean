import OMAReductions.R_mo_161149_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_161149_R1.H2 := by
  open OMA.S_mo_161149 in
  intro N
  let H := N.toAddSubgroup
  have : H.FiniteIndex := N.isFiniteIndex'
  have : Finite (V ⧸ H) := AddSubgroup.finite_quotient_of_finiteIndex
  let F : ℕ → (V ⧸ H) × (V ⧸ H) := fun m =>
    (QuotientAddGroup.mk (Finsupp.single (2 * m) (1 : ZMod 2)),
      QuotientAddGroup.mk (Finsupp.single (2 * m + 1) (1 : ZMod 2)))
  obtain ⟨q, hq⟩ := Finite.exists_infinite_fiber F
  let S : Set ℕ := F ⁻¹' {q}
  have hS : S.Infinite := Set.infinite_coe_iff.mp hq
  obtain ⟨m₁, hm₁⟩ := hS.nonempty
  obtain ⟨m₂, hm₂⟩ := (hS.sdiff (Set.finite_singleton m₁)).nonempty
  obtain ⟨m₃, hm₃⟩ := ((hS.sdiff (Set.finite_singleton m₁)).sdiff (Set.finite_singleton m₂)).nonempty
  have h12 : m₁ ≠ m₂ := fun h => hm₂.2 (by simpa using h.symm)
  have h13 : m₁ ≠ m₃ := fun h => hm₃.1.2 (by simpa using h.symm)
  have h23 : m₂ ≠ m₃ := fun h => hm₃.2 (by simpa using h.symm)
  have hF₁ : F m₁ = q := hm₁
  have hF₂ : F m₂ = q := hm₂.1
  have hF₃ : F m₃ = q := hm₃.1.1
  let x : V := Finsupp.single (2 * m₁) (1 : ZMod 2) - Finsupp.single (2 * m₂) (1 : ZMod 2)
  let y : V := Finsupp.single (2 * m₂ + 1) (1 : ZMod 2) - Finsupp.single (2 * m₃ + 1) (1 : ZMod 2)
  have hx : x ∈ H := by
    rw [← QuotientAddGroup.eq_zero_iff]
    change QuotientAddGroup.mk' H x = 0
    simp only [x, map_sub]
    have hq1 : QuotientAddGroup.mk' H (Finsupp.single (2 * m₁) 1) =
        QuotientAddGroup.mk' H (Finsupp.single (2 * m₂) 1) :=
      congrArg Prod.fst (hF₁.trans hF₂.symm)
    rw [hq1, sub_self]
  have hy : y ∈ H := by
    rw [← QuotientAddGroup.eq_zero_iff]
    change QuotientAddGroup.mk' H y = 0
    simp only [y, map_sub]
    have hq2 : QuotientAddGroup.mk' H (Finsupp.single (2 * m₂ + 1) 1) =
        QuotientAddGroup.mk' H (Finsupp.single (2 * m₃ + 1) 1) :=
      congrArg Prod.snd (hF₂.trans hF₃.symm)
    rw [hq2, sub_self]
  have hc0_sub : ∀ u v w : V, c0 (u - v) w = c0 u w - c0 v w := fun u v w =>
    map_sub (phiOf fun i => if Even i then w (i + 1) else 0) u v
  have hc0_single : ∀ (a : ℕ) (v : V),
      c0 (Finsupp.single a (1 : ZMod 2)) v = if Even a then v (a + 1) else 0 := by
    intro a v
    simp [c0]
  refine ⟨x, hx, y, hy, ?_⟩
  have hcxy : c0 x y = -1 := by
    simp only [x, hc0_sub, hc0_single, even_two, Even.mul_right, ↓reduceIte]
    simp [y, h12, h13, h23]
  have hcyx : c0 y x = 0 := by
    simp only [y, hc0_sub, hc0_single]
    have ho2 : ¬ Even (2 * m₂ + 1) := by simp
    have ho3 : ¬ Even (2 * m₃ + 1) := by simp
    simp [ho2, ho3]
  rw [hcxy, hcyx]
  decide
