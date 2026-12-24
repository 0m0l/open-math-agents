import OMAReductions.R_mo_245543_R1

/-!
Split `mo-245543.R1.H2` (`1 ≤ p`) into:
- `H1`: first Chern class (`p = 1`).
- `H2`: higher Chern forms (`2 ≤ p`).
-/

namespace OMA.R_mo_245543_R1_H2_R1

open OMA.S_mo_245543

/-- First Chern form (`p = 1`). -/
def H1 : Prop :=
  ∀ (n r : ℕ), 1 ≤ min n r →
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      (A : Atlas n X), ComplexAtlas A → (∃ H : Frames 1 X, Ample A H) →
      ∀ G : Frames r X, Ample A G →
      ¬ (n = 1 ∧ r = 1 ∧
        ∃ (d : ℕ) (F : X → E n × E r → E d),
          (∀ i z, z ∈ (A i).target → ∀ u : E r,
            DifferentiableAt ℂ (F i) (z, u) ∧
            ∀ t : ℂ, F i (z, t • u) = t • F i (z, u)) ∧
          (∀ i j x, x ∈ (A i).source → x ∈ (A j).source → ∀ u : E r,
            F j (A j x, u) = F i (A i x, Matrix.vecMul u (G i j x))) ∧
          (∀ x y (u v : E r), u ≠ 0 → v ≠ 0 → ∀ t : ℂ, t ≠ 0 →
            F x (A x x, u) = t • F y (A y y, v) →
              x = y ∧ ∃ b : ℂ, u = b • v) ∧
          (∀ (x : X) (u : E r), u ≠ 0 → F x (A x x, u) ≠ 0 ∧
            ∀ (v : E n × E r) (a : ℂ), fderiv ℂ (F x) (A x x, u) v = a • F x (A x x, u) →
              v.1 = 0 ∧ ∃ b : ℂ, v.2 = b • u)) →
      PositiveRepresentative A G 1

/-- Higher Chern forms (`2 ≤ p`). -/
def H2 : Prop :=
  ∀ (n r p : ℕ), 2 ≤ p → p ≤ min n r →
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      (A : Atlas n X), ComplexAtlas A → (∃ H : Frames 1 X, Ample A H) →
      ∀ G : Frames r X, Ample A G →
      PositiveRepresentative A G p

theorem main : H1 → H2 → OMA.R_mo_245543_R1.H2 := by
  intro h1 h2 n r p hp hpmax X _ _ _ _ A hA hbase G hG hnot
  by_cases hp1 : p = 1
  · subst p
    apply h1 n r hpmax X A hA hbase G hG
    rintro ⟨hn1, hr1, hF⟩
    exact hnot ⟨hn1, hr1, rfl, hF⟩
  · exact h2 n r p (by omega) hpmax X A hA hbase G hG

end OMA.R_mo_245543_R1_H2_R1
