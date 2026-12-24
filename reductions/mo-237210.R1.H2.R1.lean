import OMAReductions.R_mo_237210_R1

namespace OMA.R_mo_237210_R1_H2_R1

open OMA.S_mo_237210 (E Atlas Field Darboux standardForm ComplexStructure HodgeAtLeast)

/-- Low-dimensional case (`n ≤ 2`, real dimension at most `4`). -/
def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 2 → ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (A : Atlas n X), Darboux A →
    ∀ J K : Field n X, ComplexStructure A J → ComplexStructure A K →
      (¬ ∃ (e : X ≃ₜ X) (L : X → E n ≃L[ℝ] E n) (t : X → E n),
        (∀ a x, x ∈ (A a).source ↔ e x ∈ (A (e a)).source) ∧
        (∀ a x, x ∈ (A a).source → A (e a) (e x) = L a (A a x) + t a) ∧
        (∀ a u v, standardForm (L a u) (L a v) = standardForm u v) ∧
        (∀ a z, z ∈ (A a).target → ∀ v,
          L a (J a z v) = K (e a) (L a z + t a) (L a v))) →
      ∀ p q r : ℕ, HodgeAtLeast A J p q r ↔ HodgeAtLeast A K p q r

/-- Higher-dimensional case (`3 ≤ n`, real dimension at least `6`). -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (A : Atlas n X), Darboux A →
    ∀ J K : Field n X, ComplexStructure A J → ComplexStructure A K →
      (¬ ∃ (e : X ≃ₜ X) (L : X → E n ≃L[ℝ] E n) (t : X → E n),
        (∀ a x, x ∈ (A a).source ↔ e x ∈ (A (e a)).source) ∧
        (∀ a x, x ∈ (A a).source → A (e a) (e x) = L a (A a x) + t a) ∧
        (∀ a u v, standardForm (L a u) (L a v) = standardForm u v) ∧
        (∀ a z, z ∈ (A a).target → ∀ v,
          L a (J a z v) = K (e a) (L a z + t a) (L a v))) →
      ∀ p q r : ℕ, HodgeAtLeast A J p q r ↔ HodgeAtLeast A K p q r

theorem main : H1 → H2 → OMA.R_mo_237210_R1.H2 := by
  intro h1 h2 n X _ _ _ A hA J K hJ hK hnc p q r
  by_cases hn : n ≤ 2
  · exact h1 n hn X A hA J K hJ hK hnc p q r
  · exact h2 n (by omega) X A hA J K hJ hK hnc p q r

end OMA.R_mo_237210_R1_H2_R1
