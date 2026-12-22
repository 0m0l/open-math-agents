import OMAReductions.R_wp_chern_s_conjecture_affine_geometry_R1

namespace OMA.R_wp_chern_s_conjecture_affine_geometry_R1_H2_R1

open OMA.S_wp_chern_s_conjecture_affine_geometry

/-- Odd-dimensional closed manifolds (`Odd n`) have vanishing rational Euler characteristic
(Poincaré duality). -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Model n) M],
    0 < n → Odd n → AffineTransitions n M → eulerCharacteristic n M = 0

/-- Even-dimensional irreducible closed affine manifolds (`Even n`, `2 ≤ n`) without proper
invariant affine foliations have vanishing Euler characteristic. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Model n) M],
    2 ≤ n → Even n → AffineTransitions n M →
    (¬ ∃ (C : ChartedSpace (Model n) M) (S : AffineSubspace ℝ (Model n)),
      letI := C
      0 < Module.finrank ℝ S.direction ∧ Module.finrank ℝ S.direction < n ∧
      ∀ p q : M,
        let e := (chartAt (Model n) p).symm.trans (chartAt (Model n) q)
        ∀ x ∈ e.source, ∃ U : Set (Model n), IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
          ∃ a : Model n ≃ᵃ[ℝ] Model n, Set.EqOn e a U ∧ a '' (S : Set (Model n)) = S) →
    eulerCharacteristic n M = 0

theorem main : H1 → H2 → OMA.R_wp_chern_s_conjecture_affine_geometry_R1.H2 := by
  intro hOdd hEven n M _ _ _ _ _ _ hn haff hno
  rcases Nat.even_or_odd n with hev | hodd
  · have hn2 : 2 ≤ n := by
      rcases hev with ⟨k, hk⟩
      omega
    exact hEven n M hn2 hev haff hno
  · exact hOdd n M hn hodd haff

end OMA.R_wp_chern_s_conjecture_affine_geometry_R1_H2_R1
