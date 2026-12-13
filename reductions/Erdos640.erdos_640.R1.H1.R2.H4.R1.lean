import OMAReductions.R_Erdos640_erdos_640_R1_H1_R2

namespace OMA.R_Erdos640_erdos_640_R1_H1_R2_H4_R1

open SimpleGraph

/-- Prepend the center to a path in its open neighborhood. The center
is universal on the resulting support, so it needs a fresh color. -/
def H1 : Prop :=
  ∀ (V : Type) (_ : Finite V) (G : SimpleGraph V) (x : V) (m : ℕ),
    (let S := G.induce (G.neighborSet x)
     ∃ u v, ∃ p : S.Walk u v, p.IsPath ∧
       (m : ℕ∞) ≤ (S.induce {y | y ∈ p.support}).chromaticNumber) →
    ∃ v, ∃ p : G.Walk x v, p.IsPath ∧
      ((m + 1 : ℕ) : ℕ∞) ≤ (G.induce {y | y ∈ p.support}).chromaticNumber

/-- The locally bounded case. The global threshold may depend on the
uniform bound for the chromatic numbers of open neighborhoods. -/
def H2 : Prop :=
  ∀ k b : ℕ, 2 ≤ k → ∃ N : ℕ, ∀ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    (∀ x : V, (G.induce (G.neighborSet x)).chromaticNumber < (b : ℕ∞)) →
    (N : ℕ∞) ≤ G.chromaticNumber →
    ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧
      (k : ℕ∞) ≤ (G.induce {y | y ∈ p.support}).chromaticNumber

theorem main : H1 → H2 → OMA.R_Erdos640_erdos_640_R1_H1_R2.H4 := by
  intro extend localCase k hk
  suffices aux : ∀ m : ℕ, ∃ N : ℕ, ∀ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      (N : ℕ∞) ≤ G.chromaticNumber →
      ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧
        ((m + 1 : ℕ) : ℕ∞) ≤ (G.induce {y | y ∈ p.support}).chromaticNumber by
    simpa [show k - 1 + 1 = k by omega] using aux (k - 1)
  intro m
  induction m with
  | zero =>
    refine ⟨1, ?_⟩
    intro V inst G hG
    have hv : Nonempty V := by
      by_contra! he
      simp [chromaticNumber_eq_zero_of_isEmpty] at hG
    obtain ⟨x⟩ := hv
    refine ⟨x, x, .nil, by simp, ?_⟩
    simp only [Nat.zero_add, Nat.cast_one]
    apply Order.one_le_iff_pos.mpr
    apply pos_of_ne_zero
    intro hz
    exact (chromaticNumber_eq_zero_iff.mp hz).false ⟨x, by simp⟩
  | succ m ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨N, hN⟩ := localCase (m + 2) b (by omega)
    refine ⟨N, ?_⟩
    intro V inst G hG
    by_cases hl : ∀ x : V, (G.induce (G.neighborSet x)).chromaticNumber < (b : ℕ∞)
    · exact hN V inst G hl hG
    push Not at hl
    obtain ⟨x, hx⟩ := hl
    exact ⟨x, extend V inst G x (m + 1) (hb _ inferInstance _ hx)⟩

end OMA.R_Erdos640_erdos_640_R1_H1_R2_H4_R1
