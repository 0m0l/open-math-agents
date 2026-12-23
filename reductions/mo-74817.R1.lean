import OMAStatements.S_mo_74817

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_74817_R1

open OMA.S_mo_74817

/-- A finite open convex cover with a common point gives illumination without
any reflections, with the same source for every index assignment. -/
def H1 : Prop :=
  ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ P : Room n,
    (∃ (m : ℕ) (U : Fin (m + 1) → Set Point) (p : Point),
      P.inside = (⋃ i, U i) ∧ ∀ i, IsOpen (U i) ∧ Convex ℝ (U i) ∧ p ∈ U i) →
    ∃ s ∈ P.inside, ∀ z ∈ closure P.inside,
      z = s ∨ ∀ c : Fin n → ℝ, Ray P c 0 s z z

/-- Only rooms without a finite open convex cover with a common point remain. -/
def H2 : Prop :=
  ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ P : Room n,
    (¬ ∃ (m : ℕ) (U : Fin (m + 1) → Set Point) (p : Point),
      P.inside = (⋃ i, U i) ∧ ∀ i, IsOpen (U i) ∧ Convex ℝ (U i) ∧ p ∈ U i) →
    ∀ ε : ℝ, 0 < ε → ∃ c : Fin n → ℝ,
      (∀ i, 0 ≤ c i ∧ |c i - 1| < ε) ∧ Illuminable P c

lemma finite_convex_cover_case : H1 := by
  intro n hn hn3 P hcover
  obtain ⟨m, U, p, hU, hp⟩ := hcover
  have hsub (i : Fin (m + 1)) : U i ⊆ P.inside := by
    rw [hU]
    exact Set.subset_iUnion U i
  refine ⟨p, hsub 0 (hp 0).2.2, ?_⟩
  intro z hz
  by_cases hzp : z = p
  · exact Or.inl hzp
  right
  intro c
  have hz' : z ∈ ⋃ i, closure (U i) := by
    rwa [hU, closure_iUnion_of_finite] at hz
  obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp hz'
  obtain ⟨ho, hc, hpi⟩ := hp i
  have hseg : openSegment ℝ p z ⊆ U i := by
    rw [← ho.interior_eq]
    exact hc.openSegment_interior_closure_subset_interior (by rwa [ho.interior_eq]) hzi
  exact ⟨⟨Ne.symm hzp, hseg.trans (hsub i)⟩, rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_74817.main := by
  intro h1 h2 n hn hn3 P ε hε
  by_cases hcover : ∃ (m : ℕ) (U : Fin (m + 1) → Set Point) (p : Point),
      P.inside = (⋃ i, U i) ∧ ∀ i, IsOpen (U i) ∧ Convex ℝ (U i) ∧ p ∈ U i
  · obtain ⟨s, hs, hreach⟩ := h1 n hn3 P hcover
    refine ⟨fun _ => 1, ?_, s, hs, ?_⟩
    · intro i
      exact ⟨zero_le_one, by simpa using hε⟩
    · intro z hz
      rcases hreach z hz with heq | hdir
      · exact Or.inl heq
      · exact Or.inr ⟨0, z, hdir (fun _ => 1)⟩
  · exact h2 n hn3 P hcover ε hε

end OMA.R_mo_74817_R1
