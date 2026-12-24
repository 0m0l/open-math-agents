import OMAStatements.S_mo_250410

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_250410_R1

open OMA.S_mo_250410 (IsRepFinite IsIndecomposable IsPrimitiveIdempotent leftMul)

/-- For a finitely generated uniserial module, even the whole module has dimension
at most that of the algebra. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [FiniteDimensional K A]
    (M : Type) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M],
    Module.Finite A M →
    (∀ U V : Submodule A M, U ≤ V ∨ V ≤ U) →
    Module.finrank K M ≤ Module.finrank K A

/-- The threshold for the remaining, nonuniserial indecomposables over split
representation-finite algebras. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [FiniteDimensional K A],
    (∀ (S : Type) [AddCommGroup S] [Module A S] [Module K S] [IsScalarTower K A S],
      IsSimpleModule A S → Module.finrank K S = 1) →
    IsRepFinite A →
    ∀ (M : Type) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M],
      Module.Finite A M → IsIndecomposable A M →
      (∃ U V : Submodule A M, ¬ U ≤ V ∧ ¬ V ≤ U) →
      ∀ e : A, IsPrimitiveIdempotent e →
        Module.finrank K (LinearMap.range (leftMul K (M := M) e)) ≤ 2 * Module.finrank K A

/-- The cyclic spans of a finite generating set in a uniserial module are
linearly ordered, so one cyclic span contains all generators. -/
lemma uniserial_bound : H1 := by
  classical
  intro K _ A _ _ _ M _ _ _ _ hfin hchain
  let : Module.Finite A M := hfin
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := M)
  have hdom (t : Finset M) : ∃ x : M, ∀ y ∈ t, y ∈ Submodule.span A ({x} : Set M) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert y t _ ih =>
      obtain ⟨x, hx⟩ := ih
      rcases hchain (Submodule.span A ({x} : Set M)) (Submodule.span A ({y} : Set M)) with h | h
      · refine ⟨y, ?_⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Submodule.subset_span (Set.mem_singleton _)
        · exact h (hx z hz)
      · refine ⟨x, ?_⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact h (Submodule.subset_span (Set.mem_singleton _))
        · exact hx z hz
  obtain ⟨x, hx⟩ := hdom s
  have htop : Submodule.span A ({x} : Set M) = ⊤ :=
    top_unique (hs ▸ Submodule.span_le.mpr hx)
  let f : A →ₗ[A] M := LinearMap.toSpanSingleton A M x
  have hsurj : Function.Surjective (f.restrictScalars K) := by
    intro y
    have hy : y ∈ Submodule.span A ({x} : Set M) := by rw [htop]; trivial
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨a, ha⟩
  exact LinearMap.finrank_le_finrank_of_surjective hsurj

theorem main : H1 → H2 → type_of% @OMA.S_mo_250410.main := by
  classical
  intro h₁ h₂ K _ A _ _ _ hsplit hrep M _ _ _ _ hfin hind e he
  by_cases hchain : ∀ U V : Submodule A M, U ≤ V ∨ V ≤ U
  · let : Module.Finite A M := hfin
    let : Module.Finite K M := Module.Finite.trans A M
    calc
      _ ≤ Module.finrank K M := Submodule.finrank_le _
      _ ≤ Module.finrank K A := h₁ K A M hfin hchain
      _ ≤ 2 * Module.finrank K A := by omega
  · have hincomp : ∃ U V : Submodule A M, ¬ U ≤ V ∧ ¬ V ≤ U := by
      push Not at hchain
      exact hchain
    exact h₂ K A hsplit hrep M hfin hind hincomp e he

end OMA.R_mo_250410_R1
