import OMAStatements.S_mo_437651
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Noetherian.Basic

theorem OMA.solution : type_of% @OMA.S_mo_437651.main := by
  intro R _
  refine ⟨?_, ?_, ?_⟩
  · intro s
    let f : MvPolynomial s ℤ →+* Subring.closure (s : Set R) :=
      MvPolynomial.eval₂Hom (Int.castRingHom _) (fun i : s => ⟨i.1, Subring.subset_closure i.2⟩)
    have hf : Function.Surjective f := by
      rintro ⟨r, hr⟩
      have hmem : r ∈ (f.range).map (Subring.closure (s : Set R)).subtype := by
        have hle : Subring.closure (s : Set R) ≤
            (f.range).map (Subring.closure (s : Set R)).subtype := by
          rw [Subring.closure_le]
          intro x hx
          refine ⟨⟨x, Subring.subset_closure hx⟩, ?_, rfl⟩
          exact ⟨MvPolynomial.X ⟨x, hx⟩, by simp [f]⟩
        exact hle hr
      rcases hmem with ⟨⟨y, hy⟩, ⟨p, hp⟩, hEq⟩
      dsimp only [Subring.subtype_apply] at hEq
      subst hEq
      exact ⟨p, hp⟩
    exact isNoetherianRing_of_surjective (MvPolynomial s ℤ) (Subring.closure (s : Set R)) f hf
  · intro s₁ s₂
    rw [Subring.closure_union]
  · rw [eq_top_iff]
    intro r _
    have hmem : r ∈ Subring.closure (({r} : Finset R) : Set R) :=
      Subring.subset_closure (by simp)
    exact le_iSup (fun s : Finset R => Subring.closure (s : Set R)) {r} hmem
